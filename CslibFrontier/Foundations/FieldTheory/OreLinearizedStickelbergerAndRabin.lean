/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.EuclideanDomain.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moore Determinants, Ore `q`-Linearized Polynomials, Normal Bases, Rabin, and Stickelberger–Swan

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
pure-Mathlib formalization of five pillars of finite-field polynomial algebra:

1. **E. H. Moore's (1896) general all-`q` Moore determinant and `F`-linear independence criterion**
   (`oreMooreMatrix`, `det_oreMooreMatrix`, `linearIndependent_iff_det_oreMooreMatrix_ne_zero`).
2. **Ø. Ore's (1933) `q`-linearized subspace-vanishing and affine-coset polynomials**
   (`subspaceVanishingPoly`, `subspaceVanishingPoly_spec`, `eval_subspaceVanishingPoly_linear`,
   `prod_sub_affineCoset_eq_subspaceVanishingPoly`, `card_image_eval_subspaceVanishingPoly`)
   [Ore1933].
3. **K. Hensel (1888) and Ø. Ore's (1933/1934) finite-field normal-basis existence and exact
   `Φ_q(X^n - 1)` enumeration theorem** (`polyEulerTotient`, `polyEulerTotient_irred_pow`,
   `polyEulerTotient_mul_coprime`, `card_normalBasisElems_eq_polyEulerTotient`,
   `card_normalBasisElems_char_pow`), covering both separable and modular extensions via cyclic
   Frobenius `F[X]`-modules [Ore1933], [LidlNiederreiter1997].
4. **C. F. Gauss (1801) and R. Dedekind's (1857) Möbius irreducible-polynomial formula (reusing
   Mathlib's `ArithmeticFunction.moebius`) and M. O. Rabin's (1980) irreducibility criterion
   (`iff`)** (`monicIrredOfDeg`, `X_pow_card_pow_sub_X_eq_prod`,
   `mul_card_monicIrredOfDeg_eq_sum_moebius`, `rabin_irreducible_iff`) [Rabin1980b],
   [LidlNiederreiter1997].
5. **L. Stickelberger's (1897) odd-`q` discriminant parity `iff`, L. Carlitz's (1953) elementary
   `mod 8` discriminant parity over `ZMod 2`, and R. G. Swan's (1962) all-`CommRing` trinomial
   discriminant and `ZMod 2` parity / `8 ∣ n` reducibility theorems** (reusing Mathlib's
   `Polynomial.discr`: `discr_mul_of_monic`, `stickelberger_parity_iff`,
   `carlitz_stickelberger_mod_eight`, `discr_trinomial_general`, `discr_trinomial`,
   `swan_zmod_two_trinomial_iff`, `swan_not_irreducible_trinomial_of_eight_dvd`).

Cross-references: `CslibFrontier.Foundations.LinearAlgebra.Matrix.Moore` and
`CslibFrontier.Foundations.FieldTheory.Finite.LinearizedPolynomial` treat only characteristic-`2`
(`2 ^ j`) exponents; `CslibFrontier.Foundations.FieldTheory.Finite.Trinomial` treats only the
cyclotomic family `X ^ (2 * 3 ^ t) + X ^ (3 ^ t) + 1`; `Mathlib.FieldTheory.Galois.NormalBasis`
proves qualitative existence without `Φ_q(X^n - 1)` enumeration.

## Main definitions

* `Cslib.FieldTheory.OreStickelberger.oreMooreMatrix`: general all-`q` Moore matrix
  `(v j ^ (|F| ^ i))_{i, j}`.
* `Cslib.FieldTheory.OreStickelberger.subspaceVanishingPoly`: `q`-linearized vanishing polynomial
  `∏ u : U, (X - C u.val)` of a finite `F`-subspace `U ≤ L`.
* `Cslib.FieldTheory.OreStickelberger.polyEulerTotient`: polynomial Euler totient `Φ_q(P)`.
* `Cslib.FieldTheory.OreStickelberger.IsFrobOrbitLinearIndependent`: `F`-linear independence of
  the `n`-step `|F|`-Frobenius orbit `{α, α^q, …, α^(q^(n-1))}`, with computable `Decidable`
  instance `instDecidableIsFrobOrbitLinearIndependent`.
* `Cslib.FieldTheory.OreStickelberger.IsNormalBasisElem`: normal-basis generator predicate for
  `E / F` (linear independence and spanning of the `Module.finrank F E`-step Frobenius orbit),
  with `Decidable` instance `instDecidableIsNormalBasisElem`.
* `Cslib.FieldTheory.OreStickelberger.monicIrredOfDeg`, `monicIrredFactorCount`: finite set of
  monic irreducibles of degree `d` and distinct monic irreducible factor count for nonzero
  `f ∈ F[X]` (returning `0` when `f.natDegree = 0`, in particular for `f = 0`).
* `Cslib.FieldTheory.OreStickelberger.swanSquarefreeEvenFactors`: computable parity criterion for
  squarefree binary trinomials `X ^ n + X ^ k + 1` over `ZMod 2` with `1 ≤ k < n` and
  `¬ (n % 2 = 0 ∧ k % 2 = 0)`.

## References

* [O. Ore, *On a Special Class of Polynomials*][Ore1933].
* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997].
* [M. O. Rabin, *Probabilistic Algorithms in Finite Fields*][Rabin1980b].
* E. H. Moore, *A two-fold generalization of Fermat's theorem*, Bull. Amer. Math. Soc. 2, 1896.
* K. Hensel, *Über die Darstellung der Zahlen eines Gattungsbereiches für einen beliebigen
  Primdivisor*, J. Reine Angew. Math. 103, 1888.
* Ø. Ore, *Contributions to the theory of finite fields*, Trans. Amer. Math. Soc. 36, 1934.
* C. F. Gauss, *Disquisitiones Arithmeticae*, 1801, and R. Dedekind, *Abriss einer Theorie der
  höheren Congruenzen in Bezug auf einen reellen Primzahl-Modulus*, J. Reine Angew. Math. 54,
  1857.
* L. Stickelberger, *Über eine neue Eigenschaft der Diskriminanten algebraischer Zahlkörper*,
  Verh. Internat. Math.-Kongr. Zürich, 1897.
* L. Carlitz, *A theorem of Stickelberger*, Math. Scand. 1, 1953.
* R. G. Swan, *Factorization of polynomials over finite fields*, Pacific J. Math. 12, 1962.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.OreStickelberger

open scoped BigOperators

universe u v

/-! ### 1. E. H. Moore's (1896) general all-`q` determinant and `F`-linear independence -/

/-- General all-`q` Moore matrix `(v j ^ (|F| ^ i))_{i, j}` over a commutative ring `L`.
Generalizes the characteristic-`2` matrix `Cslib.mooreMatrix` in
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Moore` (which uses transposed indexing
`(u l ^ 2 ^ m)` for `q = 2` permanent identities) to arbitrary finite base fields `F`. -/
@[expose] def oreMooreMatrix (F : Type u) [Fintype F] {L : Type v} [CommRing L]
    {n : ℕ} (v : Fin n → L) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun i j => (v j) ^ (Fintype.card F ^ i.val)

section FrobeniusAndMoore

private theorem finiteField_card_eq_prime_pow (F : Type u) [Field F] [Fintype F] :
    ∃ (p : ℕ) (m : ℕ+), p.Prime ∧ CharP F p ∧ Fintype.card F = p ^ (m : ℕ) := by
  have : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨m, hp, hcard⟩ := FiniteField.card F (ringChar F)
  exact ⟨ringChar F, m, hp, ringChar.charP F, hcard⟩

private theorem algebra_charP {F : Type u} [Field F] {L : Type v} [Field L] [Algebra F L]
    {p : ℕ} (hF : CharP F p) : CharP L p :=
  ⟨fun n => by
    rw [← map_natCast (algebraMap F L), map_eq_zero_iff _ (algebraMap F L).injective,
      CharP.cast_eq_zero_iff F p]⟩

private theorem frobPow_add (F : Type u) [Field F] [Fintype F] {L : Type v} [Field L]
    [Algebra F L] (i : ℕ) (x y : L) :
    (x + y) ^ (Fintype.card F ^ i) =
      x ^ (Fintype.card F ^ i) + y ^ (Fintype.card F ^ i) := by
  obtain ⟨p, m, hp, hcharF, hcard⟩ := finiteField_card_eq_prime_pow F
  have : Fact p.Prime := ⟨hp⟩
  have : CharP L p := algebra_charP hcharF
  rw [hcard, ← pow_mul]
  exact add_pow_char_pow (R := L) (p := p) (n := (m : ℕ) * i) x y

private theorem frobPow_sum (F : Type u) [Field F] [Fintype F] {L : Type v} [Field L]
    [Algebra F L] {ι : Type*} (s : Finset ι) (f : ι → L) (i : ℕ) :
    (∑ j ∈ s, f j) ^ (Fintype.card F ^ i) = ∑ j ∈ s, (f j) ^ (Fintype.card F ^ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hpos : 0 < Fintype.card F ^ i := Nat.pow_pos Fintype.card_pos
    simp [zero_pow hpos.ne']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobPow_add F, ih]

private theorem frobPow_smul (F : Type u) [Field F] [Fintype F] {L : Type v} [Field L]
    [Algebra F L] (i : ℕ) (c : F) (x : L) :
    (c • x) ^ (Fintype.card F ^ i) = c • (x ^ (Fintype.card F ^ i)) := by
  rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, FiniteField.pow_card_pow i c]

private theorem frobPow_neg (F : Type u) [Field F] [Fintype F] {L : Type v} [Field L]
    [Algebra F L] (i : ℕ) (x : L) :
    (-x) ^ (Fintype.card F ^ i) = -(x ^ (Fintype.card F ^ i)) := by
  have h := frobPow_smul F i (-1 : F) x
  simpa using h

private theorem frobPow_sub (F : Type u) [Field F] [Fintype F] {L : Type v} [Field L]
    [Algebra F L] (i : ℕ) (x y : L) :
    (x - y) ^ (Fintype.card F ^ i) =
      x ^ (Fintype.card F ^ i) - y ^ (Fintype.card F ^ i) := by
  rw [sub_eq_add_neg, frobPow_add F, frobPow_neg F, ← sub_eq_add_neg]

/-- Univariate Moore polynomial obtained by replacing the last column of `oreMooreMatrix` by
powers `X ^ (|F| ^ i)`. -/
private noncomputable def moorePoly (F : Type u) [Fintype F] {L : Type v} [CommRing L]
    {n : ℕ} (v : Fin n → L) : Polynomial L :=
  (Matrix.of fun i j : Fin (n + 1) =>
    if h : j.val < n then
      Polynomial.C ((v ⟨j.val, h⟩) ^ (Fintype.card F ^ i.val))
    else
      Polynomial.X ^ (Fintype.card F ^ i.val)).det

private theorem eval_moorePoly (F : Type u) [Fintype F] {L : Type v} [CommRing L]
    {n : ℕ} (v : Fin n → L) (x : L) :
    (moorePoly F v).eval x = (oreMooreMatrix F (Fin.snoc (α := fun _ => L) v x)).det := by
  unfold moorePoly
  change (Polynomial.evalRingHom x) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, oreMooreMatrix,
    Polynomial.coe_evalRingHom]
  split_ifs with h
  · simp only [Polynomial.eval_C, Fin.snoc, h, dite_true, cast_eq]; rfl
  · have hj : j = Fin.last n := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    subst hj
    simp [Fin.snoc]

private theorem moorePoly_coeff_spec (F : Type u) [Field F] [Fintype F] {L : Type v} [CommRing L]
    {n : ℕ} (v : Fin n → L) :
    (∀ k : ℕ, (moorePoly F v).coeff k ≠ 0 → ∃ i : ℕ, i ≤ n ∧ k = Fintype.card F ^ i) ∧
    (∀ k : ℕ, Fintype.card F ^ n < k → (moorePoly F v).coeff k = 0) ∧
    (moorePoly F v).coeff (Fintype.card F ^ n) = (oreMooreMatrix F v).det := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial L) :=
    Matrix.of fun i j =>
      if h : j.val < n then Polynomial.C ((v ⟨j.val, h⟩) ^ (q ^ i.val))
      else Polynomial.X ^ (q ^ i.val)
  let N (i : Fin (n + 1)) : Matrix (Fin n) (Fin n) L :=
    Matrix.of fun r c => (v c) ^ (q ^ (i.succAbove r).val)
  have hsub : ∀ i : Fin (n + 1),
      (M.submatrix i.succAbove (Fin.last n).succAbove).det = Polynomial.C (N i).det := fun i => by
    have hmat : M.submatrix i.succAbove (Fin.last n).succAbove = (N i).map Polynomial.C := by
      ext r c
      simp [M, N, Fin.succAbove_last, c.isLt]
    rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hdet_eq : moorePoly F v =
      ∑ i : Fin (n + 1),
        Polynomial.C ((-1 : L) ^ (i.val + n) * (N i).det) * Polynomial.X ^ (q ^ i.val) := by
    unfold moorePoly
    change M.det = _
    rw [Matrix.det_succ_column M (Fin.last n)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlast : M i (Fin.last n) = Polynomial.X ^ (q ^ i.val) := by simp [M]
    rw [hlast, hsub i, Fin.val_last, map_mul, map_pow, map_neg, map_one]
    ring
  have hcoeff : ∀ k : ℕ, (moorePoly F v).coeff k =
      ∑ i : Fin (n + 1),
        if k = q ^ i.val then (-1 : L) ^ (i.val + n) * (N i).det else 0 := fun k => by
    rw [hdet_eq, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [hcoeff] at hk
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    split_ifs at hi with hEq
    · exact ⟨i.val, Nat.le_of_lt_succ i.isLt, hEq⟩
    · exact absurd rfl hi
  · intro k hk
    rw [hcoeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hle : q ^ i.val ≤ q ^ n := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ i.isLt)
    rw [ite_eq_right fun h => by omega]
  · rw [hcoeff, Finset.sum_eq_single (Fin.last n)]
    · have heven : (-1 : L) ^ ((Fin.last n).val + n) = 1 := by
        rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hNlast : N (Fin.last n) = oreMooreMatrix F v := by
        ext r c
        simp [N, oreMooreMatrix, Fin.succAbove_last, q]
      have hcond : q ^ n = q ^ (Fin.last n).val := rfl
      rw [ite_eq_left hcond, heven, one_mul, hNlast]
    · intro i _ hne
      refine ite_eq_right fun h => ?_
      have hval : n = i.val := Nat.pow_right_injective hq2 h
      exact absurd (Fin.ext hval.symm) hne
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem moorePoly_natDegree_and_leadingCoeff (F : Type u) [Field F] [Fintype F]
    {L : Type v} [CommRing L] {n : ℕ} (v : Fin n → L)
    (hdet : (oreMooreMatrix F v).det ≠ 0) :
    (moorePoly F v).natDegree = Fintype.card F ^ n ∧
    (moorePoly F v).leadingCoeff = (oreMooreMatrix F v).det := by
  obtain ⟨_, hzero, hlead⟩ := moorePoly_coeff_spec F v
  have hdeg : (moorePoly F v).natDegree = Fintype.card F ^ n := by
    refine le_antisymm ?_ ?_
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hzero
    · exact Polynomial.le_natDegree_of_ne_zero (hlead.symm ▸ hdet)
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, hlead]⟩

private theorem det_oreMooreMatrix_eq_zero_of_mulVec {F : Type u} [Field F] [Fintype F]
    {L : Type v} [Field L] [Algebra F L] {n : ℕ} {v : Fin n → L}
    {a : Fin n → F} (ha_ne : a ≠ 0) (hrel : ∑ j : Fin n, a j • v j = 0) :
    (oreMooreMatrix F v).det = 0 := by
  let w : Fin n → L := fun j => algebraMap F L (a j)
  have hw_ne : w ≠ 0 := by
    intro h0
    apply ha_ne
    funext j
    have hj := congrFun h0 j
    exact (map_eq_zero_iff (algebraMap F L) (algebraMap F L).injective).mp hj
  have hmul : (oreMooreMatrix F v).mulVec w = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, oreMooreMatrix, Matrix.of_apply, w, Pi.zero_apply]
    have hstep := congrArg (fun x : L => x ^ (Fintype.card F ^ i.val)) hrel
    have hpos : 0 < Fintype.card F ^ i.val := Nat.pow_pos Fintype.card_pos
    rw [zero_pow hpos.ne', frobPow_sum F] at hstep
    convert hstep using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frobPow_smul F, Algebra.smul_def, mul_comm]
  have hadj : (oreMooreMatrix F v).adjugate.mulVec ((oreMooreMatrix F v).mulVec w) =
      (oreMooreMatrix F v).det • w := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hmul, Matrix.mulVec_zero] at hadj
  rcases smul_eq_zero.mp hadj.symm with hdet | hw0
  · exact hdet
  · exact absurd hw0 hw_ne

private theorem eval_moorePoly_linearComb (F : Type u) [Field F] [Fintype F]
    {L : Type v} [Field L] [Algebra F L] {n : ℕ} (v : Fin n → L) (c : Fin n → F) :
    (moorePoly F v).eval (∑ j : Fin n, c j • v j) = 0 := by
  rw [eval_moorePoly]
  let a : Fin (n + 1) → F := Fin.snoc (α := fun _ => F) c (-1)
  have ha_ne : a ≠ 0 := by
    intro h0
    have hlast := congrFun h0 (Fin.last n)
    simp [a] at hlast
  have hrel : ∑ j : Fin (n + 1), a j • Fin.snoc (α := fun _ => L) v (∑ k : Fin n, c k • v k) j =
      0 := by
    rw [Fin.sum_univ_castSucc]
    simp [a]
  exact det_oreMooreMatrix_eq_zero_of_mulVec ha_ne hrel

private theorem poly_eq_C_mul_prod_of_roots {L : Type v} [Field L] {ι : Type*} [Fintype ι]
    {P : Polynomial L} {φ : ι → L} (hφ : Function.Injective φ)
    (hroot : ∀ c : ι, P.eval (φ c) = 0)
    (hdeg : P.natDegree = Fintype.card ι) (hP0 : P ≠ 0) :
    P = Polynomial.C P.leadingCoeff * ∏ c : ι, (Polynomial.X - Polynomial.C (φ c)) := by
  classical
  let Q : Polynomial L := ∏ c : ι, (Polynomial.X - Polynomial.C (φ c))
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C (φ c)
  have hQ_deg : Q.natDegree = Fintype.card ι := by
    dsimp only [Q]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_sub_C (φ c))]
    simp [Finset.sum_const]
  have hdvd : Q ∣ P := by
    refine Finset.prod_dvd_of_coprime ?_ fun c _ => Polynomial.dvd_iff_isRoot.mpr (hroot c)
    intro c₁ _ c₂ _ hne
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => hne (hφ h)))
  obtain ⟨R, hR⟩ := hdvd
  have hR0 : R ≠ 0 := by
    rintro rfl; rw [mul_zero] at hR; exact hP0 hR
  have hQ0 : Q ≠ 0 := hQ_monic.ne_zero
  have hRdeg : R.natDegree = 0 := by
    have hmul_deg := Polynomial.natDegree_mul hQ0 hR0
    rw [← hR, hdeg, hQ_deg] at hmul_deg
    omega
  have hReq : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hRdeg
  have hlead : P.leadingCoeff = R.coeff 0 := by
    conv_lhs => rw [hR, hReq]
    rw [Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul, Polynomial.leadingCoeff_C]
  calc P = Q * R := hR
    _ = Q * Polynomial.C (R.coeff 0) := by conv_lhs => rw [hReq]
    _ = Polynomial.C P.leadingCoeff * Q := by rw [hlead]; exact mul_comm Q _

private theorem moorePoly_eq_C_det_mul_prod (F : Type u) [Field F] [Fintype F]
    {L : Type v} [Field L] [Algebra F L] {n : ℕ} {v : Fin n → L}
    (hv : LinearIndependent F v) (hdet : (oreMooreMatrix F v).det ≠ 0) :
    moorePoly F v =
      Polynomial.C (oreMooreMatrix F v).det *
        ∏ c : Fin n → F, (Polynomial.X - Polynomial.C (∑ j : Fin n, c j • v j)) := by
  obtain ⟨hdeg, hlead⟩ := moorePoly_natDegree_and_leadingCoeff F v hdet
  have hP0 : moorePoly F v ≠ 0 := fun h0 => by
    rw [h0, Polynomial.leadingCoeff_zero] at hlead
    exact hdet hlead.symm
  have hinj : Function.Injective (fun c : Fin n → F => ∑ j : Fin n, c j • v j) := by
    intro c₁ c₂ h
    have hdiff : ∑ j : Fin n, (c₁ j - c₂ j) • v j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
    have hzero := Fintype.linearIndependent_iff.mp hv (fun j => c₁ j - c₂ j) hdiff
    funext j
    exact sub_eq_zero.mp (hzero j)
  have hcard : Fintype.card (Fin n → F) = Fintype.card F ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hmain := poly_eq_C_mul_prod_of_roots hinj (eval_moorePoly_linearComb F v)
    (hdeg.trans hcard.symm) hP0
  rwa [hlead] at hmain

private theorem sum_erase_eq_sum_fin_lt {M : Type*} [AddCommMonoid M] {n : ℕ} (i : Fin n)
    (f : Fin n → M) (hzero : ∀ k : Fin n, k ≠ i → ¬ k.val < i.val → f k = 0) :
    ∑ k ∈ Finset.univ.erase i, f k =
      ∑ j : Fin i.val, f ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ := by
  have hsub_er : Finset.univ.filter (fun k : Fin n => k.val < i.val) ⊆
      Finset.univ.erase i := fun k hk =>
    Finset.mem_erase.mpr ⟨fun h => by subst h; exact (Finset.mem_filter.mp hk).right.false,
      Finset.mem_univ _⟩
  rw [← Finset.sum_subset hsub_er]
  · symm
    refine Finset.sum_bij
      (fun (j : Fin i.val) _ => (⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ : Fin n))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun j₁ _ j₂ _ h => Fin.ext (congrArg (fun x : Fin n => x.val) h))
      (fun k hk => ⟨⟨k.val, (Finset.mem_filter.mp hk).right⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  · intro k hk hnot
    exact hzero k (Finset.mem_erase.mp hk).left fun hlt =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)

private theorem linearIndependent_ne_prev_sum {F : Type u} [Field F] {L : Type v} [Field L]
    [Algebra F L] {n : ℕ} {v : Fin n → L} (hv : LinearIndependent F v) (i : Fin n)
    (c : Fin i.val → F) :
    v i - ∑ j : Fin i.val, c j • v ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ ≠ 0 := by
  intro hsub
  have heq : v i = ∑ j : Fin i.val, c j • v ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ :=
    sub_eq_zero.mp hsub
  let a : Fin n → F := fun k =>
    if hk : k.val < i.val then c ⟨k.val, hk⟩
    else if k = i then -1 else 0
  have hrel : ∑ k : Fin n, a k • v k = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hi_term : a i • v i = -v i := by simp [a]
    rw [hi_term]
    have hrest : ∑ k ∈ Finset.univ.erase i, a k • v k =
        ∑ j : Fin i.val, c j • v ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ := by
      rw [sum_erase_eq_sum_fin_lt i (fun k => a k • v k)]
      · refine Finset.sum_congr rfl fun j _ => by dsimp only [a]; rw [dite_eq_left j.isLt]
      · intro k hkne hknlt
        dsimp only [a]
        rw [dite_eq_right hknlt, ite_eq_right hkne, zero_smul]
    rw [hrest, ← heq, neg_add_cancel]
  have hzero := Fintype.linearIndependent_iff.mp hv a hrel i
  simp [a] at hzero

/-- E. H. Moore's (1896) general all-`q` Moore determinant product formula over every field
extension `L / F` of a finite field `F`. -/
theorem det_oreMooreMatrix (F : Type u) [Field F] [Fintype F] {L : Type v} [Field L]
    [Algebra F L] {n : ℕ} (v : Fin n → L) :
    (oreMooreMatrix F v).det =
      ∏ i : Fin n, ∏ c : Fin i.val → F,
        (v i - ∑ j : Fin i.val, c j • v ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) := by
  classical
  induction n with
  | zero =>
    simp [oreMooreMatrix]
  | succ n ih =>
    let v' : Fin n → L := fun j => v j.castSucc
    have hv_snoc : v = Fin.snoc (α := fun _ => L) v' (v (Fin.last n)) := by
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp
      · intro i; simp [v']
    by_cases hlin : LinearIndependent F v'
    · have hdet_ne : (oreMooreMatrix F v').det ≠ 0 := by
        rw [ih v']
        exact Finset.prod_ne_zero_iff.mpr fun i _ =>
          Finset.prod_ne_zero_iff.mpr fun c _ => linearIndependent_ne_prev_sum hlin i c
      conv_lhs => rw [hv_snoc]
      rw [← eval_moorePoly F v' (v (Fin.last n)), moorePoly_eq_C_det_mul_prod F hlin hdet_ne]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X]
      rw [ih v', Fin.prod_univ_castSucc]
      rfl
    · have hnot := Fintype.not_linearIndependent_iff.mp hlin
      obtain ⟨a, ha_rel, i₀, hi₀⟩ := hnot
      have hlhs : (oreMooreMatrix F v).det = 0 := by
        let a' : Fin (n + 1) → F := Fin.snoc (α := fun _ => F) a 0
        have ha'_ne : a' ≠ 0 := by
          intro h0
          have h := congrFun h0 i₀.castSucc
          simp only [a', Fin.snoc_castSucc, Pi.zero_apply] at h
          exact hi₀ h
        have hrel' : ∑ j : Fin (n + 1), a' j • v j = 0 := by
          rw [Fin.sum_univ_castSucc]
          simp [a', v', ha_rel]
        exact det_oreMooreMatrix_eq_zero_of_mulVec ha'_ne hrel'
      have hrhs : (∏ i : Fin (n + 1), ∏ c : Fin i.val → F,
          (v i - ∑ j : Fin i.val, c j • v ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) = 0 := by
        let supp := Finset.univ.filter fun k : Fin n => a k ≠ 0
        have hsupp_ne : supp.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
        let imax := supp.max' hsupp_ne
        have himax_ne : a imax ≠ 0 := (Finset.mem_filter.mp (supp.max'_mem hsupp_ne)).right
        let c : Fin imax.val → F :=
          fun j => -(a imax)⁻¹ * a ⟨j.val, Nat.lt_trans j.isLt imax.isLt⟩
        refine Finset.prod_eq_zero (Finset.mem_univ imax.castSucc) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
        have hrel_split : a imax • v' imax +
            ∑ j : Fin imax.val,
              a ⟨j.val, Nat.lt_trans j.isLt imax.isLt⟩ •
                v' ⟨j.val, Nat.lt_trans j.isLt imax.isLt⟩ = 0 := by
          rw [← ha_rel, ← Finset.add_sum_erase _ _ (Finset.mem_univ imax)]
          congr 1
          exact (sum_erase_eq_sum_fin_lt imax (fun k => a k • v' k) fun k hkne hknlt => by
            have ha0 : a k = 0 := by
              by_contra hane
              have hle : k ≤ imax :=
                supp.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hane⟩)
              exact hknlt (lt_of_le_of_ne hle fun heq => hkne (Fin.ext heq))
            simp [ha0]).symm
        have hscale := congrArg (fun x : L => (a imax)⁻¹ • x) hrel_split
        simp only [smul_add, smul_zero, Finset.smul_sum, smul_smul,
          inv_mul_cancel₀ himax_ne, one_smul] at hscale
        change v' imax - ∑ j : Fin imax.val,
            c j • v' ⟨j.val, Nat.lt_trans j.isLt imax.isLt⟩ = 0
        simp only [c, neg_mul, neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add]
        exact hscale
      rw [hlhs, hrhs]

/-- Moore's (1896) linear-independence criterion: `v : Fin n → L` is `F`-linearly independent if
and only if its general `q`-Moore determinant is nonzero. -/
theorem linearIndependent_iff_det_oreMooreMatrix_ne_zero (F : Type u) [Field F] [Fintype F]
    {L : Type v} [Field L] [Algebra F L] {n : ℕ} (v : Fin n → L) :
    LinearIndependent F v ↔ (oreMooreMatrix F v).det ≠ 0 := by
  constructor
  · intro hv
    rw [det_oreMooreMatrix]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun c _ => linearIndependent_ne_prev_sum hv i c
  · intro hdet
    by_contra hnot
    obtain ⟨a, ha_rel, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
    have ha_ne : a ≠ 0 := fun h0 => hi₀ (congrFun h0 i₀)
    exact hdet (det_oreMooreMatrix_eq_zero_of_mulVec ha_ne ha_rel)

end FrobeniusAndMoore

/-! ### 2. Ø. Ore's (1933) `q`-linearized subspace and affine-coset vanishing polynomials -/

/-- Ore's (1933) subspace-vanishing polynomial `∏ u : U, (X - C u.val)` of a finite
`F`-subspace `U ≤ L` [Ore1933]. Generalizes the characteristic-`2` family-indexed
`Cslib.subspacePoly` / `Cslib.IsLinearized` in
`CslibFrontier.Foundations.FieldTheory.Finite.LinearizedPolynomial` to arbitrary finite base
fields `F` and arbitrary `F`-submodules `U ≤ L`. -/
@[expose] noncomputable def subspaceVanishingPoly (F : Type u) {L : Type v} [Field F]
    [Field L] [Algebra F L] (U : Submodule F L) [Fintype U] : Polynomial L :=
  ∏ u : U, (Polynomial.X - Polynomial.C u.val)

section OreSubspace

private theorem subspaceVanishingPoly_eq_inv_det_mul_moorePoly (F : Type u) {L : Type v}
    [Field F] [Fintype F] [Field L] [Algebra F L] (U : Submodule F L) [Fintype U] :
    ∃ (v : Fin (Module.finrank F U) → L),
      (oreMooreMatrix F v).det ≠ 0 ∧
      subspaceVanishingPoly F U =
        Polynomial.C ((oreMooreMatrix F v).det)⁻¹ * moorePoly F v := by
  let b : Module.Basis (Fin (Module.finrank F U)) F U := Module.finBasis F U
  let v : Fin (Module.finrank F U) → L := fun j => (b j).val
  have hv : LinearIndependent F v :=
    b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hdet : (oreMooreMatrix F v).det ≠ 0 :=
    (linearIndependent_iff_det_oreMooreMatrix_ne_zero F v).mp hv
  refine ⟨v, hdet, ?_⟩
  rw [moorePoly_eq_C_det_mul_prod F hv hdet, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet,
    map_one, one_mul]
  unfold subspaceVanishingPoly
  symm
  refine Fintype.prod_equiv b.equivFun.symm _ _ fun c => ?_
  congr 2
  have hsymm : b.equivFun.symm c = ∑ j, c j • b j := by
    rw [Module.Basis.equivFun_symm_apply]
  change ∑ j, c j • (U.subtype (b j)) = U.subtype (b.equivFun.symm c)
  rw [hsymm, map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_smul U.subtype (c j) (b j)).symm

/-- Specification of Ore's `subspaceVanishingPoly F U`: it is monic of degree
`|F| ^ finrank F U`, supported solely on `|F|`-power exponents `|F| ^ i` (`i ≤ finrank F U`),
and vanishes precisely on `U`. -/
theorem subspaceVanishingPoly_spec (F : Type u) {L : Type v} [Field F] [Fintype F] [Field L]
    [Algebra F L] (U : Submodule F L) [Fintype U] :
    (subspaceVanishingPoly F U).Monic ∧
    (subspaceVanishingPoly F U).natDegree = Fintype.card F ^ Module.finrank F U ∧
    (∀ k : ℕ, (subspaceVanishingPoly F U).coeff k ≠ 0 →
      ∃ i : ℕ, i ≤ Module.finrank F U ∧ k = Fintype.card F ^ i) ∧
    (∀ x : L, (subspaceVanishingPoly F U).eval x = 0 ↔ x ∈ U) := by
  obtain ⟨v, hdet, hEq⟩ := subspaceVanishingPoly_eq_inv_det_mul_moorePoly F U
  have hmonic : (subspaceVanishingPoly F U).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun u _ => Polynomial.monic_X_sub_C u.val
  have hdeg : (subspaceVanishingPoly F U).natDegree = Fintype.card F ^ Module.finrank F U := by
    obtain ⟨hmdeg, _⟩ := moorePoly_natDegree_and_leadingCoeff F v hdet
    rw [hEq, Polynomial.natDegree_C_mul (inv_ne_zero hdet), hmdeg]
  have hsupp : ∀ k : ℕ, (subspaceVanishingPoly F U).coeff k ≠ 0 →
      ∃ i : ℕ, i ≤ Module.finrank F U ∧ k = Fintype.card F ^ i := by
    intro k hk
    rw [hEq, Polynomial.coeff_C_mul] at hk
    have hmc : (moorePoly F v).coeff k ≠ 0 := fun h0 => hk (by rw [h0, mul_zero])
    exact (moorePoly_coeff_spec F v).left k hmc
  have hzero : ∀ x : L, (subspaceVanishingPoly F U).eval x = 0 ↔ x ∈ U := by
    intro x
    unfold subspaceVanishingPoly
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨u, _, hu⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hu
      exact hu ▸ u.property
    · intro hx
      exact ⟨⟨x, hx⟩, Finset.mem_univ _, by simp⟩
  exact ⟨hmonic, hdeg, hsupp, hzero⟩

/-- Evaluation of Ore's `subspaceVanishingPoly F U` is an `F`-linear map `L →ₗ[F] L`. -/
theorem eval_subspaceVanishingPoly_linear (F : Type u) {L : Type v} [Field F] [Finite F]
    [Field L] [Algebra F L] (U : Submodule F L) [Fintype U] :
    (∀ x y : L, (subspaceVanishingPoly F U).eval (x + y) =
      (subspaceVanishingPoly F U).eval x + (subspaceVanishingPoly F U).eval y) ∧
    (∀ (c : F) (x : L), (subspaceVanishingPoly F U).eval (c • x) =
      c • (subspaceVanishingPoly F U).eval x) := by
  let : Fintype F := Fintype.ofFinite F
  have hsupp := (subspaceVanishingPoly_spec F U).right.right.left
  set P := subspaceVanishingPoly F U
  constructor
  · intro x y
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : P.coeff k = 0
    · simp [hk]
    · obtain ⟨i, _, rfl⟩ := hsupp k hk
      rw [frobPow_add F, mul_add]
  · intro c x
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : P.coeff k = 0
    · simp [hk]
    · obtain ⟨i, _, rfl⟩ := hsupp k hk
      rw [frobPow_smul F, mul_smul_comm]

/-- Ore's affine-coset identity: the vanishing polynomial of the translate `x₀ + U` equals
`subspaceVanishingPoly F U - C ((subspaceVanishingPoly F U).eval x₀)`. -/
theorem prod_sub_affineCoset_eq_subspaceVanishingPoly (F : Type u) {L : Type v} [Field F]
    [Finite F] [Field L] [Algebra F L] (U : Submodule F L) [Fintype U] (x₀ : L) :
    (∏ u : U, (Polynomial.X - Polynomial.C (x₀ + u.val))) =
      subspaceVanishingPoly F U - Polynomial.C ((subspaceVanishingPoly F U).eval x₀) := by
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨hmonic, hdeg, _, hzero⟩ := subspaceVanishingPoly_spec F U
  have hadd := (eval_subspaceVanishingPoly_linear F U).left
  have hcardU : Fintype.card U = Fintype.card F ^ Module.finrank F U :=
    Module.card_eq_pow_finrank (K := F) (V := U)
  set P := subspaceVanishingPoly F U - Polynomial.C ((subspaceVanishingPoly F U).eval x₀)
  have hdeg_pos : 0 < (subspaceVanishingPoly F U).natDegree := by
    rw [hdeg]; exact Nat.pow_pos Fintype.card_pos
  have hP_monic : P.Monic := by
    have hPeq : P =
        subspaceVanishingPoly F U + (-Polynomial.C ((subspaceVanishingPoly F U).eval x₀)) := by
      dsimp only [P]; rw [sub_eq_add_neg]
    rw [hPeq]
    refine hmonic.add_of_left ?_
    rw [Polynomial.degree_neg, Polynomial.degree_eq_natDegree hmonic.ne_zero]
    exact lt_of_le_of_lt Polynomial.degree_C_le (Nat.cast_pos.mpr hdeg_pos)
  have hP_deg : P.natDegree = Fintype.card U := by
    have hlt : (Polynomial.C ((subspaceVanishingPoly F U).eval x₀)).natDegree <
        (subspaceVanishingPoly F U).natDegree := by
      simpa [Polynomial.natDegree_C] using hdeg_pos
    rw [show P = subspaceVanishingPoly F U - Polynomial.C ((subspaceVanishingPoly F U).eval x₀)
      from rfl, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg, hcardU]
  have hinj : Function.Injective (fun u : U => x₀ + u.val) := fun u₁ u₂ h =>
    Subtype.ext (add_left_cancel h)
  have hroot : ∀ u : U, P.eval (x₀ + u.val) = 0 := fun u => by
    simp only [P, Polynomial.eval_sub, Polynomial.eval_C, hadd,
      (hzero u.val).mpr u.property, add_zero, sub_self]
  have hmain := poly_eq_C_mul_prod_of_roots hinj hroot hP_deg hP_monic.ne_zero
  rw [hP_monic.leadingCoeff, map_one, one_mul] at hmain
  exact hmain.symm

/-- Image cardinality of Ore's subspace-vanishing polynomial `L_U` on a finite extension `L / F`:
`|U| * |im L_U| = |L|` and `|im L_U| = |L| / |U|`. -/
theorem card_image_eval_subspaceVanishingPoly (F : Type u) {L : Type v} [Field F] [Finite F]
    [Field L] [Fintype L] [DecidableEq L] [Algebra F L] (U : Submodule F L) [Fintype U] :
    Fintype.card U *
      (Finset.univ.image fun x : L => (subspaceVanishingPoly F U).eval x).card =
        Fintype.card L ∧
    (Finset.univ.image fun x : L => (subspaceVanishingPoly F U).eval x).card =
      Fintype.card L / Fintype.card U := by
  have hlin := eval_subspaceVanishingPoly_linear F U
  let : Fintype F := Fintype.ofFinite F
  have hzero := (subspaceVanishingPoly_spec F U).right.right.right
  let f : L → L := fun x => (subspaceVanishingPoly F U).eval x
  have hfiber : ∀ y ∈ Finset.univ.image f,
      (Finset.univ.filter fun x : L => f x = y).card = Fintype.card U := by
    intro y hy
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hy
    symm
    refine Finset.card_bij (fun u _ => x₀ + u.val)
      (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [f]
        rw [hlin.left, (hzero u.val).mpr u.property, add_zero]⟩)
      (fun u₁ _ u₂ _ h => Subtype.ext (add_left_cancel h))
      (fun x hx => ?_)
    have hfx : f x = f x₀ := (Finset.mem_filter.mp hx).right
    have hdiff : x - x₀ ∈ U := by
      rw [← hzero]
      have hsub : f (x - x₀) + f x₀ = f x := by
        dsimp only [f]
        rw [← hlin.left, sub_add_cancel]
      dsimp only [f] at hsub hfx
      exact add_right_cancel (hsub.trans (by rw [hfx, zero_add]))
    exact ⟨⟨x - x₀, hdiff⟩, Finset.mem_univ _, add_sub_cancel x₀ x⟩
  have hcard : Fintype.card U * (Finset.univ.image f).card = Fintype.card L := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := f) (s := Finset.univ) (t := Finset.univ.image f)
      (fun x hx => Finset.mem_image_of_mem f hx)
    rw [Finset.card_univ] at hpart
    rw [hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  have hposU : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨⟨0, U.zero_mem⟩⟩
  exact ⟨hcard, by rw [← hcard, Nat.mul_div_cancel_left _ hposU]⟩

end OreSubspace

/-! ### 3. Hensel–Ore finite-field normal-basis existence and `Φ_q(X^n - 1)` enumeration -/

/-- Polynomial Euler totient `Φ_q(P)`: number of polynomials `g ∈ F[X]` of degree `< P.natDegree`
coprime to `P`. -/
@[expose] noncomputable def polyEulerTotient (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (P : Polynomial F) : ℕ :=
  (Finset.univ.filter fun c : Fin P.natDegree → F =>
    let g : Polynomial F := ∑ i : Fin P.natDegree, Polynomial.monomial i.val (c i)
    (EuclideanDomain.gcd g P).natDegree = 0 ∧ (EuclideanDomain.gcd g P).coeff 0 ≠ 0).card

section PolyTotientAndNormalBasis

private noncomputable def coeffVecToPoly {F : Type u} [Semiring F] {d : ℕ} (c : Fin d → F) :
    Polynomial F :=
  ∑ i : Fin d, Polynomial.monomial i.val (c i)

private theorem coeff_coeffVecToPoly {F : Type u} [Semiring F] {d : ℕ} (c : Fin d → F) (k : ℕ) :
    (coeffVecToPoly c).coeff k = if h : k < d then c ⟨k, h⟩ else 0 := by
  unfold coeffVecToPoly
  rw [Polynomial.finsetSum_coeff]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp [Polynomial.coeff_monomial]
    · intro i _ hne
      have hne' : i.val ≠ k := fun h => hne (Fin.ext h)
      simp [Polynomial.coeff_monomial, hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hne : i.val ≠ k := by have := i.isLt; omega
    simp [Polynomial.coeff_monomial, hne]

private theorem coeffVecToPoly_injective {F : Type u} [Semiring F] {d : ℕ} :
    Function.Injective (coeffVecToPoly (F := F) (d := d)) := by
  intro c₁ c₂ h
  funext i
  have hc := congrArg (fun p : Polynomial F => p.coeff i.val) h
  simpa [coeff_coeffVecToPoly, i.isLt] using hc

private theorem coeffVecToPoly_natDegree_lt {F : Type u} [Semiring F] {d : ℕ} (c : Fin d → F)
    (h0 : coeffVecToPoly c ≠ 0) : (coeffVecToPoly c).natDegree < d := by
  by_contra hge
  have hge' : d ≤ (coeffVecToPoly c).natDegree := not_lt.mp hge
  have hlead : (coeffVecToPoly c).coeff (coeffVecToPoly c).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr h0
  rw [coeff_coeffVecToPoly, dite_eq_right (not_lt.mpr hge')] at hlead
  exact hlead rfl

private theorem coeffVecToPoly_of_coeff {F : Type u} [Semiring F] {d : ℕ} {g : Polynomial F}
    (hg : ∀ k : ℕ, d ≤ k → g.coeff k = 0) :
    coeffVecToPoly (fun i : Fin d => g.coeff i.val) = g := by
  ext k
  rw [coeff_coeffVecToPoly]
  split_ifs with hk
  · rfl
  · exact (hg k (not_lt.mp hk)).symm

private theorem coeffVecToPoly_of_natDegree_lt {F : Type u} [Semiring F] {d : ℕ} {g : Polynomial F}
    (hg : g = 0 ∨ g.natDegree < d) :
    coeffVecToPoly (fun i : Fin d => g.coeff i.val) = g := by
  refine coeffVecToPoly_of_coeff fun k hk => ?_
  rcases hg with rfl | hlt
  · simp
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hk)

private theorem isUnit_poly_iff_natDegree_zero {F : Type u} [Field F] (g : Polynomial F) :
    IsUnit g ↔ g.natDegree = 0 ∧ g.coeff 0 ≠ 0 := by
  rw [Polynomial.isUnit_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨Polynomial.natDegree_C r, by simpa using hr.ne_zero⟩
  · rintro ⟨hdeg, hc0⟩
    refine ⟨g.coeff 0, isUnit_iff_ne_zero.mpr hc0, (Polynomial.eq_C_of_natDegree_eq_zero hdeg).symm⟩

private theorem isCoprime_iff_gcd_isUnit {F : Type u} [Field F] [DecidableEq F]
    (g P : Polynomial F) :
    IsCoprime g P ↔ (EuclideanDomain.gcd g P).natDegree = 0 ∧
      (EuclideanDomain.gcd g P).coeff 0 ≠ 0 := by
  rw [← isUnit_poly_iff_natDegree_zero]
  constructor
  · rintro ⟨a, b, hab⟩
    have hd : EuclideanDomain.gcd g P ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left g P) a)
        (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right g P) b)
    exact isUnit_of_dvd_one hd
  · intro hu
    obtain ⟨u, hu_eq⟩ := hu
    have hbez : (u : Polynomial F) =
        g * EuclideanDomain.gcdA g P + P * EuclideanDomain.gcdB g P := by
      rw [hu_eq]
      exact EuclideanDomain.gcd_eq_gcd_ab g P
    refine ⟨(u⁻¹ : (Polynomial F)ˣ) * EuclideanDomain.gcdA g P,
      (u⁻¹ : (Polynomial F)ˣ) * EuclideanDomain.gcdB g P, ?_⟩
    calc (↑u⁻¹ * EuclideanDomain.gcdA g P) * g + (↑u⁻¹ * EuclideanDomain.gcdB g P) * P
        = ↑u⁻¹ * (g * EuclideanDomain.gcdA g P + P * EuclideanDomain.gcdB g P) := by ring
      _ = ↑u⁻¹ * (u : Polynomial F) := by rw [← hbez]
      _ = 1 := Units.inv_mul u

/-- The filter predicate defining `polyEulerTotient F P` coincides with `IsCoprime g P`. -/
theorem polyEulerTotient_coeff_iff (F : Type u) [Field F] [DecidableEq F]
    (P : Polynomial F) (c : Fin P.natDegree → F) :
    let g : Polynomial F := ∑ i : Fin P.natDegree, Polynomial.monomial i.val (c i)
    ((EuclideanDomain.gcd g P).natDegree = 0 ∧ (EuclideanDomain.gcd g P).coeff 0 ≠ 0) ↔
      IsCoprime g P :=
  (isCoprime_iff_gcd_isUnit _ P).symm

/-- Prime-power polynomial Euler totient: `Φ_q(P ^ e) = q ^ (e * deg P) - q ^ ((e - 1) * deg P)`
for irreducible `P ∈ F[X]` and `1 ≤ e`. -/
theorem polyEulerTotient_irred_pow (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {P : Polynomial F} (hP : Irreducible P) {e : ℕ} (he : 1 ≤ e) :
    polyEulerTotient F (P ^ e) =
      Fintype.card F ^ (e * P.natDegree) - Fintype.card F ^ ((e - 1) * P.natDegree) := by
  classical
  have hP0 : P ≠ 0 := hP.ne_zero
  have hP_deg : (P ^ e).natDegree = e * P.natDegree := Polynomial.natDegree_pow P e
  have hPdeg_pos : 1 ≤ P.natDegree := by
    by_contra hlt
    have h0 : P.natDegree = 0 := by omega
    have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc0 : P.coeff 0 ≠ 0 := fun h => hP0 (by rw [hC, h, map_zero])
    exact hP.not_isUnit ((isUnit_poly_iff_natDegree_zero P).mpr ⟨h0, hc0⟩)
  unfold polyEulerTotient
  let pred (c : Fin (P ^ e).natDegree → F) : Prop :=
    (EuclideanDomain.gcd (coeffVecToPoly c) (P ^ e)).natDegree = 0 ∧
      (EuclideanDomain.gcd (coeffVecToPoly c) (P ^ e)).coeff 0 ≠ 0
  have hpred_iff : ∀ c : Fin (P ^ e).natDegree → F, pred c ↔ ¬ P ∣ coeffVecToPoly c := fun c => by
    dsimp only [pred]
    rw [← isCoprime_iff_gcd_isUnit, IsCoprime.pow_right_iff (by omega : 0 < e)]
    rw [isCoprime_comm]
    exact hP.coprime_iff_not_dvd
  have hcomp : (Finset.univ.filter pred).card +
      (Finset.univ.filter fun c : Fin (P ^ e).natDegree → F => P ∣ coeffVecToPoly c).card =
      Fintype.card F ^ (e * P.natDegree) := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ) pred
    have htot : (Finset.univ : Finset (Fin (P ^ e).natDegree → F)).card =
        Fintype.card F ^ (e * P.natDegree) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hP_deg]
    rw [htot] at hpart
    rw [← hpart]
    congr 2
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpred_iff, not_not]
  have hdvd_card :
      (Finset.univ.filter fun c : Fin (P ^ e).natDegree → F => P ∣ coeffVecToPoly c).card =
        Fintype.card F ^ ((e - 1) * P.natDegree) := by
    have hcard_rhs : Fintype.card (Fin ((e - 1) * P.natDegree) → F) =
        Fintype.card F ^ ((e - 1) * P.natDegree) := by
      rw [Fintype.card_fun, Fintype.card_fin]
    have hdeg_add : P.natDegree + (e - 1) * P.natDegree = e * P.natDegree := by
      have heq : 1 + (e - 1) = e := by omega
      calc P.natDegree + (e - 1) * P.natDegree
          = (1 + (e - 1)) * P.natDegree := by ring
        _ = e * P.natDegree := by rw [heq]
    rw [← hcard_rhs, ← Finset.card_univ]
    have hmul_lt : ∀ a : Fin ((e - 1) * P.natDegree) → F,
        P * coeffVecToPoly a = 0 ∨ (P * coeffVecToPoly a).natDegree < (P ^ e).natDegree := by
      intro a
      by_cases ha0 : coeffVecToPoly a = 0
      · left
        simp [ha0]
      · right
        rw [Polynomial.natDegree_mul hP0 ha0, hP_deg]
        have hda := coeffVecToPoly_natDegree_lt a ha0
        omega
    symm
    refine Finset.card_bij
      (fun (a : Fin ((e - 1) * P.natDegree) → F) _ =>
        fun i : Fin (P ^ e).natDegree => (P * coeffVecToPoly a).coeff i.val)
      (fun a _ => ?_)
      (fun a₁ _ a₂ _ h => ?_)
      (fun c hc => ?_)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [coeffVecToPoly_of_natDegree_lt (hmul_lt a)]
      exact dvd_mul_right P _
    · have hmul_eq : P * coeffVecToPoly a₁ = P * coeffVecToPoly a₂ := by
        rw [← coeffVecToPoly_of_natDegree_lt (hmul_lt a₁),
          ← coeffVecToPoly_of_natDegree_lt (hmul_lt a₂)]
        congr 1
      exact coeffVecToPoly_injective (mul_left_cancel₀ hP0 hmul_eq)
    · obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hc).right
      have hq_lt : q = 0 ∨ q.natDegree < (e - 1) * P.natDegree := by
        by_cases hq0 : q = 0
        · left
          exact hq0
        · right
          have hc0 : coeffVecToPoly c ≠ 0 := by
            rw [hq]
            exact mul_ne_zero hP0 hq0
          have hdc := coeffVecToPoly_natDegree_lt c hc0
          rw [hq, Polynomial.natDegree_mul hP0 hq0, hP_deg] at hdc
          omega
      refine ⟨fun j => q.coeff j.val, Finset.mem_univ _, ?_⟩
      funext i
      rw [coeffVecToPoly_of_natDegree_lt hq_lt, ← hq, coeff_coeffVecToPoly, dite_eq_left i.isLt]
  have hgoal : (Finset.univ.filter fun c : Fin (P ^ e).natDegree → F =>
      let g : Polynomial F := ∑ i : Fin (P ^ e).natDegree, Polynomial.monomial i.val (c i)
      (EuclideanDomain.gcd g (P ^ e)).natDegree = 0 ∧
        (EuclideanDomain.gcd g (P ^ e)).coeff 0 ≠ 0).card =
      (Finset.univ.filter pred).card := by
    congr 1
  rw [hgoal]
  omega

private theorem modByMonic_eq_iff_dvd_sub {F : Type u} [Field F] {p q M : Polynomial F}
    (hM : M.Monic) : p %ₘ M = q %ₘ M ↔ M ∣ p - q := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hM, Polynomial.sub_modByMonic, sub_eq_zero]

private theorem isCoprime_modByMonic_iff {F : Type u} [Field F] (g M : Polynomial F) :
    IsCoprime g M ↔ IsCoprime (g %ₘ M) M := by
  have hdiv := Polynomial.modByMonic_add_div g M
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b + a * (g /ₘ M), ?_⟩
    calc a * (g %ₘ M) + (b + a * (g /ₘ M)) * M
        = a * (g %ₘ M + M * (g /ₘ M)) + b * M := by ring
      _ = a * g + b * M := by rw [hdiv]
      _ = 1 := hab
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b - a * (g /ₘ M), ?_⟩
    calc a * g + (b - a * (g /ₘ M)) * M
        = a * (g %ₘ M + M * (g /ₘ M)) + (b - a * (g /ₘ M)) * M := by rw [hdiv]
      _ = a * (g %ₘ M) + b * M := by ring
      _ = 1 := hab

private theorem modByMonic_natDegree_lt_or_zero {F : Type u} [Field F] (g M : Polynomial F)
    (hM : M.Monic) : g %ₘ M = 0 ∨ (g %ₘ M).natDegree < M.natDegree := by
  by_cases h0 : M.natDegree = 0
  · left
    have hM1 : M = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM h0
    simp [hM1]
  · right
    exact Polynomial.natDegree_modByMonic_lt g hM
      (fun h => h0 (by rw [h, Polynomial.natDegree_one]))

private theorem crt_poly_modByMonic {F : Type u} [Field F] {P Q : Polynomial F}
    (hP : P.Monic) (hQ : Q.Monic) (hcop : IsCoprime P Q)
    (c₁ : Fin P.natDegree → F) (c₂ : Fin Q.natDegree → F) :
    ∃ g : Polynomial F, (g = 0 ∨ g.natDegree < (P * Q).natDegree) ∧
      g %ₘ P = coeffVecToPoly c₁ ∧ g %ₘ Q = coeffVecToPoly c₂ := by
  obtain ⟨u, v, huv⟩ := hcop
  let g₀ : Polynomial F := coeffVecToPoly c₁ * (v * Q) + coeffVecToPoly c₂ * (u * P)
  let g : Polynomial F := g₀ %ₘ (P * Q)
  have h1PQ : P * Q ∣ g - g₀ := by
    have hdiv := Polynomial.modByMonic_add_div g₀ (P * Q)
    refine ⟨-(g₀ /ₘ (P * Q)), ?_⟩
    dsimp only [g]
    linear_combination hdiv
  have hdivP : P ∣ g - coeffVecToPoly c₁ := by
    have h2 : P ∣ g₀ - coeffVecToPoly c₁ := by
      refine ⟨coeffVecToPoly c₂ * u - coeffVecToPoly c₁ * u, ?_⟩
      dsimp only [g₀]
      linear_combination coeffVecToPoly c₁ * huv
    simpa using dvd_add (dvd_trans (dvd_mul_right P Q) h1PQ) h2
  have hdivQ : Q ∣ g - coeffVecToPoly c₂ := by
    have h2 : Q ∣ g₀ - coeffVecToPoly c₂ := by
      refine ⟨coeffVecToPoly c₁ * v - coeffVecToPoly c₂ * v, ?_⟩
      dsimp only [g₀]
      linear_combination coeffVecToPoly c₂ * huv
    simpa using dvd_add (dvd_trans (dvd_mul_left Q P) h1PQ) h2
  have hmod_self : ∀ {M : Polynomial F} (hM : M.Monic) (a : Fin M.natDegree → F),
      coeffVecToPoly a %ₘ M = coeffVecToPoly a := fun hM a => by
    by_cases h0 : coeffVecToPoly a = 0
    · rw [h0, Polynomial.zero_modByMonic]
    · exact (Polynomial.modByMonic_eq_self_iff hM).mpr (by
        rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hM.ne_zero]
        exact_mod_cast coeffVecToPoly_natDegree_lt a h0)
  refine ⟨g, modByMonic_natDegree_lt_or_zero g₀ (P * Q) (hP.mul hQ), ?_, ?_⟩
  · rw [(modByMonic_eq_iff_dvd_sub hP).mpr hdivP, hmod_self hP c₁]
  · rw [(modByMonic_eq_iff_dvd_sub hQ).mpr hdivQ, hmod_self hQ c₂]

private theorem polyEulerTotient_mul_coprime_of_monic (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] {P Q : Polynomial F} (hP : P.Monic) (hQ : Q.Monic) (hcop : IsCoprime P Q) :
    polyEulerTotient F (P * Q) = polyEulerTotient F P * polyEulerTotient F Q := by
  classical
  unfold polyEulerTotient
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun (c : Fin (P * Q).natDegree → F) _ =>
      (fun i : Fin P.natDegree => (coeffVecToPoly c %ₘ P).coeff i.val,
       fun j : Fin Q.natDegree => (coeffVecToPoly c %ₘ Q).coeff j.val))
    (fun c hc => ?_)
    (fun c₁ _ c₂ _ h => ?_)
    (fun p hp => ?_)
  · have hc_cop : IsCoprime (coeffVecToPoly c) (P * Q) :=
      (isCoprime_iff_gcd_isUnit _ _).mpr (Finset.mem_filter.mp hc).right
    have hmem : ∀ {M : Polynomial F} (hM : M.Monic), IsCoprime (coeffVecToPoly c) M →
        (fun i : Fin M.natDegree => (coeffVecToPoly c %ₘ M).coeff i.val) ∈
          Finset.univ.filter fun a : Fin M.natDegree → F =>
            let g : Polynomial F := ∑ i : Fin M.natDegree, Polynomial.monomial i.val (a i)
            (EuclideanDomain.gcd g M).natDegree = 0 ∧ (EuclideanDomain.gcd g M).coeff 0 ≠ 0 := by
      intro M hM hcM
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (EuclideanDomain.gcd (coeffVecToPoly _) M).natDegree = 0 ∧
        (EuclideanDomain.gcd (coeffVecToPoly _) M).coeff 0 ≠ 0
      rw [coeffVecToPoly_of_natDegree_lt (modByMonic_natDegree_lt_or_zero _ M hM)]
      exact (isCoprime_iff_gcd_isUnit _ M).mp ((isCoprime_modByMonic_iff _ M).mp hcM)
    exact Finset.mem_product.mpr ⟨hmem hP (IsCoprime.of_mul_right_left hc_cop),
      hmem hQ (IsCoprime.of_mul_right_right hc_cop)⟩
  · have hmod_eq : ∀ {M : Polynomial F} (hM : M.Monic) (a b : Polynomial F),
        (fun i : Fin M.natDegree => (a %ₘ M).coeff i.val) =
          (fun i : Fin M.natDegree => (b %ₘ M).coeff i.val) → a %ₘ M = b %ₘ M := by
      intro M hM a b heq
      rw [← coeffVecToPoly_of_natDegree_lt (modByMonic_natDegree_lt_or_zero a M hM),
        ← coeffVecToPoly_of_natDegree_lt (modByMonic_natDegree_lt_or_zero b M hM), heq]
    have hdPQ : P * Q ∣ coeffVecToPoly c₁ - coeffVecToPoly c₂ :=
      hcop.mul_dvd ((modByMonic_eq_iff_dvd_sub hP).mp (hmod_eq hP _ _ (congrArg Prod.fst h)))
        ((modByMonic_eq_iff_dvd_sub hQ).mp (hmod_eq hQ _ _ (congrArg Prod.snd h)))
    have hzero : coeffVecToPoly c₁ - coeffVecToPoly c₂ = 0 := by
      by_contra hne
      have hle : (P * Q).natDegree ≤ (coeffVecToPoly c₁ - coeffVecToPoly c₂).natDegree :=
        Polynomial.natDegree_le_of_dvd hdPQ hne
      have hsub : coeffVecToPoly c₁ - coeffVecToPoly c₂ =
          coeffVecToPoly (fun k => c₁ k - c₂ k) := by
        ext k
        simp only [Polynomial.coeff_sub, coeff_coeffVecToPoly]
        split_ifs <;> simp
      have hlt := coeffVecToPoly_natDegree_lt (fun k => c₁ k - c₂ k) (hsub ▸ hne)
      rw [← hsub] at hlt
      omega
    exact coeffVecToPoly_injective (sub_eq_zero.mp hzero)
  · rcases p with ⟨c₁, c₂⟩
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    have hc₁ : IsCoprime (coeffVecToPoly c₁) P := (isCoprime_iff_gcd_isUnit _ P).mpr hp.left.right
    have hc₂ : IsCoprime (coeffVecToPoly c₂) Q := (isCoprime_iff_gcd_isUnit _ Q).mpr hp.right.right
    obtain ⟨g, hg_deg, hmodP, hmodQ⟩ := crt_poly_modByMonic hP hQ hcop c₁ c₂
    let c : Fin (P * Q).natDegree → F := fun k => g.coeff k.val
    have hcg : coeffVecToPoly c = g := coeffVecToPoly_of_natDegree_lt hg_deg
    have hg_cop : IsCoprime g (P * Q) :=
      IsCoprime.mul_right ((isCoprime_modByMonic_iff g P).mpr (hmodP ▸ hc₁))
        ((isCoprime_modByMonic_iff g Q).mpr (hmodQ ▸ hc₂))
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change (EuclideanDomain.gcd (coeffVecToPoly c) (P * Q)).natDegree = 0 ∧
        (EuclideanDomain.gcd (coeffVecToPoly c) (P * Q)).coeff 0 ≠ 0
      rw [hcg]
      exact (isCoprime_iff_gcd_isUnit g (P * Q)).mp hg_cop
    · apply Prod.ext
      · funext i
        dsimp only
        rw [hcg, hmodP, coeff_coeffVecToPoly, dite_eq_left i.isLt]
      · funext j
        dsimp only
        rw [hcg, hmodQ, coeff_coeffVecToPoly, dite_eq_left j.isLt]

private theorem polyEulerTotient_zero (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    polyEulerTotient F 0 = 0 := by
  unfold polyEulerTotient
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _
  have hg : (∑ i : Fin (0 : Polynomial F).natDegree, Polynomial.monomial i.val (c i)) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hi := i.isLt
      simp only [Polynomial.natDegree_zero, Nat.not_lt_zero] at hi
  simp only [hg, EuclideanDomain.gcd_zero_left, Polynomial.coeff_zero, ne_eq, not_true_eq_false,
    and_false, not_false_eq_true]

private theorem polyEulerTotient_C_mul (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {a : F} (ha : a ≠ 0) (P : Polynomial F) :
    polyEulerTotient F (Polynomial.C a * P) = polyEulerTotient F P := by
  classical
  have hdeg : (Polynomial.C a * P).natDegree = P.natDegree := Polynomial.natDegree_C_mul ha
  have hcop_iff : ∀ g : Polynomial F, IsCoprime g (Polynomial.C a * P) ↔ IsCoprime g P := fun g =>
    ⟨IsCoprime.of_mul_right_right, fun h =>
      IsCoprime.mul_right
        ⟨0, Polynomial.C a⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ ha, map_one]⟩
        h⟩
  have hpoly : ∀ c : Fin (Polynomial.C a * P).natDegree → F,
      coeffVecToPoly (c ∘ (finCongr hdeg).symm) = coeffVecToPoly c := fun c => by
    unfold coeffVecToPoly
    exact Fintype.sum_equiv (finCongr hdeg).symm _ _ fun _ => rfl
  unfold polyEulerTotient
  refine Finset.card_bij
    (fun (c : Fin (Polynomial.C a * P).natDegree → F) _ => c ∘ (finCongr hdeg).symm)
    (fun c hc => ?_)
    (fun c₁ _ c₂ _ h => ?_)
    (fun c hc => ?_)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hc' : IsCoprime (coeffVecToPoly c) (Polynomial.C a * P) :=
      (isCoprime_iff_gcd_isUnit _ _).mpr (Finset.mem_filter.mp hc).right
    change (EuclideanDomain.gcd (coeffVecToPoly _) P).natDegree = 0 ∧
      (EuclideanDomain.gcd (coeffVecToPoly _) P).coeff 0 ≠ 0
    rw [hpoly c]
    exact (isCoprime_iff_gcd_isUnit _ P).mp ((hcop_iff _).mp hc')
  · funext i
    have hi := congrFun h (finCongr hdeg i)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hi
  · refine ⟨c ∘ finCongr hdeg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hc' : IsCoprime (coeffVecToPoly c) P :=
        (isCoprime_iff_gcd_isUnit _ P).mpr (Finset.mem_filter.mp hc).right
      have hpoly' : coeffVecToPoly (c ∘ finCongr hdeg) = coeffVecToPoly c := by
        unfold coeffVecToPoly
        exact Fintype.sum_equiv (finCongr hdeg) _ _ fun _ => rfl
      change (EuclideanDomain.gcd (coeffVecToPoly _) (Polynomial.C a * P)).natDegree = 0 ∧
        (EuclideanDomain.gcd (coeffVecToPoly _) (Polynomial.C a * P)).coeff 0 ≠ 0
      rw [hpoly']
      exact (isCoprime_iff_gcd_isUnit _ _).mp ((hcop_iff _).mpr hc')
    · funext i
      simp only [Function.comp_apply, Equiv.apply_symm_apply]

/-- Multiplicativity of `polyEulerTotient` on coprime polynomials:
`Φ_q(P * Q) = Φ_q(P) * Φ_q(Q)`. -/
theorem polyEulerTotient_mul_coprime (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {P Q : Polynomial F} (hcop : IsCoprime P Q) :
    polyEulerTotient F (P * Q) = polyEulerTotient F P * polyEulerTotient F Q := by
  by_cases hP0 : P = 0
  · simp [hP0, polyEulerTotient_zero]
  by_cases hQ0 : Q = 0
  · simp [hQ0, polyEulerTotient_zero]
  set a := P.leadingCoeff
  set b := Q.leadingCoeff
  have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hb : b ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  set P' : Polynomial F := Polynomial.C a⁻¹ * P
  set Q' : Polynomial F := Polynomial.C b⁻¹ * Q
  have hP'_mon : P'.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ ha]
  have hQ'_mon : Q'.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hb]
  have hP_eq : P = Polynomial.C a * P' := by
    simp only [P', ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  have hQ_eq : Q = Polynomial.C b * Q' := by
    simp only [Q', ← mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul]
  have hPQ_eq : P * Q = Polynomial.C (a * b) * (P' * Q') := by
    rw [hP_eq, hQ_eq, map_mul]; ring
  have hcop' : IsCoprime P' Q' := by
    rw [hP_eq, hQ_eq] at hcop
    exact hcop.of_mul_left_right.of_mul_right_right
  rw [hPQ_eq, polyEulerTotient_C_mul F (mul_ne_zero ha hb),
    polyEulerTotient_mul_coprime_of_monic F hP'_mon hQ'_mon hcop',
    hP_eq, hQ_eq, polyEulerTotient_C_mul F ha, polyEulerTotient_C_mul F hb]

/-- Predicate asserting that the `n`-step `|F|`-Frobenius orbit
`{α, α^q, …, α^(q^(n-1))}` of `α : E` is `F`-linearly independent. When `E / F` is
finite-dimensional and `n = Module.finrank F E`, this is equivalent to
`IsNormalBasisElem F α`. -/
@[expose] def IsFrobOrbitLinearIndependent (F : Type u) {E : Type v} [Field F] [Fintype F]
    [Field E] [Algebra F E] (n : ℕ) (α : E) : Prop :=
  LinearIndependent F (fun i : Fin n => α ^ (Fintype.card F ^ i.val))

/-- Computable decidability of `IsFrobOrbitLinearIndependent` via the Moore determinant. -/
instance instDecidableIsFrobOrbitLinearIndependent (F : Type u) {E : Type v} [Field F] [Fintype F]
    [Field E] [DecidableEq E] [Algebra F E] (n : ℕ) (α : E) :
    Decidable (IsFrobOrbitLinearIndependent F n α) :=
  decidable_of_iff
    ((oreMooreMatrix F (fun i : Fin n => α ^ (Fintype.card F ^ i.val))).det ≠ 0)
    (linearIndependent_iff_det_oreMooreMatrix_ne_zero F _).symm

/-- Predicate asserting that `α : E` generates an `F`-normal basis
`{α, α^q, …, α^(q^(n-1))}` of `E / F` (where `n = Module.finrank F E`), i.e., its
`|F|`-Frobenius orbit of length `Module.finrank F E` is `F`-linearly independent and spans `E`. -/
@[expose] def IsNormalBasisElem (F : Type u) {E : Type v} [Field F] [Fintype F]
    [Field E] [Algebra F E] (α : E) : Prop :=
  LinearIndependent F (fun i : Fin (Module.finrank F E) => α ^ (Fintype.card F ^ i.val)) ∧
  Submodule.span F
    (Set.range fun i : Fin (Module.finrank F E) => α ^ (Fintype.card F ^ i.val)) = ⊤

/-- Over a finite-dimensional extension `E / F`, `α : E` generates an `F`-normal basis if and
only if its `Module.finrank F E`-step `|F|`-Frobenius orbit is `F`-linearly independent. -/
theorem isNormalBasisElem_iff_isFrobOrbitLinearIndependent (F : Type u) {E : Type v}
    [Field F] [Fintype F] [Field E] [Algebra F E] [Module.Finite F E] (α : E) :
    IsNormalBasisElem F α ↔ IsFrobOrbitLinearIndependent F (Module.finrank F E) α := by
  constructor
  · exact And.left
  · intro hlin
    refine ⟨hlin, ?_⟩
    exact Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hlin).trans (Fintype.card_fin (Module.finrank F E)))

/-- Decidability of `IsNormalBasisElem` over a finite-dimensional extension via the Moore
determinant of the `Module.finrank F E`-step Frobenius orbit. -/
noncomputable instance instDecidableIsNormalBasisElem (F : Type u) {E : Type v} [Field F]
    [Fintype F] [Field E] [DecidableEq E] [Algebra F E] [Module.Finite F E] (α : E) :
    Decidable (IsNormalBasisElem F α) :=
  decidable_of_iff (IsFrobOrbitLinearIndependent F (Module.finrank F E) α)
    (isNormalBasisElem_iff_isFrobOrbitLinearIndependent F α).symm

/-- Frobenius `F`-linear endomorphism `x ↦ x ^ |F|` of `E`. -/
private def frobLinMap (F : Type u) (E : Type v) [Field F] [Fintype F] [Field E] [Algebra F E] :
    E →ₗ[F] E where
  toFun x := x ^ Fintype.card F
  map_add' x y := by simpa using frobPow_add F 1 x y
  map_smul' c x := by simpa using frobPow_smul F 1 c x

private theorem frobLinMap_pow_apply (F : Type u) (E : Type v) [Field F] [Fintype F]
    [Field E] [Algebra F E] (k : ℕ) (x : E) :
    ((frobLinMap F E) ^ k) x = x ^ (Fintype.card F ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change (frobLinMap F E) (((frobLinMap F E) ^ k) x) = _
    rw [ih]
    change (x ^ (Fintype.card F ^ k)) ^ Fintype.card F = _
    rw [← pow_mul, ← pow_succ]

/-- Action of `F[X]` on `E` by evaluating at the `q`-Frobenius endomorphism `frobLinMap F E`. -/
private noncomputable def frobAct (F : Type u) {E : Type v} [Field F] [Fintype F]
    [Field E] [Algebra F E] (g : Polynomial F) (x : E) : E :=
  (Polynomial.aeval (frobLinMap F E) g) x

private theorem frobAct_zero (F : Type u) {E : Type v} [Field F] [Fintype F]
    [Field E] [Algebra F E] (g : Polynomial F) :
    frobAct F g (0 : E) = 0 :=
  map_zero (Polynomial.aeval (frobLinMap F E) g)

private theorem frobAct_add (F : Type u) {E : Type v} [Field F] [Fintype F]
    [Field E] [Algebra F E] (g h : Polynomial F) (x : E) :
    frobAct F (g + h) x = frobAct F g x + frobAct F h x := by
  simp [frobAct]

private theorem frobAct_add_right (F : Type u) {E : Type v} [Field F] [Fintype F]
    [Field E] [Algebra F E] (g : Polynomial F) (x y : E) :
    frobAct F g (x + y) = frobAct F g x + frobAct F g y :=
  map_add (Polynomial.aeval (frobLinMap F E) g) x y

private theorem frobAct_mul (F : Type u) {E : Type v} [Field F] [Fintype F]
    [Field E] [Algebra F E] (g h : Polynomial F) (x : E) :
    frobAct F (g * h) x = frobAct F g (frobAct F h x) := by
  simp [frobAct]

private theorem frobAct_monomial (F : Type u) {E : Type v} [Field F] [Fintype F]
    [Field E] [Algebra F E] (k : ℕ) (c : F) (x : E) :
    frobAct F (Polynomial.monomial k c) x = c • x ^ (Fintype.card F ^ k) := by
  rw [frobAct, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X]
  change (algebraMap F (E →ₗ[F] E) c) (((frobLinMap F E) ^ k) x) = _
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, frobLinMap_pow_apply]
  rfl

private theorem frobAct_sum_range (F : Type u) {E : Type v} [Field F] [Fintype F]
    [Field E] [Algebra F E] (g : Polynomial F) (x : E) :
    frobAct F g x =
      ∑ k ∈ Finset.range (g.natDegree + 1), g.coeff k • x ^ (Fintype.card F ^ k) := by
  conv_lhs => rw [Polynomial.as_sum_range g]
  simp only [frobAct, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => frobAct_monomial F k (g.coeff k) x

private theorem frobAct_coeffVecToPoly (F : Type u) {E : Type v} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n : ℕ} (c : Fin n → F) (x : E) :
    frobAct F (coeffVecToPoly c) x = ∑ i : Fin n, c i • x ^ (Fintype.card F ^ i.val) := by
  unfold coeffVecToPoly
  simp only [frobAct, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => frobAct_monomial F i.val (c i) x

private theorem frobAct_X_pow_sub_one (F : Type u) (E : Type v) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (x : E) :
    frobAct F ((Polynomial.X : Polynomial F) ^ Module.finrank F E - 1) x = 0 := by
  let : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = Fintype.card F ^ Module.finrank F E :=
    Module.card_eq_pow_finrank (K := F) (V := E)
  rw [frobAct, map_sub, map_pow, Polynomial.aeval_X, map_one, LinearMap.sub_apply,
    frobLinMap_pow_apply, ← hcard]
  change x ^ Fintype.card E - x = 0
  rw [FiniteField.pow_card, sub_self]

private theorem exists_frobAct_ne_zero (F : Type u) (E : Type v) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {g : Polynomial F} (hg0 : g ≠ 0)
    (hgdeg : g.natDegree < Module.finrank F E) :
    ∃ x : E, frobAct F g x ≠ 0 := by
  classical
  let : Fintype E := Fintype.ofFinite E
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let G : Polynomial E :=
    ∑ k ∈ Finset.range (g.natDegree + 1),
      Polynomial.C (algebraMap F E (g.coeff k)) * Polynomial.X ^ (q ^ k)
  have hG_eval : ∀ x : E, G.eval x = frobAct F g x := fun x => by
    rw [frobAct_sum_range]
    change (Polynomial.evalRingHom x) G = _
    dsimp only [G]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
      Algebra.smul_def]
  have hG_coeff_top : G.coeff (q ^ g.natDegree) = algebraMap F E g.leadingCoeff := by
    dsimp only [G]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single g.natDegree]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one,
        Polynomial.leadingCoeff]
    · intro k _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right, mul_zero]
      intro hpow
      exact hne (Nat.pow_right_injective hq2 hpow).symm
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  have hG0 : G ≠ 0 := fun h0 => by
    have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
    have htop := hG_coeff_top
    rw [h0, Polynomial.coeff_zero] at htop
    exact hlc ((map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp htop.symm)
  have hG_deg : G.natDegree ≤ q ^ g.natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    dsimp only [G]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow_le : q ^ k ≤ q ^ g.natDegree := Nat.pow_le_pow_right (by omega) hk_le
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
  have hlt_card : G.roots.card < Fintype.card E := by
    have hcardE : Fintype.card E = q ^ Module.finrank F E :=
      Module.card_eq_pow_finrank (K := F) (V := E)
    have hpow_lt : q ^ g.natDegree < q ^ Module.finrank F E :=
      Nat.pow_lt_pow_right hq2 hgdeg
    calc G.roots.card ≤ G.natDegree := Polynomial.card_roots' G
      _ ≤ q ^ g.natDegree := hG_deg
      _ < q ^ Module.finrank F E := hpow_lt
      _ = Fintype.card E := hcardE.symm
  by_contra hall
  push Not at hall
  have hsub : (Finset.univ : Finset E) ⊆ G.roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hG0, Polynomial.IsRoot, hG_eval]
    exact hall x
  have hle : Fintype.card E ≤ G.roots.card := by
    calc Fintype.card E = (Finset.univ : Finset E).card := rfl
      _ ≤ G.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ G.roots.card := Multiset.toFinset_card_le G.roots
  omega

/-- Minimal monic `σ`-annihilator polynomial of `x : E`. -/
private theorem exists_minFrobAnn (F : Type u) (E : Type v) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (hn : 1 ≤ Module.finrank F E) (x : E) :
    ∃ m : Polynomial F, m.Monic ∧ ∀ g : Polynomial F, frobAct F g x = 0 ↔ m ∣ g := by
  classical
  let P_ann (d : ℕ) : Prop := ∃ g : Polynomial F, g.Monic ∧ g.natDegree = d ∧ frobAct F g x = 0
  have hex : ∃ d, P_ann d := by
    have hXn_monic : ((Polynomial.X : Polynomial F) ^ Module.finrank F E - 1).Monic :=
      Polynomial.monic_X_pow_sub_C 1 (by omega)
    exact ⟨_, _, hXn_monic, rfl, frobAct_X_pow_sub_one F E x⟩
  let d₀ := Nat.find hex
  obtain ⟨m, hm_monic, hm_deg, hm_ann⟩ := Nat.find_spec hex
  refine ⟨m, hm_monic, fun g => ⟨fun hg => ?_, fun ⟨q, hq⟩ => ?_⟩⟩
  · have hrem_ann : frobAct F (g %ₘ m) x = 0 := by
      have hdiv := Polynomial.modByMonic_add_div g m
      have h0 : frobAct F (g %ₘ m + m * (g /ₘ m)) x = 0 := by rw [hdiv]; exact hg
      have hmul0 : frobAct F (m * (g /ₘ m)) x = 0 := by
        rw [mul_comm, frobAct_mul, hm_ann]; exact map_zero _
      rw [frobAct_add, hmul0, add_zero] at h0
      exact h0
    have hrem0 : g %ₘ m = 0 := by
      by_contra hr0
      have hlt : (g %ₘ m).natDegree < d₀ := by
        dsimp only [d₀]
        rw [← hm_deg]
        exact Polynomial.natDegree_modByMonic_lt g hm_monic (fun h1 => by
          rw [h1, Polynomial.modByMonic_one] at hr0; exact hr0 rfl)
      let r' := Polynomial.C (g %ₘ m).leadingCoeff⁻¹ * (g %ₘ m)
      have hr'_monic : r'.Monic := by
        dsimp only [r']; rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hr0
      have hr'_deg : r'.natDegree = (g %ₘ m).natDegree :=
        Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hr0))
      have hr'_ann : frobAct F r' x = 0 := by
        dsimp only [r']
        rw [frobAct_mul, hrem_ann]
        exact map_zero _
      exact Nat.find_min hex hlt ⟨r', hr'_monic, hr'_deg, hr'_ann⟩
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hm_monic).mp hrem0
  · rw [hq, mul_comm, frobAct_mul, hm_ann]
    exact map_zero _

private theorem exists_monic_irreducible_factor {F : Type u} [Field F] {f : Polynomial F}
    (hf0 : f ≠ 0) (hf_nu : ¬ IsUnit f) :
    ∃ r : Polynomial F, r.Monic ∧ Irreducible r ∧ r ∣ f := by
  obtain ⟨r₀, hr₀_irred, hr₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hf_nu hf0
  let r : Polynomial F := Polynomial.C r₀.leadingCoeff⁻¹ * r₀
  have hlc_ne : r₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr₀_irred.ne_zero
  have hr_mon : r.Monic := by
    dsimp only [r]; rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hr₀_irred.ne_zero
  have hr_assoc : Associated r r₀ := by
    refine ⟨(Units.mk0 r₀.leadingCoeff hlc_ne).map
      (Polynomial.C : F →+* Polynomial F).toMonoidHom, ?_⟩
    dsimp only [r]
    change (Polynomial.C r₀.leadingCoeff⁻¹ * r₀) * Polynomial.C r₀.leadingCoeff = r₀
    rw [mul_comm (Polynomial.C r₀.leadingCoeff⁻¹) r₀, mul_assoc, ← map_mul,
      inv_mul_cancel₀ hlc_ne, map_one, mul_one]
  exact ⟨r, hr_mon, hr_assoc.symm.irreducible hr₀_irred, hr_assoc.dvd_iff_dvd_left.mpr hr₀_dvd⟩

private theorem exists_max_pow_dvd {F : Type u} [Field F] {P Q : Polynomial F}
    (hP_deg : 1 ≤ P.natDegree) (hQ0 : Q ≠ 0) :
    ∃ e : ℕ, P ^ e ∣ Q ∧ ¬ P ^ (e + 1) ∣ Q := by
  classical
  have hfin : ∃ k : ℕ, ¬ P ^ k ∣ Q := by
    refine ⟨Q.natDegree + 1, fun hdvd => ?_⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd hQ0
    rw [Polynomial.natDegree_pow P] at hle
    nlinarith
  let k := Nat.find hfin
  have hkspec : ¬ P ^ k ∣ Q := Nat.find_spec hfin
  have hk0 : k ≠ 0 := fun h0 => hkspec (by
    rw [h0, pow_zero]
    exact one_dvd Q)
  have hprev : P ^ (k - 1) ∣ Q := by
    by_contra hnot
    exact Nat.find_min hfin (by omega : k - 1 < k) hnot
  refine ⟨k - 1, hprev, ?_⟩
  have heq : k - 1 + 1 = k := by omega
  rw [heq]
  exact hkspec

private theorem exists_elem_with_minFrobAnn_prime_pow (F : Type u) (E : Type v) [Field F]
    [Fintype F] [Field E] [Finite E] [Algebra F E] (hn : 1 ≤ Module.finrank F E)
    {P : Polynomial F} (hP_monic : P.Monic) (hP_irred : Irreducible P) {e : ℕ} (he1 : 1 ≤ e)
    (hPe_dvd_H : P ^ e ∣ (Polynomial.X : Polynomial F) ^ Module.finrank F E - 1) :
    ∃ y₁ : E, ∀ g : Polynomial F, frobAct F g y₁ = 0 ↔ P ^ e ∣ g := by
  classical
  set n := Module.finrank F E
  set H : Polynomial F := (Polynomial.X : Polynomial F) ^ n - 1
  have hH_monic : H.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hH_deg : H.natDegree = n := by
    simpa [H] using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : F)
  have hP_deg_pos : 1 ≤ P.natDegree := by
    by_contra hlt
    have h0 : P.natDegree = 0 := by omega
    exact hP_irred.not_isUnit (by
      rw [Polynomial.eq_one_of_monic_natDegree_zero hP_monic h0]
      exact isUnit_one)
  have hP_dvd_H : P ∣ H := dvd_trans (dvd_pow_self P (by omega)) hPe_dvd_H
  obtain ⟨H', hH_eq⟩ := hP_dvd_H
  have hH'_ne : H' ≠ 0 := fun h0 => hH_monic.ne_zero (by rw [hH_eq, h0, mul_zero])
  have hH'_deg : H'.natDegree < n := by
    have hm := Polynomial.natDegree_mul hP_monic.ne_zero hH'_ne
    rw [← hH_eq, hH_deg] at hm
    omega
  obtain ⟨x, hx⟩ := exists_frobAct_ne_zero F E hH'_ne hH'_deg
  obtain ⟨mx, hmx_monic, hmx_iff⟩ := exists_minFrobAnn F E hn x
  have hmx_dvd_H : mx ∣ H := (hmx_iff H).mp (frobAct_X_pow_sub_one F E x)
  have hmx_ndvd_H' : ¬ mx ∣ H' := fun hd => hx ((hmx_iff H').mpr hd)
  have hPe_dvd_mx : P ^ e ∣ mx := by
    obtain ⟨a, hPa_dvd, hPa1_ndvd⟩ := exists_max_pow_dvd hP_deg_pos hmx_monic.ne_zero
    obtain ⟨mx', hmx_eq⟩ := hPa_dvd
    have hP_ndvd_mx' : ¬ P ∣ mx' := fun ⟨R, hR⟩ =>
      hPa1_ndvd ⟨R, by rw [hmx_eq, hR, pow_succ]; ring⟩
    have hcop_mx' : IsCoprime P mx' := hP_irred.coprime_iff_not_dvd.mpr hP_ndvd_mx'
    have hmx'_dvd_H' : mx' ∣ H' := by
      have hd1 : mx' ∣ P * H' := by
        rw [← hH_eq]
        exact dvd_trans ⟨P ^ a, by rw [hmx_eq, mul_comm]⟩ hmx_dvd_H
      exact hcop_mx'.symm.dvd_of_dvd_mul_left hd1
    by_contra hnot_e
    have ha_lt_e : a < e := by
      by_contra hge
      exact hnot_e (dvd_trans (pow_dvd_pow P (not_lt.mp hge)) ⟨mx', hmx_eq⟩)
    have hPa_dvd_H' : P ^ a ∣ H' := by
      obtain ⟨R, hR⟩ := hPe_dvd_H
      have h1 : P * H' = P * (P ^ (e - 1) * R) := by
        rw [← hH_eq, hR, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel he1]
      exact dvd_trans (pow_dvd_pow P (by omega : a ≤ e - 1))
        ⟨R, mul_left_cancel₀ hP_monic.ne_zero h1⟩
    exact hmx_ndvd_H' (hmx_eq ▸ hcop_mx'.pow_left.mul_dvd hPa_dvd_H' hmx'_dvd_H')
  obtain ⟨R, hR⟩ := hPe_dvd_mx
  have hR0 : R ≠ 0 := fun h0 => hmx_monic.ne_zero (by rw [hR, h0, mul_zero])
  refine ⟨frobAct F R x, fun g => ?_⟩
  rw [← frobAct_mul, hmx_iff, hR]
  constructor
  · intro ⟨T, hT⟩
    refine ⟨T, mul_left_cancel₀ hR0 ?_⟩
    calc R * g = g * R := mul_comm _ _
      _ = P ^ e * R * T := hT
      _ = R * (P ^ e * T) := by ring
  · intro ⟨T, hT⟩
    exact ⟨T, by rw [hT]; ring⟩

private theorem frobAct_ann_add_of_isCoprime {F : Type u} {E : Type v} [Field F] [Fintype F]
    [Field E] [Algebra F E] {A B : Polynomial F} (hcop : IsCoprime A B) {y₁ y₂ : E}
    (hy₁ : ∀ g : Polynomial F, frobAct F g y₁ = 0 ↔ A ∣ g)
    (hy₂ : ∀ g : Polynomial F, frobAct F g y₂ = 0 ↔ B ∣ g) :
    ∀ g : Polynomial F, frobAct F g (y₁ + y₂) = 0 ↔ A * B ∣ g := by
  intro g
  constructor
  · intro hg
    have hproj : ∀ {C : Polynomial F} {u v : E},
        frobAct F g (u + v) = 0 → frobAct F C v = 0 → frobAct F (g * C) u = 0 := by
      intro C u v huv hv
      have h0 : frobAct F C (frobAct F g (u + v)) = 0 := by
        rw [huv]
        exact frobAct_zero F C
      have hv0 : frobAct F (g * C) v = 0 := by
        rw [frobAct_mul, hv, frobAct_zero]
      rw [← frobAct_mul, show C * g = g * C from mul_comm _ _, frobAct_add_right,
        hv0, add_zero] at h0
      exact h0
    have hd1 : A ∣ g :=
      hcop.dvd_of_dvd_mul_right ((hy₁ _).mp (hproj hg ((hy₂ B).mpr dvd_rfl)))
    have hd2 : B ∣ g :=
      hcop.symm.dvd_of_dvd_mul_right
        ((hy₂ _).mp (hproj (add_comm y₁ y₂ ▸ hg) ((hy₁ A).mpr dvd_rfl)))
    exact hcop.mul_dvd hd1 hd2
  · intro ⟨T, hT⟩
    rw [hT, frobAct_add_right, (hy₁ _).mpr ⟨B * T, by ring⟩,
      (hy₂ _).mpr ⟨A * T, by ring⟩, add_zero]

private theorem exists_elem_with_minFrobAnn (F : Type u) (E : Type v) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (hn : 1 ≤ Module.finrank F E) :
    ∀ Q : Polynomial F, Q.Monic → Q ∣ (Polynomial.X : Polynomial F) ^ Module.finrank F E - 1 →
      ∃ y : E, ∀ g : Polynomial F, frobAct F g y = 0 ↔ Q ∣ g := by
  classical
  intro Q
  induction hdegQ : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | ind d ih =>
    intro hQ_monic hQ_dvd
    by_cases hd0 : d = 0
    · have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic (hdegQ ▸ hd0)
      subst hQ1
      refine ⟨0, fun g => ?_⟩
      simp [frobAct]
    · have hQ_nu : ¬ IsUnit Q := fun hu =>
        hd0 (hdegQ ▸ ((isUnit_poly_iff_natDegree_zero Q).mp hu).left)
      obtain ⟨P, hP_monic, hP_irred, hP_dvd⟩ :=
        exists_monic_irreducible_factor hQ_monic.ne_zero hQ_nu
      have hP_deg_pos : 1 ≤ P.natDegree := by
        by_contra hlt
        have h0 : P.natDegree = 0 := by omega
        exact hP_irred.not_isUnit (by
          rw [Polynomial.eq_one_of_monic_natDegree_zero hP_monic h0]
          exact isUnit_one)
      obtain ⟨e, hPe_dvd_Q, hPe1_ndvd_Q⟩ := exists_max_pow_dvd hP_deg_pos hQ_monic.ne_zero
      have he1 : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := by omega
        subst he0
        exact hPe1_ndvd_Q (by simpa using hP_dvd)
      obtain ⟨Q', hQ_eq⟩ := hPe_dvd_Q
      have hQ'_monic : Q'.Monic := by
        have hlc := congrArg Polynomial.leadingCoeff hQ_eq
        rw [hQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul, (hP_monic.pow e).leadingCoeff,
          one_mul] at hlc
        exact hlc.symm
      have hP_ndvd_Q' : ¬ P ∣ Q' := fun ⟨R, hR⟩ =>
        hPe1_ndvd_Q ⟨R, by rw [hQ_eq, hR, pow_succ]; ring⟩
      have hcop : IsCoprime (P ^ e) Q' :=
        (hP_irred.coprime_iff_not_dvd.mpr hP_ndvd_Q').pow_left
      obtain ⟨y₁, hy₁⟩ := exists_elem_with_minFrobAnn_prime_pow F E hn hP_monic hP_irred he1
        (dvd_trans ⟨Q', hQ_eq⟩ hQ_dvd)
      have hdegQ'_lt : Q'.natDegree < d := by
        have hm := Polynomial.natDegree_mul (hP_monic.pow e).ne_zero hQ'_monic.ne_zero
        rw [← hQ_eq, hdegQ, Polynomial.natDegree_pow P] at hm
        nlinarith
      obtain ⟨y₂, hy₂⟩ := ih Q'.natDegree hdegQ'_lt Q' rfl hQ'_monic
        (dvd_trans ⟨P ^ e, by rw [hQ_eq, mul_comm]⟩ hQ_dvd)
      exact ⟨y₁ + y₂, fun g => hQ_eq ▸ frobAct_ann_add_of_isCoprime hcop hy₁ hy₂ g⟩

private theorem isNormalBasisElem_frobAct_iff_isCoprime (F : Type u) {E : Type v}
    [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    {α₀ : E}
    (hα₀ : ∀ g : Polynomial F,
      frobAct F g α₀ = 0 ↔ ((Polynomial.X : Polynomial F) ^ Module.finrank F E - 1) ∣ g)
    (c : Fin (Module.finrank F E) → F) :
    IsNormalBasisElem F (frobAct F (coeffVecToPoly c) α₀) ↔
      IsCoprime (coeffVecToPoly c) ((Polynomial.X : Polynomial F) ^ Module.finrank F E - 1) := by
  classical
  let n := Module.finrank F E
  let H : Polynomial F := (Polynomial.X : Polynomial F) ^ n - 1
  have hn : 1 ≤ n := Module.finrank_pos
  have hH_monic : H.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hH_deg : H.natDegree = n := by
    simpa [H] using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : F)
  rw [isNormalBasisElem_iff_isFrobOrbitLinearIndependent]
  unfold IsFrobOrbitLinearIndependent
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hlin
    by_contra hncop
    have hnu : ¬ IsUnit (EuclideanDomain.gcd (coeffVecToPoly c) H) := fun hu =>
      hncop ((isCoprime_iff_gcd_isUnit _ _).mpr ((isUnit_poly_iff_natDegree_zero _).mp hu))
    set d := EuclideanDomain.gcd (coeffVecToPoly c) H
    have hd0 : d ≠ 0 := fun h0 =>
      hH_monic.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right _ _))
    have hd_deg : 1 ≤ d.natDegree := by
      by_contra hlt
      have h0 : d.natDegree = 0 := by omega
      have hc0 : d.coeff 0 ≠ 0 := fun h =>
        hd0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h, map_zero])
      exact hnu ((isUnit_poly_iff_natDegree_zero d).mpr ⟨h0, hc0⟩)
    obtain ⟨h, hh⟩ := EuclideanDomain.gcd_dvd_right (coeffVecToPoly c) H
    have hh0 : h ≠ 0 := fun h0 => hH_monic.ne_zero (by rw [hh, h0, mul_zero])
    have hh_deg : h.natDegree < n := by
      have hm := Polynomial.natDegree_mul hd0 hh0
      rw [← hh, hH_deg] at hm
      omega
    let a : Fin n → F := fun i => h.coeff i.val
    have ha_poly : coeffVecToPoly a = h := coeffVecToPoly_of_natDegree_lt (Or.inr hh_deg)
    have ha_rel : ∑ i : Fin n,
        a i • (frobAct F (coeffVecToPoly c) α₀) ^ (Fintype.card F ^ i.val) = 0 := by
      rw [← frobAct_coeffVecToPoly, ha_poly, ← frobAct_mul, hα₀]
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left (coeffVecToPoly c) H
      refine ⟨q, ?_⟩
      calc h * coeffVecToPoly c = h * (d * q) := by rw [hq]
        _ = (d * h) * q := by ring
        _ = H * q := by rw [← hh]
    have ha0 := hlin a ha_rel
    apply hh0
    rw [← ha_poly]
    have : a = 0 := funext ha0
    simp [coeffVecToPoly, this]
  · intro hcop a ha_rel i
    rw [← frobAct_coeffVecToPoly] at ha_rel
    have hdvd : H ∣ coeffVecToPoly a * coeffVecToPoly c := by
      rw [← hα₀, frobAct_mul]
      exact ha_rel
    have hdvd_a : H ∣ coeffVecToPoly a := hcop.symm.dvd_of_dvd_mul_right hdvd
    have ha0 : coeffVecToPoly a = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd_a hne
      have hlt := coeffVecToPoly_natDegree_lt a hne
      omega
    have hc := congrArg (fun p : Polynomial F => p.coeff i.val) ha0
    simpa [coeff_coeffVecToPoly, i.isLt] using hc

/-- Hensel–Ore exact normal-basis enumeration theorem: for every finite field extension `E / F`
of degree `n = finrank F E`, the number of normal-basis generators in `E` equals
`Φ_q(X ^ n - 1) ≥ 1`. -/
theorem card_normalBasisElems_eq_polyEulerTotient (F : Type u) (E : Type v)
    [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] :
    (Finset.univ.filter (IsNormalBasisElem F (E := E))).card =
      polyEulerTotient F ((Polynomial.X : Polynomial F) ^ Module.finrank F E - 1) ∧
    1 ≤ polyEulerTotient F ((Polynomial.X : Polynomial F) ^ Module.finrank F E - 1) := by
  classical
  have hn : 1 ≤ Module.finrank F E := Module.finrank_pos
  set n := Module.finrank F E
  set H : Polynomial F := (Polynomial.X : Polynomial F) ^ n - 1
  have hH_monic : H.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hH_deg : H.natDegree = n := by
    simpa [H] using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : F)
  obtain ⟨α₀, hα₀⟩ := exists_elem_with_minFrobAnn F E hn H hH_monic dvd_rfl
  let Φ : (Fin n → F) → E := fun c => frobAct F (coeffVecToPoly c) α₀
  have hΦ_inj : Function.Injective Φ := by
    intro c₁ c₂ h
    have hdiff : frobAct F (coeffVecToPoly c₁ - coeffVecToPoly c₂) α₀ = 0 := by
      have := congrArg (fun x => x - frobAct F (coeffVecToPoly c₂) α₀) h
      simpa [Φ, frobAct] using this
    have hdvd : H ∣ coeffVecToPoly c₁ - coeffVecToPoly c₂ := (hα₀ _).mp hdiff
    have hzero : coeffVecToPoly c₁ - coeffVecToPoly c₂ = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      have hsub : coeffVecToPoly c₁ - coeffVecToPoly c₂ =
          coeffVecToPoly (fun i => c₁ i - c₂ i) := by
        ext k
        simp only [Polynomial.coeff_sub, coeff_coeffVecToPoly]
        split_ifs <;> simp
      have hlt := coeffVecToPoly_natDegree_lt (fun i => c₁ i - c₂ i) (hsub ▸ hne)
      rw [← hsub] at hlt
      omega
    exact coeffVecToPoly_injective (sub_eq_zero.mp hzero)
  have hcard_eq : Fintype.card (Fin n → F) = Fintype.card E := by
    rw [Fintype.card_fun, Fintype.card_fin, Module.card_eq_pow_finrank (K := F) (V := E)]
  have hΦ_bij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard_eq⟩
  have hΦ_nb_iff : ∀ c : Fin n → F, IsNormalBasisElem F (Φ c) ↔ IsCoprime (coeffVecToPoly c) H :=
    fun c => isNormalBasisElem_frobAct_iff_isCoprime F hα₀ c
  have hcount : (Finset.univ.filter (IsNormalBasisElem F (E := E))).card =
      polyEulerTotient F H := by
    unfold polyEulerTotient
    symm
    refine Finset.card_bij
      (fun (c : Fin H.natDegree → F) _ => Φ (fun i => c (Fin.cast hH_deg.symm i)))
      (fun c hc => ?_)
      (fun c₁ _ c₂ _ h => ?_)
      (fun α hα => ?_)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (hΦ_nb_iff _).mpr ?_⟩
      have hcop := (isCoprime_iff_gcd_isUnit _ H).mpr (Finset.mem_filter.mp hc).right
      have heq : coeffVecToPoly (fun i : Fin n => c (Fin.cast hH_deg.symm i)) =
          ∑ i : Fin H.natDegree, Polynomial.monomial i.val (c i) := by
        unfold coeffVecToPoly
        exact Fintype.sum_equiv (Fin.castOrderIso hH_deg).symm.toEquiv _ _ fun _ => rfl
      rwa [heq]
    · have hc' := hΦ_inj h
      funext i
      have hi := congrFun hc' (Fin.cast hH_deg i)
      simpa using hi
    · obtain ⟨c, rfl⟩ := hΦ_bij.surjective α
      have hcop := (hΦ_nb_iff c).mp (Finset.mem_filter.mp hα).right
      refine ⟨fun i : Fin H.natDegree => c (Fin.cast hH_deg i),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have heq : (∑ i : Fin H.natDegree, Polynomial.monomial i.val (c (Fin.cast hH_deg i))) =
            coeffVecToPoly c := by
          unfold coeffVecToPoly
          exact Fintype.sum_equiv (Fin.castOrderIso hH_deg).toEquiv _ _ fun _ => rfl
        rw [heq]
        exact (isCoprime_iff_gcd_isUnit _ H).mp hcop
      · congr 1
  have hpos : 1 ≤ (Finset.univ.filter (IsNormalBasisElem F (E := E))).card := by
    refine Finset.card_pos.mpr ⟨α₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    let c1 : Fin n → F := fun i => if i.val = 0 then 1 else 0
    have hc1 : coeffVecToPoly c1 = 1 := by
      ext k
      rw [coeff_coeffVecToPoly, Polynomial.coeff_one]
      by_cases hk0 : k = 0
      · subst hk0
        simp [c1, show 0 < n by omega]
      · by_cases hk : k < n
        · simp [c1, hk, hk0]
        · simp [hk, hk0]
    have hΦ1 : Φ c1 = α₀ := by
      change frobAct F (coeffVecToPoly c1) α₀ = α₀
      rw [hc1, frobAct, map_one]
      rfl
    rw [← hΦ1, hΦ_nb_iff, hc1]
    exact isCoprime_one_left
  exact ⟨hcount, hcount ▸ hpos⟩

/-- Modular prime-power specialization of Hensel–Ore normal-basis enumeration:
when `CharP F p` (`p` prime) and `finrank F E = p ^ a`, there are exactly
`|F| ^ (p ^ a) - |F| ^ (p ^ a - 1)` normal-basis generators in `E`. -/
theorem card_normalBasisElems_char_pow (F : Type u) (E : Type v)
    [Field F] [Fintype F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    {p a : ℕ} (hp : Nat.Prime p) [CharP F p] (hdeg : Module.finrank F E = p ^ a) :
    (Finset.univ.filter (IsNormalBasisElem F (E := E))).card =
      Fintype.card F ^ (p ^ a) - Fintype.card F ^ (p ^ a - 1) := by
  classical
  have hpa : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
  have hmain := (card_normalBasisElems_eq_polyEulerTotient F E).left
  rw [hmain, hdeg]
  have : Fact p.Prime := ⟨hp⟩
  have hpow : (Polynomial.X : Polynomial F) ^ (p ^ a) - 1 = (Polynomial.X - 1) ^ (p ^ a) := by
    have hadd := add_pow_char_pow (R := Polynomial F) (p := p) (n := a) (Polynomial.X - 1) 1
    rw [sub_add_cancel, one_pow] at hadd
    exact (eq_sub_of_add_eq hadd.symm).symm
  have hX1 : (Polynomial.X - 1 : Polynomial F) = Polynomial.X - Polynomial.C 1 := by simp
  rw [hpow, hX1, polyEulerTotient_irred_pow F (Polynomial.irreducible_X_sub_C 1) hpa,
    Polynomial.natDegree_X_sub_C, mul_one, mul_one]

end PolyTotientAndNormalBasis

/-! ### 4. Gauss–Dedekind Möbius irreducible count and M. O. Rabin's (1980) irreducibility test -/

/-- Canonical embedding of degree-`< d` coefficient tuples into monic degree-`d` polynomials. -/
@[expose] noncomputable def monicPolyOfCoeffs (F : Type u) [Semiring F] (d : ℕ) :
    (Fin d → F) ↪ Polynomial F where
  toFun c := Polynomial.X ^ d + ∑ i : Fin d, Polynomial.monomial i.val (c i)
  inj' c₁ c₂ h := funext fun i => by
    have hc := congrArg (fun p : Polynomial F => p.coeff i.val) h
    have hcoeff : ∀ c : Fin d → F,
        (Polynomial.X ^ d + ∑ j : Fin d, Polynomial.monomial j.val (c j)).coeff i.val = c i := by
      intro c
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right i.isLt.ne, zero_add,
        Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
      · simp [Polynomial.coeff_monomial]
      · intro j _ hne
        have hne' : j.val ≠ i.val := fun h => hne (Fin.ext h)
        simp [Polynomial.coeff_monomial, hne']
      · intro h; exact absurd (Finset.mem_univ i) h
    simpa only [hcoeff] using hc

/-- Finite set of all monic irreducible polynomials of degree `d` over a finite field `F`. -/
@[expose] noncomputable def monicIrredOfDeg (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) : Finset (Polynomial F) :=
  if d = 0 then ∅
  else
    (Finset.univ.filter fun c : Fin d → F =>
      let f : Polynomial F := Polynomial.X ^ d + ∑ i : Fin d, Polynomial.monomial i.val (c i)
      ∀ k : Fin d, 1 ≤ k.val → ∀ a : Fin k.val → F,
        let g : Polynomial F :=
          Polynomial.X ^ k.val + ∑ j : Fin k.val, Polynomial.monomial j.val (a j)
        ∃ j : Fin k.val, (f %ₘ g).coeff j.val ≠ 0).map (monicPolyOfCoeffs F d)

section GaussRabin

private theorem monicPolyOfCoeffs_monic {F : Type u} [Semiring F] (d : ℕ) (c : Fin d → F) :
    (monicPolyOfCoeffs F d c).Monic := by
  change (Polynomial.X ^ d + coeffVecToPoly c).Monic
  by_cases h0 : coeffVecToPoly c = 0
  · rw [h0, add_zero]; exact Polynomial.monic_X_pow d
  · refine (Polynomial.monic_X_pow d).add_of_left ?_
    by_cases hnt : Nontrivial F
    · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_X_pow]
      exact_mod_cast coeffVecToPoly_natDegree_lt c h0
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact absurd (Subsingleton.elim _ _) h0

private theorem monicPolyOfCoeffs_natDegree {F : Type u} [Semiring F] [Nontrivial F]
    (d : ℕ) (c : Fin d → F) :
    (monicPolyOfCoeffs F d c).natDegree = d := by
  change (Polynomial.X ^ d + coeffVecToPoly c).natDegree = d
  by_cases h0 : coeffVecToPoly c = 0
  · rw [h0, add_zero, Polynomial.natDegree_X_pow]
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow d
    · rw [Polynomial.natDegree_X_pow]
      exact coeffVecToPoly_natDegree_lt c h0

private theorem eq_monicPolyOfCoeffs {F : Type u} [Semiring F] {d : ℕ} {f : Polynomial F}
    (hf : f.Monic) (hdeg : f.natDegree = d) :
    f = monicPolyOfCoeffs F d (fun i => f.coeff i.val) := by
  ext k
  change f.coeff k = (Polynomial.X ^ d + coeffVecToPoly (fun i : Fin d => f.coeff i.val)).coeff k
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_coeffVecToPoly]
  by_cases hk : k < d
  · rw [ite_eq_right hk.ne, dite_eq_left hk, zero_add]
  · by_cases hkeq : k = d
    · subst hkeq
      rw [ite_eq_left rfl, dite_eq_right hk, add_zero, ← hdeg]
      exact hf.leadingCoeff
    · rw [ite_eq_right hkeq, dite_eq_right hk, add_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Membership in `monicIrredOfDeg F d` characterizes monic irreducible polynomials of degree
`d`. -/
theorem mem_monicIrredOfDeg_iff (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (f : Polynomial F) :
    f ∈ monicIrredOfDeg F d ↔ f.Monic ∧ f.natDegree = d ∧ Irreducible f := by
  unfold monicIrredOfDeg
  by_cases hd : d = 0
  · subst hd
    simp only [↓reduceIte, Finset.notMem_empty, false_iff, not_and]
    intro hf hdeg hirr
    exact hirr.not_isUnit
      (by rw [Polynomial.eq_one_of_monic_natDegree_zero hf hdeg]; exact isUnit_one)
  · rw [ite_eq_right hd, Finset.mem_map]
    constructor
    · rintro ⟨c, hc, rfl⟩
      have hmon : (monicPolyOfCoeffs F d c).Monic := monicPolyOfCoeffs_monic d c
      have hdeg : (monicPolyOfCoeffs F d c).natDegree = d := monicPolyOfCoeffs_natDegree d c
      refine ⟨hmon, hdeg, ?_⟩
      have hcond := (Finset.mem_filter.mp hc).right
      refine ⟨fun hu => hd (hdeg ▸ ((isUnit_poly_iff_natDegree_zero _).mp hu).left), ?_⟩
      intro p q hpq
      have hp0 : p ≠ 0 := fun h0 => hmon.ne_zero (by rw [hpq, h0, zero_mul])
      have hq0 : q ≠ 0 := fun h0 => hmon.ne_zero (by rw [hpq, h0, mul_zero])
      have hsum := Polynomial.natDegree_mul hp0 hq0
      rw [← hpq, hdeg] at hsum
      by_cases hpdeg : p.natDegree = 0
      · left
        exact (isUnit_poly_iff_natDegree_zero p).mpr ⟨hpdeg, fun h0 =>
          hp0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hpdeg, h0, map_zero])⟩
      · by_cases hqdeg : q.natDegree = 0
        · right
          exact (isUnit_poly_iff_natDegree_zero q).mpr ⟨hqdeg, fun h0 =>
            hq0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg, h0, map_zero])⟩
        · exfalso
          have hplt : p.natDegree < d := by omega
          let g := Polynomial.C p.leadingCoeff⁻¹ * p
          have hg_mon : g.Monic := by
            dsimp only [g]; rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hp0
          have hg_deg : g.natDegree = p.natDegree :=
            Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0))
          have hg_eq : g = monicPolyOfCoeffs F p.natDegree (fun j => g.coeff j.val) :=
            eq_monicPolyOfCoeffs hg_mon hg_deg
          obtain ⟨j, hj⟩ := hcond ⟨p.natDegree, hplt⟩ (Nat.pos_of_ne_zero hpdeg)
            (fun j => g.coeff j.val)
          have hdvd : g ∣ monicPolyOfCoeffs F d c := by
            refine ⟨Polynomial.C p.leadingCoeff * q, ?_⟩
            dsimp only [g]
            rw [hpq]
            have hinv : Polynomial.C p.leadingCoeff⁻¹ * Polynomial.C p.leadingCoeff = 1 := by
              rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp0), map_one]
            calc p * q = 1 * (p * q) := (one_mul _).symm
              _ = (Polynomial.C p.leadingCoeff⁻¹ * Polynomial.C p.leadingCoeff) * (p * q) := by
                  rw [hinv]
              _ = Polynomial.C p.leadingCoeff⁻¹ * p * (Polynomial.C p.leadingCoeff * q) := by ring
          have hrem0 : monicPolyOfCoeffs F d c %ₘ g = 0 :=
            (Polynomial.modByMonic_eq_zero_iff_dvd hg_mon).mpr hdvd
          change (monicPolyOfCoeffs F d c %ₘ monicPolyOfCoeffs F p.natDegree
            (fun j => g.coeff j.val)).coeff j.val ≠ 0 at hj
          rw [← hg_eq, hrem0, Polynomial.coeff_zero] at hj
          exact hj rfl
    · rintro ⟨hf, hdeg, hirr⟩
      refine ⟨fun i => f.coeff i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (eq_monicPolyOfCoeffs hf hdeg).symm⟩
      dsimp only
      intro k hk a
      let g : Polynomial F := monicPolyOfCoeffs F k.val a
      have hg_mon : g.Monic := monicPolyOfCoeffs_monic k.val a
      have hg_deg : g.natDegree = k.val := monicPolyOfCoeffs_natDegree k.val a
      have hrem_ne : f %ₘ g ≠ 0 := by
        intro hrem0
        have hdvd : g ∣ f := (Polynomial.modByMonic_eq_zero_iff_dvd hg_mon).mp hrem0
        obtain ⟨q, hq⟩ := hdvd
        rcases hirr.isUnit_or_isUnit hq with hgu | hqu
        · have := ((isUnit_poly_iff_natDegree_zero g).mp hgu).left
          omega
        · have hq0 : q ≠ 0 := hqu.ne_zero
          have hqdeg := ((isUnit_poly_iff_natDegree_zero q).mp hqu).left
          have hm := Polynomial.natDegree_mul hg_mon.ne_zero hq0
          rw [← hq, hdeg, hg_deg, hqdeg, add_zero] at hm
          exact (ne_of_lt k.isLt) hm.symm
      have hrem_deg : (f %ₘ g).natDegree < k.val := by
        rw [← hg_deg]
        exact Polynomial.natDegree_modByMonic_lt f hg_mon (fun h1 => by
          have := congrArg Polynomial.natDegree h1
          rw [hg_deg, Polynomial.natDegree_one] at this
          omega)
      have hfeq : (Polynomial.X ^ d + ∑ i : Fin d, Polynomial.monomial i.val (f.coeff i.val)) = f :=
        (eq_monicPolyOfCoeffs hf hdeg).symm
      refine ⟨⟨(f %ₘ g).natDegree, hrem_deg⟩, ?_⟩
      change ((Polynomial.X ^ d +
          ∑ i : Fin d, Polynomial.monomial i.val (f.coeff i.val)) %ₘ g).coeff
        (f %ₘ g).natDegree ≠ 0
      rw [hfeq]
      exact Polynomial.leadingCoeff_ne_zero.mpr hrem_ne

private theorem eq_of_monic_dvd_squarefree_of_irred_dvd {F : Type u} [Field F]
    {G P : Polynomial F} (hG_mon : G.Monic) (hP_mon : P.Monic) (hG_sq : Squarefree G)
    (hP_dvd : P ∣ G)
    (hirred : ∀ r : Polynomial F, r.Monic → Irreducible r → r ∣ G → r ∣ P) :
    G = P := by
  obtain ⟨Q, hGQ⟩ := hP_dvd
  have hQ_monic : Q.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hGQ
    rw [hG_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hP_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQ_one : Q = 1 := by
    by_contra hne1
    have hQ_nu : ¬ IsUnit Q := fun hu =>
      hne1 (Polynomial.eq_one_of_monic_natDegree_zero hQ_monic
        ((isUnit_poly_iff_natDegree_zero Q).mp hu).left)
    obtain ⟨r, hr_mon, hr_irred, hr_dvd_Q⟩ :=
      exists_monic_irreducible_factor hQ_monic.ne_zero hQ_nu
    have hr_dvd_G : r ∣ G := dvd_trans hr_dvd_Q ⟨P, by rw [hGQ, mul_comm]⟩
    have hr_dvd_P : r ∣ P := hirred r hr_mon hr_irred hr_dvd_G
    exact hr_irred.not_isUnit (hG_sq r (by rw [hGQ]; exact mul_dvd_mul hr_dvd_P hr_dvd_Q))
  rw [hGQ, hQ_one, mul_one]

/-- Gauss–Dedekind exact factorization: `X ^ (q ^ n) - X` equals the product of all monic
irreducible polynomials over `F` whose degree divides `n`. -/
theorem X_pow_card_pow_sub_X_eq_prod (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.X : Polynomial F) ^ (Fintype.card F ^ n) - Polynomial.X =
      ∏ d ∈ n.divisors, ∏ f ∈ monicIrredOfDeg F d, f := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  set G : Polynomial F := (Polynomial.X : Polynomial F) ^ (q ^ n) - Polynomial.X
  have hqn_gt : 1 < q ^ n := lt_of_lt_of_le (by omega : 1 < q) (Nat.le_self_pow (by omega) q)
  have hG_monic : G.Monic := by
    refine (Polynomial.monic_X_pow (q ^ n)).sub_of_left ?_
    rw [Polynomial.degree_X, Polynomial.degree_X_pow]
    exact_mod_cast hqn_gt
  have hG_sqfree : Squarefree G := by
    obtain ⟨p, m, _, hchar, hcard⟩ := finiteField_card_eq_prime_pow F
    have : CharP F p := hchar
    have hderiv : G.derivative = -1 := by
      dsimp only [G]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
      have hdvd_p : p ∣ q ^ n := by
        dsimp only [q]
        rw [hcard, ← pow_mul]
        exact dvd_pow_self p (Nat.mul_ne_zero m.ne_zero (by omega))
      have hcast0 : ((q ^ n : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F p _).mpr hdvd_p
      rw [hcast0, map_zero, zero_mul, zero_sub]
    intro r hr
    obtain ⟨k, hk⟩ := hr
    have hr_dvd_deriv : r ∣ G.derivative := by
      have hd := congrArg Polynomial.derivative hk
      rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at hd
      refine ⟨(r.derivative + r.derivative) * k + r * k.derivative, ?_⟩
      rw [hd]; ring
    rw [hderiv] at hr_dvd_deriv
    exact isUnit_of_dvd_one (dvd_neg.mp hr_dvd_deriv)
  set P : Polynomial F := ∏ d ∈ n.divisors, ∏ f ∈ monicIrredOfDeg F d, f
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun d _ =>
      Polynomial.monic_prod_of_monic _ _ fun f hf => ((mem_monicIrredOfDeg_iff F d f).mp hf).left
  have hcop_irred : ∀ {d₁ d₂ : ℕ} {f₁ f₂ : Polynomial F},
      f₁ ∈ monicIrredOfDeg F d₁ → f₂ ∈ monicIrredOfDeg F d₂ → f₁ ≠ f₂ → IsCoprime f₁ f₂ := by
    intro d₁ d₂ f₁ f₂ hf₁ hf₂ hne
    obtain ⟨hm₁, _, hi₁⟩ := (mem_monicIrredOfDeg_iff F d₁ f₁).mp hf₁
    obtain ⟨hm₂, _, hi₂⟩ := (mem_monicIrredOfDeg_iff F d₂ f₂).mp hf₂
    refine hi₁.coprime_iff_not_dvd.mpr fun hdvd => hne ?_
    obtain ⟨u, hu⟩ := hdvd
    rcases hi₂.isUnit_or_isUnit hu with h1u | huu
    · exact absurd h1u hi₁.not_isUnit
    · exact Polynomial.eq_of_monic_of_associated hm₁ hm₂ ⟨huu.unit, hu.symm⟩
  have hP_dvd_G : P ∣ G := by
    let S : Finset (Polynomial F) := n.divisors.biUnion (monicIrredOfDeg F)
    have hdisj : (n.divisors : Set ℕ).PairwiseDisjoint (monicIrredOfDeg F) := by
      intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      have h1 := ((mem_monicIrredOfDeg_iff F d₁ f).mp hf₁).right.left
      have h2 := ((mem_monicIrredOfDeg_iff F d₂ f).mp hf₂).right.left
      exact hne (h1.symm.trans h2)
    have hP_eq : P = ∏ f ∈ S, f := (Finset.prod_biUnion hdisj).symm
    rw [hP_eq]
    refine Finset.prod_dvd_of_coprime ?_ fun f hf => ?_
    · intro f₁ hf₁ f₂ hf₂ hne
      obtain ⟨d₁, _, hmem₁⟩ := Finset.mem_biUnion.mp hf₁
      obtain ⟨d₂, _, hmem₂⟩ := Finset.mem_biUnion.mp hf₂
      exact hcop_irred hmem₁ hmem₂ hne
    · obtain ⟨d, hd, hmem⟩ := Finset.mem_biUnion.mp hf
      obtain ⟨_, hdeg, hirr⟩ := (mem_monicIrredOfDeg_iff F d f).mp hmem
      have h := hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp
        (hdeg.symm ▸ (Nat.mem_divisors.mp hd).left)
      rwa [Nat.card_eq_fintype_card] at h
  exact eq_of_monic_dvd_squarefree_of_irred_dvd hG_monic hP_monic hG_sqfree hP_dvd_G
    fun r hr_mon hr_irred hr_dvd_G => by
      have hdeg_dvd : r.natDegree ∣ n :=
        hr_irred.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr
          (by rwa [Nat.card_eq_fintype_card])
      have hr_mem : r ∈ monicIrredOfDeg F r.natDegree :=
        (mem_monicIrredOfDeg_iff F r.natDegree r).mpr ⟨hr_mon, rfl, hr_irred⟩
      have hd_mem : r.natDegree ∈ n.divisors := Nat.mem_divisors.mpr ⟨hdeg_dvd, by omega⟩
      exact dvd_trans (Finset.dvd_prod_of_mem (f := id) hr_mem)
        (Finset.dvd_prod_of_mem (f := fun d => ∏ f ∈ monicIrredOfDeg F d, f) hd_mem)

/-- Gauss–Dedekind Möbius formula for the number of monic irreducible polynomials of degree `n`
over a finite field `F` (using Mathlib's `ArithmeticFunction.moebius`), together with positivity
`1 ≤ (monicIrredOfDeg F n).card`. -/
theorem mul_card_monicIrredOfDeg_eq_sum_moebius (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (hn : 1 ≤ n) :
    (n : ℤ) * ((monicIrredOfDeg F n).card : ℤ) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * (Fintype.card F : ℤ) ^ d ∧
    1 ≤ (monicIrredOfDeg F n).card := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hdeg_sum : ∀ {m : ℕ}, 1 ≤ m →
      (q : ℤ) ^ m = ∑ k ∈ m.divisors, (k : ℤ) * ((monicIrredOfDeg F k).card : ℤ) := by
    intro m hm
    have hfac := X_pow_card_pow_sub_X_eq_prod F hm
    have hqm_gt : 1 < q ^ m := lt_of_lt_of_le (by omega : 1 < q) (Nat.le_self_pow (by omega) q)
    have hlhs_deg : ((Polynomial.X : Polynomial F) ^ (q ^ m) - Polynomial.X).natDegree = q ^ m := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow _
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hqm_gt
    have hrhs_deg : (∏ d ∈ m.divisors, ∏ f ∈ monicIrredOfDeg F d, f).natDegree =
        ∑ d ∈ m.divisors, d * (monicIrredOfDeg F d).card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun d _ =>
        Polynomial.monic_prod_of_monic _ _ fun f hf =>
          ((mem_monicIrredOfDeg_iff F d f).mp hf).left)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun f hf =>
        ((mem_monicIrredOfDeg_iff F d f).mp hf).left)]
      have hcongr : ∑ f ∈ monicIrredOfDeg F d, f.natDegree =
          ∑ _ ∈ monicIrredOfDeg F d, d :=
        Finset.sum_congr rfl fun f hf => ((mem_monicIrredOfDeg_iff F d f).mp hf).right.left
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    have hnat : q ^ m = ∑ d ∈ m.divisors, d * (monicIrredOfDeg F d).card := by
      rw [← hlhs_deg, hfac, hrhs_deg]
    exact_mod_cast hnat
  have hmoeb : (n : ℤ) * ((monicIrredOfDeg F n).card : ℤ) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * (q : ℤ) ^ d := by
    have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
      (f := fun k => (k : ℤ) * ((monicIrredOfDeg F k).card : ℤ))
      (g := fun k => (q : ℤ) ^ k)).mp (fun m hm => (hdeg_sum hm).symm) n hn
    simpa only [Int.cast_id,
      Nat.sum_divisorsAntidiagonal' (f := fun a b => ArithmeticFunction.moebius a * (q : ℤ) ^ b)]
      using hinv.symm
  have hpos : 1 ≤ (monicIrredOfDeg F n).card := by
    have hmu_bound : ∀ m : ℕ, -1 ≤ ArithmeticFunction.moebius m := fun m => by
      rcases ArithmeticFunction.moebius_eq_or m with h | h | h <;> omega
    have hsplit : ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * (q : ℤ) ^ d =
        (q : ℤ) ^ n +
          ∑ d ∈ n.divisors.erase n, ArithmeticFunction.moebius (n / d) * (q : ℤ) ^ d := by
      rw [← Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩),
        Nat.div_self (by omega), ArithmeticFunction.moebius_apply_one, one_mul]
    have hrest_ge : -(∑ k ∈ Finset.range n, (q : ℤ) ^ k) ≤
        ∑ d ∈ n.divisors.erase n, ArithmeticFunction.moebius (n / d) * (q : ℤ) ^ d := by
      have h1 : -(∑ d ∈ n.divisors.erase n, (q : ℤ) ^ d) ≤
          ∑ d ∈ n.divisors.erase n, ArithmeticFunction.moebius (n / d) * (q : ℤ) ^ d := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun d _ => ?_
        have hqpow : (0 : ℤ) ≤ (q : ℤ) ^ d := by positivity
        have hm := hmu_bound (n / d)
        nlinarith
      have h2 : ∑ d ∈ n.divisors.erase n, (q : ℤ) ^ d ≤ ∑ k ∈ Finset.range n, (q : ℤ) ^ k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun k _ _ => by positivity)
        have hne := (Finset.mem_erase.mp hd).left
        have hle :=
          Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).right).left
        exact Finset.mem_range.mpr (lt_of_le_of_ne hle hne)
      linarith
    have hgeom : (∑ k ∈ Finset.range n, (q : ℤ) ^ k) < (q : ℤ) ^ n := by
      have hmul : ((q : ℤ) - 1) * ∑ k ∈ Finset.range n, (q : ℤ) ^ k = (q : ℤ) ^ n - 1 := by
        have := mul_geom_sum (q : ℤ) n
        linarith
      have hq1 : (1 : ℤ) ≤ (q : ℤ) - 1 := by omega
      have hnn : (0 : ℤ) ≤ ∑ k ∈ Finset.range n, (q : ℤ) ^ k :=
        Finset.sum_nonneg fun k _ => by positivity
      nlinarith
    have hpos_int : (0 : ℤ) < (n : ℤ) * ((monicIrredOfDeg F n).card : ℤ) := by
      rw [hmoeb, hsplit]; linarith
    by_contra h0
    have hz : (monicIrredOfDeg F n).card = 0 := by omega
    rw [hz, Nat.cast_zero, mul_zero] at hpos_int
    exact lt_irrefl 0 hpos_int
  exact ⟨hmoeb, hpos⟩

/-- M. O. Rabin's (1980) deterministic irreducibility criterion over finite fields [Rabin1980b]:
a polynomial `f ∈ F[X]` is irreducible if and only if `1 ≤ f.natDegree`,
`f ∣ X ^ (|F| ^ deg f) - X`, and `IsCoprime f (X ^ (|F| ^ (deg f / p)) - X)` for every prime
divisor `p` of `f.natDegree`. -/
theorem rabin_irreducible_iff (F : Type u) [Field F] [Fintype F] {f : Polynomial F} :
    Irreducible f ↔
      1 ≤ f.natDegree ∧
      f ∣ ((Polynomial.X : Polynomial F) ^ (Fintype.card F ^ f.natDegree) - Polynomial.X) ∧
      ∀ p ∈ f.natDegree.primeFactors,
        IsCoprime f
          ((Polynomial.X : Polynomial F) ^ (Fintype.card F ^ (f.natDegree / p)) -
            Polynomial.X) := by
  set n := f.natDegree
  constructor
  · intro hirr
    have hiff := Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime.mp hirr
    rw [Nat.card_eq_fintype_card] at hiff
    refine ⟨hiff.left, hiff.right.left, fun p hp => ?_⟩
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    exact hiff.right.right (n / p) (Nat.div_dvd_of_dvd hp_dvd)
      (Nat.div_lt_self hiff.left hp_pr.one_lt).ne
  · rintro ⟨hn, hdvd, hcop_primes⟩
    rw [Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime,
      Nat.card_eq_fintype_card]
    refine ⟨hn, hdvd, fun m hm hne => ?_⟩
    have hq_ne1 : n / m ≠ 1 := fun h1 => by
      have hmul := Nat.mul_div_cancel' hm
      rw [h1, mul_one] at hmul
      exact hne hmul
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hq_ne1
    have hp_dvd_n : p ∣ n := dvd_trans hp_dvd (Nat.div_dvd_of_dvd hm)
    have hp_n : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd_n, by omega⟩
    have hm_dvd_np : m ∣ n / p := by
      obtain ⟨a, ha⟩ := hp_dvd
      have hn_eq : n = m * (p * a) := by rw [← ha, Nat.mul_div_cancel' hm]
      refine ⟨a, ?_⟩
      rw [hn_eq, show m * (p * a) = p * (m * a) by ring, Nat.mul_div_cancel_left _ hp_pr.pos]
    have hdvd_sub :
        ((Polynomial.X : Polynomial F) ^ (Fintype.card F ^ m) - Polynomial.X) ∣
          ((Polynomial.X : Polynomial F) ^ (Fintype.card F ^ (n / p)) - Polynomial.X) :=
      dvd_pow_pow_sub_self_of_dvd hm_dvd_np
    obtain ⟨u, v, huv⟩ := hcop_primes p hp_n
    obtain ⟨w, hw⟩ := hdvd_sub
    exact ⟨u, v * w, by rw [← huv, hw]; ring⟩

end GaussRabin

/-! ### 5. Stickelberger (1897), Carlitz `mod 8` (1953), and Swan (1962) trinomial discriminants -/

section DiscAndStickelberger

private theorem discr_eq_sign_mul_resultant {R : Type u} [CommRing R] [Nontrivial R]
    {f : Polynomial R} (hf : f.Monic) (hn : 1 ≤ f.natDegree) :
    f.discr = (-1 : R) ^ (f.natDegree * (f.natDegree - 1) / 2) *
      Polynomial.resultant f f.derivative f.natDegree (f.natDegree - 1) := by
  have hdeg : 0 < f.degree := by
    rw [Polynomial.degree_eq_natDegree hf.ne_zero]
    exact_mod_cast hn
  rw [Polynomial.resultant_deriv hdeg, hf.leadingCoeff, mul_one, ← mul_assoc, ← mul_pow,
    mul_neg_one, neg_neg, one_pow, one_mul]

private theorem discr_one {R : Type u} [CommRing R] :
    (1 : Polynomial R).discr = 1 := by
  simpa using Polynomial.discr_C (1 : R)

private theorem discr_map_of_monic {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) {f : Polynomial R} (hf : f.Monic) :
    (f.map φ).discr = φ f.discr := by
  by_cases hnt : Nontrivial S
  · have : Nontrivial R := RingHom.domain_nontrivial φ
    by_cases hdeg0 : f.natDegree = 0
    · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hdeg0
      rw [hf1, Polynomial.map_one, discr_one, discr_one, map_one]
    · have hpos : 1 ≤ f.natDegree := by omega
      have hfm : (f.map φ).Monic := hf.map φ
      have hdeg : (f.map φ).natDegree = f.natDegree := hf.natDegree_map φ
      rw [discr_eq_sign_mul_resultant hfm (hdeg.symm ▸ hpos),
        discr_eq_sign_mul_resultant hf hpos, hdeg, Polynomial.derivative_map, map_mul, map_pow,
        map_neg, map_one, Polynomial.resultant_map_map]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

private theorem resultant_prod_X_sub_C_derivative {K : Type v} [Field K] {n : ℕ} (α : Fin n → K) :
    let f : Polynomial K := ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))
    Polynomial.resultant f f.derivative n (n - 1) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
  classical
  intro f
  have hf_deg : f.natDegree = n := by
    dsimp only [f]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (α i))]
    simp [Finset.sum_const]
  have hderiv_le : f.derivative.natDegree ≤ n - 1 := by
    have := Polynomial.natDegree_derivative_le f
    omega
  have hres_prod : Polynomial.resultant f f.derivative f.natDegree (n - 1) =
      ∏ i : Fin n, Polynomial.resultant (Polynomial.X - Polynomial.C (α i)) f.derivative
        (Polynomial.X - Polynomial.C (α i)).natDegree (n - 1) := by
    dsimp only [f]
    refine Polynomial.resultant_prod_left Finset.univ
      (fun i => Polynomial.X - Polynomial.C (α i)) f.derivative (n - 1) ?_ hderiv_le
    simp [Polynomial.leadingCoeff_X_sub_C]
  conv_lhs => arg 3; rw [← hf_deg]
  rw [hres_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.natDegree_X_sub_C,
    Polynomial.resultant_X_sub_C_left f.derivative (n - 1) (α i) hderiv_le]
  have hderiv_f : f.derivative =
      ∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (α j)) := by
    simp only [f, Polynomial.derivative_prod_finset, Polynomial.derivative_X_sub_C, mul_one]
  rw [hderiv_f]
  change (Polynomial.evalRingHom (α i)) _ = _
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_prod]
    exact Finset.prod_congr rfl fun j _ => by simp [Polynomial.coe_evalRingHom]
  · intro k _ hki
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩)
      (by simp [Polynomial.coe_evalRingHom])
  · exact fun h => absurd (Finset.mem_univ i) h

private theorem ne_fin_prod_eq_lt_union_gt (n : ℕ) :
    let ltSet : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.fst < p.snd
    let gtSet : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.snd < p.fst
    let neSet : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.fst ≠ p.snd
    neSet = ltSet ∪ gtSet ∧ Disjoint ltSet gtSet ∧ gtSet = ltSet.image Prod.swap := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt
  · exact Finset.disjoint_left.mpr fun p hp1 hp2 =>
      lt_asymm (Finset.mem_filter.mp hp1).right (Finset.mem_filter.mp hp2).right
  · ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    exact ⟨fun h => ⟨j, i, h, rfl, rfl⟩, fun ⟨_, _, hab, h1, h2⟩ => h1 ▸ h2 ▸ hab⟩

private theorem card_lt_fin_prod (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n => p.fst < p.snd).card = n * (n - 1) / 2 := by
  let ltSet : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.fst < p.snd
  let neSet : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.fst ≠ p.snd
  obtain ⟨hne_union, hlt_gt_disj, hgt_eq_image⟩ := ne_fin_prod_eq_lt_union_gt n
  have h2 : 2 * ltSet.card = neSet.card := by
    dsimp only [ltSet, neSet]
    rw [hne_union, Finset.card_union_of_disjoint hlt_gt_disj, hgt_eq_image,
      Finset.card_image_of_injective _ Prod.swap_injective, two_mul]
  have hne_card : neSet.card = n * (n - 1) := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n))) (fun p : Fin n × Fin n => p.fst ≠ p.snd)
    have hdiag_eq : (Finset.univ.filter fun p : Fin n × Fin n => ¬ p.fst ≠ p.snd) =
        Finset.univ.image (fun i : Fin n => (i, i)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_image,
        Prod.mk.injEq]
      exact ⟨fun h => ⟨i, rfl, h⟩, fun ⟨_, h1, h2⟩ => h1.symm.trans h2⟩
    rw [hdiag_eq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).left),
      Finset.card_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hpart
    have hmul : n * (n - 1) + n = n * n := by
      cases n with
      | zero => simp
      | succ m => simp [Nat.mul_succ]
    change neSet.card + n = n * n at hpart
    omega
  change ltSet.card = n * (n - 1) / 2
  omega

private theorem discr_eq_det_vandermonde_sq {K : Type v} [Field K] {n : ℕ}
    (α : Fin n → K) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))).discr =
      (Matrix.vandermonde α).det ^ 2 := by
  classical
  set f : Polynomial K := ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))
  have hf_mon : f.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (α i)
  have hf_deg : f.natDegree = n := by
    dsimp only [f]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (α i))]
    simp [Finset.sum_const]
  by_cases hn0 : n = 0
  · subst hn0
    have hf1 : f = 1 := by simp [f]
    rw [hf1, discr_one]
    simp
  let ltSet : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.fst < p.snd
  let gtSet : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.snd < p.fst
  let neSet : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.fst ≠ p.snd
  obtain ⟨hne_union, hlt_gt_disj, hgt_eq_image⟩ := ne_fin_prod_eq_lt_union_gt n
  have hprod_ne : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (α i - α j)) =
      ∏ p ∈ neSet, (α p.fst - α p.snd) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ => (p.fst, p.snd))
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).right).left.symm⟩)
      (fun p₁ _ p₂ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
      (fun p hp => ⟨⟨p.fst, p.snd⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).right.symm, Finset.mem_univ _⟩⟩, rfl⟩)
      (fun _ _ => rfl)
  have hgt_prod : (∏ p ∈ gtSet, (α p.fst - α p.snd)) =
      ∏ p ∈ ltSet, (α p.snd - α p.fst) := by
    dsimp only [gtSet, ltSet]
    rw [hgt_eq_image, Finset.prod_image fun _ _ _ _ h => Prod.swap_injective h]
    rfl
  have hlt_prod : (∏ p ∈ ltSet, (α p.fst - α p.snd)) =
      (-1 : K) ^ ltSet.card * ∏ p ∈ ltSet, (α p.snd - α p.fst) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ => by ring
  have hlt_card : ltSet.card = n * (n - 1) / 2 := card_lt_fin_prod n
  have hvm : (Matrix.vandermonde α).det = ∏ p ∈ ltSet, (α p.snd - α p.fst) := by
    rw [Matrix.det_vandermonde, Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ => (p.fst, p.snd))
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).right⟩)
      (fun p₁ _ p₂ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
      (fun p hp => ⟨⟨p.fst, p.snd⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_Ioi.mpr (Finset.mem_filter.mp hp).right⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [discr_eq_sign_mul_resultant hf_mon (by omega), hf_deg, resultant_prod_X_sub_C_derivative α,
    hprod_ne]
  dsimp only [neSet]
  rw [hne_union, Finset.prod_union hlt_gt_disj]
  change (-1 : K) ^ (n * (n - 1) / 2) *
      ((∏ p ∈ ltSet, (α p.fst - α p.snd)) * ∏ p ∈ gtSet, (α p.fst - α p.snd)) = _
  rw [hgt_prod, hlt_prod, hlt_card, hvm]
  have hsign : (-1 : K) ^ (n * (n - 1) / 2) * (-1 : K) ^ (n * (n - 1) / 2) = 1 := by
    rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
  calc (-1 : K) ^ (n * (n - 1) / 2) *
        ((-1 : K) ^ (n * (n - 1) / 2) * (∏ p ∈ ltSet, (α p.snd - α p.fst)) *
          ∏ p ∈ ltSet, (α p.snd - α p.fst))
      = ((-1 : K) ^ (n * (n - 1) / 2) * (-1 : K) ^ (n * (n - 1) / 2)) *
          (∏ p ∈ ltSet, (α p.snd - α p.fst)) ^ 2 := by ring
    _ = (∏ p ∈ ltSet, (α p.snd - α p.fst)) ^ 2 := by rw [hsign, one_mul]

private theorem prod_multiset_ofList_map_eq_fin {α R : Type*} [CommMonoid R]
    (l : List α) (g : α → R) :
    ((Multiset.ofList l).map g).prod = ∏ i : Fin l.length, g (l.get i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [Multiset.map_coe, Multiset.prod_coe, List.map_cons, List.prod_cons,
      List.length_cons, Fin.prod_univ_succ, List.get_eq_getElem, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    congr 1

private theorem det_vandermonde_append {K : Type v} [CommRing K] {m n : ℕ}
    (α : Fin m → K) (β : Fin n → K) :
    (Matrix.vandermonde (Fin.append α β)).det =
      (Matrix.vandermonde α).det * (Matrix.vandermonde β).det *
        ∏ i : Fin m, ∏ j : Fin n, (β j - α i) := by
  let γ : Fin (m + n) → K := Fin.append α β
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_add]
  have h1 : (∏ i : Fin m, ∏ k ∈ Finset.Ioi (Fin.castAdd n i), (γ k - γ (Fin.castAdd n i))) =
      (∏ i : Fin m, ∏ i' ∈ Finset.Ioi i, (α i' - α i)) *
        ∏ i : Fin m, ∏ j : Fin n, (β j - α i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hsplit : Finset.Ioi (Fin.castAdd n i) =
        (Finset.Ioi i).image (Fin.castAdd n) ∪ Finset.univ.image (Fin.natAdd m) := by
      ext k
      simp only [Finset.mem_Ioi, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Fin.lt_def, Fin.val_castAdd]
      constructor
      · intro hk
        by_cases hkm : k.val < m
        · left
          exact ⟨⟨k.val, hkm⟩, hk, Fin.ext rfl⟩
        · right
          have hklt := k.isLt
          exact ⟨⟨k.val - m, by omega⟩, Fin.ext (by simp; omega)⟩
      · rintro (⟨i', hi', rfl⟩ | ⟨j, rfl⟩)
        · exact hi'
        · simp only [Fin.val_natAdd]
          have := i.isLt
          omega
    have hdisj : Disjoint ((Finset.Ioi i).image (Fin.castAdd n))
        (Finset.univ.image (Fin.natAdd m)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hk1
      obtain ⟨j, _, h⟩ := Finset.mem_image.mp hk2
      have hv := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      have := i'.isLt
      omega
    rw [hsplit, Finset.prod_union hdisj,
      Finset.prod_image (fun _ _ _ _ h => Fin.castAdd_injective m n h),
      Finset.prod_image (fun _ _ _ _ h => Fin.natAdd_injective n m h)]
    simp [γ]
  have h2 : (∏ j : Fin n, ∏ k ∈ Finset.Ioi (Fin.natAdd m j), (γ k - γ (Fin.natAdd m j))) =
      ∏ j : Fin n, ∏ j' ∈ Finset.Ioi j, (β j' - β j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    have himg : Finset.Ioi (Fin.natAdd m j) = (Finset.Ioi j).image (Fin.natAdd m) := by
      ext k
      simp only [Finset.mem_Ioi, Finset.mem_image, Fin.lt_def, Fin.val_natAdd]
      constructor
      · intro hk
        have hklt : k.val < m + n := k.isLt
        have hjlt : j.val < n := j.isLt
        exact ⟨⟨k.val - m, by omega⟩, by dsimp only; omega, Fin.ext (by simp; omega)⟩
      · rintro ⟨j', hj', rfl⟩
        simp only [Fin.val_natAdd]
        omega
    rw [himg, Finset.prod_image (fun _ _ _ _ h => Fin.natAdd_injective n m h)]
    simp [γ]
  rw [h1, h2]
  ring

private theorem discr_mul_of_splits {K : Type v} [Field K] {f g : Polynomial K}
    (hf : f.Monic) (hg : g.Monic) (hfs : f.Splits) (hgs : g.Splits) :
    (f * g).discr =
      f.discr * g.discr *
        (Polynomial.resultant f g f.natDegree g.natDegree) ^ 2 := by
  classical
  have hf_eq : f = (f.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
    hfs.eq_prod_roots_of_monic hf
  have hg_eq : g = (g.roots.map fun b => Polynomial.X - Polynomial.C b).prod :=
    hgs.eq_prod_roots_of_monic hg
  obtain ⟨lf, hlf⟩ := Quotient.exists_rep f.roots
  obtain ⟨lg, hlg⟩ := Quotient.exists_rep g.roots
  set m := lf.length
  set n := lg.length
  let α : Fin m → K := fun i => lf.get i
  let β : Fin n → K := fun j => lg.get j
  have hf_prod : f = ∏ i : Fin m, (Polynomial.X - Polynomial.C (α i)) := by
    rw [hf_eq, ← hlf]
    exact prod_multiset_ofList_map_eq_fin lf (fun a => Polynomial.X - Polynomial.C a)
  have hg_prod : g = ∏ j : Fin n, (Polynomial.X - Polynomial.C (β j)) := by
    rw [hg_eq, ← hlg]
    exact prod_multiset_ofList_map_eq_fin lg (fun b => Polynomial.X - Polynomial.C b)
  let γ : Fin (m + n) → K := Fin.append α β
  have hfg_prod : f * g = ∏ k : Fin (m + n), (Polynomial.X - Polynomial.C (γ k)) := by
    rw [hf_prod, hg_prod, Fin.prod_univ_add]
    simp [γ]
  rw [hfg_prod, discr_eq_det_vandermonde_sq, hf_prod, discr_eq_det_vandermonde_sq,
    hg_prod, discr_eq_det_vandermonde_sq]
  have hres_eq : Polynomial.resultant
      (∏ i : Fin m, (Polynomial.X - Polynomial.C (α i)))
      (∏ j : Fin n, (Polynomial.X - Polynomial.C (β j)))
      (∏ i : Fin m, (Polynomial.X - Polynomial.C (α i))).natDegree
      (∏ j : Fin n, (Polynomial.X - Polynomial.C (β j))).natDegree =
      ∏ i : Fin m, ∏ j : Fin n, (α i - β j) := by
    rw [← hf_prod, ← hg_prod, Polynomial.resultant_eq_prod_roots_sub f g hf hg hfs hgs,
      ← hlf, ← hlg]
    have hprod_fin : ∀ (l₁ l₂ : List K),
        ((Multiset.ofList l₁ ×ˢ Multiset.ofList l₂).map fun ij => ij.fst - ij.snd).prod =
          ∏ i : Fin l₁.length, ∏ j : Fin l₂.length, (l₁.get i - l₂.get j) := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp
      | cons a l₁ ih =>
        simp only [Multiset.coe_product, Multiset.map_coe, Multiset.prod_coe, List.product_cons,
          List.map_append, List.prod_append, List.length_cons, Fin.prod_univ_succ,
          List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
          List.getElem_cons_succ]
        congr 1
        · simp [List.map_map, Function.comp_def]
        · simpa [Multiset.coe_product, Multiset.map_coe, Multiset.prod_coe] using ih
    exact hprod_fin lf lg
  rw [hres_eq, det_vandermonde_append α β, mul_pow, mul_pow]
  congr 1
  have h1 : (∏ i : Fin m, ∏ j : Fin n, (β j - α i)) =
      ∏ i : Fin m, (-1 : K) ^ n * ∏ j : Fin n, (α i - β j) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc : (-1 : K) ^ n = ∏ _ : Fin n, (-1 : K) := by simp
    rw [hc, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ => by ring
  rw [h1, Finset.prod_mul_distrib, mul_pow, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul, ← pow_mul, show n * (m * 2) = 2 * (n * m) by ring, pow_mul,
    neg_one_sq, one_pow, one_mul]

private theorem trinomial_monic {R : Type u} [CommRing R] {n k : ℕ} (hkn : k < n) (a b : R) :
    ((Polynomial.X : Polynomial R) ^ n + Polynomial.C a * Polynomial.X ^ k +
      Polynomial.C b).Monic := by
  by_cases hnt : Nontrivial R
  · have hfeq : (Polynomial.X : Polynomial R) ^ n + Polynomial.C a * Polynomial.X ^ k +
        Polynomial.C b =
        Polynomial.X ^ n + (Polynomial.C a * Polynomial.X ^ k + Polynomial.C b) := by ring
    rw [hfeq]
    refine (Polynomial.monic_X_pow n).add_of_left ?_
    have h1 : (Polynomial.C a * (Polynomial.X : Polynomial R) ^ k).degree ≤ k := by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      have hc : (Polynomial.C a).degree ≤ 0 := Polynomial.degree_C_le
      have hx : ((Polynomial.X : Polynomial R) ^ k).degree ≤ k := Polynomial.degree_X_pow_le k
      simpa using add_le_add hc hx
    have h2 : (Polynomial.C b : Polynomial R).degree ≤ k :=
      Polynomial.degree_C_le.trans (by exact_mod_cast (Nat.zero_le k))
    rw [Polynomial.degree_X_pow n]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (lt_of_le_of_lt (max_le h1 h2) (by exact_mod_cast hkn))
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

private theorem trinomial_natDegree {R : Type u} [CommRing R] [Nontrivial R] {n k : ℕ}
    (hkn : k < n) (a b : R) :
    ((Polynomial.X : Polynomial R) ^ n + Polynomial.C a * Polynomial.X ^ k +
      Polynomial.C b).natDegree = n := by
  have h1 : (Polynomial.C a * (Polynomial.X : Polynomial R) ^ k +
      Polynomial.C b).natDegree < n := by
    have ha : (Polynomial.C a * (Polynomial.X : Polynomial R) ^ k).natDegree ≤ k :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hb : (Polynomial.C b : Polynomial R).natDegree ≤ k := by simp
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)
  have hfeq : (Polynomial.X : Polynomial R) ^ n + Polynomial.C a * Polynomial.X ^ k +
      Polynomial.C b =
      Polynomial.X ^ n + (Polynomial.C a * Polynomial.X ^ k + Polynomial.C b) := by ring
  rw [hfeq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using h1),
    Polynomial.natDegree_X_pow]

/-- Multiplicativity of `Polynomial.discr` over every commutative ring `R`:
`(f * g).discr = f.discr * g.discr * Res(f, g) ^ 2` for monic `f, g ∈ R[X]`. -/
theorem discr_mul_of_monic {R : Type u} [CommRing R] {f g : Polynomial R}
    (hf : f.Monic) (hg : g.Monic) :
    (f * g).discr =
      f.discr * g.discr *
        (Polynomial.resultant f g f.natDegree g.natDegree) ^ 2 := by
  by_cases hnt : Nontrivial R
  · set m := f.natDegree
    set n := g.natDegree
    let R₀ := MvPolynomial (Fin (m + n)) ℤ
    let f₀ : Polynomial R₀ :=
      Polynomial.X ^ m + ∑ i : Fin m, Polynomial.monomial i.val (MvPolynomial.X (Fin.castAdd n i))
    let g₀ : Polynomial R₀ :=
      Polynomial.X ^ n + ∑ j : Fin n, Polynomial.monomial j.val (MvPolynomial.X (Fin.natAdd m j))
    have hf₀_mon : f₀.Monic := monicPolyOfCoeffs_monic m _
    have hg₀_mon : g₀.Monic := monicPolyOfCoeffs_monic n _
    have hf₀_deg : f₀.natDegree = m := monicPolyOfCoeffs_natDegree m _
    have hg₀_deg : g₀.natDegree = n := monicPolyOfCoeffs_natDegree n _
    let K := AlgebraicClosure (FractionRing R₀)
    let emb : R₀ →+* K := (algebraMap (FractionRing R₀) K).comp (algebraMap R₀ (FractionRing R₀))
    have hemb_inj : Function.Injective emb :=
      (algebraMap (FractionRing R₀) K).injective.comp
        (IsFractionRing.injective R₀ (FractionRing R₀))
    have hK_eq : (f₀.map emb * g₀.map emb).discr =
        (f₀.map emb).discr * (g₀.map emb).discr *
          (Polynomial.resultant (f₀.map emb) (g₀.map emb)
            (f₀.map emb).natDegree (g₀.map emb).natDegree) ^ 2 :=
      discr_mul_of_splits (hf₀_mon.map emb) (hg₀_mon.map emb)
        (IsAlgClosed.splits _) (IsAlgClosed.splits _)
    have hR₀_eq : (f₀ * g₀).discr =
        f₀.discr * g₀.discr *
          (Polynomial.resultant f₀ g₀ f₀.natDegree g₀.natDegree) ^ 2 := by
      apply hemb_inj
      rw [← discr_map_of_monic emb (hf₀_mon.mul hg₀_mon), Polynomial.map_mul, hK_eq,
        discr_map_of_monic emb hf₀_mon, discr_map_of_monic emb hg₀_mon,
        hf₀_mon.natDegree_map emb, hg₀_mon.natDegree_map emb,
        Polynomial.resultant_map_map, map_mul, map_mul, map_pow]
    let evalR : R₀ →+* R :=
      MvPolynomial.eval₂Hom (Int.castRingHom R)
        (Fin.append (fun i : Fin m => f.coeff i.val) (fun j : Fin n => g.coeff j.val))
    have hmap_generic : ∀ {d : ℕ} (h : Polynomial R) (_hh : h.Monic) (_hd : h.natDegree = d)
        (idx : Fin d → Fin (m + n)),
        (∀ i : Fin d, evalR (MvPolynomial.X (idx i)) = h.coeff i.val) →
        ((Polynomial.X : Polynomial R₀) ^ d +
          ∑ i : Fin d, Polynomial.monomial i.val (MvPolynomial.X (idx i))).map evalR = h := by
      intro d h hh hd idx hidx
      conv_rhs => rw [eq_monicPolyOfCoeffs hh hd]
      change (Polynomial.X ^ d + ∑ i : Fin d, _).map evalR = _
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.map_monomial, hidx i]
    have hf_map : f₀.map evalR = f :=
      hmap_generic f hf rfl (Fin.castAdd n) fun i => by
        dsimp only [evalR]; rw [MvPolynomial.eval₂Hom_X', Fin.append_left]
    have hg_map : g₀.map evalR = g :=
      hmap_generic g hg rfl (Fin.natAdd m) fun j => by
        dsimp only [evalR]; rw [MvPolynomial.eval₂Hom_X', Fin.append_right]
    have hspec := congrArg evalR hR₀_eq
    rw [← discr_map_of_monic evalR (hf₀_mon.mul hg₀_mon), Polynomial.map_mul, hf_map, hg_map,
      map_mul, map_mul, map_pow, ← discr_map_of_monic evalR hf₀_mon,
      ← discr_map_of_monic evalR hg₀_mon, hf_map, hg_map, hf₀_deg, hg₀_deg,
      ← Polynomial.resultant_map_map, hf_map, hg_map] at hspec
    exact hspec
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

/-- Number of distinct monic irreducible factors of a nonzero polynomial `f ∈ F[X]` over a finite
field `F` (returns `0` whenever `f.natDegree = 0`, in particular for `f = 0`). -/
@[expose] noncomputable def monicIrredFactorCount (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] (f : Polynomial F) : ℕ :=
  ∑ d ∈ Finset.Icc 1 f.natDegree,
    ((monicIrredOfDeg F d).filter fun g =>
      ∀ j : Fin g.natDegree, (f %ₘ g).coeff j.val = 0).card

/-- Finite set of distinct monic irreducible factors of a nonzero polynomial `f ∈ F[X]` over a
finite field `F` (returns `∅` whenever `f.natDegree = 0`, in particular for `f = 0`). -/
private noncomputable def monicIrredFactorSet (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] (f : Polynomial F) : Finset (Polynomial F) :=
  (Finset.Icc 1 f.natDegree).biUnion fun d =>
    (monicIrredOfDeg F d).filter fun g => ∀ j : Fin g.natDegree, (f %ₘ g).coeff j.val = 0

private theorem squarefree_eq_prod_monicIrredFactors (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] {f : Polynomial F} (hf : f.Monic) (hsq : Squarefree f) :
    f = ∏ g ∈ monicIrredFactorSet F f, g ∧
    monicIrredFactorCount F f = (monicIrredFactorSet F f).card ∧
    (∀ g ∈ monicIrredFactorSet F f, g.Monic ∧ Irreducible g ∧ 1 ≤ g.natDegree ∧ g ∣ f) := by
  classical
  let filt (d : ℕ) : Finset (Polynomial F) :=
    (monicIrredOfDeg F d).filter fun g => ∀ j : Fin g.natDegree, (f %ₘ g).coeff j.val = 0
  let S : Finset (Polynomial F) := monicIrredFactorSet F f
  have hS_def : S = (Finset.Icc 1 f.natDegree).biUnion filt := rfl
  have hdisj : ((Finset.Icc 1 f.natDegree : Finset ℕ) : Set ℕ).PairwiseDisjoint filt := by
    intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    have h1 := ((mem_monicIrredOfDeg_iff F d₁ g).mp (Finset.mem_filter.mp hg1).left).right.left
    have h2 := ((mem_monicIrredOfDeg_iff F d₂ g).mp (Finset.mem_filter.mp hg2).left).right.left
    exact hne (h1.symm.trans h2)
  have hcard : monicIrredFactorCount F f = S.card := by
    unfold monicIrredFactorCount
    rw [hS_def]
    exact (Finset.card_biUnion hdisj).symm
  have hdvd_iff_coeff : ∀ {d : ℕ} {g : Polynomial F}, g ∈ monicIrredOfDeg F d →
      ((∀ j : Fin g.natDegree, (f %ₘ g).coeff j.val = 0) ↔ g ∣ f) := by
    intro d g hg
    obtain ⟨hg_mon, hg_deg, hg_irr⟩ := (mem_monicIrredOfDeg_iff F d g).mp hg
    have hg_dpos : 1 ≤ g.natDegree := by
      by_contra hlt
      have h0 : g.natDegree = 0 := by omega
      exact hg_irr.not_isUnit
        (by rw [Polynomial.eq_one_of_monic_natDegree_zero hg_mon h0]; exact isUnit_one)
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hg_mon]
    constructor
    · intro hcoeff
      ext k
      rw [Polynomial.coeff_zero]
      by_cases hk : k < g.natDegree
      · exact hcoeff ⟨k, hk⟩
      · have hlt : (f %ₘ g).natDegree < g.natDegree :=
          Polynomial.natDegree_modByMonic_lt f hg_mon (fun h1 => by
            have := congrArg Polynomial.natDegree h1
            rw [Polynomial.natDegree_one] at this; omega)
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (not_lt.mp hk))
    · intro h0 j; rw [h0, Polynomial.coeff_zero]
  have hS_mem : ∀ g : Polynomial F, g ∈ S ↔ g.Monic ∧ Irreducible g ∧ g ∣ f := by
    intro g
    simp only [hS_def, Finset.mem_biUnion, Finset.mem_Icc, filt, Finset.mem_filter]
    constructor
    · rintro ⟨d, _, hg_mem, hcoeff⟩
      obtain ⟨hg_mon, _, hg_irr⟩ := (mem_monicIrredOfDeg_iff F d g).mp hg_mem
      exact ⟨hg_mon, hg_irr, (hdvd_iff_coeff hg_mem).mp hcoeff⟩
    · rintro ⟨hg_mon, hg_irr, hg_dvd⟩
      have hd_pos : 1 ≤ g.natDegree := by
        by_contra hlt
        have h0 : g.natDegree = 0 := by omega
        exact hg_irr.not_isUnit
          (by rw [Polynomial.eq_one_of_monic_natDegree_zero hg_mon h0]; exact isUnit_one)
      have hd_le : g.natDegree ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hg_dvd hf.ne_zero
      have hg_mem : g ∈ monicIrredOfDeg F g.natDegree :=
        (mem_monicIrredOfDeg_iff F g.natDegree g).mpr ⟨hg_mon, rfl, hg_irr⟩
      exact ⟨g.natDegree, ⟨hd_pos, hd_le⟩, hg_mem, (hdvd_iff_coeff hg_mem).mpr hg_dvd⟩
  have hP_mon : (∏ g ∈ S, g).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun g hg => ((hS_mem g).mp hg).left
  have hP_dvd : (∏ g ∈ S, g) ∣ f := by
    refine Finset.prod_dvd_of_coprime ?_ fun g hg => ((hS_mem g).mp hg).right.right
    intro g₁ hg₁ g₂ hg₂ hne
    obtain ⟨hm₁, hi₁, _⟩ := (hS_mem g₁).mp hg₁
    obtain ⟨hm₂, hi₂, _⟩ := (hS_mem g₂).mp hg₂
    refine hi₁.coprime_iff_not_dvd.mpr fun hdvd => hne ?_
    obtain ⟨u, hu⟩ := hdvd
    rcases hi₂.isUnit_or_isUnit hu with h1u | huu
    · exact absurd h1u hi₁.not_isUnit
    · exact Polynomial.eq_of_monic_of_associated hm₁ hm₂ ⟨huu.unit, hu.symm⟩
  have hfeq : f = ∏ g ∈ S, g :=
    eq_of_monic_dvd_squarefree_of_irred_dvd hf hP_mon hsq hP_dvd fun r hr_mon hr_irr hr_dvd_f =>
      Finset.dvd_prod_of_mem id ((hS_mem r).mpr ⟨hr_mon, hr_irr, hr_dvd_f⟩)
  refine ⟨hfeq, hcard, fun g hg => ?_⟩
  obtain ⟨hm, hi, hd⟩ := (hS_mem g).mp hg
  have hd_pos : 1 ≤ g.natDegree := by
    by_contra hlt
    have h0 : g.natDegree = 0 := by omega
    exact hi.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hm h0]; exact isUnit_one)
  exact ⟨hm, hi, hd_pos, hd⟩

/-- A monic irreducible polynomial over a finite field has `monicIrredFactorCount F f = 1`. -/
private theorem monicIrredFactorCount_of_monic_irreducible (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] {f : Polynomial F} (hf : f.Monic) (hirr : Irreducible f) :
    monicIrredFactorCount F f = 1 := by
  classical
  obtain ⟨_, hcard, hmem⟩ := squarefree_eq_prod_monicIrredFactors F hf hirr.squarefree
  have hdeg_pos : 1 ≤ f.natDegree := by
    by_contra hlt
    have h0 : f.natDegree = 0 := by omega
    exact hirr.not_isUnit
      (by rw [Polynomial.eq_one_of_monic_natDegree_zero hf h0]; exact isUnit_one)
  have hS_eq : monicIrredFactorSet F f = {f} := by
    ext g
    simp only [Finset.mem_singleton]
    constructor
    · intro hg
      obtain ⟨hm, hi, _, hdvd⟩ := hmem g hg
      obtain ⟨u, hu⟩ := hdvd
      rcases hirr.isUnit_or_isUnit hu with hgu | huu
      · exact absurd hgu hi.not_isUnit
      · exact Polynomial.eq_of_monic_of_associated hm hf ⟨huu.unit, hu.symm⟩
    · intro hgf
      subst hgf
      have hf_mem : g ∈ monicIrredOfDeg F g.natDegree :=
        (mem_monicIrredOfDeg_iff F g.natDegree g).mpr ⟨hf, rfl, hirr⟩
      exact Finset.mem_biUnion.mpr ⟨g.natDegree, Finset.mem_Icc.mpr ⟨hdeg_pos, le_rfl⟩,
        Finset.mem_filter.mpr ⟨hf_mem, fun j => by
          rw [Polynomial.modByMonic_self hf, Polynomial.coeff_zero]⟩⟩
  rw [hcard, hS_eq, Finset.card_singleton]

/-- An irreducible polynomial over a finite field has `monicIrredFactorCount F f = 1`. -/
theorem monicIrredFactorCount_of_irreducible (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] {f : Polynomial F} (hirr : Irreducible f) :
    monicIrredFactorCount F f = 1 := by
  classical
  have hf_ne : f ≠ 0 := hirr.ne_zero
  have hu : f.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
  have hu_unit : IsUnit (Polynomial.C f.leadingCoeff⁻¹) := Polynomial.isUnit_C.mpr (Ne.isUnit hu)
  let g : Polynomial F := Polynomial.C f.leadingCoeff⁻¹ * f
  have hg_mon : g.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf_ne))
  have hg_irr : Irreducible g :=
    (Associated.irreducible_iff ⟨hu_unit.unit, mul_comm f _⟩).mp hirr
  have hdeg : g.natDegree = f.natDegree := Polynomial.natDegree_C_mul hu
  have heq : monicIrredFactorCount F f = monicIrredFactorCount F g := by
    unfold monicIrredFactorCount
    rw [hdeg]
    refine Finset.sum_congr rfl fun d _ => congrArg Finset.card ?_
    ext q
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hq
    obtain ⟨hq_mon, _, hq_irr⟩ := (mem_monicIrredOfDeg_iff F d q).mp hq
    have hq_dpos : 1 ≤ q.natDegree := by
      by_contra hlt
      have h0 : q.natDegree = 0 := by omega
      exact hq_irr.not_isUnit
        (by rw [Polynomial.eq_one_of_monic_natDegree_zero hq_mon h0]; exact isUnit_one)
    have hiff (h : Polynomial F) :
        (∀ j : Fin q.natDegree, (h %ₘ q).coeff j.val = 0) ↔ q ∣ h := by
      rw [← Polynomial.modByMonic_eq_zero_iff_dvd hq_mon]
      constructor
      · intro hc
        ext k
        rw [Polynomial.coeff_zero]
        by_cases hk : k < q.natDegree
        · exact hc ⟨k, hk⟩
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_lt_of_le (Polynomial.natDegree_modByMonic_lt h hq_mon fun h1 => by
              have := congrArg Polynomial.natDegree h1
              rw [Polynomial.natDegree_one] at this; omega) (not_lt.mp hk))
      · intro h0 j; rw [h0, Polynomial.coeff_zero]
    rw [hiff f, hiff g]
    exact hu_unit.dvd_mul_left.symm
  rw [heq]
  exact monicIrredFactorCount_of_monic_irreducible F hg_mon hg_irr

private theorem finRotate_val_eq {d : ℕ} (hd : 1 ≤ d) (i : Fin d) :
    (finRotate d i).val = if i.val + 1 < d then i.val + 1 else 0 := by
  have : NeZero d := ⟨by omega⟩
  by_cases hd1 : d = 1
  · have hi0 : i.val = 0 := by
      have := i.isLt
      omega
    have hfin0 : (finRotate d i).val = 0 := by
      have := (finRotate d i).isLt
      omega
    rw [hfin0, hi0, ite_eq_right (by omega)]
  · rw [finRotate_apply, Fin.val_add]
    have h1 : (1 : Fin d).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heq : i.val + 1 = d := by
        have := i.isLt
        omega
      rw [heq, Nat.mod_self]

private theorem irred_frobenius_roots_in_algClosure (F : Type u) [Field F] [Fintype F]
    {g : Polynomial F} (hg_mon : g.Monic) (hg_irr : Irreducible g) :
    ∃ α : AlgebraicClosure F,
      let β : Fin g.natDegree → AlgebraicClosure F := fun i => α ^ (Fintype.card F ^ i.val)
      g.map (algebraMap F (AlgebraicClosure F)) =
        ∏ i : Fin g.natDegree, (Polynomial.X - Polynomial.C (β i)) ∧
      Function.Injective β ∧
      ∀ i : Fin g.natDegree, (β i) ^ Fintype.card F = β (finRotate g.natDegree i) := by
  classical
  set K := AlgebraicClosure F
  set q := Fintype.card F
  set d := g.natDegree
  have hd_pos : 1 ≤ d := by
    by_contra hlt
    have h0 : d = 0 := by omega
    refine hg_irr.not_isUnit ?_
    rw [Polynomial.eq_one_of_monic_natDegree_zero hg_mon h0]
    exact isUnit_one
  have hdeg_ne : (g.map (algebraMap F K)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (hg_mon.map (algebraMap F K)).ne_zero,
      hg_mon.natDegree_map (algebraMap F K)]
    exact_mod_cast (by omega : d ≠ 0)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (g.map (algebraMap F K)) hdeg_ne
  let β : Fin d → K := fun i => α ^ (q ^ i.val)
  have haeval : Polynomial.aeval α g = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact hα
  have hmin : minpoly F α = g :=
    (minpoly.eq_of_irreducible_of_monic hg_irr haeval hg_mon).symm
  have hroot_all : ∀ i : Fin d, (g.map (algebraMap F K)).eval (β i) = 0 := fun i => by
    have hpow := congrArg (fun x : K => x ^ (q ^ i.val)) hα
    have hpos : 0 < q ^ i.val := Nat.pow_pos Fintype.card_pos
    rw [Polynomial.eval_eq_sum_range, frobPow_sum F, zero_pow hpos.ne'] at hpow
    rw [Polynomial.eval_eq_sum_range]
    convert hpow using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_map, mul_pow, ← map_pow, FiniteField.pow_card_pow, ← pow_mul,
      mul_comm (q ^ i.val) k, pow_mul]
  have hα_cyc : α ^ (q ^ d) = α := by
    have hdvd : g ∣ ((Polynomial.X : Polynomial F) ^ (q ^ d) - Polynomial.X) := by
      have h := hg_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl d)
      rwa [Nat.card_eq_fintype_card] at h
    obtain ⟨h, hh⟩ := hdvd
    have hev := congrArg (Polynomial.aeval α) hh
    rw [map_sub, map_pow, Polynomial.aeval_X, map_mul, haeval, zero_mul] at hev
    exact sub_eq_zero.mp hev
  have hinj : Function.Injective β := by
    have hlt_ne : ∀ i j : Fin d, i.val < j.val → β i ≠ β j := fun i j hlt hij => by
      have hpow_diff : α ^ (q ^ (j.val - i.val)) = α := by
        have h1 : (α ^ (q ^ (j.val - i.val))) ^ (q ^ i.val) = α ^ (q ^ i.val) := by
          rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le]
          exact hij.symm
        have hsub : (α ^ (q ^ (j.val - i.val)) - α) ^ (q ^ i.val) = 0 := by
          rw [frobPow_sub F, h1, sub_self]
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
      have hdvd_g : g ∣ ((Polynomial.X : Polynomial F) ^ (q ^ (j.val - i.val)) - Polynomial.X) := by
        rw [← hmin]
        refine minpoly.dvd F α ?_
        rw [map_sub, map_pow, Polynomial.aeval_X, hpow_diff, sub_self]
      have hd_dvd : d ∣ (j.val - i.val) :=
        hg_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr
          (by rwa [Nat.card_eq_fintype_card])
      have hle := Nat.le_of_dvd (by omega) hd_dvd
      have hjlt := j.isLt
      omega
    intro i j hij
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact absurd hij (hlt_ne i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (hlt_ne j i h)
  have hfac : g.map (algebraMap F K) = ∏ i : Fin d, (Polynomial.X - Polynomial.C (β i)) := by
    have hgK_mon := hg_mon.map (algebraMap F K)
    have hdegK : (g.map (algebraMap F K)).natDegree = Fintype.card (Fin d) := by
      rw [hg_mon.natDegree_map (algebraMap F K), Fintype.card_fin]
    have hmain := poly_eq_C_mul_prod_of_roots hinj hroot_all hdegK hgK_mon.ne_zero
    rwa [hgK_mon.leadingCoeff, map_one, one_mul] at hmain
  have hrot : ∀ i : Fin d, (β i) ^ q = β (finRotate d i) := by
    intro i
    dsimp only [β]
    rw [← pow_mul, ← pow_succ, finRotate_val_eq hd_pos i]
    split_ifs with hlt
    · rfl
    · have hlast : i.val + 1 = d := by have := i.isLt; omega
      rw [hlast, pow_zero, pow_one, hα_cyc]
  exact ⟨α, hfac, hinj, hrot⟩

private theorem discr_irred_pow_half (F : Type u) [Field F] [Fintype F]
    (hodd : Fintype.card F % 2 = 1) {g : Polynomial F} (hg_mon : g.Monic) (hg_irr : Irreducible g) :
    g.discr ≠ 0 ∧
    g.discr ^ ((Fintype.card F - 1) / 2) = (-1 : F) ^ (g.natDegree - 1) := by
  classical
  set K := AlgebraicClosure F
  set q := Fintype.card F
  set d := g.natDegree
  obtain ⟨α, hfac, hinj, hrot⟩ := irred_frobenius_roots_in_algClosure F hg_mon hg_irr
  let β : Fin d → K := fun i => α ^ (q ^ i.val)
  have hdiscK : algebraMap F K g.discr = (Matrix.vandermonde β).det ^ 2 := by
    rw [← discr_map_of_monic (algebraMap F K) hg_mon, hfac, discr_eq_det_vandermonde_sq]
  have hδ_ne : (Matrix.vandermonde β).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr fun heq => (ne_of_gt (Finset.mem_Ioi.mp hj)) (hinj heq)
  have hdisc_ne : g.discr ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hdiscK
    exact hδ_ne (eq_zero_of_pow_eq_zero hdiscK.symm)
  have hδ_frob : (Matrix.vandermonde β).det ^ q =
      (-1 : K) ^ (d - 1) * (Matrix.vandermonde β).det := by
    have hpow : (Matrix.vandermonde β).det ^ q = (Matrix.vandermonde (fun i => (β i) ^ q)).det := by
      rw [Matrix.det_vandermonde, Matrix.det_vandermonde, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      simpa using frobPow_sub F 1 (β j) (β i)
    rw [hpow]
    have hcomp : Matrix.vandermonde (fun i => (β i) ^ q) =
        (Matrix.vandermonde β).submatrix (finRotate d) id := by
      ext i j
      simp only [Matrix.vandermonde_apply, Matrix.submatrix_apply, id_eq]
      rw [hrot i]
    rw [hcomp, Matrix.det_permute, sign_finRotate]
    simp
  have hδ_qm1 : (Matrix.vandermonde β).det ^ (q - 1) = (-1 : K) ^ (d - 1) := by
    have hq_pos : 1 ≤ q := Fintype.card_pos
    have h1 : (Matrix.vandermonde β).det ^ (q - 1) * (Matrix.vandermonde β).det =
        (-1 : K) ^ (d - 1) * (Matrix.vandermonde β).det := by
      rw [← pow_succ, Nat.sub_add_cancel hq_pos, hδ_frob]
    exact mul_right_cancel₀ hδ_ne h1
  refine ⟨hdisc_ne, (algebraMap F K).injective ?_⟩
  rw [map_pow, hdiscK, ← pow_mul, show 2 * ((q - 1) / 2) = q - 1 by omega, hδ_qm1, map_pow,
    map_neg, map_one]

/-- Euler's criterion for nonzero elements of an odd finite field: `a` is a square iff
`a ^ ((|F| - 1) / 2) = 1`. -/
private theorem isSquare_iff_pow_half_eq_one {F : Type u} [Field F] [Fintype F]
    (hodd : Fintype.card F % 2 = 1) {a : F} (ha : a ≠ 0) :
    IsSquare a ↔ a ^ ((Fintype.card F - 1) / 2) = 1 := by
  classical
  set q := Fintype.card F
  constructor
  · rintro ⟨u, hu⟩
    have hu_ne : u ≠ 0 := fun h0 => ha (by rw [hu, h0, mul_zero])
    rw [hu, ← sq, ← pow_mul, show 2 * ((q - 1) / 2) = q - 1 by omega]
    exact FiniteField.pow_card_sub_one_eq_one u hu_ne
  · intro hpow1
    obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf ζ = q - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, Fintype.card_units]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hζ (Units.mk0 a ha))
    have hk_nat : ∃ m : ℕ, ζ ^ m = Units.mk0 a ha := by
      have hpos : 0 < orderOf ζ := orderOf_pos ζ
      refine ⟨(k % (orderOf ζ : ℤ)).toNat, ?_⟩
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by omega)),
        zpow_mod_orderOf, hk]
    obtain ⟨m, hm⟩ := hk_nat
    have hpow_u : ζ ^ (m * ((q - 1) / 2)) = 1 := by
      apply Units.ext
      rw [pow_mul, hm, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      exact hpow1
    have hdvd : q - 1 ∣ m * ((q - 1) / 2) := by
      conv_lhs => rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hpow_u
    have hm_even : 2 ∣ m := by
      obtain ⟨t, ht⟩ := hdvd
      have hq2 : q - 1 = 2 * ((q - 1) / 2) := by omega
      have hpos_half : 0 < (q - 1) / 2 := by
        have : 2 ≤ q := Fintype.one_lt_card
        omega
      refine ⟨t, Nat.eq_of_mul_eq_mul_right hpos_half ?_⟩
      calc m * ((q - 1) / 2) = (q - 1) * t := ht
        _ = 2 * ((q - 1) / 2) * t := by conv_lhs => rw [hq2]
        _ = 2 * t * ((q - 1) / 2) := by ring
    obtain ⟨r, rfl⟩ := hm_even
    refine ⟨((ζ ^ r : Fˣ) : F), ?_⟩
    have hsq_u : (ζ ^ r) * (ζ ^ r) = Units.mk0 a ha := by
      rw [← pow_add, ← two_mul, hm]
    have hv := congrArg Units.val hsq_u
    simpa using hv.symm

/-- L. Stickelberger's (1897) odd-`q` parity theorem: for a monic squarefree polynomial `f`
over a finite field `F` of odd cardinality, the parity of `f.natDegree - r`
(where `r = monicIrredFactorCount F f`) is even if and only if `f.discr` is a square in `F`. -/
theorem stickelberger_parity_iff (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hodd : Fintype.card F % 2 = 1) {f : Polynomial F} (hf : f.Monic)
    (hsq : Squarefree f) :
    (monicIrredFactorCount F f % 2 = f.natDegree % 2) ↔ IsSquare f.discr := by
  classical
  set q := Fintype.card F
  obtain ⟨hprod, hcard, hmem⟩ := squarefree_eq_prod_monicIrredFactors F hf hsq
  set S : Finset (Polynomial F) := monicIrredFactorSet F f
  have hS_cop : ∀ g₁ ∈ S, ∀ g₂ ∈ S, g₁ ≠ g₂ → IsCoprime g₁ g₂ := by
    intro g₁ hg₁ g₂ hg₂ hne
    obtain ⟨hm₁, hi₁, _, _⟩ := hmem g₁ hg₁
    obtain ⟨hm₂, hi₂, _, _⟩ := hmem g₂ hg₂
    refine hi₁.coprime_iff_not_dvd.mpr fun hdvd => hne ?_
    obtain ⟨u, hu⟩ := hdvd
    rcases hi₂.isUnit_or_isUnit hu with h1u | huu
    · exact absurd h1u hi₁.not_isUnit
    · exact Polynomial.eq_of_monic_of_associated hm₁ hm₂ ⟨huu.unit, hu.symm⟩
  have hprod_disc : ∀ T : Finset (Polynomial F), T ⊆ S →
      (∏ g ∈ T, g).discr ≠ 0 ∧
      (∏ g ∈ T, g).discr ^ ((q - 1) / 2) =
        (-1 : F) ^ (∑ g ∈ T, (g.natDegree - 1)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp [discr_one]
    | @insert g T hgT ih =>
      intro hsub
      have hgS : g ∈ S := hsub (Finset.mem_insert_self g T)
      have hTS : T ⊆ S := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      obtain ⟨hT_ne, hT_pow⟩ := ih hTS
      obtain ⟨hg_mon, hg_irr, _, _⟩ := hmem g hgS
      obtain ⟨hg_ne, hg_pow⟩ := discr_irred_pow_half F hodd hg_mon hg_irr
      have hT_mon : (∏ x ∈ T, x).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun x hx => (hmem x (hTS hx)).left
      have hcop_gT : IsCoprime g (∏ x ∈ T, x) :=
        IsCoprime.prod_right fun x hx => hS_cop g hgS x (hTS hx) (fun h => hgT (h ▸ hx))
      have hres_ne : Polynomial.resultant g (∏ x ∈ T, x) g.natDegree (∏ x ∈ T, x).natDegree ≠ 0 :=
        Polynomial.resultant_ne_zero g (∏ x ∈ T, x) hcop_gT
      rw [Finset.prod_insert hgT, discr_mul_of_monic hg_mon hT_mon]
      refine ⟨mul_ne_zero (mul_ne_zero hg_ne hT_ne) (pow_ne_zero 2 hres_ne), ?_⟩
      rw [mul_pow, mul_pow, ← pow_mul, show 2 * ((q - 1) / 2) = q - 1 by omega,
        FiniteField.pow_card_sub_one_eq_one _ hres_ne, mul_one, hg_pow, hT_pow, ← pow_add,
        Finset.sum_insert hgT]
  obtain ⟨hf_disc_ne, hf_pow⟩ := hprod_disc S (Finset.Subset.refl S)
  rw [← hprod] at hf_disc_ne hf_pow
  have hdeg_sum : f.natDegree = ∑ g ∈ S, g.natDegree := by
    rw [hprod, Polynomial.natDegree_prod_of_monic _ _ (fun g hg => (hmem g hg).left)]
  have hsum_sub : ∑ g ∈ S, (g.natDegree - 1) = f.natDegree - S.card := by
    have hcard_sum : S.card = ∑ _ ∈ S, 1 := by simp
    have hadd : (∑ g ∈ S, (g.natDegree - 1)) + S.card = ∑ g ∈ S, g.natDegree := by
      rw [hcard_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g hg => ?_
      have := (hmem g hg).right.right.left
      omega
    omega
  rw [hsum_sub, ← hcard] at hf_pow
  have hneg_ne : (-1 : F) ≠ 1 := by
    intro h
    obtain ⟨p, m, hp, hchar, hcardF⟩ := finiteField_card_eq_prime_pow F
    have : CharP F p := hchar
    have h2 : ((2 : ℕ) : F) = 0 := by
      rw [Nat.cast_two, ← one_add_one_eq_two]
      linear_combination -h
    have hp2 : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp h2
    have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    have hq_even : 2 ∣ q := by
      dsimp only [q]
      rw [hcardF, hpeq]
      exact dvd_pow_self 2 m.ne_zero
    omega
  rw [isSquare_iff_pow_half_eq_one hodd hf_disc_ne, hf_pow]
  have hr_le : monicIrredFactorCount F f ≤ f.natDegree := by
    rw [hcard, hdeg_sum]
    calc S.card = ∑ _ ∈ S, 1 := by simp
      _ ≤ ∑ g ∈ S, g.natDegree := Finset.sum_le_sum fun g hg => (hmem g hg).right.right.left
  rcases Nat.even_or_odd (f.natDegree - monicIrredFactorCount F f) with hev | hodd_diff
  · rw [hev.neg_one_pow]
    simp only [iff_true]
    obtain ⟨k, hk⟩ := hev
    omega
  · rw [hodd_diff.neg_one_pow]
    simp only [hneg_ne, iff_false]
    obtain ⟨k, hk⟩ := hodd_diff
    omega

private noncomputable def permSignSum (n : ℕ) (s : ℤˣ) : MvPolynomial (Fin n) ℤ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = s),
    ∏ i : Fin n, (MvPolynomial.X (σ i)) ^ i.val

private theorem rename_permSignSum {n : ℕ} (τ : Equiv.Perm (Fin n)) (s : ℤˣ) :
    MvPolynomial.rename τ (permSignSum n s) = permSignSum n (Equiv.Perm.sign τ * s) := by
  unfold permSignSum
  rw [map_sum]
  refine Finset.sum_bij (fun σ _ => τ * σ)
    (fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [map_mul, (Finset.mem_filter.mp hσ).right]⟩)
    (fun _ _ _ _ h => mul_left_cancel h)
    (fun σ hσ => ⟨τ⁻¹ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [map_mul, map_inv, (Finset.mem_filter.mp hσ).right, inv_mul_cancel_left]⟩,
      by simp⟩)
    (fun σ _ => by
      simp [map_prod, map_pow, MvPolynomial.rename_X, Equiv.Perm.mul_apply])

private theorem rename_permSignSum_one {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename τ (permSignSum n 1) =
      if Equiv.Perm.sign τ = 1 then permSignSum n 1 else permSignSum n (-1) := by
  rw [rename_permSignSum, mul_one]
  split_ifs with hτ
  · rw [hτ]
  · rw [(Int.units_eq_one_or (Equiv.Perm.sign τ)).resolve_left hτ]

private theorem rename_permSignSum_neg_one {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename τ (permSignSum n (-1)) =
      if Equiv.Perm.sign τ = 1 then permSignSum n (-1) else permSignSum n 1 := by
  rw [rename_permSignSum]
  split_ifs with hτ
  · rw [hτ, one_mul]
  · rw [(Int.units_eq_one_or (Equiv.Perm.sign τ)).resolve_left hτ]
    rfl

private theorem det_vandermonde_X_eq_permSignSum_sub (n : ℕ) :
    (Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ))).det =
      permSignSum n 1 - permSignSum n (-1) := by
  rw [Matrix.det_apply]
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin n))) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = 1) ∪
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = -1) := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact Int.units_eq_one_or (Equiv.Perm.sign σ)
  have hdisj : Disjoint
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = 1)
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = -1) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have := (Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right
    exact absurd this (by decide)
  rw [hpart, Finset.sum_union hdisj, sub_eq_add_neg]
  unfold permSignSum
  congr 1
  · refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [(Finset.mem_filter.mp hσ).right]
    simp [Matrix.vandermonde_apply]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [(Finset.mem_filter.mp hσ).right]
    simp [Matrix.vandermonde_apply]

private theorem vieta_eval_esymm_roots {K : Type} [Field K] {f : Polynomial ℤ} {n : ℕ}
    (β : Fin n → K) (hsplit : f.map (Int.castRingHom K) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) (i : Fin n) :
    MvPolynomial.eval₂ (Int.castRingHom K) β (MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) =
      (((-1 : ℤ) ^ (i.val + 1) * f.coeff (n - (i.val + 1)) : ℤ) : K) := by
  have h1 := congrArg (fun q : Polynomial K => q.comp (-Polynomial.X))
    (Multiset.prod_X_add_C_eq_sum_esymm (Multiset.ofList (List.ofFn β)))
  have hlhs : ((Multiset.ofList (List.ofFn β)).map fun r =>
      Polynomial.X + Polynomial.C r).prod.comp (-Polynomial.X) =
      Polynomial.C ((-1 : K) ^ n) * f.map (Int.castRingHom K) := by
    rw [hsplit, prod_multiset_ofList_map_eq_fin (List.ofFn β), Polynomial.prod_comp]
    have hlen : (List.ofFn β).length = n := List.length_ofFn
    have hcast := Fintype.prod_equiv (Fin.castOrderIso hlen).toEquiv
      (fun j : Fin (List.ofFn β).length =>
        (Polynomial.X + Polynomial.C ((List.ofFn β).get j)).comp (-Polynomial.X))
      (fun j : Fin n => Polynomial.C (-1 : K) * (Polynomial.X - Polynomial.C (β j)))
      (fun j => by
        simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
          List.get_eq_getElem, List.getElem_ofFn, map_neg, map_one, neg_one_mul]
        change -Polynomial.X + Polynomial.C (β (Fin.cast hlen j)) =
          -(Polynomial.X - Polynomial.C (β (Fin.cast hlen j)))
        ring)
    rw [hcast, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← map_pow]
  have hcard_ms : (Multiset.ofList (List.ofFn β)).card = n := by simp
  rw [hlhs, hcard_ms, Polynomial.sum_comp] at h1
  have hcoeff := congrArg (fun q : Polynomial K => q.coeff (n - (i.val + 1))) h1
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.finsetSum_coeff] at hcoeff
  rw [Finset.sum_eq_single (i.val + 1)] at hcoeff
  · have hcomp_term : ((Polynomial.C ((Multiset.ofList (List.ofFn β)).esymm (i.val + 1)) *
        Polynomial.X ^ (n - (i.val + 1))).comp (-Polynomial.X)).coeff (n - (i.val + 1)) =
        (-1 : K) ^ (n - (i.val + 1)) * (Multiset.ofList (List.ofFn β)).esymm (i.val + 1) := by
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        neg_eq_neg_one_mul (Polynomial.X : Polynomial K), mul_pow,
        show ((-1 : Polynomial K) ^ (n - (i.val + 1))) = Polynomial.C ((-1 : K) ^ (n - (i.val + 1)))
          by simp,
        ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
        mul_comm]
    rw [hcomp_term] at hcoeff
    have hev_eq : MvPolynomial.eval₂ (Int.castRingHom K) β
        (MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) =
        (Multiset.ofList (List.ofFn β)).esymm (i.val + 1) := by
      have hcast : Int.castRingHom K = algebraMap ℤ K := rfl
      rw [hcast, ← MvPolynomial.aeval_def, MvPolynomial.aeval_esymm_eq_multiset_esymm]
      congr 1
      change ((List.finRange n : Multiset (Fin n)).map β) = Multiset.ofList (List.ofFn β)
      rw [Multiset.map_coe, List.ofFn_eq_map]
    rw [hev_eq, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    have hsign : (-1 : K) ^ (n - (i.val + 1)) * (-1 : K) ^ (n - (i.val + 1)) = 1 := by
      rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
    have hsign2 : (-1 : K) ^ (n - (i.val + 1)) * (-1 : K) ^ n = (-1 : K) ^ (i.val + 1) := by
      rw [← pow_add, show (n - (i.val + 1)) + n = 2 * (n - (i.val + 1)) + (i.val + 1) by
        have := i.isLt
        omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    have hcoeff' : (-1 : K) ^ (n - (i.val + 1)) *
        (Multiset.ofList (List.ofFn β)).esymm (i.val + 1) =
        (-1 : K) ^ n * (f.coeff (n - (i.val + 1)) : K) := hcoeff.symm
    calc (Multiset.ofList (List.ofFn β)).esymm (i.val + 1)
        = ((-1 : K) ^ (n - (i.val + 1)) * (-1 : K) ^ (n - (i.val + 1))) *
            (Multiset.ofList (List.ofFn β)).esymm (i.val + 1) := by rw [hsign, one_mul]
      _ = (-1 : K) ^ (n - (i.val + 1)) *
            ((-1 : K) ^ (n - (i.val + 1)) *
              (Multiset.ofList (List.ofFn β)).esymm (i.val + 1)) := by ring
      _ = (-1 : K) ^ (n - (i.val + 1)) * ((-1 : K) ^ n * (f.coeff (n - (i.val + 1)) : K)) := by
          rw [hcoeff']
      _ = ((-1 : K) ^ (n - (i.val + 1)) * (-1 : K) ^ n) * (f.coeff (n - (i.val + 1)) : K) := by
          ring
      _ = (-1 : K) ^ (i.val + 1) * (f.coeff (n - (i.val + 1)) : K) := by rw [hsign2]
  · intro j hj hne
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      neg_eq_neg_one_mul (Polynomial.X : Polynomial K), mul_pow,
      show ((-1 : Polynomial K) ^ (n - j)) = Polynomial.C ((-1 : K) ^ (n - j)) by simp,
      ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right, mul_zero]
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hile : i.val + 1 ≤ n := i.isLt
    omega
  · exact fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le i.isLt)) h

private theorem vieta_delta_eval {K : Type} [Field K] {f : Polynomial ℤ} {n : ℕ}
    {Ps Pp : MvPolynomial (Fin n) ℤ}
    (hPs : MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) Ps =
      permSignSum n 1 + permSignSum n (-1))
    (hPp : MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) Pp =
      permSignSum n 1 * permSignSum n (-1))
    (β : Fin n → K) (hsplit : f.map (Int.castRingHom K) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) :
    let eCoeff : Fin n → ℤ := fun i => (-1 : ℤ) ^ (i.val + 1) * f.coeff (n - (i.val + 1))
    MvPolynomial.eval₂ (Int.castRingHom K) β (permSignSum n 1) +
        MvPolynomial.eval₂ (Int.castRingHom K) β (permSignSum n (-1)) =
        ((MvPolynomial.eval eCoeff Ps : ℤ) : K) ∧
    MvPolynomial.eval₂ (Int.castRingHom K) β (permSignSum n 1) *
        MvPolynomial.eval₂ (Int.castRingHom K) β (permSignSum n (-1)) =
        ((MvPolynomial.eval eCoeff Pp : ℤ) : K) ∧
    MvPolynomial.eval₂ (Int.castRingHom K) β (permSignSum n 1) -
        MvPolynomial.eval₂ (Int.castRingHom K) β (permSignSum n (-1)) =
        (Matrix.vandermonde β).det := by
  intro eCoeff
  have hcomp : ∀ Q : MvPolynomial (Fin n) ℤ,
      MvPolynomial.eval₂ (Int.castRingHom K) β
        (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) Q) =
      ((MvPolynomial.eval eCoeff Q : ℤ) : K) := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
      change MvPolynomial.eval₂ (Int.castRingHom K) β (MvPolynomial.C c) = (c : K)
      rw [MvPolynomial.eval₂_C]
      rfl
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, MvPolynomial.eval₂_add, map_add, Int.cast_add, ih₁, ih₂]
    | mul_X p₁ i ih =>
      rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval₂_mul, map_mul, MvPolynomial.eval_X,
        Int.cast_mul, ih, vieta_eval_esymm_roots β hsplit i]
  refine ⟨?_, ?_, ?_⟩
  · rw [← MvPolynomial.eval₂_add, ← hPs, hcomp Ps]
  · rw [← MvPolynomial.eval₂_mul, ← hPp, hcomp Pp]
  · rw [← MvPolynomial.eval₂_sub, ← det_vandermonde_X_eq_permSignSum_sub n]
    change (MvPolynomial.eval₂Hom (Int.castRingHom K) β) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.vandermonde_apply]

private theorem sign_sigmaCongrRight_finRotate (T : Finset (Polynomial (ZMod 2))) :
    Equiv.Perm.sign (Equiv.sigmaCongrRight fun g : T => finRotate g.val.natDegree) =
      ∏ g ∈ T, (-1 : ℤˣ) ^ (g.natDegree - 1) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h1 : (Equiv.sigmaCongrRight fun g : (∅ : Finset (Polynomial (ZMod 2))) =>
        finRotate g.val.natDegree) = 1 :=
      Equiv.ext fun ⟨⟨g, hg⟩, _⟩ => absurd hg (Finset.notMem_empty g)
    rw [h1, map_one, Finset.prod_empty]
  | @insert a T haT ih =>
    let eSplit : (Σ g : (insert a T : Finset _), Fin g.val.natDegree) ≃
        Fin a.natDegree ⊕ (Σ g : T, Fin g.val.natDegree) :=
      { toFun := fun ⟨⟨g, hg⟩, i⟩ =>
          if hga : g = a then Sum.inl (Fin.cast (congrArg Polynomial.natDegree hga) i)
          else Sum.inr ⟨⟨g, (Finset.mem_insert.mp hg).resolve_left hga⟩, i⟩
        invFun := fun s => match s with
          | Sum.inl i => ⟨⟨a, Finset.mem_insert_self a T⟩, i⟩
          | Sum.inr ⟨⟨g, hg⟩, i⟩ => ⟨⟨g, Finset.mem_insert_of_mem hg⟩, i⟩
        left_inv := fun ⟨⟨g, hg⟩, i⟩ => by
          dsimp only
          split_ifs with hga
          · subst hga
            rfl
          · rfl
        right_inv := fun s => by
          cases s with
          | inl i => simp
          | inr x =>
            rcases x with ⟨⟨g, hg⟩, i⟩
            have hne : g ≠ a := fun h => haT (h ▸ hg)
            simp [hne] }
    let pSum : Equiv.Perm (Fin a.natDegree ⊕ (Σ g : T, Fin g.val.natDegree)) :=
      Equiv.Perm.sumCongr (finRotate a.natDegree)
        (Equiv.sigmaCongrRight fun g : T => finRotate g.val.natDegree)
    have hconj_ins : Equiv.permCongr eSplit
        (Equiv.sigmaCongrRight fun g : (insert a T : Finset _) =>
          finRotate g.val.natDegree) = pSum := by
      ext s
      cases s with
      | inl i => simp [eSplit, pSum]
      | inr x =>
        rcases x with ⟨⟨g, hg⟩, i⟩
        have hne : g ≠ a := fun h => haT (h ▸ hg)
        simp [eSplit, pSum, hne]
    rw [← Equiv.Perm.sign_permCongr eSplit, hconj_ins]
    dsimp only [pSum]
    rw [Equiv.Perm.sign_sumCongr, sign_finRotate, ih, Finset.prod_insert haT]

private theorem distinct_monic_irred_roots_ne {g₁ g₂ : Polynomial (ZMod 2)}
    (hm₁ : g₁.Monic) (hi₁ : Irreducible g₁) (hm₂ : g₂.Monic) (hi₂ : Irreducible g₂)
    (hne : g₁ ≠ g₂) {x : AlgebraicClosure (ZMod 2)}
    (hr₁ : (g₁.map (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))).eval x = 0)
    (hr₂ : (g₂.map (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))).eval x = 0) : False := by
  have hcop : IsCoprime g₁ g₂ := hi₁.coprime_iff_not_dvd.mpr fun ⟨u, hu⟩ => hne (by
    rcases hi₂.isUnit_or_isUnit hu with h1u | huu
    · exact absurd h1u hi₁.not_isUnit
    · exact Polynomial.eq_of_monic_of_associated hm₁ hm₂ ⟨huu.unit, hu.symm⟩)
  obtain ⟨u, v, huv⟩ := hcop
  have h1 := congrArg (fun q : Polynomial (ZMod 2) =>
    (q.map (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))).eval x) huv
  simp [Polynomial.map_add, Polynomial.map_mul, hr₁, hr₂] at h1

private theorem squarefree_zmod2_frobenius_roots {f : Polynomial ℤ} (hf : f.Monic)
    (hsq : Squarefree (f.map (Int.castRingHom (ZMod 2)))) :
    let K₂ := AlgebraicClosure (ZMod 2)
    let f2 : Polynomial (ZMod 2) := f.map (Int.castRingHom (ZMod 2))
    ∃ (β₂ : Fin f.natDegree → K₂) (τ : Equiv.Perm (Fin f.natDegree)),
      f.map (Int.castRingHom K₂) = ∏ k : Fin f.natDegree, (Polynomial.X - Polynomial.C (β₂ k)) ∧
      Function.Injective β₂ ∧
      (∀ k : Fin f.natDegree, (β₂ k) ^ 2 = β₂ (τ k)) ∧
      Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (f.natDegree - monicIrredFactorCount (ZMod 2) f2) ∧
      monicIrredFactorCount (ZMod 2) f2 ≤ f.natDegree := by
  classical
  intro K₂ f2
  set n := f.natDegree
  have hf2_mon : f2.Monic := hf.map (Int.castRingHom (ZMod 2))
  have hf2_deg : f2.natDegree = n := hf.natDegree_map (Int.castRingHom (ZMod 2))
  obtain ⟨hf2_prod, hf2_card, hf2_mem⟩ := squarefree_eq_prod_monicIrredFactors (ZMod 2) hf2_mon hsq
  set S : Finset (Polynomial (ZMod 2)) := monicIrredFactorSet (ZMod 2) f2
  have hS_roots : ∀ g : S, ∃ α : K₂,
      let β : Fin g.val.natDegree → K₂ := fun i => α ^ (2 ^ i.val)
      g.val.map (algebraMap (ZMod 2) K₂) =
        ∏ i : Fin g.val.natDegree, (Polynomial.X - Polynomial.C (β i)) ∧
      Function.Injective β ∧
      ∀ i : Fin g.val.natDegree, (β i) ^ 2 = β (finRotate g.val.natDegree i) := fun g => by
    have h := irred_frobenius_roots_in_algClosure (ZMod 2)
      (hf2_mem g.val g.property).left (hf2_mem g.val g.property).right.left
    simpa [ZMod.card] using h
  choose αg hαg_fac hαg_inj hαg_rot using hS_roots
  let Idx := Σ g : S, Fin g.val.natDegree
  have hdeg_f2 : ∑ g ∈ S, g.natDegree = n := by
    rw [← hf2_deg, hf2_prod,
      Polynomial.natDegree_prod_of_monic _ _ (fun g hg => (hf2_mem g hg).left)]
  have hIdx_card : Fintype.card Idx = n := by
    dsimp only [Idx]
    rw [Fintype.card_sigma, ← hdeg_f2]
    simpa only [Fintype.card_fin] using Finset.sum_coe_sort S (fun g => g.natDegree)
  let eIdx : Idx ≃ Fin n := Fintype.equivFinOfCardEq hIdx_card
  let β₂ : Fin n → K₂ := fun k => (αg (eIdx.symm k).fst) ^ (2 ^ (eIdx.symm k).snd.val)
  let τIdx : Equiv.Perm Idx := Equiv.sigmaCongrRight fun g => finRotate g.val.natDegree
  let τ : Equiv.Perm (Fin n) := eIdx.symm.trans (τIdx.trans eIdx)
  refine ⟨β₂, τ, ?_, ?_, ?_, ?_, ?_⟩
  · have hhom : Int.castRingHom K₂ =
        (algebraMap (ZMod 2) K₂).comp (Int.castRingHom (ZMod 2)) := RingHom.ext_int _ _
    rw [hhom, ← Polynomial.map_map]
    change f2.map (algebraMap (ZMod 2) K₂) = _
    rw [hf2_prod, Polynomial.map_prod]
    symm
    have heq1 : (∏ k : Fin n, (Polynomial.X - Polynomial.C (β₂ k))) =
        ∏ x : Idx, (Polynomial.X - Polynomial.C ((αg x.fst) ^ (2 ^ x.snd.val))) :=
      (Fintype.prod_equiv eIdx _ _ (fun x => by
        dsimp only [β₂]
        rw [Equiv.symm_apply_apply])).symm
    rw [heq1, Fintype.prod_sigma,
      ← Finset.prod_coe_sort S (fun g => g.map (algebraMap (ZMod 2) K₂))]
    exact Finset.prod_congr rfl fun g _ => (hαg_fac g).symm
  · intro k₁ k₂ hk
    by_contra hne
    have hne_idx : eIdx.symm k₁ ≠ eIdx.symm k₂ := fun h => hne (eIdx.symm.injective h)
    generalize hp₁ : eIdx.symm k₁ = p₁
    generalize hp₂ : eIdx.symm k₂ = p₂
    rw [hp₁, hp₂] at hne_idx
    have hk' : (αg p₁.fst) ^ (2 ^ p₁.snd.val) = (αg p₂.fst) ^ (2 ^ p₂.snd.val) := by
      dsimp only [β₂] at hk
      rwa [hp₁, hp₂] at hk
    rcases p₁ with ⟨g₁, i₁⟩
    rcases p₂ with ⟨g₂, i₂⟩
    dsimp only at hk'
    rcases eq_or_ne g₁ g₂ with rfl | hfst
    · exact hne_idx (congrArg (Sigma.mk g₁) (hαg_inj g₁ hk'))
    · refine distinct_monic_irred_roots_ne (hf2_mem g₁.val g₁.property).left
        (hf2_mem g₁.val g₁.property).right.left (hf2_mem g₂.val g₂.property).left
        (hf2_mem g₂.val g₂.property).right.left (fun h => hfst (Subtype.ext h))
        (x := αg g₁ ^ (2 ^ i₁.val)) ?_ ?_
      · rw [hαg_fac g₁, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i₁) (by simp)
      · rw [hk', hαg_fac g₂, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i₂) (by simp)
  · intro k
    have hτk : eIdx.symm (τ k) = τIdx (eIdx.symm k) := by
      simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply]
    change (αg (eIdx.symm k).fst ^ 2 ^ (eIdx.symm k).snd.val) ^ 2 =
      αg (eIdx.symm (τ k)).fst ^ 2 ^ (eIdx.symm (τ k)).snd.val
    rw [hτk]
    rcases eIdx.symm k with ⟨g, i⟩
    exact hαg_rot g i
  · have hconj : Equiv.Perm.sign τ = Equiv.Perm.sign τIdx :=
      Equiv.Perm.sign_permCongr eIdx τIdx
    rw [hconj, sign_sigmaCongrRight_finRotate S, Finset.prod_pow_eq_pow_sum]
    congr 1
    have hcard_sum : S.card = ∑ _ ∈ S, 1 := by simp
    have hadd : (∑ g ∈ S, (g.natDegree - 1)) + S.card = ∑ g ∈ S, g.natDegree := by
      rw [hcard_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g hg => ?_
      have := (hf2_mem g hg).right.right.left
      omega
    rw [hf2_card]
    omega
  · rw [hf2_card, ← hdeg_f2]
    calc S.card = ∑ _ ∈ S, 1 := by simp
      _ ≤ ∑ g ∈ S, g.natDegree := Finset.sum_le_sum fun g hg => (hf2_mem g hg).right.right.left

private theorem eval₂_sq_eq_eval₂_rename_char2 {n : ℕ}
    (β₂ : Fin n → AlgebraicClosure (ZMod 2)) (τ : Equiv.Perm (Fin n))
    (hβ₂_sq : ∀ k : Fin n, (β₂ k) ^ 2 = β₂ (τ k)) (Q : MvPolynomial (Fin n) ℤ) :
    (MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure (ZMod 2))) β₂ Q) ^ 2 =
      MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure (ZMod 2))) β₂
        (MvPolynomial.rename τ Q) := by
  let K₂ := AlgebraicClosure (ZMod 2)
  have hchar2 : CharP K₂ 2 := algebra_charP (ZMod.charP 2)
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval₂_C, MvPolynomial.rename_C]
    have hhom : Int.castRingHom K₂ =
        (algebraMap (ZMod 2) K₂).comp (Int.castRingHom (ZMod 2)) := RingHom.ext_int _ _
    rw [hhom, RingHom.comp_apply, ← map_pow]
    congr 1
    simp
  | add p₁ p₂ ih₁ ih₂ =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [MvPolynomial.eval₂_add, map_add, MvPolynomial.eval₂_add,
      add_pow_char (R := K₂) (p := 2), ih₁, ih₂]
  | mul_X p₁ i ih =>
    rw [MvPolynomial.eval₂_mul, map_mul, MvPolynomial.eval₂_mul, mul_pow, ih,
      MvPolynomial.eval₂_X, MvPolynomial.rename_X, MvPolynomial.eval₂_X, hβ₂_sq i]

private theorem discr_eq_sq_sub_four_mul_of_delta {f : Polynomial ℤ} (hf : f.Monic)
    {Ps Pp : MvPolynomial (Fin f.natDegree) ℤ}
    (hPs : MvPolynomial.aeval
      (fun i : Fin f.natDegree => MvPolynomial.esymm (Fin f.natDegree) ℤ (i.val + 1)) Ps =
      permSignSum f.natDegree 1 + permSignSum f.natDegree (-1))
    (hPp : MvPolynomial.aeval
      (fun i : Fin f.natDegree => MvPolynomial.esymm (Fin f.natDegree) ℤ (i.val + 1)) Pp =
      permSignSum f.natDegree 1 * permSignSum f.natDegree (-1)) :
    let eCoeff : Fin f.natDegree → ℤ :=
      fun i => (-1 : ℤ) ^ (i.val + 1) * f.coeff (f.natDegree - (i.val + 1))
    f.discr = (MvPolynomial.eval eCoeff Ps) ^ 2 - 4 * MvPolynomial.eval eCoeff Pp := by
  intro eCoeff
  let n := f.natDegree
  let K₁ := AlgebraicClosure ℚ
  have hf1_splits : (f.map (Int.castRingHom K₁)).Splits := IsAlgClosed.splits _
  obtain ⟨l₁, hl₁⟩ := Quotient.exists_rep (f.map (Int.castRingHom K₁)).roots
  have hl₁_len : l₁.length = n := by
    have := hf1_splits.natDegree_eq_card_roots
    rw [hf.natDegree_map (Int.castRingHom K₁), ← hl₁] at this
    exact this.symm
  let α₁ : Fin n → K₁ := fun i => l₁.get (Fin.cast hl₁_len.symm i)
  have hsplit₁ : f.map (Int.castRingHom K₁) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (α₁ i)) := by
    rw [hf1_splits.eq_prod_roots_of_monic (hf.map (Int.castRingHom K₁)), ← hl₁]
    change ((Multiset.ofList l₁).map fun a => Polynomial.X - Polynomial.C a).prod = _
    rw [prod_multiset_ofList_map_eq_fin l₁ (fun a => Polynomial.X - Polynomial.C a)]
    exact Fintype.prod_equiv (Fin.castOrderIso hl₁_len).toEquiv _ _ (fun i => by simp [α₁])
  obtain ⟨hsum₁, hprod₁, hdiff₁⟩ := vieta_delta_eval hPs hPp α₁ hsplit₁
  have hK₁ : (Int.castRingHom K₁) f.discr =
      (Int.castRingHom K₁)
        ((MvPolynomial.eval eCoeff Ps) ^ 2 - 4 * MvPolynomial.eval eCoeff Pp) := by
    rw [← discr_map_of_monic (Int.castRingHom K₁) hf, hsplit₁,
      discr_eq_det_vandermonde_sq, ← hdiff₁]
    simp only [eq_intCast, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
    dsimp only [eCoeff]
    rw [← hsum₁, ← hprod₁]
    ring
  exact Int.cast_injective hK₁

private theorem exists_delta_esymm_polys (n : ℕ) :
    ∃ Ps Pp : MvPolynomial (Fin n) ℤ,
      MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) Ps =
        permSignSum n 1 + permSignSum n (-1) ∧
      MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) Pp =
        permSignSum n 1 * permSignSum n (-1) := by
  have hsym_sum : MvPolynomial.IsSymmetric (permSignSum n 1 + permSignSum n (-1)) := fun τ => by
    rw [map_add, rename_permSignSum_one, rename_permSignSum_neg_one]
    split_ifs <;> ring
  have hsym_prod : MvPolynomial.IsSymmetric (permSignSum n 1 * permSignSum n (-1)) := fun τ => by
    rw [map_mul, rename_permSignSum_one, rename_permSignSum_neg_one]
    split_ifs <;> ring
  obtain ⟨Ps, hPs⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) (R := ℤ) (n := n)
    (Fintype.card_fin n).le ⟨permSignSum n 1 + permSignSum n (-1), hsym_sum⟩
  obtain ⟨Pp, hPp⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) (R := ℤ) (n := n)
    (Fintype.card_fin n).le ⟨permSignSum n 1 * permSignSum n (-1), hsym_prod⟩
  refine ⟨Ps, Pp, ?_, ?_⟩
  · have := congrArg Subtype.val hPs
    rwa [MvPolynomial.esymmAlgHom_apply] at this
  · have := congrArg Subtype.val hPp
    rwa [MvPolynomial.esymmAlgHom_apply] at this

/-- L. Carlitz's (1953) characteristic-`2` Stickelberger `mod 8` discriminant parity theorem:
for any monic `f ∈ ℤ[X]` whose reduction `f̄ ∈ (ZMod 2)[X]` is squarefree,
`f.discr` is odd (`∈ {1, 5} mod 8`) and `r % 2 = deg f % 2 ↔ f.discr % 8 = 1`. -/
theorem carlitz_stickelberger_mod_eight {f : Polynomial ℤ} (hf : f.Monic)
    (hsq : Squarefree (f.map (Int.castRingHom (ZMod 2)))) :
    Odd f.discr ∧
    f.discr % 8 ∈ ({1, 5} : Set ℤ) ∧
    ((monicIrredFactorCount (ZMod 2) (f.map (Int.castRingHom (ZMod 2))) % 2 =
        f.natDegree % 2) ↔ f.discr % 8 = 1) := by
  classical
  set n := f.natDegree
  set f2 : Polynomial (ZMod 2) := f.map (Int.castRingHom (ZMod 2))
  obtain ⟨Ps, Pp, hPs_val, hPp_val⟩ := exists_delta_esymm_polys n
  let eCoeff : Fin n → ℤ := fun i => (-1 : ℤ) ^ (i.val + 1) * f.coeff (n - (i.val + 1))
  let s : ℤ := MvPolynomial.eval eCoeff Ps
  let p : ℤ := MvPolynomial.eval eCoeff Pp
  have hdisc_eq : f.discr = s ^ 2 - 4 * p := discr_eq_sq_sub_four_mul_of_delta hf hPs_val hPp_val
  let K₂ := AlgebraicClosure (ZMod 2)
  obtain ⟨β₂, τ, hsplit₂, hβ₂_inj, hβ₂_sq, hτ_sign, hr_le⟩ :=
    squarefree_zmod2_frobenius_roots hf hsq
  change monicIrredFactorCount (ZMod 2) f2 ≤ n at hr_le
  obtain ⟨hsum₂, hprod₂, hdiff₂⟩ := vieta_delta_eval hPs_val hPp_val β₂ hsplit₂
  set bpos : K₂ := MvPolynomial.eval₂ (Int.castRingHom K₂) β₂ (permSignSum n 1)
  set bneg : K₂ := MvPolynomial.eval₂ (Int.castRingHom K₂) β₂ (permSignSum n (-1))
  have hchar2 : CharP K₂ 2 := algebra_charP (ZMod.charP 2)
  have h2K₂ : (2 : K₂) = 0 := (CharP.cast_eq_zero_iff K₂ 2 2).mpr dvd_rfl
  have hs_K₂_ne : (s : K₂) ≠ 0 := by
    have hsub_add : bpos - bneg = bpos + bneg := by
      have h0 : bneg + bneg = 0 := by rw [← two_mul, h2K₂, zero_mul]
      linear_combination -h0
    rw [← hsum₂, ← hsub_add, hdiff₂, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr fun h => (ne_of_gt (Finset.mem_Ioi.mp hj)) (hβ₂_inj h)
  have hs_odd : Odd s := by
    rcases Int.even_or_odd s with ⟨k, hk⟩ | hodd
    · exfalso
      apply hs_K₂_ne
      rw [hk, Int.cast_add, ← two_mul, h2K₂, zero_mul]
    · exact hodd
  have hs_sq_mod8 : s ^ 2 % 8 = 1 := by
    obtain ⟨k, hk⟩ := hs_odd
    have h4 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    have hev : 2 ∣ k * (k + 1) := by
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m + 1), by ring⟩
      · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    obtain ⟨t, ht⟩ := hev
    rw [hk, h4, ht]
    omega
  have hdisc_mod8_cases : f.discr % 8 = if p % 2 = 0 then 1 else 5 := by
    rw [hdisc_eq]
    omega
  refine ⟨by
      obtain ⟨k, hk⟩ := hs_odd
      exact ⟨2 * k ^ 2 + 2 * k - 2 * p, by rw [hdisc_eq, hk]; ring⟩,
    by rw [hdisc_mod8_cases]; split_ifs <;> simp, ?_⟩
  have hs_K₂_one : (s : K₂) = 1 := by
    obtain ⟨k, hk⟩ := hs_odd
    rw [hk]
    push_cast
    rw [h2K₂, zero_mul, zero_add]
  have hp_K₂_eq : (p : K₂) = bpos ^ 2 + bpos := by
    have hbneg_eq : bneg = bpos + 1 := by
      have h0 : bpos + bpos = 0 := by rw [← two_mul, h2K₂, zero_mul]
      linear_combination hsum₂ - h0 + hs_K₂_one
    rw [← hprod₂, hbneg_eq]
    ring
  have hbpos_sq : bpos ^ 2 = if Equiv.Perm.sign τ = 1 then bpos else bneg := by
    dsimp only [bpos, bneg]
    rw [eval₂_sq_eq_eval₂_rename_char2 β₂ τ hβ₂_sq, rename_permSignSum_one τ]
    split_ifs <;> rfl
  have hp_even_iff : p % 2 = 0 ↔ (p : K₂) = 0 := by
    rcases Int.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨fun _ => by rw [hk]; push_cast; rw [← two_mul, h2K₂, zero_mul], fun _ => by omega⟩
    · refine ⟨fun h => by omega, fun h => ?_⟩
      rw [hk] at h
      push_cast at h
      rw [h2K₂, zero_mul, zero_add] at h
      exact absurd h one_ne_zero
  have hsign_one_iff : Equiv.Perm.sign τ = 1 ↔ monicIrredFactorCount (ZMod 2) f2 % 2 = n % 2 := by
    rw [hτ_sign]
    rcases Nat.even_or_odd (n - monicIrredFactorCount (ZMod 2) f2) with hev | hodd_d
    · rw [hev.neg_one_pow]
      simp only [true_iff]
      obtain ⟨k, hk⟩ := hev
      omega
    · rw [hodd_d.neg_one_pow]
      simp only [show (-1 : ℤˣ) ≠ 1 by decide, false_iff]
      obtain ⟨k, hk⟩ := hodd_d
      omega
  have hzero_iff : (p : K₂) = 0 ↔ Equiv.Perm.sign τ = 1 := by
    rw [hp_K₂_eq, hbpos_sq]
    split_ifs with hτ
    · have h0 : bpos + bpos = 0 := by rw [← two_mul, h2K₂, zero_mul]
      simp [h0, hτ]
    · have h1 : bneg + bpos = 1 := by rw [add_comm, hsum₂, hs_K₂_one]
      simp [h1, hτ]
  have hmod8_iff : (if p % 2 = 0 then (1 : ℤ) else 5) = 1 ↔ p % 2 = 0 := by
    split_ifs with h <;> simp [h]
  rw [hdisc_mod8_cases, hmod8_iff, hp_even_iff, hzero_iff, hsign_one_iff]

end DiscAndStickelberger

section SwanTrinomial

private theorem int_pow_emod (a : ℤ) (m : ℕ) (b : ℤ) : a ^ m % b = (a % b) ^ m % b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, Int.mul_emod, ih, Int.mul_emod ((a % b) ^ m), Int.emod_emod]

private theorem odd_int_sq_mod_eight {x : ℤ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have hq : x = 2 * (x / 2) + 1 := by omega
  have h4 : (2 * (x / 2) + 1) ^ 2 = 4 * ((x / 2) * (x / 2 + 1)) + 1 := by ring
  have hev : 2 ∣ (x / 2) * (x / 2 + 1) := by
    rcases Int.even_or_odd (x / 2) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (t + t + 1), by rw [ht]; ring⟩
    · exact ⟨(2 * t + 1) * (t + 1), by rw [ht]; ring⟩
  obtain ⟨t, ht⟩ := hev
  rw [hq, h4, ht]
  omega

private theorem odd_int_pow_mod_eight {x : ℤ} (hx : x % 2 = 1) {m : ℕ} (hm : m % 2 = 1) :
    x ^ m % 8 = x % 8 := by
  have hsq : x ^ 2 % 8 = 1 := odd_int_sq_mod_eight hx
  have hpow : x ^ m = (x ^ 2) ^ (m / 2) * x := by
    rw [← pow_mul, ← pow_succ]
    congr 1
    omega
  have h1 : ((x ^ 2) ^ (m / 2)) % 8 = 1 := by
    rw [int_pow_emod, hsq, one_pow]
    decide
  rw [hpow, Int.mul_emod, h1, one_mul, Int.emod_emod]

private theorem X_pow_sub_C_natDegree_le {K : Type v} [CommRing K] (q : ℕ) (b : K) :
    ((Polynomial.X : Polynomial K) ^ q - Polynomial.C b).natDegree ≤ q :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le q) (by simp))

private theorem X_pow_sub_C_coeff_self {K : Type v} [CommRing K] {q : ℕ} (hq : 1 ≤ q) (b : K) :
    ((Polynomial.X : Polynomial K) ^ q - Polynomial.C b).coeff q = 1 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_C,
    ite_eq_right (by omega : q ≠ 0), sub_zero]

private theorem resultant_X_pow_sub_C_step {K : Type v} [Field K] {p q : ℕ} (hq : 1 ≤ q)
    (hqp : q < p) (a b : K) :
    Polynomial.resultant ((Polynomial.X : Polynomial K) ^ p - Polynomial.C a)
        (Polynomial.X ^ q - Polynomial.C b) p q =
      (-1 : K) ^ (q * q) *
        Polynomial.resultant (Polynomial.C b * Polynomial.X ^ (p - q) - Polynomial.C a)
          (Polynomial.X ^ q - Polynomial.C b) (p - q) q := by
  have hdecomp : (Polynomial.X : Polynomial K) ^ p - Polynomial.C a =
      (Polynomial.C b * Polynomial.X ^ (p - q) - Polynomial.C a) +
        (Polynomial.X ^ q - Polynomial.C b) * Polynomial.X ^ (p - q) := by
    have hp_eq : (Polynomial.X : Polynomial K) ^ p = Polynomial.X ^ q * Polynomial.X ^ (p - q) := by
      rw [← pow_add, Nat.add_sub_cancel' hqp.le]
    rw [hp_eq]
    ring
  rw [hdecomp, Polynomial.resultant_add_mul_left _ _ _ _ _
    (by rw [Polynomial.natDegree_X_pow]; omega) (X_pow_sub_C_natDegree_le q b)]
  have hsub_le : (Polynomial.C b * (Polynomial.X : Polynomial K) ^ (p - q) -
      Polynomial.C a).natDegree ≤ p - q :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hdeg_eq : p = (p - q) + q := by omega
  conv_lhs => arg 3; rw [hdeg_eq]
  rw [Polynomial.resultant_add_left_deg _ _ _ _ _ hsub_le, X_pow_sub_C_coeff_self hq b, one_pow,
    mul_one]

private theorem resultant_C_mul_X_pow_sub_C {K : Type v} [Field K] {m n : ℕ} {w c : K}
    (hw0 : w ≠ 0) (g : Polynomial K) :
    Polynomial.resultant (Polynomial.C w * (Polynomial.X : Polynomial K) ^ m - Polynomial.C c) g m
        n =
      w ^ n * Polynomial.resultant (Polynomial.X ^ m - Polynomial.C (c / w)) g m n := by
  have hfac : Polynomial.C w * (Polynomial.X : Polynomial K) ^ m - Polynomial.C c =
      Polynomial.C w * (Polynomial.X ^ m - Polynomial.C (c / w)) := by
    rw [mul_sub, ← map_mul, mul_div_cancel₀ c hw0]
  rw [hfac, Polynomial.resultant_C_mul_left]

private theorem pow_mul_sub_div_pow_cancel {K : Type v} [Field K] {d a b : ℕ} (hab : a ≤ b)
    {w c : K} (hw0 : w ≠ 0) :
    w ^ (d * a) * ((-1 : K) ^ (b - a - 1) * ((c / w) ^ a - w ^ (b - a))) ^ d =
      ((-1 : K) ^ (b - a - 1) * (c ^ a - w ^ b)) ^ d := by
  rw [mul_comm d a, pow_mul, ← mul_pow]
  congr 1
  rw [div_pow]
  have hsub : w ^ a * (c ^ a / w ^ a - w ^ (b - a)) = c ^ a - w ^ b := by
    rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero a hw0), ← pow_add, Nat.add_sub_cancel' hab]
  calc w ^ a * ((-1 : K) ^ (b - a - 1) * (c ^ a / w ^ a - w ^ (b - a)))
      = (-1 : K) ^ (b - a - 1) * (w ^ a * (c ^ a / w ^ a - w ^ (b - a))) := by ring
    _ = (-1 : K) ^ (b - a - 1) * (c ^ a - w ^ b) := by rw [hsub]

private theorem neg_one_pow_resultant_lt_parity {K : Type v} [Field K] {n k : ℕ} (hn : 1 ≤ n)
    (hlt : n < k) :
    let d := Nat.gcd n k
    let n₁ := n / d
    let k₁ := k / d
    (-1 : K) ^ (n * k + n * n + (k₁ - n₁) * d) = (-1 : K) ^ ((n₁ - 1) * d) := by
  intro d n₁ k₁
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left k (by omega)
  have hdn : d * n₁ = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hdk : d * k₁ = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  have hcop : Nat.Coprime n₁ k₁ := Nat.coprime_div_gcd_div_gcd hd_pos
  have hkgt : n₁ < k₁ := (Nat.mul_lt_mul_left hd_pos).mp (by rw [hdn, hdk]; exact hlt)
  have hn₁_pos : 1 ≤ n₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left n k)) hd_pos
  have hpar : (n * k + n * n + (k₁ - n₁) * d) % 2 = ((n₁ - 1) * d) % 2 := by
    have h1 : n * k + n * n = d * d * (n₁ * k₁ + n₁ * n₁) := by
      rw [← hdn, ← hdk]
      ring
    rw [h1, mul_comm (k₁ - n₁) d]
    rcases Nat.even_or_odd d with ⟨t, hdeq⟩ | ⟨t, hdeq⟩
    · rw [hdeq]
      have hL : ((t + t) * (t + t) * (n₁ * k₁ + n₁ * n₁) + (t + t) * (k₁ - n₁)) % 2 = 0 := by
        have : (t + t) * (t + t) * (n₁ * k₁ + n₁ * n₁) + (t + t) * (k₁ - n₁) =
            2 * (t * (t + t) * (n₁ * k₁ + n₁ * n₁) + t * (k₁ - n₁)) := by ring
        rw [this]
        omega
      have hR : ((n₁ - 1) * (t + t)) % 2 = 0 := by
        have : (n₁ - 1) * (t + t) = 2 * ((n₁ - 1) * t) := by ring
        rw [this]
        omega
      omega
    · rw [hdeq]
      have hnotboth : ¬ (n₁ % 2 = 0 ∧ k₁ % 2 = 0) := fun ⟨h1, h2⟩ => by
        have : 2 ∣ Nat.gcd n₁ k₁ := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h1)
          (Nat.dvd_of_mod_eq_zero h2)
        rw [hcop.gcd_eq_one] at this
        omega
      have hodd_d : (2 * t + 1) % 2 = 1 := by omega
      have hmod1 : (n₁ * k₁ + n₁ * n₁ + (k₁ - n₁)) % 2 = (n₁ - 1) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one n₁ with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one k₁ with hb | hb
        · exact absurd ⟨ha, hb⟩ hnotboth
        · have hmul : (n₁ * k₁) % 2 = 0 := by
            rw [Nat.mul_mod, ha]
            simp
          have hsq : (n₁ * n₁) % 2 = 0 := by rw [Nat.mul_mod, ha]
          omega
        · have hmul : (n₁ * k₁) % 2 = 0 := by
            rw [Nat.mul_mod, hb]
            simp
          have hsq : (n₁ * n₁) % 2 = 1 := by rw [Nat.mul_mod, ha]
          omega
        · have hmul : (n₁ * k₁) % 2 = 1 := by rw [Nat.mul_mod, ha, hb]
          have hsq : (n₁ * n₁) % 2 = 1 := by rw [Nat.mul_mod, ha]
          omega
      have hA : ((2 * t + 1) * (2 * t + 1) * (n₁ * k₁ + n₁ * n₁) +
          (2 * t + 1) * (k₁ - n₁)) % 2 = (n₁ * k₁ + n₁ * n₁ + (k₁ - n₁)) % 2 := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod (2 * t + 1) (2 * t + 1), hodd_d,
          Nat.mul_mod (2 * t + 1) (k₁ - n₁), hodd_d]
        simp
      have hB : ((n₁ - 1) * (2 * t + 1)) % 2 = (n₁ - 1) % 2 := by
        rw [Nat.mul_mod, hodd_d]
        simp
      rw [hA, hB, hmod1]
  rcases Nat.even_or_odd ((n₁ - 1) * d) with hev | hodd
  · have hL : Even (n * k + n * n + (k₁ - n₁) * d) :=
      Nat.even_iff.mpr (by
        rw [hpar]
        exact Nat.even_iff.mp hev)
    rw [hL.neg_one_pow, hev.neg_one_pow]
  · have hL : Odd (n * k + n * n + (k₁ - n₁) * d) :=
      Nat.odd_iff.mpr (by
        rw [hpar]
        exact Nat.odd_iff.mp hodd)
    rw [hL.neg_one_pow, hodd.neg_one_pow]

private theorem resultant_X_pow_sub_C_lt_zero {K : Type v} [Field K] {n k : ℕ} (hn : 1 ≤ n)
    (hlt : n < k) (c : K) :
    let d := Nat.gcd n k
    let n₁ := n / d
    let k₁ := k / d
    (-1 : K) ^ (n * k) * ((-1 : K) ^ (n * n) *
      Polynomial.resultant (Polynomial.C (0 : K) * Polynomial.X ^ (k - n) - Polynomial.C c)
        (Polynomial.X ^ n - Polynomial.C 0) (k - n) n) =
      ((-1 : K) ^ (n₁ - 1) * ((0 : K) ^ k₁ - c ^ n₁)) ^ d := by
  intro d n₁ k₁
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left k (by omega)
  have hdn : d * n₁ = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hn₁_pos : 1 ≤ n₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left n k)) hd_pos
  have hk₁_pos : 1 ≤ k₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n k)) hd_pos
  have hleft : Polynomial.C (0 : K) * (Polynomial.X : Polynomial K) ^ (k - n) - Polynomial.C c =
      Polynomial.C (-c) := by
    rw [map_zero, zero_mul, zero_sub, ← map_neg]
  rw [hleft, Polynomial.resultant_C_left, X_pow_sub_C_coeff_self hn 0, one_pow, mul_one,
    zero_pow (by omega : k₁ ≠ 0), zero_sub, neg_eq_neg_one_mul c, mul_pow]
  have hsign_eq : (-1 : K) ^ (n * k) *
      ((-1 : K) ^ (n * n) * ((-1 : K) ^ ((k - n) * n) * (-1 : K) ^ n)) =
      ((-1 : K) ^ n₁) ^ d := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, mul_comm n₁ d, hdn]
    have hpar : (n * k + (n * n + ((k - n) * n + n))) % 2 = n % 2 := by
      have h0 : n * k + (n * n + ((k - n) * n + n)) = n * k + (n * n + (k - n) * n) + n := by
        omega
      have h1 : n * n + (k - n) * n = n * k := by
        rw [← add_mul, Nat.add_sub_cancel' hlt.le, mul_comm]
      rw [h0, h1]
      omega
    rcases Nat.even_or_odd n with hev | hodd
    · have h2 : Even (n * k + (n * n + ((k - n) * n + n))) :=
        Nat.even_iff.mpr (by rw [hpar]; exact Nat.even_iff.mp hev)
      rw [h2.neg_one_pow, hev.neg_one_pow]
    · have h2 : Odd (n * k + (n * n + ((k - n) * n + n))) :=
        Nat.odd_iff.mpr (by rw [hpar]; exact Nat.odd_iff.mp hodd)
      rw [h2.neg_one_pow, hodd.neg_one_pow]
  have hrhs : ((-1 : K) ^ (n₁ - 1) * -c ^ n₁) ^ d = ((-1 : K) ^ n₁) ^ d * c ^ n := by
    rw [mul_neg, ← neg_mul, show -((-1 : K) ^ (n₁ - 1)) = (-1 : K) ^ n₁ by
      rw [neg_eq_neg_one_mul, ← pow_succ', Nat.sub_add_cancel hn₁_pos], mul_pow]
    congr 1
    rw [← pow_mul, mul_comm n₁ d, hdn]
  rw [hrhs, ← hsign_eq]
  ring

private theorem resultant_X_pow_sub_C {K : Type v} [Field K] :
    ∀ (s n k : ℕ), n + k ≤ s → 1 ≤ n → 1 ≤ k → ∀ (w c : K), c ≠ 0 →
      let d := Nat.gcd n k
      let n₁ := n / d
      let k₁ := k / d
      Polynomial.resultant
          ((Polynomial.X : Polynomial K) ^ n - Polynomial.C w)
          ((Polynomial.X : Polynomial K) ^ k - Polynomial.C c) n k =
        ((-1 : K) ^ (n₁ - 1) * (w ^ k₁ - c ^ n₁)) ^ d := by
  intro s
  induction s with
  | zero => intro n k hle hn _; omega
  | succ s ih =>
    intro n k hle hn hk w c hc0
    dsimp only
    set d := Nat.gcd n k
    set n₁ := n / d
    set k₁ := k / d
    have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left k (by omega)
    have hdn : d * n₁ = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
    have hdk : d * k₁ = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
    rcases lt_trichotomy n k with hlt | rfl | hgt
    · rw [Polynomial.resultant_comm, resultant_X_pow_sub_C_step hn hlt c w]
      by_cases hw0 : w = 0
      · subst hw0
        exact resultant_X_pow_sub_C_lt_zero hn hlt c
      · rw [resultant_C_mul_X_pow_sub_C hw0]
        have hih := ih (k - n) n (by omega) (by omega) hn (c / w) w hw0
        have hgcd_eq : Nat.gcd (k - n) n = d := by
          rw [Nat.gcd_comm, Nat.gcd_sub_self_right hlt.le]
        have hk₁'_eq : (k - n) / d = k₁ - n₁ := by
          rw [show k - n = d * (k₁ - n₁) by rw [Nat.mul_sub, hdk, hdn],
            Nat.mul_div_cancel_left _ hd_pos]
        dsimp only at hih
        rw [hgcd_eq, hk₁'_eq] at hih
        have hkgt : n₁ < k₁ := (Nat.mul_lt_mul_left hd_pos).mp (by rw [hdn, hdk]; exact hlt)
        have hpow_w : w ^ n * ((-1 : K) ^ (k₁ - n₁ - 1) * ((c / w) ^ n₁ - w ^ (k₁ - n₁))) ^ d =
            ((-1 : K) ^ (k₁ - n₁ - 1) * (c ^ n₁ - w ^ k₁)) ^ d :=
          hdn ▸ pow_mul_sub_div_pow_cancel hkgt.le hw0
        have hswap_neg : (-1 : K) ^ (k₁ - n₁ - 1) * (c ^ n₁ - w ^ k₁) =
            (-1 : K) ^ (k₁ - n₁) * (w ^ k₁ - c ^ n₁) := by
          have h1 : (-1 : K) ^ (k₁ - n₁) = -((-1 : K) ^ (k₁ - n₁ - 1)) := by
            conv_lhs => rw [show k₁ - n₁ = (k₁ - n₁ - 1) + 1 by omega]
            rw [pow_succ]
            ring
          rw [h1]
          ring
        rw [hih, hpow_w, ← mul_assoc, ← pow_add, hswap_neg, mul_pow, mul_pow, ← mul_assoc,
          ← pow_mul, ← pow_add, ← pow_mul, neg_one_pow_resultant_lt_parity hn hlt]
    · have hd_eq : d = n := Nat.gcd_self n
      have hn₁_eq : n₁ = 1 := by
        dsimp only [n₁]
        rw [hd_eq, Nat.div_self (by omega)]
      have hk₁_eq : k₁ = 1 := hn₁_eq
      have hdecomp : (Polynomial.X : Polynomial K) ^ n - Polynomial.C w =
          Polynomial.C (c - w) + (Polynomial.X ^ n - Polynomial.C c) * 1 := by
        rw [mul_one, map_sub]
        ring
      rw [hdecomp, Polynomial.resultant_add_mul_left _ _ _ _ _ (by simp)
          (X_pow_sub_C_natDegree_le n c), Polynomial.resultant_C_left,
        X_pow_sub_C_coeff_self hn c, one_pow, mul_one, hd_eq, hn₁_eq, hk₁_eq]
      simp only [Nat.sub_self, pow_zero, one_mul, pow_one]
      have hpar : (-1 : K) ^ (n * n) = (-1 : K) ^ n := by
        rcases Nat.even_or_odd n with hev | hodd
        · rw [(hev.mul_right n).neg_one_pow, hev.neg_one_pow]
        · rw [(hodd.mul hodd).neg_one_pow, hodd.neg_one_pow]
      rw [hpar, ← mul_pow]
      congr 1
      ring
    · rw [resultant_X_pow_sub_C_step hk hgt w c, resultant_C_mul_X_pow_sub_C hc0]
      have hih := ih (n - k) k (by omega) (by omega) hk (w / c) c hc0
      have hgcd_eq : Nat.gcd (n - k) k = d := Nat.gcd_sub_self_left hgt.le
      have hn₁'_eq : (n - k) / d = n₁ - k₁ := by
        rw [show n - k = d * (n₁ - k₁) by rw [Nat.mul_sub, hdn, hdk],
          Nat.mul_div_cancel_left _ hd_pos]
      have hk₁'_eq : k / d = k₁ := rfl
      dsimp only at hih
      rw [hgcd_eq, hn₁'_eq, hk₁'_eq] at hih
      have hngt : k₁ < n₁ := (Nat.mul_lt_mul_left hd_pos).mp (by rw [hdn, hdk]; exact hgt)
      have hpow_c : c ^ k * ((-1 : K) ^ (n₁ - k₁ - 1) * ((w / c) ^ k₁ - c ^ (n₁ - k₁))) ^ d =
          ((-1 : K) ^ (n₁ - k₁ - 1) * (w ^ k₁ - c ^ n₁)) ^ d :=
        hdk ▸ pow_mul_sub_div_pow_cancel hngt.le hc0
      have hsign_kk : (-1 : K) ^ (k * k) = ((-1 : K) ^ k₁) ^ d := by
        rw [← pow_mul, mul_comm k₁ d, hdk]
        rcases Nat.even_or_odd k with hev | hodd
        · rw [(hev.mul_right k).neg_one_pow, hev.neg_one_pow]
        · rw [(hodd.mul hodd).neg_one_pow, hodd.neg_one_pow]
      have hexp : k₁ + (n₁ - k₁ - 1) = n₁ - 1 :=
        (fun a b (_ : a < b) => by omega : ∀ a b : ℕ, a < b → a + (b - a - 1) = b - 1) k₁ n₁ hngt
      rw [hih, hpow_c, hsign_kk, ← mul_pow, ← mul_assoc, ← pow_add, hexp]

private theorem trinomial_derivative {K : Type v} [CommRing K] (n k : ℕ) (A B : K) :
    ((Polynomial.X : Polynomial K) ^ n + Polynomial.C A * Polynomial.X ^ k +
        Polynomial.C B).derivative =
      Polynomial.C (n : K) * Polynomial.X ^ (n - 1) +
        Polynomial.C ((k : K) * A) * Polynomial.X ^ (k - 1) := by
  rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
    Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.derivative_C, add_zero,
    map_mul]
  ring

private theorem resultant_trinomial_X_mul_eq {K : Type v} [Field K] [CharZero K] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (A B : K) :
    let fK : Polynomial K := Polynomial.X ^ n + Polynomial.C A * Polynomial.X ^ k + Polynomial.C B
    Polynomial.resultant fK (Polynomial.X * fK.derivative) n n =
      (-1 : K) ^ n * B * Polynomial.resultant fK fK.derivative n (n - 1) := by
  intro fK
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfK_deg : fK.natDegree = n := trinomial_natDegree hkn A B
  have hfK_deriv_deg : fK.derivative.natDegree = n - 1 := by
    rw [trinomial_derivative n k A B]
    have h1 : (Polynomial.C (n : K) * (Polynomial.X : Polynomial K) ^ (n - 1)).natDegree = n - 1 :=
      by rw [Polynomial.natDegree_C_mul hn_ne, Polynomial.natDegree_X_pow]
    have h2 : (Polynomial.C ((k : K) * A) * (Polynomial.X : Polynomial K) ^ (k - 1)).natDegree ≤
        k - 1 := (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow])
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [h1]; omega), h1]
  rw [Polynomial.resultant_comm fK _ n n]
  have hml := Polynomial.resultant_mul_left Polynomial.X fK.derivative fK n (le_of_eq hfK_deg)
  rw [Polynomial.natDegree_X, hfK_deriv_deg, show 1 + (n - 1) = n by omega] at hml
  rw [hml]
  have hresX : Polynomial.resultant Polynomial.X fK 1 n = B := by
    have hX0 : (Polynomial.X : Polynomial K) = Polynomial.X - Polynomial.C 0 := by simp
    rw [hX0, Polynomial.resultant_X_sub_C_left fK n 0 (le_of_eq hfK_deg)]
    simp [fK, zero_pow (by omega : n ≠ 0), zero_pow (by omega : k ≠ 0)]
  rw [hresX, Polynomial.resultant_comm fK.derivative fK (n - 1) n]
  have hpar1 : (-1 : K) ^ (n * n) = (-1 : K) ^ n := by
    rcases Nat.even_or_odd n with hev | hodd
    · rw [(hev.mul_right n).neg_one_pow, hev.neg_one_pow]
    · rw [(hodd.mul hodd).neg_one_pow, hodd.neg_one_pow]
  have hpar2 : (-1 : K) ^ ((n - 1) * n) = 1 := by
    have h := Nat.even_mul_pred_self n
    rw [mul_comm] at h
    exact h.neg_one_pow
  rw [hpar1, hpar2]
  ring

private theorem resultant_trinomial_mul_X_deriv {K : Type v} [Field K] [CharZero K] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) {A B : K} (hA_ne : A ≠ 0) :
    let fK : Polynomial K := Polynomial.X ^ n + Polynomial.C A * Polynomial.X ^ k + Polynomial.C B
    let c : K := -((n : K) * B) / (((n - k : ℕ) : K) * A)
    let w : K := ((k : K) * B) / ((n - k : ℕ) : K)
    (-1 : K) ^ n * B * Polynomial.resultant fK fK.derivative n (n - 1) =
      (-(((n - k : ℕ) : K) * A)) ^ n *
        Polynomial.resultant (Polynomial.X ^ n - Polynomial.C w)
          (Polynomial.X ^ k - Polynomial.C c) n k := by
  intro fK c w
  have hnk_ne : ((n - k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfK_mon : fK.Monic := trinomial_monic hkn A B
  have hfK_deg : fK.natDegree = n := trinomial_natDegree hkn A B
  have hfK_coeff_n : fK.coeff n = 1 := by
    rw [← hfK_deg]
    exact hfK_mon.leadingCoeff
  rw [← resultant_trinomial_X_mul_eq hk hkn A B]
  have hcast_sub : ((n - k : ℕ) : K) = (n : K) - (k : K) := Nat.cast_sub hkn.le
  have hXf' : Polynomial.X * fK.derivative =
      Polynomial.C (-(((n - k : ℕ) : K) * A)) * (Polynomial.X ^ k - Polynomial.C c) +
        fK * Polynomial.C (n : K) := by
    rw [trinomial_derivative n k A B]
    dsimp only [fK]
    have hAc : (((n - k : ℕ) : K) * A) * c = -((n : K) * B) :=
      mul_div_cancel₀ _ (mul_ne_zero hnk_ne hA_ne)
    have hXp1 : (Polynomial.X : Polynomial K) * Polynomial.X ^ (n - 1) = Polynomial.X ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hXp2 : (Polynomial.X : Polynomial K) * Polynomial.X ^ (k - 1) = Polynomial.X ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    have hC_Ac : Polynomial.C (-(((n - k : ℕ) : K) * A)) * Polynomial.C c =
        Polynomial.C ((n : K) * B) := by
      rw [← map_mul, neg_mul, hAc, neg_neg]
    calc Polynomial.X * (Polynomial.C (n : K) * Polynomial.X ^ (n - 1) +
            Polynomial.C ((k : K) * A) * Polynomial.X ^ (k - 1))
        = Polynomial.C (n : K) * (Polynomial.X * Polynomial.X ^ (n - 1)) +
            Polynomial.C ((k : K) * A) * (Polynomial.X * Polynomial.X ^ (k - 1)) := by ring
      _ = Polynomial.C (n : K) * Polynomial.X ^ n +
            Polynomial.C ((k : K) * A) * Polynomial.X ^ k := by rw [hXp1, hXp2]
      _ = Polynomial.C (-(((n - k : ℕ) : K) * A)) * Polynomial.X ^ k -
            Polynomial.C (-(((n - k : ℕ) : K) * A)) * Polynomial.C c +
            (Polynomial.X ^ n + Polynomial.C A * Polynomial.X ^ k + Polynomial.C B) *
              Polynomial.C (n : K) := by
          rw [hC_Ac]
          simp only [hcast_sub, map_neg, map_mul, map_sub]
          ring
      _ = Polynomial.C (-(((n - k : ℕ) : K) * A)) * (Polynomial.X ^ k - Polynomial.C c) +
            (Polynomial.X ^ n + Polynomial.C A * Polynomial.X ^ k + Polynomial.C B) *
              Polynomial.C (n : K) := by ring
  rw [hXf', Polynomial.resultant_add_mul_right _ _ _ _ _ (by simp) (le_of_eq hfK_deg)]
  have hdeg_rhs : (Polynomial.C (-(((n - k : ℕ) : K) * A)) *
      ((Polynomial.X : Polynomial K) ^ k - Polynomial.C c)).natDegree ≤ k :=
    (Polynomial.natDegree_C_mul_le _ _).trans (X_pow_sub_C_natDegree_le k c)
  have hn_eq : n = k + (n - k) := by omega
  conv_lhs => arg 4; rw [hn_eq]
  rw [Polynomial.resultant_add_right_deg _ _ _ _ (n - k) hdeg_rhs, hfK_coeff_n, one_pow,
    one_mul, Polynomial.resultant_C_mul_right]
  congr 1
  have hfK_mod : fK = (Polynomial.X ^ n - Polynomial.C w) +
      (Polynomial.X ^ k - Polynomial.C c) * Polynomial.C A := by
    have hAw : A * c + B = -w := by
      dsimp only [c, w]
      field_simp [hnk_ne, hA_ne]
      rw [hcast_sub]
      ring
    dsimp only [fK]
    have hC_Aw : Polynomial.C B = -Polynomial.C w - Polynomial.C c * Polynomial.C A := by
      rw [← map_mul, ← map_neg, ← map_sub]
      congr 1
      linear_combination hAw
    rw [hC_Aw]
    ring
  rw [hfK_mod]
  exact Polynomial.resultant_add_mul_left _ _ _ _ _ (by simp; omega) (X_pow_sub_C_natDegree_le k c)

private theorem gcd_div_props {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    let d := Nat.gcd n k
    let n₁ := n / d
    let k₁ := k / d
    1 ≤ d ∧ d * n₁ = n ∧ d * k₁ = k ∧ k₁ < n₁ ∧ 1 ≤ k₁ ∧ Nat.Coprime n₁ k₁ := by
  intro d n₁ k₁
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left k (by omega)
  have hdn : d * n₁ = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hdk : d * k₁ = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  exact ⟨hd_pos, hdn, hdk, (Nat.mul_lt_mul_left hd_pos).mp (by rw [hdn, hdk]; exact hkn),
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n k)) hd_pos,
    Nat.coprime_div_gcd_div_gcd hd_pos⟩

private theorem discr_trinomial_inner_alg {K : Type v} [Field K] {n k n₁ k₁ : ℕ}
    (hngt : k₁ < n₁) (hnk_ne : ((n - k : ℕ) : K) ≠ 0) {A B : K} (hA_ne : A ≠ 0) :
    let c : K := -((n : K) * B) / (((n - k : ℕ) : K) * A)
    let w : K := ((k : K) * B) / ((n - k : ℕ) : K)
    (-(((n - k : ℕ) : K) * A)) ^ n₁ * ((-1 : K) ^ (n₁ - 1) * (w ^ k₁ - c ^ n₁)) =
      (-1 : K) ^ n₁ * B ^ k₁ *
        ((n : K) ^ n₁ * B ^ (n₁ - k₁) +
          (-1 : K) ^ (n₁ - 1) * ((n - k : ℕ) : K) ^ (n₁ - k₁) * (k : K) ^ k₁ * A ^ n₁) := by
  intro c w
  dsimp only [w, c]
  rw [div_pow, div_pow, neg_eq_neg_one_mul (((n - k : ℕ) : K) * A), mul_pow,
    neg_eq_neg_one_mul ((n : K) * B), mul_pow, mul_pow, mul_pow, mul_pow]
  have hnk_pow : ((n - k : ℕ) : K) ^ n₁ =
      ((n - k : ℕ) : K) ^ (n₁ - k₁) * ((n - k : ℕ) : K) ^ k₁ := by
    rw [← pow_add, Nat.sub_add_cancel hngt.le]
  have hB_pow : B ^ n₁ = B ^ k₁ * B ^ (n₁ - k₁) := by
    rw [← pow_add, Nat.add_sub_cancel' hngt.le]
  have hsign_2n : (-1 : K) ^ n₁ * (-1 : K) ^ (n₁ - 1) = -1 := by
    have : n₁ + (n₁ - 1) = 2 * (n₁ - 1) + 1 := by omega
    rw [← pow_add, this, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hterm1 : (((n - k : ℕ) : K) ^ n₁ * A ^ n₁) *
      ((k : K) ^ k₁ * B ^ k₁ / ((n - k : ℕ) : K) ^ k₁) =
      ((n - k : ℕ) : K) ^ (n₁ - k₁) * (k : K) ^ k₁ * A ^ n₁ * B ^ k₁ := by
    rw [hnk_pow]
    field_simp [pow_ne_zero k₁ hnk_ne]
  have hterm2 : (((n - k : ℕ) : K) ^ n₁ * A ^ n₁) *
      ((-1 : K) ^ n₁ * ((n : K) ^ n₁ * B ^ n₁) / (((n - k : ℕ) : K) ^ n₁ * A ^ n₁)) =
      (-1 : K) ^ n₁ * (n : K) ^ n₁ * B ^ k₁ * B ^ (n₁ - k₁) := by
    rw [mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero n₁ hnk_ne) (pow_ne_zero n₁ hA_ne)), hB_pow]
    ring
  calc (-1 : K) ^ n₁ * (((n - k : ℕ) : K) ^ n₁ * A ^ n₁) *
        ((-1 : K) ^ (n₁ - 1) * ((k : K) ^ k₁ * B ^ k₁ / ((n - k : ℕ) : K) ^ k₁ -
          (-1 : K) ^ n₁ * ((n : K) ^ n₁ * B ^ n₁) / (((n - k : ℕ) : K) ^ n₁ * A ^ n₁)))
      = ((-1 : K) ^ n₁ * (-1 : K) ^ (n₁ - 1)) *
          ((((n - k : ℕ) : K) ^ n₁ * A ^ n₁) *
              ((k : K) ^ k₁ * B ^ k₁ / ((n - k : ℕ) : K) ^ k₁) -
            (((n - k : ℕ) : K) ^ n₁ * A ^ n₁) *
              ((-1 : K) ^ n₁ * ((n : K) ^ n₁ * B ^ n₁) /
                (((n - k : ℕ) : K) ^ n₁ * A ^ n₁))) := by ring
    _ = (-1 : K) * (((n - k : ℕ) : K) ^ (n₁ - k₁) * (k : K) ^ k₁ * A ^ n₁ * B ^ k₁ -
          (-1 : K) ^ n₁ * (n : K) ^ n₁ * B ^ k₁ * B ^ (n₁ - k₁)) := by
        rw [hsign_2n, hterm1, hterm2]
    _ = (-1 : K) ^ n₁ * B ^ k₁ * ((n : K) ^ n₁ * B ^ (n₁ - k₁)) +
          ((-1 : K) ^ n₁ * (-1 : K) ^ (n₁ - 1)) * B ^ k₁ *
            (((n - k : ℕ) : K) ^ (n₁ - k₁) * (k : K) ^ k₁ * A ^ n₁) := by
        rw [hsign_2n]
        ring
    _ = (-1 : K) ^ n₁ * B ^ k₁ * ((n : K) ^ n₁ * B ^ (n₁ - k₁) +
          (-1 : K) ^ (n₁ - 1) * ((n - k : ℕ) : K) ^ (n₁ - k₁) * (k : K) ^ k₁ * A ^ n₁) := by ring

/-- R. G. Swan's (1962) exact all-`CommRing` general-`d = gcd(n, k)` trinomial discriminant formula
for `X ^ n + a X ^ k + b` (using Mathlib's `Polynomial.discr`). -/
theorem discr_trinomial_general {R : Type u} [CommRing R] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (a b : R) :
    let d := Nat.gcd n k
    let n₁ := n / d
    let k₁ := k / d
    Polynomial.discr
        ((Polynomial.X : Polynomial R) ^ n + Polynomial.C a * Polynomial.X ^ k + Polynomial.C b) =
      (-1 : R) ^ (n * (n - 1) / 2) * b ^ (k - 1) *
        ((n : R) ^ n₁ * b ^ (n₁ - k₁) +
          (-1 : R) ^ (n₁ - 1) * ((n - k : ℕ) : R) ^ (n₁ - k₁) *
            (k : R) ^ k₁ * a ^ n₁) ^ d := by
  dsimp only
  set d := Nat.gcd n k
  set n₁ := n / d
  set k₁ := k / d
  obtain ⟨hd_pos, hdn, hdk, hngt, _, _⟩ := gcd_div_props hk hkn
  let R₀ := MvPolynomial (Fin 2) ℤ
  let A₀ : R₀ := MvPolynomial.X 0
  let B₀ : R₀ := MvPolynomial.X 1
  let f₀ : Polynomial R₀ := Polynomial.X ^ n + Polynomial.C A₀ * Polynomial.X ^ k + Polynomial.C B₀
  have hf₀_mon : f₀.Monic := trinomial_monic hkn A₀ B₀
  have hf₀_deg : f₀.natDegree = n := trinomial_natDegree hkn A₀ B₀
  have hR₀_eq : f₀.discr =
      (-1 : R₀) ^ (n * (n - 1) / 2) * B₀ ^ (k - 1) *
        ((n : R₀) ^ n₁ * B₀ ^ (n₁ - k₁) +
          (-1 : R₀) ^ (n₁ - 1) * ((n - k : ℕ) : R₀) ^ (n₁ - k₁) *
            (k : R₀) ^ k₁ * A₀ ^ n₁) ^ d := by
    let K := FractionRing R₀
    let emb : R₀ →+* K := algebraMap R₀ K
    have hemb_inj : Function.Injective emb := IsFractionRing.injective R₀ K
    have : CharZero K := ⟨fun x y h => by
      have hR₀ : (x : R₀) = (y : R₀) := hemb_inj (by simpa using h)
      have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℤ))) hR₀
      simpa using h0⟩
    apply hemb_inj
    rw [← discr_map_of_monic emb hf₀_mon]
    set A : K := emb A₀
    set B : K := emb B₀
    have hA_ne : A ≠ 0 := fun h0 =>
      MvPolynomial.X_ne_zero 0 (hemb_inj (h0.trans (map_zero emb).symm))
    have hB_ne : B ≠ 0 := fun h0 =>
      MvPolynomial.X_ne_zero 1 (hemb_inj (h0.trans (map_zero emb).symm))
    have hnk_ne : ((n - k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let fK : Polynomial K := Polynomial.X ^ n + Polynomial.C A * Polynomial.X ^ k + Polynomial.C B
    have hfK_eq : f₀.map emb = fK := by simp [f₀, fK, A, B]
    rw [hfK_eq]
    have hfK_mon : fK.Monic := hfK_eq ▸ hf₀_mon.map emb
    have hfK_deg : fK.natDegree = n := by rw [← hfK_eq, hf₀_mon.natDegree_map emb, hf₀_deg]
    set c : K := -((n : K) * B) / (((n - k : ℕ) : K) * A)
    set w : K := ((k : K) * B) / ((n - k : ℕ) : K)
    have hc_ne : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hn_ne hB_ne))
      (mul_ne_zero hnk_ne hA_ne)
    have hres_eq : (-1 : K) ^ n * B * Polynomial.resultant fK fK.derivative n (n - 1) =
        (-1 : K) ^ n * B * (B ^ (k - 1) *
          ((n : K) ^ n₁ * B ^ (n₁ - k₁) +
            (-1 : K) ^ (n₁ - 1) * ((n - k : ℕ) : K) ^ (n₁ - k₁) *
              (k : K) ^ k₁ * A ^ n₁) ^ d) := by
      have hstep := resultant_trinomial_mul_X_deriv hk hkn hA_ne (B := B)
      have hres_euclid := resultant_X_pow_sub_C (n + k) n k le_rfl (by omega) hk w c hc_ne
      dsimp only at hstep hres_euclid
      rw [hstep, hres_euclid, show (-(((n - k : ℕ) : K) * A)) ^ n =
        ((-(((n - k : ℕ) : K) * A)) ^ n₁) ^ d by rw [← pow_mul, mul_comm n₁ d, hdn], ← mul_pow,
        discr_trinomial_inner_alg hngt hnk_ne hA_ne, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        mul_comm n₁ d, hdn, mul_comm k₁ d, hdk,
        show B ^ k = B * B ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk]]
      ring
    have hfactor_ne : (-1 : K) ^ n * B ≠ 0 :=
      mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) hB_ne
    rw [discr_eq_sign_mul_resultant hfK_mon (by omega), hfK_deg,
      mul_left_cancel₀ hfactor_ne hres_eq]
    simp only [map_mul, map_pow, map_neg, map_one, map_add, map_natCast, A, B]
    ring
  let evalR : R₀ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b]
  have hevA : evalR A₀ = a := by
    dsimp only [evalR, A₀]
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  have hevB : evalR B₀ = b := by
    dsimp only [evalR, B₀]
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  have hf_map : f₀.map evalR =
      (Polynomial.X : Polynomial R) ^ n + Polynomial.C a * Polynomial.X ^ k + Polynomial.C b := by
    simp [f₀, hevA, hevB]
  have hspec := congrArg evalR hR₀_eq
  rw [← discr_map_of_monic evalR hf₀_mon, hf_map] at hspec
  simp only [map_mul, map_pow, map_neg, map_one, map_add, map_natCast, hevA, hevB] at hspec
  exact hspec

/-- Swan's (1962) coprime trinomial discriminant formula (`Nat.Coprime n k`, using Mathlib's
`Polynomial.discr`). -/
theorem discr_trinomial {R : Type u} [CommRing R] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (hcop : Nat.Coprime n k) (a b : R) :
    Polynomial.discr
        ((Polynomial.X : Polynomial R) ^ n + Polynomial.C a * Polynomial.X ^ k + Polynomial.C b) =
      (-1 : R) ^ (n * (n - 1) / 2) * b ^ (k - 1) *
        ((n : R) ^ n * b ^ (n - k) +
          (-1 : R) ^ (n - 1) * ((n - k : ℕ) : R) ^ (n - k) * (k : R) ^ k * a ^ n) := by
  have h := discr_trinomial_general (R := R) hk hkn a b
  dsimp only at h
  rw [hcop.gcd_eq_one, Nat.div_one, Nat.div_one, pow_one] at h
  exact h

/-- Swan's (1962) 4-case computable boolean parity classifier for squarefree binary trinomials
`X ^ n + X ^ k + 1 ∈ (ZMod 2)[X]` with `1 ≤ k < n` and `¬ (n % 2 = 0 ∧ k % 2 = 0)`: returns `true`
iff the number of distinct monic irreducible factors is even. -/
@[expose] def swanSquarefreeEvenFactors (n k : ℕ) : Bool :=
  if n % 2 = 0 then
    if n = 2 * k then false
    else decide ((n * k / 2) % 4 = 0 ∨ (n * k / 2) % 4 = 1)
  else
    let ke := if k % 2 = 0 then k else n - k
    if 2 * n % ke ≠ 0 then decide (n % 8 = 3 ∨ n % 8 = 5)
    else decide (n % 8 = 1 ∨ n % 8 = 7)

private theorem squarefree_of_discr_ne_zero {F : Type u} [Field F] {f : Polynomial F}
    (hf : f.Monic) (hn : 1 ≤ f.natDegree) (hdisc : f.discr ≠ 0) : Squarefree f := by
  have hres_ne : Polynomial.resultant f f.derivative f.natDegree (f.natDegree - 1) ≠ 0 := by
    intro h0
    apply hdisc
    rw [discr_eq_sign_mul_resultant hf hn, h0, mul_zero]
  have hres_ne' : Polynomial.resultant f f.derivative f.natDegree f.derivative.natDegree ≠ 0 := by
    intro h0
    apply hres_ne
    have hle : f.derivative.natDegree ≤ f.natDegree - 1 := by
      have := Polynomial.natDegree_derivative_le f
      omega
    have hadd := Polynomial.resultant_add_right_deg (f := f) (g := f.derivative)
      (m := f.natDegree) (n := f.derivative.natDegree)
      (f.natDegree - 1 - f.derivative.natDegree) le_rfl
    rw [Nat.add_sub_cancel' hle, h0, mul_zero] at hadd
    exact hadd
  have hcop : IsCoprime f f.derivative :=
    (Polynomial.isUnit_resultant_iff_isCoprime hf).mp (isUnit_iff_ne_zero.mpr hres_ne')
  intro r ⟨q, hq⟩
  have hr_dvd_f : r ∣ f := ⟨r * q, by rw [hq]; ring⟩
  have hr_dvd_f' : r ∣ f.derivative := by
    have hd := congrArg Polynomial.derivative hq
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at hd
    refine ⟨(r.derivative + r.derivative) * q + r * q.derivative, ?_⟩
    rw [hd]
    ring
  obtain ⟨u, v, huv⟩ := hcop
  exact isUnit_of_dvd_one (by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right hr_dvd_f u) (dvd_mul_of_dvd_right hr_dvd_f' v))

private theorem swan_trinomial_squarefree_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    Squarefree ((Polynomial.X : Polynomial (ZMod 2)) ^ n + Polynomial.X ^ k + 1) ↔
      ¬ (n % 2 = 0 ∧ k % 2 = 0) := by
  set f : Polynomial (ZMod 2) := Polynomial.X ^ n + Polynomial.X ^ k + 1
  let fZ : Polynomial ℤ := Polynomial.X ^ n + Polynomial.C 1 * Polynomial.X ^ k + Polynomial.C 1
  have hfZ_mon : fZ.Monic := trinomial_monic hkn (1 : ℤ) 1
  have hfZ_deg : fZ.natDegree = n := trinomial_natDegree hkn (1 : ℤ) 1
  have hfZ_map : fZ.map (Int.castRingHom (ZMod 2)) = f := by simp [fZ, f]
  constructor
  · rintro hsq ⟨hn2, hk2⟩
    let g : Polynomial (ZMod 2) := Polynomial.X ^ (n / 2) + Polynomial.X ^ (k / 2) + 1
    have hg_sq : g * g = f := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h2 : g ^ 2 = f := by
        dsimp only [g, f]
        rw [add_pow_char (R := Polynomial (ZMod 2)) (p := 2),
          add_pow_char (R := Polynomial (ZMod 2)) (p := 2),
          ← pow_mul, ← pow_mul, one_pow, show n / 2 * 2 = n by omega,
          show k / 2 * 2 = k by omega]
      rwa [sq] at h2
    have hg_unit : IsUnit g := hsq g ⟨1, by rw [hg_sq, mul_one]⟩
    have hg_eq1 : g = Polynomial.X ^ (n / 2) + Polynomial.C 1 * Polynomial.X ^ (k / 2) +
        Polynomial.C 1 := by simp [g]
    have hg_deg : g.natDegree = n / 2 := hg_eq1 ▸ trinomial_natDegree (by omega) (1 : ZMod 2) 1
    have hdeg0 := ((isUnit_poly_iff_natDegree_zero g).mp hg_unit).left
    omega
  · intro hnot
    have hdisc_odd : fZ.discr % 2 = 1 := by
      have hdiscZ : fZ.discr = (-1 : ℤ) ^ (n * (n - 1) / 2) *
          ((n : ℤ) ^ (n / Nat.gcd n k) + (-1 : ℤ) ^ (n / Nat.gcd n k - 1) *
            ((n - k : ℕ) : ℤ) ^ (n / Nat.gcd n k - k / Nat.gcd n k) *
            (k : ℤ) ^ (k / Nat.gcd n k)) ^ Nat.gcd n k := by
        simpa [fZ] using discr_trinomial_general (R := ℤ) hk hkn 1 1
      rw [hdiscZ]
      set d := Nat.gcd n k
      set n₁ := n / d
      set k₁ := k / d
      have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left k (by omega)
      have hngt : k₁ < n₁ := (Nat.mul_lt_mul_left hd_pos).mp (by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left n k),
          Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)]
        exact hkn)
      have hn₁_pos : 1 ≤ n₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left n k)) hd_pos
      have hsign_odd : ∀ m : ℕ, ((-1 : ℤ) ^ m) % 2 = 1 := fun m => by
        rcases Nat.even_or_odd m with h | h
        · rw [h.neg_one_pow]
          decide
        · rw [h.neg_one_pow]
          decide
      have hbase_odd : ((n : ℤ) ^ n₁ + (-1 : ℤ) ^ (n₁ - 1) *
          ((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) % 2 = 1 := by
        by_cases hn2 : n % 2 = 0
        · have h1 : ((n : ℤ) ^ n₁) % 2 = 0 := Int.emod_eq_zero_of_dvd
            (dvd_pow (Int.dvd_of_emod_eq_zero (by omega)) (by omega))
          have hp1 : (((n - k : ℕ) : ℤ) ^ (n₁ - k₁)) % 2 = 1 := by
            rw [int_pow_emod, show ((n - k : ℕ) : ℤ) % 2 = 1 by omega, one_pow]
            decide
          have hp2 : ((k : ℤ) ^ k₁) % 2 = 1 := by
            rw [int_pow_emod, show (k : ℤ) % 2 = 1 by omega, one_pow]
            decide
          have hm1 : ((-1 : ℤ) ^ (n₁ - 1) * ((n - k : ℕ) : ℤ) ^ (n₁ - k₁)) % 2 = 1 := by
            rw [Int.mul_emod, hsign_odd, hp1]
            decide
          have hm2 : ((-1 : ℤ) ^ (n₁ - 1) * ((n - k : ℕ) : ℤ) ^ (n₁ - k₁) *
              (k : ℤ) ^ k₁) % 2 = 1 := by
            rw [Int.mul_emod, hm1, hp2]
            decide
          rw [Int.add_emod, h1, zero_add, hm2]
          decide
        · have hp_n : ((n : ℤ) ^ n₁) % 2 = 1 := by
            rw [int_pow_emod, show (n : ℤ) % 2 = 1 by omega, one_pow]
            decide
          have h2_term : (((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) % 2 = 0 := by
            by_cases hk2 : k % 2 = 0
            · have hk₁_pos : 1 ≤ k₁ :=
                Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n k)) hd_pos
              exact Int.emod_eq_zero_of_dvd
                (dvd_mul_of_dvd_right (dvd_pow (Int.dvd_of_emod_eq_zero (by omega)) (by omega)) _)
            · exact Int.emod_eq_zero_of_dvd
                (dvd_mul_of_dvd_left (dvd_pow (Int.dvd_of_emod_eq_zero (by omega)) (by omega)) _)
          rw [Int.add_emod, hp_n, mul_assoc, Int.mul_emod, h2_term, mul_zero]
          decide
      rw [Int.mul_emod, hsign_odd, int_pow_emod, hbase_odd, one_pow]
      decide
    have hf_mon : f.Monic := hfZ_map ▸ hfZ_mon.map (Int.castRingHom (ZMod 2))
    have hf_deg : f.natDegree = n := hfZ_map ▸ hfZ_deg ▸ hfZ_mon.natDegree_map _
    refine squarefree_of_discr_ne_zero hf_mon (by omega) ?_
    rw [← hfZ_map, discr_map_of_monic (Int.castRingHom (ZMod 2)) hfZ_mon]
    intro h0
    have hd2 : (2 : ℤ) ∣ fZ.discr := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    omega

private theorem swan_trinomial_even_n_two_k_mod8 {k : ℕ} (hk : 1 ≤ k) (hk2 : k % 2 = 1) :
    ((Polynomial.X : Polynomial ℤ) ^ (2 * k) + Polynomial.C 1 * Polynomial.X ^ k +
      Polynomial.C 1).discr % 8 ≠ 1 := by
  have hdisc := discr_trinomial_general (R := ℤ) hk (by omega : k < 2 * k) 1 1
  dsimp only at hdisc
  have hd_eq : Nat.gcd (2 * k) k = k := Nat.gcd_eq_right (dvd_mul_left k 2)
  have hn₁_eq : 2 * k / k = 2 := Nat.mul_div_cancel 2 (by omega)
  have hk₁_eq : k / k = 1 := Nat.div_self (by omega)
  have htri_odd : (2 * k * (2 * k - 1) / 2) % 2 = 1 := by
    have h1 : 2 * k * (2 * k - 1) / 2 = k * (2 * k - 1) := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rw [h1, Nat.mul_mod, hk2]
    omega
  have hsign_tri : (-1 : ℤ) ^ (2 * k * (2 * k - 1) / 2) = -1 :=
    (Nat.odd_iff.mpr htri_odd).neg_one_pow
  rw [hdisc, hd_eq, hn₁_eq, hk₁_eq, hsign_tri]
  simp only [one_pow, mul_one, Nat.reduceSub, pow_one]
  have hbase_eq : ((2 * k : ℕ) : ℤ) ^ 2 + (-1 : ℤ) * ((2 * k - k : ℕ) : ℤ) * (k : ℤ) =
      3 * (k : ℤ) ^ 2 := by
    rw [show ((2 * k - k : ℕ) : ℤ) = (k : ℤ) by omega]
    push_cast
    ring
  rw [hbase_eq]
  have h3k_mod8 : (3 * (k : ℤ) ^ 2) % 8 = 3 := by
    rw [Int.mul_emod, odd_int_sq_mod_eight (by omega)]
    decide
  have h3k_pow8 : ((3 * (k : ℤ) ^ 2) ^ k) % 8 = 3 := by
    rw [odd_int_pow_mod_eight (by omega) hk2, h3k_mod8]
  have hfin : ((-1 : ℤ) * (3 * (k : ℤ) ^ 2) ^ k) % 8 = 5 := by
    rw [Int.mul_emod, h3k_pow8]
    decide
  rw [hfin]
  decide

private theorem gcd_odd_and_div_mod_two {n k : ℕ} (hnot : ¬ (n % 2 = 0 ∧ k % 2 = 0)) :
    let d := Nat.gcd n k
    d % 2 = 1 ∧ (n / d) % 2 = n % 2 ∧ (k / d) % 2 = k % 2 := by
  intro d
  have hd_odd : d % 2 = 1 := by
    by_contra hev
    have hd2 : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
    exact hnot ⟨Nat.mod_eq_zero_of_dvd (dvd_trans hd2 (Nat.gcd_dvd_left n k)),
      Nat.mod_eq_zero_of_dvd (dvd_trans hd2 (Nat.gcd_dvd_right n k))⟩
  have hdn := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hdk := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  refine ⟨hd_odd, ?_, ?_⟩
  · have h : (d * (n / d)) % 2 = n % 2 := by rw [hdn]
    rw [Nat.mul_mod, hd_odd, one_mul, Nat.mod_mod] at h
    exact h
  · have h : (d * (k / d)) % 2 = k % 2 := by rw [hdk]
    rw [Nat.mul_mod, hd_odd, one_mul, Nat.mod_mod] at h
    exact h

private theorem swan_even_n_base_pow_mod8 {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hn2 : n % 2 = 0)
    (hk2 : k % 2 = 1) (h2k : n ≠ 2 * k) :
    let d := Nat.gcd n k
    let n₁ := n / d
    let k₁ := k / d
    (((n : ℤ) ^ n₁ + (-1 : ℤ) ^ (n₁ - 1) *
      ((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) ^ d) % 8 = (1 - (n : ℤ) * (k : ℤ)) % 8 := by
  intro d n₁ k₁
  obtain ⟨_, hdn, hdk, hngt, _, _⟩ :
      1 ≤ d ∧ d * n₁ = n ∧ d * k₁ = k ∧ k₁ < n₁ ∧ 1 ≤ k₁ ∧ Nat.Coprime n₁ k₁ :=
    gcd_div_props hk hkn
  obtain ⟨hd_odd, hn₁_mod, hk₁_mod⟩ :
      d % 2 = 1 ∧ n₁ % 2 = n % 2 ∧ k₁ % 2 = k % 2 :=
    gcd_odd_and_div_mod_two (n := n) (k := k) (by omega)
  have hn₁_even : n₁ % 2 = 0 := hn₁_mod.trans hn2
  have hk₁_odd : k₁ % 2 = 1 := hk₁_mod.trans hk2
  have hn₁_ge4 : 4 ≤ n₁ := by
    by_contra hlt
    have hn₁_2 : n₁ = 2 := by omega
    have hk₁_1 : k₁ = 1 := by omega
    exact h2k (by rw [← hdn, ← hdk, hn₁_2, hk₁_1]; ring)
  have hn_pow8 : ((n : ℤ) ^ n₁) % 8 = 0 := by
    have h2n : (2 : ℤ) ∣ (n : ℤ) := Int.dvd_of_emod_eq_zero (by omega)
    have h16 : (2 : ℤ) ^ 4 ∣ (n : ℤ) ^ n₁ :=
      dvd_trans (pow_dvd_pow (2 : ℤ) hn₁_ge4) (pow_dvd_pow_of_dvd h2n n₁)
    exact Int.emod_eq_zero_of_dvd (dvd_trans (by decide : (8 : ℤ) ∣ 2 ^ 4) h16)
  have hsign_n1 : (-1 : ℤ) ^ (n₁ - 1) = -1 :=
    (Nat.odd_iff.mpr (by omega : (n₁ - 1) % 2 = 1)).neg_one_pow
  have hbase_mod8 : ((n : ℤ) ^ n₁ + (-1 : ℤ) ^ (n₁ - 1) *
      ((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) % 8 = (1 - (n : ℤ) * (k : ℤ)) % 8 := by
    have hprod : -(((n - k : ℕ) : ℤ) * (k : ℤ)) = (k : ℤ) ^ 2 - (n : ℤ) * (k : ℤ) := by
      rw [Nat.cast_sub hkn.le]
      ring
    have hneg8 : ∀ u v : ℤ, u % 8 = v % 8 → (-u) % 8 = (-v) % 8 := fun u v h => by omega
    have hneg_prod : (-1 : ℤ) * ((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁ =
        -(((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) := by ring
    have hmul8 : (((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) % 8 =
        (((n - k : ℕ) : ℤ) * (k : ℤ)) % 8 := by
      rw [Int.mul_emod, odd_int_pow_mod_eight (by omega) (by omega),
        odd_int_pow_mod_eight (by omega) hk₁_odd, ← Int.mul_emod]
    rw [hsign_n1, hneg_prod, Int.add_emod, hn_pow8, zero_add, Int.emod_emod,
      hneg8 _ _ hmul8, hprod, Int.sub_emod, odd_int_sq_mod_eight (by omega)]
    omega
  have hodd_b : ((n : ℤ) ^ n₁ + (-1 : ℤ) ^ (n₁ - 1) *
      ((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) % 2 = 1 := by
    have h28 : ∀ a : ℤ, a % 2 = (a % 8) % 2 := fun a => by omega
    have hnk_ev : ((n : ℤ) * (k : ℤ)) % 2 = 0 := by
      rw [Int.mul_emod, show (n : ℤ) % 2 = 0 by omega, zero_mul]
      decide
    rw [h28, hbase_mod8, ← h28]
    omega
  rw [odd_int_pow_mod_eight hodd_b hd_odd, hbase_mod8]

private theorem swan_trinomial_even_n_mod8 {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hn2 : n % 2 = 0)
    (hk2 : k % 2 = 1) :
    let fZ : Polynomial ℤ := Polynomial.X ^ n + Polynomial.C 1 * Polynomial.X ^ k + Polynomial.C 1
    fZ.discr % 8 = 1 ↔
      (if n = 2 * k then false else decide ((n * k / 2) % 4 = 0 ∨ (n * k / 2) % 4 = 1)) = true := by
  intro fZ
  by_cases h2k : n = 2 * k
  · subst h2k
    simp only [↓reduceIte, Bool.false_eq_true, iff_false]
    exact swan_trinomial_even_n_two_k_mod8 hk hk2
  · rw [ite_eq_right h2k, decide_eq_true_iff]
    set m := n / 2
    have hn_eq2m : n = 2 * m := by omega
    have hnk_half : n * k / 2 = m * k := by
      rw [hn_eq2m, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    have htri_par : (n * (n - 1) / 2) % 2 = m % 2 := by
      have h1 : n * (n - 1) / 2 = m * (2 * m - 1) := by
        rw [hn_eq2m, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
      rw [h1, Nat.mul_mod, show (2 * m - 1) % 2 = 1 by omega, mul_one, Nat.mod_mod]
    have hdiscZ : fZ.discr = (-1 : ℤ) ^ (n * (n - 1) / 2) *
        ((n : ℤ) ^ (n / Nat.gcd n k) + (-1 : ℤ) ^ (n / Nat.gcd n k - 1) *
          ((n - k : ℕ) : ℤ) ^ (n / Nat.gcd n k - k / Nat.gcd n k) *
          (k : ℤ) ^ (k / Nat.gcd n k)) ^ Nat.gcd n k :=
      by simpa [fZ] using discr_trinomial_general (R := ℤ) hk hkn 1 1
    have hbase_pow8 := swan_even_n_base_pow_mod8 hk hkn hn2 hk2 h2k
    dsimp only at hbase_pow8
    rw [hdiscZ, hnk_half]
    have hneg8 : ∀ u v : ℤ, u % 8 = v % 8 → (-u) % 8 = (-v) % 8 := fun u v h => by omega
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hsign : (-1 : ℤ) ^ (n * (n - 1) / 2) = 1 :=
        (Nat.even_iff.mpr (by rw [htri_par, ht]; omega)).neg_one_pow
      rw [hsign, one_mul, hbase_pow8, hn_eq2m, ht, show k = 2 * (k / 2) + 1 by omega]
      have hL : (1 - ((2 * (t + t) : ℕ) : ℤ) * ((2 * (k / 2) + 1 : ℕ) : ℤ)) % 8 =
          (1 - 4 * (t : ℤ)) % 8 := by
        have : (1 : ℤ) - ((2 * (t + t) : ℕ) : ℤ) * ((2 * (k / 2) + 1 : ℕ) : ℤ) =
            (1 - 4 * (t : ℤ)) - 8 * ((t : ℤ) * ((k / 2 : ℕ) : ℤ)) := by
          push_cast
          ring
        rw [this]
        omega
      have hR : ((t + t) * (2 * (k / 2) + 1)) % 4 = (2 * t) % 4 := by
        have : (t + t) * (2 * (k / 2) + 1) = 4 * (t * (k / 2)) + 2 * t := by ring
        rw [this]
        omega
      rw [hL, hR]
      omega
    · have hsign : (-1 : ℤ) ^ (n * (n - 1) / 2) = -1 :=
        (Nat.odd_iff.mpr (by rw [htri_par, ht]; omega)).neg_one_pow
      rw [hsign, neg_one_mul, hneg8 _ _ hbase_pow8, hn_eq2m, ht]
      have h1 : -((1 : ℤ) - ((2 * (2 * t + 1) : ℕ) : ℤ) * (k : ℤ)) =
          2 * (((2 * t + 1) * k : ℕ) : ℤ) - 1 := by
        push_cast
        ring
      rw [h1]
      have hmk_odd : ((2 * t + 1) * k) % 2 = 1 := by
        rw [Nat.mul_mod, show (2 * t + 1) % 2 = 1 by omega, hk2]
      omega

private theorem tri_half_mod_two_of_odd {n : ℕ} (hn_odd : n % 2 = 1) :
    (n * (n - 1) / 2) % 2 = if n % 8 = 3 ∨ n % 8 = 7 then 1 else 0 := by
  set q8 := n / 8
  have h1 : n = 8 * q8 + n % 8 := (Nat.div_add_mod n 8).symm
  have hstep : ∀ r : ℕ, r % 2 = 1 → n % 8 = r → (n * (n - 1) / 2) % 2 = (r / 2) % 2 := by
    intro r hr hmod
    have hs : n - 1 = 2 * (4 * q8 + r / 2) := by omega
    have hprod : n * (n - 1) / 2 = (8 * q8 + r) * (4 * q8 + r / 2) := by
      rw [hs, ← mul_assoc, mul_comm n 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide), h1, hmod]
    rw [hprod, Nat.mul_mod, show (8 * q8 + r) % 2 = 1 by omega,
      show (4 * q8 + r / 2) % 2 = (r / 2) % 2 by omega, one_mul, Nat.mod_mod]
  have hn_mod : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases hn_mod with h | h | h | h
  · rw [hstep 1 (by decide) h, h]
    decide
  · rw [hstep 3 (by decide) h, h]
    decide
  · rw [hstep 5 (by decide) h, h]
    decide
  · rw [hstep 7 (by decide) h, h]
    decide

private theorem swan_odd_n_second_term_mod8 {d ev od e_exp o_exp : ℕ} (hd_odd : d % 2 = 1)
    (hev : ev % 2 = 0) (hod : od % 2 = 1) (he_ev : e_exp % 2 = 0) (he2 : 2 ≤ e_exp)
    (heq : ev = d * e_exp) :
    ((ev : ℤ) ^ e_exp * (od : ℤ) ^ o_exp) % 8 = if e_exp = 2 then 4 else 0 := by
  by_cases h2 : e_exp = 2
  · rw [ite_eq_left h2, h2]
    have hev_eq : ev = 2 * d := by rw [heq, h2, mul_comm]
    have hsq4 : ((ev : ℤ) ^ 2) % 8 = 4 := by
      rw [hev_eq]
      have h4d : ((2 * d : ℕ) : ℤ) ^ 2 = 4 * (d : ℤ) ^ 2 := by
        push_cast
        ring
      rw [h4d, Int.mul_emod, odd_int_sq_mod_eight (by omega)]
      decide
    have hod_pow : ((od : ℤ) ^ o_exp) % 2 = 1 := by
      rw [int_pow_emod, show (od : ℤ) % 2 = 1 by omega, one_pow]
      decide
    rw [Int.mul_emod, hsq4]
    omega
  · rw [ite_eq_right h2]
    have hge4 : 4 ≤ e_exp := by omega
    have h2ev : (2 : ℤ) ∣ (ev : ℤ) := Int.dvd_of_emod_eq_zero (by omega)
    have h16 : (2 : ℤ) ^ 4 ∣ (ev : ℤ) ^ e_exp :=
      dvd_trans (pow_dvd_pow (2 : ℤ) hge4) (pow_dvd_pow_of_dvd h2ev e_exp)
    exact Int.emod_eq_zero_of_dvd
      (dvd_mul_of_dvd_left (dvd_trans (by decide : (8 : ℤ) ∣ 2 ^ 4) h16) _)

private theorem swan_trinomial_odd_n_mod8 {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hn_odd : n % 2 = 1) :
    let fZ : Polynomial ℤ := Polynomial.X ^ n + Polynomial.C 1 * Polynomial.X ^ k + Polynomial.C 1
    let ke := if k % 2 = 0 then k else n - k
    fZ.discr % 8 = 5 ↔
      (if 2 * n % ke ≠ 0 then decide (n % 8 = 3 ∨ n % 8 = 5)
       else decide (n % 8 = 1 ∨ n % 8 = 7)) = true := by
  intro fZ ke
  have hgp := gcd_div_props hk hkn
  have hgo := gcd_odd_and_div_mod_two (n := n) (k := k) (by omega)
  dsimp only at hgp hgo
  set d := Nat.gcd n k
  set n₁ := n / d
  set k₁ := k / d
  obtain ⟨hd_pos, hdn, hdk, hngt, hk₁_pos, hcop⟩ := hgp
  obtain ⟨hd_odd, hn₁_mod, _⟩ := hgo
  have hn₁_odd : n₁ % 2 = 1 := hn₁_mod.trans hn_odd
  let ke₁ : ℕ := if k % 2 = 0 then k₁ else n₁ - k₁
  have hke_even : ke % 2 = 0 := by
    dsimp only [ke]
    split_ifs <;> omega
  have hke_eq : d * ke₁ = ke := by
    dsimp only [ke, ke₁]
    split_ifs
    · exact hdk
    · rw [Nat.mul_sub, hdn, hdk]
  have hke₁_even : ke₁ % 2 = 0 := by
    have : (d * ke₁) % 2 = 0 := by rw [hke_eq]; exact hke_even
    rw [Nat.mul_mod, hd_odd] at this
    omega
  have hke₁_ge2 : 2 ≤ ke₁ := by
    have hpos : 1 ≤ ke₁ := by
      dsimp only [ke₁]
      split_ifs <;> omega
    omega
  have hdiv_iff : 2 * n % ke = 0 ↔ ke₁ = 2 := by
    constructor
    · intro h0
      have hdvd : ke ∣ 2 * n := Nat.dvd_of_mod_eq_zero h0
      have hdvd₁ : ke₁ ∣ 2 * n₁ := by
        rw [← hke_eq, ← hdn, show 2 * (d * n₁) = d * (2 * n₁) by ring] at hdvd
        exact (Nat.mul_dvd_mul_iff_left hd_pos).mp hdvd
      have hcop_ke : Nat.Coprime ke₁ n₁ := by
        dsimp only [ke₁]
        split_ifs
        · exact hcop.symm
        · rw [Nat.coprime_comm]
          exact (Nat.coprime_self_sub_right hngt.le).mpr hcop
      have hle2 : ke₁ ≤ 2 := Nat.le_of_dvd (by decide) (hcop_ke.dvd_of_dvd_mul_right hdvd₁)
      omega
    · intro heq2
      refine Nat.mod_eq_zero_of_dvd ?_
      rw [← hke_eq, heq2, ← hdn]
      exact ⟨n₁, by ring⟩
  have hsecond_mod8 : (((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) % 8 =
      if ke₁ = 2 then 4 else 0 := by
    by_cases hk2 : k % 2 = 0
    · have hke₁_v : ke₁ = k₁ := by simp [ke₁, hk2]
      rw [mul_comm, hke₁_v]
      exact swan_odd_n_second_term_mod8 hd_odd hk2 (by omega) (hke₁_v ▸ hke₁_even)
        (hke₁_v ▸ hke₁_ge2) hdk.symm
    · have hke_v : ke = n - k := by simp [ke, hk2]
      have hke₁_v : ke₁ = n₁ - k₁ := by simp [ke₁, hk2]
      rw [hke₁_v]
      exact swan_odd_n_second_term_mod8 hd_odd (by omega) (by omega) (hke₁_v ▸ hke₁_even)
        (hke₁_v ▸ hke₁_ge2) (hke_v ▸ hke₁_v ▸ hke_eq.symm)
  have hdiscZ : fZ.discr = (-1 : ℤ) ^ (n * (n - 1) / 2) *
      ((n : ℤ) ^ n₁ + (-1 : ℤ) ^ (n₁ - 1) * ((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) ^ d := by
    simpa [fZ] using discr_trinomial_general (R := ℤ) hk hkn 1 1
  have hsign_n1 : (-1 : ℤ) ^ (n₁ - 1) = 1 :=
    (Nat.even_iff.mpr (by omega : (n₁ - 1) % 2 = 0)).neg_one_pow
  have hdisc_mod8 : fZ.discr % 8 =
      ((-1 : ℤ) ^ (n * (n - 1) / 2) * ((n : ℤ) + if ke₁ = 2 then 4 else 0)) % 8 := by
    rw [hdiscZ, hsign_n1, one_mul]
    have hbase_mod8 : ((n : ℤ) ^ n₁ + ((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) % 8 =
        ((n : ℤ) + if ke₁ = 2 then 4 else 0) % 8 := by
      rw [Int.add_emod, odd_int_pow_mod_eight (by omega) hn₁_odd, hsecond_mod8]
      split_ifs <;> omega
    have hbase_odd : ((n : ℤ) ^ n₁ + ((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) % 2 = 1 := by
      have h28 : ∀ a : ℤ, a % 2 = (a % 8) % 2 := fun a => by omega
      rw [h28, hbase_mod8]
      split_ifs <;> omega
    rw [Int.mul_emod, odd_int_pow_mod_eight hbase_odd hd_odd, hbase_mod8, ← Int.mul_emod]
  have hsign_tri : (-1 : ℤ) ^ (n * (n - 1) / 2) = if n % 8 = 3 ∨ n % 8 = 7 then -1 else 1 := by
    split_ifs with h
    · exact (Nat.odd_iff.mpr (by rw [tri_half_mod_two_of_odd hn_odd, ite_eq_left h])).neg_one_pow
    · exact (Nat.even_iff.mpr (by rw [tri_half_mod_two_of_odd hn_odd, ite_eq_right h])).neg_one_pow
  rw [hdisc_mod8, hsign_tri]
  by_cases hke2 : 2 * n % ke ≠ 0
  · have hne2 : ke₁ ≠ 2 := fun h => hke2 (hdiv_iff.mpr h)
    rw [ite_eq_left hke2, ite_eq_right hne2, add_zero, decide_eq_true_iff]
    split_ifs <;> omega
  · have heq2 : ke₁ = 2 := hdiv_iff.mp (not_not.mp hke2)
    rw [ite_eq_right hke2, ite_eq_left heq2, decide_eq_true_iff]
    split_ifs <;> omega

/-- R. G. Swan's (1962) complete 4-case squarefree and irreducible-factor-parity classification for
binary trinomials `X ^ n + X ^ k + 1 ∈ (ZMod 2)[X]`. -/
theorem swan_zmod_two_trinomial_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    let f : Polynomial (ZMod 2) := Polynomial.X ^ n + Polynomial.X ^ k + 1
    (Squarefree f ↔ ¬ (n % 2 = 0 ∧ k % 2 = 0)) ∧
    (¬ (n % 2 = 0 ∧ k % 2 = 0) →
      (monicIrredFactorCount (ZMod 2) f % 2 = 0 ↔ swanSquarefreeEvenFactors n k = true)) := by
  dsimp only
  refine ⟨swan_trinomial_squarefree_iff hk hkn, fun hnot => ?_⟩
  set fZ : Polynomial ℤ := Polynomial.X ^ n + Polynomial.C 1 * Polynomial.X ^ k + Polynomial.C 1
  have hmap : fZ.map (Int.castRingHom (ZMod 2)) =
      (Polynomial.X : Polynomial (ZMod 2)) ^ n + Polynomial.X ^ k + 1 := by simp [fZ]
  have hfZ_mon : fZ.Monic := trinomial_monic hkn (1 : ℤ) 1
  have hfZ_deg : fZ.natDegree = n := trinomial_natDegree hkn (1 : ℤ) 1
  have hcar_all := carlitz_stickelberger_mod_eight hfZ_mon
    (hmap ▸ (swan_trinomial_squarefree_iff hk hkn).mpr hnot)
  have hcar := hcar_all.right.right
  rw [hmap, hfZ_deg] at hcar
  unfold swanSquarefreeEvenFactors
  by_cases hn2 : n % 2 = 0
  · rw [ite_eq_left hn2]
    have hcar' : monicIrredFactorCount (ZMod 2)
        ((Polynomial.X : Polynomial (ZMod 2)) ^ n + Polynomial.X ^ k + 1) % 2 = 0 ↔
        fZ.discr % 8 = 1 := by simpa [hn2] using hcar
    rw [hcar']
    exact swan_trinomial_even_n_mod8 hk hkn hn2 (by omega)
  · rw [ite_eq_right hn2]
    have hcar' : monicIrredFactorCount (ZMod 2)
        ((Polynomial.X : Polynomial (ZMod 2)) ^ n + Polynomial.X ^ k + 1) % 2 = 0 ↔
        fZ.discr % 8 = 5 := by
      have hmem := hcar_all.right.left
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      have h1 : monicIrredFactorCount (ZMod 2)
          ((Polynomial.X : Polynomial (ZMod 2)) ^ n + Polynomial.X ^ k + 1) % 2 = 1 ↔
          fZ.discr % 8 = 1 := by simpa [show n % 2 = 1 by omega] using hcar
      rcases hmem with h1' | h5'
      · simp [h1', h1.mpr h1']
      · have hne1 : fZ.discr % 8 ≠ 1 := by omega
        have hne_odd : monicIrredFactorCount (ZMod 2)
            ((Polynomial.X : Polynomial (ZMod 2)) ^ n + Polynomial.X ^ k + 1) % 2 ≠ 1 :=
          fun h => hne1 (h1.mp h)
        simp [h5']
        omega
    rw [hcar']
    exact swan_trinomial_odd_n_mod8 hk hkn (by omega)

/-- Swan's (1962) `8 ∣ n` binary-trinomial reducibility theorem: whenever `8 ∣ n` and `1 ≤ k < n`,
`X ^ n + X ^ k + 1` is reducible over `ZMod 2`. -/
theorem swan_not_irreducible_trinomial_of_eight_dvd {n k : ℕ} (h8 : 8 ∣ n)
    (hk : 1 ≤ k) (hkn : k < n) :
    ¬ Irreducible ((Polynomial.X : Polynomial (ZMod 2)) ^ n + Polynomial.X ^ k + 1) := by
  intro hirr
  set f : Polynomial (ZMod 2) := Polynomial.X ^ n + Polynomial.X ^ k + 1
  have hf_eq1 : f = Polynomial.X ^ n + Polynomial.C 1 * Polynomial.X ^ k + Polynomial.C 1 := by
    simp [f]
  have hf_mon : f.Monic := hf_eq1 ▸ trinomial_monic hkn (1 : ZMod 2) 1
  have hsq : Squarefree f := hirr.squarefree
  have hswan := swan_zmod_two_trinomial_iff hk hkn
  dsimp only at hswan
  have hnot : ¬ (n % 2 = 0 ∧ k % 2 = 0) := hswan.left.mp hsq
  have heven_cnt : monicIrredFactorCount (ZMod 2) f % 2 = 0 := by
    rw [hswan.right hnot]
    obtain ⟨m, rfl⟩ := h8
    unfold swanSquarefreeEvenFactors
    have hm_even : (8 * m) % 2 = 0 := by omega
    have hne2k : 8 * m ≠ 2 * k := by
      intro h2k
      have hk_even : k % 2 = 0 := by omega
      exact hnot ⟨hm_even, hk_even⟩
    rw [ite_eq_left hm_even, ite_eq_right hne2k, decide_eq_true_iff]
    left
    have : 8 * m * k / 2 = 4 * (m * k) := by
      rw [show 8 * m * k = 2 * (4 * (m * k)) by ring, Nat.mul_div_cancel_left _ (by decide)]
    rw [this]
    omega
  have hcnt1 := monicIrredFactorCount_of_irreducible (ZMod 2) hirr
  rw [hcnt1] at heven_cnt
  omega

end SwanTrinomial

end Cslib.FieldTheory.OreStickelberger
