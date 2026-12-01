/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Symmetric Bivariate Polynomial Secret Sharing (BGW VSS Core)

Symmetric bivariate polynomials `F(X, Y) = ∑ i ≤ t, ∑ j ≤ t, a_{i, j} X^i Y^j` with
`a_{i, j} = a_{j, i}` over a field `F` form the core of Ben-Or–Goldwasser–Wigderson verifiable
secret sharing and distributed key generation ([BenOrGoldwasserWigderson1988]; [Shamir1979]):

1. **Symmetric Bivariate Polynomials and Univariate Sub-Share Polynomials:**
   `SymBivarPoly F t` stores the symmetric `(t + 1) × (t + 1)` coefficient matrix, with evaluation
   `SymBivarPoly.eval`, symmetric evaluation `eval_symm`, univariate row and column sub-share
   polynomials `SymBivarPoly.rowPoly` and `SymBivarPoly.colPoly` (`rowPoly_eq_colPoly`), degree
   bound `natDegree_rowPoly_le`, secret `SymBivarPoly.secret`, and restriction at `0` to standard
   Shamir shares (`rowPoly_eval_zero_eq_share`).
2. **Pairwise Consistency, Global Consistency, and Missing-Share Recovery:**
   - Any symmetric `P : SymBivarPoly F t` produces pairwise consistent row polynomials
     `(P.rowPoly x).eval y = (P.rowPoly y).eval x` (`pairwise_consistent`).
   - Conversely, on any set `H` of size at least `t + 1` with injective evaluation points `α`, any
     family of degree-`≤ t` univariate polynomials pairwise consistent on `H` uniquely determines a
     symmetric degree-`(t, t)` bivariate polynomial `P` whose row polynomials restrict to them on
     `H` (`existsUnique_of_pairwiseConsistent`).
   - For any party `k` (even `k ∉ H`), `P.rowPoly (α k)` is recovered by Lagrange interpolation from
     `{(α i, (f i).eval (α k)) : i ∈ H}` (`rowPoly_eq_lagrange_interpolate`), and its Shamir share
     at `0` is recovered by `Shamir.reconstruct` (`eval_zero_eq_reconstruct`).
3. **Exact `t`-Threshold Information-Theoretic Privacy:**
   Over a finite field, sampling a uniform symmetric degree-`(t, t)` bivariate polynomial
   conditioned on `secret = s` (`SymBivarPoly.ofSecret`) induces a joint distribution on the entire
   univariate sub-share polynomials `{rowPoly (params.point i) : i ∈ T}` for any `|T| ≤ t` that is
   independent of `s` (`uniformOfFintype_map_rowPoly_eq`) and equal to the marginal of an
   unconditioned uniform symmetric polynomial (`uniformOfFintype_map_rowPoly_eq_unconditioned`).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly`: symmetric degree-`(t, t)` bivariate
  polynomials over `F`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.eval`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.rowPoly`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.colPoly`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.secret`: evaluation, univariate
  sub-share polynomials, and constant term.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.SymBivarIndex`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.SymBivarRandomness`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.ofSecret`: upper-triangular non-secret
  coefficients and bivariate sharing conditioned on a secret.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.vanishSym`: normalized symmetric
  polynomial vanishing at `params.point i` for every `i ∈ T` with constant term `1`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.rowPoly_eq_colPoly`: equality of row
  and column univariate polynomials.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.rowPoly_eval_zero_eq_share`:
  restriction to Shamir shares.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.existsUnique_of_pairwiseConsistent`:
  global consistency from pairwise consistent degree-`≤ t` polynomials on `|H| ≥ t + 1`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.rowPoly_eq_lagrange_interpolate`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.eval_zero_eq_reconstruct`: Lagrange
  recovery of any party's sub-share polynomial and Shamir share from `H`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.uniformOfFintype_map_rowPoly_eq`,
  `uniformOfFintype_map_rowPoly_eq_unconditioned`: exact `t`-threshold privacy of the sub-share
  polynomial view.

## References

* [M. Ben-Or, S. Goldwasser, A. Wigderson, *Completeness Theorems for Non-Cryptographic
  Fault-Tolerant Distributed Computation*][BenOrGoldwasserWigderson1988].
* [A. Shamir, *How to Share a Secret*][Shamir1979].
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir

open Finset

/-- A symmetric bivariate polynomial of degree at most `(t, t)` over `F`, represented by a
symmetric `(t + 1) × (t + 1)` matrix of coefficients `coeff i j` for `∑ i, ∑ j, coeff i j X^i Y^j`.
-/
@[ext]
structure SymBivarPoly (F : Type*) (t : ℕ) where
  /-- Coefficient of `X^i * Y^j`. -/
  coeff : Fin (t + 1) → Fin (t + 1) → F
  /-- Symmetry of coefficients: `coeff i j = coeff j i`. -/
  symm : ∀ i j, coeff i j = coeff j i

namespace SymBivarPoly

section Algebra

variable {F : Type*} {t : ℕ}

instance [Zero F] : Zero (SymBivarPoly F t) where
  zero := ⟨fun _ _ => 0, fun _ _ => rfl⟩

@[simp] theorem coeff_zero [Zero F] (i j : Fin (t + 1)) :
    (0 : SymBivarPoly F t).coeff i j = 0 := rfl

instance [Zero F] : Inhabited (SymBivarPoly F t) := ⟨0⟩

instance [Add F] : Add (SymBivarPoly F t) where
  add P Q := ⟨fun i j => P.coeff i j + Q.coeff i j, fun i j => by rw [P.symm, Q.symm]⟩

@[simp] theorem coeff_add [Add F] (P Q : SymBivarPoly F t) (i j : Fin (t + 1)) :
    (P + Q).coeff i j = P.coeff i j + Q.coeff i j := rfl

instance [Neg F] : Neg (SymBivarPoly F t) where
  neg P := ⟨fun i j => -P.coeff i j, fun i j => by rw [P.symm]⟩

@[simp] theorem coeff_neg [Neg F] (P : SymBivarPoly F t) (i j : Fin (t + 1)) :
    (-P).coeff i j = -P.coeff i j := rfl

instance [Sub F] : Sub (SymBivarPoly F t) where
  sub P Q := ⟨fun i j => P.coeff i j - Q.coeff i j, fun i j => by rw [P.symm, Q.symm]⟩

@[simp] theorem coeff_sub [Sub F] (P Q : SymBivarPoly F t) (i j : Fin (t + 1)) :
    (P - Q).coeff i j = P.coeff i j - Q.coeff i j := rfl

instance [SMul F F] : SMul F (SymBivarPoly F t) where
  smul c P := ⟨fun i j => c • P.coeff i j, fun i j => by rw [P.symm]⟩

@[simp] theorem coeff_smul [SMul F F] (c : F) (P : SymBivarPoly F t) (i j : Fin (t + 1)) :
    (c • P).coeff i j = c • P.coeff i j := rfl

instance [AddCommGroup F] : AddCommGroup (SymBivarPoly F t) where
  add_assoc P Q R := by ext i j; exact add_assoc _ _ _
  zero_add P := by ext i j; exact zero_add _
  add_zero P := by ext i j; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel P := by ext i j; exact neg_add_cancel _
  add_comm P Q := by ext i j; exact add_comm _ _
  sub_eq_add_neg P Q := by ext i j; exact sub_eq_add_neg _ _

instance [CommRing F] : Module F (SymBivarPoly F t) where
  one_smul P := by ext i j; exact one_smul _ _
  mul_smul a b P := by ext i j; exact mul_smul _ _ _
  smul_zero a := by ext i j; exact smul_zero _
  smul_add a P Q := by ext i j; exact smul_add _ _ _
  add_smul a b P := by ext i j; exact add_smul _ _ _
  zero_smul P := by ext i j; exact zero_smul _ _

/-- Evaluate a symmetric bivariate polynomial at `(x, y)`. -/
def eval [CommSemiring F] (P : SymBivarPoly F t) (x y : F) : F :=
  ∑ i : Fin (t + 1), ∑ j : Fin (t + 1), P.coeff i j * x ^ i.val * y ^ j.val

/-- Symmetry of bivariate evaluation: `P.eval x y = P.eval y x`. -/
theorem eval_symm [CommSemiring F] (P : SymBivarPoly F t) (x y : F) :
    P.eval x y = P.eval y x := by
  unfold eval
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [P.symm i j]
  ring

theorem eval_add [CommSemiring F] (P Q : SymBivarPoly F t) (x y : F) :
    (P + Q).eval x y = P.eval x y + Q.eval x y := by
  unfold eval
  simp only [coeff_add, add_mul, Finset.sum_add_distrib]

theorem eval_smul [CommRing F] (c : F) (P : SymBivarPoly F t) (x y : F) :
    (c • P).eval x y = c * P.eval x y := by
  unfold eval
  simp only [coeff_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Univariate row polynomial `Y ↦ P(x, Y)` of degree at most `t`. -/
noncomputable def rowPoly [CommSemiring F] (P : SymBivarPoly F t) (x : F) : _root_.Polynomial F :=
  ∑ j : Fin (t + 1),
    _root_.Polynomial.C (∑ i : Fin (t + 1), P.coeff i j * x ^ i.val) *
      _root_.Polynomial.X ^ j.val

/-- Univariate column polynomial `X ↦ P(X, y)` of degree at most `t`. -/
noncomputable def colPoly [CommSemiring F] (P : SymBivarPoly F t) (y : F) : _root_.Polynomial F :=
  ∑ i : Fin (t + 1),
    _root_.Polynomial.C (∑ j : Fin (t + 1), P.coeff i j * y ^ j.val) *
      _root_.Polynomial.X ^ i.val

/-- By coefficient symmetry, the row polynomial at `x` equals the column polynomial at `x`. -/
theorem rowPoly_eq_colPoly [CommSemiring F] (P : SymBivarPoly F t) (x : F) :
    P.rowPoly x = P.colPoly x := by
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.symm i j]

theorem coeff_rowPoly [CommSemiring F] (P : SymBivarPoly F t) (x : F) (k : ℕ) :
    (P.rowPoly x).coeff k =
      if h : k < t + 1 then ∑ i : Fin (t + 1), P.coeff i ⟨k, h⟩ * x ^ i.val else 0 := by
  unfold rowPoly
  simp only [_root_.Polynomial.finsetSum_coeff, _root_.Polynomial.coeff_C_mul,
    _root_.Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      rw [ite_eq_right fun h => hj (Fin.ext h.symm)]
    · intro hk'
      exact absurd (Finset.mem_univ _) hk'
  · refine Finset.sum_eq_zero fun j _ => ?_
    simp [(Nat.ne_of_lt (lt_of_lt_of_le j.isLt (not_lt.mp hk))).symm]

/-- Every row polynomial has natural degree at most `t`. -/
theorem natDegree_rowPoly_le [CommSemiring F] (P : SymBivarPoly F t) (x : F) :
    (P.rowPoly x).natDegree ≤ t := by
  refine _root_.Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [coeff_rowPoly, dite_eq_right (not_lt.mpr hn)]

theorem degree_rowPoly_lt [CommSemiring F] (P : SymBivarPoly F t) (x : F) :
    (P.rowPoly x).degree < t + 1 := by
  by_cases h0 : P.rowPoly x = 0
  · rw [h0, _root_.Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · exact (_root_.Polynomial.degree_eq_natDegree h0).symm ▸
      WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (P.natDegree_rowPoly_le x))

/-- Evaluating the row polynomial `P.rowPoly x` at `y` agrees with `P.eval x y`. -/
theorem eval_rowPoly [CommSemiring F] (P : SymBivarPoly F t) (x y : F) :
    (P.rowPoly x).eval y = P.eval x y := by
  unfold rowPoly eval
  simp only [_root_.Polynomial.eval_finsetSum, _root_.Polynomial.eval_mul,
    _root_.Polynomial.eval_C, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X,
    Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Evaluating the column polynomial `P.colPoly y` at `x` agrees with `P.eval x y`. -/
theorem eval_colPoly [CommSemiring F] (P : SymBivarPoly F t) (x y : F) :
    (P.colPoly y).eval x = P.eval x y := by
  rw [← rowPoly_eq_colPoly, eval_rowPoly, eval_symm]

@[simp] theorem rowPoly_zero [CommSemiring F] (x : F) :
    (0 : SymBivarPoly F t).rowPoly x = 0 := by
  ext k
  rw [coeff_rowPoly, _root_.Polynomial.coeff_zero]
  split_ifs <;> simp

theorem rowPoly_add [CommSemiring F] (P Q : SymBivarPoly F t) (x : F) :
    (P + Q).rowPoly x = P.rowPoly x + Q.rowPoly x := by
  ext k
  simp only [_root_.Polynomial.coeff_add, coeff_rowPoly, coeff_add, add_mul, Finset.sum_add_distrib]
  split_ifs <;> simp

theorem rowPoly_smul [CommRing F] (c : F) (P : SymBivarPoly F t) (x : F) :
    (c • P).rowPoly x = c • P.rowPoly x := by
  ext k
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_rowPoly, coeff_smul, mul_assoc,
    ← Finset.mul_sum]
  split_ifs <;> simp

/-- Every symmetric bivariate polynomial yields pairwise consistent sub-share polynomials. -/
theorem pairwise_consistent [CommSemiring F] (P : SymBivarPoly F t) (x y : F) :
    (P.rowPoly x).eval y = (P.rowPoly y).eval x := by
  rw [eval_rowPoly, eval_rowPoly, eval_symm]

/-- The secret stored in a symmetric bivariate polynomial is its constant term `coeff 0 0`. -/
@[expose] def secret (P : SymBivarPoly F t) : F :=
  P.coeff 0 0

@[simp] theorem secret_zero [Zero F] : (0 : SymBivarPoly F t).secret = 0 := by
  unfold secret; rfl

@[simp] theorem secret_add [Add F] (P Q : SymBivarPoly F t) :
    (P + Q).secret = P.secret + Q.secret := by
  unfold secret; rfl

@[simp] theorem secret_smul [SMul F F] (c : F) (P : SymBivarPoly F t) :
    (c • P).secret = c • P.secret := by
  unfold secret; rfl

/-- The secret equals evaluation at `(0, 0)`. -/
theorem secret_eq_eval_zero_zero [CommSemiring F] (P : SymBivarPoly F t) :
    P.secret = P.eval 0 0 := by
  unfold secret eval
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [Fin.val_eq_zero_iff.not.mpr hj]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Fin.val_eq_zero_iff.not.mpr hi]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- At `x = 0`, `P.rowPoly 0` is the Shamir sharing polynomial of `P.secret` with tail
`fun j => P.coeff 0 j.succ`. -/
theorem rowPoly_zero_eq_sharingPolynomial {Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) (P : SymBivarPoly F params.threshold) :
    P.rowPoly 0 =
      Polynomial.sharingPolynomial P.secret
        (Polynomial.tailPolynomial params.threshold (fun j => P.coeff 0 j.succ)) := by
  ext k
  rw [coeff_rowPoly]
  simp only [Polynomial.sharingPolynomial, _root_.Polynomial.coeff_add]
  by_cases hk0 : k = 0
  · subst hk0
    rw [mul_comm _root_.Polynomial.X]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, _root_.Polynomial.coeff_C_zero,
      _root_.Polynomial.coeff_mul_X_zero, add_zero, secret]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [Fin.val_eq_zero_iff.not.mpr hi]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [_root_.Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero k'), zero_add,
      mul_comm _root_.Polynomial.X, _root_.Polynomial.coeff_mul_X]
    split_ifs with hlt
    · have hk' : k' < params.threshold := Nat.lt_of_succ_lt_succ hlt
      rw [Polynomial.tailPolynomial_coeff params.threshold _ ⟨k', hk'⟩]
      rw [Finset.sum_eq_single 0]
      · simp [Fin.succ]
      · intro i _ hi; simp [Fin.val_eq_zero_iff.not.mpr hi]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · exact (_root_.Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.tailPolynomial_degree_lt params.threshold _).trans_le
          (WithBot.coe_le_coe.mpr (not_lt.mp fun h => hlt (Nat.succ_lt_succ h))))).symm

/-- Evaluating `P.rowPoly (params.point i)` at `0` equals party `i`'s Shamir share of `P.secret`
with tail randomness `fun j => P.coeff 0 j.succ`. -/
theorem rowPoly_eval_zero_eq_share {Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) (P : SymBivarPoly F params.threshold) (i : Party) :
    (P.rowPoly (params.point i)).eval 0 =
      share params (fun j => P.coeff 0 j.succ) P.secret i := by
  rw [eval_rowPoly, eval_symm, ← eval_rowPoly, rowPoly_zero_eq_sharingPolynomial, share]

end Algebra

section Consistency

variable {F Party : Type*} [Field F]

private theorem poly_eq_sum_fin {p : _root_.Polynomial F} {t : ℕ} (hp : p.natDegree ≤ t) :
    p = ∑ i : Fin (t + 1), _root_.Polynomial.C (p.coeff i.val) * _root_.Polynomial.X ^ i.val := by
  ext m
  simp only [_root_.Polynomial.finsetSum_coeff, _root_.Polynomial.coeff_C_mul,
    _root_.Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m < t + 1
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right fun h => hb (Fin.ext h.symm)]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  · rw [Finset.sum_eq_zero]
    · exact _root_.Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (not_lt.mp hm))
    · intro b _; simp [(Nat.ne_of_lt (lt_of_lt_of_le b.isLt (not_lt.mp hm))).symm]

private noncomputable def lagrangeLift [DecidableEq Party] (S : Finset Party) (α : Party → F)
    (f : Party → _root_.Polynomial F) (a b : Fin (S.card)) : F :=
  ∑ k ∈ S, (_root_.Lagrange.basis S α k).coeff a.val * (f k).coeff b.val

private theorem lagrangeLift_symm [DecidableEq Party] {t : ℕ} {S : Finset Party} {α : Party → F}
    (hα : Set.InjOn α ↑S) (hS : S.card = t + 1) {f : Party → _root_.Polynomial F}
    (hdeg : ∀ k ∈ S, (f k).natDegree ≤ t)
    (hcons : ∀ u ∈ S, ∀ v ∈ S, (f u).eval (α v) = (f v).eval (α u))
    (a b : Fin (S.card)) :
    lagrangeLift S α f a b = lagrangeLift S α f b a := by
  let Pb : _root_.Polynomial F :=
    ∑ k ∈ S, _root_.Polynomial.C ((f k).coeff b.val) * _root_.Lagrange.basis S α k
  let Qb : _root_.Polynomial F :=
    ∑ l ∈ S, _root_.Polynomial.C ((_root_.Lagrange.basis S α l).coeff b.val) * f l
  have hPb_deg : Pb.degree < S.card := by
    rw [hS]
    refine (_root_.Polynomial.degree_sum_le S _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun k hk => ?_
    rw [← _root_.Polynomial.smul_eq_C_mul]
    refine (_root_.Polynomial.degree_smul_le _ _).trans_lt ?_
    rw [_root_.Lagrange.degree_basis hα hk, hS]
    exact WithBot.coe_lt_coe.mpr (Nat.sub_lt (Nat.succ_pos t) Nat.one_pos)
  have hQb_deg : Qb.degree < S.card := by
    rw [hS]
    refine (_root_.Polynomial.degree_sum_le S _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun l hl => ?_
    rw [← _root_.Polynomial.smul_eq_C_mul]
    refine (_root_.Polynomial.degree_smul_le _ _).trans_lt ?_
    by_cases hfl : f l = 0
    · rw [hfl, _root_.Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [_root_.Polynomial.degree_eq_natDegree hfl]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hdeg l hl))
  have hagree : ∀ u ∈ S, Pb.eval (α u) = Qb.eval (α u) := by
    intro u hu
    have hPb_eval : Pb.eval (α u) = (f u).coeff b.val := by
      simp only [Pb, _root_.Polynomial.eval_finsetSum, _root_.Polynomial.eval_mul,
        _root_.Polynomial.eval_C]
      rw [Finset.sum_eq_single u]
      · rw [_root_.Lagrange.eval_basis_self hα hu, mul_one]
      · intro k hk hku
        rw [_root_.Lagrange.eval_basis_of_ne hku hu, mul_zero]
      · intro hu'; exact absurd hu hu'
    have hpoly : f u = ∑ l ∈ S, _root_.Polynomial.C ((f l).eval (α u)) *
        _root_.Lagrange.basis S α l := by
      have hfu_deg : (f u).degree < S.card := by
        rw [hS]
        by_cases hfu : f u = 0
        · rw [hfu, _root_.Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · rw [_root_.Polynomial.degree_eq_natDegree hfu]
          exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hdeg u hu))
      rw [_root_.Lagrange.eq_interpolate hα hfu_deg, _root_.Lagrange.interpolate_apply]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [hcons u hu l hl]
    rw [hPb_eval]
    conv_lhs => rw [hpoly]
    simp only [Qb, _root_.Polynomial.finsetSum_coeff, _root_.Polynomial.coeff_C_mul,
      _root_.Polynomial.eval_finsetSum, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hPQ : Pb = Qb := by
    rw [_root_.Lagrange.eq_interpolate hα hPb_deg, _root_.Lagrange.eq_interpolate hα hQb_deg]
    exact _root_.Lagrange.interpolate_eq_of_values_eq_on _ _ hagree
  have hcoeff := congrArg (fun p : _root_.Polynomial F => p.coeff a.val) hPQ
  simp only [Pb, Qb, _root_.Polynomial.finsetSum_coeff, _root_.Polynomial.coeff_C_mul] at hcoeff
  simpa only [lagrangeLift, mul_comm] using hcoeff

/-- **Global Consistency Theorem** ([BenOrGoldwasserWigderson1988]): given any subset `H` of size
at least `t + 1` with injective evaluation points `α` and univariate degree-`≤ t` polynomials
`f i` (`i ∈ H`) that are pairwise consistent on `H` (`(f i).eval (α j) = (f j).eval (α i)`),
there exists a unique symmetric degree-`(t, t)` bivariate polynomial `P` whose row polynomials
agree with `f` on all of `H`. -/
theorem existsUnique_of_pairwiseConsistent (t : ℕ) {H : Finset Party} {α : Party → F}
    (hα : Set.InjOn α ↑H) (hH : t + 1 ≤ H.card) (f : Party → _root_.Polynomial F)
    (hdeg : ∀ i ∈ H, (f i).natDegree ≤ t)
    (hcons : ∀ i ∈ H, ∀ j ∈ H, (f i).eval (α j) = (f j).eval (α i)) :
    ∃! P : SymBivarPoly F t, ∀ i ∈ H, P.rowPoly (α i) = f i := by
  classical
  obtain ⟨S, hSH, hS⟩ := Finset.exists_subset_card_eq hH
  have hαS : Set.InjOn α ↑S := hα.mono (Finset.coe_subset.mpr hSH)
  let e : Fin (t + 1) → Fin S.card := Fin.cast hS.symm
  let P : SymBivarPoly F t :=
    { coeff := fun a b => lagrangeLift S α f (e a) (e b)
      symm := fun a b => lagrangeLift_symm hαS hS (fun k hk => hdeg k (hSH hk))
        (fun u hu v hv => hcons u (hSH hu) v (hSH hv)) (e a) (e b) }
  have hP_S : ∀ u ∈ S, P.rowPoly (α u) = f u := by
    intro u hu
    rw [poly_eq_sum_fin (P.natDegree_rowPoly_le (α u)), poly_eq_sum_fin (hdeg u (hSH hu))]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 2
    rw [coeff_rowPoly, dite_eq_left b.isLt]
    simp only [Fin.eta, P, lagrangeLift, e, Fin.val_cast]
    have hswap :
        ∑ a : Fin (t + 1),
            (∑ k ∈ S, (_root_.Lagrange.basis S α k).coeff a.val * (f k).coeff b.val) *
              (α u) ^ a.val =
          ∑ k ∈ S, (∑ a : Fin (t + 1),
            (_root_.Lagrange.basis S α k).coeff a.val * (α u) ^ a.val) * (f k).coeff b.val := by
      simp only [Finset.sum_mul, mul_right_comm]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_eq_single u]
    · have hbu : (_root_.Lagrange.basis S α u).natDegree ≤ t := by
        refine _root_.Polynomial.natDegree_le_of_degree_le ?_
        rw [_root_.Lagrange.degree_basis hαS hu, hS]
        exact WithBot.coe_le_coe.mpr (Nat.le_of_eq (Nat.succ_sub_one t))
      have hev : ∑ a : Fin (t + 1), (_root_.Lagrange.basis S α u).coeff a.val * (α u) ^ a.val =
          (_root_.Lagrange.basis S α u).eval (α u) := by
        conv_rhs => rw [poly_eq_sum_fin hbu]
        simp only [_root_.Polynomial.eval_finsetSum, _root_.Polynomial.eval_mul,
          _root_.Polynomial.eval_C, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X]
      rw [hev, _root_.Lagrange.eval_basis_self hαS hu, one_mul]
    · intro k hk hku
      have hbk : (_root_.Lagrange.basis S α k).natDegree ≤ t := by
        refine _root_.Polynomial.natDegree_le_of_degree_le ?_
        rw [_root_.Lagrange.degree_basis hαS hk, hS]
        exact WithBot.coe_le_coe.mpr (Nat.le_of_eq (Nat.succ_sub_one t))
      have hev : ∑ a : Fin (t + 1), (_root_.Lagrange.basis S α k).coeff a.val * (α u) ^ a.val =
          (_root_.Lagrange.basis S α k).eval (α u) := by
        conv_rhs => rw [poly_eq_sum_fin hbk]
        simp only [_root_.Polynomial.eval_finsetSum, _root_.Polynomial.eval_mul,
          _root_.Polynomial.eval_C, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X]
      rw [hev, _root_.Lagrange.eval_basis_of_ne hku hu, zero_mul]
    · intro hu'; exact absurd hu hu'
  have hP_H : ∀ i ∈ H, P.rowPoly (α i) = f i := by
    intro i hi
    have hpdeg : (P.rowPoly (α i)).degree < S.card := by
      rw [hS]; exact P.degree_rowPoly_lt (α i)
    have hfdeg : (f i).degree < S.card := by
      rw [hS]
      by_cases hfi : f i = 0
      · rw [hfi, _root_.Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · rw [_root_.Polynomial.degree_eq_natDegree hfi]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hdeg i hi))
    rw [_root_.Lagrange.eq_interpolate hαS hpdeg, _root_.Lagrange.eq_interpolate hαS hfdeg]
    refine _root_.Lagrange.interpolate_eq_of_values_eq_on _ _ fun u hu => ?_
    rw [P.pairwise_consistent, hP_S u hu, hcons u (hSH hu) i hi]
  refine ⟨P, hP_H, fun Q hQ => ?_⟩
  ext a b
  let Pa : _root_.Polynomial F :=
    ∑ i : Fin (t + 1), _root_.Polynomial.C (P.coeff i b) * _root_.Polynomial.X ^ i.val
  let Qa : _root_.Polynomial F :=
    ∑ i : Fin (t + 1), _root_.Polynomial.C (Q.coeff i b) * _root_.Polynomial.X ^ i.val
  have hPa_deg : Pa.degree < S.card := by
    rw [hS]
    refine (_root_.Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i _ => ?_
    exact (_root_.Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)
  have hQa_deg : Qa.degree < S.card := by
    rw [hS]
    refine (_root_.Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i _ => ?_
    exact (_root_.Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)
  have hPQa : Pa = Qa := by
    rw [_root_.Lagrange.eq_interpolate hαS hPa_deg, _root_.Lagrange.eq_interpolate hαS hQa_deg]
    refine _root_.Lagrange.interpolate_eq_of_values_eq_on _ _ fun u hu => ?_
    have hev := congrArg (fun p : _root_.Polynomial F => p.coeff b.val)
      ((hP_H u (hSH hu)).trans (hQ u (hSH hu)).symm)
    rw [coeff_rowPoly, coeff_rowPoly, dite_eq_left b.isLt, dite_eq_left b.isLt] at hev
    simpa only [Pa, Qa, _root_.Polynomial.eval_finsetSum, _root_.Polynomial.eval_mul,
      _root_.Polynomial.eval_C, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X, Fin.eta]
      using hev
  have hc := congrArg (fun p : _root_.Polynomial F => p.coeff a.val) hPQa
  simp only [Pa, Qa, _root_.Polynomial.finsetSum_coeff, _root_.Polynomial.coeff_C_mul,
    _root_.Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hc
  rw [Finset.sum_eq_single a, Finset.sum_eq_single a] at hc
  · simpa only [↓reduceIte] using hc.symm
  · intro i _ hi
    rw [ite_eq_right fun h => hi (Fin.ext h.symm)]
  · intro ha; exact absurd (Finset.mem_univ _) ha
  · intro i _ hi
    rw [ite_eq_right fun h => hi (Fin.ext h.symm)]
  · intro ha; exact absurd (Finset.mem_univ _) ha

/-- **Missing-party sub-share recovery:** for any `P : SymBivarPoly F t` agreeing with `f` on
`H` (`t + 1 ≤ H.card`), the full univariate sub-share polynomial `P.rowPoly (α k)` of any party
`k` (whether `k ∈ H` or `k ∉ H`) is uniquely recovered by Lagrange interpolation from
`{(α i, (f i).eval (α k)) : i ∈ H}`. -/
theorem rowPoly_eq_lagrange_interpolate [DecidableEq Party] {t : ℕ} (P : SymBivarPoly F t)
    {H : Finset Party} {α : Party → F} (hα : Set.InjOn α ↑H) (hH : t + 1 ≤ H.card)
    (f : Party → _root_.Polynomial F) (hfit : ∀ i ∈ H, P.rowPoly (α i) = f i) (k : Party) :
    P.rowPoly (α k) = _root_.Lagrange.interpolate H α (fun i => (f i).eval (α k)) := by
  have hdeg : (P.rowPoly (α k)).degree < H.card :=
    (P.degree_rowPoly_lt (α k)).trans_le (WithBot.coe_le_coe.mpr hH)
  rw [_root_.Lagrange.eq_interpolate hα hdeg]
  refine _root_.Lagrange.interpolate_eq_of_values_eq_on _ _ fun i hi => ?_
  rw [P.pairwise_consistent, hfit i hi]

/-- **Missing-party Shamir-share recovery:** under the hypotheses of
`rowPoly_eq_lagrange_interpolate` with `H` authorized (`params.threshold + 1 ≤ H.card`), party
`k`'s Shamir share `P.eval 0 (params.point k)` equals `Shamir.reconstruct` applied to the
evaluation points `fun i : H => (f i).eval (params.point k)` (without dealer involvement). -/
theorem eval_zero_eq_reconstruct [Fintype Party] (params : Params F Party)
    (P : SymBivarPoly F params.threshold) {H : Finset Party} (hH : authorized params H)
    (f : Party → _root_.Polynomial F) (hfit : ∀ i ∈ H, P.rowPoly (params.point i) = f i)
    (k : Party) :
    P.eval 0 (params.point k) =
      reconstruct params H (fun i => (f i).eval (params.point k)) := by
  have hinj : Function.Injective (fun i : H => params.point i) := fun a b h =>
    Subtype.ext (params.point_injective h)
  have hcongr : (fun i : H => (f i).eval (params.point k)) =
      fun i : H => (P.rowPoly (params.point k)).eval (params.point i) := by
    ext i
    rw [P.pairwise_consistent, hfit i i.property]
  have hdeg : (P.rowPoly (params.point k)).degree < (Fintype.card H : WithBot ℕ) := by
    rw [Fintype.card_coe]
    exact (P.degree_rowPoly_lt (params.point k)).trans_le (WithBot.coe_le_coe.mpr hH)
  rw [eval_symm, ← eval_rowPoly,
    ← _root_.Polynomial.coeff_zero_eq_eval_zero, ← _root_.Polynomial.constantCoeff_apply,
    reconstruct, hcongr, Polynomial.reconstruct_eq_constantCoeff_of_eval_eq hinj hdeg]

end Consistency

section Privacy

/-- Upper-triangular non-secret coefficient indices `(fst, snd)` with `fst ≤ snd` and
`(fst, snd) ≠ (0, 0)`. -/
@[ext]
structure SymBivarIndex (t : ℕ) where
  /-- First polynomial degree index. -/
  fst : Fin (t + 1)
  /-- Second polynomial degree index (`fst ≤ snd`). -/
  snd : Fin (t + 1)
  /-- Upper-triangular constraint. -/
  le : fst ≤ snd
  /-- Excludes the secret entry `(0, 0)`. -/
  ne_zero : (fst, snd) ≠ (0, 0)
  deriving DecidableEq

instance (t : ℕ) : Fintype (SymBivarIndex t) :=
  Fintype.ofEquiv { p : Fin (t + 1) × Fin (t + 1) // p.fst ≤ p.snd ∧ p ≠ (0, 0) }
    { toFun := fun ⟨⟨i, j⟩, hle, hne⟩ => ⟨i, j, hle, hne⟩
      invFun := fun idx => ⟨(idx.fst, idx.snd), idx.le, idx.ne_zero⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun idx => by cases idx; rfl }

/-- Non-secret symmetric polynomial randomness: one field element per upper-triangular index
`SymBivarIndex t`. -/
abbrev SymBivarRandomness (F : Type*) (t : ℕ) := SymBivarIndex t → F

private def coeffOfSecret {F : Type*} {t : ℕ} (s : F) (r : SymBivarRandomness F t)
    (i j : Fin (t + 1)) : F :=
  if h0 : (i, j) = (0, 0) then s
  else if hle : i ≤ j then r ⟨i, j, hle, h0⟩
  else r ⟨j, i, le_of_not_ge hle,
    fun h => h0 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))⟩

private theorem coeffOfSecret_symm {F : Type*} {t : ℕ} (s : F) (r : SymBivarRandomness F t)
    (i j : Fin (t + 1)) :
    coeffOfSecret s r i j = coeffOfSecret s r j i := by
  unfold coeffOfSecret
  by_cases h0 : (i, j) = (0, 0)
  · have h0' : (j, i) = (0, 0) := Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0)
    simp only [h0, h0', ↓reduceDIte]
  · have h0' : (j, i) ≠ (0, 0) := fun h => h0 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    simp only [h0, h0', ↓reduceDIte]
    by_cases hij : i = j
    · subst hij; rfl
    · by_cases hle : i ≤ j
      · have hjni : ¬ j ≤ i := not_le.mpr (lt_of_le_of_ne hle hij)
        simp only [hle, hjni, ↓reduceDIte]
      · have hjle : j ≤ i := le_of_not_ge hle
        simp only [hle, hjle, ↓reduceDIte]

/-- Construct the symmetric degree-`(t, t)` bivariate polynomial with secret `s` and
upper-triangular non-secret coefficients `r`. -/
def ofSecret {F : Type*} {t : ℕ} (s : F) (r : SymBivarRandomness F t) : SymBivarPoly F t where
  coeff := coeffOfSecret s r
  symm := coeffOfSecret_symm s r

@[simp] theorem secret_ofSecret {F : Type*} {t : ℕ} (s : F) (r : SymBivarRandomness F t) :
    (ofSecret s r).secret = s := by
  unfold ofSecret secret coeffOfSecret
  rfl

private theorem coeff_ofSecret_le {F : Type*} {t : ℕ} (s : F) (r : SymBivarRandomness F t)
    (idx : SymBivarIndex t) :
    (ofSecret s r).coeff idx.fst idx.snd = r idx := by
  simp only [ofSecret, coeffOfSecret, dite_eq_right idx.ne_zero, dite_eq_left idx.le]

theorem ofSecret_add {F : Type*} [Add F] {t : ℕ} (s₁ s₂ : F)
    (r₁ r₂ : SymBivarRandomness F t) :
    ofSecret (s₁ + s₂) (r₁ + r₂) = ofSecret s₁ r₁ + ofSecret s₂ r₂ := by
  ext i j
  simp only [ofSecret, coeffOfSecret, coeff_add, Pi.add_apply]
  split_ifs <;> rfl

private theorem ofSecret_secret_coeff {F : Type*} {t : ℕ} (P : SymBivarPoly F t) :
    ofSecret P.secret (fun idx => P.coeff idx.fst idx.snd) = P := by
  ext i j
  simp only [ofSecret, coeffOfSecret, secret]
  split_ifs with h0 hle
  · rcases Prod.ext_iff.mp h0 with ⟨rfl, rfl⟩; rfl
  · rfl
  · exact (P.symm i j).symm

/-- Bijection between symmetric degree-`(t, t)` bivariate polynomials and pairs
`(secret, randomness)`. -/
def equivProd (F : Type*) (t : ℕ) :
    SymBivarPoly F t ≃ F × SymBivarRandomness F t where
  toFun P := (P.secret, fun idx => P.coeff idx.fst idx.snd)
  invFun sr := ofSecret sr.fst sr.snd
  left_inv P := ofSecret_secret_coeff P
  right_inv sr := by
    ext
    · exact secret_ofSecret sr.fst sr.snd
    · exact coeff_ofSecret_le sr.fst sr.snd _

instance {F : Type*} [Fintype F] (t : ℕ) : Fintype (SymBivarPoly F t) :=
  Fintype.ofEquiv (F × SymBivarRandomness F t) (equivProd F t).symm

instance {F : Type*} [DecidableEq F] (t : ℕ) : DecidableEq (SymBivarPoly F t) :=
  Equiv.decidableEq (equivProd F t)

private noncomputable def vanishUnivar {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) (T : Finset Party) : _root_.Polynomial F :=
  let v : _root_.Polynomial F :=
    ∏ i ∈ T, (_root_.Polynomial.X - _root_.Polynomial.C (params.point i))
  (v.eval 0)⁻¹ • v

private theorem vanishUnivar_eval_zero {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) (T : Finset Party) :
    (vanishUnivar params T).eval 0 = 1 := by
  unfold vanishUnivar
  set v : _root_.Polynomial F :=
    ∏ i ∈ T, (_root_.Polynomial.X - _root_.Polynomial.C (params.point i))
  have hv0 : v.eval 0 ≠ 0 := by
    simp only [v, _root_.Polynomial.eval_prod, _root_.Polynomial.eval_sub, _root_.Polynomial.eval_X,
      _root_.Polynomial.eval_C, zero_sub, Finset.prod_ne_zero_iff]
    intro i _
    exact neg_ne_zero.mpr (params.point_nonzero i)
  simp only [_root_.Polynomial.eval_smul, smul_eq_mul]
  exact inv_mul_cancel₀ hv0

private theorem vanishUnivar_eval_mem {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) {T : Finset Party} {i : Party} (hi : i ∈ T) :
    (vanishUnivar params T).eval (params.point i) = 0 := by
  unfold vanishUnivar
  set v : _root_.Polynomial F :=
    ∏ j ∈ T, (_root_.Polynomial.X - _root_.Polynomial.C (params.point j))
  have hvi : v.eval (params.point i) = 0 := by
    simp only [v, _root_.Polynomial.eval_prod, _root_.Polynomial.eval_sub,
      _root_.Polynomial.eval_X, _root_.Polynomial.eval_C]
    exact Finset.prod_eq_zero hi (sub_self (params.point i))
  rw [_root_.Polynomial.eval_smul, smul_eq_mul, hvi, mul_zero]

private theorem vanishUnivar_natDegree_le {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) (T : Finset Party) :
    (vanishUnivar params T).natDegree ≤ T.card := by
  unfold vanishUnivar
  refine (_root_.Polynomial.natDegree_smul_le _ _).trans ?_
  refine (_root_.Polynomial.natDegree_prod_le _ _).trans ?_
  simp

/-- Normalized symmetric bivariate polynomial vanishing on all parties in `T` (`|T| ≤ threshold`)
with constant term `1`. -/
noncomputable def vanishSym {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) (T : Finset Party) :
    SymBivarPoly F params.threshold where
  coeff a b := (vanishUnivar params T).coeff a.val * (vanishUnivar params T).coeff b.val
  symm _ _ := mul_comm _ _

@[simp] theorem secret_vanishSym {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) (T : Finset Party) :
    (vanishSym params T).secret = 1 := by
  change (vanishUnivar params T).coeff 0 * (vanishUnivar params T).coeff 0 = 1
  rw [_root_.Polynomial.coeff_zero_eq_eval_zero, vanishUnivar_eval_zero, mul_one]

/-- Every party in `T` (`T.card ≤ params.threshold`) receives the zero sub-share polynomial under
`vanishSym params T`. -/
theorem rowPoly_vanishSym {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) {T : Finset Party} (hT : T.card ≤ params.threshold)
    {i : Party} (hi : i ∈ T) :
    (vanishSym params T).rowPoly (params.point i) = 0 := by
  ext k
  rw [coeff_rowPoly, _root_.Polynomial.coeff_zero]
  split_ifs with hk
  · change ∑ a : Fin (params.threshold + 1),
        (vanishUnivar params T).coeff a.val * (vanishUnivar params T).coeff k *
          (params.point i) ^ a.val = 0
    have hpull :
        ∑ a : Fin (params.threshold + 1),
            (vanishUnivar params T).coeff a.val * (vanishUnivar params T).coeff k *
              (params.point i) ^ a.val =
          (vanishUnivar params T).coeff k *
            ∑ a : Fin (params.threshold + 1),
              (vanishUnivar params T).coeff a.val * (params.point i) ^ a.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hev : ∑ a : Fin (params.threshold + 1),
        (vanishUnivar params T).coeff a.val * (params.point i) ^ a.val =
        (vanishUnivar params T).eval (params.point i) := by
      conv_rhs => rw [poly_eq_sum_fin ((vanishUnivar_natDegree_le params T).trans hT)]
      simp only [_root_.Polynomial.eval_finsetSum, _root_.Polynomial.eval_mul,
        _root_.Polynomial.eval_C, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X]
    rw [hpull, hev, vanishUnivar_eval_mem params hi, mul_zero]
  · rfl

/-- **Exact `t`-threshold information-theoretic privacy:** for any unauthorized coalition `T`
(`T.card ≤ params.threshold`), sampling a uniform symmetric degree-`(t, t)` bivariate polynomial
conditioned on `secret = s` produces a joint distribution on the entire univariate sub-share
polynomials `{rowPoly (params.point i) : i ∈ T}` that is independent of `s`. -/
theorem uniformOfFintype_map_rowPoly_eq {F Party : Type*} [Field F] [Fintype F]
    [Fintype Party] (params : Params F Party) (T : Finset Party)
    (hT : T.card ≤ params.threshold) (s₁ s₂ : F) :
    (Cslib.Probability.PMF.uniformOfFintype (SymBivarRandomness F params.threshold)).map
        (fun r (i : T) => (ofSecret s₁ r).rowPoly (params.point i)) =
      (Cslib.Probability.PMF.uniformOfFintype (SymBivarRandomness F params.threshold)).map
        (fun r (i : T) => (ofSecret s₂ r).rowPoly (params.point i)) := by
  let Δ : SymBivarPoly F params.threshold := (s₂ - s₁) • vanishSym params T
  let rΔ : SymBivarRandomness F params.threshold := fun idx => Δ.coeff idx.fst idx.snd
  have hshift :
      (fun r (i : T) => (ofSecret s₂ (r + rΔ)).rowPoly (params.point i)) =
        fun r (i : T) => (ofSecret s₁ r).rowPoly (params.point i) := by
    ext r i
    have hpoly : ofSecret s₂ (r + rΔ) = ofSecret s₁ r + Δ := by
      have hsec : s₂ = s₁ + (s₂ - s₁) := (add_sub_cancel s₁ s₂).symm
      have heq : ofSecret (s₂ - s₁) rΔ = Δ := by
        have hΔsec : Δ.secret = s₂ - s₁ := by
          simp only [Δ, secret_smul, secret_vanishSym, smul_eq_mul, mul_one]
        simpa only [← hΔsec] using ofSecret_secret_coeff Δ
      conv_lhs => rw [hsec, ofSecret_add, heq]
    rw [hpoly, rowPoly_add]
    simp only [Δ, rowPoly_smul, rowPoly_vanishSym params hT i.property, smul_zero, add_zero]
  have hcomp :
      (fun r (i : T) => (ofSecret s₂ (r + rΔ)).rowPoly (params.point i)) =
        (fun r (i : T) => (ofSecret s₂ r).rowPoly (params.point i)) ∘ Equiv.addRight rΔ := rfl
  rw [← hshift, hcomp, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight rΔ)]

/-- **Ideal simulator equivalence for `t`-threshold bivariate privacy:** for any `s : F` and
unauthorized coalition `T` (`T.card ≤ params.threshold`), the sub-share polynomial view when
sharing `s` equals the marginal view of an unconditioned uniform `SymBivarPoly F params.threshold`.
-/
theorem uniformOfFintype_map_rowPoly_eq_unconditioned {F Party : Type*} [Field F] [Fintype F]
    [Fintype Party] (params : Params F Party) (T : Finset Party)
    (hT : T.card ≤ params.threshold) (s : F) :
    (Cslib.Probability.PMF.uniformOfFintype (SymBivarRandomness F params.threshold)).map
        (fun r (i : T) => (ofSecret s r).rowPoly (params.point i)) =
      (Cslib.Probability.PMF.uniformOfFintype (SymBivarPoly F params.threshold)).map
        (fun P (i : T) => P.rowPoly (params.point i)) := by
  let view : SymBivarPoly F params.threshold → T → _root_.Polynomial F :=
    fun P i => P.rowPoly (params.point i)
  have hsymm : ∀ sr : F × SymBivarRandomness F params.threshold,
      (equivProd F params.threshold).symm sr = ofSecret sr.fst sr.snd := fun _ => by
    unfold equivProd; rfl
  have heq :
      (Cslib.Probability.PMF.uniformOfFintype (SymBivarPoly F params.threshold)).map view =
        (Cslib.Probability.PMF.uniformOfFintype (F × SymBivarRandomness F params.threshold)).map
          (fun sr => view (ofSecret sr.fst sr.snd)) := by
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (equivProd F params.threshold).symm,
      PMF.map_comp]
    simp only [Function.comp_def, hsymm]
  rw [heq, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  have hrow :
      (fun s₀ : F =>
        ((Cslib.Probability.PMF.uniformOfFintype (SymBivarRandomness F params.threshold)).map
          fun r => (s₀, r)).map (fun sr => view (ofSecret sr.fst sr.snd))) =
      fun _ : F =>
        (Cslib.Probability.PMF.uniformOfFintype (SymBivarRandomness F params.threshold)).map
          (fun r => view (ofSecret s r)) := by
    funext s₀
    rw [PMF.map_comp]
    exact uniformOfFintype_map_rowPoly_eq params T hT s₀ s
  rw [hrow]
  exact (PMF.bind_const _ _).symm

end Privacy

end SymBivarPoly

end Cslib.Crypto.Protocols.SecretSharing.Shamir
