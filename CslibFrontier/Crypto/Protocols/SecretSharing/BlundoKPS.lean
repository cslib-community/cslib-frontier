/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Independence
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Lagrange

/-!
# Symmetric Bivariate Key Predistribution Scheme (Intermediate Step)

This module is an intermediate algebraic and exact-`PMF` formalization step toward the
non-interactive `2`-party symmetric bivariate polynomial key predistribution scheme (`KPS`)
following Blom (EUROCRYPT 1984) and Blundo, De Santis, Herzberg, Kutten, Vaccaro, and Yung
(CRYPTO 1992 / *Information and Computation* 1998) over a finite field `F` (such as `ZMod q` for
prime `q`), pending primary-source verification and result registration:

* A trusted dealer samples a uniform symmetric bivariate polynomial `A : SymBivar F t` of
  coordinatewise degree at most `t`, determined by `(t + 1) * (t + 2) / 2` independent
  coefficients in the upper triangle `UpperIdx t` (`card_upperIdx`, the dealer master-polynomial
  dimension).
* Each party with identity `x : F` stores only the univariate polynomial
  `keyPoly A x : Polynomial F` of degree at most `t`, consisting of `t + 1` field coefficients
  (`coeff_keyPoly`, `keyPoly_degree_lt`, the per-party share storage).
* Any two parties `x, y : F` non-interactively derive the identical pairwise key
  `pairKey A x y = pairKey A y x` (`pairKey_symm`).
* **Exact `PMF` `t`-coalition secrecy (`coalition_indepUniform`)**: for any coalition `C` of at
  most `t` parties, injective party identifiers `α`, and any pair `u, v ∉ C`, the pairwise key
  `pairKey A (α u) (α v)` is uniformly distributed over `F` and statistically independent of the
  coalition's entire key-polynomial tuple `fun w : C => keyPoly A (α w)` (via a symmetric
  rank-1 vanishing-polynomial shift and `Cslib.Probability.PMF.IndepUniform.of_shift`).
  Consequently, any coalition guessing strategy succeeds with probability exactly `1 / |F|`
  (`toOuterMeasure_coalition_guess`).
* **Lagrange collusion recovery (`collusionRecover_pairKey`)**: any `t + 1` parties `T` can
  combine `{pairKey A (α w) (α v) : w ∈ T}` via Lagrange interpolation to uniquely recover
  `pairKey A (α u) (α v)` for every party `u` (even `u, v ∉ T`).

## Scope

This module is an intermediate algebraic and exact-`PMF` step toward the `2`-party symmetric
bivariate `KPS` (Blom, EUROCRYPT 1984; Blundo et al., CRYPTO 1992 / *Information and Computation*
1998), pending primary-source verification, BibTeX entry, and `register_result` registration. It
captures exact pairwise key agreement (`pairKey_symm`), dealer master-polynomial dimension
(`card_upperIdx = (t + 1) * (t + 2) / 2` coefficients in `UpperIdx t`) vs. per-party share storage
(`t + 1` coefficients of `keyPoly A x` per `coeff_keyPoly`/`keyPoly_degree_lt`), exact-`PMF`
`t`-coalition secrecy, and `(t + 1)`-collusion Lagrange interpolation. Here `t` denotes coalition
resilience (`k` in Blundo et al.), and conference size is fixed to `2` (`1` pairwise key per pair,
vs. `t` in Blundo et al.). Blundo et al.'s information-theoretic per-user storage entropy lower
bound (`H(U_i) ≥ (t + 1) H(K)` for 2-party `KPS`, and `C(k + t - 1, t - 1) H(K)` in general),
general `k`-party conference keys (`k`-variate symmetric polynomials), and interactive / dynamic
rekeying extensions are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.UpperIdx`: upper-triangular index pairs
  `(row, col)` with `row ≤ col` in `Fin (t + 1) × Fin (t + 1)`.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.SymBivar`: symmetric bivariate polynomials of
  coordinatewise degree at most `t`.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.symBivarEquivUpper`: equivalence between
  `SymBivar F t` and `UpperIdx t → F`.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.keyPoly`,
  `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.pairKey`: party key polynomials and pairwise
  shared keys.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.collusionRecover`: computable Lagrange
  interpolation recovery map for a `(t + 1)`-collusion.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.card_upperIdx`: `Fintype.card (UpperIdx t)` is
  `(t + 1) * (t + 2) / 2`.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.coeff_keyPoly`,
  `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.keyPoly_degree_lt`: a party's key polynomial
  has the stated `t + 1` coefficients and degree at most `t`.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.pairKey_symm`: non-interactive pairwise key
  agreement `pairKey A x y = pairKey A y x`.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.coalition_indepUniform`: exact `PMF`
  `t`-coalition conditional independence and uniformity of `pairKey A (α u) (α v)`.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.toOuterMeasure_coalition_guess`: any coalition
  guessing strategy succeeds with probability `(|F| : ℝ≥0∞)⁻¹`.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.collusionRecover_pairKey`,
  `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.pairKey_eq_of_eqOn_collusion`: tightness of
  the threshold `t` via `(t + 1)`-collusion Lagrange recovery and uniqueness.

## References

* Blom, R. "An optimal class of symmetric key generation systems." EUROCRYPT 1984.
* Blundo, C., De Santis, A., Herzberg, A., Kutten, S., Vaccaro, U., and Yung, M.
  "Perfectly secure key distribution for dynamic conferences." CRYPTO 1992; *Information and
  Computation*, 1998. (Formalized here without a primary-source theorem/page locator or BibTeX key
  pending primary-source verification and registration.)
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.BlundoKPS

open Cslib.Probability
open scoped ENNReal

section IndexAndBivar

/-- Upper-triangular coordinate pair `(row, col)` with `row ≤ col` in `Fin (t + 1)`. -/
@[ext]
structure UpperIdx (t : ℕ) where
  /-- Row coordinate. -/
  row : Fin (t + 1)
  /-- Column coordinate. -/
  col : Fin (t + 1)
  /-- Upper-triangular invariant `row ≤ col`. -/
  le : row ≤ col

/-- Handwritten `DecidableEq` on `UpperIdx` so `decide` evaluates transparently. -/
instance instDecidableEqUpperIdx {t : ℕ} : DecidableEq (UpperIdx t)
  | ⟨r₁, c₁, h₁⟩, ⟨r₂, c₂, h₂⟩ =>
    if hr : r₁ = r₂ then
      if hc : c₁ = c₂ then isTrue (by cases hr; cases hc; rfl)
      else isFalse (fun h => hc (congrArg UpperIdx.col h))
    else isFalse (fun h => hr (congrArg UpperIdx.row h))

instance instFintypeUpperIdx {t : ℕ} : Fintype (UpperIdx t) :=
  Fintype.ofEquiv (Σ i : Fin (t + 1), Fin (t + 1 - i.val))
    { toFun := fun ⟨i, j⟩ =>
        { row := i
          col := ⟨i.val + j.val, by omega⟩
          le := Fin.mk_le_mk.mpr (Nat.le_add_right _ _) }
      invFun := fun u => ⟨u.row, ⟨u.col.val - u.row.val,
        Nat.sub_lt_sub_right u.le u.col.isLt⟩⟩
      left_inv := fun ⟨i, j⟩ => by ext <;> simp
      right_inv := fun u => by
        ext
        · rfl
        · exact Nat.add_sub_cancel' u.le }

/-- There are `(t + 1) * (t + 2) / 2` independent coefficients in the upper triangle
`UpperIdx t`. -/
theorem card_upperIdx (t : ℕ) :
    Fintype.card (UpperIdx t) = (t + 1) * (t + 2) / 2 := by
  rw [show Fintype.card (UpperIdx t) = Fintype.card (Σ i : Fin (t + 1), Fin (t + 1 - i.val))
        from Finset.card_map _,
    Fintype.card_sigma,
    Finset.sum_congr rfl (fun i _ => Fintype.card_fin _), Fin.sum_univ_eq_sum_range]
  have hflip :
      ∑ k ∈ Finset.range (t + 1), (t + 1 - k) = ∑ k ∈ Finset.range (t + 1), (k + 1) := by
    rw [← Finset.sum_range_reflect (fun k => k + 1) (t + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    omega
  rw [hflip, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    Finset.sum_range_id, Nat.add_sub_cancel,
    show (t + 1) * (t + 2) = (t + 1) * t + 2 * (t + 1) by ring,
    Nat.add_mul_div_left _ _ (by decide)]

/-- Symmetric bivariate polynomial of coordinatewise degree at most `t` over `F`, stored by its
symmetric `(t + 1) × (t + 1)` coefficient matrix `coeff i j = coeff j i`. -/
@[ext]
structure SymBivar (F : Type*) (t : ℕ) where
  /-- Matrix of coefficients `a_{i, j}` of `X^i Y^j`. -/
  coeff : Fin (t + 1) → Fin (t + 1) → F
  /-- Symmetry condition `a_{i, j} = a_{j, i}`. -/
  symm : ∀ i j, coeff i j = coeff j i

/-- Handwritten `DecidableEq` on `SymBivar` so concrete `decide` checks evaluate transparently. -/
instance instDecidableEqSymBivar {F : Type*} {t : ℕ} [DecidableEq F] :
    DecidableEq (SymBivar F t)
  | ⟨c₁, h₁⟩, ⟨c₂, h₂⟩ =>
    if hc : c₁ = c₂ then isTrue (by cases hc; rfl)
    else isFalse (fun h => hc (congrArg SymBivar.coeff h))

section AlgInstances

variable {F : Type*} {t : ℕ}

instance instZeroSymBivar [Zero F] : Zero (SymBivar F t) where
  zero := ⟨0, fun _ _ => rfl⟩

instance instInhabitedSymBivar [Zero F] : Inhabited (SymBivar F t) := ⟨0⟩

instance instAddSymBivar [Add F] : Add (SymBivar F t) where
  add A B :=
    { coeff := fun i j => A.coeff i j + B.coeff i j
      symm := fun i j => by rw [A.symm, B.symm] }

instance instNegSymBivar [Neg F] : Neg (SymBivar F t) where
  neg A :=
    { coeff := fun i j => -A.coeff i j
      symm := fun i j => by rw [A.symm] }

instance instSubSymBivar [Sub F] : Sub (SymBivar F t) where
  sub A B :=
    { coeff := fun i j => A.coeff i j - B.coeff i j
      symm := fun i j => by rw [A.symm, B.symm] }

instance instAddCommGroupSymBivar [AddCommGroup F] : AddCommGroup (SymBivar F t) where
  add_assoc A B C := by ext i j; exact add_assoc _ _ _
  zero_add A := by ext i j; exact zero_add _
  add_zero A := by ext i j; exact add_zero _
  neg_add_cancel A := by ext i j; exact neg_add_cancel _
  add_comm A B := by ext i j; exact add_comm _ _
  sub_eq_add_neg A B := by ext i j; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instSMulSymBivar [Mul F] : SMul F (SymBivar F t) where
  smul c A :=
    { coeff := fun i j => c * A.coeff i j
      symm := fun i j => by rw [A.symm] }

@[simp] theorem zero_coeff [Zero F] (i j : Fin (t + 1)) :
    (0 : SymBivar F t).coeff i j = 0 := rfl

@[simp] theorem add_coeff [Add F] (A B : SymBivar F t) (i j : Fin (t + 1)) :
    (A + B).coeff i j = A.coeff i j + B.coeff i j := rfl

@[simp] theorem neg_coeff [Neg F] (A : SymBivar F t) (i j : Fin (t + 1)) :
    (-A).coeff i j = -A.coeff i j := rfl

@[simp] theorem sub_coeff [Sub F] (A B : SymBivar F t) (i j : Fin (t + 1)) :
    (A - B).coeff i j = A.coeff i j - B.coeff i j := rfl

@[simp] theorem smul_coeff [Mul F] (c : F) (A : SymBivar F t) (i j : Fin (t + 1)) :
    (c • A).coeff i j = c * A.coeff i j := rfl

end AlgInstances

/-- Equivalence between symmetric coefficient matrices `SymBivar F t` and upper-triangular
coefficient tables `UpperIdx t → F`. -/
@[expose] def symBivarEquivUpper (F : Type*) (t : ℕ) :
    SymBivar F t ≃ (UpperIdx t → F) where
  toFun A u := A.coeff u.row u.col
  invFun f :=
    { coeff := fun i j =>
        if h : i ≤ j then f ⟨i, j, h⟩
        else f ⟨j, i, le_of_not_ge h⟩
      symm := fun i j => by
        by_cases h : i ≤ j
        · by_cases hji : j ≤ i
          · have heq : i = j := le_antisymm h hji
            subst heq
            simp
          · simp [h, hji]
        · have hji : j ≤ i := le_of_not_ge h
          simp [h, hji] }
  left_inv A := by
    ext i j
    by_cases h : i ≤ j
    · simp [h]
    · simp [h, A.symm i j]
  right_inv f := by
    funext u
    simp [u.le]

instance instFintypeSymBivar {F : Type*} {t : ℕ} [Fintype F] : Fintype (SymBivar F t) :=
  Fintype.ofEquiv (UpperIdx t → F) (symBivarEquivUpper F t).symm

end IndexAndBivar

section KeyAgreement

variable {F : Type*} [CommSemiring F] {t : ℕ}

/-- Party key polynomial `k_x(Y) = ∑ j, (∑ i, A_{i, j} x^i) Y^j` issued to a party with
identifier `x : F`. -/
@[expose] noncomputable def keyPoly (A : SymBivar F t) (x : F) : Polynomial F :=
  ∑ j : Fin (t + 1), Polynomial.C (∑ i : Fin (t + 1), A.coeff i j * x ^ (i : ℕ)) *
    Polynomial.X ^ (j : ℕ)

/-- Computable pairwise key derived by party `x` evaluating `keyPoly A x` at partner `y`:
`∑ j, (∑ i, A_{i, j} x^i) y^j`. -/
@[expose] def pairKey (A : SymBivar F t) (x y : F) : F :=
  ∑ j : Fin (t + 1), (∑ i : Fin (t + 1), A.coeff i j * x ^ (i : ℕ)) * y ^ (j : ℕ)

/-- Evaluating the polynomial `keyPoly A x` at `y` equals the computable key `pairKey A x y`. -/
@[simp] theorem eval_keyPoly (A : SymBivar F t) (x y : F) :
    (keyPoly A x).eval y = pairKey A x y := by
  simp [keyPoly, pairKey, Polynomial.eval_finsetSum]

/-- The `k`-th coefficient of `keyPoly A x` is `∑ i, A_{i, k} x^i` for `k ≤ t`, and `0` above
`t`. -/
theorem coeff_keyPoly (A : SymBivar F t) (x : F) (k : ℕ) :
    (keyPoly A x).coeff k =
      if hk : k < t + 1 then ∑ i : Fin (t + 1), A.coeff i ⟨k, hk⟩ * x ^ (i : ℕ) else 0 := by
  rw [keyPoly, Polynomial.finsetSum_coeff]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · rw [Polynomial.coeff_C_mul_X_pow]
      simp
    · intro j _ hj
      have hne : j.val ≠ k := fun h => hj (Fin.ext h)
      rw [Polynomial.coeff_C_mul_X_pow]
      simp [hne.symm]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hne : j.val ≠ k := fun h => hk (h ▸ j.isLt)
    rw [Polynomial.coeff_C_mul_X_pow]
    simp [hne.symm]

/-- Each party's key polynomial has degree strictly less than `t + 1`. -/
theorem keyPoly_degree_lt (A : SymBivar F t) (x : F) :
    (keyPoly A x).degree < ((t + 1 : ℕ) : WithBot ℕ) := by
  rw [keyPoly]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le Finset.univ _)
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe (t + 1))).mpr fun j _ => ?_)
  refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
  exact WithBot.coe_lt_coe.mpr j.isLt

/-- **Exact non-interactive key agreement**: `pairKey A x y = pairKey A y x` for all `x, y : F`. -/
theorem pairKey_symm (A : SymBivar F t) (x y : F) :
    pairKey A x y = pairKey A y x := by
  simp only [pairKey, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [A.symm i j]
  ring

end KeyAgreement

section LinearAlgebra

variable {F : Type*} [CommSemiring F] {t : ℕ}

/-- The key polynomial of a sum of dealer polynomials is the sum of the key polynomials. -/
theorem keyPoly_add (A B : SymBivar F t) (x : F) :
    keyPoly (A + B) x = keyPoly A x + keyPoly B x := by
  simp [keyPoly, add_mul, Finset.sum_add_distrib]

/-- Scaling the dealer polynomial by `c` scales every key polynomial by `c`. -/
theorem keyPoly_smul (c : F) (A : SymBivar F t) (x : F) :
    keyPoly (c • A) x = Polynomial.C c * keyPoly A x := by
  simp only [keyPoly, smul_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsum :
      ∑ i : Fin (t + 1), c * A.coeff i j * x ^ (i : ℕ) =
        c * ∑ i : Fin (t + 1), A.coeff i j * x ^ (i : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum, map_mul]
  ring

/-- The pairwise key of a sum of dealer polynomials is the sum of the pairwise keys. -/
theorem pairKey_add (A B : SymBivar F t) (x y : F) :
    pairKey (A + B) x y = pairKey A x y + pairKey B x y := by
  rw [← eval_keyPoly, keyPoly_add, Polynomial.eval_add, eval_keyPoly, eval_keyPoly]

/-- Scaling the dealer polynomial by `c` scales every pairwise key by `c`. -/
theorem pairKey_smul (c : F) (A : SymBivar F t) (x y : F) :
    pairKey (c • A) x y = c * pairKey A x y := by
  rw [← eval_keyPoly, keyPoly_smul, Polynomial.eval_mul, Polynomial.eval_C, eval_keyPoly]

/-- Symmetric rank-1 bivariate polynomial `p(X) p(Y)` truncated to degree `≤ t` in each variable. -/
private noncomputable def rankOne (p : Polynomial F) : SymBivar F t where
  coeff i j := p.coeff (i : ℕ) * p.coeff (j : ℕ)
  symm _ _ := mul_comm _ _

private theorem sum_fin_coeff_mul_C_X_pow {p : Polynomial F} (hp : p.natDegree ≤ t) :
    ∑ i : Fin (t + 1), Polynomial.C (p.coeff (i : ℕ)) * Polynomial.X ^ (i : ℕ) = p := by
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (p.coeff i) * Polynomial.X ^ i)]
  have heq :
      ∑ i ∈ Finset.range (t + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i =
        ∑ i ∈ Finset.range (t + 1), Polynomial.monomial i (p.coeff i) :=
    Finset.sum_congr rfl fun i _ => Polynomial.C_mul_X_pow_eq_monomial
  rw [heq]
  exact (Polynomial.as_sum_range' p (t + 1) (Nat.lt_succ_of_le hp)).symm

private theorem sum_fin_coeff_mul_pow {p : Polynomial F} (hp : p.natDegree ≤ t) (x : F) :
    ∑ i : Fin (t + 1), p.coeff (i : ℕ) * x ^ (i : ℕ) = p.eval x := by
  have h := congrArg (Polynomial.eval x) (sum_fin_coeff_mul_C_X_pow hp)
  simpa [Polynomial.eval_finsetSum] using h

/-- For `p.natDegree ≤ t`, the key polynomial of `rankOne p` at `x` is `p(x) • p`. -/
private theorem keyPoly_rankOne {p : Polynomial F} (hp : p.natDegree ≤ t) (x : F) :
    keyPoly (rankOne (t := t) p) x = Polynomial.C (p.eval x) * p := by
  rw [keyPoly]
  have hinner (j : Fin (t + 1)) :
      ∑ i : Fin (t + 1), (rankOne (t := t) p).coeff i j * x ^ (i : ℕ) =
        p.eval x * p.coeff (j : ℕ) := by
    calc ∑ i : Fin (t + 1), p.coeff (i : ℕ) * p.coeff (j : ℕ) * x ^ (i : ℕ)
        = (∑ i : Fin (t + 1), p.coeff (i : ℕ) * x ^ (i : ℕ)) * p.coeff (j : ℕ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = p.eval x * p.coeff (j : ℕ) := by rw [sum_fin_coeff_mul_pow hp x]
  simp_rw [hinner, map_mul, mul_assoc, ← Finset.mul_sum, sum_fin_coeff_mul_C_X_pow hp]

/-- For `p.natDegree ≤ t`, `pairKey (rankOne p) x y = p.eval x * p.eval y`. -/
private theorem pairKey_rankOne {p : Polynomial F} (hp : p.natDegree ≤ t) (x y : F) :
    pairKey (rankOne (t := t) p) x y = p.eval x * p.eval y := by
  rw [← eval_keyPoly, keyPoly_rankOne hp, Polynomial.eval_mul, Polynomial.eval_C]

end LinearAlgebra

section VanishPoly

variable {F : Type*} [CommRing F]

/-- Coalition vanishing polynomial `∏ w ∈ C, (X - α w)` used for secrecy shifts. -/
private noncomputable def vanishPoly {n : ℕ} (C : Finset (Fin n)) (α : Fin n → F) :
    Polynomial F :=
  ∏ w ∈ C, (Polynomial.X - Polynomial.C (α w))

private theorem vanishPoly_natDegree_le {n : ℕ} (C : Finset (Fin n)) (α : Fin n → F) :
    (vanishPoly C α).natDegree ≤ C.card := by
  refine le_trans (Polynomial.natDegree_prod_le C _) ?_
  calc ∑ w ∈ C, (Polynomial.X - Polynomial.C (α w)).natDegree
      ≤ ∑ _w ∈ C, 1 := by
        refine Finset.sum_le_sum fun w _ => ?_
        refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
        simp [Polynomial.natDegree_X_le]
    _ = C.card := by simp

private theorem eval_vanishPoly_of_mem {n : ℕ} (C : Finset (Fin n)) (α : Fin n → F)
    {w : Fin n} (hw : w ∈ C) :
    (vanishPoly C α).eval (α w) = 0 := by
  rw [vanishPoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hw (by simp)

private theorem eval_vanishPoly_ne_zero [IsDomain F] {n : ℕ} (C : Finset (Fin n)) (α : Fin n → F)
    (hα : Function.Injective α) {u : Fin n} (hu : u ∉ C) :
    (vanishPoly C α).eval (α u) ≠ 0 := by
  rw [vanishPoly, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
  intro hEq
  exact hu (hα hEq ▸ hw)

end VanishPoly

section CoalitionSecrecy

/-- **Exact `PMF` `t`-coalition secrecy (intermediate step)**: for any coalition `C` of size
`C.card ≤ t`, injective party identifiers `α : Fin n → F`, and any `u, v ∉ C`, under a uniformly
random symmetric bivariate polynomial `A : SymBivar F t`, the pairwise key `pairKey A (α u) (α v)`
is uniformly distributed over `F` and statistically independent of the coalition's entire joint key
view `fun w : C => keyPoly A (α w)`. -/
theorem coalition_indepUniform {F : Type*} [Field F] [Fintype F] {n t : ℕ}
    (C : Finset (Fin n)) (hC : C.card ≤ t) (α : Fin n → F) (hα : Function.Injective α)
    {u v : Fin n} (hu : u ∉ C) (hv : v ∉ C) :
    PMF.IndepUniform (PMF.uniformOfFintype (SymBivar F t))
      (fun A (w : C) => keyPoly A (α w.val)) (fun A => pairKey A (α u) (α v)) := by
  let p := vanishPoly C α
  have hp : p.natDegree ≤ t := le_trans (vanishPoly_natDegree_le C α) hC
  let R : SymBivar F t := rankOne p
  have hRnz : pairKey R (α u) (α v) ≠ 0 := by
    rw [pairKey_rankOne hp]
    exact mul_ne_zero (eval_vanishPoly_ne_zero C α hα hu) (eval_vanishPoly_ne_zero C α hα hv)
  let S : SymBivar F t := (pairKey R (α u) (α v))⁻¹ • R
  refine PMF.IndepUniform.of_shift (fun c => c • S) ?_ ?_
  · intro A c
    funext w
    rw [keyPoly_add, keyPoly_smul, keyPoly_smul, keyPoly_rankOne hp,
      eval_vanishPoly_of_mem C α w.property]
    simp
  · intro A c
    rw [pairKey_add, pairKey_smul, pairKey_smul, inv_mul_cancel₀ hRnz, mul_one]

/-- **Adversary key-guessing bound (intermediate step)**: no matter what deterministic strategy
`guess : (C → Polynomial F) → F` a `t`-coalition `C` applies to its joint key polynomials,
the exact probability that `guess` predicts `pairKey A (α u) (α v)` (`u, v ∉ C`) is
`(|F| : ℝ≥0∞)⁻¹`. -/
theorem toOuterMeasure_coalition_guess {F : Type*} [Field F] [Fintype F] {n t : ℕ}
    (C : Finset (Fin n)) (hC : C.card ≤ t) (α : Fin n → F) (hα : Function.Injective α)
    {u v : Fin n} (hu : u ∉ C) (hv : v ∉ C) (guess : (C → Polynomial F) → F) :
    (PMF.uniformOfFintype (SymBivar F t)).toOuterMeasure
        {A | guess (fun w : C => keyPoly A (α w.val)) = pairKey A (α u) (α v)} =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  let E : Set ((C → Polynomial F) × F) := {p | match p with | (view, key) => guess view = key}
  have hpre :
      {A : SymBivar F t | guess (fun w : C => keyPoly A (α w.val)) = pairKey A (α u) (α v)} =
        (fun A => (fun w : C => keyPoly A (α w.val), pairKey A (α u) (α v))) ⁻¹' E := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply,
    (coalition_indepUniform C hC α hα hu hv).map_pair_eq, PMF.toOuterMeasure_bind_apply]
  have hinner (view : C → Polynomial F) :
      ((PMF.uniformOfFintype F).map (view, ·)).toOuterMeasure E =
        (Fintype.card F : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_map_apply]
    have hpreE : ((view, ·) ⁻¹' E) = ({guess view} : Set F) := by
      ext k
      simp [E, eq_comm]
    rw [hpreE, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
  simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end CoalitionSecrecy

section CollusionAttack

variable {F ι : Type*} [Field F]

/-- Computable Lagrange interpolation recovery of `pairKey A x (α v)` from a coalition `T`'s
pairwise keys `{pairKey A (α w) (α v) : w ∈ T}`. -/
@[expose] def collusionRecover [DecidableEq ι] (T : Finset ι) (α : ι → F) (x : F)
    (shares : T → F) : F :=
  ∑ w ∈ T.attach, (∏ j ∈ T.erase w.val, (x - α j) / (α w.val - α j)) * shares w

/-- **Lagrange `(t + 1)`-collusion recovery (intermediate step)**: any coalition `T` of at least
`t + 1` parties with distinct identifiers on `T` can interpolate `{pairKey A (α w) (α v) : w ∈ T}`
to recover `pairKey A (α u) (α v)` for every `u, v : ι` (even when `u, v ∉ T`). -/
theorem collusionRecover_pairKey [DecidableEq ι] {t : ℕ} (A : SymBivar F t) (T : Finset ι)
    (hT : t + 1 ≤ T.card) (α : ι → F) (hα : Set.InjOn α T) (u v : ι) :
    collusionRecover T α (α u) (fun w => pairKey A (α w.val) (α v)) =
      pairKey A (α u) (α v) := by
  have hdeg : (keyPoly A (α v)).degree < (T.card : WithBot ℕ) :=
    lt_of_lt_of_le (keyPoly_degree_lt A (α v)) (by exact_mod_cast hT)
  have hsum :
      collusionRecover T α (α u) (fun w => pairKey A (α w.val) (α v)) =
        ∑ w ∈ T, (Lagrange.basis T α w).eval (α u) * (keyPoly A (α v)).eval (α w) := by
    rw [collusionRecover, Finset.sum_attach T
      (fun w => (∏ j ∈ T.erase w, (α u - α j) / (α w - α j)) * pairKey A (α w) (α v))]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Lagrange.eval_basis, pairKey_symm A (α w) (α v), eval_keyPoly]
  rw [hsum, ← Lagrange.eval_eq_sum_eval_basis_mul_eval hα hdeg (α u), eval_keyPoly,
    pairKey_symm]

/-- **Uniqueness under `(t + 1)`-collusion (intermediate step)**: if two symmetric degree-`≤ t`
KPS matrices agree on all pairs `{(w, v) | w ∈ T}` for `t + 1 ≤ T.card` and injective `α` on `T`,
they yield the exact same pairwise key `pairKey · (α u) (α v)` for every party `u`. -/
theorem pairKey_eq_of_eqOn_collusion {t : ℕ} {A B : SymBivar F t} (T : Finset ι)
    (hT : t + 1 ≤ T.card) (α : ι → F) (hα : Set.InjOn α T) {v : ι}
    (hAgree : ∀ w ∈ T, pairKey A (α w) (α v) = pairKey B (α w) (α v)) (u : ι) :
    pairKey A (α u) (α v) = pairKey B (α u) (α v) := by
  classical
  rw [← collusionRecover_pairKey A T hT α hα u v,
      ← collusionRecover_pairKey B T hT α hα u v]
  congr 1
  funext w
  exact hAgree w.val w.property

end CollusionAttack

end Cslib.Crypto.Protocols.SecretSharing.BlundoKPS
