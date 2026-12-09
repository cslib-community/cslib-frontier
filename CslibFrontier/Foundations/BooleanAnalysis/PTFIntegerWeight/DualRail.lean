/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.Basic
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tight integer weight lower bounds for degree-`d` PTFs (dual-rail construction)

This module proves an unconditional `M ^ M = k ^ (d * k ^ d)` lower bound on the top-degree
Fourier coefficients of every real unit-margin degree-`d` PTF representation (and hence on the
integer weights in both the `{-1, +1}ⁿ` and `{0, 1}ⁿ` bases) of an explicit degree-`d` polynomial
threshold function on `n = 4 * d * k + d + 1` Boolean variables (`k = 2 ^ t`, `d ≥ 1`).
Along `n = 4 * d * k + d + 1`, this gives `log₂ W ≥ (d / (4 d)^d) n^d log₂ n - O_d(n^d)`,
closing the `log n` exponent gap between Podolskii (2009) and Muroga's determinant upper bound
[Muroga1971] [ODonnell2014] [Hastad1994].

## Proof overview

1. **Tensor Sylvester–Hadamard matrix**: `H_M = (Matrix.sylvesterHadamard ℤ t)^{\otimes d}` of
   order `M = k^d` satisfies `H_Mᵀ = H_M`, `|H_M a b| = 1`, and `H_M * H_M = M • I_M`.
2. **Explicit unimodular solver and dual certificate**: for the `(2M + 1) × (2M + 1)` cyclic-break
   matrix `A`, we give an explicit integer right-inverse via `bidiagInv` (avoiding determinants
   altogether) and an explicit integer left-vector `c_γ` satisfying `c_γᵀ A = e_{2M}ᵀ` and
   `‖c_γ‖₁ ≥ 2 M^M`.
3. **Dual-rail features and equivariant symmetrization**: on `4dk + d + 1` dual-rail Boolean
   variables, the degree-`d` integer-valued feature map `Φ` realizes every row of `A` on a single
   Boolean input and is equivariant under the product symmetry group `G_sign × G_swap`, which
   annihilates all off-support monomials of degree at most `d`.

## Main results

* `Cslib.BitString.exists_ptf_unitMargin_ge_pow_self`: for all `d ≥ 1` and `t : ℕ` (`k = 2^t`,
  `M = k^d`), there exists a degree-`d` PTF on `4dk + d + 1` bits whose every unit-margin
  degree-`d` representation has a degree-`d` Fourier coefficient of magnitude at least `M^M`.
* `Cslib.BitString.exists_ptf_dualRail_intWeight_ge`: combined `{-1, +1}ⁿ` and `{0, 1}ⁿ` integer
  weight lower bounds (`M^M` and `2^(d - 1) * M^M`, respectively) for the same explicit PTF.

## References

* [J. Håstad, *On the size of weights for threshold gates*][Hastad1994]
* [S. Muroga, *Threshold Logic and Its Applications*][Muroga1971]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

namespace Cslib.BitString

open Finset Matrix
open scoped BigOperators

/-! ### Section 1: Tensor Walsh–Hadamard matrix `H_M` -/

section TensorHadamard

private theorem order_pos (d t : ℕ) : 0 < (2 ^ t) ^ d :=
  pow_pos (pow_pos (by norm_num : 0 < 2) t) d

/-- Zero index in `Fin ((2 ^ t) ^ d)`. -/
private def zeroIdx (d t : ℕ) : Fin ((2 ^ t) ^ d) :=
  ⟨0, order_pos d t⟩

/-- Last index `(2 ^ t) ^ d - 1` in `Fin ((2 ^ t) ^ d)`. -/
private def lastIdx (d t : ℕ) : Fin ((2 ^ t) ^ d) :=
  ⟨(2 ^ t) ^ d - 1, Nat.sub_lt (order_pos d t) Nat.one_pos⟩

/-- Fixed bijection between `Fin (k ^ d)` and `d`-tuples `Fin d → Fin k`. -/
private noncomputable def tupleEquiv (d k : ℕ) : Fin (k ^ d) ≃ (Fin d → Fin k) :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_fun])

/-- The `d`-fold Kronecker power `H_M = (Matrix.sylvesterHadamard ℤ t)^{\otimes d}` (`k = 2^t`). -/
private noncomputable def tensorHadamard (d t : ℕ) :
    Matrix (Fin ((2 ^ t) ^ d)) (Fin ((2 ^ t) ^ d)) ℤ :=
  fun a b =>
    ∏ s : Fin d, Matrix.sylvesterHadamard ℤ t (tupleEquiv d (2 ^ t) a s) (tupleEquiv d (2 ^ t) b s)

private theorem exists_coord_ne_of_tupleEquiv_ne {d k : ℕ} {a b : Fin (k ^ d)} (hab : a ≠ b) :
    ∃ s : Fin d, tupleEquiv d k a s ≠ tupleEquiv d k b s :=
  Function.ne_iff.1 fun h => hab ((tupleEquiv d k).injective h)

private theorem abs_tensorHadamard (d t : ℕ) (a b : Fin ((2 ^ t) ^ d)) :
    |tensorHadamard d t a b| = 1 := by
  simp only [tensorHadamard, abs_prod]
  refine prod_eq_one fun s _ => ?_
  rcases Matrix.sylvesterHadamard_apply_eq_one_or_neg_one ℤ t _ _ with h | h <;>
    rw [h] <;> norm_num

private theorem tensorHadamard_mem_pm_one (d t : ℕ) (a b : Fin ((2 ^ t) ^ d)) :
    tensorHadamard d t a b = 1 ∨ tensorHadamard d t a b = -1 :=
  (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 (abs_tensorHadamard d t a b)

private theorem tensorHadamard_mul_self (d t : ℕ) :
    tensorHadamard d t * tensorHadamard d t =
      (((2 ^ t) ^ d : ℕ) : ℤ) • (1 : Matrix (Fin ((2 ^ t) ^ d)) (Fin ((2 ^ t) ^ d)) ℤ) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, tensorHadamard]
  have hprod :
      ∑ c : Fin ((2 ^ t) ^ d),
        (∏ s : Fin d,
          Matrix.sylvesterHadamard ℤ t (tupleEquiv d (2 ^ t) a s) (tupleEquiv d (2 ^ t) c s)) *
        (∏ s : Fin d,
          Matrix.sylvesterHadamard ℤ t (tupleEquiv d (2 ^ t) c s) (tupleEquiv d (2 ^ t) b s)) =
      ∑ f : Fin d → Fin (2 ^ t),
        ∏ s : Fin d, Matrix.sylvesterHadamard ℤ t (tupleEquiv d (2 ^ t) a s) (f s) *
          Matrix.sylvesterHadamard ℤ t (f s) (tupleEquiv d (2 ^ t) b s) :=
    Fintype.sum_equiv (tupleEquiv d (2 ^ t)) _ _ fun _ => (prod_mul_distrib).symm
  rw [hprod, ← Fintype.prod_sum fun s j =>
    Matrix.sylvesterHadamard ℤ t (tupleEquiv d (2 ^ t) a s) j *
      Matrix.sylvesterHadamard ℤ t j (tupleEquiv d (2 ^ t) b s)]
  have hfactor (s : Fin d) :
      ∑ j : Fin (2 ^ t),
        Matrix.sylvesterHadamard ℤ t (tupleEquiv d (2 ^ t) a s) j *
          Matrix.sylvesterHadamard ℤ t j (tupleEquiv d (2 ^ t) b s) =
      if tupleEquiv d (2 ^ t) a s = tupleEquiv d (2 ^ t) b s then ((2 ^ t : ℕ) : ℤ) else 0 := by
    have hH := congrFun (congrFun (Matrix.isHadamard_sylvesterHadamard ℤ t).conjTranspose_mul
      (tupleEquiv d (2 ^ t) a s)) (tupleEquiv d (2 ^ t) b s)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      Matrix.one_apply, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero] at hH
    rw [← hH]
    refine sum_congr rfl fun j _ => ?_
    have hsym : Matrix.sylvesterHadamard ℤ t (tupleEquiv d (2 ^ t) a s) j =
        Matrix.sylvesterHadamard ℤ t j (tupleEquiv d (2 ^ t) a s) :=
      (congrFun (congrFun (Matrix.transpose_sylvesterHadamard ℤ t) _) _).symm
    rw [hsym]
  simp only [hfactor]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, prod_const, card_univ, Fintype.card_fin, mul_one, Nat.cast_pow]
  · simp only [hab, ↓reduceIte, mul_zero]
    obtain ⟨s, hs⟩ := exists_coord_ne_of_tupleEquiv_ne hab
    exact prod_eq_zero (mem_univ s) (by simp only [hs, ↓reduceIte])

private theorem tensorHadamard_mulVec_mulVec (d t : ℕ) (v : Fin ((2 ^ t) ^ d) → ℤ) :
    (tensorHadamard d t).mulVec ((tensorHadamard d t).mulVec v) =
      (((2 ^ t) ^ d : ℕ) : ℤ) • v := by
  rw [Matrix.mulVec_mulVec, tensorHadamard_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec]

end TensorHadamard

/-! ### Section 2: Cyclic shift, explicit integer solver, and dual certificate -/

section CyclicAndSolver

/-- Cyclic predecessor modulo `M = (2 ^ t) ^ d` (`q ↦ (q - 1) mod M`). -/
private def predM (d t : ℕ) (q : Fin ((2 ^ t) ^ d)) : Fin ((2 ^ t) ^ d) :=
  ⟨(q.val + (2 ^ t) ^ d - 1) % (2 ^ t) ^ d, Nat.mod_lt _ (order_pos d t)⟩

/-- Cyclic successor modulo `M = (2 ^ t) ^ d` (`p ↦ (p + 1) mod M`). -/
private def succM (d t : ℕ) (p : Fin ((2 ^ t) ^ d)) : Fin ((2 ^ t) ^ d) :=
  ⟨(p.val + 1) % (2 ^ t) ^ d, Nat.mod_lt _ (order_pos d t)⟩

private theorem predM_succM (d t : ℕ) (p : Fin ((2 ^ t) ^ d)) :
    predM d t (succM d t p) = p := by
  ext
  simp only [predM, succM]
  by_cases hp : p.val + 1 < (2 ^ t) ^ d
  · rw [Nat.mod_eq_of_lt hp]
    have h1 : p.val + 1 + (2 ^ t) ^ d - 1 = p.val + (2 ^ t) ^ d := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
  · have hp_eq : p.val + 1 = (2 ^ t) ^ d := by omega
    rw [hp_eq, Nat.mod_self, zero_add,
      Nat.mod_eq_of_lt (Nat.sub_lt (order_pos d t) Nat.one_pos)]
    omega

private theorem succM_predM (d t : ℕ) (q : Fin ((2 ^ t) ^ d)) :
    succM d t (predM d t q) = q := by
  ext
  simp only [predM, succM]
  have hM : 0 < (2 ^ t) ^ d := order_pos d t
  by_cases hq : q.val = 0
  · rw [hq, zero_add, Nat.mod_eq_of_lt (by omega : (2 ^ t) ^ d - 1 < (2 ^ t) ^ d)]
    have h1 : (2 ^ t) ^ d - 1 + 1 = (2 ^ t) ^ d := by omega
    rw [h1, Nat.mod_self]
  · have h1 : q.val + (2 ^ t) ^ d - 1 = (q.val - 1) + (2 ^ t) ^ d := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : q.val - 1 < (2 ^ t) ^ d)]
    have h2 : q.val - 1 + 1 = q.val := by omega
    rw [h2, Nat.mod_eq_of_lt q.isLt]

private def predMEquiv (d t : ℕ) : Fin ((2 ^ t) ^ d) ≃ Fin ((2 ^ t) ^ d) where
  toFun := predM d t
  invFun := succM d t
  left_inv := succM_predM d t
  right_inv := predM_succM d t

private theorem predM_zero (d t : ℕ) : predM d t (zeroIdx d t) = lastIdx d t := by
  ext
  simp only [predM, zeroIdx, lastIdx, zero_add]
  exact Nat.mod_eq_of_lt (Nat.sub_lt (order_pos d t) Nat.one_pos)

private theorem predM_val_of_ne_zero (d t : ℕ) {q : Fin ((2 ^ t) ^ d)} (hq : q ≠ zeroIdx d t) :
    (predM d t q).val = q.val - 1 := by
  have hpos : 0 < q.val := by
    have : q.val ≠ 0 := fun h => hq (Fin.ext h)
    omega
  simp only [predM]
  have h1 : q.val + (2 ^ t) ^ d - 1 = (q.val - 1) + (2 ^ t) ^ d := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : q.val - 1 < (2 ^ t) ^ d)]

private theorem predM_eq_last_iff (d t : ℕ) (q : Fin ((2 ^ t) ^ d)) :
    predM d t q = lastIdx d t ↔ q = zeroIdx d t := by
  constructor
  · intro h
    have h1 := congrArg (succM d t) h
    rw [succM_predM] at h1
    rw [h1]
    ext
    have hM := order_pos d t
    simp only [succM, lastIdx, zeroIdx]
    have h2 : (2 ^ t) ^ d - 1 + 1 = (2 ^ t) ^ d := by omega
    rw [h2, Nat.mod_self]
  · rintro rfl
    exact predM_zero d t

/-- Explicit integer solution `(x, y, z)` to `A_{2M+1} (x, y, z) = (b1, b2, b0)`. -/
private noncomputable def solveDualRail (d t : ℕ)
    (b1 b2 : Fin ((2 ^ t) ^ d) → ℤ) (b0 : ℤ) :
    (Fin ((2 ^ t) ^ d) → ℤ) × (Fin ((2 ^ t) ^ d) → ℤ) × ℤ :=
  let M := (2 ^ t) ^ d
  let H := tensorHadamard d t
  let eLast : Fin M := lastIdx d t
  let sb0 : Fin M → ℤ := Pi.single eLast b0
  let r : Fin M → ℤ := b1 + H.mulVec b2 - (M : ℤ) • sb0
  let y : Fin M → ℤ := (bidiagInv ℤ M (M : ℤ)).mulVec r
  let z : ℤ := y (zeroIdx d t) - b0
  let x : Fin M → ℤ := H.mulVec ((upperShiftMatrix ℤ M).mulVec y + sb0) - b2
  (x, y, z)

private theorem solveDualRail_eq_row1 (d t : ℕ)
    (b1 b2 : Fin ((2 ^ t) ^ d) → ℤ) (b0 : ℤ) :
    (tensorHadamard d t).mulVec (solveDualRail d t b1 b2 b0).1 +
      (solveDualRail d t b1 b2 b0).2.1 = b1 := by
  dsimp only [solveDualRail]
  let H := tensorHadamard d t
  let sb0 : Fin ((2 ^ t) ^ d) → ℤ := Pi.single (lastIdx d t) b0
  let r : Fin ((2 ^ t) ^ d) → ℤ := b1 + H.mulVec b2 - (((2 ^ t) ^ d : ℕ) : ℤ) • sb0
  let y : Fin ((2 ^ t) ^ d) → ℤ :=
    (bidiagInv ℤ ((2 ^ t) ^ d) (((2 ^ t) ^ d : ℕ) : ℤ)).mulVec r
  let v : Fin ((2 ^ t) ^ d) → ℤ := (upperShiftMatrix ℤ ((2 ^ t) ^ d)).mulVec y + sb0
  change H.mulVec (H.mulVec v - b2) + y = b1
  have hy_eq : y + (((2 ^ t) ^ d : ℕ) : ℤ) • (upperShiftMatrix ℤ ((2 ^ t) ^ d)).mulVec y = r := by
    have h1 : (1 + (((2 ^ t) ^ d : ℕ) : ℤ) • upperShiftMatrix ℤ ((2 ^ t) ^ d)).mulVec y = r := by
      rw [Matrix.mulVec_mulVec, one_add_smul_upperShiftMatrix_mul_bidiagInv, Matrix.one_mulVec]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h1
    exact h1
  have hHx : H.mulVec (H.mulVec v - b2) = (((2 ^ t) ^ d : ℕ) : ℤ) • v - H.mulVec b2 := by
    rw [Matrix.mulVec_sub, tensorHadamard_mulVec_mulVec]
  rw [hHx]
  ext i
  have hyi := congrFun hy_eq i
  simp only [v, r, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hyi ⊢
  linarith

private theorem solveDualRail_eq_row2 (d t : ℕ)
    (b1 b2 : Fin ((2 ^ t) ^ d) → ℤ) (b0 : ℤ) (rIdx : Fin ((2 ^ t) ^ d)) :
    -(solveDualRail d t b1 b2 b0).1 rIdx +
      (∑ q : Fin ((2 ^ t) ^ d),
        tensorHadamard d t rIdx (predM d t q) * (solveDualRail d t b1 b2 b0).2.1 q) -
      tensorHadamard d t rIdx (lastIdx d t) * (solveDualRail d t b1 b2 b0).2.2 = b2 rIdx := by
  dsimp only [solveDualRail]
  have hM : 0 < (2 ^ t) ^ d := order_pos d t
  let H := tensorHadamard d t
  let eLast : Fin ((2 ^ t) ^ d) := lastIdx d t
  let sb0 : Fin ((2 ^ t) ^ d) → ℤ := Pi.single eLast b0
  let r : Fin ((2 ^ t) ^ d) → ℤ := b1 + H.mulVec b2 - (((2 ^ t) ^ d : ℕ) : ℤ) • sb0
  let y : Fin ((2 ^ t) ^ d) → ℤ :=
    (bidiagInv ℤ ((2 ^ t) ^ d) (((2 ^ t) ^ d : ℕ) : ℤ)).mulVec r
  let z : ℤ := y (zeroIdx d t) - b0
  change -(H.mulVec ((upperShiftMatrix ℤ ((2 ^ t) ^ d)).mulVec y + sb0) - b2) rIdx +
    (∑ q : Fin ((2 ^ t) ^ d), H rIdx (predM d t q) * y q) - H rIdx eLast * z = b2 rIdx
  have hshift :
      ∑ q : Fin ((2 ^ t) ^ d), H rIdx (predM d t q) * y q =
        H.mulVec (fun p => y (succM d t p)) rIdx := by
    simp only [Matrix.mulVec, dotProduct]
    refine Fintype.sum_equiv (predMEquiv d t) _ _ fun q => ?_
    simp only [predMEquiv, Equiv.coe_fn_mk, succM_predM]
  have hlast : H rIdx eLast * z = H.mulVec (Pi.single eLast z : Fin ((2 ^ t) ^ d) → ℤ) rIdx := by
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_eq_single eLast]
    · simp only [Pi.single_eq_same]
    · intro p _ hp
      simp only [Pi.single_eq_of_ne hp, mul_zero]
    · intro hmem
      exact absurd (mem_univ eLast) hmem
  have hdiff :
      (fun p : Fin ((2 ^ t) ^ d) => y (succM d t p)) -
          (Pi.single eLast z : Fin ((2 ^ t) ^ d) → ℤ) =
        (upperShiftMatrix ℤ ((2 ^ t) ^ d)).mulVec y + sb0 := by
    ext p
    simp only [sb0, Pi.sub_apply, Pi.add_apply, upperShiftMatrix_mulVec]
    by_cases hp : p.val + 1 < (2 ^ t) ^ d
    · have hne : p ≠ eLast := fun h => by
        have := congrArg Fin.val h
        simp only [eLast, lastIdx] at this
        omega
      have hsucc : succM d t p = ⟨p.val + 1, hp⟩ := by
        ext
        simp only [succM]
        exact Nat.mod_eq_of_lt hp
      simp only [hp, ↓reduceDIte, hsucc, Pi.single_eq_of_ne hne, sub_zero, add_zero]
    · have heq : p = eLast := Fin.ext (by simp only [eLast, lastIdx]; omega)
      subst heq
      have hsucc : succM d t eLast = zeroIdx d t := by
        ext
        simp only [succM, eLast, lastIdx, zeroIdx]
        have h1 : (2 ^ t) ^ d - 1 + 1 = (2 ^ t) ^ d := by omega
        rw [h1, Nat.mod_self]
      simp only [hp, ↓reduceDIte, Pi.single_eq_same, hsucc, zero_add, z]
      ring
  rw [hshift, hlast]
  have hcomb :
      H.mulVec (fun p => y (succM d t p)) rIdx -
        H.mulVec (Pi.single eLast z : Fin ((2 ^ t) ^ d) → ℤ) rIdx =
        H.mulVec ((upperShiftMatrix ℤ ((2 ^ t) ^ d)).mulVec y + sb0) rIdx := by
    rw [← Pi.sub_apply, ← Matrix.mulVec_sub, hdiff]
  simp only [Pi.sub_apply]
  linarith

private theorem solveDualRail_eq_row0 (d t : ℕ)
    (b1 b2 : Fin ((2 ^ t) ^ d) → ℤ) (b0 : ℤ) :
    (solveDualRail d t b1 b2 b0).2.1 (zeroIdx d t) - (solveDualRail d t b1 b2 b0).2.2 = b0 := by
  dsimp only [solveDualRail]
  ring

/-- First `M` entries of the dual left-vector `c_γ`: `(-M) ^ q`. -/
private def c1 (d t : ℕ) (q : Fin ((2 ^ t) ^ d)) : ℤ :=
  (-(((2 ^ t) ^ d : ℕ) : ℤ)) ^ q.val

/-- Middle `M` entries of `c_γ`: `(c1^T H_M)_r`. -/
private noncomputable def c2 (d t : ℕ) (r : Fin ((2 ^ t) ^ d)) : ℤ :=
  ∑ q : Fin ((2 ^ t) ^ d), c1 d t q * tensorHadamard d t q r

/-- Last entry of `c_γ`: `(-M) ^ M - 1`. -/
private def cCyc (d t : ℕ) : ℤ :=
  (-(((2 ^ t) ^ d : ℕ) : ℤ)) ^ ((2 ^ t) ^ d) - 1

private theorem sum_c2_mul_tensorHadamard (d t : ℕ) (p : Fin ((2 ^ t) ^ d)) :
    ∑ r : Fin ((2 ^ t) ^ d), c2 d t r * tensorHadamard d t r p =
      (((2 ^ t) ^ d : ℕ) : ℤ) * c1 d t p := by
  simp only [c2, sum_mul]
  rw [sum_comm]
  have hinner (q : Fin ((2 ^ t) ^ d)) :
      ∑ r : Fin ((2 ^ t) ^ d), c1 d t q * tensorHadamard d t q r * tensorHadamard d t r p =
        c1 d t q * (if q = p then (((2 ^ t) ^ d : ℕ) : ℤ) else 0) := by
    simp only [mul_assoc, ← mul_sum]
    congr 1
    have hmul := congrFun (congrFun (tensorHadamard_mul_self d t) q) p
    simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero] using hmul
  simp only [hinner, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  ring

private theorem cGamma_col1 (d t : ℕ) (j : Fin ((2 ^ t) ^ d)) :
    (∑ r : Fin ((2 ^ t) ^ d), c1 d t r * tensorHadamard d t r j) - c2 d t j = 0 := by
  simp only [c2, sub_self]

private theorem cGamma_col2 (d t : ℕ) (q : Fin ((2 ^ t) ^ d)) :
    c1 d t q + (∑ r : Fin ((2 ^ t) ^ d), c2 d t r * tensorHadamard d t r (predM d t q)) +
      (if q = zeroIdx d t then cCyc d t else 0) = 0 := by
  rw [sum_c2_mul_tensorHadamard]
  have hM : 0 < (2 ^ t) ^ d := order_pos d t
  by_cases hq : q = zeroIdx d t
  · subst hq
    rw [predM_zero]
    simp only [↓reduceIte, c1, cCyc, zeroIdx, lastIdx, pow_zero]
    have hpow : (-(((2 ^ t) ^ d : ℕ) : ℤ)) ^ ((2 ^ t) ^ d) =
        (-(((2 ^ t) ^ d : ℕ) : ℤ)) * (-(((2 ^ t) ^ d : ℕ) : ℤ)) ^ ((2 ^ t) ^ d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hM]
    rw [hpow]
    ring
  · simp only [hq, ↓reduceIte, c1, predM_val_of_ne_zero d t hq]
    have hqpos : 1 ≤ q.val := by
      have : q.val ≠ 0 := fun h => hq (Fin.ext h)
      omega
    have hpow : (-(((2 ^ t) ^ d : ℕ) : ℤ)) ^ q.val =
        (-(((2 ^ t) ^ d : ℕ) : ℤ)) * (-(((2 ^ t) ^ d : ℕ) : ℤ)) ^ (q.val - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hqpos]
    rw [hpow]
    ring

private theorem cGamma_col0 (d t : ℕ) :
    -(∑ r : Fin ((2 ^ t) ^ d), c2 d t r * tensorHadamard d t r (lastIdx d t)) - cCyc d t = 1 := by
  rw [sum_c2_mul_tensorHadamard]
  set M := (2 ^ t) ^ d with hM_def
  have hM : 0 < M := order_pos d t
  simp only [c1, cCyc, lastIdx]
  rw [← hM_def]
  have hpow : (-((M : ℤ))) ^ M = (-((M : ℤ))) * (-((M : ℤ))) ^ (M - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hM]
  rw [hpow]
  ring

/-- Dual identity `c_γᵀ A w = w₀` over `ℝ` for every `(w₁, w₂, w₀)`. -/
private theorem cGamma_dual_identity (d t : ℕ)
    (w1 w2 : Fin ((2 ^ t) ^ d) → ℝ) (w0 : ℝ) :
    (∑ r : Fin ((2 ^ t) ^ d), (c1 d t r : ℝ) *
        ((∑ q : Fin ((2 ^ t) ^ d), (tensorHadamard d t r q : ℝ) * w1 q) + w2 r)) +
    (∑ r : Fin ((2 ^ t) ^ d), (c2 d t r : ℝ) *
        (-w1 r + (∑ q : Fin ((2 ^ t) ^ d), (tensorHadamard d t r (predM d t q) : ℝ) * w2 q) -
          (tensorHadamard d t r (lastIdx d t) : ℝ) * w0)) +
    (cCyc d t : ℝ) * (w2 (zeroIdx d t) - w0) = w0 := by
  have h1 :
      ∑ r : Fin ((2 ^ t) ^ d), (c1 d t r : ℝ) *
          ((∑ q : Fin ((2 ^ t) ^ d), (tensorHadamard d t r q : ℝ) * w1 q) + w2 r) =
      (∑ q : Fin ((2 ^ t) ^ d),
        (∑ r : Fin ((2 ^ t) ^ d), (c1 d t r : ℝ) * (tensorHadamard d t r q : ℝ)) * w1 q) +
        ∑ q : Fin ((2 ^ t) ^ d), (c1 d t q : ℝ) * w2 q := by
    simp only [mul_add, sum_add_distrib, mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun r _ => by ring
  have h2 :
      ∑ r : Fin ((2 ^ t) ^ d), (c2 d t r : ℝ) *
          (-w1 r + (∑ q : Fin ((2 ^ t) ^ d), (tensorHadamard d t r (predM d t q) : ℝ) * w2 q) -
            (tensorHadamard d t r (lastIdx d t) : ℝ) * w0) =
      -(∑ q : Fin ((2 ^ t) ^ d), (c2 d t q : ℝ) * w1 q) +
      (∑ q : Fin ((2 ^ t) ^ d),
        (∑ r : Fin ((2 ^ t) ^ d),
          (c2 d t r : ℝ) * (tensorHadamard d t r (predM d t q) : ℝ)) * w2 q) -
      (∑ r : Fin ((2 ^ t) ^ d),
        (c2 d t r : ℝ) * (tensorHadamard d t r (lastIdx d t) : ℝ)) * w0 := by
    simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_neg, sum_neg_distrib,
      mul_sum]
    congr 1
    · congr 1
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun r _ => by ring
    · rw [sum_mul]
      exact sum_congr rfl fun r _ => by ring
  have h3 : (cCyc d t : ℝ) * (w2 (zeroIdx d t) - w0) =
      (∑ q : Fin ((2 ^ t) ^ d), (if q = zeroIdx d t then (cCyc d t : ℝ) else 0) * w2 q) -
        (cCyc d t : ℝ) * w0 := by
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    ring
  rw [h1, h2, h3]
  have hw1 :
      (∑ q : Fin ((2 ^ t) ^ d),
        (∑ r : Fin ((2 ^ t) ^ d), (c1 d t r : ℝ) * (tensorHadamard d t r q : ℝ)) * w1 q) -
        (∑ q : Fin ((2 ^ t) ^ d), (c2 d t q : ℝ) * w1 q) = 0 := by
    rw [← sum_sub_distrib]
    refine sum_eq_zero fun q _ => ?_
    have hc := congrArg (Int.cast (R := ℝ)) (cGamma_col1 d t q)
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_zero] at hc
    rw [← sub_mul, hc, zero_mul]
  have hw2 :
      (∑ q : Fin ((2 ^ t) ^ d), (c1 d t q : ℝ) * w2 q) +
      (∑ q : Fin ((2 ^ t) ^ d),
        (∑ r : Fin ((2 ^ t) ^ d),
          (c2 d t r : ℝ) * (tensorHadamard d t r (predM d t q) : ℝ)) * w2 q) +
      (∑ q : Fin ((2 ^ t) ^ d),
        (if q = zeroIdx d t then (cCyc d t : ℝ) else 0) * w2 q) = 0 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun q _ => ?_
    have hc := congrArg (Int.cast (R := ℝ)) (cGamma_col2 d t q)
    simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_zero] at hc
    calc (c1 d t q : ℝ) * w2 q +
          (∑ r : Fin ((2 ^ t) ^ d),
            (c2 d t r : ℝ) * (tensorHadamard d t r (predM d t q) : ℝ)) * w2 q +
          (if q = zeroIdx d t then (cCyc d t : ℝ) else 0) * w2 q
        = ((c1 d t q : ℝ) +
          (∑ r : Fin ((2 ^ t) ^ d),
            (c2 d t r : ℝ) * (tensorHadamard d t r (predM d t q) : ℝ)) +
          (if q = zeroIdx d t then (cCyc d t : ℝ) else 0)) * w2 q := by ring
      _ = 0 := by rw [hc, zero_mul]
  have hw0 :
      -((∑ r : Fin ((2 ^ t) ^ d),
          (c2 d t r : ℝ) * (tensorHadamard d t r (lastIdx d t) : ℝ)) * w0) -
        (cCyc d t : ℝ) * w0 = w0 := by
    have hc := congrArg (Int.cast (R := ℝ)) (cGamma_col0 d t)
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_sum, Int.cast_mul, Int.cast_one] at hc
    calc -((∑ r : Fin ((2 ^ t) ^ d),
            (c2 d t r : ℝ) * (tensorHadamard d t r (lastIdx d t) : ℝ)) * w0) -
            (cCyc d t : ℝ) * w0
        = (-(∑ r : Fin ((2 ^ t) ^ d),
            (c2 d t r : ℝ) * (tensorHadamard d t r (lastIdx d t) : ℝ)) -
            (cCyc d t : ℝ)) * w0 := by ring
      _ = w0 := by rw [hc, one_mul]
  linarith

/-- Exact `ℓ₁` lower bound `‖c_γ‖₁ ≥ 2 M^M` (holds for all `d, t`). -/
private theorem cGamma_l1_lower_bound (d t : ℕ) :
    2 * ((((2 ^ t) ^ d) ^ ((2 ^ t) ^ d) : ℕ) : ℤ) ≤
      (∑ q : Fin ((2 ^ t) ^ d), |c1 d t q|) +
      (∑ r : Fin ((2 ^ t) ^ d), |c2 d t r|) + |cCyc d t| := by
  set M := (2 ^ t) ^ d with hM_def
  have hM : 0 < M := order_pos d t
  have habs_c1 (q : Fin M) : |c1 d t q| = (M : ℤ) ^ q.val := by
    simp only [c1, abs_pow, abs_neg, Nat.abs_cast, hM_def]
  set S_prev : ℤ := ∑ i ∈ range (M - 1), (M : ℤ) ^ i
  have hsum_c1 : ∑ q : Fin M, |c1 d t q| = (M : ℤ) * S_prev + 1 := by
    simp only [habs_c1]
    rw [Fin.sum_univ_eq_sum_range (fun i => (M : ℤ) ^ i),
      show range M = range ((M - 1) + 1) by rw [Nat.sub_add_cancel hM],
      sum_range_succ', pow_zero]
    have hmul : ∑ i ∈ range (M - 1), (M : ℤ) ^ (i + 1) = (M : ℤ) * S_prev := by
      simp only [S_prev, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [pow_succ']
    rw [hmul]
  have hc2_each (r : Fin M) : (M : ℤ) ^ (M - 1) - S_prev ≤ |c2 d t r| := by
    set last : Fin M := lastIdx d t
    have hsplit : c2 d t r =
        c1 d t last * tensorHadamard d t last r +
          ∑ q ∈ univ.erase last, c1 d t q * tensorHadamard d t q r := by
      simp only [c2]
      rw [← add_sum_erase _ _ (mem_univ last)]
    have hrev : |c1 d t last * tensorHadamard d t last r| -
        |∑ q ∈ univ.erase last, c1 d t q * tensorHadamard d t q r| ≤ |c2 d t r| := by
      rw [hsplit]
      have htri := abs_sub_abs_le_abs_sub
        (c1 d t last * tensorHadamard d t last r)
        (-(∑ q ∈ univ.erase last, c1 d t q * tensorHadamard d t q r))
      simpa only [sub_neg_eq_add, abs_neg] using htri
    have hlead : |c1 d t last * tensorHadamard d t last r| = (M : ℤ) ^ (M - 1) := by
      rw [abs_mul, habs_c1, abs_tensorHadamard, mul_one]
      rfl
    have htail : |∑ q ∈ univ.erase last, c1 d t q * tensorHadamard d t q r| ≤ S_prev := by
      calc |∑ q ∈ univ.erase last, c1 d t q * tensorHadamard d t q r|
          ≤ ∑ q ∈ univ.erase last, |c1 d t q * tensorHadamard d t q r| := abs_sum_le_sum_abs _ _
        _ = ∑ q ∈ univ.erase last, (M : ℤ) ^ q.val := by
            refine sum_congr rfl fun q _ => ?_
            rw [abs_mul, habs_c1, abs_tensorHadamard, mul_one]
        _ = S_prev := by
            have htot := Fin.sum_univ_eq_sum_range (fun i => (M : ℤ) ^ i) M
            rw [← add_sum_erase _ _ (mem_univ last)] at htot
            have hrange : ∑ i ∈ range M, (M : ℤ) ^ i = S_prev + (M : ℤ) ^ (M - 1) := by
              rw [show range M = range ((M - 1) + 1) by rw [Nat.sub_add_cancel hM],
                sum_range_succ]
            have hlast_val : last.val = M - 1 := rfl
            rw [hlast_val] at htot
            linarith
    linarith
  have hsum_c2 : (M : ℤ) ^ M - (M : ℤ) * S_prev ≤ ∑ r : Fin M, |c2 d t r| := by
    have h1 := sum_le_sum (s := (univ : Finset (Fin M))) fun r _ => hc2_each r
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hpow : (M : ℤ) * (M : ℤ) ^ (M - 1) = (M : ℤ) ^ M := by
      rw [← pow_succ', Nat.sub_add_cancel hM]
    linarith
  have hcCyc_ge : (M : ℤ) ^ M - 1 ≤ |cCyc d t| := by
    have htri := abs_sub_abs_le_abs_sub ((-((M : ℤ))) ^ M) (1 : ℤ)
    simp only [abs_pow, abs_neg, Nat.abs_cast, abs_one] at htri
    exact htri
  have hcast : ((M ^ M : ℕ) : ℤ) = (M : ℤ) ^ M := by push_cast; rfl
  rw [hcast]
  linarith

end CyclicAndSolver

/-! ### Section 3: Dual-rail variables, features, and single-input row realizations -/

section DualRailVars

/-- The `4dk + d + 1` dual-rail Boolean variables of Theorem 1A. -/
private inductive VarA (d k : ℕ) where
  | x (s : Fin d) (i : Fin k) (rail : Bool)
  | u (s : Fin d) (i : Fin k) (rail : Bool)
  | s0 (rail : Bool)
  | sRest (j : Fin (d - 1))
  deriving DecidableEq

private def varAEquiv (d k : ℕ) :
    VarA d k ≃
      ((Fin d × Fin k × Bool) ⊕ (Fin d × Fin k × Bool)) ⊕ (Bool ⊕ Fin (d - 1)) where
  toFun
    | .x s i r => Sum.inl (Sum.inl (s, i, r))
    | .u s i r => Sum.inl (Sum.inr (s, i, r))
    | .s0 r => Sum.inr (Sum.inl r)
    | .sRest j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl (Sum.inl (s, i, r)) => .x s i r
    | Sum.inl (Sum.inr (s, i, r)) => .u s i r
    | Sum.inr (Sum.inl r) => .s0 r
    | Sum.inr (Sum.inr j) => .sRest j
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with (⟨s, i, r⟩ | ⟨s, i, r⟩) | (r | j) <;> rfl

private instance instFintypeVarA (d k : ℕ) : Fintype (VarA d k) :=
  Fintype.ofEquiv _ (varAEquiv d k).symm

private theorem card_varA {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    Fintype.card (VarA d k) = 4 * d * k + d + 1 := by
  rw [Fintype.card_congr (varAEquiv d k)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hmul : d * (k * 2) + d * (k * 2) = 4 * d * k := by ring
  omega

/-- Integer sign of a Boolean bit: `false ↦ 1`, `true ↦ -1`. -/
private def signInt (b : Bool) : ℤ :=
  if b then -1 else 1

private theorem signInt_cast (b : Bool) : (signInt b : ℝ) = signVal b := by
  cases b <;> simp only [signInt, signVal_false, signVal_true, Bool.false_eq_true, ↓reduceIte,
    Int.cast_one, Int.cast_neg]

private theorem signInt_xor (a b : Bool) : signInt (a ^^ b) = signInt a * signInt b := by
  cases a <;> cases b <;> rfl

private theorem prod_signInt_eq_signInt_sum {α : Type*} (s : Finset α) (f : α → Bool) :
    ∏ i ∈ s, signInt (f i) = signInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, sum_empty, Bool.zero_eq_false, signInt, Bool.false_eq_true,
      ↓reduceIte]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, Bool.add_eq_xor, signInt_xor, ih]

/-- Dual-rail ternary integer value `(signInt b₁ + signInt b₂) / 2 ∈ {-1, 0, 1}`. -/
private def railValInt (b1 b2 : Bool) : ℤ :=
  if b1 = b2 then signInt b1 else 0

private theorem railValInt_cast (b1 b2 : Bool) :
    (railValInt b1 b2 : ℝ) = (signVal b1 + signVal b2) / 2 := by
  cases b1 <;> cases b2 <;> norm_num [railValInt, signInt, signVal_false, signVal_true]

private theorem railValInt_comm (b1 b2 : Bool) : railValInt b1 b2 = railValInt b2 b1 := by
  cases b1 <;> cases b2 <;> rfl

private theorem railValInt_xor (b1 b2 e : Bool) :
    railValInt (b1 ^^ e) (b2 ^^ e) = signInt e * railValInt b1 b2 := by
  cases b1 <;> cases b2 <;> cases e <;> rfl

/-- Encode a ternary value `v ∈ {-1, 0, 1}` into a dual-rail pair `Bool → Bool`. -/
private def pairOfTernary (v : ℤ) (rail : Bool) : Bool :=
  if v = 1 then false
  else if v = -1 then true
  else rail

private theorem railValInt_pairOfTernary {v : ℤ} (hv : v = 1 ∨ v = -1 ∨ v = 0) :
    railValInt (pairOfTernary v false) (pairOfTernary v true) = v := by
  rcases hv with rfl | rfl | rfl <;> rfl

/-- Integer-valued feature block `Φ^{(1)}_q(Z)`. -/
private noncomputable def phi1Int (d t : ℕ) (Z : VarA d (2 ^ t) → Bool)
    (q : Fin ((2 ^ t) ^ d)) : ℤ :=
  ∏ s : Fin d,
    railValInt (Z (.x s (tupleEquiv d (2 ^ t) q s) false))
      (Z (.x s (tupleEquiv d (2 ^ t) q s) true))

/-- Integer-valued feature block `Φ^{(2)}_q(Z)` (with odometer cyclic-predecessor indexing). -/
private noncomputable def phi2Int (d t : ℕ) (Z : VarA d (2 ^ t) → Bool)
    (q : Fin ((2 ^ t) ^ d)) : ℤ :=
  ∏ s : Fin d,
    railValInt (Z (.u s (tupleEquiv d (2 ^ t) (predM d t q) s) false))
      (Z (.u s (tupleEquiv d (2 ^ t) (predM d t q) s) true))

/-- Integer-valued cyclic-break feature `Φ_cyc(Z)`. -/
private def phiCycInt (d k : ℕ) (Z : VarA d k → Bool) : ℤ :=
  railValInt (Z (.s0 false)) (Z (.s0 true)) * ∏ j : Fin (d - 1), signInt (Z (.sRest j))

private theorem signVal_coord_mem_lowDegree {ι : Type*} (v : ι) :
    (fun Z : ι → Bool => signVal (Z v)) ∈ lowDegree ℝ ι 1 := by
  have h : (fun Z : ι → Bool => signVal (Z v)) = chi ℝ {v} :=
    funext fun Z => (chi_singleton v Z).symm
  rw [h]
  simpa only [card_singleton] using chi_mem_lowDegree (F := ℝ) ({v} : Finset ι)

private theorem railVal_mem_lowDegree {ι : Type*} (v1 v2 : ι) :
    (fun Z : ι → Bool => (railValInt (Z v1) (Z v2) : ℝ)) ∈ lowDegree ℝ ι 1 := by
  have h : (fun Z : ι → Bool => (railValInt (Z v1) (Z v2) : ℝ)) =
      (1 / 2 : ℝ) • ((fun Z => signVal (Z v1)) + (fun Z => signVal (Z v2))) := by
    funext Z
    simp only [railValInt_cast, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [h]
  exact Submodule.smul_mem _ _
    (Submodule.add_mem _ (signVal_coord_mem_lowDegree v1) (signVal_coord_mem_lowDegree v2))

private theorem phi1_mem_lowDegree (d t : ℕ) (q : Fin ((2 ^ t) ^ d)) :
    (fun Z : VarA d (2 ^ t) → Bool => (phi1Int d t Z q : ℝ)) ∈
      lowDegree ℝ (VarA d (2 ^ t)) d := by
  have h : (fun Z : VarA d (2 ^ t) → Bool => (phi1Int d t Z q : ℝ)) =
      ∏ s : Fin d, fun Z =>
        (railValInt (Z (VarA.x s (tupleEquiv d (2 ^ t) q s) false))
          (Z (VarA.x s (tupleEquiv d (2 ^ t) q s) true)) : ℝ) := by
    funext Z
    simp only [phi1Int, Int.cast_prod, Finset.prod_apply]
  rw [h]
  have hmem := prod_mem_lowDegree (R := ℝ) (ι := VarA d (2 ^ t)) (a := 1) (univ : Finset (Fin d))
    (fun s _ => railVal_mem_lowDegree (VarA.x s (tupleEquiv d (2 ^ t) q s) false)
      (VarA.x s (tupleEquiv d (2 ^ t) q s) true))
  simpa only [card_univ, Fintype.card_fin, mul_one] using hmem

private theorem phi2_mem_lowDegree (d t : ℕ) (q : Fin ((2 ^ t) ^ d)) :
    (fun Z : VarA d (2 ^ t) → Bool => (phi2Int d t Z q : ℝ)) ∈
      lowDegree ℝ (VarA d (2 ^ t)) d := by
  have h : (fun Z : VarA d (2 ^ t) → Bool => (phi2Int d t Z q : ℝ)) =
      ∏ s : Fin d, fun Z =>
        (railValInt (Z (VarA.u s (tupleEquiv d (2 ^ t) (predM d t q) s) false))
          (Z (VarA.u s (tupleEquiv d (2 ^ t) (predM d t q) s) true)) : ℝ) := by
    funext Z
    simp only [phi2Int, Int.cast_prod, Finset.prod_apply]
  rw [h]
  have hmem := prod_mem_lowDegree (R := ℝ) (ι := VarA d (2 ^ t)) (a := 1) (univ : Finset (Fin d))
    (fun s _ => railVal_mem_lowDegree (VarA.u s (tupleEquiv d (2 ^ t) (predM d t q) s) false)
      (VarA.u s (tupleEquiv d (2 ^ t) (predM d t q) s) true))
  simpa only [card_univ, Fintype.card_fin, mul_one] using hmem

private theorem phiCyc_mem_lowDegree {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (fun Z : VarA d k → Bool => (phiCycInt d k Z : ℝ)) ∈ lowDegree ℝ (VarA d k) d := by
  have h : (fun Z : VarA d k → Bool => (phiCycInt d k Z : ℝ)) =
      (fun Z => (railValInt (Z (.s0 false)) (Z (.s0 true)) : ℝ)) *
        ∏ j : Fin (d - 1), fun Z => signVal (Z (.sRest j)) := by
    funext Z
    simp only [phiCycInt, Int.cast_mul, Int.cast_prod, signInt_cast, Pi.mul_apply,
      Finset.prod_apply]
  rw [h]
  have h1 := railVal_mem_lowDegree (ι := VarA d k) (.s0 false) (.s0 true)
  have h2 := prod_mem_lowDegree (R := ℝ) (ι := VarA d k) (a := 1) (univ : Finset (Fin (d - 1)))
    (fun j _ => signVal_coord_mem_lowDegree (ι := VarA d k) (.sRest j))
  have hmul := mul_mem_lowDegree h1 h2
  have hdeg : 1 + #(univ : Finset (Fin (d - 1))) * 1 = d := by
    simp only [card_univ, Fintype.card_fin, mul_one]
    omega
  rw [hdeg] at hmul
  exact hmul

/-- Single Boolean input realizing top block row `r` of `A_{2M+1}`. -/
private noncomputable def zRow1 (d t : ℕ) (r : Fin ((2 ^ t) ^ d)) : VarA d (2 ^ t) → Bool
  | .x s i rail =>
      pairOfTernary (Matrix.sylvesterHadamard ℤ t (tupleEquiv d (2 ^ t) r s) i) rail
  | .u s i rail =>
      pairOfTernary (if i = tupleEquiv d (2 ^ t) (predM d t r) s then 1 else 0) rail
  | .s0 rail => pairOfTernary 0 rail
  | .sRest _ => false

/-- Single Boolean input realizing middle block row `r` of `A_{2M+1}`. -/
private noncomputable def zRow2 (d t : ℕ) (r : Fin ((2 ^ t) ^ d)) : VarA d (2 ^ t) → Bool
  | .x s i rail =>
      pairOfTernary
        (if i = tupleEquiv d (2 ^ t) r s then (if s.val = 0 then -1 else 1) else 0) rail
  | .u s i rail =>
      pairOfTernary (Matrix.sylvesterHadamard ℤ t (tupleEquiv d (2 ^ t) r s) i) rail
  | .s0 rail => pairOfTernary (-(tensorHadamard d t r (lastIdx d t))) rail
  | .sRest _ => false

/-- Single Boolean input realizing the cyclic-break row `2M` of `A_{2M+1}`. -/
private noncomputable def zCyc (d t : ℕ) : VarA d (2 ^ t) → Bool
  | .x _ _ rail => pairOfTernary 0 rail
  | .u s i rail =>
      pairOfTernary (if i = tupleEquiv d (2 ^ t) (lastIdx d t) s then 1 else 0) rail
  | .s0 rail => pairOfTernary (-1) rail
  | .sRest _ => false

private theorem phi1Int_zRow1 (d t : ℕ) (r q : Fin ((2 ^ t) ^ d)) :
    phi1Int d t (zRow1 d t r) q = tensorHadamard d t r q := by
  simp only [phi1Int, zRow1, tensorHadamard]
  refine prod_congr rfl fun s _ => ?_
  have hH := Matrix.sylvesterHadamard_apply_eq_one_or_neg_one ℤ t
    (tupleEquiv d (2 ^ t) r s) (tupleEquiv d (2 ^ t) q s)
  exact railValInt_pairOfTernary
    (by rcases hH with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)])

private theorem phi2Int_zRow1 (d t : ℕ) (r q : Fin ((2 ^ t) ^ d)) :
    phi2Int d t (zRow1 d t r) q = if q = r then 1 else 0 := by
  simp only [phi2Int, zRow1]
  have hfac (s : Fin d) :
      railValInt
        (pairOfTernary (if tupleEquiv d (2 ^ t) (predM d t q) s =
            tupleEquiv d (2 ^ t) (predM d t r) s then 1 else 0) false)
        (pairOfTernary (if tupleEquiv d (2 ^ t) (predM d t q) s =
            tupleEquiv d (2 ^ t) (predM d t r) s then 1 else 0) true) =
      if tupleEquiv d (2 ^ t) (predM d t q) s =
          tupleEquiv d (2 ^ t) (predM d t r) s then 1 else 0 := by
    split_ifs
    · exact railValInt_pairOfTernary (Or.inl rfl)
    · exact railValInt_pairOfTernary (Or.inr (Or.inr rfl))
  simp only [hfac]
  by_cases hqr : q = r
  · subst hqr
    simp only [↓reduceIte, prod_const_one]
  · simp only [hqr, ↓reduceIte]
    obtain ⟨s, hs⟩ := exists_coord_ne_of_tupleEquiv_ne
      (show predM d t q ≠ predM d t r from fun h => hqr ((predMEquiv d t).injective h))
    exact prod_eq_zero (mem_univ s) (by simp only [hs, ↓reduceIte])

private theorem phiCycInt_zRow1 (d t : ℕ) (r : Fin ((2 ^ t) ^ d)) :
    phiCycInt d (2 ^ t) (zRow1 d t r) = 0 := by
  simp only [phiCycInt, zRow1]
  rw [railValInt_pairOfTernary (Or.inr (Or.inr rfl)), zero_mul]

private theorem phi1Int_zRow2 {d : ℕ} (hd : 1 ≤ d) (t : ℕ) (r q : Fin ((2 ^ t) ^ d)) :
    phi1Int d t (zRow2 d t r) q = if q = r then -1 else 0 := by
  simp only [phi1Int, zRow2]
  have hfac (s : Fin d) :
      railValInt
        (pairOfTernary (if tupleEquiv d (2 ^ t) q s = tupleEquiv d (2 ^ t) r s then
          (if s.val = 0 then -1 else 1) else 0) false)
        (pairOfTernary (if tupleEquiv d (2 ^ t) q s = tupleEquiv d (2 ^ t) r s then
          (if s.val = 0 then -1 else 1) else 0) true) =
      if tupleEquiv d (2 ^ t) q s = tupleEquiv d (2 ^ t) r s then
        (if s.val = 0 then -1 else 1) else 0 := by
    split_ifs
    · exact railValInt_pairOfTernary (Or.inr (Or.inl rfl))
    · exact railValInt_pairOfTernary (Or.inl rfl)
    · exact railValInt_pairOfTernary (Or.inr (Or.inr rfl))
  simp only [hfac]
  by_cases hqr : q = r
  · subst hqr
    simp only [↓reduceIte]
    rw [prod_eq_single (⟨0, hd⟩ : Fin d)]
    · simp only [↓reduceIte]
    · intro s _ hs
      have hval : s.val ≠ 0 := fun h => hs (Fin.ext h)
      simp only [hval, ↓reduceIte]
    · intro hmem
      exact absurd (mem_univ _) hmem
  · simp only [hqr, ↓reduceIte]
    obtain ⟨s, hs⟩ := exists_coord_ne_of_tupleEquiv_ne hqr
    exact prod_eq_zero (mem_univ s) (by simp only [hs, ↓reduceIte])

private theorem phi2Int_zRow2 (d t : ℕ) (r q : Fin ((2 ^ t) ^ d)) :
    phi2Int d t (zRow2 d t r) q = tensorHadamard d t r (predM d t q) := by
  simp only [phi2Int, zRow2, tensorHadamard]
  refine prod_congr rfl fun s _ => ?_
  have hH := Matrix.sylvesterHadamard_apply_eq_one_or_neg_one ℤ t
    (tupleEquiv d (2 ^ t) r s) (tupleEquiv d (2 ^ t) (predM d t q) s)
  exact railValInt_pairOfTernary
    (by rcases hH with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)])

private theorem phiCycInt_zRow2 (d t : ℕ) (r : Fin ((2 ^ t) ^ d)) :
    phiCycInt d (2 ^ t) (zRow2 d t r) = -tensorHadamard d t r (lastIdx d t) := by
  simp only [phiCycInt, zRow2, signInt, Bool.false_eq_true, ↓reduceIte, prod_const_one, mul_one]
  have hpm := tensorHadamard_mem_pm_one d t r (lastIdx d t)
  exact railValInt_pairOfTernary (by
    rcases hpm with h | h
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega))

private theorem phi1Int_zCyc {d : ℕ} (hd : 1 ≤ d) (t : ℕ) (q : Fin ((2 ^ t) ^ d)) :
    phi1Int d t (zCyc d t) q = 0 := by
  simp only [phi1Int, zCyc]
  refine prod_eq_zero (mem_univ (⟨0, hd⟩ : Fin d)) ?_
  exact railValInt_pairOfTernary (Or.inr (Or.inr rfl))

private theorem phi2Int_zCyc (d t : ℕ) (q : Fin ((2 ^ t) ^ d)) :
    phi2Int d t (zCyc d t) q = if q = zeroIdx d t then 1 else 0 := by
  simp only [phi2Int, zCyc]
  have hfac (s : Fin d) :
      railValInt
        (pairOfTernary
          (if tupleEquiv d (2 ^ t) (predM d t q) s = tupleEquiv d (2 ^ t) (lastIdx d t) s
            then 1 else 0) false)
        (pairOfTernary
          (if tupleEquiv d (2 ^ t) (predM d t q) s = tupleEquiv d (2 ^ t) (lastIdx d t) s
            then 1 else 0) true) =
      if tupleEquiv d (2 ^ t) (predM d t q) s = tupleEquiv d (2 ^ t) (lastIdx d t) s
        then 1 else 0 := by
    split_ifs
    · exact railValInt_pairOfTernary (Or.inl rfl)
    · exact railValInt_pairOfTernary (Or.inr (Or.inr rfl))
  simp only [hfac]
  by_cases hq : q = zeroIdx d t
  · subst hq
    simp only [↓reduceIte, predM_zero, prod_const_one]
  · simp only [hq, ↓reduceIte]
    have hne_pred : predM d t q ≠ lastIdx d t := fun h => hq ((predM_eq_last_iff d t q).1 h)
    have hne : tupleEquiv d (2 ^ t) (predM d t q) ≠ tupleEquiv d (2 ^ t) (lastIdx d t) :=
      fun h => hne_pred ((tupleEquiv d (2 ^ t)).injective h)
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hne
    exact prod_eq_zero (mem_univ s) (by simp only [hs, ↓reduceIte])

private theorem phiCycInt_zCyc (d t : ℕ) :
    phiCycInt d (2 ^ t) (zCyc d t) = -1 := by
  simp only [phiCycInt, zCyc, signInt, Bool.false_eq_true, ↓reduceIte, prod_const_one, mul_one]
  exact railValInt_pairOfTernary (Or.inr (Or.inl rfl))

end DualRailVars

/-! ### Section 4: Equivariant symmetry group `G_sign × G_swap` (Lemma 4.1.3) -/

section EquivariantSymmetry

/-- Free parameterization of the sign-symmetry group `G_sign` (`|G_sign| = 2^(3d - 2)`). -/
private abbrev GSign (d : ℕ) :=
  (Fin d → Bool) × (Fin (d - 1) → Bool) × (Fin (d - 1) → Bool)

/-- Character `χ(g) = ∑ s, ε_{X, s}` of `GSign d` (as a `Bool` parity). -/
private def gSignChi {d : ℕ} (g : GSign d) : Bool :=
  ∑ s : Fin d, g.1 s

private def epsX {d : ℕ} (g : GSign d) (s : Fin d) : Bool :=
  g.1 s

private def epsU {d : ℕ} (g : GSign d) (s : Fin d) : Bool :=
  if h : s.val = 0 then gSignChi g + ∑ j : Fin (d - 1), g.2.1 j
  else g.2.1 ⟨s.val - 1, by omega⟩

private def epsS0 {d : ℕ} (g : GSign d) : Bool :=
  gSignChi g + ∑ j : Fin (d - 1), g.2.2 j

private def epsSRest {d : ℕ} (g : GSign d) (j : Fin (d - 1)) : Bool :=
  g.2.2 j

private theorem sum_pi_single_bool {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    ∑ x : α, (Pi.single a true : α → Bool) x = true := by
  rw [sum_eq_single a]
  · simp only [Pi.single_eq_same]
  · intro x _ hx
    simp only [Pi.single_eq_of_ne hx]
  · intro hmem
    exact absurd (mem_univ a) hmem

private theorem sum_false_bool {α : Type*} [Fintype α] : ∑ _ : α, false = false := by
  simp only [← Bool.zero_eq_false, sum_const_zero]

private theorem gSignChi_add {d : ℕ} (g1 g2 : GSign d) :
    gSignChi (g1 + g2) = gSignChi g1 + gSignChi g2 := by
  simp only [gSignChi, Prod.fst_add, Pi.add_apply, sum_add_distrib]

private theorem sum_epsX {d : ℕ} (g : GSign d) :
    ∑ s : Fin d, epsX g s = gSignChi g := rfl

private theorem sum_epsU {d : ℕ} (hd : 1 ≤ d) (g : GSign d) :
    ∑ s : Fin d, epsU g s = gSignChi g := by
  rw [← add_sum_erase _ _ (mem_univ (⟨0, hd⟩ : Fin d))]
  have h0 : epsU g ⟨0, hd⟩ = gSignChi g + ∑ j : Fin (d - 1), g.2.1 j := by
    simp only [epsU, ↓reduceDIte]
  have hrest : ∑ s ∈ (univ : Finset (Fin d)).erase ⟨0, hd⟩, epsU g s =
      ∑ j : Fin (d - 1), g.2.1 j := by
    refine sum_bij (fun s hs => ⟨s.val - 1, by
        have hne : s ≠ ⟨0, hd⟩ := (mem_erase.1 hs).1
        have hpos : 0 < s.val := by
          have : s.val ≠ 0 := fun h => hne (Fin.ext h)
          omega
        omega⟩)
      (fun _ _ => mem_univ _)
      (fun s1 hs1 s2 hs2 heq => by
        have hne1 : s1.val ≠ 0 := fun h => (mem_erase.1 hs1).1 (Fin.ext h)
        have hne2 : s2.val ≠ 0 := fun h => (mem_erase.1 hs2).1 (Fin.ext h)
        have hv := congrArg Fin.val heq
        dsimp only at hv
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨j.val + 1, by omega⟩,
        mem_erase.2 ⟨fun h => by
          have hv := congrArg Fin.val h
          dsimp only at hv
          omega, mem_univ _⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun s hs => by
        have hne : s.val ≠ 0 := fun h => (mem_erase.1 hs).1 (Fin.ext h)
        simp only [epsU, hne, ↓reduceDIte])
  rw [h0, hrest, add_assoc, BooleanRing.add_self, add_zero]

private theorem sum_epsS {d : ℕ} (g : GSign d) :
    epsS0 g + ∑ j : Fin (d - 1), epsSRest g j = gSignChi g := by
  simp only [epsS0, epsSRest, add_assoc, BooleanRing.add_self, add_zero]

/-- Coordinatewise XOR mask induced by `g : GSign d`. -/
private def signMask {d k : ℕ} (g : GSign d) : VarA d k → Bool
  | .x s _ _ => epsX g s
  | .u s _ _ => epsU g s
  | .s0 _ => epsS0 g
  | .sRest j => epsSRest g j

private theorem signMask_add {d k : ℕ} (g1 g2 : GSign d) :
    signMask (k := k) (g1 + g2) = signMask g1 + signMask g2 := by
  funext v
  cases v with
  | x s i r => simp only [signMask, epsX, Pi.add_apply, Prod.fst_add]
  | u s i r =>
    simp only [signMask, epsU, Pi.add_apply, Prod.snd_add, Prod.fst_add, gSignChi_add,
      sum_add_distrib]
    split_ifs <;> abel
  | s0 r =>
    simp only [signMask, epsS0, Pi.add_apply, Prod.snd_add, gSignChi_add, sum_add_distrib]
    abel
  | sRest j => simp only [signMask, epsSRest, Pi.add_apply, Prod.snd_add]

/-- Block-and-slot index `(b, s) ∈ Fin 3 × Fin d` of each variable. -/
private def varSlot {d k : ℕ} (hd : 1 ≤ d) : VarA d k → Fin 3 × Fin d
  | .x s _ _ => (0, s)
  | .u s _ _ => (1, s)
  | .s0 _ => (2, ⟨0, hd⟩)
  | .sRest j => (2, ⟨j.val + 1, by omega⟩)

private def slotEps {d : ℕ} (g : GSign d) : Fin 3 × Fin d → Bool
  | (⟨0, _⟩, s) => epsX g s
  | (⟨1, _⟩, s) => epsU g s
  | (⟨2, _⟩, s) => if h : s.val = 0 then epsS0 g else epsSRest g ⟨s.val - 1, by omega⟩

private theorem signMask_eq_slotEps {d k : ℕ} (hd : 1 ≤ d) (g : GSign d) (v : VarA d k) :
    signMask g v = slotEps g (varSlot hd v) := by
  cases v with
  | x s i r => rfl
  | u s i r => rfl
  | s0 r => simp only [signMask, varSlot, slotEps, ↓reduceDIte]
  | sRest j =>
    have hne : j.val + 1 ≠ 0 := by omega
    simp only [signMask, varSlot, slotEps, hne, ↓reduceDIte, Nat.add_sub_cancel]

/-- Orthogonality of `g ↦ signVal (gSignChi g) * chi ℝ T (signMask g)` on `GSign d`. -/
private theorem expect_gSign_char {d k : ℕ} (T : Finset (VarA d k)) :
    𝔼 g : GSign d, signVal (gSignChi g) * chi ℝ T (signMask g) =
      if ∀ g : GSign d, signVal (gSignChi g) * chi ℝ T (signMask g) = 1 then 1 else 0 := by
  let ψ : GSign d → ℝ := fun g => signVal (gSignChi g) * chi ℝ T (signMask g)
  have hmul (g1 g2 : GSign d) : ψ (g1 + g2) = ψ g1 * ψ g2 := by
    simp only [ψ, gSignChi_add, signMask_add, Bool.add_eq_xor, signVal_xor, chi_add]
    ring
  have hpm (g : GSign d) : ψ g = 1 ∨ ψ g = -1 := by
    have habs : |ψ g| = 1 := by
      simp only [ψ, abs_mul, abs_signVal, abs_chi, mul_one]
    exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 habs
  split_ifs with hall
  · simp only [hall, expect_const univ_nonempty]
  · push Not at hall
    obtain ⟨h, hh⟩ := hall
    have hhneg : ψ h = -1 := by
      rcases hpm h with h1 | h1
      · exact absurd h1 hh
      · exact h1
    have hshift : 𝔼 g : GSign d, ψ g = 𝔼 g : GSign d, ψ (g + h) :=
      (Fintype.expect_equiv (Equiv.addRight h) (fun g => ψ (g + h)) ψ fun _ => rfl).symm
    have hneg : 𝔼 g : GSign d, ψ (g + h) = -(𝔼 g : GSign d, ψ g) := by
      simp only [hmul, hhneg, mul_neg_one, expect_neg_distrib]
    change 𝔼 g : GSign d, ψ g = 0
    linarith

private theorem chi_signMask_eq_prod_slot {d k : ℕ} (hd : 1 ≤ d) (T : Finset (VarA d k))
    (g : GSign d) :
    chi ℝ T (signMask g) =
      ∏ b : Fin 3, ∏ s : Fin d,
        signVal (slotEps g (b, s)) ^ #{v ∈ T | varSlot hd v = (b, s)} := by
  rw [chi_eq_prod_signVal]
  have hfib := Finset.prod_fiberwise_of_maps_to (s := T) (t := (univ : Finset (Fin 3 × Fin d)))
    (g := varSlot hd) (f := fun v => signVal (signMask g v)) (fun _ _ => mem_univ _)
  rw [← hfib, Fintype.prod_prod_type]
  refine prod_congr rfl fun b _ => prod_congr rfl fun s _ => ?_
  calc ∏ v ∈ T with varSlot hd v = (b, s), signVal (signMask g v)
      = ∏ v ∈ T with varSlot hd v = (b, s), signVal (slotEps g (b, s)) := by
        refine prod_congr rfl fun v hv => ?_
        rw [signMask_eq_slotEps hd g v, (mem_filter.1 hv).2]
    _ = signVal (slotEps g (b, s)) ^ #{v ∈ T | varSlot hd v = (b, s)} := prod_const _

/-- Surviving monomial family in block `X`. -/
private def setX {d k : ℕ} (i : Fin d → Fin k) (r : Fin d → Bool) : Finset (VarA d k) :=
  univ.image fun s : Fin d => VarA.x s (i s) (r s)

/-- Surviving monomial family in block `U`. -/
private def setU {d k : ℕ} (i : Fin d → Fin k) (r : Fin d → Bool) : Finset (VarA d k) :=
  univ.image fun s : Fin d => VarA.u s (i s) (r s)

/-- Surviving monomial family in block `S`. -/
private def setS {d k : ℕ} (r : Bool) : Finset (VarA d k) :=
  insert (VarA.s0 r) (univ.image VarA.sRest)

private theorem card_setX {d k : ℕ} (i : Fin d → Fin k) (r : Fin d → Bool) :
    #(setX i r) = d := by
  rw [setX, card_image_of_injective]
  · simp only [card_univ, Fintype.card_fin]
  · intro s1 s2 h
    exact (VarA.x.inj h).1

private theorem card_setU {d k : ℕ} (i : Fin d → Fin k) (r : Fin d → Bool) :
    #(setU i r) = d := by
  rw [setU, card_image_of_injective]
  · simp only [card_univ, Fintype.card_fin]
  · intro s1 s2 h
    exact (VarA.u.inj h).1

private theorem card_setS {d k : ℕ} (hd : 1 ≤ d) (r : Bool) :
    #(setS (d := d) (k := k) r) = d := by
  rw [setS, card_insert_of_notMem]
  · rw [card_image_of_injective]
    · simp only [card_univ, Fintype.card_fin]
      omega
    · intro j1 j2 h
      exact VarA.sRest.inj h
  · simp only [mem_image, mem_univ, true_and, not_exists]
    intro j hj
    cases hj

private theorem setX_injective {d k : ℕ} :
    Function.Injective (fun p : (Fin d → Fin k) × (Fin d → Bool) => setX p.1 p.2) := by
  rintro ⟨i1, r1⟩ ⟨i2, r2⟩ heq
  dsimp only at heq
  have hpt (s : Fin d) : i1 s = i2 s ∧ r1 s = r2 s := by
    have hmem : VarA.x s (i1 s) (r1 s) ∈ setX i2 r2 := by
      rw [← heq]
      exact mem_image.2 ⟨s, mem_univ s, rfl⟩
    obtain ⟨s', _, hs'⟩ := mem_image.1 hmem
    obtain ⟨rfl, hi, hr⟩ := VarA.x.inj hs'
    exact ⟨hi.symm, hr.symm⟩
  exact Prod.ext (funext fun s => (hpt s).1) (funext fun s => (hpt s).2)

private theorem setU_injective {d k : ℕ} :
    Function.Injective (fun p : (Fin d → Fin k) × (Fin d → Bool) => setU p.1 p.2) := by
  rintro ⟨i1, r1⟩ ⟨i2, r2⟩ heq
  dsimp only at heq
  have hpt (s : Fin d) : i1 s = i2 s ∧ r1 s = r2 s := by
    have hmem : VarA.u s (i1 s) (r1 s) ∈ setU i2 r2 := by
      rw [← heq]
      exact mem_image.2 ⟨s, mem_univ s, rfl⟩
    obtain ⟨s', _, hs'⟩ := mem_image.1 hmem
    obtain ⟨rfl, hi, hr⟩ := VarA.u.inj hs'
    exact ⟨hi.symm, hr.symm⟩
  exact Prod.ext (funext fun s => (hpt s).1) (funext fun s => (hpt s).2)

private theorem setS_false_ne_true (d k : ℕ) :
    setS (d := d) (k := k) false ≠ setS true := by
  intro heq
  have hmem : VarA.s0 (d := d) (k := k) false ∈ setS true := by
    rw [← heq]
    exact mem_insert_self _ _
  rcases mem_insert.1 hmem with h | h
  · exact Bool.false_ne_true (VarA.s0.inj h)
  · obtain ⟨j, _, hj⟩ := mem_image.1 h
    cases hj

private theorem setX_ne_setU {d k : ℕ} (hd : 1 ≤ d)
    (i1 i2 : Fin d → Fin k) (r1 r2 : Fin d → Bool) : setX i1 r1 ≠ setU i2 r2 := by
  intro heq
  have hmem : VarA.x ⟨0, hd⟩ (i1 ⟨0, hd⟩) (r1 ⟨0, hd⟩) ∈ setU i2 r2 := by
    rw [← heq]
    exact mem_image.2 ⟨⟨0, hd⟩, mem_univ _, rfl⟩
  obtain ⟨s, _, hs⟩ := mem_image.1 hmem
  cases hs

private theorem setX_ne_setS {d k : ℕ} (hd : 1 ≤ d)
    (i : Fin d → Fin k) (r : Fin d → Bool) (rs : Bool) : setX i r ≠ setS rs := by
  intro heq
  have hmem : VarA.x ⟨0, hd⟩ (i ⟨0, hd⟩) (r ⟨0, hd⟩) ∈ setS rs := by
    rw [← heq]
    exact mem_image.2 ⟨⟨0, hd⟩, mem_univ _, rfl⟩
  rcases mem_insert.1 hmem with h | h
  · cases h
  · obtain ⟨j, _, hj⟩ := mem_image.1 h
    cases hj

private theorem setU_ne_setS {d k : ℕ} (hd : 1 ≤ d)
    (i : Fin d → Fin k) (r : Fin d → Bool) (rs : Bool) : setU i r ≠ setS rs := by
  intro heq
  have hmem : VarA.u ⟨0, hd⟩ (i ⟨0, hd⟩) (r ⟨0, hd⟩) ∈ setS rs := by
    rw [← heq]
    exact mem_image.2 ⟨⟨0, hd⟩, mem_univ _, rfl⟩
  rcases mem_insert.1 hmem with h | h
  · cases h
  · obtain ⟨j, _, hj⟩ := mem_image.1 h
    cases hj

private theorem gSign_invariant_setX {d k : ℕ} (i : Fin d → Fin k) (r : Fin d → Bool)
    (g : GSign d) :
    signVal (gSignChi g) * chi ℝ (setX i r) (signMask g) = 1 := by
  rw [chi_eq_prod_signVal, setX, prod_image (fun s1 _ s2 _ h => (VarA.x.inj h).1)]
  simp only [signMask, ← signVal_sum, sum_epsX, signVal_mul_self]

private theorem gSign_invariant_setU {d k : ℕ} (hd : 1 ≤ d) (i : Fin d → Fin k)
    (r : Fin d → Bool) (g : GSign d) :
    signVal (gSignChi g) * chi ℝ (setU i r) (signMask g) = 1 := by
  rw [chi_eq_prod_signVal, setU, prod_image (fun s1 _ s2 _ h => (VarA.u.inj h).1)]
  simp only [signMask, ← signVal_sum, sum_epsU hd, signVal_mul_self]

private theorem gSign_invariant_setS {d k : ℕ} (r : Bool) (g : GSign d) :
    signVal (gSignChi g) * chi ℝ (setS (d := d) (k := k) r) (signMask g) = 1 := by
  rw [chi_eq_prod_signVal, setS, prod_insert]
  · rw [prod_image (fun j1 _ j2 _ h => VarA.sRest.inj h)]
    simp only [signMask, ← signVal_sum, ← signVal_xor, ← Bool.add_eq_xor,
      sum_epsS, BooleanRing.add_self, Bool.zero_eq_false, signVal_false]
  · simp only [mem_image, mem_univ, true_and, not_exists]
    intro j hj
    cases hj

/-- If a `GSign` element `g` has `gSignChi g = false` and flips exclusively slots `(b, 0)` and
`(b, s)`, invariance of `T` forces equal parity in those two slots. -/
private theorem parity_eq_of_two_slot_flip {d : ℕ} (hd : 1 ≤ d)
    {m : Fin 3 → Fin d → ℕ} {g : GSign d} {b : Fin 3} {s : Fin d} (hs : s ≠ ⟨0, hd⟩)
    (hinv : signVal (gSignChi g) *
      (∏ b' : Fin 3, ∏ u : Fin d, signVal (slotEps g (b', u)) ^ m b' u) = 1)
    (hchi_g : gSignChi g = false)
    (hslot : ∀ b' u, slotEps g (b', u) = decide ((b', u) = (b, ⟨0, hd⟩) ∨ (b', u) = (b, s))) :
    m b s % 2 = m b ⟨0, hd⟩ % 2 := by
  rw [hchi_g, signVal_false, one_mul] at hinv
  have hprod : (∏ b' : Fin 3, ∏ u : Fin d, signVal (slotEps g (b', u)) ^ m b' u) =
      (-1 : ℝ) ^ (m b ⟨0, hd⟩ + m b s) := by
    rw [prod_eq_single b]
    · rw [← mul_prod_erase _ _ (mem_univ (⟨0, hd⟩ : Fin d)),
        ← mul_prod_erase _ _ (mem_erase.2 ⟨hs, mem_univ s⟩)]
      have hother : ∏ u ∈ ((univ : Finset (Fin d)).erase ⟨0, hd⟩).erase s,
          signVal (slotEps g (b, u)) ^ m b u = 1 :=
        prod_eq_one fun u hu => by
          have hu1 : u ≠ s := (mem_erase.1 hu).1
          have hu0 : u ≠ ⟨0, hd⟩ := (mem_erase.1 (mem_erase.1 hu).2).1
          simp [hslot, hu0, hu1]
      rw [hother, mul_one, hslot b ⟨0, hd⟩, hslot b s]
      simp [signVal_true, pow_add]
    · intro b' _ hb'
      exact prod_eq_one fun u _ => by simp [hslot, hb']
    · exact fun h => absurd (mem_univ b) h
  rw [hprod] at hinv
  rcases Nat.even_or_odd (m b ⟨0, hd⟩ + m b s) with hev | hodd
  · have := Nat.even_iff.1 hev; omega
  · rw [hodd.neg_one_pow] at hinv; linarith

/-- For blocks `U` (`b = 1`) and `S` (`b = 2`), flipping a single tail generator `j0 = s - 1`
in the corresponding component equates slot `s` parity with slot `0` parity. -/
private theorem parity_eq_of_tail_block {d : ℕ} (hd : 1 ≤ d) {m : Fin 3 → Fin d → ℕ}
    (hchi : ∀ g : GSign d, signVal (gSignChi g) *
      (∏ b' : Fin 3, ∏ u : Fin d, signVal (slotEps g (b', u)) ^ m b' u) = 1)
    (b : Fin 3) (hb : b = 1 ∨ b = 2) (s : Fin d) :
    m b s % 2 = m b ⟨0, hd⟩ % 2 := by
  by_cases hs : s = ⟨0, hd⟩
  · subst hs; rfl
  · have hs0 : s.val ≠ 0 := fun h => hs (Fin.ext h)
    let j0 : Fin (d - 1) := ⟨s.val - 1, by omega⟩
    let g : GSign d := if b = 1 then (0, Pi.single j0 true, 0) else (0, 0, Pi.single j0 true)
    have hchi_g : gSignChi g = false := by
      rcases hb with rfl | rfl <;>
        simp only [g, gSignChi, ↓reduceIte, Fin.reduceEq, Pi.zero_apply, Bool.zero_eq_false,
          sum_false_bool]
    have hj_iff (u : Fin d) (hu0 : u.val ≠ 0) :
        (⟨u.val - 1, by omega⟩ : Fin (d - 1)) = j0 ↔ u = s := by
      constructor
      · intro h; exact Fin.ext (by have := congrArg Fin.val h; simp only [j0] at this; omega)
      · rintro rfl; rfl
    refine parity_eq_of_two_slot_flip hd hs (hchi g) hchi_g fun b' u => ?_
    by_cases hbb : b' = b
    · subst b'
      by_cases hu0 : u.val = 0
      · obtain rfl : u = ⟨0, hd⟩ := Fin.ext hu0
        rw [show decide ((b, (⟨0, hd⟩ : Fin d)) = (b, ⟨0, hd⟩) ∨ _) = true by simp]
        rcases hb with rfl | rfl
        · simp only [slotEps, epsU, ↓reduceDIte]
          rw [hchi_g]
          simp only [g, ↓reduceIte, sum_pi_single_bool, Bool.add_eq_xor, Bool.false_xor]
        · simp only [slotEps, epsS0, ↓reduceDIte]
          rw [hchi_g]
          simp only [g, Fin.reduceEq, ↓reduceIte, sum_pi_single_bool, Bool.add_eq_xor,
            Bool.false_xor]
      · have hu_ne0 : u ≠ ⟨0, hd⟩ := fun h => hu0 (congrArg Fin.val h)
        by_cases hus : u = s
        · have hj : (⟨u.val - 1, by omega⟩ : Fin (d - 1)) = j0 := (hj_iff u hu0).2 hus
          rw [show decide ((b, u) = (b, ⟨0, hd⟩) ∨ (b, u) = (b, s)) = true by simp [hus]]
          rcases hb with rfl | rfl <;>
            simp only [slotEps, epsU, epsSRest, hu0, ↓reduceDIte, g, Fin.reduceEq, ↓reduceIte, hj,
              Pi.single_eq_same]
        · have hne : Pi.single (M := fun _ : Fin (d - 1) => Bool) j0 true ⟨u.val - 1, by omega⟩ =
              false := (Pi.single_eq_of_ne (M := fun _ : Fin (d - 1) => Bool)
              (mt (hj_iff u hu0).1 hus) true).trans Bool.zero_eq_false
          rw [show decide ((b, u) = (b, ⟨0, hd⟩) ∨ (b, u) = (b, s)) = false by simp [hu_ne0, hus]]
          rcases hb with rfl | rfl <;>
            simp only [slotEps, epsU, epsSRest, hu0, ↓reduceDIte, g, Fin.reduceEq, ↓reduceIte, hne]
    · rw [show decide ((b', u) = (b, ⟨0, hd⟩) ∨ (b', u) = (b, s)) = false by simp [hbb]]
      have hb' : b' = 0 ∨ b' = 1 ∨ b' = 2 := by fin_cases b' <;> simp
      rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl | rfl
      · simp only [slotEps, epsX, g, ↓reduceIte, Pi.zero_apply, Bool.zero_eq_false]
      · exact (hbb rfl).elim
      · simp only [slotEps]; split_ifs
        · simp only [epsS0]; rw [hchi_g]
          simp only [g, ↓reduceIte, Pi.zero_apply, Bool.zero_eq_false, sum_false_bool,
            Bool.add_eq_xor, Bool.false_xor]
        · simp only [epsSRest, g, ↓reduceIte, Pi.zero_apply, Bool.zero_eq_false]
      · simp only [slotEps, epsX, g, Fin.reduceEq, ↓reduceIte, Pi.zero_apply, Bool.zero_eq_false]
      · simp only [slotEps, epsU]; split_ifs
        · rw [hchi_g]
          simp only [g, Fin.reduceEq, ↓reduceIte, Pi.zero_apply, Bool.zero_eq_false,
            sum_false_bool, Bool.add_eq_xor, Bool.false_xor]
        · simp only [g, Fin.reduceEq, ↓reduceIte, Pi.zero_apply, Bool.zero_eq_false]
      · exact (hbb rfl).elim

private theorem parity_eq_of_x_block {d : ℕ} (hd : 1 ≤ d) {m : Fin 3 → Fin d → ℕ}
    (hchi : ∀ g : GSign d,
      signVal (gSignChi g) * (∏ b' : Fin 3, ∏ u : Fin d, signVal (slotEps g (b', u)) ^ m b' u) = 1)
    (s : Fin d) : m 0 s % 2 = m 0 ⟨0, hd⟩ % 2 := by
  by_cases hs : s = ⟨0, hd⟩
  · subst hs; rfl
  · let g : GSign d := (Pi.single ⟨0, hd⟩ true + Pi.single s true, 0, 0)
    have hchi_g : gSignChi g = false := by
      simp only [g, gSignChi, Pi.add_apply, sum_add_distrib, sum_pi_single_bool]
      exact BooleanRing.add_self true
    refine parity_eq_of_two_slot_flip hd hs (hchi g) hchi_g fun b' u => ?_
    have hb' : b' = 0 ∨ b' = 1 ∨ b' = 2 := by fin_cases b' <;> simp
    rcases hb' with rfl | rfl | rfl
    · by_cases hu0 : u = ⟨0, hd⟩
      · subst hu0
        simp only [slotEps, epsX, g, Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (Ne.symm hs), add_zero, true_or, decide_true]
      · by_cases hus : u = s
        · subst hus
          simp only [slotEps, epsX, g, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hs,
            zero_add, or_true, decide_true]
        · simp only [slotEps, epsX, g, Pi.add_apply, Pi.single_eq_of_ne hu0,
            Pi.single_eq_of_ne hus, Bool.zero_eq_false, Bool.add_eq_xor, Bool.false_xor,
            Prod.mk.injEq, true_and, hu0, hus, or_self, decide_false]
    · simp only [slotEps, epsU, Prod.mk.injEq, Fin.reduceEq, false_and, or_self, decide_false]
      split_ifs
      · rw [hchi_g]
        simp only [g, Pi.zero_apply, Bool.zero_eq_false, sum_false_bool, Bool.add_eq_xor,
          Bool.false_xor]
      · simp only [g, Pi.zero_apply, Bool.zero_eq_false]
    · simp only [slotEps, Prod.mk.injEq, Fin.reduceEq, false_and, or_self, decide_false]
      split_ifs
      · simp only [epsS0]; rw [hchi_g]
        simp only [g, Pi.zero_apply, Bool.zero_eq_false, sum_false_bool, Bool.add_eq_xor,
          Bool.false_xor]
      · simp only [epsSRest, g, Pi.zero_apply, Bool.zero_eq_false]

/-- Classification of `GSign`-surviving monomials of degree at most `d`. -/
private theorem gSign_surviving_classification {d k : ℕ} (hd : 1 ≤ d)
    {T : Finset (VarA d k)} (hT : #T ≤ d)
    (hinv : ∀ g : GSign d, signVal (gSignChi g) * chi ℝ T (signMask g) = 1) :
    (∃ i r, T = setX i r) ∨ (∃ i r, T = setU i r) ∨ (∃ r, T = setS r) := by
  set m : Fin 3 → Fin d → ℕ := fun b s => #{v ∈ T | varSlot hd v = (b, s)}
  have hchi (g : GSign d) :
      signVal (gSignChi g) *
        (∏ b : Fin 3, ∏ s : Fin d, signVal (slotEps g (b, s)) ^ m b s) = 1 := by
    simpa only [chi_signMask_eq_prod_slot hd T g] using hinv g
  have hparX : ∀ s : Fin d, m 0 s % 2 = m 0 ⟨0, hd⟩ % 2 := parity_eq_of_x_block hd hchi
  have hparU : ∀ s : Fin d, m 1 s % 2 = m 1 ⟨0, hd⟩ % 2 :=
    parity_eq_of_tail_block hd hchi 1 (Or.inl rfl)
  have hparS : ∀ s : Fin d, m 2 s % 2 = m 2 ⟨0, hd⟩ % 2 :=
    parity_eq_of_tail_block hd hchi 2 (Or.inr rfl)
  have hodd_sum : (m 0 ⟨0, hd⟩ + m 1 ⟨0, hd⟩ + m 2 ⟨0, hd⟩) % 2 = 1 := by
    let g : GSign d := (Pi.single ⟨0, hd⟩ true, 0, 0)
    have hchi_g : gSignChi g = true := by simp only [g, gSignChi, sum_pi_single_bool]
    have h1 := hchi g
    rw [hchi_g, signVal_true, Fin.prod_univ_three] at h1
    have hblk (b : Fin 3) : ∏ u : Fin d, signVal (slotEps g (b, u)) ^ m b u =
        (-1 : ℝ) ^ m b ⟨0, hd⟩ := by
      rw [prod_eq_single (⟨0, hd⟩ : Fin d)]
      · fin_cases b
        · simp only [slotEps, epsX, g, Pi.single_eq_same, signVal_true]
        · simp only [slotEps, epsU, ↓reduceDIte, hchi_g, g, Pi.zero_apply, sum_const_zero,
            add_zero, signVal_true]
        · simp only [slotEps, ↓reduceDIte, epsS0, hchi_g, g, Pi.zero_apply, sum_const_zero,
            add_zero, signVal_true]
      · intro u _ hu
        have hu' : u.val ≠ 0 := fun h => hu (Fin.ext h)
        fin_cases b
        · simp only [slotEps, epsX, g, Pi.single_eq_of_ne hu, Bool.zero_eq_false,
            signVal_false, one_pow]
        · simp only [slotEps, epsU, hu', ↓reduceDIte, g, Pi.zero_apply, Bool.zero_eq_false,
            signVal_false, one_pow]
        · simp only [slotEps, hu', ↓reduceDIte, epsSRest, g, Pi.zero_apply, Bool.zero_eq_false,
            signVal_false, one_pow]
      · exact fun h => absurd (mem_univ _) h
    rw [hblk 0, hblk 1, hblk 2, ← pow_add, ← pow_add] at h1
    rcases Nat.even_or_odd (m 0 ⟨0, hd⟩ + m 1 ⟨0, hd⟩ + m 2 ⟨0, hd⟩) with hev | hodd
    · rw [hev.neg_one_pow] at h1; linarith
    · exact Nat.odd_iff.1 hodd
  have hodd_case : m 0 ⟨0, hd⟩ % 2 = 1 ∨ m 1 ⟨0, hd⟩ % 2 = 1 ∨ m 2 ⟨0, hd⟩ % 2 = 1 := by omega
  rcases hodd_case with h0 | h1 | h2
  · left
    have hex (s : Fin d) : ∃ i : Fin k, ∃ r : Bool, VarA.x s i r ∈ T := by
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < m 0 s by have := hparX s; omega)
      obtain ⟨hvT, hslot⟩ := mem_filter.1 hv
      cases v with
      | x s' i r => obtain rfl : s' = s := (Prod.mk.inj hslot).2; exact ⟨i, r, hvT⟩
      | u _ _ _ | s0 _ | sRest _ => exact absurd (Prod.mk.inj hslot).1 (by decide)
    choose i r hir using hex
    exact ⟨i, r, (Finset.eq_of_subset_of_card_le
      (fun v hv => by obtain ⟨s, _, rfl⟩ := mem_image.1 hv; exact hir s)
      (by rw [card_setX]; exact hT)).symm⟩
  · right; left
    have hex (s : Fin d) : ∃ i : Fin k, ∃ r : Bool, VarA.u s i r ∈ T := by
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < m 1 s by have := hparU s; omega)
      obtain ⟨hvT, hslot⟩ := mem_filter.1 hv
      cases v with
      | u s' i r => obtain rfl : s' = s := (Prod.mk.inj hslot).2; exact ⟨i, r, hvT⟩
      | x _ _ _ | s0 _ | sRest _ => exact absurd (Prod.mk.inj hslot).1 (by decide)
    choose i r hir using hex
    exact ⟨i, r, (Finset.eq_of_subset_of_card_le
      (fun v hv => by obtain ⟨s, _, rfl⟩ := mem_image.1 hv; exact hir s)
      (by rw [card_setU]; exact hT)).symm⟩
  · right; right
    have hpos (s : Fin d) : 0 < m 2 s := by have := hparS s; omega
    obtain ⟨r, hr⟩ : ∃ r : Bool, VarA.s0 r ∈ T := by
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (hpos ⟨0, hd⟩)
      obtain ⟨hvT, hslot⟩ := mem_filter.1 hv
      cases v with
      | s0 r => exact ⟨r, hvT⟩
      | x _ _ _ | u _ _ _ => exact absurd (Prod.mk.inj hslot).1 (by decide)
      | sRest j => have := congrArg Fin.val (Prod.mk.inj hslot).2; dsimp at this; omega
    have hrest (j : Fin (d - 1)) : VarA.sRest j ∈ T := by
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (hpos ⟨j.val + 1, by omega⟩)
      obtain ⟨hvT, hslot⟩ := mem_filter.1 hv
      cases v with
      | sRest j' =>
        obtain rfl : j' = j := Fin.ext (by
          have := congrArg Fin.val (Prod.mk.inj hslot).2; dsimp at this; omega)
        exact hvT
      | x _ _ _ | u _ _ _ => exact absurd (Prod.mk.inj hslot).1 (by decide)
      | s0 _ => have := congrArg Fin.val (Prod.mk.inj hslot).2; dsimp at this; omega
    refine ⟨r, (Finset.eq_of_subset_of_card_le (fun v hv => ?_)
      (by rw [card_setS hd]; exact hT)).symm⟩
    rcases mem_insert.1 hv with rfl | hv'
    · exact hr
    · obtain ⟨j, _, rfl⟩ := mem_image.1 hv'; exact hrest j

/-- Free parameterization of the dual-rail swap group `G_swap`. -/
private abbrev GSwap (d k : ℕ) :=
  (Fin d → Fin k → Bool) × (Fin d → Fin k → Bool) × Bool

private def swapVar {d k : ℕ} (sw : GSwap d k) : VarA d k → VarA d k
  | .x s i r => .x s i (r ^^ sw.1 s i)
  | .u s i r => .u s i (r ^^ sw.2.1 s i)
  | .s0 r => .s0 (r ^^ sw.2.2)
  | .sRest j => .sRest j

/-- Combined group action of `H = GSign d × GSwap d k` on Boolean inputs `VarA d k → Bool`. -/
private def actH {d k : ℕ} (h : GSign d × GSwap d k) (Z : VarA d k → Bool) :
    VarA d k → Bool :=
  (fun v => Z (swapVar h.2 v)) + signMask h.1

private theorem phi1Int_actH (d t : ℕ) (h : GSign d × GSwap d (2 ^ t))
    (Z : VarA d (2 ^ t) → Bool) (q : Fin ((2 ^ t) ^ d)) :
    phi1Int d t (actH h Z) q = signInt (gSignChi h.1) * phi1Int d t Z q := by
  simp only [phi1Int, actH, Pi.add_apply, Bool.add_eq_xor, swapVar, signMask]
  have hfac (s : Fin d) :
      railValInt
        (Z (.x s (tupleEquiv d (2 ^ t) q s) (false ^^ h.2.1 s (tupleEquiv d (2 ^ t) q s))) ^^
          epsX h.1 s)
        (Z (.x s (tupleEquiv d (2 ^ t) q s) (true ^^ h.2.1 s (tupleEquiv d (2 ^ t) q s))) ^^
          epsX h.1 s) =
      signInt (epsX h.1 s) *
        railValInt (Z (.x s (tupleEquiv d (2 ^ t) q s) false))
          (Z (.x s (tupleEquiv d (2 ^ t) q s) true)) := by
    rw [railValInt_xor]
    congr 1
    cases h.2.1 s (tupleEquiv d (2 ^ t) q s)
    · rfl
    · exact railValInt_comm _ _
  simp only [hfac, prod_mul_distrib, prod_signInt_eq_signInt_sum, sum_epsX]

private theorem phi2Int_actH {d : ℕ} (hd : 1 ≤ d) (t : ℕ) (h : GSign d × GSwap d (2 ^ t))
    (Z : VarA d (2 ^ t) → Bool) (q : Fin ((2 ^ t) ^ d)) :
    phi2Int d t (actH h Z) q = signInt (gSignChi h.1) * phi2Int d t Z q := by
  simp only [phi2Int, actH, Pi.add_apply, Bool.add_eq_xor, swapVar, signMask]
  have hfac (s : Fin d) :
      railValInt
        (Z (.u s (tupleEquiv d (2 ^ t) (predM d t q) s)
            (false ^^ h.2.2.1 s (tupleEquiv d (2 ^ t) (predM d t q) s))) ^^ epsU h.1 s)
        (Z (.u s (tupleEquiv d (2 ^ t) (predM d t q) s)
            (true ^^ h.2.2.1 s (tupleEquiv d (2 ^ t) (predM d t q) s))) ^^ epsU h.1 s) =
      signInt (epsU h.1 s) *
        railValInt (Z (.u s (tupleEquiv d (2 ^ t) (predM d t q) s) false))
          (Z (.u s (tupleEquiv d (2 ^ t) (predM d t q) s) true)) := by
    rw [railValInt_xor]
    congr 1
    cases h.2.2.1 s (tupleEquiv d (2 ^ t) (predM d t q) s)
    · rfl
    · exact railValInt_comm _ _
  simp only [hfac, prod_mul_distrib, prod_signInt_eq_signInt_sum, sum_epsU hd]

private theorem phiCycInt_actH (d k : ℕ) (h : GSign d × GSwap d k) (Z : VarA d k → Bool) :
    phiCycInt d k (actH h Z) = signInt (gSignChi h.1) * phiCycInt d k Z := by
  simp only [phiCycInt, actH, Pi.add_apply, Bool.add_eq_xor, swapVar, signMask]
  have hs0 :
      railValInt (Z (.s0 (false ^^ h.2.2.2)) ^^ epsS0 h.1)
        (Z (.s0 (true ^^ h.2.2.2)) ^^ epsS0 h.1) =
      signInt (epsS0 h.1) * railValInt (Z (.s0 false)) (Z (.s0 true)) := by
    rw [railValInt_xor]
    congr 1
    cases h.2.2.2
    · rfl
    · exact railValInt_comm _ _
  have hrest :
      ∏ j : Fin (d - 1), signInt (Z (.sRest j) ^^ epsSRest h.1 j) =
        signInt (∑ j : Fin (d - 1), epsSRest h.1 j) *
          ∏ j : Fin (d - 1), signInt (Z (.sRest j)) := by
    simp only [signInt_xor, prod_mul_distrib, prod_signInt_eq_signInt_sum, mul_comm]
  rw [hs0, hrest]
  have hchi : signInt (epsS0 h.1) * signInt (∑ j : Fin (d - 1), epsSRest h.1 j) =
      signInt (gSignChi h.1) := by
    rw [← signInt_xor, ← Bool.add_eq_xor, sum_epsS]
  calc signInt (epsS0 h.1) * railValInt (Z (.s0 false)) (Z (.s0 true)) *
        (signInt (∑ j : Fin (d - 1), epsSRest h.1 j) *
          ∏ j : Fin (d - 1), signInt (Z (.sRest j)))
      = (signInt (epsS0 h.1) * signInt (∑ j : Fin (d - 1), epsSRest h.1 j)) *
          (railValInt (Z (.s0 false)) (Z (.s0 true)) *
            ∏ j : Fin (d - 1), signInt (Z (.sRest j))) := by ring
    _ = signInt (gSignChi h.1) *
          (railValInt (Z (.s0 false)) (Z (.s0 true)) *
            ∏ j : Fin (d - 1), signInt (Z (.sRest j))) := by rw [hchi]

/-- Helper: expectation of a single flipped bit over `Fin k → Bool` averages the two rail signs. -/
private theorem expect_signVal_row_flip {k : ℕ} (i : Fin k) (r : Bool) (val : Bool → Bool) :
    𝔼 row : Fin k → Bool, signVal (val (r ^^ row i)) =
      (railValInt (val false) (val true) : ℝ) := by
  let τ : (Fin k → Bool) ≃ (Fin k → Bool) :=
    { toFun := fun row => Function.update row i (!row i)
      invFun := fun row => Function.update row i (!row i)
      left_inv := fun row => by
        simp only [Function.update_idem, Function.update_self, Bool.not_not,
          Function.update_eq_self]
      right_inv := fun row => by
        simp only [Function.update_idem, Function.update_self, Bool.not_not,
          Function.update_eq_self] }
  have hshift : 𝔼 row : Fin k → Bool, signVal (val (r ^^ row i)) =
      𝔼 row : Fin k → Bool, signVal (val (r ^^ (τ row) i)) :=
    (Fintype.expect_equiv τ (fun row => signVal (val (r ^^ (τ row) i)))
      (fun row => signVal (val (r ^^ row i))) fun _ => rfl).symm
  have hsum :
      𝔼 row : Fin k → Bool, (signVal (val (r ^^ row i)) + signVal (val (r ^^ (τ row) i))) =
        2 * (railValInt (val false) (val true) : ℝ) := by
    have hpt (row : Fin k → Bool) :
        signVal (val (r ^^ row i)) + signVal (val (r ^^ (τ row) i)) =
          2 * (railValInt (val false) (val true) : ℝ) := by
      simp only [τ, Equiv.coe_fn_mk, Function.update_self, railValInt_cast]
      cases r <;> cases row i <;> simp only [Bool.false_xor, Bool.true_xor, Bool.not_false,
        Bool.not_true] <;> ring
    simp only [hpt, expect_const univ_nonempty]
  rw [expect_add_distrib, ← hshift] at hsum
  linarith

private theorem expect_gSwap_setX (d t : ℕ) (q : Fin ((2 ^ t) ^ d)) (r : Fin d → Bool)
    (Z : VarA d (2 ^ t) → Bool) :
    𝔼 sw : GSwap d (2 ^ t), chi ℝ (setX (tupleEquiv d (2 ^ t) q) r) (fun v => Z (swapVar sw v)) =
      (phi1Int d t Z q : ℝ) := by
  have hchi (sw : GSwap d (2 ^ t)) :
      chi ℝ (setX (tupleEquiv d (2 ^ t) q) r) (fun v => Z (swapVar sw v)) =
        ∏ s : Fin d, signVal (Z (.x s (tupleEquiv d (2 ^ t) q s)
          (r s ^^ sw.1 s (tupleEquiv d (2 ^ t) q s)))) := by
    rw [chi_eq_prod_signVal, setX, prod_image (fun s1 _ s2 _ h => (VarA.x.inj h).1)]
    rfl
  simp only [hchi]
  have hdrop :
      𝔼 sw : GSwap d (2 ^ t),
          (∏ s : Fin d, signVal (Z (.x s (tupleEquiv d (2 ^ t) q s)
            (r s ^^ sw.1 s (tupleEquiv d (2 ^ t) q s))))) =
        𝔼 sx : Fin d → Fin (2 ^ t) → Bool,
          ∏ s : Fin d, signVal (Z (.x s (tupleEquiv d (2 ^ t) q s)
            (r s ^^ sx s (tupleEquiv d (2 ^ t) q s)))) := by
    simp only [expect_eq_sum_div_card, card_univ, Fintype.card_prod, Nat.cast_mul,
      Fintype.sum_prod_type, sum_const, nsmul_eq_mul, ← mul_sum]
    have h1 : ((Fintype.card (Fin d → Fin (2 ^ t) → Bool) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h2 : ((Fintype.card Bool : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 Fintype.card_ne_zero
    field_simp
  rw [hdrop, expect_pi_prod (fun s (row : Fin (2 ^ t) → Bool) =>
    signVal (Z (VarA.x s (tupleEquiv d (2 ^ t) q s) (r s ^^ row (tupleEquiv d (2 ^ t) q s)))))]
  simp only [phi1Int, Int.cast_prod]
  refine prod_congr rfl fun s _ => ?_
  exact expect_signVal_row_flip (tupleEquiv d (2 ^ t) q s) (r s)
    (fun b => Z (.x s (tupleEquiv d (2 ^ t) q s) b))

private theorem expect_gSwap_setU (d t : ℕ) (q : Fin ((2 ^ t) ^ d)) (r : Fin d → Bool)
    (Z : VarA d (2 ^ t) → Bool) :
    𝔼 sw : GSwap d (2 ^ t),
        chi ℝ (setU (tupleEquiv d (2 ^ t) (predM d t q)) r) (fun v => Z (swapVar sw v)) =
      (phi2Int d t Z q : ℝ) := by
  have hchi (sw : GSwap d (2 ^ t)) :
      chi ℝ (setU (tupleEquiv d (2 ^ t) (predM d t q)) r) (fun v => Z (swapVar sw v)) =
        ∏ s : Fin d, signVal (Z (.u s (tupleEquiv d (2 ^ t) (predM d t q) s)
          (r s ^^ sw.2.1 s (tupleEquiv d (2 ^ t) (predM d t q) s)))) := by
    rw [chi_eq_prod_signVal, setU, prod_image (fun s1 _ s2 _ h => (VarA.u.inj h).1)]
    rfl
  simp only [hchi]
  have hdrop :
      𝔼 sw : GSwap d (2 ^ t),
          (∏ s : Fin d, signVal (Z (.u s (tupleEquiv d (2 ^ t) (predM d t q) s)
            (r s ^^ sw.2.1 s (tupleEquiv d (2 ^ t) (predM d t q) s))))) =
        𝔼 su : Fin d → Fin (2 ^ t) → Bool,
          ∏ s : Fin d, signVal (Z (.u s (tupleEquiv d (2 ^ t) (predM d t q) s)
            (r s ^^ su s (tupleEquiv d (2 ^ t) (predM d t q) s)))) := by
    simp only [expect_eq_sum_div_card, card_univ, Fintype.card_prod, Nat.cast_mul,
      Fintype.sum_prod_type, sum_const, nsmul_eq_mul, ← mul_sum]
    have h1 : ((Fintype.card (Fin d → Fin (2 ^ t) → Bool) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h2 : ((Fintype.card Bool : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 Fintype.card_ne_zero
    field_simp
  rw [hdrop, expect_pi_prod (fun s (row : Fin (2 ^ t) → Bool) =>
    signVal (Z (VarA.u s (tupleEquiv d (2 ^ t) (predM d t q) s)
      (r s ^^ row (tupleEquiv d (2 ^ t) (predM d t q) s)))))]
  simp only [phi2Int, Int.cast_prod]
  refine prod_congr rfl fun s _ => ?_
  exact expect_signVal_row_flip (tupleEquiv d (2 ^ t) (predM d t q) s) (r s)
    (fun b => Z (.u s (tupleEquiv d (2 ^ t) (predM d t q) s) b))

private theorem expect_gSwap_setS (d k : ℕ) (r : Bool) (Z : VarA d k → Bool) :
    𝔼 sw : GSwap d k, chi ℝ (setS r) (fun v => Z (swapVar sw v)) =
      (phiCycInt d k Z : ℝ) := by
  have hchi (sw : GSwap d k) :
      chi ℝ (setS r) (fun v => Z (swapVar sw v)) =
        signVal (Z (.s0 (r ^^ sw.2.2))) * ∏ j : Fin (d - 1), signVal (Z (.sRest j)) := by
    rw [chi_eq_prod_signVal, setS, prod_insert]
    · rw [prod_image (fun j1 _ j2 _ h => VarA.sRest.inj h)]
      rfl
    · simp only [mem_image, mem_univ, true_and, not_exists]
      intro j hj
      cases hj
  simp only [hchi, ← expect_mul]
  have hdrop :
      𝔼 sw : GSwap d k, signVal (Z (.s0 (r ^^ sw.2.2))) =
        𝔼 ss : Bool, signVal (Z (.s0 (r ^^ ss))) := by
    simp only [expect_eq_sum_div_card, card_univ, Fintype.card_prod, Nat.cast_mul,
      Fintype.sum_prod_type, sum_const, nsmul_eq_mul]
    have h1 : ((Fintype.card (Fin d → Fin k → Bool) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 Fintype.card_ne_zero
    field_simp
  rw [hdrop]
  have hbool : 𝔼 ss : Bool, signVal (Z (.s0 (r ^^ ss))) =
      (railValInt (Z (.s0 false)) (Z (.s0 true)) : ℝ) := by
    rw [expect_eq_sum_div_card, Fintype.sum_bool]
    simp only [card_univ, Fintype.card_bool, Nat.cast_ofNat, railValInt_cast]
    cases r
    · simp only [Bool.false_xor]
      ring
    · simp only [Bool.true_xor, Bool.not_false, Bool.not_true]
  rw [hbool]
  simp only [phiCycInt, Int.cast_mul, Int.cast_prod, signInt_cast]

private theorem expect_prod_mul {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (g : β → ℝ) :
    (𝔼 p : α × β, f p.1 * g p.2) = (𝔼 a : α, f a) * (𝔼 b : β, g b) := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, expect_eq_sum_div_card,
    card_univ, card_univ, card_univ, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type, ← sum_mul_sum, div_mul_div_comm]

private theorem expect_actH_eq_sum_fourier {d t : ℕ}
    (q : (VarA d (2 ^ t) → Bool) → ℝ) (Z : VarA d (2 ^ t) → Bool) :
    (𝔼 h : GSign d × GSwap d (2 ^ t), signVal (gSignChi h.1) * q (actH h Z)) =
      ∑ T : Finset (VarA d (2 ^ t)),
        fourierCoeff q T *
          ((𝔼 g : GSign d, signVal (gSignChi g) * chi ℝ T (signMask g)) *
           (𝔼 sw : GSwap d (2 ^ t), chi ℝ T (fun v => Z (swapVar sw v)))) := by
  have hq (h : GSign d × GSwap d (2 ^ t)) :
      signVal (gSignChi h.1) * q (actH h Z) =
        ∑ T : Finset (VarA d (2 ^ t)),
          fourierCoeff q T *
            ((signVal (gSignChi h.1) * chi ℝ T (signMask h.1)) *
              chi ℝ T (fun v => Z (swapVar h.2 v))) := by
    rw [← sum_fourierCoeff_mul_chi q (actH h Z), mul_sum]
    exact sum_congr rfl fun T _ => by simp only [actH, chi_add]; ring
  simp only [hq]; rw [expect_sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← mul_expect, expect_prod_mul (fun g => signVal (gSignChi g) * chi ℝ T (signMask g))
    (fun sw => chi ℝ T (fun v => Z (swapVar sw v)))]

/-- **Lemma 4.1.3 (Exact equivariant projection)**: the `H`-equivariant projection of any real
degree-`d` polynomial `q` is an exact linear combination of `(Φ^{(1)}, Φ^{(2)}, Φ_cyc)` whose
`Φ_cyc`-coefficient is `q̂(setS false) + q̂(setS true)`. -/
private theorem equivariant_projection_eq {d t : ℕ} (hd : 1 ≤ d)
    (q : (VarA d (2 ^ t) → Bool) → ℝ)
    (hdeg : ∀ S : Finset (VarA d (2 ^ t)), d < #S → fourierCoeff q S = 0)
    (Z : VarA d (2 ^ t) → Bool) :
    (𝔼 h : GSign d × GSwap d (2 ^ t), signVal (gSignChi h.1) * q (actH h Z)) =
      (∑ a : Fin ((2 ^ t) ^ d),
        (∑ r : Fin d → Bool, fourierCoeff q (setX (tupleEquiv d (2 ^ t) a) r)) *
          (phi1Int d t Z a : ℝ)) +
      (∑ a : Fin ((2 ^ t) ^ d),
        (∑ r : Fin d → Bool, fourierCoeff q (setU (tupleEquiv d (2 ^ t) (predM d t a)) r)) *
          (phi2Int d t Z a : ℝ)) +
      (fourierCoeff q (setS false) + fourierCoeff q (setS true)) *
        (phiCycInt d (2 ^ t) Z : ℝ) := by
  rw [expect_actH_eq_sum_fourier]
  let fX : Fin ((2 ^ t) ^ d) × (Fin d → Bool) → Finset (VarA d (2 ^ t)) :=
    fun p => setX (tupleEquiv d (2 ^ t) p.1) p.2
  let fU : Fin ((2 ^ t) ^ d) × (Fin d → Bool) → Finset (VarA d (2 ^ t)) :=
    fun p => setU (tupleEquiv d (2 ^ t) (predM d t p.1)) p.2
  let famX : Finset (Finset (VarA d (2 ^ t))) := univ.image fX
  let famU : Finset (Finset (VarA d (2 ^ t))) := univ.image fU
  let famS : Finset (Finset (VarA d (2 ^ t))) := {setS false, setS true}
  have hfX_inj : Function.Injective fX := by
    rintro ⟨a1, r1⟩ ⟨a2, r2⟩ heq
    have h1 := setX_injective (a₁ := (tupleEquiv d (2 ^ t) a1, r1))
      (a₂ := (tupleEquiv d (2 ^ t) a2, r2)) heq
    exact Prod.ext ((tupleEquiv d (2 ^ t)).injective (Prod.mk.inj h1).1) (Prod.mk.inj h1).2
  have hfU_inj : Function.Injective fU := by
    rintro ⟨a1, r1⟩ ⟨a2, r2⟩ heq
    have h1 := setU_injective (a₁ := (tupleEquiv d (2 ^ t) (predM d t a1), r1))
      (a₂ := (tupleEquiv d (2 ^ t) (predM d t a2), r2)) heq
    exact Prod.ext ((predMEquiv d t).injective ((tupleEquiv d (2 ^ t)).injective
      (Prod.mk.inj h1).1)) (Prod.mk.inj h1).2
  have hdisj_XU : Disjoint famX famU := Finset.disjoint_left.2 fun T hTX hTU => by
    obtain ⟨_, _, rfl⟩ := mem_image.1 hTX; obtain ⟨_, _, h2⟩ := mem_image.1 hTU
    exact setX_ne_setU hd _ _ _ _ h2.symm
  have hdisj_XUS : Disjoint (famX ∪ famU) famS := Finset.disjoint_left.2 fun T hT hTS => by
    have hS : T = setS false ∨ T = setS true := by simpa [famS] using hTS
    rcases hS with rfl | rfl <;> rcases mem_union.1 hT with hT | hT <;>
      obtain ⟨_, _, hp⟩ := mem_image.1 hT
    · exact setX_ne_setS hd _ _ _ hp
    · exact setU_ne_setS hd _ _ _ hp
    · exact setX_ne_setS hd _ _ _ hp
    · exact setU_ne_setS hd _ _ _ hp
  have hsub : ∑ T : Finset (VarA d (2 ^ t)),
      fourierCoeff q T * ((𝔼 g : GSign d, signVal (gSignChi g) * chi ℝ T (signMask g)) *
        (𝔼 sw : GSwap d (2 ^ t), chi ℝ T (fun v => Z (swapVar sw v)))) =
      ∑ T ∈ (famX ∪ famU) ∪ famS,
      fourierCoeff q T * ((𝔼 g : GSign d, signVal (gSignChi g) * chi ℝ T (signMask g)) *
        (𝔼 sw : GSwap d (2 ^ t), chi ℝ T (fun v => Z (swapVar sw v)))) := by
    symm
    refine sum_subset (subset_univ _) fun T _ hTnot => ?_
    by_cases hTd : d < #T
    · rw [hdeg T hTd, zero_mul]
    · rw [expect_gSign_char]
      split_ifs with hinv
      · exfalso; apply hTnot
        rcases gSign_surviving_classification hd (not_lt.1 hTd) hinv with
          ⟨i, r, rfl⟩ | ⟨i, r, rfl⟩ | ⟨r, rfl⟩
        · exact mem_union_left _ (mem_union_left _ (mem_image.2
            ⟨((tupleEquiv d (2 ^ t)).symm i, r), mem_univ _, by simp [fX]⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_image.2
            ⟨(succM d t ((tupleEquiv d (2 ^ t)).symm i), r), mem_univ _,
              by simp [fU, predM_succM]⟩))
        · exact mem_union_right _ (by cases r <;> simp [famS])
      · simp only [zero_mul, mul_zero]
  rw [hsub, sum_union hdisj_XUS, sum_union hdisj_XU]
  congr 1
  · congr 1
    · rw [sum_image (fun _ _ _ _ h => hfX_inj h), Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_mul]; refine sum_congr rfl fun r _ => ?_
      rw [expect_gSign_char]
      simp only [fX, gSign_invariant_setX, forall_const, ↓reduceIte, one_mul, expect_gSwap_setX]
    · rw [sum_image (fun _ _ _ _ h => hfU_inj h), Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_mul]; refine sum_congr rfl fun r _ => ?_
      rw [expect_gSign_char]
      simp only [fU, gSign_invariant_setU hd, forall_const, ↓reduceIte, one_mul, expect_gSwap_setU]
  · rw [sum_pair (setS_false_ne_true d (2 ^ t))]
    simp only [gSign_invariant_setS, expect_const univ_nonempty, one_mul, expect_gSwap_setS]
    ring

end EquivariantSymmetry

/-! ### Section 5: Proof on `VarA d (2 ^ t)` and transport to `Fin (4 * d * k + d + 1)` -/

section CoreProof

private noncomputable def dualRailTarget (d t : ℕ) (b1 b2 : Fin ((2 ^ t) ^ d) → ℤ) (b0 : ℤ)
    (Z : VarA d (2 ^ t) → Bool) : ℤ :=
  let sol := solveDualRail d t b1 b2 b0
  (∑ q : Fin ((2 ^ t) ^ d), sol.1 q * phi1Int d t Z q) +
  (∑ q : Fin ((2 ^ t) ^ d), sol.2.1 q * phi2Int d t Z q) +
  sol.2.2 * phiCycInt d (2 ^ t) Z

private theorem isPTF_dualRailTarget {d t : ℕ} (hd : 1 ≤ d)
    (b1 b2 : Fin ((2 ^ t) ^ d) → ℤ) (b0 : ℤ) :
    IsPTF d (fun Z : VarA d (2 ^ t) → Bool => decide (dualRailTarget d t b1 b2 b0 Z < 0)) := by
  let sol := solveDualRail d t b1 b2 b0
  let P : (VarA d (2 ^ t) → Bool) → ℝ := fun Z => (dualRailTarget d t b1 b2 b0 Z : ℝ) + 1 / 2
  have hdeg : P ∈ lowDegree ℝ (VarA d (2 ^ t)) d := by
    have hP_eq : P =
        (∑ q : Fin ((2 ^ t) ^ d), (sol.1 q : ℝ) • fun Z => (phi1Int d t Z q : ℝ)) +
        (∑ q : Fin ((2 ^ t) ^ d), (sol.2.1 q : ℝ) • fun Z => (phi2Int d t Z q : ℝ)) +
        (sol.2.2 : ℝ) • (fun Z => (phiCycInt d (2 ^ t) Z : ℝ)) +
        (fun _ => (1 / 2 : ℝ)) := by
      funext Z
      simp only [P, dualRailTarget, sol, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      push_cast; rfl
    rw [hP_eq]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (phi1_mem_lowDegree d t q))
          (Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (phi2_mem_lowDegree d t q)))
        (Submodule.smul_mem _ _ (phiCyc_mem_lowDegree hd (2 ^ t))))
      (const_mem_lowDegree d (1 / 2 : ℝ))
  have hne : ∀ Z, P Z ≠ 0 := fun Z h => by
    have h2 : (2 * dualRailTarget d t b1 b2 b0 Z + 1 : ℤ) = 0 :=
      Int.cast_injective (α := ℝ) (by push_cast; simp only [P] at h; linarith)
    omega
  have heq : (fun Z => decide (dualRailTarget d t b1 b2 b0 Z < 0)) = fun Z => decide (P Z < 0) := by
    funext Z; simp only [P, decide_eq_decide]
    constructor
    · intro h
      have hle : (dualRailTarget d t b1 b2 b0 Z : ℝ) ≤ -1 := by
        exact_mod_cast (by omega : dualRailTarget d t b1 b2 b0 Z ≤ -1)
      linarith
    · intro h; by_contra hge
      have hnn : (0 : ℝ) ≤ (dualRailTarget d t b1 b2 b0 Z : ℝ) := by exact_mod_cast (not_lt.1 hge)
      linarith
  simpa only [← heq] using isPTF_decide_lt_zero hdeg hne

private theorem dualRailTarget_eval_rows {d t : ℕ} (hd : 1 ≤ d)
    (b1 b2 : Fin ((2 ^ t) ^ d) → ℤ) (b0 : ℤ) :
    (∀ h Z, dualRailTarget d t b1 b2 b0 (actH h Z) =
        signInt (gSignChi h.1) * dualRailTarget d t b1 b2 b0 Z) ∧
    (∀ r, dualRailTarget d t b1 b2 b0 (zRow1 d t r) = b1 r) ∧
    (∀ r, dualRailTarget d t b1 b2 b0 (zRow2 d t r) = b2 r) ∧
    dualRailTarget d t b1 b2 b0 (zCyc d t) = b0 := by
  refine ⟨fun h Z => ?_, fun r => ?_, fun r => ?_, ?_⟩
  · simp only [dualRailTarget, phi1Int_actH, phi2Int_actH hd, phiCycInt_actH, mul_add, mul_sum]
    congr 1; · congr 1 <;> exact sum_congr rfl fun _ _ => by ring
    · ring
  · have hrow := congrFun (solveDualRail_eq_row1 d t b1 b2 b0) r
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hrow
    simp only [dualRailTarget, phi1Int_zRow1, phi2Int_zRow1, phiCycInt_zRow1, mul_zero, add_zero,
      mul_ite, mul_one, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [← hrow]; congr 1; exact sum_congr rfl fun _ _ => mul_comm _ _
  · have hrow := solveDualRail_eq_row2 d t b1 b2 b0 r
    simp only [dualRailTarget, phi1Int_zRow2 hd, phi2Int_zRow2, phiCycInt_zRow2,
      mul_ite, mul_neg_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    have hsum : ∑ q : Fin ((2 ^ t) ^ d),
        (solveDualRail d t b1 b2 b0).2.1 q * tensorHadamard d t r (predM d t q) =
        ∑ q : Fin ((2 ^ t) ^ d),
        tensorHadamard d t r (predM d t q) * (solveDualRail d t b1 b2 b0).2.1 q :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [hsum]; linarith
  · have hrow := solveDualRail_eq_row0 d t b1 b2 b0
    simp only [dualRailTarget, phi1Int_zCyc hd, phi2Int_zCyc, phiCycInt_zCyc,
      mul_zero, sum_const_zero, zero_add, mul_ite, mul_one, sum_ite_eq', mem_univ, ↓reduceIte]
    linarith

private theorem exists_varA_ptf_unitMargin_ge {d t : ℕ} (hd : 1 ≤ d) :
    ∃ f : (VarA d (2 ^ t) → Bool) → Bool,
      IsPTF d f ∧
      ∀ q : (VarA d (2 ^ t) → Bool) → ℝ,
        IsUnitMarginPTF d f q →
        ∃ S : Finset (VarA d (2 ^ t)),
          #S = d ∧ ((((2 ^ t) ^ d) ^ ((2 ^ t) ^ d) : ℕ) : ℝ) ≤ |fourierCoeff q S| := by
  let b1 : Fin ((2 ^ t) ^ d) → ℤ := fun r => if 0 ≤ c1 d t r then 1 else -1
  let b2 : Fin ((2 ^ t) ^ d) → ℤ := fun r => if 0 ≤ c2 d t r then 1 else -1
  let b0 : ℤ := if 0 ≤ cCyc d t then 1 else -1
  have hpm (z : ℤ) : (if 0 ≤ z then (1 : ℤ) else -1) = 1 ∨ (if 0 ≤ z then (1 : ℤ) else -1) = -1 :=
    by split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  let pStarInt := dualRailTarget d t b1 b2 b0
  let f : (VarA d (2 ^ t) → Bool) → Bool := fun Z => decide (pStarInt Z < 0)
  obtain ⟨hpStar_actH, hpStar_row1, hpStar_row2, hpStar_cyc⟩ :=
    dualRailTarget_eval_rows hd b1 b2 b0
  refine ⟨f, isPTF_dualRailTarget hd b1 b2 b0, fun q hq => ?_⟩
  let qTilde : (VarA d (2 ^ t) → Bool) → ℝ :=
    fun Z => 𝔼 h : GSign d × GSwap d (2 ^ t), signVal (gSignChi h.1) * q (actH h Z)
  let w1 : Fin ((2 ^ t) ^ d) → ℝ := fun a =>
    ∑ r : Fin d → Bool, fourierCoeff q (setX (tupleEquiv d (2 ^ t) a) r)
  let w2 : Fin ((2 ^ t) ^ d) → ℝ := fun a =>
    ∑ r : Fin d → Bool, fourierCoeff q (setU (tupleEquiv d (2 ^ t) (predM d t a)) r)
  let w0 : ℝ := fourierCoeff q (setS false) + fourierCoeff q (setS true)
  have hproj (Z : VarA d (2 ^ t) → Bool) :
      qTilde Z = (∑ a : Fin ((2 ^ t) ^ d), w1 a * (phi1Int d t Z a : ℝ)) +
        (∑ a : Fin ((2 ^ t) ^ d), w2 a * (phi2Int d t Z a : ℝ)) +
        w0 * (phiCycInt d (2 ^ t) Z : ℝ) := equivariant_projection_eq hd q hq.1 Z
  have hmargin {Z : VarA d (2 ^ t) → Bool} {b : ℤ} (hb : b = 1 ∨ b = -1) (hZ : pStarInt Z = b) :
      1 ≤ (b : ℝ) * qTilde Z := by
    simp only [qTilde, mul_expect]
    refine (expect_const univ_nonempty (1 : ℝ)).symm.le.trans (expect_le_expect fun h _ => ?_)
    have hsign : signVal (f (actH h Z)) = signVal (gSignChi h.1) * (b : ℝ) := by
      have hp : pStarInt (actH h Z) = signInt (gSignChi h.1) * b := by
        dsimp only [pStarInt] at hZ ⊢; rw [hpStar_actH, hZ]
      simp only [f, hp]
      cases gSignChi h.1 <;> rcases hb with rfl | rfl <;>
        norm_num [signInt, signVal_false, signVal_true]
    have h1 := hq.2 (actH h Z); rw [hsign] at h1; linarith
  have hqRow1 (r : Fin ((2 ^ t) ^ d)) :
      qTilde (zRow1 d t r) =
        (∑ a : Fin ((2 ^ t) ^ d), (tensorHadamard d t r a : ℝ) * w1 a) + w2 r := by
    rw [hproj (zRow1 d t r)]
    simp only [phi1Int_zRow1, phi2Int_zRow1, phiCycInt_zRow1, Int.cast_zero, mul_zero, add_zero,
      Int.cast_ite, Int.cast_one, mul_ite, mul_one, sum_ite_eq', mem_univ, ↓reduceIte]
    congr 1; exact sum_congr rfl fun _ _ => mul_comm _ _
  have hqRow2 (r : Fin ((2 ^ t) ^ d)) :
      qTilde (zRow2 d t r) =
        -w1 r + (∑ a : Fin ((2 ^ t) ^ d), (tensorHadamard d t r (predM d t a) : ℝ) * w2 a) -
          (tensorHadamard d t r (lastIdx d t) : ℝ) * w0 := by
    rw [hproj (zRow2 d t r)]
    simp only [phi1Int_zRow2 hd, phi2Int_zRow2, phiCycInt_zRow2, Int.cast_ite, Int.cast_neg,
      Int.cast_one, Int.cast_zero, mul_ite, mul_neg_one, mul_zero, sum_ite_eq', mem_univ,
      ↓reduceIte]
    rw [show (∑ a : Fin ((2 ^ t) ^ d), w2 a * (tensorHadamard d t r (predM d t a) : ℝ)) =
      ∑ a : Fin ((2 ^ t) ^ d), (tensorHadamard d t r (predM d t a) : ℝ) * w2 a from
      sum_congr rfl fun _ _ => mul_comm _ _]
    ring
  have hqCyc : qTilde (zCyc d t) = w2 (zeroIdx d t) - w0 := by
    rw [hproj (zCyc d t)]
    simp only [phi1Int_zCyc hd, phi2Int_zCyc, phiCycInt_zCyc, Int.cast_zero, mul_zero,
      sum_const_zero, zero_add, Int.cast_ite, Int.cast_one, Int.cast_neg, mul_ite, mul_one,
      sum_ite_eq', mem_univ, ↓reduceIte]
    ring
  have hterm_le {Z : VarA d (2 ^ t) → Bool} {c : ℤ}
      (hZ : pStarInt Z = if 0 ≤ c then 1 else -1) : |(c : ℝ)| ≤ (c : ℝ) * qTilde Z := by
    conv_rhs => rw [int_cast_eq_abs_mul_sign_ite c, mul_assoc]
    exact le_mul_of_one_le_right (abs_nonneg _) (hmargin (hpm c) hZ)
  have hl1 : 2 * ((((2 ^ t) ^ d) ^ ((2 ^ t) ^ d) : ℕ) : ℝ) ≤
      (∑ r : Fin ((2 ^ t) ^ d), |(c1 d t r : ℝ)|) +
      (∑ r : Fin ((2 ^ t) ^ d), |(c2 d t r : ℝ)|) + |(cCyc d t : ℝ)| := by
    have hR : (2 * ((((2 ^ t) ^ d) ^ ((2 ^ t) ^ d) : ℕ) : ℤ) : ℝ) ≤
        ((∑ q : Fin ((2 ^ t) ^ d), |c1 d t q|) +
         (∑ r : Fin ((2 ^ t) ^ d), |c2 d t r|) + |cCyc d t| : ℤ) := by
      exact_mod_cast cGamma_l1_lower_bound d t
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_sum,
      Int.cast_abs] using hR
  have hw0_ge : 2 * ((((2 ^ t) ^ d) ^ ((2 ^ t) ^ d) : ℕ) : ℝ) ≤ w0 := by
    have hcomb : (∑ r : Fin ((2 ^ t) ^ d), (c1 d t r : ℝ) * qTilde (zRow1 d t r)) +
        (∑ r : Fin ((2 ^ t) ^ d), (c2 d t r : ℝ) * qTilde (zRow2 d t r)) +
        (cCyc d t : ℝ) * qTilde (zCyc d t) = w0 := by
      simp only [hqRow1, hqRow2, hqCyc]; exact cGamma_dual_identity d t w1 w2 w0
    have hs1 := sum_le_sum fun r (_ : r ∈ univ) => hterm_le (hpStar_row1 r)
    have hs2 := sum_le_sum fun r (_ : r ∈ univ) => hterm_le (hpStar_row2 r)
    have hs0 := hterm_le hpStar_cyc
    linarith
  have h1 := le_abs_self (fourierCoeff q (setS false))
  have h2 := le_abs_self (fourierCoeff q (setS true))
  by_cases hleft : ((((2 ^ t) ^ d) ^ ((2 ^ t) ^ d) : ℕ) : ℝ) ≤ |fourierCoeff q (setS false)|
  · exact ⟨setS false, card_setS hd false, hleft⟩
  · exact ⟨setS true, card_setS hd true, by dsimp only [w0] at hw0_ge; linarith⟩

end CoreProof

public section

/-- **Theorem 1A (Dual-rail degree-`d` PTF unit-margin weight lower bound)**: for every `d ≥ 1`
and `t : ℕ` (`k = 2^t`, `M = k^d`), there exists an explicit degree-`d` polynomial threshold
function `f` on `4 * d * k + d + 1` Boolean variables such that every real unit-margin degree-`d`
PTF representation `q` of `f` has a degree-`d` Fourier coefficient of magnitude at least `M^M`.
Along this sequence `n = 4dk + d + 1`, this yields `log₂ W ≥ (d / (4 d)^d) n^d log₂ n - O_d(n^d)`,
closing the `log n` gap between Podolskii (2009) and Muroga's determinant bound
[Muroga1971] [ODonnell2014] [Hastad1994]. -/
theorem exists_ptf_unitMargin_ge_pow_self {d t : ℕ} (hd : 1 ≤ d) :
    let k := 2 ^ t
    let M := k ^ d
    ∃ f : (Fin (4 * d * k + d + 1) → Bool) → Bool,
      IsPTF d f ∧
      ∀ q : (Fin (4 * d * k + d + 1) → Bool) → ℝ,
        IsUnitMarginPTF d f q →
        ∃ S : Finset (Fin (4 * d * k + d + 1)),
          #S = d ∧ ((M ^ M : ℕ) : ℝ) ≤ |fourierCoeff q S| := by
  let k := 2 ^ t
  let e : VarA d k ≃ Fin (4 * d * k + d + 1) := Fintype.equivFinOfCardEq (card_varA hd k)
  obtain ⟨fA, hfA, hLB⟩ := exists_varA_ptf_unitMargin_ge (t := t) hd
  refine ⟨fun y => fA fun v => y (e v), hfA.comp_equiv e, fun q hq => ?_⟩
  obtain ⟨S, hSd, hge⟩ := hLB (fun x => q fun j => x (e.symm j)) (hq.comp_equiv_symm e)
  refine ⟨S.map e.toEmbedding, by simpa only [card_map] using hSd, ?_⟩
  rwa [fourierCoeff_comp_arrowCongr e q S] at hge

/-- **Theorem 1A (Combined dual-rail integer weight lower bounds in both bases)**: for every
`d ≥ 1` and `t : ℕ` (`k = 2^t`, `M = k^d`), there exists an explicit degree-`d` polynomial
threshold function `f` on `4 * d * k + d + 1` Boolean variables simultaneously satisfying:
1. every real unit-margin degree-`d` representation `q` has a degree-`d` Fourier coefficient
   `|q̂(S)| ≥ M^M`;
2. every `{-1, +1}ⁿ`-basis integer degree-`d` representation has weight `W ≥ M^M`;
3. every `{0, 1}ⁿ`-basis integer degree-`d` representation `(a, θ)` has a degree-`d` monomial
   coefficient `|a S| ≥ 2^(d - 1) * M^M` and weight `W ≥ 2^(d - 1) * M^M`.
This closes the `log n` exponent gap between Podolskii (2009) and Muroga's determinant bound
[Muroga1971] [ODonnell2014] [Hastad1994]. -/
theorem exists_ptf_dualRail_intWeight_ge {d t : ℕ} (hd : 1 ≤ d) :
    let k := 2 ^ t
    let M := k ^ d
    ∃ f : (Fin (4 * d * k + d + 1) → Bool) → Bool,
      IsPTF d f ∧
      (∀ q : (Fin (4 * d * k + d + 1) → Bool) → ℝ,
        IsUnitMarginPTF d f q →
        ∃ S : Finset (Fin (4 * d * k + d + 1)),
          #S = d ∧ ((M ^ M : ℕ) : ℝ) ≤ |fourierCoeff q S|) ∧
      (∀ W : ℕ, HasIntPTFWeight d W f → M ^ M ≤ W) ∧
      (∀ (a : Finset (Fin (4 * d * k + d + 1)) → ℤ) (θ : ℤ),
        IsBitPTFRep d f a θ →
        ∃ S : Finset (Fin (4 * d * k + d + 1)),
          #S = d ∧ ((2 ^ (d - 1) * M ^ M : ℕ) : ℝ) ≤ |(a S : ℝ)|) ∧
      (∀ W : ℕ, HasBitPTFWeight d W f → 2 ^ (d - 1) * M ^ M ≤ W) := by
  let k := 2 ^ t
  let M := k ^ d
  obtain ⟨f, hfPTF, hUM⟩ := exists_ptf_unitMargin_ge_pow_self (t := t) hd
  have hBit :
      ∀ (a : Finset (Fin (4 * d * k + d + 1)) → ℤ) (θ : ℤ),
        IsBitPTFRep d f a θ →
        ∃ S : Finset (Fin (4 * d * k + d + 1)),
          #S = d ∧ ((2 ^ (d - 1) * M ^ M : ℕ) : ℝ) ≤ |(a S : ℝ)| := by
    intro a θ hrep
    obtain ⟨S, hSd, hge⟩ := hrep.exists_top_coeff_ge_of_unitMargin hd hUM
    refine ⟨S, hSd, ?_⟩
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact hge
  refine ⟨f, hfPTF, hUM, ?_, hBit, ?_⟩
  · intro W hW
    obtain ⟨q, hq, hbound⟩ := hW.exists_isUnitMarginPTF
    obtain ⟨S, _, hge⟩ := hUM q hq
    exact Nat.cast_le.1 (hge.trans (hbound S))
  · intro W ⟨a, θ, hrep, hbound⟩
    obtain ⟨S, _, hge⟩ := hBit a θ hrep
    have hle : |(a S : ℝ)| ≤ (W : ℝ) := by exact_mod_cast hbound S
    exact Nat.cast_le.1 (hge.trans hle)

end

end Cslib.BitString
