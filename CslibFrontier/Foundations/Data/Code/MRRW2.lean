/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.Data.Code.MRRW
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Filter.Defs
import CslibFrontier.Foundations.Algebra.Polynomial.BinomialBasis
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# The second McEliece–Rodemich–Rumsey–Welch (MRRW2) bound

This file develops the Johnson-scheme Hahn polynomial linear programming machinery for
constant-weight binary codes [Delsarte1973] [McElieceRodemichRumseyWelch1977] and proves the
second McEliece–Rodemich–Rumsey–Welch (`MRRW2`) asymptotic rate upper bound `Cslib.Code.mrrw2Rate`
together with its strict separation `Cslib.Code.mrrw2Rate_lt_mrrw1Rate` below the first MRRW bound
`Cslib.Code.mrrw1Rate` for small positive relative distances.

## References

* [R. J. McEliece, E. R. Rodemich, H. Rumsey Jr., L. R. Welch, *New Upper Bounds on the Rate of a
  Code via the Delsarte--MacWilliams Inequalities*][McElieceRodemichRumseyWelch1977]
* [P. Delsarte, *An Algebraic Approach to the Association Schemes of Coding Theory*][Delsarte1973]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
-/

public section

namespace Cslib.Code

open Finset Polynomial

/-! ### Constant-weight sphere averaging -/

section ConstantWeightReduction

variable {ι : Type*} [Fintype ι]

/-- **Sphere averaging for binary codes**: for any `w ≤ |ι|`, there exists a translate `v` whose
weight-`w` Hamming sphere captures at least `|C| · C(|ι|, w) / 2 ^ |ι|` codewords of `C`. -/
theorem exists_card_mul_choose_le_pow_mul_filter_hammingDist_eq
    (C : Finset (ι → Bool)) (w : ℕ) :
    ∃ v : ι → Bool,
      C.card * (Fintype.card ι).choose w ≤
        2 ^ Fintype.card ι * (C.filter fun c => hammingDist c v = w).card := by
  classical
  have hsphere (c : ι → Bool) :
      #{v : ι → Bool | hammingDist c v = w} = (Fintype.card ι).choose w := by
    simpa [Fintype.card_bool] using
      card_filter_hammingDist_eq_choose_mul_pow (β := fun _ => Bool) (ι := ι) (q := 2)
        (fun _ => Fintype.card_bool) c w
  have hcount :
      ∑ v : ι → Bool, #{c ∈ C | hammingDist c v = w} = C.card * (Fintype.card ι).choose w :=
    calc ∑ v : ι → Bool, #{c ∈ C | hammingDist c v = w}
        = ∑ c ∈ C, #{v : ι → Bool | hammingDist c v = w} := by
          simp only [card_filter]
          exact sum_comm
      _ = ∑ _c ∈ C, (Fintype.card ι).choose w := sum_congr rfl fun c _ => hsphere c
      _ = C.card * (Fintype.card ι).choose w := by rw [sum_const, smul_eq_mul]
  refine (exists_le_of_sum_le univ_nonempty
    (?_ : ∑ _v : ι → Bool, C.card * (Fintype.card ι).choose w ≤ _)).imp fun _ hv => hv.2
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, smul_eq_mul, ← mul_sum, hcount]

end ConstantWeightReduction

/-! ### Falling-factorial basis and the Johnson difference operator -/

section JohnsonDifferenceOperator

/-- The Johnson-scheme adjacency difference operator on `ℝ[X]`:
`L(p)(X) = X² p(X - 1) + X(n - 2X) p(X) + (w - X)(n - w - X) p(X + 1)`. -/
private noncomputable def johnsonDiffOp (n w : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  X ^ 2 * p.comp (X - 1) + X * (C (n : ℝ) - 2 * X) * p +
    (C (w : ℝ) - X) * (C ((n - w : ℕ) : ℝ) - X) * p.comp (X + 1)

private theorem johnsonDiffOp_add (n w : ℕ) (p q : Polynomial ℝ) :
    johnsonDiffOp n w (p + q) = johnsonDiffOp n w p + johnsonDiffOp n w q := by
  simp only [johnsonDiffOp, add_comp, mul_add]
  ring

private theorem johnsonDiffOp_C_mul (n w : ℕ) (c : ℝ) (p : Polynomial ℝ) :
    johnsonDiffOp n w (C c * p) = C c * johnsonDiffOp n w p := by
  simp only [johnsonDiffOp, mul_comp, C_comp]
  ring

private theorem johnsonDiffOp_sum {α : Type*} (n w : ℕ) (s : Finset α) (f : α → Polynomial ℝ) :
    johnsonDiffOp n w (∑ a ∈ s, f a) = ∑ a ∈ s, johnsonDiffOp n w (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [johnsonDiffOp]
  | insert a s ha ih => rw [sum_insert ha, johnsonDiffOp_add, ih, sum_insert ha]

/-- The Johnson eigenvalue `λ_k(n, w) = (w - k)(n - w - k) - k`. -/
@[expose] noncomputable def johnsonEigenval (n w k : ℕ) : ℝ :=
  ((w : ℝ) - (k : ℝ)) * (((n : ℝ) - (w : ℝ)) - (k : ℝ)) - (k : ℝ)

private theorem johnsonDiffOp_binomPoly (n w j : ℕ) (hw : w ≤ n) :
    johnsonDiffOp n w (binomPoly ℝ j) =
      C (johnsonEigenval n w j) * binomPoly ℝ j +
        if j = 0 then 0 else
          C (((w : ℝ) - ((j - 1 : ℕ) : ℝ)) * (((n : ℝ) - (w : ℝ)) - ((j - 1 : ℕ) : ℝ))) *
            binomPoly ℝ (j - 1) := by
  rcases j with _ | j
  · simp only [binomPoly_zero, johnsonDiffOp, one_comp, mul_one, johnsonEigenval,
      Nat.cast_zero, sub_zero, ↓reduceIte, add_zero, Nat.cast_sub hw, C_sub, C_mul]
    ring
  · have hn_sub : ((n - w : ℕ) : ℝ) = (n : ℝ) - (w : ℝ) := Nat.cast_sub hw
    have hquad : (C (w : ℝ) - X) * (C ((n - w : ℕ) : ℝ) - X) =
        C ((w : ℝ) * ((n : ℝ) - (w : ℝ))) - C (n : ℝ) * X + X ^ 2 := by
      rw [hn_sub, C_mul, C_sub]
      ring
    have hdiff_X : X * (binomPoly ℝ (j + 1)).comp (X - 1) - X * binomPoly ℝ (j + 1) =
        -C ((j : ℝ) + 1) * binomPoly ℝ (j + 1) := by
      rw [X_mul_binomPoly_comp_sub_one (j + 1), X_mul_binomPoly (j + 1)]
      push_cast
      simp only [C_add, C_1]
      ring
    have hX2_diff : X ^ 2 * (binomPoly ℝ (j + 1)).comp (X - 1) -
        2 * X ^ 2 * binomPoly ℝ (j + 1) +
        X ^ 2 * (binomPoly ℝ (j + 1) + binomPoly ℝ j) =
        X ^ 2 * binomPoly ℝ j - C ((j : ℝ) + 1) * (X * binomPoly ℝ (j + 1)) := by
      calc X ^ 2 * (binomPoly ℝ (j + 1)).comp (X - 1) -
            2 * X ^ 2 * binomPoly ℝ (j + 1) +
            X ^ 2 * (binomPoly ℝ (j + 1) + binomPoly ℝ j)
          = X * (X * (binomPoly ℝ (j + 1)).comp (X - 1) - X * binomPoly ℝ (j + 1)) +
              X ^ 2 * binomPoly ℝ j := by ring
        _ = X * (-C ((j : ℝ) + 1) * binomPoly ℝ (j + 1)) + X ^ 2 * binomPoly ℝ j := by
              rw [hdiff_X]
        _ = X ^ 2 * binomPoly ℝ j - C ((j : ℝ) + 1) * (X * binomPoly ℝ (j + 1)) := by ring
    have hX2_j : X ^ 2 * binomPoly ℝ j - C ((j : ℝ) + 1) * (X * binomPoly ℝ (j + 1)) =
        C (j : ℝ) * (X * binomPoly ℝ j) := by
      rw [sq, mul_assoc, X_mul_binomPoly j, mul_add, mul_left_comm X (C (j : ℝ)),
        X_mul_binomPoly j]
      simp only [C_add]
      ring
    rw [johnsonDiffOp, binomPoly_comp_add_one j, hquad]
    have hrearr :
        X ^ 2 * (binomPoly ℝ (j + 1)).comp (X - 1) +
          X * (C (n : ℝ) - 2 * X) * binomPoly ℝ (j + 1) +
          (C ((w : ℝ) * ((n : ℝ) - (w : ℝ))) - C (n : ℝ) * X + X ^ 2) *
            (binomPoly ℝ (j + 1) + binomPoly ℝ j) =
          (X ^ 2 * (binomPoly ℝ (j + 1)).comp (X - 1) - 2 * X ^ 2 * binomPoly ℝ (j + 1) +
            X ^ 2 * (binomPoly ℝ (j + 1) + binomPoly ℝ j)) -
            C (n : ℝ) * (X * binomPoly ℝ j) +
            C ((w : ℝ) * ((n : ℝ) - (w : ℝ))) * (binomPoly ℝ (j + 1) + binomPoly ℝ j) := by
      ring
    rw [hrearr, hX2_diff, hX2_j, X_mul_binomPoly j]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right,
      johnsonEigenval]
    push_cast
    simp only [C_add, C_sub, C_mul, C_1]
    ring

end JohnsonDifferenceOperator

/-! ### Hahn polynomials, orthogonality, three-term recurrence, and Christoffel–Darboux -/

section HahnPolynomials

/-- The sphere cardinality `v_i(n, w) = C(w, i) · C(n - w, i)` at Johnson distance `i`. -/
@[expose] noncomputable def hahnWeight (n w i : ℕ) : ℝ :=
  (w.choose i : ℝ) * ((n - w).choose i : ℝ)

/-- The Johnson-scheme eigenspace multiplicity `μ_k(n) = C(n, k) - C(n, k - 1)`. -/
@[expose] noncomputable def hahnMult (n k : ℕ) : ℝ :=
  if k = 0 then 1 else (n.choose k : ℝ) - (n.choose (k - 1) : ℝ)

theorem hahnMult_zero (n : ℕ) : hahnMult n 0 = 1 := rfl

theorem hahnMult_pos {n k : ℕ} (hk : 2 * k ≤ n) : 0 < hahnMult n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [hahnMult]
  · simp only [hahnMult, Nat.ne_of_gt hkpos, ↓reduceIte, sub_pos]
    have hnat : n.choose (k - 1) * (n - (k - 1)) = n.choose k * k := by
      have h := (Nat.choose_succ_right_eq n (k - 1)).symm
      rwa [Nat.sub_add_cancel hkpos] at h
    have hpos : (0 : ℝ) < (n.choose (k - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hcast :
        (n.choose (k - 1) : ℝ) * ((n : ℝ) - ((k : ℝ) - 1)) = (n.choose k : ℝ) * (k : ℝ) := by
      have h1 : ((n - (k - 1) : ℕ) : ℝ) = (n : ℝ) - ((k : ℝ) - 1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hkpos, Nat.cast_one]
      have h2 : ((n.choose (k - 1) * (n - (k - 1)) : ℕ) : ℝ) =
          ((n.choose k * k : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at h2
      rw [h1] at h2
      exact h2
    have hlt : (k : ℝ) < (n : ℝ) - ((k : ℝ) - 1) := by
      have : (2 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      linarith
    nlinarith

theorem sum_hahnMult (n w : ℕ) : ∑ k ∈ range (w + 1), hahnMult n k = (n.choose w : ℝ) := by
  induction w with
  | zero => simp [hahnMult]
  | succ w ih =>
      rw [sum_range_succ, ih]
      simp [hahnMult]

/-- Coefficient of `binomPoly ℝ j` in `hahnQNorm n w k`. -/
private noncomputable def hahnQCoeff (n w k j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * ((k.choose j : ℝ) * ((n + 1 - k).choose j : ℝ)) /
    ((w.choose j : ℝ) * ((n - w).choose j : ℝ))

/-- Normalized Hahn polynomial `q_k(X; n, w)` of degree `k` (`q_k(0) = 1`) for the Johnson scheme
`J(n, w)` [Delsarte1973] [McElieceRodemichRumseyWelch1977]. -/
noncomputable def hahnQNorm (n w k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ range (k + 1), C (hahnQCoeff n w k j) * binomPoly ℝ j

/-- Unnormalized Hahn polynomial `Q_k(X; n, w) = μ_k(n) q_k(X; n, w)` (`Q_k(0) = μ_k(n)`). -/
noncomputable def hahnQ (n w k : ℕ) : Polynomial ℝ :=
  C (hahnMult n k) * hahnQNorm n w k

@[simp] theorem hahnQNorm_zero (n w : ℕ) : hahnQNorm n w 0 = 1 := by
  simp [hahnQNorm, hahnQCoeff]

private theorem eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (evalRingHom x) f s

theorem hahnQNorm_eval_zero (n w k : ℕ) : (hahnQNorm n w k).eval 0 = 1 := by
  rw [hahnQNorm, eval_finset_sum]
  have hterm : ∀ j ∈ range (k + 1),
      (C (hahnQCoeff n w k j) * binomPoly ℝ j).eval 0 = if j = 0 then 1 else 0 := by
    intro j _
    rw [eval_mul, eval_C, eval_binomPoly_zero]
    split_ifs with hj
    · subst hj; simp [hahnQCoeff]
    · simp
  rw [sum_congr rfl hterm]
  simp

theorem hahnQ_eval_zero (n w k : ℕ) : (hahnQ n w k).eval 0 = hahnMult n k := by
  simp [hahnQ, hahnQNorm_eval_zero]

theorem hahnQNorm_eval_one {n w k : ℕ} (hk : k ≤ n + 1) (hw : w ≤ n) :
    (hahnQNorm n w k).eval 1 =
      1 - (k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) / ((w : ℝ) * ((n : ℝ) - (w : ℝ))) := by
  rw [hahnQNorm, eval_finset_sum]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [hahnQCoeff]
  · rw [← add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos k)),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨one_ne_zero, mem_range.mpr (Nat.succ_le_succ hkpos)⟩)]
    have hrest : ∑ j ∈ ((range (k + 1)).erase 0).erase 1,
        (C (hahnQCoeff n w k j) * binomPoly ℝ j).eval 1 = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hne1 : j ≠ 1 := (mem_erase.mp hj).1
      have hne0 : j ≠ 0 := (mem_erase.mp (mem_erase.mp hj).2).1
      have hgt : ¬ j ≤ 1 := by omega
      rw [eval_mul, eval_C, eval_binomPoly_one, ite_eq_right hgt, mul_zero]
    rw [hrest, add_zero]
    simp only [eval_mul, eval_C, eval_binomPoly_one, Nat.zero_le, ↓reduceIte, le_rfl, mul_one,
      hahnQCoeff, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, div_one, pow_one,
      Nat.choose_one_right, neg_mul]
    rw [Nat.cast_sub hk, Nat.cast_sub hw]
    push_cast
    ring

private theorem nat_choose_succ_cast (m j : ℕ) (hjm : j < m) :
    ((m.choose (j + 1) : ℝ) * ((j : ℝ) + 1)) = ((m : ℝ) - (j : ℝ)) * (m.choose j : ℝ) := by
  have hnat : m.choose (j + 1) * (j + 1) = m.choose j * (m - j) :=
    Nat.choose_succ_right_eq m j
  have hcast : ((m.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((m.choose j * (m - j) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  rw [Nat.cast_sub hjm.le] at hcast
  linarith

private theorem nat_choose_succ_left_cast (m j : ℕ) (hjm : j ≤ m) :
    (((m : ℝ) + 1 - (j : ℝ)) * ((m + 1).choose j : ℝ)) =
      ((m : ℝ) + 1) * (m.choose j : ℝ) := by
  have hnat : (m + 1 - j) * (m + 1).choose j = (m + 1) * m.choose j := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp
    · have h1 := (Nat.add_one_mul_choose_eq m (j - 1)).symm
      rw [Nat.sub_add_cancel hjpos] at h1
      have h2 := Nat.choose_succ_right_eq m (j - 1)
      rw [Nat.sub_add_cancel hjpos, show m - (j - 1) = m + 1 - j by omega] at h2
      have hmul : j * ((m + 1 - j) * (m + 1).choose j) = j * ((m + 1) * m.choose j) := by
        calc j * ((m + 1 - j) * (m + 1).choose j)
            = (m + 1 - j) * ((m + 1).choose j * j) := by ring
          _ = (m + 1 - j) * ((m + 1) * m.choose (j - 1)) := by rw [← h1]
          _ = (m + 1) * (m.choose (j - 1) * (m + 1 - j)) := by ring
          _ = (m + 1) * (m.choose j * j) := by rw [h2]
          _ = j * ((m + 1) * m.choose j) := by ring
      exact Nat.eq_of_mul_eq_mul_left hjpos hmul
  have hcast : (((m + 1 - j) * (m + 1).choose j : ℕ) : ℝ) = (((m + 1) * m.choose j : ℕ) : ℝ) :=
    mod_cast hnat
  push_cast at hcast
  rw [Nat.cast_sub (by omega : j ≤ m + 1)] at hcast
  push_cast at hcast
  exact hcast

private theorem natDegree_and_leadingCoeff_hahnQNorm {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    (hahnQNorm n w k).natDegree = k ∧
      (hahnQNorm n w k).leadingCoeff = hahnQCoeff n w k k / (k.factorial : ℝ) := by
  have hck : hahnQCoeff n w k k ≠ 0 := by
    have hk1 : k ≤ n + 1 - k := by omega
    have hc1 : (0 : ℝ) < ((n + 1 - k).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk1)
    have hc2 : (0 : ℝ) < (w.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
    have hc3 : (0 : ℝ) < ((n - w).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [hahnQCoeff, Nat.choose_self, Nat.cast_one, one_mul]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hc1.ne')
      (mul_ne_zero hc2.ne' hc3.ne')
  have htop_deg : (C (hahnQCoeff n w k k) * binomPoly ℝ k).natDegree = k := by
    rw [natDegree_C_mul hck, natDegree_binomPoly]
  have htop_lc : (C (hahnQCoeff n w k k) * binomPoly ℝ k).leadingCoeff =
      hahnQCoeff n w k k / (k.factorial : ℝ) := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_binomPoly, div_eq_mul_inv]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [hahnQNorm_zero, hahnQCoeff]
  · have hsum_deg : ∀ m ≤ k,
        (∑ j ∈ range m, C (hahnQCoeff n w k j) * binomPoly ℝ j).natDegree ≤ m - 1 := by
      intro m _
      induction m with
      | zero => simp
      | succ m ih =>
          rw [sum_range_succ]
          refine (natDegree_add_le _ _).trans (max_le ((ih (by omega)).trans (by omega)) ?_)
          exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_binomPoly]; omega)
    have hlt : (∑ j ∈ range k, C (hahnQCoeff n w k j) * binomPoly ℝ j).natDegree <
        (C (hahnQCoeff n w k k) * binomPoly ℝ k).natDegree := by
      rw [htop_deg]
      exact (hsum_deg k le_rfl).trans_lt (by omega)
    rw [hahnQNorm, sum_range_succ]
    refine ⟨?_, ?_⟩
    · rw [natDegree_add_eq_right_of_natDegree_lt hlt, htop_deg]
    · rw [leadingCoeff_add_of_degree_lt (degree_lt_degree hlt), htop_lc]

theorem natDegree_hahnQNorm {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    (hahnQNorm n w k).natDegree = k :=
  (natDegree_and_leadingCoeff_hahnQNorm hk hw).1

theorem leadingCoeff_hahnQNorm {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    (hahnQNorm n w k).leadingCoeff =
      (-1 : ℝ) ^ k * ((n + 1 - k).choose k : ℝ) /
        ((w.choose k : ℝ) * ((n - w).choose k : ℝ) * (k.factorial : ℝ)) := by
  rw [(natDegree_and_leadingCoeff_hahnQNorm hk hw).2, hahnQCoeff, Nat.choose_self, Nat.cast_one,
    one_mul]
  ring

theorem hahnQNorm_ne_zero {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    hahnQNorm n w k ≠ 0 := by
  intro h
  have hlc := leadingCoeff_hahnQNorm hk hw
  rw [h, leadingCoeff_zero] at hlc
  have hk1 : k ≤ n + 1 - k := by omega
  have hc1 : (0 : ℝ) < ((n + 1 - k).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk1)
  have hc2 : (0 : ℝ) < (w.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hc3 : (0 : ℝ) < ((n - w).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hnz : (-1 : ℝ) ^ k * ((n + 1 - k).choose k : ℝ) /
      ((w.choose k : ℝ) * ((n - w).choose k : ℝ) * (k.factorial : ℝ)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hc1.ne')
      (mul_ne_zero (mul_ne_zero hc2.ne' hc3.ne') hfac.ne')
  exact hnz hlc.symm

private theorem hahnQCoeff_step {n w k j : ℕ} (hj : j < k) (hk : k ≤ w) (hw : 2 * w ≤ n) :
    hahnQCoeff n w k (j + 1) * (((w : ℝ) - (j : ℝ)) * (((n : ℝ) - (w : ℝ)) - (j : ℝ))) =
      -hahnQCoeff n w k j * (((k : ℝ) - (j : ℝ)) * (((n : ℝ) + 1 - (k : ℝ)) - (j : ℝ))) := by
  have hjnk : j < n + 1 - k := by omega
  have hjw : j < w := by omega
  have hjnw : j < n - w := by omega
  have hwj : (w.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjw.le).ne'
  have hnwj : ((n - w).choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjnw.le).ne'
  have hwj1 : (w.choose (j + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjw).ne'
  have hnwj1 : ((n - w).choose (j + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjnw).ne'
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have h1 := nat_choose_succ_cast k j hj
  have h2 := nat_choose_succ_cast (n + 1 - k) j hjnk
  have h3 := nat_choose_succ_cast w j hjw
  have h4 := nat_choose_succ_cast (n - w) j hjnw
  rw [Nat.cast_sub (by omega : k ≤ n + 1)] at h2
  rw [Nat.cast_sub (by omega : w ≤ n)] at h4
  push_cast at h2 h4
  have hcomb1 : (k.choose (j + 1) : ℝ) * ((n + 1 - k).choose (j + 1) : ℝ) * ((j : ℝ) + 1) ^ 2 =
      (((k : ℝ) - (j : ℝ)) * (k.choose j : ℝ)) *
        (((n : ℝ) + 1 - (k : ℝ) - (j : ℝ)) * ((n + 1 - k).choose j : ℝ)) := by
    calc (k.choose (j + 1) : ℝ) * ((n + 1 - k).choose (j + 1) : ℝ) * ((j : ℝ) + 1) ^ 2
        = ((k.choose (j + 1) : ℝ) * ((j : ℝ) + 1)) *
            (((n + 1 - k).choose (j + 1) : ℝ) * ((j : ℝ) + 1)) := by ring
      _ = _ := by rw [h1, h2]
  have hcomb2 : (w.choose (j + 1) : ℝ) * ((n - w).choose (j + 1) : ℝ) * ((j : ℝ) + 1) ^ 2 =
      (((w : ℝ) - (j : ℝ)) * (w.choose j : ℝ)) *
        (((n : ℝ) - (w : ℝ) - (j : ℝ)) * ((n - w).choose j : ℝ)) := by
    calc (w.choose (j + 1) : ℝ) * ((n - w).choose (j + 1) : ℝ) * ((j : ℝ) + 1) ^ 2
        = ((w.choose (j + 1) : ℝ) * ((j : ℝ) + 1)) *
            (((n - w).choose (j + 1) : ℝ) * ((j : ℝ) + 1)) := by ring
      _ = _ := by rw [h3, h4]
  have hmul : (((k.choose (j + 1) : ℝ) * ((n + 1 - k).choose (j + 1) : ℝ)) *
      (((w : ℝ) - (j : ℝ)) * ((n : ℝ) - (w : ℝ) - (j : ℝ))) *
      ((w.choose j : ℝ) * ((n - w).choose j : ℝ))) * ((j : ℝ) + 1) ^ 2 =
      (((k.choose j : ℝ) * ((n + 1 - k).choose j : ℝ)) *
        (((k : ℝ) - (j : ℝ)) * ((n : ℝ) + 1 - (k : ℝ) - (j : ℝ))) *
        ((w.choose (j + 1) : ℝ) * ((n - w).choose (j + 1) : ℝ))) * ((j : ℝ) + 1) ^ 2 := by
    calc _ = ((k.choose (j + 1) : ℝ) * ((n + 1 - k).choose (j + 1) : ℝ) * ((j : ℝ) + 1) ^ 2) *
          (((w : ℝ) - (j : ℝ)) * ((n : ℝ) - (w : ℝ) - (j : ℝ))) *
          ((w.choose j : ℝ) * ((n - w).choose j : ℝ)) := by ring
      _ = ((((k : ℝ) - (j : ℝ)) * (k.choose j : ℝ)) *
            (((n : ℝ) + 1 - (k : ℝ) - (j : ℝ)) * ((n + 1 - k).choose j : ℝ))) *
          (((w : ℝ) - (j : ℝ)) * ((n : ℝ) - (w : ℝ) - (j : ℝ))) *
          ((w.choose j : ℝ) * ((n - w).choose j : ℝ)) := by rw [hcomb1]
      _ = ((k.choose j : ℝ) * ((n + 1 - k).choose j : ℝ)) *
            (((k : ℝ) - (j : ℝ)) * ((n : ℝ) + 1 - (k : ℝ) - (j : ℝ))) *
            ((((w : ℝ) - (j : ℝ)) * (w.choose j : ℝ)) *
              (((n : ℝ) - (w : ℝ) - (j : ℝ)) * ((n - w).choose j : ℝ))) := by ring
      _ = _ := by rw [← hcomb2]; ring
  have hj2 : ((j : ℝ) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hj1
  have hcore := mul_right_cancel₀ hj2 hmul
  have hpow : (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ j) := by rw [pow_succ]; ring
  rw [hahnQCoeff, hahnQCoeff, hpow]
  field_simp [hwj, hnwj, hwj1, hnwj1]
  linear_combination -hcore

private theorem johnsonDiffOp_hahnQNorm {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    johnsonDiffOp n w (hahnQNorm n w k) = C (johnsonEigenval n w k) * hahnQNorm n w k := by
  have hwn : w ≤ n := by omega
  rw [hahnQNorm, johnsonDiffOp_sum]
  have hterm : ∑ j ∈ range (k + 1), johnsonDiffOp n w (C (hahnQCoeff n w k j) * binomPoly ℝ j) =
      ∑ j ∈ range (k + 1),
        (C (hahnQCoeff n w k j * johnsonEigenval n w j) * binomPoly ℝ j +
          if j = 0 then 0 else
            C (hahnQCoeff n w k j *
                (((w : ℝ) - ((j - 1 : ℕ) : ℝ)) * (((n : ℝ) - (w : ℝ)) - ((j - 1 : ℕ) : ℝ)))) *
              binomPoly ℝ (j - 1)) := by
    refine sum_congr rfl fun j _ => ?_
    rw [johnsonDiffOp_C_mul, johnsonDiffOp_binomPoly n w j hwn, mul_add]
    congr 1
    · rw [← mul_assoc, ← C_mul]
    · split_ifs <;> simp [← mul_assoc]
  rw [hterm, sum_add_distrib]
  have hshift :
      ∑ j ∈ range (k + 1),
          (if j = 0 then (0 : Polynomial ℝ) else
            C (hahnQCoeff n w k j *
                (((w : ℝ) - ((j - 1 : ℕ) : ℝ)) * (((n : ℝ) - (w : ℝ)) - ((j - 1 : ℕ) : ℝ)))) *
              binomPoly ℝ (j - 1)) =
        ∑ j ∈ range (k + 1),
          (if j < k then
            C (hahnQCoeff n w k (j + 1) * (((w : ℝ) - (j : ℝ)) * (((n : ℝ) - (w : ℝ)) - (j : ℝ)))) *
              binomPoly ℝ j
          else 0) := by
    rw [sum_range_succ', ite_eq_left rfl, add_zero, sum_range_succ, ite_eq_right (lt_irrefl k),
      add_zero]
    refine sum_congr rfl fun j hj => ?_
    have hjlt : j < k := mem_range.mp hj
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right, hjlt]
  rw [hshift, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rcases eq_or_lt_of_le hjle with rfl | hjlt
  · rw [ite_eq_right (lt_irrefl j), add_zero, ← mul_assoc, ← C_mul,
      mul_comm (johnsonEigenval n w j)]
  · rw [ite_eq_left hjlt, ← add_mul, ← C_add]
    have hcoeff : hahnQCoeff n w k j * johnsonEigenval n w j +
        hahnQCoeff n w k (j + 1) * (((w : ℝ) - (j : ℝ)) * (((n : ℝ) - (w : ℝ)) - (j : ℝ))) =
        johnsonEigenval n w k * hahnQCoeff n w k j := by
      rw [hahnQCoeff_step hjlt hk hw]
      simp only [johnsonEigenval]
      ring
    rw [hcoeff, ← mul_assoc, ← C_mul]

private theorem johnsonDiffOp_selfAdjoint (n w : ℕ) (hw : 2 * w ≤ n) (f g : Polynomial ℝ) :
    ∑ i ∈ range (w + 1),
        hahnWeight n w i * f.eval (i : ℝ) * (johnsonDiffOp n w g).eval (i : ℝ) =
      ∑ i ∈ range (w + 1),
        hahnWeight n w i * (johnsonDiffOp n w f).eval (i : ℝ) * g.eval (i : ℝ) := by
  have heval : ∀ p : Polynomial ℝ, ∀ i : ℕ,
      (johnsonDiffOp n w p).eval (i : ℝ) =
        (i : ℝ) ^ 2 * p.eval ((i : ℝ) - 1) +
          (i : ℝ) * ((n : ℝ) - 2 * (i : ℝ)) * p.eval (i : ℝ) +
          ((w : ℝ) - (i : ℝ)) * ((n : ℝ) - (w : ℝ) - (i : ℝ)) * p.eval ((i : ℝ) + 1) := by
    intro p i
    simp only [johnsonDiffOp, eval_add, eval_mul, eval_pow, eval_X, eval_sub, eval_C, eval_ofNat,
      eval_one, eval_comp, Nat.cast_sub (by omega : w ≤ n)]
  have hweight : ∀ i < w,
      hahnWeight n w i * (((w : ℝ) - (i : ℝ)) * ((n : ℝ) - (w : ℝ) - (i : ℝ))) =
        hahnWeight n w (i + 1) * ((i : ℝ) + 1) ^ 2 := by
    intro i hi
    have hnw : i < n - w := by omega
    have h1 := nat_choose_succ_cast w i hi
    have h2 := nat_choose_succ_cast (n - w) i hnw
    rw [Nat.cast_sub (by omega : w ≤ n)] at h2
    rw [hahnWeight, hahnWeight]
    calc (w.choose i : ℝ) * ((n - w).choose i : ℝ) *
          (((w : ℝ) - (i : ℝ)) * ((n : ℝ) - (w : ℝ) - (i : ℝ)))
        = (((w : ℝ) - (i : ℝ)) * (w.choose i : ℝ)) *
            (((n : ℝ) - (w : ℝ) - (i : ℝ)) * ((n - w).choose i : ℝ)) := by ring
      _ = ((w.choose (i + 1) : ℝ) * ((i : ℝ) + 1)) *
            (((n - w).choose (i + 1) : ℝ) * ((i : ℝ) + 1)) := by rw [h1, h2]
      _ = _ := by ring
  have hcross1 :
      ∑ i ∈ range (w + 1),
          hahnWeight n w i * f.eval (i : ℝ) *
            (((w : ℝ) - (i : ℝ)) * ((n : ℝ) - (w : ℝ) - (i : ℝ)) * g.eval ((i : ℝ) + 1)) =
        ∑ i ∈ range (w + 1),
          hahnWeight n w i * ((i : ℝ) ^ 2 * f.eval ((i : ℝ) - 1)) * g.eval (i : ℝ) := by
    rw [sum_range_succ (fun i => hahnWeight n w i * f.eval (i : ℝ) *
        (((w : ℝ) - (i : ℝ)) * ((n : ℝ) - (w : ℝ) - (i : ℝ)) * g.eval ((i : ℝ) + 1))),
      sum_range_succ' (fun i =>
        hahnWeight n w i * ((i : ℝ) ^ 2 * f.eval ((i : ℝ) - 1)) * g.eval (i : ℝ))]
    simp only [sub_self, zero_mul, mul_zero, add_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    refine sum_congr rfl fun i hi => ?_
    have hiw : i < w := mem_range.mp hi
    push_cast
    calc hahnWeight n w i * f.eval (i : ℝ) *
          (((w : ℝ) - (i : ℝ)) * ((n : ℝ) - (w : ℝ) - (i : ℝ)) * g.eval ((i : ℝ) + 1))
        = (hahnWeight n w i * (((w : ℝ) - (i : ℝ)) * ((n : ℝ) - (w : ℝ) - (i : ℝ)))) *
            f.eval (i : ℝ) * g.eval ((i : ℝ) + 1) := by ring
      _ = (hahnWeight n w (i + 1) * ((i : ℝ) + 1) ^ 2) *
            f.eval (i : ℝ) * g.eval ((i : ℝ) + 1) := by rw [hweight i hiw]
      _ = _ := by rw [show ((i : ℝ) + 1 - 1) = (i : ℝ) by ring]; ring
  have hcross2 :
      ∑ i ∈ range (w + 1),
          hahnWeight n w i * f.eval (i : ℝ) * ((i : ℝ) ^ 2 * g.eval ((i : ℝ) - 1)) =
        ∑ i ∈ range (w + 1),
          hahnWeight n w i *
            (((w : ℝ) - (i : ℝ)) * ((n : ℝ) - (w : ℝ) - (i : ℝ)) * f.eval ((i : ℝ) + 1)) *
            g.eval (i : ℝ) := by
    rw [sum_range_succ' (fun i => hahnWeight n w i * f.eval (i : ℝ) *
        ((i : ℝ) ^ 2 * g.eval ((i : ℝ) - 1))),
      sum_range_succ (fun i => hahnWeight n w i *
        (((w : ℝ) - (i : ℝ)) * ((n : ℝ) - (w : ℝ) - (i : ℝ)) * f.eval ((i : ℝ) + 1)) *
        g.eval (i : ℝ))]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      mul_zero, add_zero, sub_self]
    refine sum_congr rfl fun i hi => ?_
    have hiw : i < w := mem_range.mp hi
    push_cast
    calc hahnWeight n w (i + 1) * f.eval ((i : ℝ) + 1) *
          (((i : ℝ) + 1) ^ 2 * g.eval ((i : ℝ) + 1 - 1))
        = (hahnWeight n w (i + 1) * ((i : ℝ) + 1) ^ 2) *
            f.eval ((i : ℝ) + 1) * g.eval (i : ℝ) := by
          rw [show ((i : ℝ) + 1 - 1) = (i : ℝ) by ring]; ring
      _ = (hahnWeight n w i * (((w : ℝ) - (i : ℝ)) * ((n : ℝ) - (w : ℝ) - (i : ℝ)))) *
            f.eval ((i : ℝ) + 1) * g.eval (i : ℝ) := by rw [← hweight i hiw]
      _ = _ := by ring
  have hdiag :
      ∑ i ∈ range (w + 1),
          hahnWeight n w i * f.eval (i : ℝ) *
            ((i : ℝ) * ((n : ℝ) - 2 * (i : ℝ)) * g.eval (i : ℝ)) =
        ∑ i ∈ range (w + 1),
          hahnWeight n w i * ((i : ℝ) * ((n : ℝ) - 2 * (i : ℝ)) * f.eval (i : ℝ)) *
            g.eval (i : ℝ) :=
    sum_congr rfl fun i _ => by ring
  simp_rw [heval, mul_add, add_mul, sum_add_distrib]
  linarith

theorem sum_hahnWeight_mul_hahnQNorm_ne {n w k ℓ : ℕ} (hk : k ≤ w) (hℓ : ℓ ≤ w) (hw : 2 * w ≤ n)
    (hne : k ≠ ℓ) :
    ∑ i ∈ range (w + 1),
        hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) * (hahnQNorm n w ℓ).eval (i : ℝ) = 0 := by
  have hsym := johnsonDiffOp_selfAdjoint n w hw (hahnQNorm n w k) (hahnQNorm n w ℓ)
  rw [johnsonDiffOp_hahnQNorm hk hw, johnsonDiffOp_hahnQNorm hℓ hw] at hsym
  have hl :
      ∑ i ∈ range (w + 1), hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) *
          (C (johnsonEigenval n w ℓ) * hahnQNorm n w ℓ).eval (i : ℝ) =
        johnsonEigenval n w ℓ * ∑ i ∈ range (w + 1),
          hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) * (hahnQNorm n w ℓ).eval (i : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => by simp only [eval_mul, eval_C]; ring
  have hr :
      ∑ i ∈ range (w + 1), hahnWeight n w i *
          (C (johnsonEigenval n w k) * hahnQNorm n w k).eval (i : ℝ) *
          (hahnQNorm n w ℓ).eval (i : ℝ) =
        johnsonEigenval n w k * ∑ i ∈ range (w + 1),
          hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) * (hahnQNorm n w ℓ).eval (i : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => by simp only [eval_mul, eval_C]; ring
  rw [hl, hr] at hsym
  have hdiff : johnsonEigenval n w ℓ - johnsonEigenval n w k ≠ 0 := by
    have hfac : johnsonEigenval n w ℓ - johnsonEigenval n w k =
        ((k : ℝ) - (ℓ : ℝ)) * ((n : ℝ) + 1 - (k : ℝ) - (ℓ : ℝ)) := by
      simp only [johnsonEigenval]
      ring
    rw [hfac]
    have hkl : (k : ℝ) - (ℓ : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    have hsum : (k : ℝ) + (ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k + ℓ ≤ n)
    have hpos : (n : ℝ) + 1 - (k : ℝ) - (ℓ : ℝ) ≠ 0 := by linarith
    exact mul_ne_zero hkl hpos
  have hmul : (johnsonEigenval n w ℓ - johnsonEigenval n w k) *
      (∑ i ∈ range (w + 1), hahnWeight n w i *
        (hahnQNorm n w k).eval (i : ℝ) * (hahnQNorm n w ℓ).eval (i : ℝ)) = 0 := by
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left hdiff

private theorem eval_sum_hahnQNorm (n w m : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    (∑ k ∈ range m, C (c k) * hahnQNorm n w k).eval x =
      ∑ k ∈ range m, c k * (hahnQNorm n w k).eval x := by
  change (evalRingHom x) (∑ k ∈ range m, C (c k) * hahnQNorm n w k) = _
  rw [map_sum]
  refine sum_congr rfl fun k _ => by simp

theorem exists_hahnQNorm_linear_comb {n w : ℕ} (hw : 2 * w ≤ n) :
    ∀ (m : ℕ), m ≤ w → ∀ P : Polynomial ℝ, P.natDegree ≤ m →
      ∃ c : ℕ → ℝ, P = ∑ k ∈ range (m + 1), C (c k) * hahnQNorm n w k
  | 0, _, P, hP => by
      have hC := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP)
      exact ⟨fun _ => P.coeff 0, by simpa using hC⟩
  | m + 1, hm, P, hP => by
      have hqm_deg : (hahnQNorm n w (m + 1)).natDegree = m + 1 := natDegree_hahnQNorm hm hw
      have hqm_ne : hahnQNorm n w (m + 1) ≠ 0 := hahnQNorm_ne_zero hm hw
      have hlc_ne : (hahnQNorm n w (m + 1)).leadingCoeff ≠ 0 :=
        leadingCoeff_ne_zero.mpr hqm_ne
      let a : ℝ := P.coeff (m + 1) / (hahnQNorm n w (m + 1)).leadingCoeff
      let R : Polynomial ℝ := P - C a * hahnQNorm n w (m + 1)
      have hR_deg : R.natDegree ≤ m := by
        refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with hEq | hgt
        · rw [← hEq]
          have hcoeff_top :
              (hahnQNorm n w (m + 1)).coeff (m + 1) = (hahnQNorm n w (m + 1)).leadingCoeff := by
            rw [leadingCoeff, hqm_deg]
          simp only [R, coeff_sub, coeff_C_mul, hcoeff_top]
          dsimp only [a]
          rw [div_mul_cancel₀ _ hlc_ne, sub_self]
        · have hqmN : (hahnQNorm n w (m + 1)).coeff N = 0 :=
            coeff_eq_zero_of_natDegree_lt (hqm_deg.symm ▸ hgt)
          have hPN' : P.coeff N = 0 := coeff_eq_zero_of_natDegree_lt (hP.trans_lt hgt)
          simp [R, hPN', hqmN]
      obtain ⟨c, hc⟩ := exists_hahnQNorm_linear_comb hw m (by omega) R hR_deg
      refine ⟨fun k => if k = m + 1 then a else c k, ?_⟩
      rw [sum_range_succ]
      dsimp only
      rw [ite_eq_left rfl]
      have hsum : ∑ k ∈ range (m + 1),
          C (if k = m + 1 then a else c k) * hahnQNorm n w k = R := by
        rw [hc]
        refine sum_congr rfl fun k hk => ?_
        have hkne : k ≠ m + 1 := (mem_range.mp hk).ne
        simp [hkne]
      rw [hsum]
      dsimp only [R]
      ring

theorem sum_hahnWeight_mul_hahnQNorm_mul_poly_eq_zero {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n)
    {P : Polynomial ℝ} (hP : P.natDegree < k) :
    ∑ i ∈ range (w + 1),
        hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) * P.eval (i : ℝ) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · omega
  · obtain ⟨c, hc⟩ := exists_hahnQNorm_linear_comb hw (k - 1) (by omega) P (by omega)
    rw [hc]
    have hpt : ∀ i ∈ range (w + 1),
        hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) *
            (∑ r ∈ range (k - 1 + 1), C (c r) * hahnQNorm n w r).eval (i : ℝ) =
          ∑ r ∈ range k, c r *
            (hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) *
              (hahnQNorm n w r).eval (i : ℝ)) := by
      intro i _
      rw [Nat.sub_add_cancel hkpos, eval_sum_hahnQNorm, mul_sum]
      refine sum_congr rfl fun r _ => by ring
    rw [sum_congr rfl hpt, sum_comm]
    refine sum_eq_zero fun r hr => ?_
    have hrk : r < k := mem_range.mp hr
    rw [← mul_sum, sum_hahnWeight_mul_hahnQNorm_ne hk (by omega) hw hrk.ne', mul_zero]

/-- Forward step coefficient `A_k` in the normalized Hahn three-term recurrence
`x q_k(x) = A_k q_{k + 1}(x) + B_k q_k(x) + C_k q_{k - 1}(x)`. -/
@[expose] noncomputable def hahnA (n w k : ℕ) : ℝ :=
  -(((n : ℝ) + 1 - (k : ℝ)) * ((w : ℝ) - (k : ℝ)) * ((n : ℝ) - (w : ℝ) - (k : ℝ))) /
    (((n : ℝ) + 1 - 2 * (k : ℝ)) * ((n : ℝ) - 2 * (k : ℝ)))

/-- Backward step coefficient `C_k` in the normalized Hahn three-term recurrence. -/
@[expose] noncomputable def hahnC (n w k : ℕ) : ℝ :=
  if k = 0 then 0 else
    -((k : ℝ) * ((w : ℝ) - (k : ℝ) + 1) * ((n : ℝ) - (w : ℝ) - (k : ℝ) + 1)) /
      (((n : ℝ) + 2 - 2 * (k : ℝ)) * ((n : ℝ) + 1 - 2 * (k : ℝ)))

/-- Diagonal coefficient `B_k = -A_k - C_k` in the normalized Hahn three-term recurrence. -/
@[expose] noncomputable def hahnB (n w k : ℕ) : ℝ :=
  -hahnA n w k - hahnC n w k

private theorem hahnA_neg {n w k : ℕ} (hk : k < w) (hw : 2 * w ≤ n) : hahnA n w k < 0 := by
  have hn1k : (0 : ℝ) < (n : ℝ) + 1 - (k : ℝ) := by
    have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
    linarith
  have hwk : (0 : ℝ) < (w : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (w : ℝ) := by exact_mod_cast hk
    linarith
  have hnw : (0 : ℝ) < (n : ℝ) - (w : ℝ) - (k : ℝ) := by
    have : (w : ℝ) + (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : w + k < n)
    linarith
  have hd1 : (0 : ℝ) < (n : ℝ) + 1 - 2 * (k : ℝ) := by
    have : 2 * (k : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * k < n + 1)
    linarith
  have hd2 : (0 : ℝ) < (n : ℝ) - 2 * (k : ℝ) := by
    have : 2 * (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 * k < n)
    linarith
  rw [hahnA, neg_div, neg_lt_zero]
  exact div_pos (mul_pos (mul_pos hn1k hwk) hnw) (mul_pos hd1 hd2)

private theorem hahnC_neg {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n) :
    hahnC n w k < 0 := by
  rw [hahnC, ite_eq_right (by omega)]
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hwk : (0 : ℝ) < (w : ℝ) - (k : ℝ) + 1 := by
    have : (k : ℝ) ≤ (w : ℝ) := by exact_mod_cast hk
    linarith
  have hnw : (0 : ℝ) < (n : ℝ) - (w : ℝ) - (k : ℝ) + 1 := by
    have : (w : ℝ) + (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : w + k ≤ n)
    linarith
  have hd1 : (0 : ℝ) < (n : ℝ) + 2 - 2 * (k : ℝ) := by
    have : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ n)
    linarith
  have hd2 : (0 : ℝ) < (n : ℝ) + 1 - 2 * (k : ℝ) := by
    have : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ n)
    linarith
  rw [neg_div, neg_lt_zero]
  exact div_pos (mul_pos (mul_pos hkpos hwk) hnw) (mul_pos hd1 hd2)

private theorem sum_hahnWeight_mul_hahnQNorm_sq_pos (n w k : ℕ) :
    0 < ∑ i ∈ range (w + 1), hahnWeight n w i * ((hahnQNorm n w k).eval (i : ℝ)) ^ 2 := by
  have hnn : ∀ i ∈ range (w + 1),
      0 ≤ hahnWeight n w i * ((hahnQNorm n w k).eval (i : ℝ)) ^ 2 := fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)
  have h0 : 0 < hahnWeight n w 0 * ((hahnQNorm n w k).eval ((0 : ℕ) : ℝ)) ^ 2 := by
    simp [hahnWeight, hahnQNorm_eval_zero]
  exact h0.trans_le (single_le_sum hnn (mem_range.mpr (Nat.succ_pos w)))

private theorem hahnQNorm_three_term_zero {n w : ℕ} (hw1 : 1 ≤ w) (hw : 2 * w ≤ n) :
    X * hahnQNorm n w 0 =
      C (hahnA n w 0) * hahnQNorm n w 1 + C (hahnB n w 0) * hahnQNorm n w 0 := by
  have h1 : hahnQNorm n w 1 = 1 - C ((n : ℝ) / ((w : ℝ) * ((n : ℝ) - (w : ℝ)))) * X := by
    have hsub : n + 1 - 1 = n := by omega
    rw [hahnQNorm, sum_range_succ, sum_range_one]
    simp only [hahnQCoeff, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, div_one,
      mul_one, pow_one, Nat.choose_one_right, hsub, neg_mul, binomPoly_zero, binomPoly_one, C_1]
    rw [Nat.cast_sub (by omega : w ≤ n), neg_div, map_neg]
    ring
  have hwn : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnw : (n : ℝ) - (w : ℝ) ≠ 0 := by
    have : (w : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : w < n)
    linarith
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  have hA0 : hahnA n w 0 = -((w : ℝ) * ((n : ℝ) - (w : ℝ)) / (n : ℝ)) := by
    rw [hahnA]
    simp only [Nat.cast_zero, sub_zero, mul_zero]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn0, hn1]
  rw [hahnQNorm_zero, mul_one, h1, hahnB, hahnC, ite_eq_left rfl, sub_zero, hA0]
  have hc : -((w : ℝ) * ((n : ℝ) - (w : ℝ)) / (n : ℝ)) *
      ((n : ℝ) / ((w : ℝ) * ((n : ℝ) - (w : ℝ)))) = -1 := by
    field_simp [hwn, hnw, hn0]
  rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, hc]
  simp only [map_neg, C_1]
  ring

private theorem hahn_eval_one_denoms_ne_zero {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w)
    (hw : 2 * w ≤ n) :
    (w : ℝ) ≠ 0 ∧ (n : ℝ) - (w : ℝ) ≠ 0 ∧
      (n : ℝ) + 1 - 2 * (k : ℝ) ≠ 0 ∧ (n : ℝ) + 2 - 2 * (k : ℝ) ≠ 0 := by
  have hwnz : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hwn : (w : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : w < n)
  have h2k : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ n)
  exact ⟨hwnz, by linarith, by linarith, by linarith⟩

private theorem hahnQNorm_eval_one_sub_prev {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w)
    (hw : 2 * w ≤ n) :
    (hahnQNorm n w (k - 1)).eval 1 - (hahnQNorm n w k).eval 1 =
      ((n : ℝ) + 2 - 2 * (k : ℝ)) / ((w : ℝ) * ((n : ℝ) - (w : ℝ))) := by
  obtain ⟨hwnz, hnwnz, _, _⟩ := hahn_eval_one_denoms_ne_zero hk1 hk hw
  have hwn : w ≤ n := by omega
  rw [hahnQNorm_eval_one (n := n) (w := w) (k := k - 1) (by omega) hwn,
    hahnQNorm_eval_one (n := n) (w := w) (k := k) (by omega) hwn, Nat.cast_sub hk1, Nat.cast_one]
  field_simp [hwnz, hnwnz]
  ring

private theorem hahnQNorm_eval_one_diff_ne_zero {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w)
    (hw : 2 * w ≤ n) :
    (hahnQNorm n w (k - 1)).eval 1 - (hahnQNorm n w k).eval 1 ≠ 0 := by
  obtain ⟨hwnz, hnwnz, _, hd3⟩ := hahn_eval_one_denoms_ne_zero hk1 hk hw
  rw [hahnQNorm_eval_one_sub_prev hk1 hk hw]
  exact div_ne_zero hd3 (mul_ne_zero hwnz hnwnz)

private theorem hahnQNorm_eval_one_recurrence_lt {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k < w)
    (hw : 2 * w ≤ n) :
    (hahnQNorm n w k).eval 1 =
      hahnA n w k * ((hahnQNorm n w (k + 1)).eval 1 - (hahnQNorm n w k).eval 1) +
        hahnC n w k * ((hahnQNorm n w (k - 1)).eval 1 - (hahnQNorm n w k).eval 1) := by
  obtain ⟨hwnz, hnwnz, hd1, hd3⟩ := hahn_eval_one_denoms_ne_zero hk1 hk.le hw
  have hq1 := hahnQNorm_eval_one (n := n) (w := w) (k := k) (by omega) (by omega)
  have hd2 : (n : ℝ) - 2 * (k : ℝ) ≠ 0 := by
    have : 2 * (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 * k < n)
    linarith
  have hdiff1 : (hahnQNorm n w (k + 1)).eval 1 - (hahnQNorm n w k).eval 1 =
      -(((n : ℝ) - 2 * (k : ℝ)) / ((w : ℝ) * ((n : ℝ) - (w : ℝ)))) := by
    have h := hahnQNorm_eval_one_sub_prev (n := n) (w := w) (k := k + 1) (by omega) hk hw
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
    linear_combination -h
  have hdiff2 := hahnQNorm_eval_one_sub_prev hk1 hk.le hw
  have htermA : hahnA n w k * ((hahnQNorm n w (k + 1)).eval 1 - (hahnQNorm n w k).eval 1) =
      ((n : ℝ) + 1 - (k : ℝ)) * ((w : ℝ) - (k : ℝ)) * ((n : ℝ) - (w : ℝ) - (k : ℝ)) /
        (((n : ℝ) + 1 - 2 * (k : ℝ)) * ((w : ℝ) * ((n : ℝ) - (w : ℝ)))) := by
    rw [hahnA, hdiff1, neg_div, neg_mul_neg, div_mul_div_comm]
    have hden : ((n : ℝ) + 1 - 2 * (k : ℝ)) * ((n : ℝ) - 2 * (k : ℝ)) *
        ((w : ℝ) * ((n : ℝ) - (w : ℝ))) =
        (((n : ℝ) + 1 - 2 * (k : ℝ)) * ((w : ℝ) * ((n : ℝ) - (w : ℝ)))) *
          ((n : ℝ) - 2 * (k : ℝ)) := by ring
    rw [hden, mul_div_mul_right _ _ hd2]
  have htermC : hahnC n w k * ((hahnQNorm n w (k - 1)).eval 1 - (hahnQNorm n w k).eval 1) =
      -((k : ℝ) * ((w : ℝ) - (k : ℝ) + 1) * ((n : ℝ) - (w : ℝ) - (k : ℝ) + 1)) /
        (((n : ℝ) + 1 - 2 * (k : ℝ)) * ((w : ℝ) * ((n : ℝ) - (w : ℝ)))) := by
    rw [hahnC, ite_eq_right (by omega), hdiff2, div_mul_div_comm]
    have hnum : -((k : ℝ) * ((w : ℝ) - (k : ℝ) + 1) * ((n : ℝ) - (w : ℝ) - (k : ℝ) + 1)) *
        ((n : ℝ) + 2 - 2 * (k : ℝ)) =
        -(((k : ℝ) * ((w : ℝ) - (k : ℝ) + 1) * ((n : ℝ) - (w : ℝ) - (k : ℝ) + 1)) *
          ((n : ℝ) + 2 - 2 * (k : ℝ))) := by ring
    have hden : ((n : ℝ) + 2 - 2 * (k : ℝ)) * ((n : ℝ) + 1 - 2 * (k : ℝ)) *
        ((w : ℝ) * ((n : ℝ) - (w : ℝ))) =
        (((n : ℝ) + 1 - 2 * (k : ℝ)) * ((w : ℝ) * ((n : ℝ) - (w : ℝ)))) *
          ((n : ℝ) + 2 - 2 * (k : ℝ)) := by ring
    rw [hnum, hden, neg_div, neg_div, mul_div_mul_right _ _ hd3]
  rw [htermA, htermC, hq1, ← add_div]
  rw [eq_div_iff (mul_ne_zero hd1 (mul_ne_zero hwnz hnwnz))]
  field_simp [hwnz, hnwnz]
  ring

private theorem hahnQNorm_eval_one_recurrence_top {n w : ℕ} (hw1 : 1 ≤ w) (hw : 2 * w ≤ n) :
    (hahnQNorm n w w).eval 1 =
      hahnC n w w * ((hahnQNorm n w (w - 1)).eval 1 - (hahnQNorm n w w).eval 1) := by
  obtain ⟨hwnz, hnwnz, hd1, hd3⟩ := hahn_eval_one_denoms_ne_zero hw1 le_rfl hw
  have hq1 := hahnQNorm_eval_one (n := n) (w := w) (k := w) (by omega) (by omega)
  have hCw : hahnC n w w = -(w : ℝ) / ((n : ℝ) + 2 - 2 * (w : ℝ)) := by
    rw [hahnC, ite_eq_right (by omega), neg_div, neg_div]
    congr 1
    have hnum : (w : ℝ) * ((w : ℝ) - (w : ℝ) + 1) * ((n : ℝ) - (w : ℝ) - (w : ℝ) + 1) =
        (w : ℝ) * ((n : ℝ) + 1 - 2 * (w : ℝ)) := by ring
    rw [hnum, mul_div_mul_right _ _ hd1]
  rw [hCw, hahnQNorm_eval_one_sub_prev hw1 le_rfl hw, hq1, div_mul_div_comm, neg_mul, neg_div]
  have hden : ((n : ℝ) + 2 - 2 * (w : ℝ)) * ((w : ℝ) * ((n : ℝ) - (w : ℝ))) =
      ((n : ℝ) - (w : ℝ)) * ((w : ℝ) * ((n : ℝ) + 2 - 2 * (w : ℝ))) := by ring
  have hnum : (w : ℝ) * ((n : ℝ) + 2 - 2 * (w : ℝ)) =
      1 * ((w : ℝ) * ((n : ℝ) + 2 - 2 * (w : ℝ))) := by ring
  rw [hnum, hden, mul_div_mul_right _ _ (mul_ne_zero hwnz hd3)]
  field_simp [hwnz, hnwnz]
  ring

private theorem hahnQNorm_three_term {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k < w) (hw : 2 * w ≤ n) :
    X * hahnQNorm n w k =
      C (hahnA n w k) * hahnQNorm n w (k + 1) +
        C (hahnB n w k) * hahnQNorm n w k +
        C (hahnC n w k) * hahnQNorm n w (k - 1) := by
  have hdeg : (X * hahnQNorm n w k).natDegree ≤ k + 1 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X, natDegree_hahnQNorm hk.le hw]
    omega
  obtain ⟨c, hc⟩ := exists_hahnQNorm_linear_comb hw (k + 1) hk (X * hahnQNorm n w k) hdeg
  have hc_zero : ∀ r < k - 1, c r = 0 := by
    intro r hr
    have hinner : ∑ i ∈ range (w + 1),
        hahnWeight n w i * (X * hahnQNorm n w k).eval (i : ℝ) * (hahnQNorm n w r).eval (i : ℝ) =
        c r * ∑ i ∈ range (w + 1), hahnWeight n w i * ((hahnQNorm n w r).eval (i : ℝ)) ^ 2 := by
      have hpt : ∀ i ∈ range (w + 1),
          hahnWeight n w i * (X * hahnQNorm n w k).eval (i : ℝ) * (hahnQNorm n w r).eval (i : ℝ) =
            ∑ m ∈ range (k + 2), c m *
              (hahnWeight n w i * (hahnQNorm n w m).eval (i : ℝ) *
                (hahnQNorm n w r).eval (i : ℝ)) := by
        intro i _
        rw [hc, eval_sum_hahnQNorm, mul_sum, sum_mul]
        refine sum_congr rfl fun m _ => by ring
      rw [sum_congr rfl hpt, sum_comm, sum_eq_single r]
      · rw [← mul_sum]
        congr 1
        exact sum_congr rfl fun i _ => by ring
      · intro m hm hmr
        have hm_w : m ≤ w := by have := mem_range.mp hm; omega
        rw [← mul_sum, sum_hahnWeight_mul_hahnQNorm_ne hm_w (by omega) hw hmr, mul_zero]
      · intro hrnmem; exact absurd (mem_range.mpr (by omega)) hrnmem
    have hzero : ∑ i ∈ range (w + 1),
        hahnWeight n w i * (X * hahnQNorm n w k).eval (i : ℝ) *
          (hahnQNorm n w r).eval (i : ℝ) = 0 := by
      have hdeg_Xr : (X * hahnQNorm n w r).natDegree < k := by
        refine natDegree_mul_le.trans_lt ?_
        rw [natDegree_X, natDegree_hahnQNorm (by omega) hw]
        omega
      have hrearr : ∑ i ∈ range (w + 1),
          hahnWeight n w i * (X * hahnQNorm n w k).eval (i : ℝ) * (hahnQNorm n w r).eval (i : ℝ) =
          ∑ i ∈ range (w + 1),
            hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) *
              (X * hahnQNorm n w r).eval (i : ℝ) :=
        sum_congr rfl fun i _ => by simp only [eval_mul, eval_X]; ring
      rw [hrearr]
      exact sum_hahnWeight_mul_hahnQNorm_mul_poly_eq_zero hk.le hw hdeg_Xr
    rw [hzero] at hinner
    exact (mul_eq_zero.mp hinner.symm).resolve_right
      (sum_hahnWeight_mul_hahnQNorm_sq_pos n w r).ne'
  have h3 : X * hahnQNorm n w k =
      C (c (k + 1)) * hahnQNorm n w (k + 1) + C (c k) * hahnQNorm n w k +
        C (c (k - 1)) * hahnQNorm n w (k - 1) := by
    have hrest : ∑ r ∈ range (k - 1), C (c r) * hahnQNorm n w r = 0 := by
      refine sum_eq_zero fun r hr => ?_
      rw [hc_zero r (mem_range.mp hr), C_0, zero_mul]
    calc X * hahnQNorm n w k
        = ∑ r ∈ range (k + 1 + 1), C (c r) * hahnQNorm n w r := hc
      _ = ∑ r ∈ range (k + 1), C (c r) * hahnQNorm n w r +
            C (c (k + 1)) * hahnQNorm n w (k + 1) := sum_range_succ _ _
      _ = (∑ r ∈ range k, C (c r) * hahnQNorm n w r + C (c k) * hahnQNorm n w k) +
            C (c (k + 1)) * hahnQNorm n w (k + 1) := by rw [sum_range_succ]
      _ = (∑ r ∈ range (k - 1 + 1), C (c r) * hahnQNorm n w r + C (c k) * hahnQNorm n w k) +
            C (c (k + 1)) * hahnQNorm n w (k + 1) := by rw [Nat.sub_add_cancel hk1]
      _ = ((∑ r ∈ range (k - 1), C (c r) * hahnQNorm n w r +
            C (c (k - 1)) * hahnQNorm n w (k - 1)) + C (c k) * hahnQNorm n w k) +
            C (c (k + 1)) * hahnQNorm n w (k + 1) := by rw [sum_range_succ]
      _ = _ := by rw [hrest, zero_add]; ring
  have hc_top : c (k + 1) = hahnA n w k := by
    have hXqk_deg : (X * hahnQNorm n w k).natDegree = k + 1 := by
      rw [natDegree_mul X_ne_zero (hahnQNorm_ne_zero hk.le hw), natDegree_X,
        natDegree_hahnQNorm hk.le hw]
      omega
    have hXqk_lc : (X * hahnQNorm n w k).leadingCoeff = (hahnQNorm n w k).leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_X, one_mul]
    have hlo_deg : (C (c k) * hahnQNorm n w k + C (c (k - 1)) * hahnQNorm n w (k - 1)).natDegree <
        k + 1 := by
      refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_hahnQNorm hk.le hw]; omega)
      · exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_hahnQNorm (by omega) hw]; omega)
    have hc_ne : c (k + 1) ≠ 0 := by
      intro hc0
      rw [h3, hc0, C_0, zero_mul, zero_add] at hXqk_deg
      omega
    have hmain_deg : (C (c (k + 1)) * hahnQNorm n w (k + 1)).natDegree = k + 1 := by
      rw [natDegree_C_mul hc_ne, natDegree_hahnQNorm hk hw]
    have hlc_eq : (C (c (k + 1)) * hahnQNorm n w (k + 1)).leadingCoeff =
        (hahnQNorm n w k).leadingCoeff := by
      have h3' : X * hahnQNorm n w k =
          (C (c k) * hahnQNorm n w k + C (c (k - 1)) * hahnQNorm n w (k - 1)) +
            C (c (k + 1)) * hahnQNorm n w (k + 1) := by rw [h3]; ring
      rw [← hXqk_lc, h3', leadingCoeff_add_of_degree_lt]
      exact degree_lt_degree (hlo_deg.trans_eq hmain_deg.symm)
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_hahnQNorm hk hw,
      leadingCoeff_hahnQNorm hk.le hw] at hlc_eq
    have hk1_nz : (k : ℝ) + 1 ≠ 0 := by positivity
    have hd1_nz : (n : ℝ) + 1 - 2 * (k : ℝ) ≠ 0 := by
      have : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ n)
      linarith
    have hd2_nz : (n : ℝ) - 2 * (k : ℝ) ≠ 0 := by
      have : 2 * (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 * k < n)
      linarith
    have hwk1_eq : (w.choose (k + 1) : ℝ) =
        ((w : ℝ) - (k : ℝ)) / ((k : ℝ) + 1) * (w.choose k : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hk1_nz]
      have h := nat_choose_succ_cast w k hk
      linarith
    have hnwk1_eq : ((n - w).choose (k + 1) : ℝ) =
        ((n : ℝ) - (w : ℝ) - (k : ℝ)) / ((k : ℝ) + 1) * ((n - w).choose k : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hk1_nz]
      have h := nat_choose_succ_cast (n - w) k (by omega)
      rw [Nat.cast_sub (by omega : w ≤ n)] at h
      linarith
    have hnk1_eq : ((n - k).choose (k + 1) : ℝ) =
        ((n : ℝ) - 2 * (k : ℝ)) / ((k : ℝ) + 1) * ((n - k).choose k : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hk1_nz]
      have h := nat_choose_succ_cast (n - k) k (by omega)
      rw [Nat.cast_sub (by omega : k ≤ n)] at h
      linarith
    have hn1k_eq : ((n + 1 - k).choose k : ℝ) =
        ((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1 - 2 * (k : ℝ)) * ((n - k).choose k : ℝ) := by
      have h := nat_choose_succ_left_cast (n - k) k (by omega)
      rw [Nat.cast_sub (by omega : k ≤ n), show (n - k + 1) = n + 1 - k by omega] at h
      rw [show (n : ℝ) - (k : ℝ) + 1 - (k : ℝ) = (n : ℝ) + 1 - 2 * (k : ℝ) by ring,
        show (n : ℝ) - (k : ℝ) + 1 = (n : ℝ) + 1 - (k : ℝ) by ring] at h
      rw [div_mul_eq_mul_div, eq_div_iff hd1_nz]
      linarith
    have hwk_nz : (w.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk.le).ne'
    have hnwk_nz : ((n - w).choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hnk_nz : ((n - k).choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hfac_nz : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfac_succ : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; rfl
    have hkpow : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hwnk_nz : (w : ℝ) - (k : ℝ) ≠ 0 := by
      have : (k : ℝ) < (w : ℝ) := by exact_mod_cast hk
      linarith
    have hnwnk_nz : (n : ℝ) - (w : ℝ) - (k : ℝ) ≠ 0 := by
      have : (w : ℝ) + (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : w + k < n)
      linarith
    have hsub_eq : n + 1 - (k + 1) = n - k := by omega
    rw [hsub_eq, hnk1_eq, hwk1_eq, hnwk1_eq, hfac_succ, hn1k_eq, pow_succ] at hlc_eq
    rw [hahnA]
    field_simp [hkpow, hwk_nz, hnwk_nz, hnk_nz, hfac_nz, hk1_nz, hd1_nz, hd2_nz, hwnk_nz, hnwnk_nz]
      at hlc_eq ⊢
    linarith
  have heval0 : c (k + 1) + c k + c (k - 1) = 0 := by
    have h0 := congrArg (eval 0) h3
    simp only [eval_mul, eval_X, eval_add, eval_C, hahnQNorm_eval_zero, mul_one] at h0
    linarith
  have heval1 : (hahnQNorm n w k).eval 1 =
      c (k + 1) * ((hahnQNorm n w (k + 1)).eval 1 - (hahnQNorm n w k).eval 1) +
        c (k - 1) * ((hahnQNorm n w (k - 1)).eval 1 - (hahnQNorm n w k).eval 1) := by
    have h1 := congrArg (eval 1) h3
    simp only [eval_mul, eval_X, one_mul, eval_add, eval_C] at h1
    linear_combination h1 + (hahnQNorm n w k).eval 1 * heval0
  have hid := hahnQNorm_eval_one_recurrence_lt hk1 hk hw
  have hdiff_nz := hahnQNorm_eval_one_diff_ne_zero hk1 hk.le hw
  have hc_bot : c (k - 1) = hahnC n w k := by
    rw [hc_top] at heval1
    have hmul : (c (k - 1) - hahnC n w k) *
        ((hahnQNorm n w (k - 1)).eval 1 - (hahnQNorm n w k).eval 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdiff_nz)
  have hc_mid : c k = hahnB n w k := by
    rw [hahnB]
    linarith
  rw [h3, hc_top, hc_mid, hc_bot]

private theorem sum_hahnWeight (n w : ℕ) (hw : w ≤ n) :
    ∑ i ∈ range (w + 1), hahnWeight n w i = (n.choose w : ℝ) := by
  have hvan := Nat.add_choose_eq w (n - w) w
  rw [Nat.add_sub_of_le hw, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hvan
  have hnat : ∑ i ∈ range (w + 1), w.choose i * (n - w).choose i = n.choose w := by
    rw [hvan, ← sum_range_reflect (fun i => w.choose i * (n - w).choose (w - i)) (w + 1)]
    refine sum_congr rfl fun i hi => ?_
    have hiw : i ≤ w := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hsub : w + 1 - 1 - i = w - i := by omega
    rw [hsub, Nat.sub_sub_self hiw, Nat.choose_symm hiw]
  simpa only [hahnWeight, Nat.cast_sum, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ℝ) hnat

private theorem hahnMult_succ_mul_hahnC {n w k : ℕ} (hk : k < w) (hw : 2 * w ≤ n) :
    hahnMult n (k + 1) * hahnC n w (k + 1) = hahnMult n k * hahnA n w k := by
  have hd1 : (n : ℝ) + 1 - 2 * (k : ℝ) ≠ 0 := by
    have : 2 * (k : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * k < n + 1)
    linarith
  have hd2 : (n : ℝ) - 2 * (k : ℝ) ≠ 0 := by
    have : 2 * (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 * k < n)
    linarith
  have hd3 : (n : ℝ) - 1 - 2 * (k : ℝ) ≠ 0 := by
    have : 2 * (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 < n)
    linarith
  have hk1_nz : (k : ℝ) + 1 ≠ 0 := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [hahnMult, zero_add, one_ne_zero, ↓reduceIte, tsub_self, Nat.choose_one_right,
      Nat.choose_zero_right, Nat.cast_one, hahnC, Nat.cast_zero, sub_zero, mul_one, hahnA,
      mul_zero]
    have hn0 : (n : ℝ) ≠ 0 := by
      have : 0 < n := by omega
      exact Nat.cast_ne_zero.mpr this.ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hnm1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      linarith
    rw [show (n : ℝ) + 2 - 2 = (n : ℝ) by ring,
      show (n : ℝ) + 1 - 2 = (n : ℝ) - 1 by ring, div_mul_eq_div_div, div_mul_eq_div_div]
    field_simp [hn0, hn1, hnm1]
    ring
  · have hnat1 := nat_choose_succ_cast n k (by omega)
    have hnat2 := nat_choose_succ_cast n (k - 1) (by omega)
    rw [Nat.sub_add_cancel hkpos] at hnat2
    have hn1k : (n : ℝ) + 1 - (k : ℝ) ≠ 0 := by
      have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
      linarith
    have hm1 : hahnMult n k =
        ((n : ℝ) + 1 - 2 * (k : ℝ)) / ((n : ℝ) + 1 - (k : ℝ)) * (n.choose k : ℝ) := by
      rw [hahnMult, ite_eq_right (by omega)]
      have hkm1 : (n.choose (k - 1) : ℝ) =
          (k : ℝ) / ((n : ℝ) + 1 - (k : ℝ)) * (n.choose k : ℝ) := by
        rw [Nat.cast_sub hkpos, Nat.cast_one] at hnat2
        rw [div_mul_eq_mul_div, eq_div_iff hn1k]
        linarith
      rw [hkm1]
      field_simp [hn1k]
      ring
    have hm2 : hahnMult n (k + 1) =
        ((n : ℝ) - 1 - 2 * (k : ℝ)) / ((k : ℝ) + 1) * (n.choose k : ℝ) := by
      rw [hahnMult, ite_eq_right (by omega), Nat.add_sub_cancel]
      have hk1eq : (n.choose (k + 1) : ℝ) =
          ((n : ℝ) - (k : ℝ)) / ((k : ℝ) + 1) * (n.choose k : ℝ) := by
        rw [div_mul_eq_mul_div, eq_div_iff hk1_nz]
        linarith
      rw [hk1eq]
      field_simp [hk1_nz]
      ring
    rw [hm1, hm2, hahnC, ite_eq_right (by omega), hahnA]
    push_cast
    rw [show (n : ℝ) + 2 - 2 * ((k : ℝ) + 1) = (n : ℝ) - 2 * (k : ℝ) by ring,
      show (n : ℝ) + 1 - 2 * ((k : ℝ) + 1) = (n : ℝ) - 1 - 2 * (k : ℝ) by ring,
      show (w : ℝ) - ((k : ℝ) + 1) + 1 = (w : ℝ) - (k : ℝ) by ring,
      show (n : ℝ) - (w : ℝ) - ((k : ℝ) + 1) + 1 = (n : ℝ) - (w : ℝ) - (k : ℝ) by ring]
    field_simp [hk1_nz, hd1, hd2, hd3, hn1k]

private theorem sum_hahnWeight_mul_X_mul_hahnQNorm_eq_hahnC_mul_sq {n w k : ℕ} (hk : k < w)
    (hw : 2 * w ≤ n) :
    ∑ i ∈ range (w + 1),
        hahnWeight n w i * ((i : ℝ) * (hahnQNorm n w k).eval (i : ℝ)) *
          (hahnQNorm n w (k + 1)).eval (i : ℝ) =
      hahnC n w (k + 1) *
        ∑ i ∈ range (w + 1), hahnWeight n w i * ((hahnQNorm n w k).eval (i : ℝ)) ^ 2 := by
  by_cases hk1_lt : k + 1 < w
  · have h3 := hahnQNorm_three_term (Nat.succ_pos k) hk1_lt hw
    have hpt : ∀ i ∈ range (w + 1),
        hahnWeight n w i * ((i : ℝ) * (hahnQNorm n w k).eval (i : ℝ)) *
            (hahnQNorm n w (k + 1)).eval (i : ℝ) =
          hahnA n w (k + 1) *
              (hahnWeight n w i * (hahnQNorm n w (k + 2)).eval (i : ℝ) *
                (hahnQNorm n w k).eval (i : ℝ)) +
            hahnB n w (k + 1) *
              (hahnWeight n w i * (hahnQNorm n w (k + 1)).eval (i : ℝ) *
                (hahnQNorm n w k).eval (i : ℝ)) +
            hahnC n w (k + 1) * (hahnWeight n w i * ((hahnQNorm n w k).eval (i : ℝ)) ^ 2) := by
      intro i _
      have hi := congrArg (eval (i : ℝ)) h3
      rw [Nat.succ_eq_add_one] at hi
      simp only [eval_mul, eval_X, eval_add, eval_C] at hi
      rw [show (k + 1 + 1) = k + 2 by omega, Nat.add_sub_cancel] at hi
      calc hahnWeight n w i * ((i : ℝ) * (hahnQNorm n w k).eval (i : ℝ)) *
            (hahnQNorm n w (k + 1)).eval (i : ℝ)
          = hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) *
              ((i : ℝ) * (hahnQNorm n w (k + 1)).eval (i : ℝ)) := by ring
        _ = hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) * _ := by rw [hi]
        _ = _ := by ring
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      sum_hahnWeight_mul_hahnQNorm_ne hk1_lt hk.le hw (by omega),
      sum_hahnWeight_mul_hahnQNorm_ne hk hk.le hw (by omega)]
    ring
  · have hkw : k + 1 = w := by omega
    let V : Polynomial ℝ := ∏ r ∈ range (w + 1), (X - C (r : ℝ))
    have hV_eval : ∀ i ∈ range (w + 1), V.eval (i : ℝ) = 0 := fun i hi => by
      dsimp only [V]
      rw [eval_prod]
      exact prod_eq_zero hi (by simp)
    have hV_deg : V.natDegree = w + 1 := by
      dsimp only [V]
      have hnzV : ∀ r ∈ range (w + 1), X - C (r : ℝ) ≠ 0 := fun r _ => X_sub_C_ne_zero (r : ℝ)
      have hdeg1 : ∀ r : ℕ, (X - C (r : ℝ)).natDegree = 1 :=
        fun r => natDegree_X_sub_C (r : ℝ)
      rw [Polynomial.natDegree_prod _ _ hnzV,
        sum_congr rfl fun r _ => hdeg1 r, sum_const, card_range, smul_eq_mul, mul_one]
    have hV_lc : V.leadingCoeff = 1 :=
      (monic_prod_of_monic (range (w + 1)) (fun r => X - C (r : ℝ))
        fun r _ => monic_X_sub_C (r : ℝ)).leadingCoeff
    let P : Polynomial ℝ := X * hahnQNorm n w w - C (hahnQNorm n w w).leadingCoeff * V
    have hP_deg : P.natDegree ≤ w := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
      have hXqw_deg : (X * hahnQNorm n w w).natDegree = w + 1 := by
        rw [natDegree_mul X_ne_zero (hahnQNorm_ne_zero le_rfl hw), natDegree_X,
          natDegree_hahnQNorm le_rfl hw]
        omega
      have hcV_deg : (C (hahnQNorm n w w).leadingCoeff * V).natDegree = w + 1 := by
        rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr (hahnQNorm_ne_zero le_rfl hw)), hV_deg]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with hEq | hgt
      · rw [← hEq]
        simp only [P, coeff_sub, coeff_C_mul]
        have h1 : (X * hahnQNorm n w w).coeff (w + 1) = (hahnQNorm n w w).leadingCoeff := by
          rw [← hXqw_deg, coeff_natDegree, leadingCoeff_mul, leadingCoeff_X, one_mul]
        have h2 : V.coeff (w + 1) = 1 := by
          rw [← hV_deg, coeff_natDegree, hV_lc]
        rw [h1, h2, mul_one, sub_self]
      · have h1 : (X * hahnQNorm n w w).coeff N = 0 :=
          coeff_eq_zero_of_natDegree_lt (hXqw_deg.symm ▸ hgt)
        have h2 : (C (hahnQNorm n w w).leadingCoeff * V).coeff N = 0 :=
          coeff_eq_zero_of_natDegree_lt (hcV_deg.symm ▸ hgt)
        simp [P, h1, h2]
    obtain ⟨d, hd⟩ := exists_hahnQNorm_linear_comb hw w le_rfl P hP_deg
    have hP_eval : ∀ i ∈ range (w + 1),
        P.eval (i : ℝ) = (i : ℝ) * (hahnQNorm n w w).eval (i : ℝ) := fun i hi => by
      simp [P, hV_eval i hi]
    have hd_zero : ∀ r < k, d r = 0 := by
      intro r hr
      have hinner : ∑ i ∈ range (w + 1),
          hahnWeight n w i * P.eval (i : ℝ) * (hahnQNorm n w r).eval (i : ℝ) =
          d r * ∑ i ∈ range (w + 1), hahnWeight n w i * ((hahnQNorm n w r).eval (i : ℝ)) ^ 2 := by
        have hpt : ∀ i ∈ range (w + 1),
            hahnWeight n w i * P.eval (i : ℝ) * (hahnQNorm n w r).eval (i : ℝ) =
              ∑ m ∈ range (w + 1), d m *
                (hahnWeight n w i * (hahnQNorm n w m).eval (i : ℝ) *
                  (hahnQNorm n w r).eval (i : ℝ)) := by
          intro i _
          rw [hd, eval_sum_hahnQNorm, mul_sum, sum_mul]
          refine sum_congr rfl fun m _ => by ring
        rw [sum_congr rfl hpt, sum_comm, sum_eq_single r]
        · rw [← mul_sum]
          congr 1
          exact sum_congr rfl fun i _ => by ring
        · intro m hm hmr
          have hm_w : m ≤ w := Nat.lt_succ_iff.mp (mem_range.mp hm)
          rw [← mul_sum, sum_hahnWeight_mul_hahnQNorm_ne hm_w (by omega) hw hmr, mul_zero]
        · intro hrnmem; exact absurd (mem_range.mpr (by omega)) hrnmem
      have hzero : ∑ i ∈ range (w + 1),
          hahnWeight n w i * P.eval (i : ℝ) * (hahnQNorm n w r).eval (i : ℝ) = 0 := by
        have hdeg_Xr : (X * hahnQNorm n w r).natDegree < w := by
          refine natDegree_mul_le.trans_lt ?_
          rw [natDegree_X, natDegree_hahnQNorm (by omega) hw]
          omega
        have hrearr : ∑ i ∈ range (w + 1),
            hahnWeight n w i * P.eval (i : ℝ) * (hahnQNorm n w r).eval (i : ℝ) =
            ∑ i ∈ range (w + 1),
              hahnWeight n w i * (hahnQNorm n w w).eval (i : ℝ) *
                (X * hahnQNorm n w r).eval (i : ℝ) :=
          sum_congr rfl fun i hi => by
            rw [hP_eval i hi, eval_mul, eval_X]
            ring
        rw [hrearr]
        exact sum_hahnWeight_mul_hahnQNorm_mul_poly_eq_zero le_rfl hw hdeg_Xr
      rw [hzero] at hinner
      exact (mul_eq_zero.mp hinner.symm).resolve_right
        (sum_hahnWeight_mul_hahnQNorm_sq_pos n w r).ne'
    have hP_two : ∀ i ∈ range (w + 1),
        (i : ℝ) * (hahnQNorm n w w).eval (i : ℝ) =
          d w * (hahnQNorm n w w).eval (i : ℝ) + d k * (hahnQNorm n w k).eval (i : ℝ) := by
      intro i hi
      rw [← hP_eval i hi, hd, eval_sum_hahnQNorm, sum_range_succ,
        show range w = range (k + 1) by rw [hkw], sum_range_succ]
      have hrest : ∑ r ∈ range k, d r * (hahnQNorm n w r).eval (i : ℝ) = 0 := by
        refine sum_eq_zero fun r hr => ?_
        rw [hd_zero r (mem_range.mp hr), zero_mul]
      rw [hrest, zero_add]
      ring
    have hd0 : d w + d k = 0 := by
      have h0 := hP_two 0 (mem_range.mpr (Nat.succ_pos w))
      simp only [Nat.cast_zero, hahnQNorm_eval_zero, mul_one] at h0
      linarith
    have hd1 : (hahnQNorm n w w).eval 1 =
        d k * ((hahnQNorm n w k).eval 1 - (hahnQNorm n w w).eval 1) := by
      have h1 := hP_two 1 (mem_range.mpr (by omega))
      simp only [Nat.cast_one, one_mul] at h1
      linear_combination h1 + (hahnQNorm n w w).eval 1 * hd0
    have hid := hahnQNorm_eval_one_recurrence_top (by omega : 1 ≤ w) hw
    have hdiff_nz := hahnQNorm_eval_one_diff_ne_zero (by omega : 1 ≤ w) le_rfl hw
    rw [show w - 1 = k by omega] at hid hdiff_nz
    have hdk : d k = hahnC n w (k + 1) := by
      have hmul : (d k - hahnC n w (k + 1)) *
          ((hahnQNorm n w k).eval 1 - (hahnQNorm n w w).eval 1) = 0 := by
        rw [hkw]
        linarith [hd1, hid]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdiff_nz)
    have hpt : ∀ i ∈ range (w + 1),
        hahnWeight n w i * ((i : ℝ) * (hahnQNorm n w k).eval (i : ℝ)) *
            (hahnQNorm n w (k + 1)).eval (i : ℝ) =
          d w * (hahnWeight n w i * (hahnQNorm n w (k + 1)).eval (i : ℝ) *
              (hahnQNorm n w k).eval (i : ℝ)) +
            hahnC n w (k + 1) * (hahnWeight n w i * ((hahnQNorm n w k).eval (i : ℝ)) ^ 2) := by
      intro i hi
      have h2 := hP_two i hi
      have hq_eq : hahnQNorm n w (k + 1) = hahnQNorm n w w := by rw [hkw]
      rw [← hq_eq, hdk] at h2
      calc hahnWeight n w i * ((i : ℝ) * (hahnQNorm n w k).eval (i : ℝ)) *
            (hahnQNorm n w (k + 1)).eval (i : ℝ)
          = hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) *
              ((i : ℝ) * (hahnQNorm n w (k + 1)).eval (i : ℝ)) := by ring
        _ = hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) * _ := by rw [h2]
        _ = _ := by ring
    rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_hahnWeight_mul_hahnQNorm_ne hk hk.le hw (by omega)]
    ring

theorem sum_hahnWeight_mul_hahnQNorm_sq {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    ∑ i ∈ range (w + 1), hahnWeight n w i * ((hahnQNorm n w k).eval (i : ℝ)) ^ 2 =
      (n.choose w : ℝ) / hahnMult n k := by
  induction k with
  | zero =>
      simp [hahnMult_zero, sum_hahnWeight n w (by omega)]
  | succ k ih =>
      have hk_lt : k < w := hk
      have ih' := ih hk_lt.le
      have hA_ne : hahnA n w k ≠ 0 := (hahnA_neg hk_lt hw).ne
      have hm_ne : hahnMult n k ≠ 0 := (hahnMult_pos (by omega)).ne'
      have hm1_ne : hahnMult n (k + 1) ≠ 0 := (hahnMult_pos (by omega)).ne'
      have hrec : ∀ i ∈ range (w + 1),
          ((i : ℝ) * (hahnQNorm n w k).eval (i : ℝ)) * (hahnQNorm n w (k + 1)).eval (i : ℝ) =
            hahnA n w k * ((hahnQNorm n w (k + 1)).eval (i : ℝ)) ^ 2 +
              hahnB n w k *
                ((hahnQNorm n w k).eval (i : ℝ) * (hahnQNorm n w (k + 1)).eval (i : ℝ)) +
              hahnC n w k *
                ((hahnQNorm n w (k - 1)).eval (i : ℝ) * (hahnQNorm n w (k + 1)).eval (i : ℝ)) := by
        intro i _
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · have h0 := congrArg (eval (i : ℝ)) (hahnQNorm_three_term_zero (by omega) hw)
          simp only [eval_mul, eval_X, eval_add, eval_C] at h0
          rw [h0, hahnC, ite_eq_left rfl, zero_mul, add_zero]
          ring
        · have h0 := congrArg (eval (i : ℝ)) (hahnQNorm_three_term hkpos hk_lt hw)
          simp only [eval_mul, eval_X, eval_add, eval_C] at h0
          rw [h0]
          ring
      have hinner1 :
          ∑ i ∈ range (w + 1), hahnWeight n w i *
              ((i : ℝ) * (hahnQNorm n w k).eval (i : ℝ)) * (hahnQNorm n w (k + 1)).eval (i : ℝ) =
            hahnA n w k * ∑ i ∈ range (w + 1),
              hahnWeight n w i * ((hahnQNorm n w (k + 1)).eval (i : ℝ)) ^ 2 := by
        have hpt : ∀ i ∈ range (w + 1),
            hahnWeight n w i * ((i : ℝ) * (hahnQNorm n w k).eval (i : ℝ)) *
                (hahnQNorm n w (k + 1)).eval (i : ℝ) =
              hahnA n w k * (hahnWeight n w i * ((hahnQNorm n w (k + 1)).eval (i : ℝ)) ^ 2) +
                hahnB n w k *
                  (hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) *
                    (hahnQNorm n w (k + 1)).eval (i : ℝ)) +
                hahnC n w k *
                  (hahnWeight n w i * (hahnQNorm n w (k - 1)).eval (i : ℝ) *
                    (hahnQNorm n w (k + 1)).eval (i : ℝ)) := by
          intro i hi
          have hri := hrec i hi
          linear_combination hahnWeight n w i * hri
        rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
          sum_hahnWeight_mul_hahnQNorm_ne hk_lt.le hk hw (Nat.lt_succ_self k).ne,
          sum_hahnWeight_mul_hahnQNorm_ne (by omega) hk hw (by omega)]
        ring
      have hinner2 := sum_hahnWeight_mul_X_mul_hahnQNorm_eq_hahnC_mul_sq hk_lt hw
      have hsq : hahnA n w k * ∑ i ∈ range (w + 1),
            hahnWeight n w i * ((hahnQNorm n w (k + 1)).eval (i : ℝ)) ^ 2 =
          hahnC n w (k + 1) * ((n.choose w : ℝ) / hahnMult n k) := by
        rw [← hinner1, hinner2, ih']
      have hrel := hahnMult_succ_mul_hahnC hk_lt hw
      have hleft :
          ((∑ i ∈ range (w + 1), hahnWeight n w i * ((hahnQNorm n w (k + 1)).eval (i : ℝ)) ^ 2) *
            hahnMult n (k + 1)) * (hahnA n w k * hahnMult n k) =
          (n.choose w : ℝ) * (hahnA n w k * hahnMult n k) := by
        calc _ = (hahnA n w k * ∑ i ∈ range (w + 1),
                  hahnWeight n w i * ((hahnQNorm n w (k + 1)).eval (i : ℝ)) ^ 2) *
                hahnMult n k * hahnMult n (k + 1) := by ring
          _ = (hahnC n w (k + 1) * ((n.choose w : ℝ) / hahnMult n k)) *
                hahnMult n k * hahnMult n (k + 1) := by rw [hsq]
          _ = (n.choose w : ℝ) * (hahnMult n (k + 1) * hahnC n w (k + 1)) := by
                field_simp [hm_ne]
          _ = (n.choose w : ℝ) * (hahnA n w k * hahnMult n k) := by rw [hrel]; ring
      have hprod_ne : hahnA n w k * hahnMult n k ≠ 0 := mul_ne_zero hA_ne hm_ne
      have hcancel := mul_right_cancel₀ hprod_ne hleft
      rw [eq_div_iff hm1_ne]
      exact hcancel

/-- Normalized Hahn polynomials bundled as a `DiscreteThreeTermFamily w`. -/
private noncomputable def hahnFamily {n w : ℕ} (hw : 2 * w ≤ n) :
    Cslib.ThreeTermOrthogonal.DiscreteThreeTermFamily w where
  poly := hahnQNorm n w
  a := hahnA n w
  b := hahnB n w
  c := hahnC n w
  weight := hahnWeight n w
  dualWeight := hahnMult n
  poly_zero := hahnQNorm_zero n w
  natDegree_poly := fun _ hk => natDegree_hahnQNorm hk hw
  eval_zero_pos := fun k _ => by rw [hahnQNorm_eval_zero]; exact zero_lt_one
  weight_nonneg := fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  weight_zero_pos := by simp [hahnWeight]
  orth_poly := fun hk hQ => sum_hahnWeight_mul_hahnQNorm_mul_poly_eq_zero hk hw hQ
  dualWeight_zero := hahnMult_zero n
  dualWeight_pos := fun _ hk => hahnMult_pos (by omega)
  a_neg := fun _ hk => hahnA_neg hk hw
  c_neg := fun _ hk1 hk => hahnC_neg hk1 hk hw
  three_term_zero := fun hw1 => hahnQNorm_three_term_zero hw1 hw
  three_term := fun _ hk1 hk => hahnQNorm_three_term hk1 hk hw
  dualWeight_mul_c := fun _ hk => hahnMult_succ_mul_hahnC hk hw

private theorem hahnFamily_poly {n w : ℕ} (hw : 2 * w ≤ n) :
    (hahnFamily hw).poly = hahnQNorm n w := rfl

private theorem hahnFamily_a {n w : ℕ} (hw : 2 * w ≤ n) :
    (hahnFamily hw).a = hahnA n w := rfl

private theorem hahnFamily_b {n w : ℕ} (hw : 2 * w ≤ n) :
    (hahnFamily hw).b = hahnB n w := rfl

private theorem hahnFamily_c {n w : ℕ} (hw : 2 * w ≤ n) :
    (hahnFamily hw).c = hahnC n w := rfl

private theorem hahnFamily_dualWeight {n w : ℕ} (hw : 2 * w ≤ n) :
    (hahnFamily hw).dualWeight = hahnMult n := rfl

theorem hahn_christoffel_darboux {n w t : ℕ} (ht : t < w) (hw : 2 * w ≤ n) (x a : ℝ) :
    (-hahnA n w t) * hahnMult n t *
        ((hahnQNorm n w (t + 1)).eval x * (hahnQNorm n w t).eval a -
          (hahnQNorm n w t).eval x * (hahnQNorm n w (t + 1)).eval a) =
      (a - x) * ∑ k ∈ range (t + 1),
        hahnMult n k * (hahnQNorm n w k).eval x * (hahnQNorm n w k).eval a := by
  simpa only [hahnFamily_poly, hahnFamily_a, hahnFamily_dualWeight] using
    (hahnFamily hw).christoffel_darboux ht x a

end HahnPolynomials

/-! ### Johnson association scheme, dual idempotency, and Delsarte LP for constant-weight codes -/

section JohnsonAssociationScheme

open Matrix

theorem sum_hahnQ_eval_eq {n w i : ℕ} (hi : i ≤ w) (hw : 2 * w ≤ n) :
    ∑ k ∈ range (w + 1), (hahnQ n w k).eval (i : ℝ) =
      if i = 0 then (n.choose w : ℝ) else 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [ite_eq_left rfl]
    have hsum : ∑ k ∈ range (w + 1), (hahnQ n w k).eval ((0 : ℕ) : ℝ) =
        ∑ k ∈ range (w + 1), hahnMult n k :=
      sum_congr rfl fun k _ => by simp [hahnQ_eval_zero]
    rw [hsum, sum_hahnMult]
  · rw [ite_eq_right hipos.ne']
    have hC_pos : (0 : ℝ) < (n.choose w : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    let U : Matrix (Fin (w + 1)) (Fin (w + 1)) ℝ := Matrix.of fun a k =>
      Real.sqrt (hahnWeight n w a) *
        Real.sqrt (hahnMult n k / (n.choose w : ℝ)) *
        (hahnQNorm n w k).eval ((a : ℕ) : ℝ)
    have hUTU : Uᵀ * U = 1 := by
      ext k ℓ
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hterm : ∑ a : Fin (w + 1), Uᵀ k a * U a ℓ =
          (Real.sqrt (hahnMult n k / (n.choose w : ℝ)) *
            Real.sqrt (hahnMult n ℓ / (n.choose w : ℝ))) *
            ∑ a : Fin (w + 1), hahnWeight n w (a : ℕ) *
              (hahnQNorm n w (k : ℕ)).eval ((a : ℕ) : ℝ) *
              (hahnQNorm n w (ℓ : ℕ)).eval ((a : ℕ) : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        have hwa : 0 ≤ hahnWeight n w (a : ℕ) :=
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        simp only [Matrix.transpose_apply, U, Matrix.of_apply]
        calc (Real.sqrt (hahnWeight n w (a : ℕ)) *
                Real.sqrt (hahnMult n (k : ℕ) / (n.choose w : ℝ)) *
                (hahnQNorm n w (k : ℕ)).eval ((a : ℕ) : ℝ)) *
              (Real.sqrt (hahnWeight n w (a : ℕ)) *
                Real.sqrt (hahnMult n (ℓ : ℕ) / (n.choose w : ℝ)) *
                (hahnQNorm n w (ℓ : ℕ)).eval ((a : ℕ) : ℝ))
            = (Real.sqrt (hahnMult n (k : ℕ) / (n.choose w : ℝ)) *
                Real.sqrt (hahnMult n (ℓ : ℕ) / (n.choose w : ℝ))) *
                ((Real.sqrt (hahnWeight n w (a : ℕ)) * Real.sqrt (hahnWeight n w (a : ℕ))) *
                  (hahnQNorm n w (k : ℕ)).eval ((a : ℕ) : ℝ) *
                  (hahnQNorm n w (ℓ : ℕ)).eval ((a : ℕ) : ℝ)) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hwa]
      rw [hterm, Fin.sum_univ_eq_sum_range (fun a : ℕ => hahnWeight n w a *
        (hahnQNorm n w (k : ℕ)).eval (a : ℝ) * (hahnQNorm n w (ℓ : ℕ)).eval (a : ℝ))]
      by_cases hkℓ : (k : ℕ) = (ℓ : ℕ)
      · have hkeq : k = ℓ := Fin.ext hkℓ
        subst hkeq
        rw [ite_eq_left rfl]
        have hm_pos : 0 < hahnMult n (k : ℕ) := hahnMult_pos (by omega)
        have hdiv_nn : 0 ≤ hahnMult n (k : ℕ) / (n.choose w : ℝ) :=
          div_nonneg hm_pos.le hC_pos.le
        simp_rw [mul_assoc, ← sq]
        rw [← mul_assoc, Real.mul_self_sqrt hdiv_nn,
          sum_hahnWeight_mul_hahnQNorm_sq (Nat.lt_succ_iff.mp k.isLt) hw]
        field_simp [hm_pos.ne', hC_pos.ne']
      · rw [ite_eq_right fun heq => hkℓ (congrArg Fin.val heq),
          sum_hahnWeight_mul_hahnQNorm_ne (Nat.lt_succ_iff.mp k.isLt)
            (Nat.lt_succ_iff.mp ℓ.isLt) hw hkℓ,
          mul_zero]
    have hUUT : U * Uᵀ = 1 := mul_eq_one_comm.mp hUTU
    have hent := congrFun (congrFun hUUT ⟨i, Nat.lt_succ_of_le hi⟩) ⟨0, Nat.succ_pos w⟩
    have hne : (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (w + 1)) ≠ ⟨0, Nat.succ_pos w⟩ := by
      intro h
      exact hipos.ne' (congrArg Fin.val h)
    rw [Matrix.mul_apply, Matrix.one_apply_ne hne] at hent
    have hent' : (Real.sqrt (hahnWeight n w i) / (n.choose w : ℝ)) *
        ∑ k : Fin (w + 1), (hahnQ n w (k : ℕ)).eval (i : ℝ) = 0 := by
      rw [← hent, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have hkt : (k : ℕ) ≤ w := Nat.lt_succ_iff.mp k.isLt
      have hknz : 0 ≤ hahnMult n (k : ℕ) / (n.choose w : ℝ) :=
        div_nonneg (hahnMult_pos (by omega)).le hC_pos.le
      simp only [Matrix.transpose_apply, U, Matrix.of_apply, Nat.cast_zero,
        hahnQNorm_eval_zero, mul_one, hahnQ, eval_mul, eval_C]
      have hw0 : hahnWeight n w 0 = 1 := by simp [hahnWeight]
      rw [hw0, Real.sqrt_one, one_mul]
      calc (Real.sqrt (hahnWeight n w i) / (n.choose w : ℝ)) *
            (hahnMult n (k : ℕ) * (hahnQNorm n w (k : ℕ)).eval (i : ℝ))
          = Real.sqrt (hahnWeight n w i) *
              (hahnMult n (k : ℕ) / (n.choose w : ℝ)) *
              (hahnQNorm n w (k : ℕ)).eval (i : ℝ) := by ring
        _ = Real.sqrt (hahnWeight n w i) *
              (Real.sqrt (hahnMult n (k : ℕ) / (n.choose w : ℝ)) *
                Real.sqrt (hahnMult n (k : ℕ) / (n.choose w : ℝ))) *
              (hahnQNorm n w (k : ℕ)).eval (i : ℝ) := by rw [Real.mul_self_sqrt hknz]
        _ = _ := by ring
    have hwi_pos : 0 < hahnWeight n w i := by
      have h1 : 0 < w.choose i := Nat.choose_pos hi
      have h2 : 0 < (n - w).choose i := Nat.choose_pos (by omega)
      exact mul_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr h2)
    have hfac_ne : Real.sqrt (hahnWeight n w i) / (n.choose w : ℝ) ≠ 0 :=
      div_ne_zero (Real.sqrt_pos.mpr hwi_pos).ne' hC_pos.ne'
    have hsum0 := (mul_eq_zero.mp hent').resolve_left hfac_ne
    rwa [Fin.sum_univ_eq_sum_range (fun k : ℕ => (hahnQ n w k).eval (i : ℝ))] at hsum0

private abbrev JVertex (n w : ℕ) : Type :=
  {A : Finset (Fin n) // A.card = w}

private noncomputable def johnsonNbr (n w : ℕ) : Matrix (JVertex n w) (JVertex n w) ℝ :=
  fun A B => if w - #(A.val ∩ B.val) = 1 then 1 else 0

private noncomputable def hahnMat (n w k : ℕ) : Matrix (JVertex n w) (JVertex n w) ℝ :=
  fun A B => (hahnQ n w k).eval (((w - #(A.val ∩ B.val) : ℕ) : ℝ))

private theorem johnsonNbr_transpose (n w : ℕ) : (johnsonNbr n w)ᵀ = johnsonNbr n w := by
  ext A B
  simp [johnsonNbr, inter_comm]

private theorem hahnMat_transpose (n w k : ℕ) : (hahnMat n w k)ᵀ = hahnMat n w k := by
  ext A B
  simp [hahnMat, inter_comm]

private theorem johnsonNbr_eval_sum {n w : ℕ} (hw : 2 * w ≤ n) (A B : JVertex n w)
    (p : Polynomial ℝ) :
    ∑ C : JVertex n w, johnsonNbr n w A C * p.eval (((w - #(C.val ∩ B.val) : ℕ) : ℝ)) =
      (johnsonDiffOp n w p).eval (((w - #(A.val ∩ B.val) : ℕ) : ℝ)) := by
  let i : ℕ := w - #(A.val ∩ B.val)
  have hi_le : i ≤ w := Nat.sub_le _ _
  have hcard_inter : #(A.val ∩ B.val) = w - i := by
    have hle : #(A.val ∩ B.val) ≤ w := (card_le_card inter_subset_left).trans_eq A.property
    omega
  have hT : ∑ C : JVertex n w, johnsonNbr n w A C * p.eval (((w - #(C.val ∩ B.val) : ℕ) : ℝ)) =
      ∑ C ∈ (univ.filter fun C : JVertex n w => w - #(A.val ∩ C.val) = 1),
        p.eval (((w - #(C.val ∩ B.val) : ℕ) : ℝ)) := by
    rw [sum_filter]
    refine sum_congr rfl fun C _ => ?_
    simp [johnsonNbr]
  have hswap_card : ∀ {b c : Fin n}, b ∈ A.val → c ∉ A.val →
      (insert c (A.val.erase b)).card = w := fun {b c} hb hc => by
    have hnot : c ∉ A.val.erase b := fun h => hc (mem_of_mem_erase h)
    have hpos : 1 ≤ w := by
      rw [← A.property]
      exact card_pos.mpr ⟨b, hb⟩
    rw [card_insert_of_notMem hnot, card_erase_of_mem hb, A.property]
    omega
  have hswap_inter : ∀ {b c : Fin n}, b ∈ A.val → c ∉ A.val →
      A.val ∩ insert c (A.val.erase b) = A.val.erase b := fun {b c} _ hc => by
    ext x
    simp only [mem_inter, mem_insert, mem_erase]
    constructor
    · rintro ⟨hxA, rfl | hx⟩
      · exact absurd hxA hc
      · exact hx
    · rintro ⟨hxb, hxA⟩
      exact ⟨hxA, Or.inr ⟨hxb, hxA⟩⟩
  have hbij :
      ∑ C ∈ (univ.filter fun C : JVertex n w => w - #(A.val ∩ C.val) = 1),
          p.eval (((w - #(C.val ∩ B.val) : ℕ) : ℝ)) =
        ∑ q ∈ A.val ×ˢ (univ \ A.val),
          p.eval (((w - #((insert q.2 (A.val.erase q.1)) ∩ B.val) : ℕ) : ℝ)) := by
    symm
    refine Finset.sum_bij
      (fun q hq =>
        let hqb := (mem_product.mp hq).1
        let hqc := (mem_sdiff.mp (mem_product.mp hq).2).2
        (⟨insert q.2 (A.val.erase q.1), hswap_card hqb hqc⟩ : JVertex n w))
      (fun q hq => by
        have hqb := (mem_product.mp hq).1
        have hqc := (mem_sdiff.mp (mem_product.mp hq).2).2
        simp only [mem_filter, mem_univ, true_and]
        rw [hswap_inter hqb hqc, card_erase_of_mem hqb, A.property]
        have hpos : 1 ≤ w := by
          rw [← A.property]
          exact card_pos.mpr ⟨q.1, hqb⟩
        omega)
      (fun q₁ hq₁ q₂ hq₂ heq => by
        have h1b := (mem_product.mp hq₁).1
        have h1c := (mem_sdiff.mp (mem_product.mp hq₁).2).2
        have h2b := (mem_product.mp hq₂).1
        have h2c := (mem_sdiff.mp (mem_product.mp hq₂).2).2
        have hset : insert q₁.2 (A.val.erase q₁.1) = insert q₂.2 (A.val.erase q₂.1) :=
          congrArg Subtype.val heq
        have hinter : A.val.erase q₁.1 = A.val.erase q₂.1 := by
          rw [← hswap_inter h1b h1c, ← hswap_inter h2b h2c, hset]
        have hbq : q₁.1 = q₂.1 := by
          by_contra hne
          have hmem : q₁.1 ∈ A.val.erase q₂.1 := mem_erase.mpr ⟨hne, h1b⟩
          rw [← hinter] at hmem
          exact (mem_erase.mp hmem).1 rfl
        have hsdiff : ({q₁.2} : Finset (Fin n)) = {q₂.2} := by
          have hs : ∀ {b c : Fin n}, c ∉ A.val → insert c (A.val.erase b) \ A.val = {c} :=
            fun {b c} hc => by
              ext x
              simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
              constructor
              · rintro ⟨rfl | ⟨_, hxA⟩, hxnA⟩
                · rfl
                · exact absurd hxA hxnA
              · rintro rfl
                exact ⟨Or.inl rfl, hc⟩
          rw [← hs h1c, ← hs h2c, hset]
        have hcq : q₁.2 = q₂.2 := singleton_injective hsdiff
        exact Prod.ext hbq hcq)
      (fun C hC => by
        have hC1 : w - #(A.val ∩ C.val) = 1 := (mem_filter.mp hC).2
        have hle : #(A.val ∩ C.val) ≤ w := (card_le_card inter_subset_left).trans_eq A.property
        have hinter_eq : #(A.val ∩ C.val) = w - 1 := by omega
        have hw1 : 1 ≤ w := by omega
        have hsAC : #(A.val \ C.val) = 1 := by
          have h := card_sdiff_add_card_inter A.val C.val
          rw [A.property, hinter_eq] at h
          omega
        have hsCA : #(C.val \ A.val) = 1 := by
          have h := card_sdiff_add_card_inter C.val A.val
          rw [C.property, inter_comm C.val A.val, hinter_eq] at h
          omega
        obtain ⟨b, hb_eq⟩ := card_eq_one.mp hsAC
        obtain ⟨c, hc_eq⟩ := card_eq_one.mp hsCA
        have hbmem : b ∈ A.val \ C.val := by rw [hb_eq]; exact mem_singleton_self b
        have hcmem : c ∈ C.val \ A.val := by rw [hc_eq]; exact mem_singleton_self c
        have hqmem : (b, c) ∈ A.val ×ˢ (univ \ A.val) :=
          mem_product.mpr ⟨(mem_sdiff.mp hbmem).1,
            mem_sdiff.mpr ⟨mem_univ c, (mem_sdiff.mp hcmem).2⟩⟩
        refine ⟨(b, c), hqmem, Subtype.ext ?_⟩
        ext x
        simp only [mem_insert, mem_erase]
        constructor
        · rintro (rfl | ⟨_, hxA⟩)
          · exact (mem_sdiff.mp hcmem).1
          · by_contra hxC
            have hxs : x ∈ A.val \ C.val := mem_sdiff.mpr ⟨hxA, hxC⟩
            rw [hb_eq, mem_singleton] at hxs
            contradiction
        · intro hxC
          by_cases hxA : x ∈ A.val
          · refine Or.inr ⟨?_, hxA⟩
            rintro rfl
            exact (mem_sdiff.mp hbmem).2 hxC
          · have hxs : x ∈ C.val \ A.val := mem_sdiff.mpr ⟨hxC, hxA⟩
            rw [hc_eq, mem_singleton] at hxs
            exact Or.inl hxs)
      (fun q hq => rfl)
  rw [hT, hbij, sum_product]
  have hA_part : A.val = (A.val ∩ B.val) ∪ (A.val \ B.val) := by
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  have hA_disj : Disjoint (A.val ∩ B.val) (A.val \ B.val) := by
    rw [disjoint_left]
    intro x hx1 hx2
    exact (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).2
  have hU_part : univ \ A.val = (B.val \ A.val) ∪ (univ \ (A.val ∪ B.val)) := by
    ext x
    simp only [mem_sdiff, mem_univ, mem_union]
    tauto
  have hU_disj : Disjoint (B.val \ A.val) (univ \ (A.val ∪ B.val)) := by
    rw [disjoint_left]
    intro x hx1 hx2
    exact (mem_sdiff.mp hx2).2 (mem_union_right _ (mem_sdiff.mp hx1).1)
  have hinner_split : ∀ b : Fin n,
      ∑ c ∈ univ \ A.val, p.eval (((w - #((insert c (A.val.erase b)) ∩ B.val) : ℕ) : ℝ)) =
        (∑ c ∈ B.val \ A.val, p.eval (((w - #((insert c (A.val.erase b)) ∩ B.val) : ℕ) : ℝ))) +
          ∑ c ∈ univ \ (A.val ∪ B.val),
            p.eval (((w - #((insert c (A.val.erase b)) ∩ B.val) : ℕ) : ℝ)) := fun b => by
    rw [hU_part, sum_union hU_disj]
  have hsplit_dom : ∀ g : Fin n → ℝ,
      ∑ b ∈ A.val, g b = ∑ b ∈ A.val ∩ B.val, g b + ∑ b ∈ A.val \ B.val, g b := fun g => by
    rw [← sum_union hA_disj, ← hA_part]
  simp_rw [hinner_split]
  rw [sum_add_distrib, hsplit_dom, hsplit_dom]
  have hc1 : #(A.val ∩ B.val) = w - i := hcard_inter
  have hc2 : #(A.val \ B.val) = i := by
    have h := card_sdiff_add_card_inter A.val B.val
    rw [A.property, hcard_inter] at h
    omega
  have hc3 : #(B.val \ A.val) = i := by
    have h := card_sdiff_add_card_inter B.val A.val
    rw [B.property, inter_comm B.val A.val, hcard_inter] at h
    omega
  have hc4 : #(univ \ (A.val ∪ B.val)) = n - (w + i) := by
    have h1 := card_sdiff_of_subset (subset_univ (A.val ∪ B.val))
    have h2 := card_inter_add_card_union A.val B.val
    rw [card_univ, Fintype.card_fin] at h1
    rw [A.property, B.property, hcard_inter] at h2
    omega
  have hb_inter : ∀ b c : Fin n,
      (insert c (A.val.erase b)) ∩ B.val =
        if c ∈ B.val then insert c ((A.val ∩ B.val).erase b) else (A.val ∩ B.val).erase b := by
    intro b c
    split_ifs with hcB
    · ext x
      simp only [mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hxb, hxA⟩, hxB⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxb, hxA, hxB⟩
      · rintro (rfl | ⟨hxb, hxA, hxB⟩)
        · exact ⟨Or.inl rfl, hcB⟩
        · exact ⟨Or.inr ⟨hxb, hxA⟩, hxB⟩
    · ext x
      simp only [mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hxb, hxA⟩, hxB⟩
        · exact absurd hxB hcB
        · exact ⟨hxb, hxA, hxB⟩
      · rintro ⟨hxb, hxA, hxB⟩
        exact ⟨Or.inr ⟨hxb, hxA⟩, hxB⟩
  have hwi : w + i ≤ n := by
    have : #(A.val ∪ B.val) ≤ n := by
      calc #(A.val ∪ B.val) ≤ #(univ : Finset (Fin n)) := card_le_univ _
        _ = n := by rw [card_univ, Fintype.card_fin]
    have h2 := card_inter_add_card_union A.val B.val
    rw [A.property, B.property, hcard_inter] at h2
    omega
  have hsum_blk : ∀ (S₁ S₂ : Finset (Fin n)) (v : ℝ),
      (∀ b ∈ S₁, ∀ c ∈ S₂, ((w - #((insert c (A.val.erase b)) ∩ B.val) : ℕ) : ℝ) = v) →
      ∑ b ∈ S₁, ∑ c ∈ S₂, p.eval (((w - #((insert c (A.val.erase b)) ∩ B.val) : ℕ) : ℝ)) =
        (#S₁ : ℝ) * (#S₂ : ℝ) * p.eval v := fun S₁ S₂ v hconst => by
    rw [sum_congr rfl fun b hb => sum_congr rfl fun c hc => by rw [hconst b hb c hc]]
    simp only [sum_const, nsmul_eq_mul]
    ring
  have hblk1 : ∑ b ∈ A.val ∩ B.val, ∑ c ∈ B.val \ A.val,
        p.eval (((w - #((insert c (A.val.erase b)) ∩ B.val) : ℕ) : ℝ)) =
      ((w : ℝ) - (i : ℝ)) * (i : ℝ) * p.eval (i : ℝ) := by
    rw [hsum_blk _ _ (i : ℝ) fun b hb c hc => ?_, hc1, hc3, Nat.cast_sub hi_le]
    have hcB : c ∈ B.val := (mem_sdiff.mp hc).1
    have hcnA : c ∉ A.val := (mem_sdiff.mp hc).2
    have hnot : c ∉ (A.val ∩ B.val).erase b := fun h => hcnA (mem_inter.mp (mem_of_mem_erase h)).1
    rw [hb_inter, ite_eq_left hcB, card_insert_of_notMem hnot, card_erase_of_mem hb, hcard_inter]
    have hpos : 0 < #(A.val ∩ B.val) := card_pos.mpr ⟨b, hb⟩
    exact_mod_cast (by omega : w - (w - i - 1 + 1) = i)
  have hblk2 : ∑ b ∈ A.val \ B.val, ∑ c ∈ B.val \ A.val,
        p.eval (((w - #((insert c (A.val.erase b)) ∩ B.val) : ℕ) : ℝ)) =
      (i : ℝ) ^ 2 * p.eval ((i : ℝ) - 1) := by
    rw [hsum_blk _ _ ((i : ℝ) - 1) fun b hb c hc => ?_, hc2, hc3, sq]
    have hcB : c ∈ B.val := (mem_sdiff.mp hc).1
    have hcnA : c ∉ A.val := (mem_sdiff.mp hc).2
    have hbnAB : b ∉ A.val ∩ B.val := fun h => (mem_sdiff.mp hb).2 (mem_inter.mp h).2
    have hcnAB : c ∉ A.val ∩ B.val := fun h => hcnA (mem_inter.mp h).1
    rw [hb_inter, ite_eq_left hcB, erase_eq_of_notMem hbnAB, card_insert_of_notMem hcnAB,
      hcard_inter]
    have hipos : 1 ≤ i := by
      have hpos : 0 < #(A.val \ B.val) := card_pos.mpr ⟨b, hb⟩
      omega
    rw [show w - (w - i + 1) = i - 1 by omega, Nat.cast_sub hipos, Nat.cast_one]
  have hblk3 : ∑ b ∈ A.val ∩ B.val, ∑ c ∈ univ \ (A.val ∪ B.val),
        p.eval (((w - #((insert c (A.val.erase b)) ∩ B.val) : ℕ) : ℝ)) =
      ((w : ℝ) - (i : ℝ)) * ((n : ℝ) - (w : ℝ) - (i : ℝ)) * p.eval ((i : ℝ) + 1) := by
    rw [hsum_blk _ _ ((i : ℝ) + 1) fun b hb c hc => ?_, hc1, hc4, Nat.cast_sub hi_le,
      Nat.cast_sub hwi, Nat.cast_add]
    · ring
    · have hcnB : c ∉ B.val := fun h => (mem_sdiff.mp hc).2 (mem_union_right _ h)
      rw [hb_inter, ite_eq_right hcnB, card_erase_of_mem hb, hcard_inter]
      have hpos : 0 < #(A.val ∩ B.val) := card_pos.mpr ⟨b, hb⟩
      rw [show w - (w - i - 1) = i + 1 by omega]
      push_cast
      rfl
  have hblk4 : ∑ b ∈ A.val \ B.val, ∑ c ∈ univ \ (A.val ∪ B.val),
        p.eval (((w - #((insert c (A.val.erase b)) ∩ B.val) : ℕ) : ℝ)) =
      (i : ℝ) * ((n : ℝ) - (w : ℝ) - (i : ℝ)) * p.eval (i : ℝ) := by
    rw [hsum_blk _ _ (i : ℝ) fun b hb c hc => ?_, hc2, hc4, Nat.cast_sub hwi, Nat.cast_add]
    · ring
    · have hcnB : c ∉ B.val := fun h => (mem_sdiff.mp hc).2 (mem_union_right _ h)
      have hbnAB : b ∉ A.val ∩ B.val := fun h => (mem_sdiff.mp hb).2 (mem_inter.mp h).2
      rw [hb_inter, ite_eq_right hcnB, erase_eq_of_notMem hbnAB, hcard_inter]
      exact_mod_cast (by omega : w - (w - i) = i)
  rw [hblk1, hblk2, hblk3, hblk4]
  simp only [johnsonDiffOp, eval_add, eval_mul, eval_pow, eval_X, eval_sub, eval_C, eval_ofNat,
    eval_one, eval_comp, Nat.cast_sub (by omega : w ≤ n)]
  ring

private theorem johnsonNbr_mul_hahnMat {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    johnsonNbr n w * hahnMat n w k = johnsonEigenval n w k • hahnMat n w k := by
  ext A B
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  change ∑ C : JVertex n w,
      johnsonNbr n w A C * (hahnQ n w k).eval ((w - #(C.val ∩ B.val) : ℕ) : ℝ) =
    johnsonEigenval n w k * (hahnQ n w k).eval ((w - #(A.val ∩ B.val) : ℕ) : ℝ)
  rw [johnsonNbr_eval_sum hw A B (hahnQ n w k)]
  have heig : johnsonDiffOp n w (hahnQ n w k) = C (johnsonEigenval n w k) * hahnQ n w k := by
    rw [hahnQ, johnsonDiffOp_C_mul, johnsonDiffOp_hahnQNorm hk hw]
    ring
  rw [heig, eval_mul, eval_C]

private theorem hahnMat_mul_eq_zero {n w k ℓ : ℕ} (hk : k ≤ w) (hℓ : ℓ ≤ w) (hw : 2 * w ≤ n)
    (hne : k ≠ ℓ) :
    hahnMat n w k * hahnMat n w ℓ = 0 := by
  have hsymL : hahnMat n w k * johnsonNbr n w = johnsonEigenval n w k • hahnMat n w k := by
    have ht := congrArg Matrix.transpose (johnsonNbr_mul_hahnMat hk hw)
    simpa only [Matrix.transpose_mul, Matrix.transpose_smul, johnsonNbr_transpose,
      hahnMat_transpose] using ht
  have h1 : johnsonEigenval n w k • (hahnMat n w k * hahnMat n w ℓ) =
      johnsonEigenval n w ℓ • (hahnMat n w k * hahnMat n w ℓ) := by
    calc johnsonEigenval n w k • (hahnMat n w k * hahnMat n w ℓ)
        = (johnsonEigenval n w k • hahnMat n w k) * hahnMat n w ℓ := by
          rw [smul_mul_assoc]
      _ = (hahnMat n w k * johnsonNbr n w) * hahnMat n w ℓ := by rw [← hsymL]
      _ = hahnMat n w k * (johnsonNbr n w * hahnMat n w ℓ) := Matrix.mul_assoc _ _ _
      _ = hahnMat n w k * (johnsonEigenval n w ℓ • hahnMat n w ℓ) := by
          rw [johnsonNbr_mul_hahnMat hℓ hw]
      _ = johnsonEigenval n w ℓ • (hahnMat n w k * hahnMat n w ℓ) := by rw [mul_smul_comm]
  have hdiff : johnsonEigenval n w k - johnsonEigenval n w ℓ ≠ 0 := by
    have hfac : johnsonEigenval n w k - johnsonEigenval n w ℓ =
        ((ℓ : ℝ) - (k : ℝ)) * ((n : ℝ) + 1 - (k : ℝ) - (ℓ : ℝ)) := by
      simp only [johnsonEigenval]; ring
    rw [hfac]
    have hkl : (ℓ : ℝ) - (k : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
    have hsum : (k : ℝ) + (ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k + ℓ ≤ n)
    exact mul_ne_zero hkl (by linarith)
  have hsub : (johnsonEigenval n w k - johnsonEigenval n w ℓ) •
      (hahnMat n w k * hahnMat n w ℓ) = 0 := by
    rw [sub_smul, h1, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left hdiff

private theorem sum_hahnMat {n w : ℕ} (hw : 2 * w ≤ n) :
    ∑ k ∈ range (w + 1), hahnMat n w k =
      (n.choose w : ℝ) • (1 : Matrix (JVertex n w) (JVertex n w) ℝ) := by
  ext A B
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hahnMat]
  have hi_le : w - #(A.val ∩ B.val) ≤ w := Nat.sub_le _ _
  rw [sum_hahnQ_eval_eq hi_le hw]
  have heq_iff : w - #(A.val ∩ B.val) = 0 ↔ A = B := by
    have hle : #(A.val ∩ B.val) ≤ w := (card_le_card inter_subset_left).trans_eq A.property
    constructor
    · intro h0
      have hc : #(A.val ∩ B.val) = w := by omega
      have hsubA : A.val ∩ B.val = A.val :=
        eq_of_subset_of_card_le inter_subset_left (by rw [hc, A.property])
      have hsubB : A.val ∩ B.val = B.val :=
        eq_of_subset_of_card_le inter_subset_right (by rw [hc, B.property])
      exact Subtype.ext (hsubA.symm.trans hsubB)
    · rintro rfl
      rw [inter_self, A.property, tsub_self]
  by_cases hAB : A = B
  · rw [ite_eq_left (heq_iff.mpr hAB), ite_eq_left hAB, mul_one]
  · rw [ite_eq_right (fun h => hAB (heq_iff.mp h)), ite_eq_right hAB, mul_zero]

private theorem hahnMat_mul_self {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    hahnMat n w k * hahnMat n w k = (n.choose w : ℝ) • hahnMat n w k := by
  have h1 : hahnMat n w k * ∑ ℓ ∈ range (w + 1), hahnMat n w ℓ =
      (n.choose w : ℝ) • hahnMat n w k := by
    rw [sum_hahnMat hw, mul_smul_comm, Matrix.mul_one]
  rw [Matrix.mul_sum, sum_eq_single k] at h1
  · exact h1
  · intro ℓ hℓ hℓk
    exact hahnMat_mul_eq_zero hk (Nat.lt_succ_iff.mp (mem_range.mp hℓ)) hw hℓk.symm
  · intro hknmem
    exact absurd (mem_range.mpr (Nat.lt_succ_of_le hk)) hknmem

theorem sum_sum_hahnQNorm_nonneg {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n)
    (u : {A : Finset (Fin n) // A.card = w} → ℝ) :
    0 ≤ ∑ A, ∑ B, u A * (hahnQNorm n w k).eval ((w - #(A.val ∩ B.val) : ℕ) : ℝ) * u B := by
  have hC_pos : (0 : ℝ) < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hm_pos : 0 < hahnMult n k := hahnMult_pos (by omega)
  have hquad :
      (n.choose w : ℝ) * (dotProduct u ((hahnMat n w k).mulVec u)) =
        dotProduct ((hahnMat n w k).mulVec u) ((hahnMat n w k).mulVec u) := by
    calc (n.choose w : ℝ) * (dotProduct u ((hahnMat n w k).mulVec u))
        = dotProduct u (((n.choose w : ℝ) • hahnMat n w k).mulVec u) := by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      _ = dotProduct u ((hahnMat n w k * hahnMat n w k).mulVec u) := by
          rw [← hahnMat_mul_self hk hw]
      _ = dotProduct u ((hahnMat n w k).mulVec ((hahnMat n w k).mulVec u)) := by
          rw [Matrix.mulVec_mulVec]
      _ = dotProduct ((hahnMat n w k).mulVec u) ((hahnMat n w k).mulVec u) := by
          have hs :=
            Matrix.dotProduct_transpose_mulVec (hahnMat n w k) u ((hahnMat n w k).mulVec u)
          simpa only [hahnMat_transpose, dotProduct_comm] using hs
  have hnn : 0 ≤ dotProduct ((hahnMat n w k).mulVec u) ((hahnMat n w k).mulVec u) :=
    sum_nonneg fun A _ => mul_self_nonneg _
  have hposQ : 0 ≤ dotProduct u ((hahnMat n w k).mulVec u) :=
    nonneg_of_mul_nonneg_right (hquad ▸ hnn) hC_pos
  have hconv :
      hahnMult n k *
          (∑ A, ∑ B, u A * (hahnQNorm n w k).eval ((w - #(A.val ∩ B.val) : ℕ) : ℝ) * u B) =
        dotProduct u ((hahnMat n w k).mulVec u) := by
    simp only [dotProduct, Matrix.mulVec, hahnMat, hahnQ, eval_mul, eval_C]
    simp_rw [mul_sum]
    refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => by ring
  exact nonneg_of_mul_nonneg_right (hconv ▸ hposQ) hm_pos

private theorem eval_zero_nonneg_of_hahnQNorm_sum {n w m : ℕ} {c : ℕ → ℝ} {P : Polynomial ℝ}
    (hc : ∀ k ∈ range (m + 1), 0 ≤ c k)
    (hP : P = ∑ k ∈ range (m + 1), C (c k) * hahnQNorm n w k) :
    0 ≤ P.eval 0 := by
  rw [hP, eval_sum_hahnQNorm]
  exact sum_nonneg fun k hk => by rw [hahnQNorm_eval_zero, mul_one]; exact hc k hk

private theorem cw_delsarte_indicator_sum {n w : ℕ} (S : Finset (Finset (Fin n)))
    (hSw : ∀ A ∈ S, A.card = w) (f : ℕ → ℝ) :
    ∑ A ∈ S, ∑ B ∈ S, f (w - #(A ∩ B)) =
      ∑ A : JVertex n w, ∑ B : JVertex n w,
        (if A.val ∈ S then (1 : ℝ) else 0) * f (w - #(A.val ∩ B.val)) *
          (if B.val ∈ S then (1 : ℝ) else 0) := by
  have hstep :
      ∑ A : JVertex n w, ∑ B : JVertex n w,
          (if A.val ∈ S then (1 : ℝ) else 0) * f (w - #(A.val ∩ B.val)) *
            (if B.val ∈ S then (1 : ℝ) else 0) =
        ∑ A ∈ (univ.filter fun A : JVertex n w => A.val ∈ S),
          ∑ B ∈ (univ.filter fun B : JVertex n w => B.val ∈ S),
            f (w - #(A.val ∩ B.val)) := by
    rw [sum_filter]
    refine sum_congr rfl fun A _ => ?_
    by_cases hA : A.val ∈ S
    · simp only [hA, ↓reduceIte, one_mul, sum_filter]
      refine sum_congr rfl fun B _ => ?_
      by_cases hB : B.val ∈ S <;> simp [hB]
    · simp only [hA, ↓reduceIte, zero_mul, sum_const_zero]
  rw [hstep]
  refine Finset.sum_bij (fun A hA => (⟨A, hSw A hA⟩ : JVertex n w))
    (fun A hA => mem_filter.mpr ⟨mem_univ _, hA⟩)
    (fun _ _ _ _ heq => congrArg Subtype.val heq)
    (fun A hA => ⟨A.val, (mem_filter.mp hA).2, Subtype.ext rfl⟩)
    (fun _ _ =>
      Finset.sum_bij (fun B hB => (⟨B, hSw B hB⟩ : JVertex n w))
        (fun B hB => mem_filter.mpr ⟨mem_univ _, hB⟩)
        (fun _ _ _ _ heq => congrArg Subtype.val heq)
        (fun B hB => ⟨B.val, (mem_filter.mp hB).2, Subtype.ext rfl⟩)
        (fun _ _ => rfl))

private theorem cw_delsarte_quad_lp_bound {n w : ℕ} (S : Finset (Finset (Fin n)))
    (hSw : ∀ A ∈ S, A.card = w) {f : ℕ → ℝ} {c0 : ℝ} (hc0 : 0 < c0) (hf0 : 0 ≤ f 0)
    (hf_nonpos : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → f (w - #(A ∩ B)) ≤ 0)
    (hlo : S.Nonempty → c0 * (S.card : ℝ) ^ 2 ≤ ∑ A ∈ S, ∑ B ∈ S, f (w - #(A ∩ B))) :
    (S.card : ℝ) ≤ f 0 / c0 := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · rw [card_empty, Nat.cast_zero]
    exact div_nonneg hf0 hc0.le
  · have hup : ∑ A ∈ S, ∑ B ∈ S, f (w - #(A ∩ B)) ≤ (S.card : ℝ) * f 0 := by
      have hrow : ∀ A ∈ S, ∑ B ∈ S, f (w - #(A ∩ B)) ≤ f 0 := fun A hA => by
        rw [← add_sum_erase S _ hA]
        have hdiag : f (w - #(A ∩ A)) = f 0 := by rw [inter_self, hSw A hA, tsub_self]
        have hoff : ∑ B ∈ S.erase A, f (w - #(A ∩ B)) ≤ 0 :=
          sum_nonpos fun B hB =>
            hf_nonpos A hA B (mem_of_mem_erase hB) (mem_erase.mp hB).1.symm
        linarith
      calc ∑ A ∈ S, ∑ B ∈ S, f (w - #(A ∩ B))
          ≤ ∑ _A ∈ S, f 0 := sum_le_sum hrow
        _ = (S.card : ℝ) * f 0 := by simp
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
    have hsq_le : c0 * (S.card : ℝ) ^ 2 ≤ (S.card : ℝ) * f 0 := (hlo hSne).trans hup
    exact (le_div_iff₀ hc0).mpr (by nlinarith)

/-- Delsarte's linear-programming bound for constant-weight families of `w`-subsets of `Fin n`. -/
theorem cw_delsarte_lp_bound {n w m : ℕ} (hm : m ≤ w) (hw : 2 * w ≤ n)
    (S : Finset (Finset (Fin n))) (hSw : ∀ A ∈ S, A.card = w)
    {c : ℕ → ℝ} (hc0 : 0 < c 0) (hc : ∀ k ∈ range (m + 1), 0 ≤ c k)
    {P : Polynomial ℝ} (hP : P = ∑ k ∈ range (m + 1), C (c k) * hahnQNorm n w k)
    (hP_nonpos : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → P.eval ((w - #(A ∩ B) : ℕ) : ℝ) ≤ 0) :
    (S.card : ℝ) ≤ P.eval 0 / c 0 := by
  have hP0 : 0 ≤ P.eval ((0 : ℕ) : ℝ) := by
    rw [Nat.cast_zero]
    exact eval_zero_nonneg_of_hahnQNorm_sum hc hP
  simpa only [Nat.cast_zero] using
    cw_delsarte_quad_lp_bound S hSw (f := fun d => P.eval (d : ℝ)) hc0 hP0 hP_nonpos fun _ => by
      let u : JVertex n w → ℝ := fun A => if A.val ∈ S then 1 else 0
      have hexp : ∑ A ∈ S, ∑ B ∈ S, P.eval ((w - #(A ∩ B) : ℕ) : ℝ) =
          ∑ k ∈ range (m + 1), c k *
            ∑ A ∈ S, ∑ B ∈ S, (hahnQNorm n w k).eval ((w - #(A ∩ B) : ℕ) : ℝ) := by
        have hpt : ∀ A ∈ S, ∀ B ∈ S,
            P.eval ((w - #(A ∩ B) : ℕ) : ℝ) =
              ∑ k ∈ range (m + 1),
                c k * (hahnQNorm n w k).eval ((w - #(A ∩ B) : ℕ) : ℝ) := fun A _ B _ => by
          rw [hP, eval_sum_hahnQNorm]
        calc ∑ A ∈ S, ∑ B ∈ S, P.eval ((w - #(A ∩ B) : ℕ) : ℝ)
            = ∑ A ∈ S, ∑ B ∈ S, ∑ k ∈ range (m + 1),
                c k * (hahnQNorm n w k).eval ((w - #(A ∩ B) : ℕ) : ℝ) :=
              sum_congr rfl fun A hA => sum_congr rfl fun B hB => hpt A hA B hB
          _ = ∑ A ∈ S, ∑ k ∈ range (m + 1), ∑ B ∈ S,
                c k * (hahnQNorm n w k).eval ((w - #(A ∩ B) : ℕ) : ℝ) :=
              sum_congr rfl fun A _ => sum_comm
          _ = ∑ k ∈ range (m + 1), ∑ A ∈ S, ∑ B ∈ S,
                c k * (hahnQNorm n w k).eval ((w - #(A ∩ B) : ℕ) : ℝ) := sum_comm
          _ = ∑ k ∈ range (m + 1), c k *
                ∑ A ∈ S, ∑ B ∈ S, (hahnQNorm n w k).eval ((w - #(A ∩ B) : ℕ) : ℝ) :=
              sum_congr rfl fun k _ => by simp_rw [← mul_sum]
      rw [hexp, sum_range_succ']
      have hk0 : ∑ A ∈ S, ∑ B ∈ S, (hahnQNorm n w 0).eval ((w - #(A ∩ B) : ℕ) : ℝ) =
          (S.card : ℝ) ^ 2 := by
        simp [hahnQNorm_zero, pow_two]
      have hrest : 0 ≤ ∑ k ∈ range m, c (k + 1) *
          ∑ A ∈ S, ∑ B ∈ S, (hahnQNorm n w (k + 1)).eval ((w - #(A ∩ B) : ℕ) : ℝ) := by
        refine sum_nonneg fun k hk => mul_nonneg (hc (k + 1) (by simp [mem_range.mp hk])) ?_
        rw [cw_delsarte_indicator_sum S hSw (fun d => (hahnQNorm n w (k + 1)).eval (d : ℝ))]
        exact sum_sum_hahnQNorm_nonneg (by have := mem_range.mp hk; omega) hw u
      rw [hk0]
      linarith

private theorem hammingDist_eq_two_mul_sub_card_inter_supportEquiv {n w : ℕ}
    {u v : Fin n → Bool} (hu : BitString.weight u = w) (hv : BitString.weight v = w) :
    hammingDist u v = 2 * (w - #(BitString.supportEquiv u ∩ BitString.supportEquiv v)) := by
  have hdisj : Disjoint (BitString.supportEquiv u \ BitString.supportEquiv v)
      (BitString.supportEquiv v \ BitString.supportEquiv u) :=
    disjoint_sdiff_sdiff
  have hset : univ.filter (fun i : Fin n => u i ≠ v i) =
      (BitString.supportEquiv u \ BitString.supportEquiv v) ∪
        (BitString.supportEquiv v \ BitString.supportEquiv u) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff, BitString.mem_supportEquiv]
    cases u i <;> cases v i <;> decide
  have h1 : #(BitString.supportEquiv u \ BitString.supportEquiv v) +
      #(BitString.supportEquiv u ∩ BitString.supportEquiv v) = w := by
    rw [card_sdiff_add_card_inter]
    exact hu
  have h2 : #(BitString.supportEquiv v \ BitString.supportEquiv u) +
      #(BitString.supportEquiv u ∩ BitString.supportEquiv v) = w := by
    rw [inter_comm, card_sdiff_add_card_inter]
    exact hv
  have hhd : hammingDist u v =
      #(BitString.supportEquiv u \ BitString.supportEquiv v) +
        #(BitString.supportEquiv v \ BitString.supportEquiv u) := by
    rw [hammingDist, hset, card_union_of_disjoint hdisj]
  omega

private theorem cw_support_image_spec {n w : ℕ} (C : Finset (Fin n → Bool))
    (hCw : ∀ u ∈ C, BitString.weight u = w) {P : Polynomial ℝ}
    (hP_nonpos : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → P.eval ((hammingDist u v / 2 : ℕ) : ℝ) ≤ 0) :
    (C.image BitString.supportEquiv).card = C.card ∧
      (∀ A ∈ C.image BitString.supportEquiv, A.card = w) ∧
      (∀ A ∈ C.image BitString.supportEquiv, ∀ B ∈ C.image BitString.supportEquiv,
        A ≠ B → P.eval ((w - #(A ∩ B) : ℕ) : ℝ) ≤ 0) := by
  refine ⟨card_image_of_injective C BitString.supportEquiv.injective, ?_, ?_⟩
  · intro A hA
    rcases mem_image.mp hA with ⟨u, hu, rfl⟩
    exact hCw u hu
  · intro A hA B hB hne
    rcases mem_image.mp hA with ⟨u, hu, rfl⟩
    rcases mem_image.mp hB with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h => hne (by subst h; rfl)
    have hdist := hammingDist_eq_two_mul_sub_card_inter_supportEquiv (hCw u hu) (hCw v hv)
    have hhalf :
        hammingDist u v / 2 = w - #(BitString.supportEquiv u ∩ BitString.supportEquiv v) := by omega
    rw [← hhalf]
    exact hP_nonpos u hu v hv huv

/-- Delsarte's linear-programming bound for binary constant-weight codes of weight `w`. -/
theorem cw_bitstring_delsarte_lp_bound {n w m : ℕ} (hm : m ≤ w) (hw : 2 * w ≤ n)
    (C : Finset (Fin n → Bool)) (hCw : ∀ u ∈ C, BitString.weight u = w)
    {c : ℕ → ℝ} (hc0 : 0 < c 0) (hc : ∀ k ∈ range (m + 1), 0 ≤ c k)
    {P : Polynomial ℝ} (hP : P = ∑ k ∈ range (m + 1), Polynomial.C (c k) * hahnQNorm n w k)
    (hP_nonpos : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → P.eval ((hammingDist u v / 2 : ℕ) : ℝ) ≤ 0) :
    (C.card : ℝ) ≤ P.eval 0 / c 0 := by
  obtain ⟨hcard_eq, hSw, hS_nonpos⟩ := cw_support_image_spec C hCw hP_nonpos
  have hbd := cw_delsarte_lp_bound hm hw (C.image BitString.supportEquiv) hSw hc0 hc hP hS_nonpos
  rwa [hcard_eq] at hbd

private theorem hahnMat_combo_schur_psd {n w : ℕ} (hw : 2 * w ≤ n)
    {a b : ℕ → ℝ} (ha : ∀ k ∈ range (w + 1), 0 ≤ a k) (hb : ∀ k ∈ range (w + 1), 0 ≤ b k)
    (u : JVertex n w → ℝ) :
    0 ≤ ∑ A : JVertex n w, ∑ B : JVertex n w,
      u A * (∑ k ∈ range (w + 1), a k * hahnMat n w k A B) *
        (∑ ℓ ∈ range (w + 1), b ℓ * hahnMat n w ℓ A B) * u B := by
  have hN_pos : (0 : ℝ) < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hterm_psd : ∀ k ∈ range (w + 1), ∀ ℓ ∈ range (w + 1),
      0 ≤ ∑ A : JVertex n w, ∑ B : JVertex n w,
        u A * hahnMat n w k A B * hahnMat n w ℓ A B * u B := by
    intro k hk ℓ hℓ
    have hkw : k ≤ w := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hℓw : ℓ ≤ w := Nat.lt_succ_iff.mp (mem_range.mp hℓ)
    have hgram : ∀ r ≤ w, ∀ A B : JVertex n w,
        hahnMat n w r A B = ((n.choose w : ℝ))⁻¹ *
          ∑ C : JVertex n w, hahnMat n w r A C * hahnMat n w r B C := fun r hr A B => by
      have hself := congrFun (congrFun (hahnMat_mul_self hr hw) A) B
      rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hself
      have hself' : ∑ C : JVertex n w, hahnMat n w r A C * hahnMat n w r B C =
          (n.choose w : ℝ) * hahnMat n w r A B := by
        convert hself using 1
        refine sum_congr rfl fun C _ => ?_
        have hs := congrFun (congrFun (hahnMat_transpose n w r) B) C
        simp only [Matrix.transpose_apply] at hs
        rw [hs]
      rw [hself']
      field_simp [hN_pos.ne']
    have hpair : ∀ A B : JVertex n w,
        u A * hahnMat n w k A B * hahnMat n w ℓ A B * u B =
          ((n.choose w : ℝ))⁻¹ ^ 2 *
            ∑ C : JVertex n w, ∑ D : JVertex n w,
              (u A * hahnMat n w k A C * hahnMat n w ℓ A D) *
                (u B * hahnMat n w k B C * hahnMat n w ℓ B D) := fun A B => by
      have hCD :
          (∑ C : JVertex n w, hahnMat n w k A C * hahnMat n w k B C) *
            (∑ D : JVertex n w, hahnMat n w ℓ A D * hahnMat n w ℓ B D) =
            ∑ C : JVertex n w, ∑ D : JVertex n w,
              (hahnMat n w k A C * hahnMat n w k B C) *
                (hahnMat n w ℓ A D * hahnMat n w ℓ B D) := by
        rw [sum_mul]
        refine sum_congr rfl fun C _ => by rw [mul_sum]
      calc u A * hahnMat n w k A B * hahnMat n w ℓ A B * u B
          = (u A * u B) * (hahnMat n w k A B * hahnMat n w ℓ A B) := by ring
        _ = (u A * u B) * ((n.choose w : ℝ)⁻¹ ^ 2 *
              ((∑ C : JVertex n w, hahnMat n w k A C * hahnMat n w k B C) *
                (∑ D : JVertex n w, hahnMat n w ℓ A D * hahnMat n w ℓ B D))) := by
              conv_lhs => rw [hgram k hkw A B, hgram ℓ hℓw A B]
              ring
        _ = ((n.choose w : ℝ)⁻¹ ^ 2) *
              ∑ C : JVertex n w, ∑ D : JVertex n w,
                (u A * u B) * ((hahnMat n w k A C * hahnMat n w k B C) *
                  (hahnMat n w ℓ A D * hahnMat n w ℓ B D)) := by
              rw [hCD, mul_sum]
              simp_rw [mul_sum]
              refine sum_congr rfl fun C _ => sum_congr rfl fun D _ => by ring
        _ = _ := by
              refine congrArg _ (sum_congr rfl fun C _ => sum_congr rfl fun D _ => by ring)
    let G4 (A B C D : JVertex n w) : ℝ :=
      (u A * hahnMat n w k A C * hahnMat n w ℓ A D) *
        (u B * hahnMat n w k B C * hahnMat n w ℓ B D)
    have hsum_eq :
        ∑ A : JVertex n w, ∑ B : JVertex n w,
            u A * hahnMat n w k A B * hahnMat n w ℓ A B * u B =
          ((n.choose w : ℝ))⁻¹ ^ 2 *
            ∑ C : JVertex n w, ∑ D : JVertex n w,
              (∑ A : JVertex n w, u A * hahnMat n w k A C * hahnMat n w ℓ A D) ^ 2 := by
      simp_rw [hpair, ← mul_sum]
      congr 1
      calc ∑ A : JVertex n w, ∑ B : JVertex n w, ∑ C : JVertex n w, ∑ D : JVertex n w,
              G4 A B C D
          = ∑ A : JVertex n w, ∑ C : JVertex n w, ∑ B : JVertex n w, ∑ D : JVertex n w,
              G4 A B C D := sum_congr rfl fun A _ => sum_comm
        _ = ∑ C : JVertex n w, ∑ A : JVertex n w, ∑ B : JVertex n w, ∑ D : JVertex n w,
              G4 A B C D := sum_comm
        _ = ∑ C : JVertex n w, ∑ A : JVertex n w, ∑ D : JVertex n w, ∑ B : JVertex n w,
              G4 A B C D := sum_congr rfl fun C _ => sum_congr rfl fun A _ => sum_comm
        _ = ∑ C : JVertex n w, ∑ D : JVertex n w, ∑ A : JVertex n w, ∑ B : JVertex n w,
              G4 A B C D := sum_congr rfl fun C _ => sum_comm
        _ = _ := by
              refine sum_congr rfl fun C _ => sum_congr rfl fun D _ => ?_
              simp_rw [G4, ← mul_sum, ← sum_mul, pow_two]
    rw [hsum_eq]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun C _ => sum_nonneg fun D _ => sq_nonneg _)
  have hexp :
      ∑ A : JVertex n w, ∑ B : JVertex n w,
          u A * (∑ k ∈ range (w + 1), a k * hahnMat n w k A B) *
            (∑ ℓ ∈ range (w + 1), b ℓ * hahnMat n w ℓ A B) * u B =
        ∑ k ∈ range (w + 1), ∑ ℓ ∈ range (w + 1),
          (a k * b ℓ) *
            ∑ A : JVertex n w, ∑ B : JVertex n w,
              u A * hahnMat n w k A B * hahnMat n w ℓ A B * u B := by
    have hpt : ∀ A B : JVertex n w,
        u A * (∑ k ∈ range (w + 1), a k * hahnMat n w k A B) *
            (∑ ℓ ∈ range (w + 1), b ℓ * hahnMat n w ℓ A B) * u B =
          ∑ k ∈ range (w + 1), ∑ ℓ ∈ range (w + 1),
            (a k * b ℓ) * (u A * hahnMat n w k A B * hahnMat n w ℓ A B * u B) := fun A B => by
      have hkℓ :
          (∑ k ∈ range (w + 1), a k * hahnMat n w k A B) *
            (∑ ℓ ∈ range (w + 1), b ℓ * hahnMat n w ℓ A B) =
            ∑ k ∈ range (w + 1), ∑ ℓ ∈ range (w + 1),
              (a k * hahnMat n w k A B) * (b ℓ * hahnMat n w ℓ A B) := by
        rw [sum_mul]
        refine sum_congr rfl fun k _ => by rw [mul_sum]
      calc u A * (∑ k ∈ range (w + 1), a k * hahnMat n w k A B) *
              (∑ ℓ ∈ range (w + 1), b ℓ * hahnMat n w ℓ A B) * u B
          = (u A * u B) * ((∑ k ∈ range (w + 1), a k * hahnMat n w k A B) *
              (∑ ℓ ∈ range (w + 1), b ℓ * hahnMat n w ℓ A B)) := by ring
        _ = ∑ k ∈ range (w + 1), ∑ ℓ ∈ range (w + 1),
              (a k * b ℓ) * (u A * hahnMat n w k A B * hahnMat n w ℓ A B * u B) := by
              rw [hkℓ, mul_sum]
              simp_rw [mul_sum]
              refine sum_congr rfl fun k _ => sum_congr rfl fun ℓ _ => by ring
    simp_rw [hpt]
    let H4 (A B : JVertex n w) (k ℓ : ℕ) : ℝ :=
      (a k * b ℓ) * (u A * hahnMat n w k A B * hahnMat n w ℓ A B * u B)
    calc ∑ A : JVertex n w, ∑ B : JVertex n w, ∑ k ∈ range (w + 1), ∑ ℓ ∈ range (w + 1),
            H4 A B k ℓ
        = ∑ A : JVertex n w, ∑ k ∈ range (w + 1), ∑ B : JVertex n w, ∑ ℓ ∈ range (w + 1),
            H4 A B k ℓ := sum_congr rfl fun A _ => sum_comm
      _ = ∑ k ∈ range (w + 1), ∑ A : JVertex n w, ∑ B : JVertex n w, ∑ ℓ ∈ range (w + 1),
            H4 A B k ℓ := sum_comm
      _ = ∑ k ∈ range (w + 1), ∑ A : JVertex n w, ∑ ℓ ∈ range (w + 1), ∑ B : JVertex n w,
            H4 A B k ℓ := sum_congr rfl fun k _ => sum_congr rfl fun A _ => sum_comm
      _ = ∑ k ∈ range (w + 1), ∑ ℓ ∈ range (w + 1), ∑ A : JVertex n w, ∑ B : JVertex n w,
            H4 A B k ℓ := sum_congr rfl fun k _ => sum_comm
      _ = _ := by
            refine sum_congr rfl fun k _ => sum_congr rfl fun ℓ _ => ?_
            simp_rw [H4, ← mul_sum]
  rw [hexp]
  exact sum_nonneg fun k hk => sum_nonneg fun ℓ hℓ =>
    mul_nonneg (mul_nonneg (ha k hk) (hb ℓ hℓ)) (hterm_psd k hk ℓ hℓ)

private theorem hahnMat_eval_sum {n w : ℕ} (hw : 2 * w ≤ n) {f : ℕ → ℝ} {F : Polynomial ℝ}
    (hF : F = ∑ k ∈ range (w + 1), C (f k) * hahnQNorm n w k) (A B : JVertex n w) :
    (∑ k ∈ range (w + 1), (f k / hahnMult n k) • hahnMat n w k) A B =
      F.eval ((w - #(A.val ∩ B.val) : ℕ) : ℝ) := by
  rw [Matrix.sum_apply, hF, eval_sum_hahnQNorm]
  refine sum_congr rfl fun k hk => ?_
  have hm_ne : hahnMult n k ≠ 0 := (hahnMult_pos (by have := mem_range.mp hk; omega)).ne'
  simp only [Matrix.smul_apply, smul_eq_mul, hahnMat, hahnQ, eval_mul, eval_C]
  field_simp [hm_ne]

/-- Product-form Delsarte LP bound for constant-weight families: if `G` and `Q` have non-negative
Hahn coefficients `g` and `r` (`0 ≤ g k, 0 ≤ r k` for `k ≤ w`) and `(G * Q)(w - #(A ∩ B)) ≤ 0` for
distinct `A, B ∈ S`, then `|S| ≤ (G(0) * Q(0)) / ∑ k, g k * r k / μ_k(n)`. -/
theorem cw_delsarte_lp_bound_prod {n w : ℕ} (hw : 2 * w ≤ n)
    (S : Finset (Finset (Fin n))) (hSw : ∀ A ∈ S, A.card = w)
    {g r : ℕ → ℝ} (hg : ∀ k ∈ range (w + 1), 0 ≤ g k) (hr : ∀ k ∈ range (w + 1), 0 ≤ r k)
    (hc0 : 0 < ∑ k ∈ range (w + 1), g k * r k / hahnMult n k)
    {G Q : Polynomial ℝ}
    (hG : G = ∑ k ∈ range (w + 1), Polynomial.C (g k) * hahnQNorm n w k)
    (hQ : Q = ∑ k ∈ range (w + 1), Polynomial.C (r k) * hahnQNorm n w k)
    (hGQ_nonpos : ∀ A ∈ S, ∀ B ∈ S, A ≠ B →
      (G * Q).eval ((w - #(A ∩ B) : ℕ) : ℝ) ≤ 0) :
    (S.card : ℝ) ≤ (G.eval 0 * Q.eval 0) / ∑ k ∈ range (w + 1), g k * r k / hahnMult n k := by
  let c0 : ℝ := ∑ k ∈ range (w + 1), g k * r k / hahnMult n k
  have hGQ0 : 0 ≤ (G * Q).eval ((0 : ℕ) : ℝ) := by
    rw [Nat.cast_zero, eval_mul]
    exact mul_nonneg (eval_zero_nonneg_of_hahnQNorm_sum hg hG)
      (eval_zero_nonneg_of_hahnQNorm_sum hr hQ)
  simpa only [Nat.cast_zero, eval_mul] using
    cw_delsarte_quad_lp_bound S hSw (f := fun d => (G * Q).eval (d : ℝ)) hc0 hGQ0 hGQ_nonpos
      fun _ => by
        have hN_pos : (0 : ℝ) < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        let N : ℝ := (n.choose w : ℝ)
        let M_G : Matrix (JVertex n w) (JVertex n w) ℝ :=
          ∑ k ∈ range (w + 1), (g k / hahnMult n k) • hahnMat n w k
        let M_Q : Matrix (JVertex n w) (JVertex n w) ℝ :=
          ∑ k ∈ range (w + 1), (r k / hahnMult n k) • hahnMat n w k
        let M : Matrix (JVertex n w) (JVertex n w) ℝ := fun A B => M_G A B * M_Q A B
        have hMG_eval : ∀ A B : JVertex n w,
            M_G A B = G.eval ((w - #(A.val ∩ B.val) : ℕ) : ℝ) := hahnMat_eval_sum hw hG
        have hMQ_eval : ∀ A B : JVertex n w,
            M_Q A B = Q.eval ((w - #(A.val ∩ B.val) : ℕ) : ℝ) := hahnMat_eval_sum hw hQ
        have hM_eval : ∀ A B : JVertex n w,
            M A B = (G * Q).eval ((w - #(A.val ∩ B.val) : ℕ) : ℝ) := fun A B => by
          dsimp only [M]
          rw [hMG_eval A B, hMQ_eval A B, eval_mul]
        have hM_symm : Mᵀ = M := by
          ext A B
          rw [Matrix.transpose_apply, hM_eval B A, hM_eval A B, inter_comm]
        have hM_psd : ∀ u : JVertex n w → ℝ, 0 ≤ dotProduct u (M.mulVec u) := fun u => by
          have hdot : dotProduct u (M.mulVec u) =
              ∑ A : JVertex n w, ∑ B : JVertex n w,
                u A * (∑ k ∈ range (w + 1), (g k / hahnMult n k) * hahnMat n w k A B) *
                  (∑ ℓ ∈ range (w + 1), (r ℓ / hahnMult n ℓ) * hahnMat n w ℓ A B) * u B := by
            simp only [dotProduct, Matrix.mulVec]
            refine sum_congr rfl fun A _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun B _ => ?_
            simp only [M, M_G, M_Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
            ring
          rw [hdot]
          refine hahnMat_combo_schur_psd hw ?_ ?_ u
          · exact fun k hk =>
              div_nonneg (hg k hk) (hahnMult_pos (by have := mem_range.mp hk; omega)).le
          · exact fun k hk =>
              div_nonneg (hr k hk) (hahnMult_pos (by have := mem_range.mp hk; omega)).le
        have hM_row : ∀ B : JVertex n w, ∑ A : JVertex n w, M A B = N * c0 := fun B => by
          have hprod : M_G * M_Q =
              ∑ k ∈ range (w + 1), ((g k / hahnMult n k) * (r k / hahnMult n k) * N) •
                hahnMat n w k := by
            dsimp only [M_G, M_Q]
            rw [sum_mul]
            refine sum_congr rfl fun k hk => ?_
            have hkw : k ≤ w := Nat.lt_succ_iff.mp (mem_range.mp hk)
            rw [mul_sum, sum_eq_single k]
            · rw [smul_mul_smul_comm, hahnMat_mul_self hkw hw, smul_smul, mul_assoc]
            · intro ℓ hℓ hℓk
              rw [smul_mul_smul_comm,
                hahnMat_mul_eq_zero hkw (Nat.lt_succ_iff.mp (mem_range.mp hℓ)) hw hℓk.symm,
                smul_zero]
            · exact fun hknmem => absurd hk hknmem
          have hBB := congrFun (congrFun hprod B) B
          have hlhs : (M_G * M_Q) B B = ∑ A : JVertex n w, M A B := by
            rw [Matrix.mul_apply]
            refine sum_congr rfl fun A _ => ?_
            dsimp only [M]
            rw [hMG_eval B A, hMG_eval A B, inter_comm]
          rw [← hlhs, hBB, Matrix.sum_apply]
          dsimp only [c0]
          rw [mul_sum]
          refine sum_congr rfl fun k hk => ?_
          have hm_pos : 0 < hahnMult n k := hahnMult_pos (by have := mem_range.mp hk; omega)
          simp only [Matrix.smul_apply, smul_eq_mul, hahnMat, inter_self, B.property, tsub_self,
            Nat.cast_zero, hahnQ_eval_zero]
          field_simp [hm_pos.ne']
        have hM_col : ∀ A : JVertex n w, ∑ B : JVertex n w, M A B = N * c0 := fun A => by
          calc ∑ B : JVertex n w, M A B = ∑ B : JVertex n w, M B A :=
                sum_congr rfl fun B _ => by
                  have h := congrFun (congrFun hM_symm B) A
                  simpa only [Matrix.transpose_apply] using h
            _ = N * c0 := hM_row A
        let v : JVertex n w → ℝ := fun A => if A.val ∈ S then 1 else 0
        let α : ℝ := (S.card : ℝ) / N
        let ones : JVertex n w → ℝ := fun _ => 1
        let u : JVertex n w → ℝ := v - α • ones
        have hv_sum : ∑ A : JVertex n w, v A = (S.card : ℝ) := by
          have hv_filt : ∑ A : JVertex n w, v A =
              ((univ.filter fun A : JVertex n w => A.val ∈ S).card : ℝ) := by
            rw [card_filter, Nat.cast_sum]
            refine sum_congr rfl fun A _ => ?_
            dsimp only [v]
            split_ifs <;> norm_num
          rw [hv_filt]
          congr 1
          refine Finset.card_bij (fun A hA => (⟨A, hSw A hA⟩ : JVertex n w))
            (fun A hA => mem_filter.mpr ⟨mem_univ _, hA⟩)
            (fun _ _ _ _ heq => congrArg Subtype.val heq)
            (fun A hA => ⟨A.val, (mem_filter.mp hA).2, Subtype.ext rfl⟩) |>.symm
        have hcardJ : (Fintype.card (JVertex n w) : ℝ) = N := by
          have hc := Fintype.card_of_subtype ((univ : Finset (Fin n)).powersetCard w)
            (fun A => ⟨fun h => (mem_powersetCard.mp h).2,
              fun h => mem_powersetCard.mpr ⟨subset_univ _, h⟩⟩)
          rw [card_powersetCard, card_univ, Fintype.card_fin] at hc
          change ((Fintype.card { x : Finset (Fin n) // x.card = w } : ℕ) : ℝ) = (n.choose w : ℝ)
          exact_mod_cast hc
        have hMv_ones : dotProduct v (M.mulVec ones) = (S.card : ℝ) * (N * c0) := by
          simp only [dotProduct, Matrix.mulVec, ones, mul_one, hM_col, ← sum_mul, hv_sum]
        have hones_Mv : dotProduct ones (M.mulVec v) = (S.card : ℝ) * (N * c0) := by
          simp only [dotProduct, Matrix.mulVec, ones, one_mul]
          rw [sum_comm]
          have hstep : ∀ B : JVertex n w, (∑ A : JVertex n w, M A B * v B) = (N * c0) * v B :=
            fun B => by rw [← sum_mul, hM_row B]
          simp_rw [hstep, ← mul_sum, hv_sum]
          ring
        have hones_Mones : dotProduct ones (M.mulVec ones) = N * (N * c0) := by
          simp only [dotProduct, Matrix.mulVec, ones, one_mul, mul_one, hM_col, sum_const,
            card_univ, nsmul_eq_mul, hcardJ]
        have hlin_u :
            dotProduct u (M.mulVec u) = dotProduct v (M.mulVec v) - c0 * (S.card : ℝ) ^ 2 := by
          have hαN : α * N = (S.card : ℝ) := div_mul_cancel₀ _ hN_pos.ne'
          simp only [u, dotProduct_sub, sub_dotProduct, Matrix.mulVec_sub, dotProduct_smul,
            Matrix.mulVec_smul, smul_dotProduct, hMv_ones, hones_Mv, hones_Mones, smul_eq_mul]
          calc dotProduct v (M.mulVec v) - α * ((S.card : ℝ) * (N * c0)) -
                α * ((S.card : ℝ) * (N * c0) - α * (N * (N * c0)))
              = dotProduct v (M.mulVec v) - 2 * (α * N) * (S.card : ℝ) * c0 +
                  (α * N) ^ 2 * c0 := by ring
            _ = dotProduct v (M.mulVec v) - c0 * (S.card : ℝ) ^ 2 := by rw [hαN]; ring
        have hvMv_eq : dotProduct v (M.mulVec v) =
            ∑ A ∈ S, ∑ B ∈ S, (G * Q).eval ((w - #(A ∩ B) : ℕ) : ℝ) := by
          rw [cw_delsarte_indicator_sum S hSw (fun d => (G * Q).eval (d : ℝ))]
          simp only [dotProduct, Matrix.mulVec, v]
          refine sum_congr rfl fun A _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun B _ => ?_
          rw [hM_eval]
          ring
        linarith [hM_psd u, hlin_u, hvMv_eq]

/-- Product-form Delsarte LP bound for binary constant-weight codes of weight `w`. -/
theorem cw_bitstring_delsarte_lp_bound_prod {n w : ℕ} (hw : 2 * w ≤ n)
    (C : Finset (Fin n → Bool)) (hCw : ∀ u ∈ C, BitString.weight u = w)
    {g r : ℕ → ℝ} (hg : ∀ k ∈ range (w + 1), 0 ≤ g k) (hr : ∀ k ∈ range (w + 1), 0 ≤ r k)
    (hc0 : 0 < ∑ k ∈ range (w + 1), g k * r k / hahnMult n k)
    {G Q : Polynomial ℝ}
    (hG : G = ∑ k ∈ range (w + 1), Polynomial.C (g k) * hahnQNorm n w k)
    (hQ : Q = ∑ k ∈ range (w + 1), Polynomial.C (r k) * hahnQNorm n w k)
    (hGQ_nonpos : ∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      (G * Q).eval ((hammingDist u v / 2 : ℕ) : ℝ) ≤ 0) :
    (C.card : ℝ) ≤ (G.eval 0 * Q.eval 0) / ∑ k ∈ range (w + 1), g k * r k / hahnMult n k := by
  obtain ⟨hcard_eq, hSw, hS_nonpos⟩ := cw_support_image_spec C hCw hGQ_nonpos
  have hbd :=
    cw_delsarte_lp_bound_prod hw (C.image BitString.supportEquiv) hSw hg hr hc0 hG hQ hS_nonpos
  rwa [hcard_eq] at hbd

end JohnsonAssociationScheme

/-! ### Hahn polynomial roots, interlacing, Rayleigh quotient, and finite MRRW2 -/

section HahnRoots

/-- For `k ≤ w` and `2 * w ≤ n`, `hahnQNorm n w k` has exactly `k` roots counted with
multiplicity, all lying strictly in `(0, w)`. -/
theorem hahnQNorm_roots_card_and_Ioo {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    (hahnQNorm n w k).roots.card = k ∧
      ∀ r ∈ (hahnQNorm n w k).roots, 0 < r ∧ r < (w : ℝ) := by
  simpa only [hahnFamily_poly] using (hahnFamily hw).roots_card_and_Ioo hk

/-- All `k` roots of `hahnQNorm n w k` are simple whenever `k ≤ w` and `2 * w ≤ n`. -/
theorem nodup_hahnQNorm_roots {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    (hahnQNorm n w k).roots.Nodup := by
  simpa only [hahnFamily_poly] using (hahnFamily hw).nodup_roots hk

/-- The smallest root `r₁(k)` of `hahnQNorm n w k` (defaulting to `0` when the root set is
empty). -/
@[expose] noncomputable def hahnSmallestRoot (n w k : ℕ) : ℝ :=
  Cslib.ThreeTermOrthogonal.smallestRoot (hahnQNorm n w) k

theorem hahnSmallestRoot_mem_roots {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n) :
    hahnSmallestRoot n w k ∈ (hahnQNorm n w k).roots := by
  simpa only [hahnFamily_poly, hahnSmallestRoot] using
    (hahnFamily hw).smallestRoot_mem_roots hk1 hk

theorem hahnSmallestRoot_eval_eq_zero {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n) :
    (hahnQNorm n w k).eval (hahnSmallestRoot n w k) = 0 := by
  simpa only [hahnFamily_poly, hahnSmallestRoot] using
    (hahnFamily hw).eval_smallestRoot_eq_zero hk1 hk

theorem hahnSmallestRoot_pos {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n) :
    0 < hahnSmallestRoot n w k := by
  simpa only [hahnFamily_poly, hahnSmallestRoot] using
    ((hahnFamily hw).smallestRoot_mem_Ioo hk1 hk).1

theorem hahnSmallestRoot_lt {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n) :
    hahnSmallestRoot n w k < (w : ℝ) := by
  simpa only [hahnFamily_poly, hahnSmallestRoot] using
    ((hahnFamily hw).smallestRoot_mem_Ioo hk1 hk).2

theorem hahnSmallestRoot_le_of_isRoot {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n)
    {x : ℝ} (hx : (hahnQNorm n w k).eval x = 0) :
    hahnSmallestRoot n w k ≤ x := by
  simpa only [hahnFamily_poly, hahnSmallestRoot] using
    (hahnFamily hw).smallestRoot_le_of_isRoot hk1 hk
      (by simpa only [hahnFamily_poly] using hx)

theorem hahnQNorm_pos_of_lt_smallestRoot {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n)
    {x : ℝ} (hx : x < hahnSmallestRoot n w k) :
    0 < (hahnQNorm n w k).eval x := by
  simpa only [hahnFamily_poly] using
    (hahnFamily hw).eval_pos_of_lt_smallestRoot hk1 hk
      (by simpa only [hahnFamily_poly, hahnSmallestRoot] using hx)

theorem hahnQNorm_succ_eval_smallestRoot_neg {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k < w)
    (hw : 2 * w ≤ n) :
    (hahnQNorm n w (k + 1)).eval (hahnSmallestRoot n w k) < 0 := by
  simpa only [hahnFamily_poly, hahnSmallestRoot] using
    (hahnFamily hw).succ_eval_smallestRoot_neg hk1 hk

theorem hahnSmallestRoot_succ_lt {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k < w) (hw : 2 * w ≤ n) :
    hahnSmallestRoot n w (k + 1) < hahnSmallestRoot n w k := by
  simpa only [hahnFamily_poly, hahnSmallestRoot] using
    (hahnFamily hw).smallestRoot_succ_lt hk1 hk

theorem hahnSmallestRoot_anti {n w : ℕ} {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : k ≤ w)
    (hw : 2 * w ≤ n) :
    hahnSmallestRoot n w k ≤ hahnSmallestRoot n w j := by
  simpa only [hahnFamily_poly, hahnSmallestRoot] using
    (hahnFamily hw).smallestRoot_anti hj1 hjk hk

theorem hahnQNorm_neg_of_mem_Ioo_smallestRoot {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k < w)
    (hw : 2 * w ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (hahnSmallestRoot n w (k + 1)) (hahnSmallestRoot n w k)) :
    (hahnQNorm n w (k + 1)).eval x < 0 := by
  simpa only [hahnFamily_poly] using
    (hahnFamily hw).eval_neg_of_mem_Ioo_smallestRoot hk1 hk
      (by simpa only [hahnFamily_poly, hahnSmallestRoot] using hx)

/-- If `k * (n + 1 - k) ≤ w * (n - w)` (equivalently `(hahnQNorm n w k).eval 1 ≥ 0`), then all
roots of `hahnQNorm n w k` are at least `1`. -/
theorem one_le_hahnSmallestRoot_of {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n)
    (hcond : k * (n + 1 - k) ≤ w * (n - w)) :
    1 ≤ hahnSmallestRoot n w k := by
  have heval1_nonneg : ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 ≤ (hahnQNorm n w j).eval 1 := by
    intro j hj1 hjk
    have hjw : j ≤ w := hjk.trans hk
    have hwn : w ≤ n := by omega
    have hwpos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnw_pos : (0 : ℝ) < (n : ℝ) - (w : ℝ) := by
      have : (w : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : w < n)
      linarith
    have hden_pos : (0 : ℝ) < (w : ℝ) * ((n : ℝ) - (w : ℝ)) := mul_pos hwpos hnw_pos
    rw [hahnQNorm_eval_one (by omega) hwn, sub_nonneg, div_le_one hden_pos]
    have hnat_j : j * (n + 1 - j) ≤ k * (n + 1 - k) := by
      have h1 : (j : ℤ) ≤ (k : ℤ) := by exact_mod_cast hjk
      have h2 : (k : ℤ) + (j : ℤ) ≤ (n : ℤ) + 1 := by exact_mod_cast (by omega : k + j ≤ n + 1)
      have hdiff : (k : ℤ) * ((n : ℤ) + 1 - k) - (j : ℤ) * ((n : ℤ) + 1 - j) =
          (k - j) * ((n + 1 : ℤ) - k - j) := by ring
      have hprod : 0 ≤ ((k : ℤ) - j) * ((n + 1 : ℤ) - k - j) :=
        mul_nonneg (sub_nonneg.mpr h1) (by linarith)
      have hZ : (j : ℤ) * ((n : ℤ) + 1 - j) ≤ (k : ℤ) * ((n : ℤ) + 1 - k) := by linarith
      have hZnat : ((j * (n + 1 - j) : ℕ) : ℤ) ≤ ((k * (n + 1 - k) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          Nat.cast_add, Nat.cast_one]
        exact hZ
      exact Nat.cast_le.mp hZnat
    have hnat_le : j * (n + 1 - j) ≤ w * (n - w) := hnat_j.trans hcond
    have hR : ((j * (n + 1 - j) : ℕ) : ℝ) ≤ ((w * (n - w) : ℕ) : ℝ) := by exact_mod_cast hnat_le
    rw [Nat.cast_mul, Nat.cast_sub (by omega : j ≤ n + 1), Nat.cast_add, Nat.cast_one] at hR
    rw [Nat.cast_mul, Nat.cast_sub hwn] at hR
    exact hR
  simpa only [hahnFamily_poly, hahnSmallestRoot] using
    (hahnFamily hw).one_le_smallestRoot_of_eval_one_nonneg hk1 hk
      (by simpa only [hahnFamily_poly] using heval1_nonneg)

end HahnRoots

/-! ### Hahn Jacobi tridiagonal Rayleigh bound and closed-form window -/

section RayleighBound

/-- **Rayleigh quotient lower bound for `hahnSmallestRoot n w t`**: for every unit vector `u` on
`range t`, the Rayleigh quotient `uᵀ T_t u` of the symmetric Hahn Jacobi matrix `T_t` bounds
`hahnSmallestRoot n w t` from above. -/
theorem hahn_rayleigh_bound {n w t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ w) (hw : 2 * w ≤ n)
    (u : ℕ → ℝ) (hu : ∑ k ∈ range t, (u k) ^ 2 = 1) :
    hahnSmallestRoot n w t ≤
      ∑ j ∈ range t, hahnB n w j * (u j) ^ 2 -
        2 * ∑ j ∈ range (t - 1),
          Real.sqrt (hahnA n w j * hahnC n w (j + 1)) * (u j * u (j + 1)) := by
  simpa only [hahnFamily_poly, hahnFamily_b, hahnFamily_a, hahnFamily_c, hahnSmallestRoot,
    hu, mul_one] using (hahnFamily hw).rayleigh_bound ht1 ht u

/-- Closed-form window upper bound on `hahnSmallestRoot n w t` for any window `[t - m, t)` with
`1 ≤ m ≤ t < w` and `2 * w ≤ n`. -/
theorem hahnSmallestRoot_le_window {n w t m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ t) (ht : t < w)
    (hw : 2 * w ≤ n) :
    hahnSmallestRoot n w t ≤
      ((n : ℝ) + 1) * ((w : ℝ) - ((t : ℝ) - m) + 1) * ((n : ℝ) - w - ((t : ℝ) - m) + 1) /
          ((n : ℝ) - 2 * t) ^ 2 -
        2 * (1 - 1 / (m : ℝ)) *
          (((w : ℝ) - t) * ((n : ℝ) - w - t) *
            Real.sqrt ((((t : ℝ) - m) + 1) * ((n : ℝ) + 1 - t)) /
              ((n : ℝ) + 1 - 2 * ((t : ℝ) - m)) ^ 2) := by
  let k0 : ℕ := t - m
  have hk0R : (k0 : ℝ) = (t : ℝ) - (m : ℝ) := Nat.cast_sub hm
  have ht1 : 1 ≤ t := hm1.trans hm
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  let u : ℕ → ℝ := fun k => if k0 ≤ k ∧ k < t then 1 / Real.sqrt (m : ℝ) else 0
  have hIco_card : (Ico k0 t).card = m := by
    rw [Nat.card_Ico]; dsimp only [k0]; omega
  have hu_norm : ∑ k ∈ range t, (u k) ^ 2 = 1 := by
    have hflt : (range t).filter (fun k => k0 ≤ k ∧ k < t) = Ico k0 t := by
      ext k; simp only [mem_filter, mem_range, mem_Ico]; omega
    have hterm : ∀ k : ℕ, (u k) ^ 2 = if k0 ≤ k ∧ k < t then 1 / (m : ℝ) else 0 := by
      intro k; dsimp only [u]; split_ifs <;> simp [Real.sq_sqrt hmpos.le]
    simp_rw [hterm, ← sum_filter, hflt, sum_const, hIco_card, nsmul_eq_mul]
    field_simp [hmpos.ne']
  have hray := hahn_rayleigh_bound ht1 ht.le hw u hu_norm
  have hden2t_pos : (0 : ℝ) < (n : ℝ) - 2 * t := by
    have : 2 * (t : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 * t < n)
    linarith
  have hdenk0_pos : (0 : ℝ) < (n : ℝ) + 1 - 2 * (k0 : ℝ) := by
    have hlt : 2 * k0 < n + 1 := by dsimp only [k0]; omega
    have : 2 * (k0 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast hlt
    linarith
  have hwt_nonneg : (0 : ℝ) ≤ (w : ℝ) - t := by
    have : (t : ℝ) ≤ w := by exact_mod_cast ht.le
    linarith
  have hnwt_nonneg : (0 : ℝ) ≤ (n : ℝ) - w - t := by
    have : (w : ℝ) + t ≤ n := by exact_mod_cast (by omega : w + t ≤ n)
    linarith
  have hwk0_nonneg : (0 : ℝ) ≤ (w : ℝ) - k0 + 1 := by
    have hle : k0 ≤ w := by dsimp only [k0]; omega
    have : (k0 : ℝ) ≤ w := by exact_mod_cast hle
    linarith
  have hnwk0_nonneg : (0 : ℝ) ≤ (n : ℝ) - w - k0 + 1 := by
    have hle : w + k0 ≤ n := by dsimp only [k0]; omega
    have : (w : ℝ) + k0 ≤ n := by exact_mod_cast hle
    linarith
  let B_up : ℝ :=
    ((n : ℝ) + 1) * ((w : ℝ) - k0 + 1) * ((n : ℝ) - w - k0 + 1) / ((n : ℝ) - 2 * t) ^ 2
  have hB_le : ∀ j ∈ Ico k0 t, hahnB n w j ≤ B_up := by
    intro j hj
    have hj_ge : k0 ≤ j := (mem_Ico.mp hj).1
    have hj_lt : j < t := (mem_Ico.mp hj).2
    have hjk0R : (k0 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj_ge
    have hjtR : (j : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hj_lt
    have hwj_nonneg : (0 : ℝ) ≤ (w : ℝ) - j := by
      have : (j : ℝ) ≤ w := by exact_mod_cast (by omega : j ≤ w)
      linarith
    have hnwj_nonneg : (0 : ℝ) ≤ (n : ℝ) - w - j := by
      have : (w : ℝ) + j ≤ n := by exact_mod_cast (by omega : w + j ≤ n)
      linarith
    have hn1j_nonneg : (0 : ℝ) ≤ (n : ℝ) + 1 - j := by
      have : (j : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : j ≤ n + 1)
      linarith
    have hdenA1 : (n : ℝ) - 2 * t ≤ (n : ℝ) + 1 - 2 * j := by linarith
    have hdenA2 : (n : ℝ) - 2 * t ≤ (n : ℝ) - 2 * j := by linarith
    have hdenC1 : (n : ℝ) - 2 * t ≤ (n : ℝ) + 2 - 2 * j := by linarith
    have hA_le :
        -hahnA n w j ≤
          ((n : ℝ) + 1 - j) * ((w : ℝ) - k0 + 1) * ((n : ℝ) - w - k0 + 1) /
            ((n : ℝ) - 2 * t) ^ 2 := by
      rw [hahnA, neg_div, neg_neg]
      have hnum : ((n : ℝ) + 1 - j) * ((w : ℝ) - j) * ((n : ℝ) - w - j) ≤
          ((n : ℝ) + 1 - j) * ((w : ℝ) - k0 + 1) * ((n : ℝ) - w - k0 + 1) := by
        gcongr <;> linarith
      have hden : ((n : ℝ) - 2 * t) ^ 2 ≤ ((n : ℝ) + 1 - 2 * j) * ((n : ℝ) - 2 * j) := by
        rw [sq]
        exact mul_le_mul hdenA1 hdenA2 hden2t_pos.le (hden2t_pos.le.trans hdenA1)
      exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hden2t_pos) hden
    have hC_le :
        -hahnC n w j ≤
          (j : ℝ) * ((w : ℝ) - k0 + 1) * ((n : ℝ) - w - k0 + 1) / ((n : ℝ) - 2 * t) ^ 2 := by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [hahnC, ite_eq_left rfl, neg_zero]
        positivity
      · rw [hahnC, ite_eq_right hjpos.ne', neg_div, neg_neg]
        have hnum : (j : ℝ) * ((w : ℝ) - j + 1) * ((n : ℝ) - w - j + 1) ≤
            (j : ℝ) * ((w : ℝ) - k0 + 1) * ((n : ℝ) - w - k0 + 1) := by
          gcongr
        have hden : ((n : ℝ) - 2 * t) ^ 2 ≤ ((n : ℝ) + 2 - 2 * j) * ((n : ℝ) + 1 - 2 * j) := by
          rw [sq]
          exact mul_le_mul hdenC1 hdenA1 hden2t_pos.le (hden2t_pos.le.trans hdenC1)
        exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hden2t_pos) hden
    rw [hahnB]
    calc -hahnA n w j - hahnC n w j
        = (-hahnA n w j) + (-hahnC n w j) := by ring
      _ ≤ ((n : ℝ) + 1 - j) * ((w : ℝ) - k0 + 1) * ((n : ℝ) - w - k0 + 1) /
              ((n : ℝ) - 2 * t) ^ 2 +
            (j : ℝ) * ((w : ℝ) - k0 + 1) * ((n : ℝ) - w - k0 + 1) / ((n : ℝ) - 2 * t) ^ 2 :=
          add_le_add hA_le hC_le
      _ = B_up := by dsimp only [B_up]; ring
  let ac_lo : ℝ :=
    ((w : ℝ) - t) * ((n : ℝ) - w - t) * Real.sqrt (((k0 : ℝ) + 1) * ((n : ℝ) + 1 - t)) /
      ((n : ℝ) + 1 - 2 * (k0 : ℝ)) ^ 2
  have hac_nonneg : 0 ≤ ac_lo := by
    have : 0 ≤ ((k0 : ℝ) + 1) * ((n : ℝ) + 1 - t) := by
      have : (t : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : t ≤ n + 1)
      positivity
    dsimp only [ac_lo]
    positivity
  have hAC_ge : ∀ j ∈ Ico k0 (t - 1),
      ac_lo ≤ Real.sqrt (hahnA n w j * hahnC n w (j + 1)) := by
    intro j hj
    have hj_ge : k0 ≤ j := (mem_Ico.mp hj).1
    have hj_lt : j < t - 1 := (mem_Ico.mp hj).2
    have hjk0R : (k0 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj_ge
    have hjt2R : (j : ℝ) + 2 ≤ (t : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ t)
    have hAneg : hahnA n w j < 0 := hahnA_neg (by omega) hw
    have hCneg : hahnC n w (j + 1) < 0 := hahnC_neg (Nat.succ_pos j) (by omega) hw
    have hprod_eq :
        hahnA n w j * hahnC n w (j + 1) =
          (((w : ℝ) - j) ^ 2 * ((n : ℝ) - w - j) ^ 2 * (((j : ℝ) + 1) * ((n : ℝ) + 1 - j))) /
            (((n : ℝ) + 1 - 2 * j) * ((n : ℝ) - 2 * j) ^ 2 * ((n : ℝ) - 1 - 2 * j)) := by
      have hn12j : (n : ℝ) + 1 - 2 * j ≠ 0 := by linarith
      have hn2j : (n : ℝ) - 2 * j ≠ 0 := by linarith
      have hn01j : (n : ℝ) - 1 - 2 * j ≠ 0 := by linarith
      rw [hahnA, hahnC, ite_eq_right (Nat.succ_ne_zero j)]
      push_cast
      have hsub1 : (n : ℝ) + 2 - 2 * ((j : ℝ) + 1) = (n : ℝ) - 2 * j := by ring
      have hsub2 : (n : ℝ) + 1 - 2 * ((j : ℝ) + 1) = (n : ℝ) - 1 - 2 * j := by ring
      have hsub3 : (w : ℝ) - ((j : ℝ) + 1) + 1 = (w : ℝ) - j := by ring
      have hsub4 : (n : ℝ) - (w : ℝ) - ((j : ℝ) + 1) + 1 = (n : ℝ) - w - j := by ring
      rw [hsub1, hsub2, hsub3, hsub4]
      field_simp
    have hsq_eq :
        ac_lo ^ 2 =
          (((w : ℝ) - t) ^ 2 * ((n : ℝ) - w - t) ^ 2 * (((k0 : ℝ) + 1) * ((n : ℝ) + 1 - t))) /
            ((n : ℝ) + 1 - 2 * (k0 : ℝ)) ^ 4 := by
      have hrad_nonneg : 0 ≤ ((k0 : ℝ) + 1) * ((n : ℝ) + 1 - t) := by
        have : (t : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : t ≤ n + 1)
        positivity
      dsimp only [ac_lo]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hrad_nonneg]
      ring
    have hden_pos :
        0 < ((n : ℝ) + 1 - 2 * j) * ((n : ℝ) - 2 * j) ^ 2 * ((n : ℝ) - 1 - 2 * j) := by
      have h5 : 0 < (n : ℝ) - 1 - 2 * j := by linarith
      have h6 : 0 < (n : ℝ) - 2 * j := by linarith
      have h7 : 0 < (n : ℝ) + 1 - 2 * j := by linarith
      positivity
    have hsq_le : ac_lo ^ 2 ≤ hahnA n w j * hahnC n w (j + 1) := by
      rw [hsq_eq, hprod_eq]
      have hn1t_nonneg : 0 ≤ (n : ℝ) + 1 - t := by
        have : (t : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : t ≤ n + 1)
        linarith
      have hw_le : (w : ℝ) - t ≤ (w : ℝ) - j := by linarith
      have hnw_le : (n : ℝ) - w - t ≤ (n : ℝ) - w - j := by linarith
      have hj1_ge : (k0 : ℝ) + 1 ≤ (j : ℝ) + 1 := by linarith
      have hn1j_ge : (n : ℝ) + 1 - t ≤ (n : ℝ) + 1 - j := by linarith
      have hsq_w : ((w : ℝ) - t) ^ 2 ≤ ((w : ℝ) - j) ^ 2 := pow_le_pow_left₀ hwt_nonneg hw_le 2
      have hsq_nw : ((n : ℝ) - w - t) ^ 2 ≤ ((n : ℝ) - w - j) ^ 2 :=
        pow_le_pow_left₀ hnwt_nonneg hnw_le 2
      have hprod_mid : ((k0 : ℝ) + 1) * ((n : ℝ) + 1 - t) ≤ ((j : ℝ) + 1) * ((n : ℝ) + 1 - j) :=
        mul_le_mul hj1_ge hn1j_ge hn1t_nonneg (by positivity)
      have hnum :
          ((w : ℝ) - t) ^ 2 * ((n : ℝ) - w - t) ^ 2 * (((k0 : ℝ) + 1) * ((n : ℝ) + 1 - t)) ≤
            ((w : ℝ) - j) ^ 2 * ((n : ℝ) - w - j) ^ 2 * (((j : ℝ) + 1) * ((n : ℝ) + 1 - j)) := by
        refine mul_le_mul (mul_le_mul hsq_w hsq_nw (sq_nonneg _) (sq_nonneg _)) hprod_mid
          (mul_nonneg (by positivity) hn1t_nonneg) (by positivity)
      have hden :
          ((n : ℝ) + 1 - 2 * j) * ((n : ℝ) - 2 * j) ^ 2 * ((n : ℝ) - 1 - 2 * j) ≤
            ((n : ℝ) + 1 - 2 * (k0 : ℝ)) ^ 4 := by
        have h1 : (n : ℝ) + 1 - 2 * j ≤ (n : ℝ) + 1 - 2 * (k0 : ℝ) := by linarith
        have h2 : (n : ℝ) - 2 * j ≤ (n : ℝ) + 1 - 2 * (k0 : ℝ) := by linarith
        have h3 : (n : ℝ) - 1 - 2 * j ≤ (n : ℝ) + 1 - 2 * (k0 : ℝ) := by linarith
        have h2sq : ((n : ℝ) - 2 * j) ^ 2 ≤ ((n : ℝ) + 1 - 2 * (k0 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h2 2
        have h3' : 0 ≤ (n : ℝ) - 1 - 2 * j := by linarith
        have h1' : 0 ≤ (n : ℝ) + 1 - 2 * j := by linarith
        calc ((n : ℝ) + 1 - 2 * j) * ((n : ℝ) - 2 * j) ^ 2 * ((n : ℝ) - 1 - 2 * j)
            ≤ ((n : ℝ) + 1 - 2 * (k0 : ℝ)) * ((n : ℝ) + 1 - 2 * (k0 : ℝ)) ^ 2 *
                ((n : ℝ) + 1 - 2 * (k0 : ℝ)) :=
              mul_le_mul (mul_le_mul h1 h2sq (sq_nonneg _) hdenk0_pos.le) h3 h3' (by positivity)
          _ = ((n : ℝ) + 1 - 2 * (k0 : ℝ)) ^ 4 := by ring
      have hn1j_nonneg : 0 ≤ (n : ℝ) + 1 - j := hn1t_nonneg.trans hn1j_ge
      exact div_le_div₀
        (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (mul_nonneg (by positivity) hn1j_nonneg))
        hnum hden_pos hden
    calc ac_lo = Real.sqrt (ac_lo ^ 2) := (Real.sqrt_sq hac_nonneg).symm
      _ ≤ Real.sqrt (hahnA n w j * hahnC n w (j + 1)) := Real.sqrt_le_sqrt hsq_le
  have hdiag_up : ∑ j ∈ range t, hahnB n w j * (u j) ^ 2 ≤ B_up := by
    have hflt : (range t).filter (fun j => k0 ≤ j ∧ j < t) = Ico k0 t := by
      ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
    have hrew : ∀ j : ℕ, hahnB n w j * (u j) ^ 2 =
        if k0 ≤ j ∧ j < t then (1 / (m : ℝ)) * hahnB n w j else 0 := fun j => by
      dsimp only [u]; split_ifs <;> simp [Real.sq_sqrt hmpos.le, mul_comm]
    simp_rw [hrew, ← sum_filter, hflt, ← mul_sum]
    calc (1 / (m : ℝ)) * ∑ j ∈ Ico k0 t, hahnB n w j
        ≤ (1 / (m : ℝ)) * ∑ _j ∈ Ico k0 t, B_up :=
          mul_le_mul_of_nonneg_left (sum_le_sum hB_le) (by positivity)
      _ = B_up := by
          rw [sum_const, hIco_card, nsmul_eq_mul]
          field_simp [hmpos.ne']
  have hoff_lo :
      (1 - 1 / (m : ℝ)) * ac_lo ≤
        ∑ j ∈ range (t - 1),
          Real.sqrt (hahnA n w j * hahnC n w (j + 1)) * (u j * u (j + 1)) := by
    have hflt : (range (t - 1)).filter (fun j => k0 ≤ j ∧ j < t - 1) = Ico k0 (t - 1) := by
      ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
    have hrew : ∀ j ∈ range (t - 1),
        Real.sqrt (hahnA n w j * hahnC n w (j + 1)) * (u j * u (j + 1)) =
          if k0 ≤ j ∧ j < t - 1 then
            (1 / (m : ℝ)) * Real.sqrt (hahnA n w j * hahnC n w (j + 1))
          else 0 := fun j hj => by
      have hj_t1 : j < t - 1 := mem_range.mp hj
      have hj_t : j < t := by omega
      have hj1_t : j + 1 < t := by omega
      dsimp only [u]
      by_cases hk0j : k0 ≤ j
      · rw [ite_eq_left ⟨hk0j, hj_t⟩, ite_eq_left ⟨by omega, hj1_t⟩,
          ite_eq_left ⟨hk0j, hj_t1⟩]
        calc Real.sqrt (hahnA n w j * hahnC n w (j + 1)) *
              (1 / Real.sqrt (m : ℝ) * (1 / Real.sqrt (m : ℝ)))
            = (1 / (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ))) *
                Real.sqrt (hahnA n w j * hahnC n w (j + 1)) := by ring
          _ = (1 / (m : ℝ)) * Real.sqrt (hahnA n w j * hahnC n w (j + 1)) := by
                rw [Real.mul_self_sqrt hmpos.le]
      · rw [ite_eq_right (fun h => hk0j h.1), zero_mul, mul_zero]
        symm
        exact ite_eq_right (fun h => hk0j h.1)
    rw [sum_congr rfl hrew, ← sum_filter, hflt, ← mul_sum]
    have hIco1_card : (Ico k0 (t - 1)).card = m - 1 := by
      rw [Nat.card_Ico]; dsimp only [k0]; omega
    have hsum_ge : ((m - 1 : ℕ) : ℝ) * ac_lo ≤
        ∑ j ∈ Ico k0 (t - 1), Real.sqrt (hahnA n w j * hahnC n w (j + 1)) := by
      calc ((m - 1 : ℕ) : ℝ) * ac_lo = ∑ _j ∈ Ico k0 (t - 1), ac_lo := by
            rw [sum_const, hIco1_card, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Ico k0 (t - 1), Real.sqrt (hahnA n w j * hahnC n w (j + 1)) :=
            sum_le_sum hAC_ge
    have hcoeff : (1 - 1 / (m : ℝ)) * ac_lo = (1 / (m : ℝ)) * (((m - 1 : ℕ) : ℝ) * ac_lo) := by
      rw [Nat.cast_sub hm1, Nat.cast_one]
      field_simp [hmpos.ne']
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hfinal :=
    le_trans hray (sub_le_sub hdiag_up (mul_le_mul_of_nonneg_left hoff_lo (by norm_num)))
  simpa only [hk0R, B_up, ac_lo, mul_assoc] using hfinal

end RayleighBound

/-! ### Finite-length second MRRW code size upper bounds -/

section FiniteMRRW2

/-- **Finite-length constant-weight MRRW2 bound**: if `1 ≤ t < w`, `2 * w ≤ n`,
`(t + 1) * (n - t) ≤ w * (n - w)`, and every pair of distinct codewords in a constant-weight
code `C ⊆ BitString n` of weight `w` has Hamming distance at least `2 * hahnSmallestRoot n w t`,
then `C.card ≤ 4 * n * n.choose t`. -/
theorem mrrw2_cw_card_le {n w t : ℕ} (ht1 : 1 ≤ t) (ht : t < w) (hw : 2 * w ≤ n)
    (hcond : (t + 1) * (n - t) ≤ w * (n - w)) (C : Finset (Fin n → Bool))
    (hCw : ∀ x ∈ C, BitString.weight x = w)
    (hCd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * hahnSmallestRoot n w t ≤ (hammingDist x y : ℝ)) :
    (C.card : ℝ) ≤ 4 * (n : ℝ) * (n.choose t : ℝ) := by
  let r1 := hahnSmallestRoot n w t
  let r2 := hahnSmallestRoot n w (t + 1)
  have hr21 : r2 < r1 := hahnSmallestRoot_succ_lt ht1 ht hw
  have h1r2 : 1 ≤ r2 := by
    have hcond' : (t + 1) * (n + 1 - (t + 1)) ≤ w * (n - w) := by
      rwa [show n + 1 - (t + 1) = n - t by omega]
    exact one_le_hahnSmallestRoot_of (Nat.succ_pos t) ht hw hcond'
  let fp : Polynomial ℝ := hahnQNorm n w t + hahnQNorm n w (t + 1)
  let f : ℝ → ℝ := fun x => fp.eval x
  have hfeq : ∀ x : ℝ, f x = (hahnQNorm n w t).eval x + (hahnQNorm n w (t + 1)).eval x :=
    fun x => by simp [f, fp]
  have hf_r2_pos : 0 < f r2 := by
    have h1 := hahnQNorm_pos_of_lt_smallestRoot ht1 ht.le hw hr21
    have h2 := hahnSmallestRoot_eval_eq_zero (Nat.succ_pos t) ht hw
    rw [hfeq]
    linarith
  have hf_r1_neg : f r1 < 0 := by
    have h1 := hahnSmallestRoot_eval_eq_zero ht1 ht.le hw
    have h2 := hahnQNorm_succ_eval_smallestRoot_neg ht1 ht hw
    rw [hfeq]
    linarith
  have hf_cont : ContinuousOn f (Set.Icc r2 r1) := (Polynomial.continuous fp).continuousOn
  obtain ⟨a, haI, ha0⟩ := intermediate_value_Icc' hr21.le hf_cont ⟨hf_r1_neg.le, hf_r2_pos.le⟩
  have har2 : r2 < a :=
    lt_of_le_of_ne haI.1 (fun h => by rw [← h] at ha0; linarith)
  have har1 : a < r1 :=
    lt_of_le_of_ne haI.2 (fun h => by rw [h] at ha0; linarith)
  have ha1 : 1 < a := h1r2.trans_lt har2
  have ha_sum0 : (hahnQNorm n w t).eval a + (hahnQNorm n w (t + 1)).eval a = 0 := by
    rw [← hfeq]; exact ha0
  let g : ℕ → ℝ := fun k => if k = t then 1 else if k = t + 1 then 1 else 0
  let r : ℕ → ℝ := fun k => if k ≤ t then hahnMult n k * (hahnQNorm n w k).eval a else 0
  let G : Polynomial ℝ := ∑ k ∈ range (w + 1), Polynomial.C (g k) * hahnQNorm n w k
  let Q : Polynomial ℝ := ∑ k ∈ range (w + 1), Polynomial.C (r k) * hahnQNorm n w k
  have hg : ∀ k ∈ range (w + 1), 0 ≤ g k := fun k _ => by dsimp only [g]; split_ifs <;> norm_num
  have hqa_pos : ∀ k ≤ t, 0 < (hahnQNorm n w k).eval a := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [hahnQNorm_zero, eval_one]; exact zero_lt_one
    · have har : a < hahnSmallestRoot n w k :=
        har1.trans_le (hahnSmallestRoot_anti hkpos hk ht.le hw)
      exact hahnQNorm_pos_of_lt_smallestRoot hkpos (hk.trans ht.le) hw har
  have hr : ∀ k ∈ range (w + 1), 0 ≤ r k := fun k _ => by
    dsimp only [r]
    split_ifs with hkt
    · exact mul_nonneg (hahnMult_pos (by omega)).le (hqa_pos k hkt).le
    · exact le_rfl
  have hmt_pos : 0 < hahnMult n t := hahnMult_pos (by omega)
  have hc0_eq : ∑ k ∈ range (w + 1), g k * r k / hahnMult n k = (hahnQNorm n w t).eval a := by
    rw [← add_sum_erase (range (w + 1)) _ (mem_range.mpr (by omega : t < w + 1))]
    have hrest : ∑ k ∈ (range (w + 1)).erase t, g k * r k / hahnMult n k = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hkt : k ≠ t := (mem_erase.mp hk).1
      dsimp only [g, r]
      rw [ite_eq_right hkt]
      by_cases hkt1 : k = t + 1
      · rw [ite_eq_left hkt1, ite_eq_right (by omega : ¬(k ≤ t)), mul_zero, zero_div]
      · rw [ite_eq_right hkt1, zero_mul, zero_div]
    rw [hrest, add_zero]
    dsimp only [g, r]
    rw [ite_eq_left rfl, ite_eq_left le_rfl, one_mul, mul_div_cancel_left₀ _ hmt_pos.ne']
  have hc0 : 0 < ∑ k ∈ range (w + 1), g k * r k / hahnMult n k := by
    rw [hc0_eq]; exact hqa_pos t le_rfl
  have hG_eval : ∀ x : ℝ, G.eval x = (hahnQNorm n w t).eval x + (hahnQNorm n w (t + 1)).eval x := by
    intro x
    rw [show G = ∑ k ∈ range (w + 1), Polynomial.C (g k) * hahnQNorm n w k from rfl,
      eval_finset_sum]
    rw [← add_sum_erase _ _ (mem_range.mpr (by omega : t < w + 1))]
    rw [← add_sum_erase _ _ (mem_erase.mpr ⟨by omega, mem_range.mpr (by omega : t + 1 < w + 1)⟩)]
    have hrest :
        ∑ k ∈ ((range (w + 1)).erase t).erase (t + 1),
            (Polynomial.C (g k) * hahnQNorm n w k).eval x = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have h1 := (mem_erase.mp hk).1
      have h2 := (mem_erase.mp (mem_erase.mp hk).2).1
      dsimp only [g]
      rw [ite_eq_right h2, ite_eq_right h1, C_0, zero_mul, eval_zero]
    rw [hrest, add_zero]
    dsimp only [g]
    rw [ite_eq_left rfl, ite_eq_right (by omega : ¬(t + 1 = t)), ite_eq_left rfl]
    simp
  have hQ_eval : ∀ x : ℝ,
      Q.eval x = ∑ k ∈ range (t + 1),
        hahnMult n k * (hahnQNorm n w k).eval x * (hahnQNorm n w k).eval a := by
    intro x
    rw [show Q = ∑ k ∈ range (w + 1), Polynomial.C (r k) * hahnQNorm n w k from rfl,
      eval_finset_sum]
    have hflt : (range (w + 1)).filter (fun k => k ≤ t) = range (t + 1) := by
      ext k; simp only [mem_filter, mem_range]; omega
    have hrew : ∀ k ∈ range (w + 1), (Polynomial.C (r k) * hahnQNorm n w k).eval x =
        if k ≤ t then
          hahnMult n k * (hahnQNorm n w k).eval x * (hahnQNorm n w k).eval a
        else 0 := by
      intro k _
      dsimp only [r]
      split_ifs with hkt
      · simp only [eval_mul, eval_C]; ring
      · simp
    rw [sum_congr rfl hrew, ← sum_filter, hflt]
  have hCD_prod : ∀ x : ℝ,
      ((-hahnA n w t) * hahnMult n t * (hahnQNorm n w t).eval a) * G.eval x =
        (a - x) * Q.eval x := by
    intro x
    have hcd := hahn_christoffel_darboux ht hw x a
    rw [← hQ_eval x] at hcd
    rw [hG_eval x]
    have hqt1a : (hahnQNorm n w (t + 1)).eval a = -(hahnQNorm n w t).eval a := by linarith
    rw [hqt1a] at hcd
    calc ((-hahnA n w t) * hahnMult n t * (hahnQNorm n w t).eval a) *
          ((hahnQNorm n w t).eval x + (hahnQNorm n w (t + 1)).eval x)
        = (-hahnA n w t) * hahnMult n t *
            ((hahnQNorm n w (t + 1)).eval x * (hahnQNorm n w t).eval a -
              (hahnQNorm n w t).eval x * (-(hahnQNorm n w t).eval a)) := by ring
      _ = (a - x) * Q.eval x := hcd
  have hfac_pos : 0 < (-hahnA n w t) * hahnMult n t * (hahnQNorm n w t).eval a :=
    mul_pos (mul_pos (neg_pos.mpr (hahnA_neg ht hw)) hmt_pos) (hqa_pos t le_rfl)
  have hGQ_nonpos : ∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      (G * Q).eval ((hammingDist u v / 2 : ℕ) : ℝ) ≤ 0 := by
    intro u hu v hv huv
    let x : ℝ := ((hammingDist u v / 2 : ℕ) : ℝ)
    have hhd_even := hammingDist_eq_two_mul_sub_card_inter_supportEquiv (hCw u hu) (hCw v hv)
    have hx2 : 2 * x = (hammingDist u v : ℝ) := by
      have hdiv : 2 * (hammingDist u v / 2) = hammingDist u v := by omega
      dsimp only [x]
      exact_mod_cast hdiv
    have har : a < x := by
      have := hCd u hu v hv huv
      linarith [har1, hx2]
    have hscaled :
        ((-hahnA n w t) * hahnMult n t * (hahnQNorm n w t).eval a) * (G * Q).eval x =
          (a - x) * (Q.eval x) ^ 2 := by
      rw [eval_mul]
      calc ((-hahnA n w t) * hahnMult n t * (hahnQNorm n w t).eval a) * (G.eval x * Q.eval x)
          = (((-hahnA n w t) * hahnMult n t * (hahnQNorm n w t).eval a) * G.eval x) * Q.eval x := by
            ring
        _ = (a - x) * (Q.eval x) ^ 2 := by rw [hCD_prod x]; ring
    have hrhs_nonpos : (a - x) * (Q.eval x) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    rw [← hscaled] at hrhs_nonpos
    by_contra hgt
    have hpos : 0 < (G * Q).eval x := not_le.mp hgt
    linarith [mul_pos hfac_pos hpos]
  have hlp := cw_bitstring_delsarte_lp_bound_prod hw C hCw hg hr hc0 rfl rfl hGQ_nonpos
  have hG0 : G.eval 0 = 2 := by
    rw [hG_eval 0, hahnQNorm_eval_zero, hahnQNorm_eval_zero]; norm_num
  have hQ0 : a * Q.eval 0 = 2 * ((-hahnA n w t) * hahnMult n t * (hahnQNorm n w t).eval a) := by
    have h0 := hCD_prod 0
    rw [hG0, sub_zero] at h0
    linarith
  have hdiv_eq :
      (G.eval 0 * Q.eval 0) / ∑ k ∈ range (w + 1), g k * r k / hahnMult n k =
        4 * (-hahnA n w t) * hahnMult n t / a := by
    rw [hG0, hc0_eq]
    have hqt_ne : (hahnQNorm n w t).eval a ≠ 0 := (hqa_pos t le_rfl).ne'
    have ha_ne : a ≠ 0 := (zero_lt_one.trans ha1).ne'
    have hQ0_eq : Q.eval 0 =
        2 * ((-hahnA n w t) * hahnMult n t * (hahnQNorm n w t).eval a) / a := by
      exact (eq_div_iff ha_ne).mpr (by linarith)
    rw [hQ0_eq]
    field_simp [hqt_ne, ha_ne]
    ring
  rw [hdiv_eq] at hlp
  have hAm_le : (-hahnA n w t) * hahnMult n t ≤ (n : ℝ) * (n.choose t : ℝ) := by
    have hn1t_ne : (n : ℝ) + 1 - (t : ℝ) ≠ 0 := by
      have : (t : ℝ) ≤ n := by exact_mod_cast (by omega : t ≤ n)
      linarith
    have hn12t_ne : (n : ℝ) + 1 - 2 * (t : ℝ) ≠ 0 := by
      have : 2 * (t : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * t < n + 1)
      linarith
    have hden2t_pos : 0 < (n : ℝ) - 2 * (t : ℝ) := by
      have : 2 * (t : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 * t < n)
      linarith
    have hmult_eq :
        hahnMult n t = (n.choose t : ℝ) * (((n : ℝ) + 1 - 2 * t) / ((n : ℝ) + 1 - t)) := by
      have hnat : n.choose (t - 1) * (n + 1 - t) = n.choose t * t := by
        have h := (Nat.choose_succ_right_eq n (t - 1)).symm
        rw [Nat.sub_add_cancel ht1] at h
        have hsub : n - (t - 1) = n + 1 - t := by omega
        rwa [hsub] at h
      have hcast :
          (n.choose (t - 1) : ℝ) * ((n : ℝ) + 1 - (t : ℝ)) = (n.choose t : ℝ) * (t : ℝ) := by
        have hR : ((n.choose (t - 1) * (n + 1 - t) : ℕ) : ℝ) = ((n.choose t * t : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : t ≤ n + 1),
          Nat.cast_add, Nat.cast_one] at hR
        exact hR
      rw [hahnMult, ite_eq_right (by omega : t ≠ 0)]
      have hc_eq : (n.choose (t - 1) : ℝ) =
          (n.choose t : ℝ) * (t : ℝ) / ((n : ℝ) + 1 - (t : ℝ)) := by
        exact (eq_div_iff hn1t_ne).mpr hcast
      rw [hc_eq]
      field_simp [hn1t_ne]
      ring
    have hprod :
        (-hahnA n w t) * hahnMult n t =
          (n.choose t : ℝ) * (((w : ℝ) - t) * ((n : ℝ) - w - t) / ((n : ℝ) - 2 * t)) := by
      have hA_eq : -hahnA n w t =
          (((n : ℝ) + 1 - t) * ((w : ℝ) - t) * ((n : ℝ) - w - t)) *
            ((n : ℝ) + 1 - 2 * t)⁻¹ * ((n : ℝ) - 2 * t)⁻¹ := by
        rw [hahnA, neg_div, neg_neg, div_eq_mul_inv, mul_inv]
        ring
      rw [hA_eq, hmult_eq, div_eq_mul_inv]
      calc ((((n : ℝ) + 1 - t) * ((w : ℝ) - t) * ((n : ℝ) - w - t)) *
              ((n : ℝ) + 1 - 2 * t)⁻¹ * ((n : ℝ) - 2 * t)⁻¹) *
            ((n.choose t : ℝ) * (((n : ℝ) + 1 - 2 * t) * ((n : ℝ) + 1 - t)⁻¹))
          = (n.choose t : ℝ) * (((w : ℝ) - t) * ((n : ℝ) - w - t) * ((n : ℝ) - 2 * t)⁻¹) *
              ((((n : ℝ) + 1 - t) * ((n : ℝ) + 1 - t)⁻¹) *
                (((n : ℝ) + 1 - 2 * t) * ((n : ℝ) + 1 - 2 * t)⁻¹)) := by ring
        _ = (n.choose t : ℝ) * (((w : ℝ) - t) * ((n : ℝ) - w - t) / ((n : ℝ) - 2 * t)) := by
            rw [mul_inv_cancel₀ hn1t_ne, mul_inv_cancel₀ hn12t_ne, div_eq_mul_inv]
            ring
    have hwt_nonneg : 0 ≤ (w : ℝ) - t := by
      have : (t : ℝ) ≤ w := by exact_mod_cast ht.le
      linarith
    have hwt_le : (w : ℝ) - t ≤ (n : ℝ) - 2 * t := by
      have hwn : 2 * (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hw
      linarith
    have hnwt_le : (n : ℝ) - w - t ≤ (n : ℝ) := by
      have : 0 ≤ (w : ℝ) + t := by positivity
      linarith
    have hfrac_le : ((w : ℝ) - t) * ((n : ℝ) - w - t) / ((n : ℝ) - 2 * t) ≤ (n : ℝ) := by
      rw [div_le_iff₀ hden2t_pos]
      calc ((w : ℝ) - t) * ((n : ℝ) - w - t)
          ≤ ((n : ℝ) - 2 * t) * (n : ℝ) :=
            mul_le_mul hwt_le hnwt_le (by
              have : (w : ℝ) + t ≤ n := by exact_mod_cast (by omega : w + t ≤ n)
              linarith) hden2t_pos.le
        _ = (n : ℝ) * ((n : ℝ) - 2 * t) := by ring
    rw [hprod]
    calc (n.choose t : ℝ) * (((w : ℝ) - t) * ((n : ℝ) - w - t) / ((n : ℝ) - 2 * t))
        ≤ (n.choose t : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hfrac_le (Nat.cast_nonneg _)
      _ = (n : ℝ) * (n.choose t : ℝ) := by ring
  have hAm_nonneg : 0 ≤ 4 * (-hahnA n w t) * hahnMult n t :=
    mul_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr (hahnA_neg ht hw).le)) hmt_pos.le
  calc (C.card : ℝ) ≤ 4 * (-hahnA n w t) * hahnMult n t / a := hlp
    _ ≤ 4 * (-hahnA n w t) * hahnMult n t := div_le_self hAm_nonneg ha1.le
    _ = 4 * ((-hahnA n w t) * hahnMult n t) := by ring
    _ ≤ 4 * ((n : ℝ) * (n.choose t : ℝ)) := mul_le_mul_of_nonneg_left hAm_le (by norm_num)
    _ = 4 * (n : ℝ) * (n.choose t : ℝ) := by ring

/-- **Finite-length general binary MRRW2 code size bound**: by translating onto a dense Hamming
sphere of weight `w`, any code `C ⊆ BitString n` of minimum distance at least
`2 * hahnSmallestRoot n w t` satisfies
`C.card * n.choose w ≤ 2 ^ n * (4 * n * n.choose t)`. -/
theorem mrrw2_code_card_le {n w t : ℕ} (ht1 : 1 ≤ t) (ht : t < w) (hw : 2 * w ≤ n)
    (hcond : (t + 1) * (n - t) ≤ w * (n - w)) (C : Finset (Fin n → Bool))
    (hCd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * hahnSmallestRoot n w t ≤ (hammingDist x y : ℝ)) :
    (C.card : ℝ) * (n.choose w : ℝ) ≤ (2 : ℝ) ^ n * (4 * (n : ℝ) * (n.choose t : ℝ)) := by
  obtain ⟨v, hv⟩ := exists_card_mul_choose_le_pow_mul_filter_hammingDist_eq C w
  simp only [Fintype.card_fin] at hv
  let F : Finset (Fin n → Bool) := C.filter fun c => hammingDist c v = w
  let S : Finset (Fin n → Bool) := F.image (· + v)
  have hSw : ∀ x ∈ S, BitString.weight x = w := by
    intro x hx
    rcases mem_image.mp hx with ⟨c, hc, rfl⟩
    rw [← BitString.hammingDist_eq_weight_add]
    exact (mem_filter.mp hc).2
  have hS_inj : Function.Injective (fun c : Fin n → Bool => c + v) := add_left_injective v
  have hSd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * hahnSmallestRoot n w t ≤ (hammingDist x y : ℝ) := by
    intro x hx y hy hxy
    rcases mem_image.mp hx with ⟨c1, hc1, rfl⟩
    rcases mem_image.mp hy with ⟨c2, hc2, rfl⟩
    have hc12 : c1 ≠ c2 := fun h => hxy (congrArg (· + v) h)
    have hhd : hammingDist (c1 + v) (c2 + v) = hammingDist c1 c2 := by
      rw [BitString.hammingDist_eq_weight_add, BitString.hammingDist_eq_weight_add]
      have heq : (c1 + v) + (c2 + v) = c1 + c2 := by
        funext i
        simp only [Pi.add_apply]
        cases c1 i <;> cases c2 i <;> cases v i <;> decide
      rw [heq]
    rw [hhd]
    exact hCd c1 (mem_filter.mp hc1).1 c2 (mem_filter.mp hc2).1 hc12
  have hS_le : (S.card : ℝ) ≤ 4 * (n : ℝ) * (n.choose t : ℝ) :=
    mrrw2_cw_card_le ht1 ht hw hcond S hSw hSd
  have hS_eq : S.card = F.card := card_image_of_injective F hS_inj
  have hvR : (C.card : ℝ) * (n.choose w : ℝ) ≤ (2 : ℝ) ^ n * (F.card : ℝ) := by exact_mod_cast hv
  calc (C.card : ℝ) * (n.choose w : ℝ) ≤ (2 : ℝ) ^ n * (F.card : ℝ) := hvR
    _ = (2 : ℝ) ^ n * (S.card : ℝ) := by rw [hS_eq]
    _ ≤ (2 : ℝ) ^ n * (4 * (n : ℝ) * (n.choose t : ℝ)) :=
        mul_le_mul_of_nonneg_left hS_le (by positivity)

end FiniteMRRW2

/-! ### Asymptotic second MRRW bound and comparison with MRRW1 -/

section AsymptoticMRRW2

open Filter

/-- The MRRW2 auxiliary entropy transform
`g(x) = binEntropy ((1 - √(1 - x)) / 2) / log 2` for `x ∈ [0, 1]`. -/
@[expose] noncomputable def mrrw2Transform (x : ℝ) : ℝ :=
  Real.binEntropy ((1 - Real.sqrt (1 - x)) / 2) / Real.log 2

/-- The two-parameter MRRW2 asymptotic rate expression
`1 + g(u ^ 2) - g(u ^ 2 + 2 * δ * u + 2 * δ)` [McElieceRodemichRumseyWelch1977]. -/
@[expose] noncomputable def mrrw2ParamRate (δ u : ℝ) : ℝ :=
  1 + mrrw2Transform (u ^ 2) - mrrw2Transform (u ^ 2 + 2 * δ * u + 2 * δ)

/-- **The second McEliece–Rodemich–Rumsey–Welch asymptotic rate bound**
`R₂(δ) = inf_{u ∈ [0, 1 - 2 δ]} (1 + g(u²) - g(u² + 2 δ u + 2 δ))`
[McElieceRodemichRumseyWelch1977]. -/
@[expose] noncomputable def mrrw2Rate (δ : ℝ) : ℝ :=
  sInf (mrrw2ParamRate δ '' Set.Icc 0 (1 - 2 * δ))

@[simp]
theorem mrrw2Transform_zero : mrrw2Transform 0 = 0 := by
  simp [mrrw2Transform]

@[simp]
theorem mrrw2Transform_one : mrrw2Transform 1 = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp [mrrw2Transform, one_div, Real.binEntropy_two_inv, div_self hlog2]

theorem mrrw2Transform_nonneg {x : ℝ} (hx0 : 0 ≤ x) : 0 ≤ mrrw2Transform x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hs0 : 0 ≤ Real.sqrt (1 - x) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (1 - x) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  exact div_nonneg (Real.binEntropy_nonneg (by linarith) (by linarith)) hlog2.le

theorem mrrw2Transform_le_one (x : ℝ) : mrrw2Transform x ≤ 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact (div_le_one hlog2).mpr Real.binEntropy_le_log_two

private lemma continuous_mrrw2Transform : Continuous mrrw2Transform := by
  unfold mrrw2Transform
  fun_prop

private lemma continuous_mrrw2ParamRate_left (u : ℝ) :
    Continuous fun δ => mrrw2ParamRate δ u := by
  unfold mrrw2ParamRate
  have hc := continuous_mrrw2Transform
  fun_prop

private lemma continuous_mrrw2ParamRate_right (δ : ℝ) : Continuous (mrrw2ParamRate δ) := by
  unfold mrrw2ParamRate
  have hc := continuous_mrrw2Transform
  fun_prop

@[simp]
theorem mrrw2ParamRate_zero (u : ℝ) : mrrw2ParamRate 0 u = 1 := by
  simp [mrrw2ParamRate]

theorem mrrw2ParamRate_endpt (δ : ℝ) : mrrw2ParamRate δ (1 - 2 * δ) = mrrw1Rate δ := by
  have hsq : (1 - 2 * δ) ^ 2 + 2 * δ * (1 - 2 * δ) + 2 * δ = 1 := by ring
  have h1s : 1 - (1 - 2 * δ) ^ 2 = (2 : ℝ) ^ 2 * (δ * (1 - δ)) := by ring
  rw [mrrw2ParamRate, hsq, mrrw2Transform_one, add_sub_cancel_left, mrrw2Transform, mrrw1Rate,
    h1s, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  congr 2
  ring

theorem mrrw2ParamRate_nonneg (δ u : ℝ) : 0 ≤ mrrw2ParamRate δ u := by
  have h1 := mrrw2Transform_nonneg (sq_nonneg u)
  have h2 := mrrw2Transform_le_one (u ^ 2 + 2 * δ * u + 2 * δ)
  rw [mrrw2ParamRate]
  linarith

theorem mrrw2Rate_nonneg {δ : ℝ} (hδ : δ ≤ 1 / 2) : 0 ≤ mrrw2Rate δ := by
  have hne : (Set.Icc (0 : ℝ) (1 - 2 * δ)).Nonempty := Set.nonempty_Icc.mpr (by linarith)
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨u, -, rfl⟩
  exact mrrw2ParamRate_nonneg δ u

@[simp]
theorem mrrw2Rate_zero : mrrw2Rate 0 = 1 := by
  have hne : (Set.Icc (0 : ℝ) (1 - 2 * (0 : ℝ))).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨0, ⟨le_rfl, by norm_num⟩, mrrw2ParamRate_zero 0⟩
    rintro _ ⟨u, -, rfl⟩
    simp [mrrw2ParamRate_zero]
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨u, -, rfl⟩
    rw [mrrw2ParamRate_zero]

theorem mrrw2Rate_half : mrrw2Rate (1 / 2) = 0 := by
  have hle : mrrw2Rate (1 / 2) ≤ 0 := by
    have h0 : mrrw2ParamRate (1 / 2) 0 = 0 := by
      have h := mrrw2ParamRate_endpt (1 / 2)
      have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
        rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [show (1 - 2 * (1 / 2 : ℝ)) = 0 by norm_num, mrrw1Rate, hsq, sub_self,
        Real.binEntropy_zero, zero_div] at h
      exact h
    refine csInf_le ⟨0, ?_⟩ ⟨0, ⟨le_rfl, by norm_num⟩, h0⟩
    rintro _ ⟨u, -, rfl⟩
    exact mrrw2ParamRate_nonneg (1 / 2) u
  exact le_antisymm hle (mrrw2Rate_nonneg le_rfl)

/-- For every `δ ≤ 1 / 2`, `mrrw2Rate δ ≤ mrrw1Rate δ` (attained at the endpoint
`u = 1 - 2 * δ`). -/
theorem mrrw2Rate_le_mrrw1Rate {δ : ℝ} (hδ : δ ≤ 1 / 2) :
    mrrw2Rate δ ≤ mrrw1Rate δ := by
  refine csInf_le ⟨0, ?_⟩ ⟨1 - 2 * δ, ⟨by linarith, le_rfl⟩, mrrw2ParamRate_endpt δ⟩
  rintro _ ⟨u, -, rfl⟩
  exact mrrw2ParamRate_nonneg δ u

private lemma tendsto_inv_natCast_zero {σ : Type*} {l : Filter σ} {n : σ → ℕ}
    (hn : Tendsto (fun s => (n s : ℝ)) l atTop) :
    Tendsto (fun s => (n s : ℝ)⁻¹) l (nhds 0) :=
  tendsto_inv_atTop_zero.comp hn

private lemma sqrt_div_self {x : ℝ} (hx : 0 < x) : Real.sqrt x / x = (Real.sqrt x)⁻¹ := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  calc Real.sqrt x / x
      = Real.sqrt x / (Real.sqrt x * Real.sqrt x) := by rw [Real.mul_self_sqrt hx.le]
    _ = (Real.sqrt x)⁻¹ := by
        rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul]

private lemma tendsto_floor_mul_div {σ : Type*} {l : Filter σ} {n : σ → ℕ}
    (hn : Tendsto n l atTop) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun s => (⌊c * (n s : ℝ)⌋₊ : ℝ) / (n s : ℝ)) l (nhds c) := by
  have hnR : Tendsto (fun s => (n s : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hlo_lim : Tendsto (fun s => c - (n s : ℝ)⁻¹) l (nhds c) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := c)).sub (tendsto_inv_natCast_zero hnR)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hn.eventually_ge_atTop 1] with s hs1
    have hn_pos : (0 : ℝ) < (n s : ℝ) := Nat.cast_pos.mpr hs1
    have hlt := Nat.sub_one_lt_floor (c * (n s : ℝ))
    rw [sub_le_iff_le_add]
    have h1 := (div_le_div_iff_of_pos_right hn_pos).mpr hlt.le
    calc c = (c * (n s : ℝ) - 1 + 1) / (n s : ℝ) := by field_simp [hn_pos.ne']; ring
      _ ≤ ((⌊c * (n s : ℝ)⌋₊ : ℝ) + 1) / (n s : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hn_pos.le
      _ = (⌊c * (n s : ℝ)⌋₊ : ℝ) / (n s : ℝ) + (n s : ℝ)⁻¹ := by
          rw [add_div, one_div]
  · filter_upwards [hn.eventually_ge_atTop 1] with s hs1
    have hn_pos : (0 : ℝ) < (n s : ℝ) := Nat.cast_pos.mpr hs1
    exact (div_le_iff₀ hn_pos).mpr (Nat.floor_le (mul_nonneg hc hn_pos.le))

private lemma tendsto_sqrt_natCast_atTop {σ : Type*} {l : Filter σ} {n : σ → ℕ}
    (hn : Tendsto n l atTop) : Tendsto (fun s => Real.sqrt (n s : ℝ)) l atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)

private lemma tendsto_floor_sqrt_atTop {σ : Type*} {l : Filter σ} {n : σ → ℕ}
    (hn : Tendsto n l atTop) : Tendsto (fun s => ⌊Real.sqrt (n s : ℝ)⌋₊) l atTop := by
  refine tendsto_atTop.mpr fun K => ?_
  filter_upwards [(tendsto_sqrt_natCast_atTop hn).eventually_ge_atTop (K : ℝ)] with s hs
  exact Nat.le_floor hs

private lemma tendsto_floor_sqrt_div_zero {σ : Type*} {l : Filter σ} {n : σ → ℕ}
    (hn : Tendsto n l atTop) :
    Tendsto (fun s => (⌊Real.sqrt (n s : ℝ)⌋₊ : ℝ) / (n s : ℝ)) l (nhds 0) := by
  have hsqrt : Tendsto (fun s => Real.sqrt (n s : ℝ)) l atTop := tendsto_sqrt_natCast_atTop hn
  have hinv : Tendsto (fun s => (Real.sqrt (n s : ℝ))⁻¹) l (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [hn.eventually_ge_atTop 1] with s hs1
    have hn_pos : (0 : ℝ) < (n s : ℝ) := Nat.cast_pos.mpr hs1
    have hfl : (⌊Real.sqrt (n s : ℝ)⌋₊ : ℝ) ≤ Real.sqrt (n s : ℝ) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    calc (⌊Real.sqrt (n s : ℝ)⌋₊ : ℝ) / (n s : ℝ)
        ≤ Real.sqrt (n s : ℝ) / (n s : ℝ) := div_le_div_of_nonneg_right hfl hn_pos.le
      _ = (Real.sqrt (n s : ℝ))⁻¹ := sqrt_div_self hn_pos

private lemma tendsto_logb_quad_div_zero {σ : Type*} {l : Filter σ} {n : σ → ℕ}
    (hn : Tendsto n l atTop) :
    Tendsto (fun s => Real.logb 2 (4 * (n s : ℝ) * ((n s : ℝ) + 1)) / (n s : ℝ)) l (nhds 0) := by
  have hnR : Tendsto (fun s => (n s : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hsqrt : Tendsto (fun s => Real.sqrt (n s : ℝ)) l atTop := tendsto_sqrt_natCast_atTop hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hinv_n : Tendsto (fun s => (n s : ℝ)⁻¹) l (nhds 0) := tendsto_inv_natCast_zero hnR
  have hinv_sq : Tendsto (fun s => (Real.sqrt (n s : ℝ))⁻¹) l (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  have hupper :
      Tendsto (fun s => (Real.log 8 * (n s : ℝ)⁻¹ + 4 * (Real.sqrt (n s : ℝ))⁻¹) / Real.log 2)
        l (nhds 0) := by
    have h0 : ((Real.log 8 * 0 + 4 * 0) / Real.log 2 : ℝ) = 0 := by ring
    exact h0 ▸ (((tendsto_const_nhds (x := Real.log 8)).mul hinv_n).add
      ((tendsto_const_nhds (x := (4 : ℝ))).mul hinv_sq)).div_const (Real.log 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hn.eventually_ge_atTop 1] with s hs1
    have hn_ge : (1 : ℝ) ≤ (n s : ℝ) := by exact_mod_cast hs1
    have hquad_ge : (1 : ℝ) ≤ 4 * (n s : ℝ) * ((n s : ℝ) + 1) := by nlinarith
    exact div_nonneg (Real.logb_nonneg one_lt_two hquad_ge) (by linarith)
  · filter_upwards [hn.eventually_ge_atTop 1] with s hs1
    have hn_ge : (1 : ℝ) ≤ (n s : ℝ) := by exact_mod_cast hs1
    have hn_pos : (0 : ℝ) < (n s : ℝ) := by linarith
    have hsq_pos : 0 < Real.sqrt (n s : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hquad_pos : 0 < 4 * (n s : ℝ) * ((n s : ℝ) + 1) := by positivity
    have hquad_le : 4 * (n s : ℝ) * ((n s : ℝ) + 1) ≤ 8 * (n s : ℝ) ^ 2 := by nlinarith
    have hlog_le : Real.log (4 * (n s : ℝ) * ((n s : ℝ) + 1)) ≤
        Real.log 8 + 4 * Real.sqrt (n s : ℝ) := by
      have h1 : Real.log (4 * (n s : ℝ) * ((n s : ℝ) + 1)) ≤ Real.log (8 * (n s : ℝ) ^ 2) :=
        Real.log_le_log hquad_pos hquad_le
      have h2 : Real.log (8 * (n s : ℝ) ^ 2) =
          Real.log 8 + 4 * Real.log (Real.sqrt (n s : ℝ)) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hn_pos.ne'), Real.log_pow]
        have hnsq : (n s : ℝ) = Real.sqrt (n s : ℝ) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
        conv_lhs => rhs; rw [hnsq, Real.log_pow]
        push_cast
        ring
      have h3 : Real.log (Real.sqrt (n s : ℝ)) ≤ Real.sqrt (n s : ℝ) :=
        (Real.log_le_sub_one_of_pos hsq_pos).trans (by linarith)
      linarith
    have hlogb_eq : Real.logb 2 (4 * (n s : ℝ) * ((n s : ℝ) + 1)) / (n s : ℝ) =
        Real.log (4 * (n s : ℝ) * ((n s : ℝ) + 1)) / ((n s : ℝ) * Real.log 2) := by
      rw [Real.logb, div_div, mul_comm (Real.log 2)]
    have hdiv := div_le_div_of_nonneg_right hlog_le (mul_pos hn_pos hlog2).le
    rw [hlogb_eq]
    calc Real.log (4 * (n s : ℝ) * ((n s : ℝ) + 1)) / ((n s : ℝ) * Real.log 2)
        ≤ (Real.log 8 + 4 * Real.sqrt (n s : ℝ)) / ((n s : ℝ) * Real.log 2) := hdiv
      _ = (Real.log 8 * (n s : ℝ)⁻¹ + 4 * (Real.sqrt (n s : ℝ) / (n s : ℝ))) / Real.log 2 := by
          field_simp [hn_pos.ne', hlog2.ne']
      _ = (Real.log 8 * (n s : ℝ)⁻¹ + 4 * (Real.sqrt (n s : ℝ))⁻¹) / Real.log 2 := by
          rw [sqrt_div_self hn_pos]

private lemma hahnSmallestRoot_div_le {n w t m : ℕ}
    (hm1 : 1 ≤ m) (hmt : m ≤ t) (htw : t < w) (h2w : 2 * w ≤ n) :
    hahnSmallestRoot n w t ≤
      ((1 + 1 / (n : ℝ)) *
          ((w : ℝ) / n - ((t : ℝ) / n - (m : ℝ) / n) + 1 / n) *
          (1 - (w : ℝ) / n - ((t : ℝ) / n - (m : ℝ) / n) + 1 / n) /
          (1 - 2 * ((t : ℝ) / n)) ^ 2 -
        2 * (1 - 1 / (m : ℝ)) *
          (((w : ℝ) / n - (t : ℝ) / n) * (1 - (w : ℝ) / n - (t : ℝ) / n) *
            Real.sqrt ((((t : ℝ) / n - (m : ℝ) / n) + 1 / n) * (1 + 1 / n - (t : ℝ) / n)) /
            (1 + 1 / n - 2 * ((t : ℝ) / n - (m : ℝ) / n)) ^ 2)) *
        (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden1 : (n : ℝ) - 2 * (t : ℝ) ≠ 0 := by
    have : 2 * t < n := by omega
    exact_mod_cast (by omega : (n : ℤ) - 2 * t ≠ 0)
  have hden2 : 1 - 2 * ((t : ℝ) / (n : ℝ)) ≠ 0 := by
    intro h0
    apply hden1
    calc (n : ℝ) - 2 * (t : ℝ) = (1 - 2 * ((t : ℝ) / (n : ℝ))) * (n : ℝ) := by
          field_simp [hn_pos.ne']
      _ = 0 := by rw [h0, zero_mul]
  have hmtR : (m : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hmt
  have htnR : (t : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
  have hden3 : (n : ℝ) + 1 - 2 * ((t : ℝ) - (m : ℝ)) ≠ 0 := by
    have h2t : 2 * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * t ≤ n)
    linarith
  have hden4 : 1 + 1 / (n : ℝ) - 2 * ((t : ℝ) / (n : ℝ) - (m : ℝ) / (n : ℝ)) ≠ 0 := by
    intro h0
    apply hden3
    calc (n : ℝ) + 1 - 2 * ((t : ℝ) - (m : ℝ)) =
          (1 + 1 / (n : ℝ) - 2 * ((t : ℝ) / (n : ℝ) - (m : ℝ) / (n : ℝ))) * (n : ℝ) := by
            field_simp [hn_pos.ne']
      _ = 0 := by rw [h0, zero_mul]
  have hB_eq :
      ((1 + 1 / (n : ℝ)) *
          ((w : ℝ) / n - ((t : ℝ) / n - (m : ℝ) / n) + 1 / n) *
          (1 - (w : ℝ) / n - ((t : ℝ) / n - (m : ℝ) / n) + 1 / n) /
          (1 - 2 * ((t : ℝ) / n)) ^ 2) * (n : ℝ) =
        ((n : ℝ) + 1) * ((w : ℝ) - ((t : ℝ) - m) + 1) *
          ((n : ℝ) - w - ((t : ℝ) - m) + 1) / ((n : ℝ) - 2 * t) ^ 2 := by
    field_simp [hn_pos.ne', hden1, hden2]
  have hsq_rad :
      Real.sqrt
          ((((t : ℝ) / n - (m : ℝ) / n) + 1 / n) * (1 + 1 / n - (t : ℝ) / n)) * (n : ℝ) =
        Real.sqrt ((((t : ℝ) - m) + 1) * ((n : ℝ) + 1 - t)) := by
    have ha : 0 ≤ (t : ℝ) / (n : ℝ) - (m : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
      have hdiv_le : (m : ℝ) / (n : ℝ) ≤ (t : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right hmtR hn_pos.le
      linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
    have hb : 0 ≤ 1 + 1 / (n : ℝ) - (t : ℝ) / (n : ℝ) := by
      have hdiv_le : (t : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr htnR
      linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
    calc Real.sqrt ((((t : ℝ) / n - (m : ℝ) / n) + 1 / n) * (1 + 1 / n - (t : ℝ) / n)) *
            (n : ℝ)
        = Real.sqrt ((((t : ℝ) / n - (m : ℝ) / n) + 1 / n) * (1 + 1 / n - (t : ℝ) / n)) *
            Real.sqrt ((n : ℝ) ^ 2) := by rw [Real.sqrt_sq hn_pos.le]
      _ = Real.sqrt
            (((((t : ℝ) / n - (m : ℝ) / n) + 1 / n) * (1 + 1 / n - (t : ℝ) / n)) *
              (n : ℝ) ^ 2) := (Real.sqrt_mul (mul_nonneg ha hb) _).symm
      _ = Real.sqrt ((((t : ℝ) - m) + 1) * ((n : ℝ) + 1 - t)) := by
            congr 1
            field_simp [hn_pos.ne']
  have hac_eq :
      (((w : ℝ) / n - (t : ℝ) / n) * (1 - (w : ℝ) / n - (t : ℝ) / n) *
          Real.sqrt ((((t : ℝ) / n - (m : ℝ) / n) + 1 / n) * (1 + 1 / n - (t : ℝ) / n)) /
          (1 + 1 / n - 2 * ((t : ℝ) / n - (m : ℝ) / n)) ^ 2) * (n : ℝ) =
        ((w : ℝ) - t) * ((n : ℝ) - w - t) *
          Real.sqrt ((((t : ℝ) - m) + 1) * ((n : ℝ) + 1 - t)) /
          ((n : ℝ) + 1 - 2 * ((t : ℝ) - m)) ^ 2 := by
    have hr :
        Real.sqrt ((((t : ℝ) / n - (m : ℝ) / n) + 1 / n) * (1 + 1 / n - (t : ℝ) / n)) =
          Real.sqrt ((((t : ℝ) - m) + 1) * ((n : ℝ) + 1 - t)) / (n : ℝ) :=
      (eq_div_iff hn_pos.ne').mpr hsq_rad
    rw [hr]
    field_simp [hn_pos.ne', hden3, hden4]
  calc hahnSmallestRoot n w t
      ≤ ((n : ℝ) + 1) * ((w : ℝ) - ((t : ℝ) - m) + 1) *
          ((n : ℝ) - w - ((t : ℝ) - m) + 1) / ((n : ℝ) - 2 * t) ^ 2 -
          2 * (1 - 1 / (m : ℝ)) *
            (((w : ℝ) - t) * ((n : ℝ) - w - t) *
              Real.sqrt ((((t : ℝ) - m) + 1) * ((n : ℝ) + 1 - t)) /
              ((n : ℝ) + 1 - 2 * ((t : ℝ) - m)) ^ 2) :=
        hahnSmallestRoot_le_window hm1 hmt htw h2w
    _ = _ := by
        rw [← hB_eq, ← hac_eq]
        ring

private lemma code_card_to_rate_le {C_card n w t : ℕ} {β : ℝ} (hn1 : 1 ≤ n)
    (hC_pos : 0 < C_card) (hw_le : w ≤ n) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2)
    (ht_le : (t : ℝ) ≤ β * (n : ℝ))
    (hmrrw2 : (C_card : ℝ) * (n.choose w : ℝ) ≤
      (2 : ℝ) ^ n * (4 * (n : ℝ) * (n.choose t : ℝ))) :
    Real.logb 2 (C_card : ℝ) / (n : ℝ) ≤
      1 + Real.binEntropy β / Real.log 2 -
        Real.binEntropy ((w : ℝ) / (n : ℝ)) / Real.log 2 +
        Real.logb 2 (4 * (n : ℝ) * ((n : ℝ) + 1)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hchoose_w := exp_mul_binEntropy_le_succ_mul_choose hw_le
  have hchoose_t : (n.choose t : ℝ) ≤ Real.exp ((n : ℝ) * Real.binEntropy β) := by
    have hsingle : (n.choose t : ℝ) ≤ ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) :=
      Finset.single_le_sum (f := fun j => (n.choose j : ℝ))
        (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self t))
    exact hsingle.trans (sum_choose_le_exp_mul_binEntropy hβ0 hβ ht_le)
  have hcard_mul :
      (C_card : ℝ) * Real.exp ((n : ℝ) * Real.binEntropy ((w : ℝ) / (n : ℝ))) ≤
        (2 : ℝ) ^ n * (4 * (n : ℝ) * ((n : ℝ) + 1) * Real.exp ((n : ℝ) * Real.binEntropy β)) := by
    have h1 := mul_le_mul_of_nonneg_left hchoose_w (Nat.cast_nonneg C_card)
    have h2 :
        (C_card : ℝ) * (n.choose w : ℝ) * ((n : ℝ) + 1) ≤
          (2 : ℝ) ^ n * (4 * (n : ℝ) * Real.exp ((n : ℝ) * Real.binEntropy β)) * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right
        (hmrrw2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hchoose_t
          (by positivity)) (by positivity))) (by positivity)
    linarith
  have hexpw_pos : 0 < Real.exp ((n : ℝ) * Real.binEntropy ((w : ℝ) / (n : ℝ))) :=
    Real.exp_pos _
  have hC_bound :
      (C_card : ℝ) ≤
        (2 : ℝ) ^ n * (4 * (n : ℝ) * ((n : ℝ) + 1)) *
          Real.exp ((n : ℝ) * (Real.binEntropy β - Real.binEntropy ((w : ℝ) / (n : ℝ)))) := by
    rw [← le_div_iff₀ hexpw_pos] at hcard_mul
    calc (C_card : ℝ)
        ≤ (2 : ℝ) ^ n * (4 * (n : ℝ) * ((n : ℝ) + 1) *
            Real.exp ((n : ℝ) * Real.binEntropy β)) /
            Real.exp ((n : ℝ) * Real.binEntropy ((w : ℝ) / (n : ℝ))) := hcard_mul
      _ = (2 : ℝ) ^ n * (4 * (n : ℝ) * ((n : ℝ) + 1)) *
            (Real.exp ((n : ℝ) * Real.binEntropy β) /
              Real.exp ((n : ℝ) * Real.binEntropy ((w : ℝ) / (n : ℝ)))) := by ring
      _ = (2 : ℝ) ^ n * (4 * (n : ℝ) * ((n : ℝ) + 1)) *
            Real.exp ((n : ℝ) * (Real.binEntropy β - Real.binEntropy ((w : ℝ) / (n : ℝ)))) := by
          rw [← Real.exp_sub, mul_sub]
  have hlog := Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hC_pos) hC_bound
  have hquad_pos : 0 < 4 * (n : ℝ) * ((n : ℝ) + 1) := by positivity
  rw [Real.logb_mul (by positivity) (Real.exp_pos _).ne',
    Real.logb_mul (by positivity) hquad_pos.ne'] at hlog
  have hlog2n : Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hlogexp :
      Real.logb 2
          (Real.exp ((n : ℝ) * (Real.binEntropy β - Real.binEntropy ((w : ℝ) / (n : ℝ))))) =
        (n : ℝ) * (Real.binEntropy β - Real.binEntropy ((w : ℝ) / (n : ℝ))) / Real.log 2 := by
    rw [Real.logb, Real.log_exp]
  rw [hlog2n, hlogexp] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
  calc Real.logb 2 (C_card : ℝ) / (n : ℝ)
      ≤ ((n : ℝ) + Real.logb 2 (4 * (n : ℝ) * ((n : ℝ) + 1)) +
          (n : ℝ) * (Real.binEntropy β - Real.binEntropy ((w : ℝ) / (n : ℝ))) /
            Real.log 2) / (n : ℝ) := hdiv
    _ = 1 + Real.binEntropy β / Real.log 2 -
          Real.binEntropy ((w : ℝ) / (n : ℝ)) / Real.log 2 +
          Real.logb 2 (4 * (n : ℝ) * ((n : ℝ) + 1)) / (n : ℝ) := by
        field_simp [hn_pos.ne', hlog2.ne']
        ring

private lemma eventually_rate_le_mrrw2Param_Ioo {σ : Type*} {ιs : σ → Type*}
    [∀ s, Fintype (ιs s)] {l : Filter σ} {C : ∀ s, Finset (ιs s → Bool)} {δ u : ℝ}
    (hδ0 : 0 < δ) (hu0 : 0 < u) (hu : u < 1 - 2 * δ)
    (hC : ∀ s, ∀ x ∈ C s, ∀ y ∈ C s, x ≠ y → δ * (Fintype.card (ιs s) : ℝ) ≤ hammingDist x y)
    (hn : Tendsto (fun s => Fintype.card (ιs s)) l atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, rate (C s : Set (ιs s → Bool)) ≤ mrrw2ParamRate δ u + ε := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨η₁, hη₁_pos, hη₁⟩ :=
    Metric.tendsto_nhds_nhds.mp ((continuous_mrrw2ParamRate_left u).tendsto δ) (ε / 2)
      (half_pos hε)
  set δ' : ℝ := max (δ / 2) (δ - η₁ / 2)
  have hδ'_pos : 0 < δ' := lt_max_of_lt_left (half_pos hδ0)
  have hδ'_lt : δ' < δ := max_lt (by linarith) (by linarith)
  have hδ'_close : mrrw2ParamRate δ' u < mrrw2ParamRate δ u + ε / 2 := by
    have hdist : dist δ' δ < η₁ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hδ'_lt)]
      have : δ - η₁ / 2 ≤ δ' := le_max_right _ _
      linarith
    have hc := hη₁ hdist
    rw [Real.dist_eq, abs_lt] at hc
    linarith
  have hu_lt' : u < 1 - 2 * δ' := by linarith
  set x : ℝ := u ^ 2
  set y : ℝ := u ^ 2 + 2 * δ' * u + 2 * δ'
  have hx_pos : 0 < x := sq_pos_of_pos hu0
  have hxy : x < y := by dsimp only [x, y]; nlinarith
  have hy_lt : y < 1 := by
    have hfact : 1 - y = (1 - 2 * δ' - u) * (1 + u) := by dsimp only [y]; ring
    have hpos : 0 < 1 - y := hfact ▸ mul_pos (by linarith) (by linarith)
    linarith
  have hx_lt : x < 1 := hxy.trans hy_lt
  set β : ℝ := (1 - Real.sqrt (1 - x)) / 2
  set α : ℝ := (1 - Real.sqrt (1 - y)) / 2
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy_lt
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx_lt
  have hsq1y_pos : 0 < Real.sqrt (1 - y) := Real.sqrt_pos.mpr h1y_pos
  have hsq_lt : Real.sqrt (1 - y) < Real.sqrt (1 - x) :=
    Real.sqrt_lt_sqrt h1y_pos.le (by linarith)
  have hsq1x_lt : Real.sqrt (1 - x) < 1 := by
    calc Real.sqrt (1 - x) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1x_pos.le (by linarith)
      _ = 1 := Real.sqrt_one
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hβα : β < α := by dsimp only [β, α]; linarith
  have hα_lt : α < 1 / 2 := by dsimp only [α]; linarith
  have hβ_lt : β < 1 / 2 := hβα.trans hα_lt
  have hα_pos : 0 < α := hβ_pos.trans hβα
  have hhalf_prod : ∀ z ≤ (1 : ℝ),
      ((1 - Real.sqrt (1 - z)) / 2) * (1 - (1 - Real.sqrt (1 - z)) / 2) = z / 4 := by
    intro z hz
    have hsq : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt (sub_nonneg.mpr hz)
    linarith [show ((1 - Real.sqrt (1 - z)) / 2) * (1 - (1 - Real.sqrt (1 - z)) / 2) =
      (1 - Real.sqrt (1 - z) ^ 2) / 4 by ring]
  have hβ_prod : β * (1 - β) = x / 4 := hhalf_prod x (by linarith)
  have hα_prod : α * (1 - α) = y / 4 := hhalf_prod y (by linarith)
  have hsq_β : Real.sqrt (β * (1 - β)) = u / 2 := by
    rw [hβ_prod, show x / 4 = (u / 2) ^ 2 by dsimp only [x]; ring]
    exact Real.sqrt_sq (by linarith)
  let n := fun s => Fintype.card (ιs s)
  let w := fun s => ⌊α * (n s : ℝ)⌋₊
  let t := fun s => ⌊β * (n s : ℝ)⌋₊
  let m := fun s => ⌊Real.sqrt (n s : ℝ)⌋₊
  have hnR : Tendsto (fun s => (n s : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hw_lim : Tendsto (fun s => (w s : ℝ) / (n s : ℝ)) l (nhds α) :=
    tendsto_floor_mul_div hn hα_pos.le
  have ht_lim : Tendsto (fun s => (t s : ℝ) / (n s : ℝ)) l (nhds β) :=
    tendsto_floor_mul_div hn hβ_pos.le
  have hm_lim : Tendsto m l atTop := tendsto_floor_sqrt_atTop hn
  have hmR_lim : Tendsto (fun s => (m s : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hm_lim
  have hmn_lim : Tendsto (fun s => (m s : ℝ) / (n s : ℝ)) l (nhds 0) :=
    tendsto_floor_sqrt_div_zero hn
  have h1n_lim : Tendsto (fun s => (1 : ℝ) / (n s : ℝ)) l (nhds 0) := by
    have h1 : Tendsto (fun s => (n s : ℝ)⁻¹) l (nhds 0) := tendsto_inv_natCast_zero hnR
    simpa only [one_div] using h1
  have h1m_lim : Tendsto (fun s => 1 - (1 : ℝ) / (m s : ℝ)) l (nhds 1) := by
    have hm_inv : Tendsto (fun s => (1 : ℝ) / (m s : ℝ)) l (nhds 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hmR_lim
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hm_inv
  have hden2β_ne : (1 - 2 * β) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  let B_norm : σ → ℝ := fun s =>
    (1 + 1 / (n s : ℝ)) *
      ((w s : ℝ) / (n s : ℝ) - ((t s : ℝ) / (n s : ℝ) - (m s : ℝ) / (n s : ℝ)) + 1 / (n s : ℝ)) *
      (1 - (w s : ℝ) / (n s : ℝ) - ((t s : ℝ) / (n s : ℝ) - (m s : ℝ) / (n s : ℝ)) +
        1 / (n s : ℝ)) /
      (1 - 2 * ((t s : ℝ) / (n s : ℝ))) ^ 2
  let ac_norm : σ → ℝ := fun s =>
    ((w s : ℝ) / (n s : ℝ) - (t s : ℝ) / (n s : ℝ)) *
      (1 - (w s : ℝ) / (n s : ℝ) - (t s : ℝ) / (n s : ℝ)) *
      Real.sqrt
        ((((t s : ℝ) / (n s : ℝ) - (m s : ℝ) / (n s : ℝ)) + 1 / (n s : ℝ)) *
          (1 + 1 / (n s : ℝ) - (t s : ℝ) / (n s : ℝ))) /
      (1 + 1 / (n s : ℝ) - 2 * ((t s : ℝ) / (n s : ℝ) - (m s : ℝ) / (n s : ℝ))) ^ 2
  have hB_lim : Tendsto B_norm l (nhds ((α - β) * (1 - α - β) / (1 - 2 * β) ^ 2)) := by
    have h_eq : (1 + (0 : ℝ)) * (α - (β - 0) + 0) * (1 - α - (β - 0) + 0) / (1 - 2 * β) ^ 2 =
        (α - β) * (1 - α - β) / (1 - 2 * β) ^ 2 := by ring
    exact h_eq ▸
      ((((tendsto_const_nhds (x := (1 : ℝ))).add h1n_lim).mul
        ((hw_lim.sub (ht_lim.sub hmn_lim)).add h1n_lim)).mul
        ((((tendsto_const_nhds (x := (1 : ℝ))).sub hw_lim).sub
          (ht_lim.sub hmn_lim)).add h1n_lim)).div
        (((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (2 : ℝ))).mul ht_lim)).pow 2) hden2β_ne
  have hac_lim : Tendsto ac_norm l
      (nhds ((α - β) * (1 - α - β) * Real.sqrt (β * (1 - β)) / (1 - 2 * β) ^ 2)) := by
    have h_eq :
        (α - β) * (1 - α - β) * Real.sqrt (((β - 0) + 0) * (1 + 0 - β)) /
          (1 + 0 - 2 * (β - 0)) ^ 2 =
        (α - β) * (1 - α - β) * Real.sqrt (β * (1 - β)) / (1 - 2 * β) ^ 2 := by
      rw [show ((β - 0) + 0) * (1 + 0 - β) = β * (1 - β) by ring]
      ring
    exact h_eq ▸
      ((((hw_lim.sub ht_lim).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hw_lim).sub ht_lim)).mul
        ((Real.continuous_sqrt.tendsto _).comp
          (((ht_lim.sub hmn_lim).add h1n_lim).mul
            (((tendsto_const_nhds (x := (1 : ℝ))).add h1n_lim).sub ht_lim)))).div
        ((((tendsto_const_nhds (x := (1 : ℝ))).add h1n_lim).sub
          ((tendsto_const_nhds (x := (2 : ℝ))).mul (ht_lim.sub hmn_lim))).pow 2)
        (by rw [show (1 : ℝ) + 0 - 2 * (β - 0) = 1 - 2 * β by ring]; exact hden2β_ne))
  have hwin_lim_eq :
      2 * ((α - β) * (1 - α - β) / (1 - 2 * β) ^ 2 -
        2 * 1 * ((α - β) * (1 - α - β) * Real.sqrt (β * (1 - β)) / (1 - 2 * β) ^ 2)) = δ' := by
    have hprod_diff : (α - β) * (1 - α - β) = δ' * (u + 1) / 2 := by
      have h1 : (α - β) * (1 - α - β) = α * (1 - α) - β * (1 - β) := by ring
      rw [h1, hα_prod, hβ_prod]
      dsimp only [x, y]
      ring
    have hden_eq : (1 - 2 * β) ^ 2 = (1 - u) * (1 + u) := by
      have h1 : (1 - 2 * β) ^ 2 = 1 - 4 * (β * (1 - β)) := by ring
      rw [h1, hβ_prod]
      dsimp only [x]
      ring
    have hu_ne1 : 1 - u ≠ 0 := by linarith
    have hu_ne2 : 1 + u ≠ 0 := by linarith
    rw [hsq_β, hprod_diff, hden_eq]
    field_simp [hu_ne1, hu_ne2]
    ring
  have hwin_lim : Tendsto (fun s => 2 * (B_norm s - 2 * (1 - 1 / (m s : ℝ)) * ac_norm s))
      l (nhds δ') :=
    hwin_lim_eq ▸
      ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (hB_lim.sub (((tendsto_const_nhds (x := (2 : ℝ))).mul h1m_lim).mul hac_lim)))
  have hcond_lim :
      Tendsto (fun s => (w s : ℝ) / (n s : ℝ) * (1 - (w s : ℝ) / (n s : ℝ)) -
        ((t s : ℝ) / (n s : ℝ) + 1 / (n s : ℝ)) * (1 - (t s : ℝ) / (n s : ℝ)))
        l (nhds (α * (1 - α) - β * (1 - β))) := by
    have h0 : α * (1 - α) - (β + 0) * (1 - β) = α * (1 - α) - β * (1 - β) := by ring
    exact h0 ▸
      ((hw_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hw_lim)).sub
        ((ht_lim.add h1n_lim).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim)))
  have hcond_pos : 0 < α * (1 - α) - β * (1 - β) := by
    rw [hα_prod, hβ_prod]
    linarith
  have hrate_lim :
      Tendsto (fun s => 1 + Real.binEntropy β / Real.log 2 -
        Real.binEntropy ((w s : ℝ) / (n s : ℝ)) / Real.log 2 +
        Real.logb 2 (4 * (n s : ℝ) * ((n s : ℝ) + 1)) / (n s : ℝ))
        l (nhds (mrrw2ParamRate δ' u)) := by
    have h_eq : 1 + Real.binEntropy β / Real.log 2 - Real.binEntropy α / Real.log 2 + 0 =
        mrrw2ParamRate δ' u := by
      dsimp only [β, α, x, y]
      rw [mrrw2ParamRate, mrrw2Transform, mrrw2Transform]
      ring
    exact h_eq ▸
      (((tendsto_const_nhds (x := 1 + Real.binEntropy β / Real.log 2)).sub
        (((Real.binEntropy_continuous.tendsto α).comp hw_lim).div_const (Real.log 2))).add
        (tendsto_logb_quad_div_zero hn))
  have hev_m1 : ∀ᶠ s in l, 1 ≤ m s := hm_lim.eventually_ge_atTop 1
  have hev_mt : ∀ᶠ s in l, (0 : ℝ) < (t s : ℝ) / (n s : ℝ) - (m s : ℝ) / (n s : ℝ) :=
    (tendsto_order.1 (ht_lim.sub hmn_lim)).1 0 (by linarith)
  have hev_tw : ∀ᶠ s in l, (0 : ℝ) < (w s : ℝ) / (n s : ℝ) - (t s : ℝ) / (n s : ℝ) :=
    (tendsto_order.1 (hw_lim.sub ht_lim)).1 0 (sub_pos.mpr hβα)
  have hev_cond : ∀ᶠ s in l,
      (0 : ℝ) < (w s : ℝ) / (n s : ℝ) * (1 - (w s : ℝ) / (n s : ℝ)) -
        ((t s : ℝ) / (n s : ℝ) + 1 / (n s : ℝ)) * (1 - (t s : ℝ) / (n s : ℝ)) :=
    (tendsto_order.1 hcond_lim).1 0 hcond_pos
  have hev_win : ∀ᶠ s in l, 2 * (B_norm s - 2 * (1 - 1 / (m s : ℝ)) * ac_norm s) ≤ δ :=
    ((tendsto_order.1 hwin_lim).2 δ hδ'_lt).mono fun _ h => h.le
  have hev_rate : ∀ᶠ s in l,
      1 + Real.binEntropy β / Real.log 2 -
        Real.binEntropy ((w s : ℝ) / (n s : ℝ)) / Real.log 2 +
        Real.logb 2 (4 * (n s : ℝ) * ((n s : ℝ) + 1)) / (n s : ℝ) ≤
      mrrw2ParamRate δ u + ε :=
    ((tendsto_order.1 hrate_lim).2 (mrrw2ParamRate δ u + ε) (by linarith)).mono fun _ h => h.le
  filter_upwards [hn.eventually_ge_atTop 1, hev_m1, hev_mt, hev_tw, hev_cond, hev_win, hev_rate]
    with s hs1 hm1 hmt htw hcondR hwin_le hrate_le
  have hn_pos : (0 : ℝ) < (n s : ℝ) := Nat.cast_pos.mpr hs1
  have hmt_nat : m s ≤ t s := by
    have : (m s : ℝ) < (t s : ℝ) := (div_lt_div_iff_of_pos_right hn_pos).mp (by linarith)
    exact_mod_cast this.le
  have htw_nat : t s < w s := by
    have : (t s : ℝ) < (w s : ℝ) := (div_lt_div_iff_of_pos_right hn_pos).mp (by linarith)
    exact_mod_cast this
  have h2w_nat : 2 * w s ≤ n s := by
    have hw_le : (w s : ℝ) ≤ α * (n s : ℝ) := Nat.floor_le (mul_nonneg hα_pos.le hn_pos.le)
    have : 2 * (w s : ℝ) ≤ (n s : ℝ) := by nlinarith
    exact_mod_cast this
  have hcond_nat : (t s + 1) * (n s - t s) ≤ w s * (n s - w s) := by
    have hmul := mul_le_mul_of_nonneg_right (by linarith :
      ((t s : ℝ) / n s + 1 / n s) * (1 - (t s : ℝ) / n s) ≤
        (w s : ℝ) / n s * (1 - (w s : ℝ) / n s)) (sq_nonneg (n s : ℝ))
    have ht_le : t s ≤ n s := by omega
    have hw_le : w s ≤ n s := by omega
    have hL : ((t s : ℝ) / n s + 1 / n s) * (1 - (t s : ℝ) / n s) * (n s : ℝ) ^ 2 =
        (((t s + 1) * (n s - t s) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub ht_le]
      field_simp [hn_pos.ne']
    have hR : (w s : ℝ) / n s * (1 - (w s : ℝ) / n s) * (n s : ℝ) ^ 2 =
        ((w s * (n s - w s) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub hw_le]
      field_simp [hn_pos.ne']
    rw [hL, hR] at hmul
    exact_mod_cast hmul
  have hroot_win := hahnSmallestRoot_div_le hm1 hmt_nat htw_nat h2w_nat
  have hr_le_δ : 2 * hahnSmallestRoot (n s) (w s) (t s) ≤ δ * (n s : ℝ) := by
    have hscale := mul_le_mul_of_nonneg_right hwin_le hn_pos.le
    calc 2 * hahnSmallestRoot (n s) (w s) (t s)
        ≤ 2 * ((B_norm s - 2 * (1 - 1 / (m s : ℝ)) * ac_norm s) * (n s : ℝ)) :=
          mul_le_mul_of_nonneg_left hroot_win (by norm_num)
      _ = 2 * (B_norm s - 2 * (1 - 1 / (m s : ℝ)) * ac_norm s) * (n s : ℝ) := by ring
      _ ≤ δ * (n s : ℝ) := hscale
  rcases Nat.eq_zero_or_pos (C s).card with hC0 | hC_pos
  · simp only [rate, Nat.card_coe_set_eq, Set.ncard_coe_finset, hC0, Nat.cast_zero,
      Real.logb_zero, zero_div]
    linarith [mrrw2ParamRate_nonneg δ u]
  let e : ιs s ≃ Fin (n s) := Fintype.equivFin (ιs s)
  let φ : (ιs s → Bool) → (Fin (n s) → Bool) := fun c => c ∘ e.symm
  have hφ_inj : Function.Injective φ := fun a b hab => by
    funext i
    simpa [φ] using congrFun hab (e i)
  let C' : Finset (Fin (n s) → Bool) := (C s).image φ
  have hC'_card : C'.card = (C s).card := Finset.card_image_of_injective (C s) hφ_inj
  have hhd_eq : ∀ a b : ιs s → Bool, hammingDist (φ a) (φ b) = hammingDist a b := by
    intro a b
    simp only [hammingDist, φ]
    refine Finset.card_bij (fun i _ => e.symm i) (fun i hi => by simpa using hi)
      (fun i₁ _ i₂ _ h => e.symm.injective h)
      (fun j hj => ⟨e j, by simpa using hj, by simp⟩)
  have hC'd : ∀ x ∈ C', ∀ y ∈ C', x ≠ y →
      2 * hahnSmallestRoot (n s) (w s) (t s) ≤ (hammingDist x y : ℝ) := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hxy (congrArg φ h)
    rw [hhd_eq a b]
    exact hr_le_δ.trans (hC s a ha b hb hab)
  have hmrrw2 := mrrw2_code_card_le (hm1.trans hmt_nat) htw_nat h2w_nat hcond_nat C' hC'd
  rw [hC'_card] at hmrrw2
  have ht_le : (t s : ℝ) ≤ β * (n s : ℝ) := Nat.floor_le (mul_nonneg hβ_pos.le hn_pos.le)
  have hw_le_n : w s ≤ n s := by omega
  have hrate_s := code_card_to_rate_le hs1 hC_pos hw_le_n hβ_pos.le hβ_lt.le ht_le hmrrw2
  simp only [rate, Nat.card_coe_set_eq, Set.ncard_coe_finset, Fintype.card_bool, Nat.cast_ofNat]
  exact hrate_s.trans hrate_le

/-- For every fixed parameter `u ∈ [0, 1 - 2 δ]` and family of binary codes
`C s : Finset (ιs s → Bool)` whose block lengths tend to infinity and whose relative minimum
distances are at least `δ ∈ [0, 1 / 2]`, `rate (C s) ≤ mrrw2ParamRate δ u + ε` holds eventually
along `l` for every `ε > 0`. -/
theorem eventually_rate_le_mrrw2Param {σ : Type*} {ιs : σ → Type*} [∀ s, Fintype (ιs s)]
    {l : Filter σ} {C : ∀ s, Finset (ιs s → Bool)} {δ u : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hu0 : 0 ≤ u) (hu : u ≤ 1 - 2 * δ)
    (hC : ∀ s, ∀ x ∈ C s, ∀ y ∈ C s, x ≠ y → δ * (Fintype.card (ιs s) : ℝ) ≤ hammingDist x y)
    (hn : Tendsto (fun s => Fintype.card (ιs s)) l atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, rate (C s : Set (ιs s → Bool)) ≤ mrrw2ParamRate δ u + ε := by
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · simpa only [mrrw2ParamRate_zero] using
      (by simpa [mrrw1Rate, one_div, Real.binEntropy_two_inv,
        div_self (Real.log_pos one_lt_two).ne'] using
          eventually_rate_le_mrrw1 le_rfl (by norm_num) hC hn hε)
  rcases hδ.eq_or_lt with rfl | hδ_lt
  · have hu_eq : u = 0 := by linarith
    subst hu_eq
    have heq : mrrw2ParamRate (1 / 2) 0 = mrrw1Rate (1 / 2) := by
      have h := mrrw2ParamRate_endpt (1 / 2)
      norm_num at h
      exact h
    rw [heq]
    exact eventually_rate_le_mrrw1 (by norm_num) le_rfl hC hn hε
  rcases hu.eq_or_lt with rfl | hu_lt
  · rw [mrrw2ParamRate_endpt]
    exact eventually_rate_le_mrrw1 hδ_pos.le hδ_lt.le hC hn hε
  rcases hu0.eq_or_lt with rfl | hu_pos
  · obtain ⟨η, hη_pos, hη⟩ :=
      Metric.tendsto_nhds_nhds.mp ((continuous_mrrw2ParamRate_right δ).tendsto 0) (ε / 2)
        (half_pos hε)
    set u' : ℝ := min (η / 2) ((1 - 2 * δ) / 2)
    have hu'_pos : 0 < u' := lt_min (half_pos hη_pos) (by linarith)
    have hu'_lt : u' < 1 - 2 * δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hu'_near : mrrw2ParamRate δ u' ≤ mrrw2ParamRate δ 0 + ε / 2 := by
      have hdist : dist u' 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hu'_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos)
      have hc := hη hdist
      rw [Real.dist_eq, abs_lt] at hc
      linarith
    filter_upwards
      [eventually_rate_le_mrrw2Param_Ioo hδ_pos hu'_pos hu'_lt hC hn (half_pos hε)]
      with s hs
    linarith
  exact eventually_rate_le_mrrw2Param_Ioo hδ_pos hu_pos hu_lt hC hn hε

/-- **The asymptotic second MRRW bound** [McElieceRodemichRumseyWelch1977]: for every family of
binary codes `C s : Finset (ιs s → Bool)` whose block lengths `|ιs s|` tend to infinity along a
filter `l` and whose relative minimum distances are at least `δ ∈ [0, 1 / 2]`,
`rate (C s) ≤ mrrw2Rate δ + ε` holds eventually along `l` for every `ε > 0`. -/
theorem eventually_rate_le_mrrw2 {σ : Type*} {ιs : σ → Type*} [∀ s, Fintype (ιs s)]
    {l : Filter σ} {C : ∀ s, Finset (ιs s → Bool)} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hC : ∀ s, ∀ x ∈ C s, ∀ y ∈ C s, x ≠ y → δ * (Fintype.card (ιs s) : ℝ) ≤ hammingDist x y)
    (hn : Tendsto (fun s => Fintype.card (ιs s)) l atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, rate (C s : Set (ιs s → Bool)) ≤ mrrw2Rate δ + ε := by
  have hne : (Set.Icc (0 : ℝ) (1 - 2 * δ)).Nonempty := Set.nonempty_Icc.mpr (by linarith)
  obtain ⟨_, ⟨u, ⟨hu0, hu⟩, rfl⟩, hu_lt⟩ :=
    exists_lt_of_csInf_lt (hne.image (mrrw2ParamRate δ)) (lt_add_of_pos_right _ (half_pos hε))
  change mrrw2ParamRate δ u < mrrw2Rate δ + ε / 2 at hu_lt
  filter_upwards [eventually_rate_le_mrrw2Param hδ0 hδ hu0 hu hC hn (half_pos hε)] with s hs
  exact hs.trans (by linarith)

private lemma hasDerivAt_log_one_add_sub_one_sub {c : ℝ} (hc1 : c ≠ -1) (hc2 : c ≠ 1) :
    HasDerivAt (fun t => Real.log (1 + t) - Real.log (1 - t)) (2 / (1 - c ^ 2)) c := by
  have h1c : 1 + c ≠ 0 := by intro h; apply hc1; linarith
  have hc1' : 1 - c ≠ 0 := sub_ne_zero.mpr hc2.symm
  have h1c2 : 1 - c ^ 2 ≠ 0 := by
    have hfac : 1 - c ^ 2 = (1 + c) * (1 - c) := by ring
    exact hfac ▸ mul_ne_zero h1c hc1'
  have hid : HasDerivAt (fun t : ℝ => t) 1 c := hasDerivAt_id c
  have hd1 : HasDerivAt (fun t => Real.log (1 + t)) ((0 + 1) / (1 + c)) c :=
    ((hasDerivAt_const c (1 : ℝ)).fun_add hid).log h1c
  have hd2 : HasDerivAt (fun t => Real.log (1 - t)) ((0 - 1) / (1 - c)) c :=
    ((hasDerivAt_const c (1 : ℝ)).fun_sub hid).log hc1'
  have heq : (0 + 1) / (1 + c) - (0 - 1) / (1 - c) = 2 / (1 - c ^ 2) := by
    field_simp [h1c, hc1', h1c2]
    ring
  exact heq ▸ hd1.fun_sub hd2

private lemma log_one_add_div_sub_ge_poly {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5) ≤ Real.log ((1 + x) / (1 - x)) := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp
  have h1x : 0 < 1 + x := by linarith
  have hx1' : 0 < 1 - x := sub_pos.mpr hx1
  rw [Real.log_div h1x.ne' hx1'.ne']
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5)
  let f' : ℝ → ℝ := fun t => 2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4)
  have hf_cont : ContinuousOn f (Set.Icc 0 x) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    refine ((Real.continuousAt_log h1).comp (by fun_prop)).sub
      ((Real.continuousAt_log h2).comp (by fun_prop)) |>.sub (by fun_prop)
  have hf_deriv : ∀ c ∈ Set.Ioo 0 x, HasDerivAt f (f' c) c := by
    intro c hc
    have hlog := hasDerivAt_log_one_add_sub_one_sub (c := c) (by linarith [hc.1])
      (by linarith [hc.2])
    have hid : HasDerivAt (fun t : ℝ => t) 1 c := hasDerivAt_id c
    have hp : HasDerivAt (fun t : ℝ => t + t ^ 3 / 3 + t ^ 5 / 5) (1 + c ^ 2 + c ^ 4) c := by
      have hd := (hid.fun_add ((hasDerivAt_pow 3 c).div_const 3)).fun_add
        ((hasDerivAt_pow 5 c).div_const 5)
      have heq : 1 + 3 * c ^ 2 / 3 + 5 * c ^ 4 / 5 = 1 + c ^ 2 + c ^ 4 := by ring
      simpa only [Nat.cast_ofNat, heq] using hd
    have hpoly : HasDerivAt (fun t : ℝ => 2 * (t + t ^ 3 / 3 + t ^ 5 / 5))
        (2 * (1 + c ^ 2 + c ^ 4)) c := by
      simpa only [Nat.cast_ofNat] using hp.const_mul 2
    exact hlog.fun_sub hpoly
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hx_pos hf_cont hf_deriv
  have hc1 : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hf'_nn : 0 ≤ f' c := by
    dsimp only [f']
    have heq : 2 / (1 - c ^ 2) - 2 * (1 + c ^ 2 + c ^ 4) = 2 * c ^ 6 / (1 - c ^ 2) := by
      field_simp [hc1.ne']
      ring
    rw [heq]
    positivity
  have hf0 : f 0 = 0 := by simp [f]
  have hf_nn : 0 ≤ f x := by
    rw [hf0, sub_zero, sub_zero] at hc_eq
    have hmul := mul_nonneg hx_pos.le (hc_eq ▸ hf'_nn)
    rwa [mul_div_cancel₀ _ hx_pos.ne'] at hmul
  dsimp only [f] at hf_nn
  linarith

private lemma log_one_add_div_sub_gt_two_div {s : ℝ} (hs0 : 0 < s) (hs2 : s ^ 2 ≤ 1 / 3) :
    2 * s / (1 - s ^ 4) < Real.log ((1 + s) / (1 - s)) := by
  have hs_le_one : s ≤ 1 / Real.sqrt 3 := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (s * Real.sqrt 3) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have hmul_nn : 0 ≤ s * Real.sqrt 3 := mul_nonneg hs0.le (Real.sqrt_nonneg _)
    nlinarith
  have hs_lt_one : s < 1 := by
    nlinarith [show (1 / Real.sqrt 3 : ℝ) < 1 by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)]
  let φ : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t / (1 - t ^ 4)
  let φ' : ℝ → ℝ := fun t => 2 * t ^ 2 * (1 - 4 * t ^ 2 - t ^ 4) / (1 - t ^ 4) ^ 2
  have hφ_eq : ∀ t : ℝ, 0 ≤ t → t < 1 →
      Real.log ((1 + t) / (1 - t)) - 2 * t / (1 - t ^ 4) = φ t := by
    intro t ht0 ht1
    rw [Real.log_div (by linarith) (by linarith)]
  have hφ_cont : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < 1 → ContinuousOn φ (Set.Icc a b) := by
    intro a b ha hab hb t ht
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    have ht4 : t ^ 4 < 1 := pow_lt_one₀ (by linarith [ht.1]) (by linarith [ht.2]) (by norm_num)
    have h3 : 1 - t ^ 4 ≠ 0 := by linarith
    refine (((Real.continuousAt_log h1).comp (by fun_prop)).sub
      ((Real.continuousAt_log h2).comp (by fun_prop))).sub ?_
    exact (by fun_prop : ContinuousAt (fun u : ℝ => 2 * u) t).div (by fun_prop) h3
  have hφ_deriv : ∀ c : ℝ, 0 < c → c < 1 → HasDerivAt φ (φ' c) c := by
    intro c hc0 hc1
    have hlog := hasDerivAt_log_one_add_sub_one_sub (by linarith) hc1.ne
    have hc4 : c ^ 4 < 1 := pow_lt_one₀ hc0.le hc1 (by norm_num)
    have hden : 1 - c ^ 4 ≠ 0 := by linarith
    have hid : HasDerivAt (fun t : ℝ => t) 1 c := hasDerivAt_id c
    have h2 : HasDerivAt (fun t => 2 * t / (1 - t ^ 4))
        (((2 * 1) * (1 - c ^ 4) - 2 * c * (0 - 4 * c ^ 3)) / (1 - c ^ 4) ^ 2) c := by
      have hnum : HasDerivAt (fun t : ℝ => 2 * t) (2 * 1) c := hid.const_mul 2
      have hp : HasDerivAt (fun t : ℝ => t ^ 4) (4 * c ^ 3) c := by
        simpa using hasDerivAt_pow 4 c
      have hdiv : HasDerivAt (fun t : ℝ => 1 - t ^ 4) (0 - 4 * c ^ 3) c :=
        (hasDerivAt_const c (1 : ℝ)).fun_sub hp
      exact hnum.fun_div hdiv hden
    have heq : 2 / (1 - c ^ 2) -
        ((2 * 1) * (1 - c ^ 4) - 2 * c * (0 - 4 * c ^ 3)) / (1 - c ^ 4) ^ 2 = φ' c := by
      dsimp only [φ']
      have hc2 : 1 - c ^ 2 ≠ 0 := by nlinarith
      field_simp [hden, hc2]
      ring
    exact heq ▸ hlog.fun_sub h2
  set q : ℝ := Real.sqrt 5 - 2
  have hq_pos : 0 < q := by
    have : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp only [q]; linarith
  have hq_lt : q < 1 / 3 := by
    have : Real.sqrt 5 < 7 / 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp only [q]; linarith
  have hq_root : 1 - 4 * q - q ^ 2 = 0 := by
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    dsimp only [q]
    nlinarith
  set s₀ : ℝ := Real.sqrt q
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr hq_pos
  have hs₀_sq : s₀ ^ 2 = q := Real.sq_sqrt hq_pos.le
  rw [← sub_pos, hφ_eq s hs0.le hs_lt_one]
  rcases le_or_gt s s₀ with hle | hgt
  · obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hs0
      (hφ_cont 0 s le_rfl hs0.le hs_lt_one)
      (fun c hc => hφ_deriv c hc.1 (hc.2.trans hs_lt_one))
    have hc2_lt : c ^ 2 < q := by
      calc c ^ 2 < s₀ ^ 2 := sq_lt_sq' (by linarith [hc.1, hs₀_pos]) (hc.2.trans_le hle)
        _ = q := hs₀_sq
    have hpoly_pos : 0 < 1 - 4 * c ^ 2 - c ^ 4 := by
      have : c ^ 4 < q ^ 2 := by nlinarith [sq_nonneg c, hc.1]
      linarith
    have hc4 : c ^ 4 < 1 := by
      have : c ^ 2 < 1 / 3 := hc2_lt.trans hq_lt
      nlinarith [sq_nonneg c]
    have hf'_pos : 0 < φ' c := by
      dsimp only [φ']
      have hnum : 0 < 2 * c ^ 2 * (1 - 4 * c ^ 2 - c ^ 4) :=
        mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hc.1)) hpoly_pos
      have hden : 0 < (1 - c ^ 4) ^ 2 := sq_pos_of_pos (sub_pos.mpr hc4)
      exact div_pos hnum hden
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [hφ0, sub_zero, sub_zero] at hc_eq
    have hmul := mul_pos hs0 (hc_eq ▸ hf'_pos)
    rwa [mul_div_cancel₀ _ hs0.ne'] at hmul
  · set t₀ : ℝ := 1 / Real.sqrt 3
    have ht₀_pos : 0 < t₀ := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
    have ht₀_sq : t₀ ^ 2 = 1 / 3 := by
      dsimp only [t₀]
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have ht₀_lt : t₀ < 1 := by
      rw [← sq_lt_one_iff₀ ht₀_pos.le, ht₀_sq]
      norm_num
    have hφ_t₀ : 0 < φ t₀ := by
      rw [← hφ_eq t₀ ht₀_pos.le ht₀_lt]
      have hpoly := log_one_add_div_sub_ge_poly ht₀_pos.le ht₀_lt
      have hsum : 2 * (t₀ + t₀ ^ 3 / 3 + t₀ ^ 5 / 5) = (34 / 15 : ℝ) * t₀ := by
        have ht3 : t₀ ^ 3 = t₀ * (1 / 3) := by rw [pow_succ', ht₀_sq]
        have ht5 : t₀ ^ 5 = t₀ * (1 / 9) := by
          calc t₀ ^ 5 = t₀ * (t₀ ^ 2) ^ 2 := by ring
            _ = t₀ * (1 / 3) ^ 2 := by rw [ht₀_sq]
            _ = t₀ * (1 / 9) := by ring
        rw [ht3, ht5]
        ring
      have hrat : 2 * t₀ / (1 - t₀ ^ 4) = (9 / 4 : ℝ) * t₀ := by
        have ht4 : t₀ ^ 4 = 1 / 9 := by
          calc t₀ ^ 4 = (t₀ ^ 2) ^ 2 := by ring
            _ = (1 / 3) ^ 2 := by rw [ht₀_sq]
            _ = 1 / 9 := by norm_num
        rw [ht4]
        ring
      linarith
    rcases hs_le_one.eq_or_lt with rfl | hs_lt_t₀
    · exact hφ_t₀
    · obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hs_lt_t₀
        (hφ_cont s t₀ hs0.le hs_le_one ht₀_lt)
        (fun c hc => hφ_deriv c (hs0.trans hc.1) (hc.2.trans ht₀_lt))
      have hc2_gt : q < c ^ 2 := by
        calc q = s₀ ^ 2 := hs₀_sq.symm
          _ < c ^ 2 := sq_lt_sq' (by linarith [hs₀_pos, hs0, hc.1]) (hgt.trans hc.1)
      have hpoly_neg : 1 - 4 * c ^ 2 - c ^ 4 < 0 := by
        have : q ^ 2 < c ^ 4 := by nlinarith [hq_pos, hc2_gt]
        linarith
      have hc4 : c ^ 4 < 1 := by
        have hct : c ^ 2 < t₀ ^ 2 := sq_lt_sq' (by linarith [hs0, hc.1, ht₀_pos]) hc.2
        have : c ^ 2 < 1 / 3 := ht₀_sq ▸ hct
        nlinarith [sq_nonneg c]
      have hf'_neg : φ' c < 0 := by
        dsimp only [φ']
        have hc_pos : 0 < c := hs0.trans hc.1
        have hnum : 2 * c ^ 2 * (1 - 4 * c ^ 2 - c ^ 4) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sq_pos_of_pos hc_pos)) hpoly_neg
        have hden : 0 < (1 - c ^ 4) ^ 2 := sq_pos_of_pos (sub_pos.mpr hc4)
        exact div_neg_of_neg_of_pos hnum hden
      have hdiff_neg : φ t₀ - φ s < 0 := by
        have hts : 0 < t₀ - s := sub_pos.mpr hs_lt_t₀
        have hmul := mul_neg_of_pos_of_neg hts (hc_eq ▸ hf'_neg)
        rwa [mul_div_cancel₀ _ hts.ne'] at hmul
      linarith

private lemma mrrw2_boundary_slope_lt {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) :
    1 - δ <
      Real.log ((1 + 2 * Real.sqrt (δ * (1 - δ))) / (1 - 2 * Real.sqrt (δ * (1 - δ)))) *
        (1 - 2 * δ) / (4 * Real.sqrt (δ * (1 - δ))) := by
  have h1δ_pos : 0 < 1 - δ := by linarith
  set s : ℝ := Real.sqrt (δ / (1 - δ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hδ0 h1δ_pos)
  have hs_sq : s ^ 2 = δ / (1 - δ) := Real.sq_sqrt (div_nonneg hδ0.le h1δ_pos.le)
  have hs2_le : s ^ 2 ≤ 1 / 3 := by
    rw [hs_sq, div_le_iff₀ h1δ_pos]
    linarith
  have hs_lt_one : s < 1 := by
    have : s ^ 2 < 1 ^ 2 := hs2_le.trans_lt (by norm_num)
    nlinarith
  have h1s2_pos : 0 < 1 + s ^ 2 := by positivity
  have hδ_eq : δ = s ^ 2 / (1 + s ^ 2) := by
    rw [hs_sq]
    field_simp [h1δ_pos.ne']
    ring
  have h1δ_eq : 1 - δ = 1 / (1 + s ^ 2) := by
    rw [hδ_eq]
    field_simp [h1s2_pos.ne']
    ring
  have h12δ_eq : 1 - 2 * δ = (1 - s ^ 2) / (1 + s ^ 2) := by
    rw [hδ_eq]
    field_simp [h1s2_pos.ne']
    ring
  have hsqrt_eq : Real.sqrt (δ * (1 - δ)) = s / (1 + s ^ 2) := by
    have hmul_eq : δ * (1 - δ) = (s / (1 + s ^ 2)) ^ 2 := by
      rw [h1δ_eq, hδ_eq]
      ring
    rw [hmul_eq, Real.sqrt_sq (div_nonneg hs_pos.le h1s2_pos.le)]
  have hlog_eq :
      Real.log ((1 + 2 * Real.sqrt (δ * (1 - δ))) / (1 - 2 * Real.sqrt (δ * (1 - δ)))) =
        2 * Real.log ((1 + s) / (1 - s)) := by
    rw [hsqrt_eq]
    have hnum_ne : 1 + 2 * (s / (1 + s ^ 2)) = (1 + s) ^ 2 / (1 + s ^ 2) := by
      field_simp [h1s2_pos.ne']; ring
    have hden_ne : 1 - 2 * (s / (1 + s ^ 2)) = (1 - s) ^ 2 / (1 + s ^ 2) := by
      field_simp [h1s2_pos.ne']; ring
    rw [hnum_ne, hden_ne, div_div_div_cancel_right₀ h1s2_pos.ne', ← div_pow, Real.log_pow]
    push_cast
    ring
  have hmain := log_one_add_div_sub_gt_two_div hs_pos hs2_le
  have hs4_pos : 0 < 1 - s ^ 4 := by nlinarith [hs2_le, sq_nonneg s]
  have hs2_pos : 0 < 1 - s ^ 2 := by linarith
  have hmul : 4 * s / ((1 + s ^ 2) * (1 - s ^ 2)) < 2 * Real.log ((1 + s) / (1 - s)) := by
    have heq : 4 * s / ((1 + s ^ 2) * (1 - s ^ 2)) = 2 * (2 * s / (1 - s ^ 4)) := by
      have : (1 + s ^ 2) * (1 - s ^ 2) = 1 - s ^ 4 := by ring
      rw [this]
      ring
    linarith
  rw [hlog_eq, hsqrt_eq, h1δ_eq, h12δ_eq]
  have hpos_coef : 0 < (1 - s ^ 2) / (1 + s ^ 2) / (4 * (s / (1 + s ^ 2))) := by
    positivity
  calc 1 / (1 + s ^ 2)
      = (4 * s / ((1 + s ^ 2) * (1 - s ^ 2))) *
          ((1 - s ^ 2) / (1 + s ^ 2) / (4 * (s / (1 + s ^ 2)))) := by
        field_simp [hs_pos.ne', h1s2_pos.ne', hs2_pos.ne']
    _ < (2 * Real.log ((1 + s) / (1 - s))) *
          ((1 - s ^ 2) / (1 + s ^ 2) / (4 * (s / (1 + s ^ 2)))) :=
        mul_lt_mul_of_pos_right hmul hpos_coef
    _ = 2 * Real.log ((1 + s) / (1 - s)) *
          ((1 - s ^ 2) / (1 + s ^ 2)) / (4 * (s / (1 + s ^ 2))) := by ring

private lemma neg_binEntropy_sub_bound {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    1 - mrrw2Transform (1 - y) ≤ y / (2 * (1 - y) * Real.log 2) := by
  rcases hy0.eq_or_lt with rfl | hy_pos
  · simp [sub_zero, mrrw2Transform_one]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set t : ℝ := Real.sqrt y
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hy_pos
  have ht_sq : t ^ 2 = y := Real.sq_sqrt hy0
  have ht_lt : t < 1 := by
    rw [← sq_lt_one_iff₀ ht_pos.le, ht_sq]
    exact hy1
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
  have h1pt_pos : 0 < 1 + t := by linarith
  have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith [ht_pos, ht_lt]
  have hslope_le : ∀ s ∈ Set.Icc 0 t,
      Real.log (1 + s) - Real.log (1 - s) ≤ 2 * s / (1 - t ^ 2) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · simp
    let g : ℝ → ℝ := fun v => Real.log (1 + v) - Real.log (1 - v)
    have hg_cont : ContinuousOn g (Set.Icc 0 s) := by
      intro v hv
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : 1 + v ≠ 0 := by linarith [hv.1]
      have h2 : 1 - v ≠ 0 := by linarith [hv.2, hs.2, ht_lt]
      exact ((Real.continuousAt_log h1).comp (by fun_prop)).sub
        ((Real.continuousAt_log h2).comp (by fun_prop))
    have hg_deriv : ∀ c ∈ Set.Ioo 0 s, HasDerivAt g (2 / (1 - c ^ 2)) c := fun c hc =>
      hasDerivAt_log_one_add_sub_one_sub (by linarith [hc.1]) (by linarith [hc.2, hs.2, ht_lt])
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope g _ hs_pos hg_cont hg_deriv
    have hc_le : c < t := hc.2.trans_le hs.2
    have h1c2_pos : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc_le.trans ht_lt]
    have hbound : 2 / (1 - c ^ 2) ≤ 2 / (1 - t ^ 2) := by
      gcongr
      nlinarith [hc.1, hc_le]
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero] at hc_eq
    have h1 : g s / s ≤ 2 / (1 - t ^ 2) := hc_eq ▸ hbound
    calc g s = (g s / s) * s := (div_mul_cancel₀ _ hs_pos.ne').symm
      _ ≤ (2 / (1 - t ^ 2)) * s := mul_le_mul_of_nonneg_right h1 hs_pos.le
      _ = 2 * s / (1 - t ^ 2) := by ring
  let ψ : ℝ → ℝ := fun s =>
    s ^ 2 / (1 - t ^ 2) - ((1 - s) * Real.log (1 - s) + (1 + s) * Real.log (1 + s))
  let ψ' : ℝ → ℝ := fun s => 2 * s / (1 - t ^ 2) - (Real.log (1 + s) - Real.log (1 - s))
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 t) := by
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : 1 - s ≠ 0 := by linarith [hs.2, ht_lt]
    have h2 : 1 + s ≠ 0 := by linarith [hs.1]
    exact (by fun_prop : ContinuousAt (fun v : ℝ => v ^ 2 / (1 - t ^ 2)) s).sub
      (((by fun_prop : ContinuousAt (fun v : ℝ => 1 - v) s).mul
        ((Real.continuousAt_log h1).comp (by fun_prop))).add
        ((by fun_prop : ContinuousAt (fun v : ℝ => 1 + v) s).mul
          ((Real.continuousAt_log h2).comp (by fun_prop))))
  have hψ_deriv : ∀ c ∈ Set.Ioo 0 t, HasDerivAt ψ (ψ' c) c := by
    intro c hc
    have h1 : 1 - c ≠ 0 := by linarith [hc.2, ht_lt]
    have h2 : 1 + c ≠ 0 := by linarith [hc.1]
    have hid : HasDerivAt (fun v : ℝ => v) 1 c := hasDerivAt_id c
    have hd1 : HasDerivAt (fun v : ℝ => v ^ 2 / (1 - t ^ 2)) (2 * c / (1 - t ^ 2)) c := by
      have hp : HasDerivAt (fun v : ℝ => v ^ 2) (2 * c) c := by simpa using hasDerivAt_pow 2 c
      exact hp.div_const (1 - t ^ 2)
    have hd2 : HasDerivAt (fun v : ℝ => (1 - v) * Real.log (1 - v))
        ((0 - 1) * Real.log (1 - c) + (1 - c) * ((0 - 1) / (1 - c))) c := by
      have ha : HasDerivAt (fun v : ℝ => 1 - v) (0 - 1) c :=
        (hasDerivAt_const c (1 : ℝ)).fun_sub hid
      exact ha.fun_mul (ha.log h1)
    have hd3 : HasDerivAt (fun v : ℝ => (1 + v) * Real.log (1 + v))
        ((0 + 1) * Real.log (1 + c) + (1 + c) * ((0 + 1) / (1 + c))) c := by
      have ha : HasDerivAt (fun v : ℝ => 1 + v) (0 + 1) c :=
        (hasDerivAt_const c (1 : ℝ)).fun_add hid
      exact ha.fun_mul (ha.log h2)
    have heq : 2 * c / (1 - t ^ 2) -
        (((0 - 1) * Real.log (1 - c) + (1 - c) * ((0 - 1) / (1 - c))) +
          ((0 + 1) * Real.log (1 + c) + (1 + c) * ((0 + 1) / (1 + c)))) = ψ' c := by
      dsimp only [ψ']
      field_simp [h1, h2]
      ring
    exact heq ▸ hd1.fun_sub (hd2.fun_add hd3)
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ ψ' ht_pos hψ_cont hψ_deriv
  have hψ'_nn : 0 ≤ ψ' c := sub_nonneg.mpr (hslope_le c ⟨hc.1.le, hc.2.le⟩)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ_nn : 0 ≤ ψ t := by
    rw [hψ0, sub_zero, sub_zero] at hc_eq
    have hmul := mul_nonneg ht_pos.le (hc_eq ▸ hψ'_nn)
    rwa [mul_div_cancel₀ _ ht_pos.ne'] at hmul
  have hcomb_le :
      (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) ≤ t ^ 2 / (1 - t ^ 2) := by
    dsimp only [ψ] at hψ_nn; linarith
  have hbin_eq : Real.binEntropy ((1 - t) / 2) =
      Real.log 2 - ((1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t)) / 2 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    have h1sub : 1 - (1 - t) / 2 = (1 + t) / 2 := by ring
    have hlog1 : Real.log ((1 - t) / 2) = Real.log (1 - t) - Real.log 2 :=
      Real.log_div h1t_pos.ne' (by norm_num)
    have hlog2' : Real.log ((1 + t) / 2) = Real.log (1 + t) - Real.log 2 :=
      Real.log_div h1pt_pos.ne' (by norm_num)
    rw [h1sub]
    dsimp only
    rw [hlog1, hlog2']
    ring
  have hmrrw_eq : mrrw2Transform (1 - y) =
      1 - ((1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t)) / (2 * Real.log 2) := by
    rw [mrrw2Transform, show 1 - (1 - y) = y by ring]
    change Real.binEntropy ((1 - t) / 2) / Real.log 2 = _
    rw [hbin_eq]
    field_simp [hlog2.ne']
  rw [hmrrw_eq, sub_sub_cancel, ← ht_sq]
  have hdiv := div_le_div_of_nonneg_right hcomb_le (mul_pos (by norm_num : (0 : ℝ) < 2) hlog2).le
  linarith [show t ^ 2 / (1 - t ^ 2) / (2 * Real.log 2) = t ^ 2 / (2 * (1 - t ^ 2) * Real.log 2) by
    field_simp [h1t2_pos.ne', hlog2.ne']]

/-- For every `δ ∈ (0, 1 / 4]`, the second MRRW rate bound is strictly smaller than the first MRRW
rate bound: `mrrw2Rate δ < mrrw1Rate δ` [McElieceRodemichRumseyWelch1977]. -/
theorem mrrw2Rate_lt_mrrw1Rate {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) :
    mrrw2Rate δ < mrrw1Rate δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set u₀ : ℝ := 1 - 2 * δ
  have hu₀_pos : 0 < u₀ := by dsimp only [u₀]; linarith
  have hu₀_lt : u₀ < 1 := by dsimp only [u₀]; linarith
  have h1δ_pos : 0 < 1 - δ := by linarith
  set r : ℝ := 2 * Real.sqrt (δ * (1 - δ))
  have hr_pos : 0 < r := mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hδ0 h1δ_pos))
  have hr_sq : r ^ 2 = 4 * δ * (1 - δ) := by
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hδ0.le h1δ_pos.le)]
    ring
  have hr_sq_u₀ : 1 - u₀ ^ 2 = r ^ 2 := by dsimp only [u₀]; rw [hr_sq]; ring
  have hr_eq_sqrt : Real.sqrt (1 - u₀ ^ 2) = r := by
    rw [hr_sq_u₀]
    exact Real.sqrt_sq hr_pos.le
  let A : ℝ → ℝ := fun η =>
    Real.log ((1 + r) / (1 - r)) * (2 * u₀ - η) / (2 * (Real.sqrt (1 - (u₀ - η) ^ 2) + r))
  let B : ℝ → ℝ := fun η => (1 - δ) / (1 - (2 * (1 - δ) - η) * η)
  have hA0 : A 0 = Real.log ((1 + r) / (1 - r)) * u₀ / (2 * r) := by
    dsimp only [A]
    rw [sub_zero, sub_zero, hr_eq_sqrt]
    ring
  have hB0 : B 0 = 1 - δ := by simp [B]
  have hAB0 : B 0 < A 0 := by
    rw [hB0, hA0]
    simpa only [u₀, r,
      show 2 * (2 * Real.sqrt (δ * (1 - δ))) = 4 * Real.sqrt (δ * (1 - δ)) by ring]
      using mrrw2_boundary_slope_lt hδ0 hδ
  have hA_cont : ContinuousAt A 0 := by
    dsimp only [A]
    have hden0 : 2 * (Real.sqrt (1 - (u₀ - 0) ^ 2) + r) ≠ 0 := by
      rw [sub_zero, hr_eq_sqrt]
      linarith
    exact ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
      (continuousAt_const.mul
        ((Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.sub ((continuousAt_const.sub continuousAt_id).pow 2))).add
          continuousAt_const)) hden0)
  have hB_cont : ContinuousAt B 0 := by
    dsimp only [B]
    have hden0 : 1 - (2 * (1 - δ) - 0) * 0 ≠ 0 := by norm_num
    exact continuousAt_const.div (continuousAt_const.sub
      ((continuousAt_const.sub continuousAt_id).mul continuousAt_id)) hden0
  have hdiff_cont : ContinuousAt (fun η => A η - B η) 0 := hA_cont.sub hB_cont
  have hev : ∀ᶠ η in nhds (0 : ℝ), 0 < A η - B η :=
    (tendsto_order.1 hdiff_cont).1 0 (sub_pos.mpr hAB0)
  obtain ⟨γ, hγ_pos, hγ⟩ := Metric.eventually_nhds_iff.mp hev
  set η : ℝ := min (u₀ / 4) (min (1 / 8) (γ / 2))
  have hη_pos : 0 < η := lt_min (by linarith) (lt_min (by norm_num) (half_pos hγ_pos))
  have hη_γ : dist η 0 < γ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hγ_pos))
  have hBA : B η < A η := sub_pos.mp (hγ hη_γ)
  set u : ℝ := u₀ - η
  have hη_u₀ : η ≤ u₀ / 4 := min_le_left _ _
  have hη_oct : η ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu_lt : u < u₀ := by dsimp only [u]; linarith
  set y : ℝ := (2 * (1 - δ) - η) * η
  have hy_eq : u ^ 2 + 2 * δ * u + 2 * δ = 1 - y := by
    dsimp only [u, u₀, y]
    ring
  have hy_pos : 0 < y := by
    dsimp only [y]
    exact mul_pos (by linarith) hη_pos
  have hy_lt : y < 1 := by
    have h2 : 2 * (1 - δ) - η < 2 := by linarith
    dsimp only [y]
    nlinarith
  have hneg_y := neg_binEntropy_sub_bound hy_pos.le hy_lt
  have hB_bound : 1 - mrrw2Transform (u ^ 2 + 2 * δ * u + 2 * δ) ≤ B η * η / Real.log 2 := by
    rw [hy_eq]
    refine hneg_y.trans ?_
    dsimp only [B, y]
    have h1y_pos : 0 < 1 - (2 * (1 - δ) - η) * η := sub_pos.mpr hy_lt
    have hnum_le : ((2 * (1 - δ) - η) * η) / 2 ≤ (1 - δ) * η := by
      have hhalf : (2 * (1 - δ) - η) / 2 ≤ 1 - δ := by linarith
      have hm := mul_le_mul_of_nonneg_right hhalf hη_pos.le
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum_le (mul_pos h1y_pos hlog2).le
    have hL : (2 * (1 - δ) - η) * η / 2 / ((1 - (2 * (1 - δ) - η) * η) * Real.log 2) =
        (2 * (1 - δ) - η) * η / (2 * (1 - (2 * (1 - δ) - η) * η) * Real.log 2) := by
      field_simp [h1y_pos.ne', hlog2.ne']
    have hR : (1 - δ) * η / ((1 - (2 * (1 - δ) - η) * η) * Real.log 2) =
        (1 - δ) / (1 - (2 * (1 - δ) - η) * η) * η / Real.log 2 := by
      field_simp [h1y_pos.ne', hlog2.ne']
    linarith
  set p : ℝ := (1 - Real.sqrt (1 - u ^ 2)) / 2
  set p₀ : ℝ := (1 - Real.sqrt (1 - u₀ ^ 2)) / 2
  have hu2_lt : u ^ 2 < 1 := by nlinarith [hu_pos, hu_lt, hu₀_lt]
  have hu₀2_lt : u₀ ^ 2 < 1 := by nlinarith [hu₀_pos, hu₀_lt]
  have h1u2_pos : 0 < 1 - u ^ 2 := sub_pos.mpr hu2_lt
  have h1u₀2_pos : 0 < 1 - u₀ ^ 2 := sub_pos.mpr hu₀2_lt
  have hsqrt_u_gt : r < Real.sqrt (1 - u ^ 2) := by
    rw [← hr_eq_sqrt]
    refine Real.sqrt_lt_sqrt h1u₀2_pos.le ?_
    nlinarith [hu_pos, hu_lt]
  have hsqrt_u_lt : Real.sqrt (1 - u ^ 2) < 1 := by
    calc Real.sqrt (1 - u ^ 2) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt h1u2_pos.le (by nlinarith [hu_pos])
      _ = 1 := Real.sqrt_one
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  have hp_lt_p₀ : p < p₀ := by dsimp only [p, p₀]; rw [hr_eq_sqrt]; linarith
  have hp₀_lt_half : p₀ < 1 / 2 := by dsimp only [p₀]; rw [hr_eq_sqrt]; linarith
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.binEntropy
    (fun q => Real.log (1 - q) - Real.log q) hp_lt_p₀
    Real.binEntropy_continuous.continuousOn
    (fun q hq => Real.hasDerivAt_binEntropy (by linarith [hp_pos, hq.1])
      (by linarith [hq.2, hp₀_lt_half]))
  have hξ_slope : Real.log (1 - p₀) - Real.log p₀ < Real.log (1 - ξ) - Real.log ξ := by
    have h1 : Real.log (1 - p₀) < Real.log (1 - ξ) :=
      Real.log_lt_log (by linarith [hp₀_lt_half]) (by linarith [hξ.2])
    have h2 : Real.log ξ < Real.log p₀ :=
      Real.log_lt_log (by linarith [hp_pos, hξ.1]) hξ.2
    linarith
  have hbin_diff_gt : (Real.log (1 - p₀) - Real.log p₀) * (p₀ - p) <
      Real.binEntropy p₀ - Real.binEntropy p := by
    have hpdiff_pos : 0 < p₀ - p := sub_pos.mpr hp_lt_p₀
    have hmul := mul_lt_mul_of_pos_right (hξ_eq ▸ hξ_slope) hpdiff_pos
    rwa [div_mul_cancel₀ _ hpdiff_pos.ne'] at hmul
  have hlogp₀ : Real.log (1 - p₀) - Real.log p₀ = Real.log ((1 + r) / (1 - r)) := by
    have hr_lt : r < 1 := by
      rw [← sq_lt_one_iff₀ hr_pos.le, ← hr_sq_u₀]
      linarith [sq_pos_of_pos hu₀_pos]
    have h1p₀ : 1 - p₀ = (1 + r) / 2 := by dsimp only [p₀]; rw [hr_eq_sqrt]; ring
    have hp₀_eq : p₀ = (1 - r) / 2 := by dsimp only [p₀]; rw [hr_eq_sqrt]
    rw [h1p₀, hp₀_eq, ← Real.log_div (by linarith) (by linarith)]
    congr 1
    field_simp [show (1 - r : ℝ) ≠ 0 by linarith]
  have hpdiff_eq : p₀ - p = (2 * u₀ - η) * η / (2 * (Real.sqrt (1 - (u₀ - η) ^ 2) + r)) := by
    have hpos_sum : Real.sqrt (1 - u ^ 2) + r ≠ 0 := by linarith
    have hconj : (Real.sqrt (1 - u ^ 2) - r) * (Real.sqrt (1 - u ^ 2) + r) = (2 * u₀ - η) * η := by
      have hsq1 : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u2_pos.le
      have hsq2 : r ^ 2 = 1 - u₀ ^ 2 := hr_sq_u₀.symm
      calc (Real.sqrt (1 - u ^ 2) - r) * (Real.sqrt (1 - u ^ 2) + r)
          = Real.sqrt (1 - u ^ 2) ^ 2 - r ^ 2 := by ring
        _ = (1 - u ^ 2) - (1 - u₀ ^ 2) := by rw [hsq1, hsq2]
        _ = (2 * u₀ - η) * η := by dsimp only [u]; ring
    have hpp : p₀ - p = (Real.sqrt (1 - u ^ 2) - r) / 2 := by
      dsimp only [p, p₀]; rw [hr_eq_sqrt]; ring
    rw [hpp]
    change (Real.sqrt (1 - u ^ 2) - r) / 2 =
      (2 * u₀ - η) * η / (2 * (Real.sqrt (1 - u ^ 2) + r))
    rw [← hconj]
    field_simp [hpos_sum]
  have hmrrw1_eq : Real.binEntropy p₀ / Real.log 2 = mrrw1Rate δ := by
    rw [mrrw1Rate]
    have hp₀_eq : p₀ = 1 / 2 - Real.sqrt (δ * (1 - δ)) := by
      dsimp only [p₀]; rw [hr_eq_sqrt]; dsimp only [r]; ring
    rw [hp₀_eq]
  have hA_bound : A η * η / Real.log 2 < mrrw1Rate δ - mrrw2Transform (u ^ 2) := by
    have hmul_eq : (Real.log (1 - p₀) - Real.log p₀) * (p₀ - p) = A η * η := by
      rw [hlogp₀, hpdiff_eq]
      dsimp only [A]
      ring
    have hdiv := div_lt_div_of_pos_right (hmul_eq ▸ hbin_diff_gt) hlog2
    rw [sub_div, hmrrw1_eq] at hdiv
    simpa only [mrrw2Transform, p] using hdiv
  have hAB_scaled : B η * η / Real.log 2 < A η * η / Real.log 2 :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hBA hη_pos) hlog2
  have hparam_lt : mrrw2ParamRate δ u < mrrw1Rate δ := by
    rw [mrrw2ParamRate]
    linarith
  have hinf_le : mrrw2Rate δ ≤ mrrw2ParamRate δ u := by
    refine csInf_le ⟨0, ?_⟩ ⟨u, ⟨hu_pos.le, hu_lt.le⟩, rfl⟩
    rintro _ ⟨v, -, rfl⟩
    exact mrrw2ParamRate_nonneg δ v
  exact hinf_le.trans_lt hparam_lt

end AsymptoticMRRW2

end Cslib.Code
