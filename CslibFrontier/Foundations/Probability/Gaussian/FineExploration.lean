/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Prod.Lex.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Probability.Gaussian.StripInvariance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fine exploration, Hessian probe recovery, and Theorem 6.3 bounds

Formalizes the mathematical core of Section 6.2 (Algorithm 6.2 and Theorem 6.3, pp. 24–26) of the
fourth paper in `anthropics/formal-math` (*Public-key encryption from GapSVP, classically*, commit
`6bb031d7`, adapted from `QL.P04.Fine.Fine`), building directly on
`CslibFrontier.Foundations.Probability.Gaussian.StripInvariance`:

1. **Matrix unit pairs and symmetric quadratic recovery:**
   - `ProbabilityTheory.FineExploration.unitMat`: elementary matrices `u_p` and `u_p + u_q` with
     Frobenius norm squared at most `2` (`trace_transpose_mul_unitMat_le_two`).
   - `ProbabilityTheory.FineExploration.abs_entry_le_of_unitMat` and
     `ProbabilityTheory.FineExploration.abs_quad_le_of_abs_entry`: recovering entry bounds
     `|E p q| ≤ (3 / 2) B` and quadratic bounds `|vᵀ E v| ≤ (|ι| |κ|) M ‖v‖_F²` from upper-pair
     evaluations of a symmetric Hessian difference `E`.
2. **The fine-exploration probe set `𝒫`:**
   - `ProbabilityTheory.FineExploration.probeSet`: `{0} ∪ {± (i / (2 J)) • unitMat p q | 1 ≤ i ≤ J,
     toLex p ≤ toLex q}`.
   - `ProbabilityTheory.FineExploration.card_probeSet_le` (`≤ 2 J (|ι| |κ|)² + 1`) and
     `ProbabilityTheory.FineExploration.trace_transpose_mul_le_one_of_mem_probeSet` (`‖x‖_F² ≤ 1`).
3. **Second-derivative flatness, Hessian closeness, and YES-instance separation (Eqs. (6.2)–(6.3),
   Theorem 6.3(a)):**
   - `ProbabilityTheory.FineExploration.HasNodeSecondDerivBound`: interface for order-`J`
     one-sided numerical differentiation of the radial symmetrization `(a(c u) + a(-c u)) / 2`
     (matching Lemma 6.1).
   - `ProbabilityTheory.FineExploration.abs_half_second_deriv_le_of_flat` (Eq. (6.3)),
     `ProbabilityTheory.FineExploration.abs_half_second_deriv_sub_le_of_probeSet` (and the exact
     `128 (|ι| |κ|) J² θ` specialization),
     `ProbabilityTheory.FineExploration.abs_half_second_deriv_ge_of_definite` (Eq. (6.2), reusing
     `StripInvariance`), and
     `ProbabilityTheory.FineExploration.exists_probeSet_gap_of_definite_and_flat` (Theorem 6.3(a)).
4. **Section 6.2 parameter and estimate-count budgets (Eq. (6.1)):**
   - `ProbabilityTheory.FineExploration.exp_neg_two_mul_le_two_zpow_sq`,
     `ProbabilityTheory.FineExploration.four_mul_exp_two_mul_le`,
     `ProbabilityTheory.FineExploration.fineThreshold` (`θ_ℓ = (1/2) M^(-11(k-ℓ))`),
     `ProbabilityTheory.FineExploration.fine_yes_margin_lt`,
     `ProbabilityTheory.FineExploration.perLevel_estimates_le`, and
     `ProbabilityTheory.FineExploration.total_estimates_le`.
5. **Estimate-gap transfer, NO-instance descent termination, and union bound (Theorem 6.3(b)):**
   - `ProbabilityTheory.FineExploration.abs_abs_sub_sub_le_four_mul`,
     `ProbabilityTheory.FineExploration.abs_sub_lt_three_mul_of_est_lt`,
     `ProbabilityTheory.FineExploration.le_abs_sub_of_two_mul_le_est`,
     `ProbabilityTheory.FineExploration.no_instance_descent_terminates`, and
     `ProbabilityTheory.FineExploration.union_bound_estimates_le_tenth`.

## Main definitions

* `ProbabilityTheory.FineExploration.unitMat`: matrix unit or pair of matrix units in
  `Matrix ι κ ℝ`.
* `ProbabilityTheory.FineExploration.probeSet`: the finite probe set `𝒫` of Section 6.2.
* `ProbabilityTheory.FineExploration.HasNodeSecondDerivBound`: order-`J` node-to-second-derivative
  bound interface.
* `ProbabilityTheory.FineExploration.fineThreshold`: the geometric threshold ladder
  `θ_ℓ = (1 / 2) * M ^ (-(11 * (k - ℓ)))` of equation (6.1).
* `ProbabilityTheory.FineExploration.descentRun`: bounded level-by-level execution of a descent
  transition `step : ℕ → State → Option State`.

## Main results

* `ProbabilityTheory.FineExploration.trace_transpose_mul_unitMat_le_two`,
  `ProbabilityTheory.FineExploration.abs_entry_le_of_unitMat`,
  `ProbabilityTheory.FineExploration.abs_quad_le_of_abs_entry`: matrix-unit and Hessian bounds.
* `ProbabilityTheory.FineExploration.card_probeSet_le`,
  `ProbabilityTheory.FineExploration.trace_transpose_mul_le_one_of_mem_probeSet`: size and norm
  bounds for `probeSet`.
* `ProbabilityTheory.FineExploration.abs_half_second_deriv_le_of_flat`,
  `ProbabilityTheory.FineExploration.abs_half_second_deriv_sub_le_of_probeSet`,
  `ProbabilityTheory.FineExploration.abs_half_second_deriv_sub_le_of_probeSet_three_mul`,
  `ProbabilityTheory.FineExploration.abs_half_second_deriv_ge_of_definite`,
  `ProbabilityTheory.FineExploration.exists_probeSet_gap_of_definite_and_flat`: equations
  (6.2)–(6.3) and Theorem 6.3(a) probe separation.
* `ProbabilityTheory.FineExploration.exp_neg_two_mul_le_two_zpow_sq`,
  `ProbabilityTheory.FineExploration.four_mul_exp_two_mul_le`,
  `ProbabilityTheory.FineExploration.fineThreshold_step`,
  `ProbabilityTheory.FineExploration.fineEps_mul_pow_eleven_le`,
  `ProbabilityTheory.FineExploration.fine_yes_margin_lt`,
  `ProbabilityTheory.FineExploration.perLevel_estimates_le`,
  `ProbabilityTheory.FineExploration.total_estimates_le`: Section 6.2 numerical budgets.
* `ProbabilityTheory.FineExploration.abs_abs_sub_sub_le_four_mul`,
  `ProbabilityTheory.FineExploration.abs_sub_lt_three_mul_of_est_lt`,
  `ProbabilityTheory.FineExploration.le_abs_sub_of_two_mul_le_est`,
  `ProbabilityTheory.FineExploration.no_instance_descent_terminates`,
  `ProbabilityTheory.FineExploration.union_bound_estimates_le_tenth`: Theorem 6.3(b) gap transfer,
  level-descent termination, and error union bound.
-/

public section

noncomputable section

open Matrix Real Finset
open scoped ENNReal MatrixOrder

namespace ProbabilityTheory.FineExploration

/-! ### Matrix unit pairs and symmetric quadratic recovery -/

section MatrixUnits

variable {ι κ : Type*}

/-- Matrix unit `e_p` when `p = q`, or sum `e_p + e_q` of two distinct matrix units when `p ≠ q`
(Paper 4, Section 6.2, p. 24). -/
@[expose] def unitMat [DecidableEq ι] [DecidableEq κ] (p q : ι × κ) : Matrix ι κ ℝ :=
  if p = q then Matrix.single p.1 p.2 1 else Matrix.single p.1 p.2 1 + Matrix.single q.1 q.2 1

theorem unitMat_symm [DecidableEq ι] [DecidableEq κ] (p q : ι × κ) :
    unitMat p q = unitMat q p := by
  unfold unitMat
  by_cases h : p = q
  · subst h
    simp only [↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte, add_comm]

private theorem trace_transpose_mul_eq_sum_sq [Fintype ι] [Fintype κ] (x : Matrix ι κ ℝ) :
    (xᵀ * x).trace = ∑ p : ι × κ, Function.uncurry x p ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, sq]
  exact Finset.sum_comm

private theorem uncurry_single [DecidableEq ι] [DecidableEq κ] (p : ι × κ) :
    Function.uncurry (Matrix.single p.1 p.2 (1 : ℝ)) = Pi.single p (1 : ℝ) := by
  ext ⟨r, c⟩
  change Matrix.single p.1 p.2 (1 : ℝ) r c = Pi.single (M := fun _ => ℝ) p 1 (r, c)
  by_cases h : (r, c) = p
  · subst h
    simp only [Matrix.single_apply, and_self, ↓reduceIte, Pi.single_eq_same]
  · have h' : ¬(p.1 = r ∧ p.2 = c) := fun ⟨h1, h2⟩ => h (Prod.ext h1.symm h2.symm)
    simp only [Matrix.single_apply, h', ↓reduceIte, Pi.single_eq_of_ne h]

private theorem uncurry_unitMat_of_ne [DecidableEq ι] [DecidableEq κ] {p q : ι × κ} (h : p ≠ q) :
    Function.uncurry (unitMat p q) = Pi.single p (1 : ℝ) + Pi.single q (1 : ℝ) := by
  ext ⟨r, c⟩
  change (if p = q then Matrix.single p.1 p.2 (1 : ℝ)
    else Matrix.single p.1 p.2 1 + Matrix.single q.1 q.2 1) r c = _
  simp only [h, ↓reduceIte, Matrix.add_apply, Pi.add_apply, ← uncurry_single p, ← uncurry_single q]
  rfl

/-- Every matrix unit or pair of matrix units has Frobenius norm squared at most `2`
(Paper 4, Section 6.2, `frob_unitMat_sq_le`). -/
theorem trace_transpose_mul_unitMat_le_two [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p q : ι × κ) : ((unitMat p q)ᵀ * unitMat p q).trace ≤ 2 := by
  rw [trace_transpose_mul_eq_sum_sq]
  by_cases h : p = q
  · subst h
    simp only [unitMat, ↓reduceIte, uncurry_single, Pi.single_apply]
    rw [Finset.sum_eq_single p
      (fun x _ hx => by simp only [hx, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow])
      (fun hp => absurd (Finset.mem_univ p) hp)]
    norm_num
  · have hsum : ∀ x : ι × κ, Function.uncurry (unitMat p q) x ^ 2 =
        (if x = p then (1 : ℝ) else 0) + (if x = q then 1 else 0) := fun x => by
      rw [uncurry_unitMat_of_ne h, Pi.add_apply, Pi.single_apply, Pi.single_apply]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) h
      · norm_num
      · norm_num
      · norm_num
    simp only [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num

private theorem quad_unitMat [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {E : Matrix (ι × κ) (ι × κ) ℝ} (hE : E.IsSymm) (p q : ι × κ) :
    Function.uncurry (unitMat p q) ⬝ᵥ E *ᵥ Function.uncurry (unitMat p q) =
      if p = q then E p p else E p p + E q q + 2 * E p q := by
  have hsingle (a b : ι × κ) :
      Pi.single a (1 : ℝ) ⬝ᵥ E *ᵥ Pi.single b (1 : ℝ) = E a b := by
    rw [Matrix.mulVec_single_one, single_dotProduct, one_mul]
    rfl
  by_cases h : p = q
  · subst h
    simp only [unitMat, ↓reduceIte, uncurry_single, hsingle]
  · simp only [h, ↓reduceIte, uncurry_unitMat_of_ne h, Matrix.mulVec_add, dotProduct_add,
      add_dotProduct, hsingle, hE.apply q p]
    ring

/-- Polarization recovery for symmetric Hessian matrices (Paper 4, Section 6.2, p. 25): if a
symmetric matrix `E` satisfies `|uᵀ E u| ≤ B` on all upper-pair matrix units `unitMat p q`
(`toLex p ≤ toLex q`), then every entry satisfies `|E p q| ≤ (3 / 2) * B`. -/
theorem abs_entry_le_of_unitMat [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
    {E : Matrix (ι × κ) (ι × κ) ℝ} (hE : E.IsSymm) {B : ℝ}
    (hB : ∀ p q : ι × κ, toLex p ≤ toLex q →
      |Function.uncurry (unitMat p q) ⬝ᵥ E *ᵥ Function.uncurry (unitMat p q)| ≤ B)
    (p q : ι × κ) : |E p q| ≤ 3 / 2 * B := by
  have hdiag (a : ι × κ) : |E a a| ≤ B := by
    have h := hB a a le_rfl
    simpa only [quad_unitMat hE, ↓reduceIte] using h
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hdiag p)
  by_cases hpq : p = q
  · subst hpq
    linarith [hdiag p]
  · have hoff {a b : ι × κ} (hne : a ≠ b) (hle : toLex a ≤ toLex b) : |E a b| ≤ 3 / 2 * B := by
      have hsum := hB a b hle
      simp only [quad_unitMat hE, hne, ↓reduceIte] at hsum
      have hrew : 2 * E a b = (E a a + E b b + 2 * E a b) - E a a - E b b := by ring
      have h2 : |2 * E a b| ≤ 3 * B := by
        rw [hrew]
        have h1 := abs_sub (E a a + E b b + 2 * E a b - E a a) (E b b)
        have h2' := abs_sub (E a a + E b b + 2 * E a b) (E a a)
        linarith [hdiag a, hdiag b]
      rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h2
      linarith
    rcases le_total (toLex p) (toLex q) with hle | hle
    · exact hoff hpq hle
    · rw [← hE.apply p q]
      exact hoff (Ne.symm hpq) hle

/-- Entry-bound to quadratic-form bound via Cauchy–Schwarz (Paper 4, Section 6.2, p. 25):
if `|E p q| ≤ M` for all `p, q`, then `|vᵀ E v| ≤ (|ι| * |κ|) * M * tr(vᵀ v)`. -/
theorem abs_quad_le_of_abs_entry [Fintype ι] [Fintype κ] {E : Matrix (ι × κ) (ι × κ) ℝ} {M : ℝ}
    (hE : ∀ p q, |E p q| ≤ M) (v : Matrix ι κ ℝ) :
    |Function.uncurry v ⬝ᵥ E *ᵥ Function.uncurry v| ≤
      (Fintype.card ι * Fintype.card κ : ℝ) * M * (vᵀ * v).trace := by
  by_cases hemp : IsEmpty (ι × κ)
  · simp only [dotProduct, Matrix.trace, Matrix.diag_apply, Finset.univ_eq_empty,
      Finset.sum_empty, abs_zero]
    have hcard : Fintype.card ι * Fintype.card κ = 0 := by
      rw [← Fintype.card_prod]
      exact Fintype.card_eq_zero
    simp only [← Nat.cast_mul, hcard, Nat.cast_zero, zero_mul, le_refl]
  · obtain ⟨p₀⟩ := not_isEmpty_iff.mp hemp
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hE p₀ p₀)
    have hsum : Function.uncurry v ⬝ᵥ E *ᵥ Function.uncurry v =
        ∑ p : ι × κ, ∑ q : ι × κ, Function.uncurry v p * E p q * Function.uncurry v q := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    have hstep1 : |Function.uncurry v ⬝ᵥ E *ᵥ Function.uncurry v| ≤
        M * (∑ p : ι × κ, |Function.uncurry v p|) ^ 2 := by
      rw [hsum, sq, Finset.sum_mul, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [abs_mul, abs_mul]
      calc |Function.uncurry v p| * |E p q| * |Function.uncurry v q|
          ≤ |Function.uncurry v p| * M * |Function.uncurry v q| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hE p q) (abs_nonneg _)) (abs_nonneg _)
        _ = M * (|Function.uncurry v p| * |Function.uncurry v q|) := by ring
    have hcs : (∑ p : ι × κ, |Function.uncurry v p|) ^ 2 ≤
        (Fintype.card ι * Fintype.card κ : ℝ) * (vᵀ * v).trace := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × κ))
        (fun _ => (1 : ℝ)) (fun p => |Function.uncurry v p|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Fintype.card_prod, Nat.cast_mul, sq_abs] at h
      rwa [trace_transpose_mul_eq_sum_sq]
    calc |Function.uncurry v ⬝ᵥ E *ᵥ Function.uncurry v|
        ≤ M * (∑ p : ι × κ, |Function.uncurry v p|) ^ 2 := hstep1
      _ ≤ M * ((Fintype.card ι * Fintype.card κ : ℝ) * (vᵀ * v).trace) :=
          mul_le_mul_of_nonneg_left hcs hM0
      _ = (Fintype.card ι * Fintype.card κ : ℝ) * M * (vᵀ * v).trace := by ring

end MatrixUnits

/-! ### The fine-exploration probe set `𝒫` -/

section ProbeSet

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

/-- The fine-exploration probe set `𝒫` of Paper 4, Section 6.2 (p. 24): `0` together with
`± (i / (2 J)) • unitMat p q` for `1 ≤ i ≤ J` and `toLex p ≤ toLex q`. -/
@[expose] def probeSet (J : ℕ) : Finset (Matrix ι κ ℝ) :=
  let U : Finset ((ι × κ) × (ι × κ)) :=
    Finset.univ.filter fun pq => toLex pq.1 ≤ toLex pq.2
  insert 0
    (((Finset.Icc 1 J ×ˢ U).image fun ⟨i, p, q⟩ =>
        ((i : ℝ) / (2 * J)) • unitMat p q) ∪
      ((Finset.Icc 1 J ×ˢ U).image fun ⟨i, p, q⟩ =>
        -(((i : ℝ) / (2 * J)) • unitMat p q)))

theorem zero_mem_probeSet (J : ℕ) : (0 : Matrix ι κ ℝ) ∈ probeSet (ι := ι) (κ := κ) J :=
  Finset.mem_insert_self 0 _

theorem pos_smul_unitMat_mem_probeSet {J i : ℕ} (hi : i ∈ Finset.Icc 1 J) {p q : ι × κ}
    (hpq : toLex p ≤ toLex q) :
    ((i : ℝ) / (2 * J)) • unitMat p q ∈ probeSet (ι := ι) (κ := κ) J := by
  refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ?_))
  exact ⟨(i, (p, q)), Finset.mem_product.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩⟩,
    rfl⟩

theorem neg_smul_unitMat_mem_probeSet {J i : ℕ} (hi : i ∈ Finset.Icc 1 J) {p q : ι × κ}
    (hpq : toLex p ≤ toLex q) :
    -(((i : ℝ) / (2 * J)) • unitMat p q) ∈ probeSet (ι := ι) (κ := κ) J := by
  refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ?_))
  exact ⟨(i, (p, q)), Finset.mem_product.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩⟩,
    rfl⟩

/-- Size bound for `probeSet` (Paper 4, Section 6.2, `length_points`):
`#𝒫 ≤ 2 * J * (|ι| * |κ|)² + 1`. -/
theorem card_probeSet_le (J : ℕ) :
    (probeSet (ι := ι) (κ := κ) J).card ≤ 2 * J * (Fintype.card ι * Fintype.card κ) ^ 2 + 1 := by
  unfold probeSet
  set U : Finset ((ι × κ) × (ι × κ)) :=
    Finset.univ.filter fun pq => toLex pq.1 ≤ toLex pq.2
  have hup : U.card ≤ (Fintype.card ι * Fintype.card κ) ^ 2 := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    simp only [Finset.card_univ, Fintype.card_prod, sq]
  have hprod : (Finset.Icc 1 J ×ˢ U).card ≤ J * (Fintype.card ι * Fintype.card κ) ^ 2 := by
    rw [Finset.card_product, Nat.card_Icc]
    simpa only [Nat.add_sub_cancel] using Nat.mul_le_mul_left J hup
  refine (Finset.card_insert_le _ _).trans ?_
  refine (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) 1).trans ?_
  rw [mul_assoc 2 J, two_mul]
  exact Nat.add_le_add_right (Nat.add_le_add hprod hprod) 1

/-- Every element of `probeSet` has Frobenius norm squared at most `1` (Paper 4, Section 6.2,
`norm_points_le`, p. 24). -/
theorem trace_transpose_mul_le_one_of_mem_probeSet {J : ℕ} {x : Matrix ι κ ℝ}
    (hx : x ∈ probeSet (ι := ι) (κ := κ) J) : (xᵀ * x).trace ≤ 1 := by
  have hscaled {i : ℕ} (hi : i ∈ Finset.Icc 1 J) (p q : ι × κ) :
      ((((i : ℝ) / (2 * J)) • unitMat p q)ᵀ * (((i : ℝ) / (2 * J)) • unitMat p q)).trace ≤ 1 := by
    have hJ : 0 < (J : ℝ) :=
      Nat.cast_pos.mpr ((Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2)
    have hiJ : (i : ℝ) ≤ J := Nat.cast_le.mpr (Finset.mem_Icc.mp hi).2
    have hratio : (i : ℝ) / (2 * J) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    have hsq : ((i : ℝ) / (2 * J)) ^ 2 ≤ 1 / 4 := by
      calc ((i : ℝ) / (2 * J)) ^ 2 ≤ (1 / 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hratio 2
        _ = 1 / 4 := by norm_num
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
      Matrix.trace_smul, smul_eq_mul]
    have hu_nn : 0 ≤ ((unitMat p q)ᵀ * unitMat p q).trace := by
      rw [trace_transpose_mul_eq_sum_sq]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hu_le : ((unitMat p q)ᵀ * unitMat p q).trace ≤ 2 := trace_transpose_mul_unitMat_le_two p q
    nlinarith
  rcases Finset.mem_insert.mp hx with rfl | hmem
  · simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.trace_zero, zero_le_one]
  · rcases Finset.mem_union.mp hmem with hpos | hneg
    · obtain ⟨⟨i, ⟨p, q⟩⟩, ht, rfl⟩ := Finset.mem_image.mp hpos
      exact hscaled (Finset.mem_product.mp ht).1 p q
    · obtain ⟨⟨i, ⟨p, q⟩⟩, ht, rfl⟩ := Finset.mem_image.mp hneg
      rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      exact hscaled (Finset.mem_product.mp ht).1 p q

end ProbeSet

/-! ### Equations (6.2)–(6.3) and Theorem 6.3(a) YES-instance separation -/

section HessianRecovery

variable {ι κ : Type*}

/-- Order-`J` node-to-second-derivative bound along direction `u` (abstracting Paper 4, Lemma 6.1
applied to `ψ_{a, u}(ξ) = (a(√ξ u) + a(-√ξ u)) / 2`, where `√(δ_i) = i / (2 J)`). -/
@[expose] def HasNodeSecondDerivBound (a : Matrix ι κ ℝ → ℝ) (J : ℕ) (η : ℝ)
    (u : Matrix ι κ ℝ) : Prop :=
  ∀ b : ℝ, 0 ≤ b →
    (∀ i ∈ Finset.Icc 1 J,
      |1 / 2 * (a (((i : ℝ) / (2 * J)) • u) + a (-(((i : ℝ) / (2 * J)) • u))) - a 0| ≤ b) →
    |1 / 2 * iteratedDeriv 2 (fun t : ℝ => a (t • u)) 0| ≤ 14 * (J : ℝ) ^ 2 * b + η

/-- Equation (6.3) of Paper 4 (p. 25, `hess_flat`): an `ε`-flat function along `v` satisfying the
order-`J` node bound has `|(1 / 2) ∂_v² a(0)| ≤ 14 * J² * ε + η`. -/
theorem abs_half_second_deriv_le_of_flat {a : Matrix ι κ ℝ → ℝ} {J : ℕ} {η ε : ℝ}
    {v : Matrix ι κ ℝ} (hnode : HasNodeSecondDerivBound a J η v)
    (hflat : ∀ t : ℝ, |a (t • v) - a 0| ≤ ε) :
    |1 / 2 * iteratedDeriv 2 (fun t : ℝ => a (t • v)) 0| ≤ 14 * (J : ℝ) ^ 2 * ε + η := by
  have hε0 : 0 ≤ ε := by
    have h0 := hflat 0
    simpa only [zero_smul, sub_self, abs_zero] using h0
  refine hnode ε hε0 fun i _ => ?_
  have hpos := hflat ((i : ℝ) / (2 * J))
  have hneg := hflat (-((i : ℝ) / (2 * J)))
  rw [neg_smul] at hneg
  have hrew : 1 / 2 * (a (((i : ℝ) / (2 * J)) • v) + a (-(((i : ℝ) / (2 * J)) • v))) - a 0 =
      ((a (((i : ℝ) / (2 * J)) • v) - a 0) + (a (-(((i : ℝ) / (2 * J)) • v)) - a 0)) / 2 := by
    ring
  rw [hrew, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith [abs_add_le (a (((i : ℝ) / (2 * J)) • v) - a 0)
    (a (-(((i : ℝ) / (2 * J)) • v)) - a 0)]

variable [Fintype ι] [Fintype κ]

/-- Hessian closeness from probe-set closeness (Paper 4, Section 6.2, `hess_close`, p. 25):
if `aG` and `aU` differ by at most `δ` on `probeSet J`, their second derivative difference at `0`
is given by a symmetric matrix `E`, and `aG - aU` satisfies `HasNodeSecondDerivBound` on all
upper-pair matrix units `unitMat p q`, then along every `v`,
`|(1 / 2) ∂_v² (aG - aU)(0)| ≤ (|ι| * |κ|) * (3 / 2 * (28 * J² * δ + η)) * tr(vᵀ v)`. -/
theorem abs_half_second_deriv_sub_le_of_probeSet [LinearOrder ι] [LinearOrder κ]
    {aG aU : Matrix ι κ ℝ → ℝ} {E : Matrix (ι × κ) (ι × κ) ℝ} (hE : E.IsSymm)
    (hquad : ∀ u : Matrix ι κ ℝ,
      1 / 2 * iteratedDeriv 2 (fun t : ℝ => (aG - aU) (t • u)) 0 =
        Function.uncurry u ⬝ᵥ E *ᵥ Function.uncurry u)
    {J : ℕ} {η δ : ℝ}
    (hnode : ∀ p q : ι × κ, toLex p ≤ toLex q →
      HasNodeSecondDerivBound (aG - aU) J η (unitMat p q))
    (hclose : ∀ x ∈ probeSet (ι := ι) (κ := κ) J, |aG x - aU x| ≤ δ)
    (v : Matrix ι κ ℝ) :
    |1 / 2 * iteratedDeriv 2 (fun t : ℝ => (aG - aU) (t • v)) 0| ≤
      (Fintype.card ι * Fintype.card κ : ℝ) * (3 / 2 * (28 * (J : ℝ) ^ 2 * δ + η)) *
        (vᵀ * v).trace := by
  have h0 : |aG 0 - aU 0| ≤ δ := hclose 0 (zero_mem_probeSet J)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h0
  have hat_unit : ∀ p q : ι × κ, toLex p ≤ toLex q →
      |Function.uncurry (unitMat p q) ⬝ᵥ E *ᵥ Function.uncurry (unitMat p q)| ≤
        28 * (J : ℝ) ^ 2 * δ + η := fun p q hpq => by
    rw [← hquad (unitMat p q)]
    refine (hnode p q hpq (2 * δ) (by positivity) fun i hi => ?_).trans_eq (by ring)
    have hp := hclose _ (pos_smul_unitMat_mem_probeSet hi hpq)
    have hn := hclose _ (neg_smul_unitMat_mem_probeSet hi hpq)
    simp only [Pi.sub_apply]
    have hrew : 1 / 2 * ((aG (((i : ℝ) / (2 * J)) • unitMat p q) -
          aU (((i : ℝ) / (2 * J)) • unitMat p q)) +
          (aG (-(((i : ℝ) / (2 * J)) • unitMat p q)) -
          aU (-(((i : ℝ) / (2 * J)) • unitMat p q)))) - (aG 0 - aU 0) =
        ((aG (((i : ℝ) / (2 * J)) • unitMat p q) - aU (((i : ℝ) / (2 * J)) • unitMat p q)) +
          (aG (-(((i : ℝ) / (2 * J)) • unitMat p q)) -
          aU (-(((i : ℝ) / (2 * J)) • unitMat p q)))) / 2 - (aG 0 - aU 0) := by
      ring
    rw [hrew]
    have htri := abs_sub
      (((aG (((i : ℝ) / (2 * J)) • unitMat p q) - aU (((i : ℝ) / (2 * J)) • unitMat p q)) +
        (aG (-(((i : ℝ) / (2 * J)) • unitMat p q)) -
        aU (-(((i : ℝ) / (2 * J)) • unitMat p q)))) / 2) (aG 0 - aU 0)
    have havg := abs_add_le
      (aG (((i : ℝ) / (2 * J)) • unitMat p q) - aU (((i : ℝ) / (2 * J)) • unitMat p q))
      (aG (-(((i : ℝ) / (2 * J)) • unitMat p q)) - aU (-(((i : ℝ) / (2 * J)) • unitMat p q)))
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at htri
    linarith
  rw [hquad v]
  exact abs_quad_le_of_abs_entry (abs_entry_le_of_unitMat hE hat_unit) v

/-- Paper 4, Section 6.2 exact `128 * |ι| * |κ| * J² * θ` Hessian closeness bound at `δ = 3 * θ`
and `η ≤ θ` (`1 ≤ J`). -/
theorem abs_half_second_deriv_sub_le_of_probeSet_three_mul [LinearOrder ι] [LinearOrder κ]
    {aG aU : Matrix ι κ ℝ → ℝ} {E : Matrix (ι × κ) (ι × κ) ℝ} (hE : E.IsSymm)
    (hquad : ∀ u : Matrix ι κ ℝ,
      1 / 2 * iteratedDeriv 2 (fun t : ℝ => (aG - aU) (t • u)) 0 =
        Function.uncurry u ⬝ᵥ E *ᵥ Function.uncurry u)
    {J : ℕ} (hJ : 1 ≤ J) {η θ : ℝ} (hη : η ≤ θ)
    (hnode : ∀ p q : ι × κ, toLex p ≤ toLex q →
      HasNodeSecondDerivBound (aG - aU) J η (unitMat p q))
    (hclose : ∀ x ∈ probeSet (ι := ι) (κ := κ) J, |aG x - aU x| ≤ 3 * θ)
    (v : Matrix ι κ ℝ) :
    |1 / 2 * iteratedDeriv 2 (fun t : ℝ => (aG - aU) (t • v)) 0| ≤
      128 * (Fintype.card ι * Fintype.card κ : ℝ) * (J : ℝ) ^ 2 * θ * (vᵀ * v).trace := by
  have hθ0 : 0 ≤ θ := by
    have h0 := hclose 0 (zero_mem_probeSet J)
    linarith [abs_nonneg (aG 0 - aU 0)]
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) ^ 2 := by
    have h : (1 : ℝ) ≤ J := Nat.one_le_cast.mpr hJ
    nlinarith
  have hbase := abs_half_second_deriv_sub_le_of_probeSet hE hquad hnode hclose v
  have htr : 0 ≤ (vᵀ * v).trace := by
    rw [trace_transpose_mul_eq_sum_sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hconst : 3 / 2 * (28 * (J : ℝ) ^ 2 * (3 * θ) + η) ≤ 128 * (J : ℝ) ^ 2 * θ := by
    nlinarith
  calc |1 / 2 * iteratedDeriv 2 (fun t : ℝ => (aG - aU) (t • v)) 0|
      ≤ (Fintype.card ι * Fintype.card κ : ℝ) * (3 / 2 * (28 * (J : ℝ) ^ 2 * (3 * θ) + η)) *
          (vᵀ * v).trace := hbase
    _ ≤ (Fintype.card ι * Fintype.card κ : ℝ) * (128 * (J : ℝ) ^ 2 * θ) * (vᵀ * v).trace := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hconst (by positivity)) htr
    _ = 128 * (Fintype.card ι * Fintype.card κ : ℝ) * (J : ℝ) ^ 2 * θ * (vᵀ * v).trace := by ring

/-- Equation (6.2) of Paper 4 (p. 25, `State.hess_large`): for a `±τ`-definite first-order PSD
expansion `Θ` and a unit Frobenius matrix `v`,
`|(1 / 2) ∂_v² aU(0)| = κ_val * |tr(Θ vᵀ v)| ≥ κ_val * τ`. -/
theorem abs_half_second_deriv_ge_of_definite [DecidableEq κ]
    {B : Matrix κ κ ℝ → ℝ} {Θ : Matrix κ κ ℝ} {C_B κ_val τ : ℝ} (hκ : 0 ≤ κ_val)
    (hB : ∀ Δ : Matrix κ κ ℝ, Δ.PosSemidef → |B Δ - B 0 - (Θ * Δ).trace| ≤ C_B * Δ.trace ^ 2)
    (hΘ : τ • (1 : Matrix κ κ ℝ) ≤ Θ ∨ Θ ≤ -(τ • (1 : Matrix κ κ ℝ)))
    {aU : Matrix ι κ ℝ → ℝ} (haU : ∀ x, aU x = B (κ_val • (xᵀ * x)))
    {v : Matrix ι κ ℝ} (hv : (vᵀ * v).trace = 1)
    (hsm : ContDiff ℝ 2 (fun t : ℝ => aU (t • v))) :
    |1 / 2 * iteratedDeriv 2 (fun t : ℝ => aU (t • v)) 0| = κ_val * |(Θ * (vᵀ * v)).trace| ∧
      κ_val * τ ≤ |1 / 2 * iteratedDeriv 2 (fun t : ℝ => aU (t • v)) 0| := by
  have h41 := half_second_deriv_eq_trace_of_firstOrderExpansion hκ hB haU hsm
  have habs : |1 / 2 * iteratedDeriv 2 (fun t : ℝ => aU (t • v)) 0| =
      κ_val * |(Θ * (vᵀ * v)).trace| := by
    rw [h41, abs_mul, abs_of_nonneg hκ]
  refine ⟨habs, ?_⟩
  rw [habs]
  have htr := Matrix.abs_trace_mul_transpose_mul_ge hΘ v
  rw [hv, mul_one] at htr
  exact mul_le_mul_of_nonneg_left htr hκ

/-- Theorem 6.3(a) YES-instance probe separation (Paper 4, Section 6.2, p. 25, `State.not_close`):
uniting Eq. (6.2) (`aU` definite), Eq. (6.3) (`aG` flat along `v`), and `probeSet` Hessian recovery
yields a probe `x ∈ probeSet J` where `|aG x - aU x| > δ`. -/
theorem exists_probeSet_gap_of_definite_and_flat [LinearOrder ι] [LinearOrder κ]
    {B : Matrix κ κ ℝ → ℝ} {Θ : Matrix κ κ ℝ} {C_B κ_val τ ε δ ηG ηDiff : ℝ}
    (hκ : 0 ≤ κ_val)
    (hB : ∀ Δ : Matrix κ κ ℝ, Δ.PosSemidef → |B Δ - B 0 - (Θ * Δ).trace| ≤ C_B * Δ.trace ^ 2)
    (hΘ : τ • (1 : Matrix κ κ ℝ) ≤ Θ ∨ Θ ≤ -(τ • (1 : Matrix κ κ ℝ)))
    {aG aU : Matrix ι κ ℝ → ℝ} (haU : ∀ x, aU x = B (κ_val • (xᵀ * x)))
    {E : Matrix (ι × κ) (ι × κ) ℝ} (hE : E.IsSymm)
    (hquad : ∀ u : Matrix ι κ ℝ,
      1 / 2 * iteratedDeriv 2 (fun t : ℝ => (aG - aU) (t • u)) 0 =
        Function.uncurry u ⬝ᵥ E *ᵥ Function.uncurry u)
    {J : ℕ} {v : Matrix ι κ ℝ} (hv : (vᵀ * v).trace = 1)
    (hG2 : ContDiff ℝ 2 (fun t : ℝ => aG (t • v)))
    (hU2 : ContDiff ℝ 2 (fun t : ℝ => aU (t • v)))
    (hflat : ∀ t : ℝ, |aG (t • v) - aG 0| ≤ ε)
    (hnodeG : HasNodeSecondDerivBound aG J ηG v)
    (hnodeDiff : ∀ p q : ι × κ, toLex p ≤ toLex q →
      HasNodeSecondDerivBound (aG - aU) J ηDiff (unitMat p q))
    (hmargin : (14 * (J : ℝ) ^ 2 * ε + ηG) +
        (Fintype.card ι * Fintype.card κ : ℝ) * (3 / 2 * (28 * (J : ℝ) ^ 2 * δ + ηDiff)) <
        κ_val * τ) :
    ∃ x ∈ probeSet (ι := ι) (κ := κ) J, δ < |aG x - aU x| := by
  by_contra hno
  push Not at hno
  have hlarge := (abs_half_second_deriv_ge_of_definite hκ hB hΘ haU hv hU2).2
  have hsmall := abs_half_second_deriv_le_of_flat hnodeG hflat
  have hnear := abs_half_second_deriv_sub_le_of_probeSet hE hquad hnodeDiff hno v
  rw [hv, mul_one] at hnear
  have hsub : 1 / 2 * iteratedDeriv 2 (fun t : ℝ => (aG - aU) (t • v)) 0 =
      1 / 2 * iteratedDeriv 2 (fun t : ℝ => aG (t • v)) 0 -
        1 / 2 * iteratedDeriv 2 (fun t : ℝ => aU (t • v)) 0 := by
    have h := iteratedDeriv_fun_sub (x := (0 : ℝ)) (n := 2) hG2.contDiffAt hU2.contDiffAt
    change 1 / 2 * iteratedDeriv 2 (fun t : ℝ => aG (t • v) - aU (t • v)) 0 = _
    rw [h]
    ring
  rw [hsub] at hnear
  have htri := abs_sub_abs_le_abs_sub
    (1 / 2 * iteratedDeriv 2 (fun t : ℝ => aU (t • v)) 0)
    (1 / 2 * iteratedDeriv 2 (fun t : ℝ => aG (t • v)) 0)
  rw [abs_sub_comm] at hnear
  linarith

end HessianRecovery

/-! ### Section 6.2 numerical parameter and estimate-count budgets (Eq. (6.1)) -/

section ParameterBudget

/-- Exponential decay of the Lemma 6.1 node error: `exp (-2 J) ≤ (2 ^ (-J))²` (using `4 < e²`). -/
theorem exp_neg_two_mul_le_two_zpow_sq (J : ℕ) :
    exp (-2 * (J : ℝ)) ≤ ((2 : ℝ) ^ (-(J : ℤ))) ^ 2 := by
  have he2 : (4 : ℝ) ≤ exp 2 := by
    have h1 : (2 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      _ = exp 2 := by
        rw [← Real.exp_natCast_mul]
        norm_num
  have hinv : exp (-2) ≤ (2 : ℝ)⁻¹ ^ 2 := by
    rw [Real.exp_neg, inv_pow]
    exact inv_anti₀ (by norm_num) (by linarith)
  calc exp (-2 * (J : ℝ)) = (exp (-2)) ^ J := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
    _ ≤ ((2 : ℝ)⁻¹ ^ 2) ^ J := pow_le_pow_left₀ (Real.exp_pos _).le hinv J
    _ = ((2 : ℝ) ^ (-(J : ℤ))) ^ 2 := by
        rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, ← pow_mul, ← pow_mul, mul_comm 2 J]

/-- Paper 4, Section 6.2 (`nodes_error_le`, p. 25): `4 e² J e^(-2J) c ≤ ε` when `c ≤ 4`,
`e^(-2J) ≤ ε²`, `J ≤ n`, and `16 e² n ε ≤ 1`. -/
theorem four_mul_exp_two_mul_le {J : ℕ} {n c ε : ℝ} (hε : 0 ≤ ε) (hc : c ≤ 4)
    (hdecay : exp (-2 * (J : ℝ)) ≤ ε ^ 2) (hJn : (J : ℝ) ≤ n)
    (hsmall : 16 * exp 2 * n * ε ≤ 1) :
    4 * exp 2 * (J : ℝ) * exp (-2 * (J : ℝ)) * c ≤ ε := by
  have h1 : 4 * exp 2 * (J : ℝ) * exp (-2 * (J : ℝ)) * c ≤
      4 * exp 2 * (J : ℝ) * exp (-2 * (J : ℝ)) * 4 :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  have h2 : 4 * exp 2 * (J : ℝ) * exp (-2 * (J : ℝ)) * 4 ≤ 16 * exp 2 * n * ε ^ 2 := by
    have hJe : (J : ℝ) * exp (-2 * (J : ℝ)) ≤ n * ε ^ 2 :=
      mul_le_mul hJn hdecay (Real.exp_pos _).le ((Nat.cast_nonneg J).trans hJn)
    have hpos : 0 ≤ 16 * exp 2 := by positivity
    calc 4 * exp 2 * (J : ℝ) * exp (-2 * (J : ℝ)) * 4
        = (16 * exp 2) * ((J : ℝ) * exp (-2 * (J : ℝ))) := by ring
      _ ≤ (16 * exp 2) * (n * ε ^ 2) := mul_le_mul_of_nonneg_left hJe hpos
      _ = 16 * exp 2 * n * ε ^ 2 := by ring
  calc 4 * exp 2 * (J : ℝ) * exp (-2 * (J : ℝ)) * c
      ≤ 16 * exp 2 * n * ε ^ 2 := h1.trans h2
    _ = (16 * exp 2 * n * ε) * ε := by ring
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hsmall hε
    _ = ε := one_mul ε

/-- The geometric threshold ladder `θ_ℓ = (1 / 2) * M ^ (-(11 * (k - ℓ)))` of Paper 4,
equation (6.1) (p. 24). -/
@[expose] def fineThreshold (M : ℝ) (k ℓ : ℕ) : ℝ :=
  1 / 2 * M ^ (-(11 * ((k - ℓ : ℕ) : ℤ)))

theorem fineThreshold_top (M : ℝ) (k : ℕ) : fineThreshold M k k = 1 / 2 := by
  simp only [fineThreshold, Nat.sub_self, Nat.cast_zero, mul_zero, neg_zero, zpow_zero, mul_one]

theorem fineThreshold_pos {M : ℝ} (hM : 0 < M) (k ℓ : ℕ) : 0 < fineThreshold M k ℓ := by
  unfold fineThreshold
  positivity

/-- Adjacent threshold ratio (Paper 4, Section 6.2, p. 25): `M^11 * θ_{ℓ - 1} = θ_ℓ` for
`1 ≤ ℓ ≤ k`. -/
theorem fineThreshold_step {M : ℝ} (hM : M ≠ 0) {k ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) :
    M ^ 11 * fineThreshold M k (ℓ - 1) = fineThreshold M k ℓ := by
  unfold fineThreshold
  have hexp : (-(11 * ((k - (ℓ - 1) : ℕ) : ℤ))) = -(11 * ((k - ℓ : ℕ) : ℤ)) - 11 := by omega
  rw [hexp, zpow_sub₀ hM, zpow_ofNat]
  field_simp [pow_ne_zero 11 hM]

/-- Paper 4, Section 6.2 (`Fine.eps_mul_le`): `ε * M^11 ≤ 2 * θ_ℓ` for `ε = M^(-22 k)`, `1 ≤ k`,
`1 ≤ M`, and any `ℓ : ℕ`. -/
theorem fineEps_mul_pow_eleven_le {M : ℝ} (hM : 1 ≤ M) {k ℓ : ℕ} (hk : 1 ≤ k) :
    M ^ (-(22 * k : ℤ)) * M ^ 11 ≤ 2 * fineThreshold M k ℓ := by
  have hM0 : M ≠ 0 := (zero_lt_one.trans_le hM).ne'
  rw [fineThreshold, show 2 * (1 / 2 * M ^ (-(11 * ((k - ℓ : ℕ) : ℤ)))) =
    M ^ (-(11 * ((k - ℓ : ℕ) : ℤ))) by ring, ← zpow_natCast M 11, ← zpow_add₀ hM0]
  exact zpow_le_zpow_right₀ hM (by omega)

/-- Paper 4, Section 6.2 YES-instance margin (p. 25, `State.not_close`):
`M³ ε + θ_ℓ / M⁶ < (3 / 4) (θ_ℓ / M⁵)` for `ε = M^(-22 k)`, `3 ≤ M`, `1 ≤ k`, and any `ℓ : ℕ`. -/
theorem fine_yes_margin_lt {M : ℝ} (hM : 3 ≤ M) {k ℓ : ℕ} (hk : 1 ≤ k) :
    M ^ 3 * M ^ (-(22 * k : ℤ)) + fineThreshold M k ℓ / M ^ 6 <
      3 / 4 * (fineThreshold M k ℓ / M ^ 5) := by
  have hMpos : 0 < M := by linarith
  have hθpos : 0 < fineThreshold M k ℓ := fineThreshold_pos hMpos k ℓ
  have heps : M ^ (-(22 * k : ℤ)) * M ^ 11 ≤ 2 * fineThreshold M k ℓ :=
    fineEps_mul_pow_eleven_le (by linarith) hk
  have hterm1 : M ^ 3 * M ^ (-(22 * k : ℤ)) ≤ 2 * fineThreshold M k ℓ / M ^ 8 := by
    rw [le_div_iff₀ (pow_pos hMpos 8)]
    calc M ^ 3 * M ^ (-(22 * k : ℤ)) * M ^ 8
        = M ^ (-(22 * k : ℤ)) * M ^ 11 := by ring
      _ ≤ 2 * fineThreshold M k ℓ := heps
  have hM3 : (27 : ℝ) ≤ M ^ 3 := by
    calc (27 : ℝ) = 3 ^ 3 := by norm_num
      _ ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) hM 3
  have hcomb : 2 / M ^ 8 + 1 / M ^ 6 < 3 / 4 / M ^ 5 := by
    have hnum : (2 + M ^ 2) * 4 < 3 * M ^ 3 := by nlinarith
    have hden : 0 < 4 * M ^ 8 := by positivity
    rw [show 2 / M ^ 8 + 1 / M ^ 6 = ((2 + M ^ 2) * 4) / (4 * M ^ 8) by field_simp,
      show 3 / 4 / M ^ 5 = (3 * M ^ 3) / (4 * M ^ 8) by field_simp]
    exact div_lt_div_of_pos_right hnum hden
  calc M ^ 3 * M ^ (-(22 * k : ℤ)) + fineThreshold M k ℓ / M ^ 6
      ≤ 2 * fineThreshold M k ℓ / M ^ 8 + fineThreshold M k ℓ / M ^ 6 :=
        add_le_add hterm1 le_rfl
    _ = fineThreshold M k ℓ * (2 / M ^ 8 + 1 / M ^ 6) := by ring
    _ < fineThreshold M k ℓ * (3 / 4 / M ^ 5) := mul_lt_mul_of_pos_left hcomb hθpos
    _ = 3 / 4 * (fineThreshold M k ℓ / M ^ 5) := by ring

/-- Per-level estimate-count bound (Paper 4, Theorem 6.3, p. 25, `Par.count_body`):
at each level `1 ≤ ℓ` with `5 ≤ n`, `J ≤ n`, and `1 ≤ M`, the noise-adjustment and probe-set
estimates total at most `2 n² (2 M^(11(k - 1) + 9)) + 5 n⁵`. -/
theorem perLevel_estimates_le {M n k ℓ J : ℕ} (h1 : 1 ≤ ℓ) (hn : 5 ≤ n) (hJ : J ≤ n)
    (hM : 1 ≤ M) :
    (2 * M ^ (11 * (k - ℓ) + 9) + 1) * (n ^ 2 + 6) + ((2 * J * (n * n) ^ 2 + 1) * 2 + 2) ≤
      2 * n ^ 2 * (2 * M ^ (11 * (k - 1) + 9)) + 5 * n ^ 5 := by
  have hpow : M ^ (11 * (k - ℓ) + 9) ≤ M ^ (11 * (k - 1) + 9) :=
    Nat.pow_le_pow_right hM (by omega)
  have hpos : 1 ≤ M ^ (11 * (k - 1) + 9) := Nat.one_le_pow _ _ hM
  have hn2 : 5 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
  have hpart1 : (2 * M ^ (11 * (k - ℓ) + 9) + 1) * (n ^ 2 + 6) ≤
      2 * n ^ 2 * (2 * M ^ (11 * (k - 1) + 9)) := by
    have hle : (2 * M ^ (11 * (k - ℓ) + 9) + 1) * (n ^ 2 + 6) ≤
        (2 * M ^ (11 * (k - 1) + 9) + 1) * (n ^ 2 + 6) := by gcongr
    nlinarith
  have hpart2 : (2 * J * (n * n) ^ 2 + 1) * 2 + 2 ≤ 5 * n ^ 5 := by
    have hJn : 2 * J * (n * n) ^ 2 ≤ 2 * n * (n * n) ^ 2 := by gcongr
    have hn5 : 5 ^ 5 ≤ n ^ 5 := Nat.pow_le_pow_left hn 5
    have heq : 2 * n * (n * n) ^ 2 = 2 * n ^ 5 := by ring
    omega
  omega

/-- Total estimate-count bound across all `k` levels (Paper 4, Theorem 6.3, p. 25,
`Par.Fine.count_le`): `2 * k * perLevel ≤ M^(22 k)` whenever `1 ≤ k`, `2 ≤ M`, `n ≤ M`, `k ≤ M`. -/
theorem total_estimates_le {M n k : ℕ} (hk : 1 ≤ k) (hM : 2 ≤ M) (hn : n ≤ M) (hkM : k ≤ M) :
    2 * k * (2 * n ^ 2 * (2 * M ^ (11 * (k - 1) + 9)) + 5 * n ^ 5) ≤ M ^ (22 * k) := by
  have h1 : 2 * n ^ 2 * (2 * M ^ (11 * (k - 1) + 9)) ≤ 4 * M ^ (11 * k) := by
    have hn2 : n ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hn 2
    have hexp : 2 + (11 * (k - 1) + 9) = 11 * k := by omega
    calc 2 * n ^ 2 * (2 * M ^ (11 * (k - 1) + 9))
        = 4 * (n ^ 2 * M ^ (11 * (k - 1) + 9)) := by ring
      _ ≤ 4 * (M ^ 2 * M ^ (11 * (k - 1) + 9)) := by gcongr
      _ = 4 * M ^ (11 * k) := by rw [← pow_add, hexp]
  have h2 : 5 * n ^ 5 ≤ 5 * M ^ (11 * k) := by
    have hn5 : n ^ 5 ≤ M ^ 5 := Nat.pow_le_pow_left hn 5
    have h5k : M ^ 5 ≤ M ^ (11 * k) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h18 : 18 ≤ M ^ (11 * k - 1) := by
    have h10 : 2 ^ 10 ≤ M ^ (11 * k - 1) :=
      (Nat.pow_le_pow_left hM 10).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have hexp2 : 11 * k - 1 + (1 + 11 * k) = 22 * k := by omega
  calc 2 * k * (2 * n ^ 2 * (2 * M ^ (11 * (k - 1) + 9)) + 5 * n ^ 5)
      ≤ 2 * M * (4 * M ^ (11 * k) + 5 * M ^ (11 * k)) := by gcongr
    _ = 18 * (M ^ 1 * M ^ (11 * k)) := by ring
    _ = 18 * M ^ (1 + 11 * k) := by rw [← pow_add]
    _ ≤ M ^ (11 * k - 1) * M ^ (1 + 11 * k) := Nat.mul_le_mul_right _ h18
    _ = M ^ (22 * k) := by rw [← pow_add, hexp2]

end ParameterBudget

/-! ### Estimate-gap transfer, NO-instance descent termination, and union bound -/

section EstimateTransfer

/-- Accurate-estimate gap transfer (Paper 4, Section 6.2, `estBoth_gap`, p. 25):
if `gHat` and `uHat` are `2 ε`-accurate for `g` and `u`, then
`||gHat - uHat| - |g - u|| ≤ 4 ε`. -/
theorem abs_abs_sub_sub_le_four_mul {gHat uHat g u ε : ℝ}
    (hg : |gHat - g| ≤ 2 * ε) (hu : |uHat - u| ≤ 2 * ε) :
    abs (|gHat - uHat| - |g - u|) ≤ 4 * ε := by
  have h1 := abs_abs_sub_abs_le_abs_sub (gHat - uHat) (g - u)
  have hrew : (gHat - uHat) - (g - u) = (gHat - g) - (uHat - u) := by ring
  rw [hrew] at h1
  linarith [abs_sub (gHat - g) (uHat - u)]

/-- YES-instance probe closeness from accurate estimates (Paper 4, Section 6.2, p. 25):
if estimates differ by `< 2 θ` and `4 ε ≤ θ`, then the true values differ by `< 3 θ`. -/
theorem abs_sub_lt_three_mul_of_est_lt {gHat uHat g u θ ε : ℝ}
    (hg : |gHat - g| ≤ 2 * ε) (hu : |uHat - u| ≤ 2 * ε)
    (hclose : |gHat - uHat| < 2 * θ) (hε : 4 * ε ≤ θ) :
    |g - u| < 3 * θ := by
  have hgap := (abs_le.mp (abs_abs_sub_sub_le_four_mul hg hu)).1
  linarith

/-- NO-instance advantage lower bound from a detected probe gap (Paper 4, Section 6.2, p. 26):
if accurate estimates differ by `≥ 2 θ` and `4 ε ≤ θ`, then the true values differ by `≥ θ`. -/
theorem le_abs_sub_of_two_mul_le_est {gHat uHat g u θ ε : ℝ}
    (hg : |gHat - g| ≤ 2 * ε) (hu : |uHat - u| ≤ 2 * ε)
    (hfar : 2 * θ ≤ |gHat - uHat|) (hε : 4 * ε ≤ θ) :
    θ ≤ |g - u| := by
  have hgap := (abs_le.mp (abs_abs_sub_sub_le_four_mul hg hu)).2
  linarith

/-- Run a level-indexed descent transition `step : ℕ → State → Option State` for `m` steps starting
from level `ℓ` and state `s`, returning `none` if any intermediate step terminates. -/
@[expose] def descentRun {State : Type*} (step : ℕ → State → Option State) :
    ℕ → ℕ → State → Option State
  | _, 0, s => some s
  | ℓ, m + 1, s => (step ℓ s).bind (descentRun step (ℓ - 1) m)

/-- NO-instance level-descent termination (Paper 4, Theorem 6.3(b), p. 26):
starting from level `ℓ ≥ 1` with advantage `≥ θ ℓ`, if every descent step from level `j ≥ 1`
preserves advantage `≥ θ (j - 1)` while at `j = 1` no descent step can fire (`step 1 s ≠ some s'`,
Lemma 4.7), then `descentRun` reaches a terminating state (`step (ℓ - m) t = none`) in `m < ℓ`
steps (hence Algorithm 6.2 reaches step 4 and outputs `no` in at most `ℓ` levels). -/
theorem no_instance_descent_terminates {State : Type*} (adv : State → ℝ) (θ : ℕ → ℝ)
    (step : ℕ → State → Option State)
    (hstep : ∀ j s s', 1 ≤ j → θ j ≤ adv s → step j s = some s' → θ (j - 1) ≤ adv s')
    (hbase : ∀ s s', θ 1 ≤ adv s → step 1 s ≠ some s') :
    ∀ ℓ s, 1 ≤ ℓ → θ ℓ ≤ adv s →
      ∃ m < ℓ, ∃ t, descentRun step ℓ m s = some t ∧ step (ℓ - m) t = none := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro _ h0
    omega
  | succ ℓ ih =>
    intro s _ hadv
    cases h : step (ℓ + 1) s with
    | none =>
      exact ⟨0, Nat.succ_pos ℓ, s, rfl, by simpa only [Nat.sub_zero] using h⟩
    | some s' =>
      cases ℓ with
      | zero => exact absurd h (hbase s s' hadv)
      | succ ℓ' =>
        have hadv' : θ (ℓ' + 1) ≤ adv s' := hstep (ℓ' + 2) s s' (by omega) hadv h
        obtain ⟨m, hm, t, hreach, hstop⟩ := ih s' (Nat.succ_pos ℓ') hadv'
        refine ⟨m + 1, Nat.succ_lt_succ hm, t, ?_, ?_⟩
        · simpa only [descentRun, h, Option.bind_some, Nat.add_sub_cancel] using hreach
        · simpa only [show ℓ' + 2 - (m + 1) = ℓ' + 1 - m by omega] using hstop

/-- Union bound over at most `N` inaccurate estimates (Paper 4, Theorem 6.3, p. 25,
`Par.Ok.total_le`): if `N` error events each have probability `≤ ε²` and `N * ε² ≤ 1 / 10`,
their sum is at most `1 / 10`. -/
theorem union_bound_estimates_le_tenth {N : ℕ} {p : ℕ → ℝ≥0∞} {ε : ℝ}
    (hp : ∀ i < N, p i ≤ ENNReal.ofReal (ε ^ 2)) (hbound : (N : ℝ) * ε ^ 2 ≤ 1 / 10) :
    ∑ i ∈ Finset.range N, p i ≤ ENNReal.ofReal (1 / 10) := by
  calc ∑ i ∈ Finset.range N, p i
      ≤ ∑ _i ∈ Finset.range N, ENNReal.ofReal (ε ^ 2) :=
        Finset.sum_le_sum fun i hi => hp i (Finset.mem_range.mp hi)
    _ = N * ENNReal.ofReal (ε ^ 2) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ENNReal.ofReal ((N : ℝ) * ε ^ 2) := by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    _ ≤ ENNReal.ofReal (1 / 10) := ENNReal.ofReal_le_ofReal hbound

end EstimateTransfer

/-! ### Concrete non-vacuity witnesses -/

-- Witness 1: `probeSet` on `Fin 2 × Fin 2` with `J = 2`.
private example :
    (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ probeSet (ι := Fin 2) (κ := Fin 2) 2 ∧
    (probeSet (ι := Fin 2) (κ := Fin 2) 2).card ≤ 65 ∧
    ((((1 : ℕ) : ℝ) / (2 * (2 : ℕ))) • unitMat ((0 : Fin 2), (0 : Fin 2)) (0, 1)) ∈
      probeSet (ι := Fin 2) (κ := Fin 2) 2 := by
  refine ⟨zero_mem_probeSet 2, ?_, pos_smul_unitMat_mem_probeSet (by decide) (by decide)⟩
  exact (card_probeSet_le (ι := Fin 2) (κ := Fin 2) 2).trans_eq (by decide)

-- Witness 2: Section 6.2 parameter budget at `M = 64, n = 64, k = 1, ℓ = 1, J = 64`.
private example :
    fineThreshold 64 1 1 = 1 / 2 ∧
    (64 : ℝ) ^ 3 * (64 : ℝ) ^ (-(22 * 1 : ℤ)) + fineThreshold 64 1 1 / 64 ^ 6 <
      3 / 4 * (fineThreshold 64 1 1 / 64 ^ 5) ∧
    2 * 1 * (2 * 64 ^ 2 * (2 * 64 ^ (11 * (1 - 1) + 9)) + 5 * 64 ^ 5) ≤ 64 ^ (22 * 1) :=
  ⟨fineThreshold_top 64 1,
    fine_yes_margin_lt (by norm_num) le_rfl,
    total_estimates_le le_rfl (by omega) le_rfl (by omega)⟩

-- Witness 3: Theorem 6.3(a) probe separation on `Matrix (Fin 1) (Fin 1) ℝ` with `aG = 0` and
-- `aU x = (xᵀ * x).trace`.
private example :
    ∃ x ∈ probeSet (ι := Fin 1) (κ := Fin 1) 1,
      (1 / 100 : ℝ) < |(0 : ℝ) - (xᵀ * x).trace| := by
  let aG : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun _ => 0
  let aU : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun x => (xᵀ * x).trace
  have hB0 : ∀ Δ : Matrix (Fin 1) (Fin 1) ℝ, Δ.PosSemidef →
      |Δ.trace - (0 : Matrix (Fin 1) (Fin 1) ℝ).trace -
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) * Δ).trace| ≤ 0 * Δ.trace ^ 2 := fun Δ _ => by simp
  have hfunU (u : Matrix (Fin 1) (Fin 1) ℝ) :
      (fun t : ℝ => aU (t • u)) = fun t => t ^ 2 * (uᵀ * u).trace := by
    funext t
    simp only [aU, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq,
      Matrix.trace_smul, smul_eq_mul]
  have hderivDiff (u : Matrix (Fin 1) (Fin 1) ℝ) :
      1 / 2 * iteratedDeriv 2 (fun t : ℝ => (aG - aU) (t • u)) 0 = -(uᵀ * u).trace := by
    have h41 := half_second_deriv_eq_trace_of_firstOrderExpansion (B := Matrix.trace)
      (Θ := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (C := 0) (κ_val := 1) (a := aU) zero_le_one hB0
      (fun x => by simp only [aU, one_smul])
      ((contDiff_id.pow 2).mul contDiff_const |> (hfunU u ▸ ·))
    rw [show (fun t : ℝ => (aG - aU) (t • u)) = fun t => -aU (t • u) from
      funext fun t => by simp only [Pi.sub_apply, aG, zero_sub], iteratedDeriv_fun_neg, mul_neg]
    simpa only [one_mul, Matrix.one_mul] using congrArg Neg.neg h41
  let E : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := -(1 : Matrix _ _ _)
  have hquad (u : Matrix (Fin 1) (Fin 1) ℝ) :
      1 / 2 * iteratedDeriv 2 (fun t : ℝ => (aG - aU) (t • u)) 0 =
        Function.uncurry u ⬝ᵥ E *ᵥ Function.uncurry u := by
    rw [hderivDiff u, trace_transpose_mul_eq_sum_sq]
    simp [E, dotProduct, Matrix.mulVec, Matrix.one_apply, sq]
  refine exists_probeSet_gap_of_definite_and_flat
    (B := Matrix.trace) (Θ := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (C_B := 0) (κ_val := 1) (τ := 1)
    (ε := 0) (δ := 1 / 100) (ηG := 0) (ηDiff := 0) (aG := aG) (aU := aU) (E := E) (J := 1)
    (v := (1 : Matrix (Fin 1) (Fin 1) ℝ)) zero_le_one hB0
    (Or.inl (by simp only [one_smul, le_rfl])) (fun x => by simp only [aU, one_smul])
    (by simp [E, Matrix.IsSymm]) hquad (by simp) contDiff_const
    ((contDiff_id.pow 2).mul contDiff_const |> (hfunU 1 ▸ ·)) (fun _ => by simp [aG])
    (fun b hb _ => by
      rw [show (fun t : ℝ => aG (t • (1 : Matrix (Fin 1) (Fin 1) ℝ))) = 0 from rfl,
        iteratedDeriv_const_zero]
      simp only [mul_zero, abs_zero]
      positivity)
    (fun p q _ b _ hb => by
      have h1 := hb 1 (by decide)
      obtain rfl : p = (0, 0) := Subsingleton.elim _ _
      obtain rfl : q = (0, 0) := Subsingleton.elim _ _
      rw [hderivDiff]
      simp only [aG, aU, Pi.sub_apply, unitMat, ↓reduceIte, zero_sub, abs_neg, Matrix.trace,
        Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.single_apply,
        smul_eq_mul, and_self, Nat.cast_one] at h1 ⊢
      norm_num at h1 ⊢
      linarith)
    (by
      simp only [Fintype.card_fin, Nat.cast_one]
      norm_num)

end ProbabilityTheory.FineExploration
