/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratically penalized Lovász-theta invariant and Frank–Wolfe approximation

This module provides the analytic and invariant-level foundation toward É. Tardos's exponential
monotone-vs-`P` circuit separation [Tardos1988, pp. 141–142]. It defines an ellipsoid-free,
pure-integer-approximable monotone graph invariant `penalizedTheta` sandwiched between the clique
number `ω(G)` and `χ(G) + 1/16`, together with a deterministic matrix-power linear maximization
oracle, diagonal-dominance integer PSD rounding, and triangular-weighted Frank–Wolfe convergence
[FrankWolfe1956]. It does not formalize the polynomial-time Turing-machine implementation or the
monotone circuit lower-bound bridge to Tardos's separation, which live in subsequent modules.

Rather than running Grötschel–Lovász–Schrijver's ellipsoid method
[GrotschelLovaszSchrijver1988, Section 9.3] on exact Lovász `ϑ(Ḡ)`
[Lovasz1979Shannon, Section III], we maximize the concave quadratic penalty objective

`penalizedObj G X = ∑ i j, X i j - (4 n^4) * ∑_{i ≠ j, ¬G.Adj i j} (X i j)^2`

over the real spectraplex `IsSpectraplex X` (`X.PosSemidef ∧ X.trace = 1`).

1. **Clique–coloring sandwich and monotonicity:**
   * `clique_le_penalizedTheta`: every `k`-clique `S` gives `(1/k) • 1_S 1_Sᵀ` with zero penalty,
     so `k ≤ penalizedTheta G`.
   * `penalizedTheta_le_colorable`: for every proper `r`-coloring, the elementary
     positive-semidefinite identity `r ∑_a u_aᵀ X u_a - 1ᵀ X 1 ≥ 0` and completing the square on
     same-color off-diagonal pairs yield `penalizedTheta G ≤ r + 1/16`.
   * `penalizedTheta_mono`: adding edges only removes penalty terms, so
     `G ≤ H → penalizedTheta G ≤ penalizedTheta H`.
2. **Exact-power linear maximization oracle (`lmo_power_spec`):** for symmetric `A` with
   `‖A‖_F ≤ M` and `A.trace = n`, shifting `B = A + M • 1` and taking the normalized `2 ^ r`-th
   matrix power `Y = B^(2^r) / Tr(B^(2^r))` gives `IsSpectraplex Y` and
   `⟨A, Z⟩ - ⟨A, Y⟩ ≤ 2 n M / (2^r + 1)` for every `Z` in the spectraplex, proved via
   `Matrix.IsHermitian.spectral_theorem` and the elementary telescoping bound
   `(2^r + 1) x^(2^r) (1 - x) ≤ 1 - x^(2^r + 1) ≤ 1`.
3. **Diagonal-dominance integer PSD rounding (`roundIntMatrix_spec`):** flooring each entry of
   `D • P / Tr(P)` (`D = 384 n^9`), adding `n` to every diagonal entry, and adding the nonnegative
   slack `s = (D + n^2) - Tr(Q) < n` to `(0, 0)` yields a diagonally dominant error `Δ ≽ 0`, so
   `Q' / (D + n^2)` stays strictly inside the spectraplex with entrywise error `≤ 4 n^2 / D`.
4. **Triangular-weighted Frank–Wolfe convergence (`frankWolfe_gap_lt`):** using step size
   `γ_{t+1} = (t + 2) / triWeight (t + 1) = 2 / (t + 3)` and `T = 512 n^6` iterations with
   `δ ≤ 1 / (4 n^2)` LMO error gives `penalizedTheta G - penalizedObj G X_T < 1 / (2 n^2)`.

## Main definitions

* `Cslib.Circuits.Monotone.Tardos.penaltyCoeff`,
  `Cslib.Circuits.Monotone.Tardos.shiftCoeff`,
  `Cslib.Circuits.Monotone.Tardos.powerSteps`,
  `Cslib.Circuits.Monotone.Tardos.roundScale`,
  `Cslib.Circuits.Monotone.Tardos.roundDenom`,
  `Cslib.Circuits.Monotone.Tardos.fwSteps`,
  `Cslib.Circuits.Monotone.Tardos.triWeight`: explicit polynomial parameter schedule.
* `Cslib.Circuits.Monotone.Tardos.IsSpectraplex`,
  `Cslib.Circuits.Monotone.Tardos.matInner`,
  `Cslib.Circuits.Monotone.Tardos.frobSq`,
  `Cslib.Circuits.Monotone.Tardos.penalizedObj`,
  `Cslib.Circuits.Monotone.Tardos.penalizedGrad`,
  `Cslib.Circuits.Monotone.Tardos.penalizedTheta`: the spectraplex and penalized Lovász-theta
  invariant.
* `Cslib.Circuits.Monotone.Tardos.roundBaseInt`,
  `Cslib.Circuits.Monotone.Tardos.roundIntMatrix`: diagonal-dominance integer PSD rounding.

## Main results

* `Cslib.Circuits.Monotone.Tardos.clique_le_penalizedTheta`,
  `Cslib.Circuits.Monotone.Tardos.penalizedTheta_le_colorable`,
  `Cslib.Circuits.Monotone.Tardos.penalizedTheta_mono`: clique–coloring sandwich and monotonicity.
* `Cslib.Circuits.Monotone.Tardos.lmo_power_spec`: deterministic matrix-power LMO bound.
* `Cslib.Circuits.Monotone.Tardos.roundIntMatrix_spec`: exact spectraplex preservation and error
  bound for integer rounding.
* `Cslib.Circuits.Monotone.Tardos.rounded_power_lmo_gap`: combined integer power-LMO and rounding
  gap bound (`≤ 1 / (4 n^2)`).
* `Cslib.Circuits.Monotone.Tardos.frankWolfe_gap_lt`: `< 1 / (2 n^2)` Frank–Wolfe suboptimality
  after `fwSteps n` iterations.

## References

* [M. Frank, P. Wolfe, *An Algorithm for Quadratic Programming*, Naval Research Logistics
  Quarterly 3(1–2), 1956, pp. 95–110][FrankWolfe1956]
* [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*,
  Section 9.3][GrotschelLovaszSchrijver1988]
* [L. Lovász, *On the Shannon Capacity of a Graph*, Section III][Lovasz1979Shannon]
* [É. Tardos, *The Gap Between Monotone and Non-Monotone Circuit Complexity is Exponential*,
  Combinatorica 8(1), 1988, pp. 141–142][Tardos1988]
-/

public section

namespace Cslib.Circuits.Monotone.Tardos

open Matrix Finset

/-! ### Explicit polynomial parameter schedule -/

/-- Quadratic non-edge penalty coefficient `λ = 4 * n ^ 4`. -/
@[expose] def penaltyCoeff (n : ℕ) : ℕ := 4 * n ^ 4

/-- Frobenius-norm shift `M = 12 * n ^ 4` making `G + M • 1` positive semidefinite. -/
@[expose] def shiftCoeff (n : ℕ) : ℕ := 12 * n ^ 4

/-- Number of matrix squarings `r = ⌈log₂ (192 * n ^ 7)⌉` for the power-method LMO. -/
@[expose] def powerSteps (n : ℕ) : ℕ := Nat.clog 2 (192 * n ^ 7)

/-- Pre-shift integer rounding grid `D = 384 * n ^ 9`. -/
@[expose] def roundScale (n : ℕ) : ℕ := 384 * n ^ 9

/-- Exact fixed denominator `D' = D + n ^ 2 = 384 * n ^ 9 + n ^ 2` of rounded PSD matrices. -/
@[expose] def roundDenom (n : ℕ) : ℕ := roundScale n + n ^ 2

/-- Number of Frank–Wolfe iterations `T = 512 * n ^ 6`. -/
@[expose] def fwSteps (n : ℕ) : ℕ := 512 * n ^ 6

/-- Triangular cumulative weight `S_t = (t + 1) * (t + 2) / 2` for Frank–Wolfe iterates. -/
@[expose] def triWeight (t : ℕ) : ℕ := (t + 1) * (t + 2) / 2

theorem triWeight_succ (t : ℕ) : triWeight (t + 1) = triWeight t + (t + 2) := by
  unfold triWeight
  obtain ⟨q, hq⟩ := (Nat.even_mul_succ_self (t + 1)).two_dvd
  have h1 : (t + 1 + 1) * (t + 1 + 2) = 2 * (q + (t + 2)) := by linarith
  rw [hq, h1]
  omega

theorem triWeight_pos (t : ℕ) : 0 < triWeight t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [triWeight_succ]
    omega

private theorem two_mul_triWeight (t : ℕ) : 2 * triWeight t = (t + 1) * (t + 2) := by
  unfold triWeight
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self (t + 1)).two_dvd

private theorem le_two_pow_powerSteps (n : ℕ) : 192 * n ^ 7 ≤ 2 ^ powerSteps n :=
  Nat.le_pow_clog (by decide : 1 < 2) (192 * n ^ 7)

private theorem roundScale_pos {n : ℕ} (hn : 1 ≤ n) : 0 < roundScale n := by
  unfold roundScale
  positivity

theorem roundDenom_pos {n : ℕ} (hn : 1 ≤ n) : 0 < roundDenom n := by
  unfold roundDenom roundScale
  positivity

/-! ### Spectraplex, inner product, and penalized Lovász objective -/

/-- The real spectraplex: symmetric positive semidefinite matrices of trace `1`. -/
@[expose] def IsSpectraplex {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ X.trace = 1

/-- Frobenius inner product `⟨A, B⟩ = ∑ i j, A i j * B i j`. -/
@[expose] def matInner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j

/-- Squared Frobenius norm `‖A‖_F^2 = ∑ i j, (A i j)^2`. -/
@[expose] def frobSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  matInner A A

/-- Decidable Boolean indicator of a non-edge pair `(i, j)` with `i ≠ j` and `¬G.Adj i j`. -/
private noncomputable def isNonEdge {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : Bool :=
  @decide (i ≠ j ∧ ¬ G.Adj i j) (Classical.propDecidable _)

private theorem isNonEdge_eq_true_iff {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    isNonEdge G i j = true ↔ i ≠ j ∧ ¬ G.Adj i j := by
  simp [isNonEdge]

/-- Quadratic penalty term `Q_G(H) = λ * ∑_{i ≠ j, ¬G.Adj i j} (H i j)^2`. -/
private noncomputable def penaltyQuad {n : ℕ} (G : SimpleGraph (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (penaltyCoeff n : ℝ) *
    ∑ i : Fin n, ∑ j : Fin n, if isNonEdge G i j then H i j ^ 2 else 0

/-- Penalized Lovász-theta objective `F_G(X) = ∑ i j, X i j - Q_G(X)`. -/
noncomputable def penalizedObj {n : ℕ} (G : SimpleGraph (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, X i j) - penaltyQuad G X

/-- Exact gradient matrix `∇F_G(X)` of `penalizedObj G` at `X`. -/
noncomputable def penalizedGrad {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if isNonEdge G i j then 1 - 2 * (penaltyCoeff n : ℝ) * X i j else 1

/-- Monotone graph invariant `Φ(G) = sup { penalizedObj G X | IsSpectraplex X }`. -/
noncomputable def penalizedTheta {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup (penalizedObj G '' {X | IsSpectraplex X})

/-- Diagonal entries of `penalizedGrad G X` are `1`. -/
theorem penalizedGrad_apply_diag {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    penalizedGrad G X i i = 1 := by
  have h : isNonEdge G i i = false := by
    rw [Bool.eq_false_iff, ne_eq, isNonEdge_eq_true_iff]
    rintro ⟨hne, _⟩
    exact hne rfl
  simp [penalizedGrad, h]

/-- Edge entries of `penalizedGrad G X` are `1`. -/
theorem penalizedGrad_apply_adj {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hadj : G.Adj i j) :
    penalizedGrad G X i j = 1 := by
  have h : isNonEdge G i j = false := by
    rw [Bool.eq_false_iff, ne_eq, isNonEdge_eq_true_iff]
    rintro ⟨_, hnot⟩
    exact hnot hadj
  simp [penalizedGrad, h]

/-- Off-diagonal non-edge entries of `penalizedGrad G X` are `1 - 2 * penaltyCoeff n * X i j`. -/
theorem penalizedGrad_apply_nonEdge {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hne : i ≠ j) (hnot : ¬ G.Adj i j) :
    penalizedGrad G X i j = 1 - 2 * (penaltyCoeff n : ℝ) * X i j := by
  have h : isNonEdge G i j = true := (isNonEdge_eq_true_iff G i j).2 ⟨hne, hnot⟩
  simp [penalizedGrad, h]

/-- Explicit formula for `penalizedObj G X` when `G.Adj` is decidable. -/
theorem penalizedObj_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Matrix (Fin n) (Fin n) ℝ) :
    penalizedObj G X =
      (∑ i : Fin n, ∑ j : Fin n, X i j) -
        (penaltyCoeff n : ℝ) *
          ∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ ¬ G.Adj i j then X i j ^ 2 else 0 := by
  unfold penalizedObj penaltyQuad
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i ≠ j ∧ ¬ G.Adj i j
  · have hb : isNonEdge G i j = true := (isNonEdge_eq_true_iff G i j).2 h
    simp [h, hb]
  · have hb : isNonEdge G i j = false := by
      rw [Bool.eq_false_iff, ne_eq, isNonEdge_eq_true_iff]
      exact h
    simp [h, hb]

/-! ### Elementary spectraplex and Frobenius bounds -/

private theorem matInner_eq_trace_transpose_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matInner A B = (Aᵀ * B).trace := by
  simp only [matInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private theorem matInner_eq_trace_mul_of_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (B : Matrix (Fin n) (Fin n) ℝ) :
    matInner A B = (A * B).trace := by
  have hT : Aᵀ = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA.eq
  rw [matInner_eq_trace_transpose_mul, hT]

private theorem matInner_sub_right {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    matInner A (B - C) = matInner A B - matInner A C := by
  simp only [matInner, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem matInner_smul_right {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    matInner A (c • B) = c * matInner A B := by
  simp only [matInner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem frobSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobSq A := by
  unfold frobSq matInner
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

private theorem matInner_sq_le_frobSq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (matInner A B) ^ 2 ≤ frobSq A * frobSq B := by
  unfold frobSq matInner
  have h1 : (∑ i : Fin n, ∑ j : Fin n, A i j * B i j) =
      ∑ p : Fin n × Fin n, A p.1 p.2 * B p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : Fin n × Fin n => A p.1 p.2 * B p.1 p.2)).symm
  have hsq (M : Matrix (Fin n) (Fin n) ℝ) :
      (∑ i : Fin n, ∑ j : Fin n, M i j * M i j) = ∑ p : Fin n × Fin n, (M p.1 p.2) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (sq _).symm
  rw [h1, hsq A, hsq B]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin n × Fin n => A p.1 p.2) (fun p : Fin n × Fin n => B p.1 p.2)

private theorem abs_matInner_le_of_sq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : frobSq A ≤ a ^ 2) (hB : frobSq B ≤ b ^ 2) :
    |matInner A B| ≤ a * b := by
  have hsq : |matInner A B| ^ 2 ≤ (a * b) ^ 2 := by
    rw [sq_abs, mul_pow]
    exact (matInner_sq_le_frobSq A B).trans
      (mul_le_mul hA hB (frobSq_nonneg B) (sq_nonneg a))
  nlinarith [abs_nonneg (matInner A B), mul_nonneg ha hb]

/-- For every real PSD matrix `X`, each `2 × 2` principal minor is nonnegative:
`(X i j)^2 ≤ X i i * X j j`. -/
private theorem posSemidef_entry_sq_le {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (i j : Fin n) : X i j ^ 2 ≤ X i i * X j j := by
  by_cases hij : i = j
  · subst hij
    rw [sq]
  · have hsym : X j i = X i j := by
      have := congrFun (congrFun hX.1 i) j
      simpa [Matrix.conjTranspose_apply] using this
    have hquad : ∀ a b : ℝ, 0 ≤ a ^ 2 * X i i + 2 * a * b * X i j + b ^ 2 * X j j := by
      intro a b
      let v : Fin n → ℝ := fun k => (if k = i then a else 0) + (if k = j then b else 0)
      have hv := hX.dotProduct_mulVec_nonneg v
      have hcalc : star v ⬝ᵥ X *ᵥ v = a ^ 2 * X i i + 2 * a * b * X i j + b ^ 2 * X j j := by
        simp only [star_trivial, dotProduct, mulVec, v, Finset.sum_add_distrib, add_mul, mul_add,
          ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsym]
        ring
      linarith
    have hii : 0 ≤ X i i := hX.diag_nonneg
    have hjj : 0 ≤ X j j := hX.diag_nonneg
    rcases eq_or_lt_of_le hii with h0 | hpos
    · have h0' : X i i = 0 := h0.symm
      by_contra hlt
      push Not at hlt
      have hne : X i j ≠ 0 := by
        intro hzero
        rw [hzero, h0', zero_pow (by norm_num), zero_mul] at hlt
        exact lt_irrefl 0 hlt
      have h1 := hquad (-(X j j + 1) / (2 * X i j)) 1
      rw [h0', mul_zero, zero_add, one_pow, one_mul] at h1
      have hcancel : 2 * (-(X j j + 1) / (2 * X i j)) * 1 * X i j = -(X j j + 1) := by
        field_simp [hne]
      linarith
    · have h1 := hquad (-X i j) (X i i)
      nlinarith

/-- Every matrix in the spectraplex has `‖X‖_F^2 ≤ 1`. -/
private theorem isSpectraplex_frobSq_le_one {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsSpectraplex X) : frobSq X ≤ 1 := by
  unfold frobSq matInner
  calc ∑ i : Fin n, ∑ j : Fin n, X i j * X i j
      = ∑ i : Fin n, ∑ j : Fin n, X i j ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (sq _).symm
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, X i i * X j j :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => posSemidef_entry_sq_le hX.1 i j
    _ = (∑ i : Fin n, X i i) * (∑ j : Fin n, X j j) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = X.trace * X.trace := rfl
    _ = 1 := by rw [hX.2, mul_one]

/-- Every entry of a spectraplex matrix has absolute value at most `1`. -/
private theorem isSpectraplex_abs_entry_le_one {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsSpectraplex X) (i j : Fin n) : |X i j| ≤ 1 := by
  have hsq : X i j ^ 2 ≤ 1 := by
    have hterm : X i j ^ 2 ≤ ∑ a : Fin n, ∑ b : Fin n, X a b * X a b := by
      have hi : X i j ^ 2 ≤ ∑ b : Fin n, X i b * X i b := by
        simpa [sq] using Finset.single_le_sum (f := fun b => X i b * X i b)
          (fun b _ => mul_self_nonneg (X i b)) (Finset.mem_univ j)
      exact hi.trans (Finset.single_le_sum (f := fun a => ∑ b : Fin n, X a b * X a b)
        (fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg (X a b)) (Finset.mem_univ i))
    exact hterm.trans (isSpectraplex_frobSq_le_one hX)
  nlinarith [sq_abs (X i j), abs_nonneg (X i j)]

/-- The scaled identity `(1 / n) • 1` belongs to the spectraplex whenever `n ≥ 1`. -/
theorem isSpectraplex_inv_smul_one {n : ℕ} (hn : 1 ≤ n) :
    IsSpectraplex ((1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨Matrix.PosSemidef.smul Matrix.PosSemidef.one (by positivity), ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  field_simp [hn'.ne']

/-- The spectraplex is convex. -/
theorem isSpectraplex_convex_comb {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    (hX : IsSpectraplex X) (hY : IsSpectraplex Y) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsSpectraplex ((1 - γ) • X + γ • Y) := by
  refine ⟨(hX.1.smul (by linarith)).add (hY.1.smul hγ0), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hX.2, hY.2, smul_eq_mul, smul_eq_mul]
  ring

private theorem penalizedObj_inv_smul_one {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    penalizedObj G ((1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
  unfold penalizedObj penaltyQuad
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : ∑ i : Fin n, ∑ j : Fin n,
      ((1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j = 1 := by
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn'.ne']
  have hpen : ∑ i : Fin n, ∑ j : Fin n,
      (if isNonEdge G i j then
        (((1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hij
    · have hne : i ≠ j := ((isNonEdge_eq_true_iff G i j).1 hij).1
      simp [Matrix.smul_apply, hne]
    · rfl
  rw [hsum, hpen, mul_zero, sub_zero]

private theorem penalizedTheta_zero (G : SimpleGraph (Fin 0)) : penalizedTheta G = 0 := by
  unfold penalizedTheta
  have hempty : penalizedObj G '' {X | IsSpectraplex X} = ∅ := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro X hX _
    have htr := hX.2
    simp [Matrix.trace] at htr
  rw [hempty, Real.sSup_empty]

/-! ### Clique–coloring sandwich and monotonicity for `penalizedTheta` -/

/-- Elementary PSD Cauchy–Schwarz over a partition of vectors `u : Fin r → Fin n → ℝ`:
`(∑ a, u a)ᵀ X (∑ a, u a) ≤ r * ∑ a, (u a)ᵀ X (u a)`. -/
private theorem sum_dotProduct_mulVec_le {n r : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (u : Fin r → Fin n → ℝ) :
    (∑ a : Fin r, u a) ⬝ᵥ X *ᵥ (∑ a : Fin r, u a) ≤
      (r : ℝ) * ∑ a : Fin r, u a ⬝ᵥ X *ᵥ u a := by
  have hdiff : 0 ≤ ∑ a : Fin r, ∑ b : Fin r, (u a - u b) ⬝ᵥ X *ᵥ (u a - u b) := by
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    simpa [star_trivial] using hX.dotProduct_mulVec_nonneg (u a - u b)
  have hexpand : ∑ a : Fin r, ∑ b : Fin r, (u a - u b) ⬝ᵥ X *ᵥ (u a - u b) =
      2 * ((r : ℝ) * ∑ a : Fin r, u a ⬝ᵥ X *ᵥ u a -
        (∑ a : Fin r, u a) ⬝ᵥ X *ᵥ (∑ a : Fin r, u a)) := by
    have hterm (a b : Fin r) : (u a - u b) ⬝ᵥ X *ᵥ (u a - u b) =
        u a ⬝ᵥ X *ᵥ u a - u a ⬝ᵥ X *ᵥ u b - u b ⬝ᵥ X *ᵥ u a + u b ⬝ᵥ X *ᵥ u b := by
      simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
      ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hsum1 : ∑ a : Fin r, ∑ b : Fin r, u a ⬝ᵥ X *ᵥ u b =
        (∑ a : Fin r, u a) ⬝ᵥ X *ᵥ (∑ b : Fin r, u b) := by
      simp only [Matrix.mulVec_sum, dotProduct_sum, sum_dotProduct]
      rw [Finset.sum_comm]
    have hsum2 : ∑ a : Fin r, ∑ b : Fin r, u b ⬝ᵥ X *ᵥ u a =
        (∑ b : Fin r, u b) ⬝ᵥ X *ᵥ (∑ a : Fin r, u a) := by
      simp only [Matrix.mulVec_sum, dotProduct_sum, sum_dotProduct]
    rw [hsum1, hsum2]
    ring
  linarith

private theorem sum_color_indicators_quad {n r : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → Fin r) :
    (∑ a : Fin r, (fun i => if c i = a then (1 : ℝ) else 0) ⬝ᵥ
        X *ᵥ (fun i => if c i = a then (1 : ℝ) else 0)) =
      X.trace + ∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ c i = c j then X i j else 0 := by
  have hclass : (∑ a : Fin r, (fun i => if c i = a then (1 : ℝ) else 0) ⬝ᵥ
        X *ᵥ (fun i => if c i = a then (1 : ℝ) else 0)) =
      ∑ i : Fin n, ∑ j : Fin n, if c i = c j then X i j else 0 := by
    have hexp (a : Fin r) : (fun i => if c i = a then (1 : ℝ) else 0) ⬝ᵥ
        X *ᵥ (fun i => if c i = a then (1 : ℝ) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, (if c i = a then (1 : ℝ) else 0) *
          (X i j * if c j = a then 1 else 0) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0 : ∀ a : Fin r,
        (if c i = a then (1 : ℝ) else 0) * (X i j * if c j = a then 1 else 0) =
          if a = c i then (if c i = c j then X i j else 0) else 0 := by
      intro a
      by_cases h1 : a = c i
      · subst h1
        by_cases h2 : c i = c j
        · simp [h2]
        · simp [h2, Ne.symm h2]
      · simp [h1, Ne.symm h1]
    simp_rw [h0]
    simp
  rw [hclass, Matrix.trace, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ
      (fun j => if i ≠ j ∧ c i = c j then X i j else 0) (Finset.mem_univ i)]
  simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  simp [hne]

private theorem penalizedObj_colorable_entry_le {n r : ℕ} (hn : 0 < n)
    {G : SimpleGraph (Fin n)} (c : G.Coloring (Fin r)) (X : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    (r : ℝ) * (if i ≠ j ∧ c i = c j then X i j else 0) -
      (penaltyCoeff n : ℝ) * (if isNonEdge G i j then X i j ^ 2 else 0) ≤
    (r : ℝ) ^ 2 / (4 * (penaltyCoeff n : ℝ)) := by
  have hlam : (0 : ℝ) < penaltyCoeff n := by
    unfold penaltyCoeff
    positivity
  by_cases hsame : i ≠ j ∧ c i = c j
  · have hnotadj : ¬ G.Adj i j := fun hadj => c.valid hadj hsame.2
    have hne_b : isNonEdge G i j = true := (isNonEdge_eq_true_iff G i j).2 ⟨hsame.1, hnotadj⟩
    simp only [hsame.1, hsame.2, hne_b, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    have hsq : 0 ≤ (2 * (penaltyCoeff n : ℝ) * X i j - (r : ℝ)) ^ 2 := sq_nonneg _
    have hmul : 4 * (penaltyCoeff n : ℝ) *
        ((r : ℝ) * X i j - (penaltyCoeff n : ℝ) * X i j ^ 2) ≤ (r : ℝ) ^ 2 := by
      nlinarith
    exact (le_div_iff₀' (by positivity)).2 hmul
  · simp only [hsame, ↓reduceIte, mul_zero, zero_sub]
    have hpen : 0 ≤ (penaltyCoeff n : ℝ) * (if isNonEdge G i j then X i j ^ 2 else 0) := by
      split_ifs <;> positivity
    have hrhs : 0 ≤ (r : ℝ) ^ 2 / (4 * (penaltyCoeff n : ℝ)) := by positivity
    linarith

/-- Coloring upper bound on `penalizedObj`: if `G` is `r`-colorable with `r ≤ n`, then every
spectraplex matrix `X` has `penalizedObj G X ≤ r + 1 / 16`. -/
private theorem penalizedObj_le_colorable {n r : ℕ} {G : SimpleGraph (Fin n)}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsSpectraplex X)
    (hcol : G.Colorable r) (hrn : r ≤ n) :
    penalizedObj G X ≤ (r : ℝ) + 1 / 16 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have htr := hX.2
    simp [Matrix.trace] at htr
  obtain ⟨c⟩ := hcol
  let u : Fin r → Fin n → ℝ := fun a i => if c i = a then 1 else 0
  have hsum_u : ∑ a : Fin r, u a = fun _ => (1 : ℝ) := by
    funext i
    simp [u]
  have hpsd := sum_dotProduct_mulVec_le hX.1 u
  rw [hsum_u] at hpsd
  have hones : (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ X *ᵥ (fun _ : Fin n => (1 : ℝ)) =
      ∑ i : Fin n, ∑ j : Fin n, X i j := by
    simp [dotProduct, mulVec]
  rw [hones, sum_color_indicators_quad X c, hX.2, mul_add, mul_one] at hpsd
  have hsum_le :
      (r : ℝ) * (∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ c i = c j then X i j else 0) -
        penaltyQuad G X ≤
      (n : ℝ) ^ 2 * ((r : ℝ) ^ 2 / (4 * (penaltyCoeff n : ℝ))) := by
    unfold penaltyQuad
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc ∑ i : Fin n, ∑ j : Fin n,
            ((r : ℝ) * (if i ≠ j ∧ c i = c j then X i j else 0) -
              (penaltyCoeff n : ℝ) * (if isNonEdge G i j then X i j ^ 2 else 0))
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (r : ℝ) ^ 2 / (4 * (penaltyCoeff n : ℝ)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            penalizedObj_colorable_entry_le hn c X i j
      _ = (n : ℝ) ^ 2 * ((r : ℝ) ^ 2 / (4 * (penaltyCoeff n : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hfrac : (n : ℝ) ^ 2 * ((r : ℝ) ^ 2 / (4 * (penaltyCoeff n : ℝ))) ≤ 1 / 16 := by
    have hr2 : (r : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hrn 2
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlam : (penaltyCoeff n : ℝ) = 4 * (n : ℝ) ^ 4 := by
      unfold penaltyCoeff
      push_cast
      ring
    rw [hlam, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) ^ 2)]
  unfold penalizedObj
  linarith

/-- `penalizedObj G` is bounded above on the spectraplex (by `n + 1 / 16`). -/
private theorem penalizedObj_bddAbove {n : ℕ} (G : SimpleGraph (Fin n)) :
    BddAbove (penalizedObj G '' {X | IsSpectraplex X}) := by
  refine ⟨(n : ℝ) + 1 / 16, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  have hcol : G.Colorable n := ⟨SimpleGraph.Coloring.mk id fun h => h.ne⟩
  exact penalizedObj_le_colorable hX hcol le_rfl

/-- Every spectraplex matrix evaluates to at most `penalizedTheta G`. -/
theorem penalizedObj_le_penalizedTheta {n : ℕ} (G : SimpleGraph (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsSpectraplex X) :
    penalizedObj G X ≤ penalizedTheta G :=
  le_csSup (penalizedObj_bddAbove G) ⟨X, hX, rfl⟩

/-- Coloring upper bound on `penalizedTheta`: every `r`-colorable graph on `Fin n` satisfies
`penalizedTheta G ≤ r + 1 / 16`. -/
theorem penalizedTheta_le_colorable {n r : ℕ} {G : SimpleGraph (Fin n)}
    (hcol : G.Colorable r) :
    penalizedTheta G ≤ (r : ℝ) + 1 / 16 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [penalizedTheta_zero]
    positivity
  · by_cases hrn : r ≤ n
    · refine csSup_le ⟨_, _, isSpectraplex_inv_smul_one hn, rfl⟩ ?_
      rintro _ ⟨X, hX, rfl⟩
      exact penalizedObj_le_colorable hX hcol hrn
    · have hcol_n : G.Colorable n := ⟨SimpleGraph.Coloring.mk id fun h => h.ne⟩
      have hle : penalizedTheta G ≤ (n : ℝ) + 1 / 16 := by
        refine csSup_le ⟨_, _, isSpectraplex_inv_smul_one hn, rfl⟩ ?_
        rintro _ ⟨X, hX, rfl⟩
        exact penalizedObj_le_colorable hX hcol_n le_rfl
      exact hle.trans (add_le_add (Nat.cast_le.mpr (show n ≤ r by omega)) le_rfl)

/-- Clique lower bound on `penalizedTheta`: if `G` contains a `k`-clique, then
`k ≤ penalizedTheta G`. -/
theorem clique_le_penalizedTheta {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hcliq : ∃ s : Finset (Fin n), G.IsNClique k s) :
    (k : ℝ) ≤ penalizedTheta G := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, penalizedTheta_zero]
    · have h1 := penalizedObj_le_penalizedTheta G (isSpectraplex_inv_smul_one hn)
      rw [penalizedObj_inv_smul_one hn G] at h1
      rw [Nat.cast_zero]
      linarith
  · obtain ⟨s, hs⟩ := hcliq
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    let v : Fin n → ℝ := fun i => if i ∈ s then 1 else 0
    let X : Matrix (Fin n) (Fin n) ℝ := (1 / (k : ℝ)) • Matrix.vecMulVec v (star v)
    have hXspec : IsSpectraplex X := by
      refine ⟨(Matrix.posSemidef_vecMulVec_self_star v).smul (by positivity), ?_⟩
      have htr : X.trace = (1 / (k : ℝ)) * ∑ i : Fin n, (if i ∈ s then (1 : ℝ) else 0) := by
        rw [Matrix.trace_smul, smul_eq_mul]
        congr 1
        simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, star_trivial, v]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ s <;> simp [hi]
      rw [htr, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hs.card_eq]
      field_simp [hk'.ne']
    have hpen0 : penaltyQuad G X = 0 := by
      unfold penaltyQuad
      suffices h : ∑ i : Fin n, ∑ j : Fin n, (if isNonEdge G i j then X i j ^ 2 else 0) = 0 by
        rw [h, mul_zero]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · obtain ⟨hne, hnotadj⟩ := (isNonEdge_eq_true_iff G i j).1 hij
        have hzero : X i j = 0 := by
          simp only [X, Matrix.smul_apply, Matrix.vecMulVec_apply, star_trivial, smul_eq_mul, v]
          by_cases hi : i ∈ s
          · by_cases hj : j ∈ s
            · exact absurd (hs.isClique hi hj hne) hnotadj
            · simp [hi, hj]
          · simp [hi]
        rw [hzero, zero_pow (by norm_num)]
      · rfl
    have hsum : ∑ i : Fin n, ∑ j : Fin n, X i j = (k : ℝ) := by
      have h1 : ∑ i : Fin n, ∑ j : Fin n, X i j =
          (1 / (k : ℝ)) * (∑ i : Fin n, v i) * (∑ j : Fin n, v j) := by
        simp only [X, Matrix.smul_apply, Matrix.vecMulVec_apply, star_trivial, smul_eq_mul,
          ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
      have hv : ∑ i : Fin n, v i = (k : ℝ) := by
        simp [v, hs.card_eq]
      rw [h1, hv]
      field_simp [hk'.ne']
    have hobj : penalizedObj G X = (k : ℝ) := by
      unfold penalizedObj
      rw [hsum, hpen0, sub_zero]
    rw [← hobj]
    exact penalizedObj_le_penalizedTheta G hXspec

/-- Monotonicity of `penalizedTheta`: adding edges can only increase `penalizedTheta`. -/
theorem penalizedTheta_mono {n : ℕ} {G H : SimpleGraph (Fin n)} (hGH : G ≤ H) :
    penalizedTheta G ≤ penalizedTheta H := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [penalizedTheta_zero, penalizedTheta_zero]
  · refine csSup_le ⟨_, _, isSpectraplex_inv_smul_one hn, rfl⟩ ?_
    rintro _ ⟨X, hX, rfl⟩
    have hle : penalizedObj G X ≤ penalizedObj H X := by
      unfold penalizedObj penaltyQuad
      refine sub_le_sub_left ?_ _
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hH : isNonEdge H i j = true
      · obtain ⟨hne, hnotH⟩ := (isNonEdge_eq_true_iff H i j).1 hH
        have hG : isNonEdge G i j = true :=
          (isNonEdge_eq_true_iff G i j).2 ⟨hne, fun h => hnotH (hGH h)⟩
        simp [hH, hG]
      · have hHf : isNonEdge H i j = false := Bool.eq_false_iff.2 hH
        simp only [hHf, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> positivity
    exact hle.trans (penalizedObj_le_penalizedTheta H hX)

/-! ### Exact quadratic calculus for `penalizedObj` -/

/-- Exact quadratic expansion of `penalizedObj G` along a convex combination. -/
private theorem penalizedObj_convex_comb {n : ℕ} (G : SimpleGraph (Fin n))
    (X Y : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    penalizedObj G ((1 - γ) • X + γ • Y) =
      penalizedObj G X + γ * matInner (penalizedGrad G X) (Y - X) -
        γ ^ 2 * penaltyQuad G (Y - X) := by
  unfold penalizedObj penaltyQuad matInner penalizedGrad
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul,
    ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases h : isNonEdge G i j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

/-- Concavity inequality: `penalizedObj G Y - penalizedObj G X ≤ ⟨∇F_G(X), Y - X⟩`. -/
private theorem penalizedObj_sub_le_matInner {n : ℕ} (G : SimpleGraph (Fin n))
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    penalizedObj G Y - penalizedObj G X ≤ matInner (penalizedGrad G X) (Y - X) := by
  have h := penalizedObj_convex_comb G X Y 1
  simp only [sub_self, zero_smul, zero_add, one_smul, one_mul, one_pow] at h
  have hq : 0 ≤ penaltyQuad G (Y - X) := by
    unfold penaltyQuad
    refine mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    split_ifs <;> positivity
  linarith

/-- Curvature bound on the spectraplex: `penaltyQuad G (Y - X) ≤ 4 * penaltyCoeff n`. -/
private theorem penaltyQuad_sub_le {n : ℕ} (G : SimpleGraph (Fin n))
    {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : IsSpectraplex X) (hY : IsSpectraplex Y) :
    penaltyQuad G (Y - X) ≤ 4 * (penaltyCoeff n : ℝ) := by
  unfold penaltyQuad
  have hsum : ∑ i : Fin n, ∑ j : Fin n,
      (if isNonEdge G i j then (Y - X) i j ^ 2 else 0) ≤ 4 := by
    have h1 : ∑ i : Fin n, ∑ j : Fin n,
        (if isNonEdge G i j then (Y - X) i j ^ 2 else 0) ≤
        2 * frobSq Y + 2 * frobSq X := by
      unfold frobSq matInner
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · simp only [Matrix.sub_apply]
        nlinarith [sq_nonneg (Y i j + X i j)]
      · nlinarith [sq_nonneg (Y i j), sq_nonneg (X i j)]
    have hX1 := isSpectraplex_frobSq_le_one hX
    have hY1 := isSpectraplex_frobSq_le_one hY
    linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) (penaltyCoeff n)]

/-- `penalizedGrad G X` is symmetric whenever `X` is symmetric. -/
private theorem isHermitian_penalizedGrad {n : ℕ} (G : SimpleGraph (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian) :
    (penalizedGrad G X).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, penalizedGrad, Matrix.of_apply]
  have hsym : X j i = X i j := by
    have := congrFun (congrFun hX i) j
    simpa [Matrix.conjTranspose_apply] using this
  have hne : isNonEdge G j i = isNonEdge G i j := by
    rw [Bool.eq_iff_iff, isNonEdge_eq_true_iff, isNonEdge_eq_true_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, fun h => h2 h.symm⟩
  rw [hne, hsym]

/-- Trace of `penalizedGrad G X` is always `n`. -/
private theorem trace_penalizedGrad {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (penalizedGrad G X).trace = (n : ℝ) := by
  have hdiag (i : Fin n) : isNonEdge G i i = false := by
    rw [Bool.eq_false_iff, ne_eq, isNonEdge_eq_true_iff]
    rintro ⟨h, _⟩
    exact h rfl
  simp [Matrix.trace, Matrix.diag, penalizedGrad, hdiag]

/-- Frobenius norm bound on `penalizedGrad G X` over the spectraplex:
`frobSq (penalizedGrad G X) ≤ (shiftCoeff n)^2`. -/
private theorem frobSq_penalizedGrad_le {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsSpectraplex X) :
    frobSq (penalizedGrad G X) ≤ (shiftCoeff n : ℝ) ^ 2 := by
  have hentry : ∀ i j : Fin n,
      (penalizedGrad G X i j) ^ 2 ≤ 2 + 8 * (penaltyCoeff n : ℝ) ^ 2 * X i j ^ 2 := by
    intro i j
    simp only [penalizedGrad, Matrix.of_apply]
    split_ifs
    · nlinarith [sq_nonneg (1 + 2 * (penaltyCoeff n : ℝ) * X i j)]
    · nlinarith [sq_nonneg ((penaltyCoeff n : ℝ) * X i j)]
  have hsum : frobSq (penalizedGrad G X) ≤
      2 * (n : ℝ) ^ 2 + 8 * (penaltyCoeff n : ℝ) ^ 2 := by
    unfold frobSq matInner
    calc ∑ i : Fin n, ∑ j : Fin n, penalizedGrad G X i j * penalizedGrad G X i j
        = ∑ i : Fin n, ∑ j : Fin n, penalizedGrad G X i j ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (sq _).symm
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (2 + 8 * (penaltyCoeff n : ℝ) ^ 2 * X i j ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ = 2 * (n : ℝ) ^ 2 + 8 * (penaltyCoeff n : ℝ) ^ 2 * frobSq X := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum, frobSq, matInner]
            have hsq : ∑ i : Fin n, ∑ j : Fin n, X i j ^ 2 =
                ∑ i : Fin n, ∑ j : Fin n, X i j * X i j :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
            rw [hsq]
            ring
      _ ≤ 2 * (n : ℝ) ^ 2 + 8 * (penaltyCoeff n : ℝ) ^ 2 * 1 := by
            have := isSpectraplex_frobSq_le_one hX
            nlinarith [sq_nonneg (penaltyCoeff n : ℝ)]
      _ = 2 * (n : ℝ) ^ 2 + 8 * (penaltyCoeff n : ℝ) ^ 2 := by ring
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n2 : 2 * (n : ℝ) ^ 2 + 8 * (penaltyCoeff n : ℝ) ^ 2 ≤ (shiftCoeff n : ℝ) ^ 2 := by
    unfold penaltyCoeff shiftCoeff
    push_cast
    have hn2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 8 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ hn1
      nlinarith [sq_nonneg (n : ℝ)]
    have h8 : (12 * (n : ℝ) ^ 4) ^ 2 = 144 * (n : ℝ) ^ 8 := by ring
    have h4 : 8 * (4 * (n : ℝ) ^ 4) ^ 2 = 128 * (n : ℝ) ^ 8 := by ring
    rw [h8, h4]
    nlinarith [sq_nonneg ((n : ℝ) ^ 4)]
  exact hsum.trans h2n2

/-! ### Deterministic matrix-power linear maximization oracle -/

/-- Elementary telescoping inequality: `(m + 1) * x ^ m * (1 - x) ≤ 1` for `x ∈ [0, 1]`. -/
private theorem mul_pow_mul_one_sub_le_one (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((m + 1 : ℕ) : ℝ) * x ^ m * (1 - x) ≤ 1 := by
  have hgeom : (1 - x) * ∑ j ∈ Finset.range (m + 1), x ^ j = 1 - x ^ (m + 1) := by
    have := geom_sum_mul x (m + 1)
    linarith
  have hge : ((m + 1 : ℕ) : ℝ) * x ^ m ≤ ∑ j ∈ Finset.range (m + 1), x ^ j := by
    calc ((m + 1 : ℕ) : ℝ) * x ^ m
        = ∑ _j ∈ Finset.range (m + 1), x ^ m := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range (m + 1), x ^ j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            exact pow_le_pow_of_le_one hx0 hx1 hjm
  have h1 : (1 - x) * (((m + 1 : ℕ) : ℝ) * x ^ m) ≤ 1 - x ^ (m + 1) := by
    rw [← hgeom]
    exact mul_le_mul_of_nonneg_left hge (by linarith)
  have hpow0 : 0 ≤ x ^ (m + 1) := pow_nonneg hx0 _
  linarith

/-- Homogeneous version: for `0 ≤ μ ≤ μmax` with `0 < μmax`,
`μ ^ m * (μmax - μ) ≤ μmax ^ (m + 1) / (m + 1)`. -/
private theorem pow_mul_sub_le (m : ℕ) {μ μmax : ℝ} (h0 : 0 ≤ μ) (hle : μ ≤ μmax)
    (hpos : 0 < μmax) :
    μ ^ m * (μmax - μ) ≤ μmax ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  have h1 := mul_pow_mul_one_sub_le_one m (x := μ / μmax) (div_nonneg h0 hpos.le)
    ((div_le_one hpos).2 hle)
  have hmpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  rw [le_div_iff₀ hmpos]
  have hpow : (μ / μmax) ^ m * (1 - μ / μmax) * μmax ^ (m + 1) = μ ^ m * (μmax - μ) := by
    rw [div_pow, pow_succ]
    field_simp [hpos.ne']
  have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hpos.le (m + 1))
  have h3 : ((m + 1 : ℕ) : ℝ) * (μ / μmax) ^ m * (1 - μ / μmax) * μmax ^ (m + 1) =
      μ ^ m * (μmax - μ) * ((m + 1 : ℕ) : ℝ) := by
    rw [← hpow]
    ring
  linarith

private theorem unitary_conj_trace {n : ℕ} (U : unitaryGroup (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    ((U : Matrix (Fin n) (Fin n) ℝ) * D * star (U : Matrix (Fin n) (Fin n) ℝ)).trace =
      D.trace := by
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self U, Matrix.one_mul]

private theorem unitary_conj_mul {n : ℕ} (U : unitaryGroup (Fin n) ℝ)
    (D₁ D₂ : Matrix (Fin n) (Fin n) ℝ) :
    ((U : Matrix (Fin n) (Fin n) ℝ) * D₁ * star (U : Matrix (Fin n) (Fin n) ℝ)) *
      ((U : Matrix (Fin n) (Fin n) ℝ) * D₂ * star (U : Matrix (Fin n) (Fin n) ℝ)) =
    (U : Matrix (Fin n) (Fin n) ℝ) * (D₁ * D₂) * star (U : Matrix (Fin n) (Fin n) ℝ) := by
  calc ((U : Matrix (Fin n) (Fin n) ℝ) * D₁ * star (U : Matrix (Fin n) (Fin n) ℝ)) *
        ((U : Matrix (Fin n) (Fin n) ℝ) * D₂ * star (U : Matrix (Fin n) (Fin n) ℝ))
      = (U : Matrix (Fin n) (Fin n) ℝ) * D₁ *
          (star (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)) *
          D₂ * star (U : Matrix (Fin n) (Fin n) ℝ) := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix (Fin n) (Fin n) ℝ) * (D₁ * D₂) * star (U : Matrix (Fin n) (Fin n) ℝ) := by
          rw [Unitary.coe_star_mul_self U, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

private theorem eigenvalues_abs_le_of_frobSq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M) (hfrob : frobSq A ≤ M ^ 2) (i : Fin n) :
    |hA.eigenvalues i| ≤ M := by
  let U := hA.eigenvectorUnitary
  let γ := hA.eigenvalues
  have hA_diag : A = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal γ *
      star (U : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hA.spectral_theorem
  have hsum_sq : ∑ j : Fin n, γ j ^ 2 = frobSq A := by
    have hA2 : A * A = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun j => γ j ^ 2) *
        star (U : Matrix (Fin n) (Fin n) ℝ) := by
      conv_lhs => rw [hA_diag]
      rw [unitary_conj_mul, Matrix.diagonal_mul_diagonal]
      simp_rw [sq]
    rw [frobSq, matInner_eq_trace_mul_of_isHermitian hA A, hA2, unitary_conj_trace,
      Matrix.trace_diagonal]
  have hi : γ i ^ 2 ≤ M ^ 2 :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (γ j)) (Finset.mem_univ i)).trans
      (hsum_sq.le.trans hfrob)
  nlinarith [sq_abs (γ i), abs_nonneg (γ i)]

private theorem shifted_pow_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (M : ℝ) (k : ℕ) :
    (A + M • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ k =
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        diagonal (fun i => (hA.eigenvalues i + M) ^ k) *
        star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
  let U := hA.eigenvectorUnitary
  let γ := hA.eigenvalues
  have hU_mul : (U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  have hB_diag : A + M • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (U : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun i => γ i + M) *
        star (U : Matrix (Fin n) (Fin n) ℝ) := by
    have hA_diag : A = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal γ *
        star (U : Matrix (Fin n) (Fin n) ℝ) := by
      simpa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hA.spectral_theorem
    have hM1 : M • (1 : Matrix (Fin n) (Fin n) ℝ) =
        (U : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun _ => M) *
          star (U : Matrix (Fin n) (Fin n) ℝ) := by
      rw [show diagonal (fun _ : Fin n => M) = M • (1 : Matrix (Fin n) (Fin n) ℝ) by
        ext i j
        simp [Matrix.diagonal_apply, Matrix.one_apply]]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
    rw [hA_diag, hM1, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]
  induction k with
  | zero =>
    simp only [pow_zero]
    rw [show diagonal (fun _ : Fin n => (1 : ℝ)) = 1 from Matrix.diagonal_one, Matrix.mul_one,
      hU_mul]
  | succ k ih =>
    rw [pow_succ, ih, hB_diag, unitary_conj_mul, Matrix.diagonal_mul_diagonal]
    dsimp only [γ]
    simp_rw [← pow_succ]

private theorem matInner_le_max_eigenvalue {n : ℕ} {A Z : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hZ : IsSpectraplex Z) {μmax M : ℝ}
    (hge : ∀ i : Fin n, hA.eigenvalues i + M ≤ μmax) :
    matInner A Z ≤ μmax - M := by
  let U := hA.eigenvectorUnitary
  let γ := hA.eigenvalues
  have hU_mul : (U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  have hA_diag : A = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal γ *
      star (U : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hA.spectral_theorem
  let W : Matrix (Fin n) (Fin n) ℝ :=
    star (U : Matrix (Fin n) (Fin n) ℝ) * Z * (U : Matrix (Fin n) (Fin n) ℝ)
  have hW_psd : W.PosSemidef := hZ.1.conjTranspose_mul_mul_same (U : Matrix (Fin n) (Fin n) ℝ)
  have hW_tr : W.trace = 1 := by
    dsimp [W]
    rw [Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul, hZ.2]
  have hinner : matInner A Z = ∑ i : Fin n, γ i * W i i := by
    rw [matInner_eq_trace_mul_of_isHermitian hA Z, hA_diag]
    have hcyc : ((U : Matrix (Fin n) (Fin n) ℝ) * diagonal γ *
          star (U : Matrix (Fin n) (Fin n) ℝ) * Z).trace = (diagonal γ * W).trace := by
      dsimp [W]
      calc ((U : Matrix (Fin n) (Fin n) ℝ) * diagonal γ *
              star (U : Matrix (Fin n) (Fin n) ℝ) * Z).trace
          = ((U : Matrix (Fin n) (Fin n) ℝ) * (diagonal γ *
              star (U : Matrix (Fin n) (Fin n) ℝ) * Z)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (diagonal γ * star (U : Matrix (Fin n) (Fin n) ℝ) * Z *
              (U : Matrix (Fin n) (Fin n) ℝ)).trace := by
              rw [Matrix.trace_mul_comm]
        _ = (diagonal γ * (star (U : Matrix (Fin n) (Fin n) ℝ) * Z *
              (U : Matrix (Fin n) (Fin n) ℝ))).trace := by
              simp only [Matrix.mul_assoc]
    rw [hcyc]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hinner]
  calc ∑ i : Fin n, γ i * W i i
      ≤ ∑ i : Fin n, (μmax - M) * W i i := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ hW_psd.diag_nonneg
          linarith [hge i]
    _ = (μmax - M) * W.trace := by
          rw [← Finset.mul_sum]
          rfl
    _ = μmax - M := by rw [hW_tr, mul_one]

private theorem shifted_power_rayleigh_gap {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {M μmax : ℝ} (hμ_nonneg : ∀ i, 0 ≤ hA.eigenvalues i + M)
    (hμmax_ge : ∀ i, hA.eigenvalues i + M ≤ μmax) (hμmax_pos : 0 < μmax) (hμmax_le : μmax ≤ 2 * M)
    (hPtr_ge : μmax ^ m ≤ ((A + M • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ m).trace)
    (hY_tr : ((1 / ((A + M • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ m).trace) •
      (A + M • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ m).trace = 1) :
    let P := (A + M • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ m
    μmax - M - matInner A ((1 / P.trace) • P) ≤
      2 * (n : ℝ) * M / ((m + 1 : ℕ) : ℝ) := by
  intro P
  set B := A + M • (1 : Matrix (Fin n) (Fin n) ℝ)
  set μ : Fin n → ℝ := fun i => hA.eigenvalues i + M
  have hB_pow_trace (k : ℕ) : (B ^ k).trace = ∑ i : Fin n, μ i ^ k := by
    rw [shifted_pow_diag hA M k, unitary_conj_trace, Matrix.trace_diagonal]
  have hPtr_eq : P.trace = ∑ i : Fin n, μ i ^ m := hB_pow_trace m
  have hPtr_pos : 0 < P.trace := (pow_pos hμmax_pos m).trans_le hPtr_ge
  have hBY : matInner B ((1 / P.trace) • P) = (∑ i : Fin n, μ i ^ (m + 1)) / P.trace := by
    have hB_herm : B.IsHermitian := hA.add (by simp [Matrix.IsHermitian])
    rw [matInner_smul_right, matInner_eq_trace_mul_of_isHermitian hB_herm P]
    have hBP : B * P = B ^ (m + 1) := by
      change B * B ^ m = B ^ (m + 1)
      rw [pow_succ']
    rw [hBP, hB_pow_trace (m + 1), one_div, inv_mul_eq_div]
  have hAY : matInner A ((1 / P.trace) • P) = matInner B ((1 / P.trace) • P) - M := by
    set Y : Matrix (Fin n) (Fin n) ℝ := (1 / P.trace) • P
    have hadd : matInner B Y = matInner A Y + M * Y.trace := by
      simp only [B, matInner, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, Matrix.trace, Matrix.diag]
    rw [hY_tr, mul_one] at hadd
    linarith
  have hnum : μmax * P.trace - ∑ i : Fin n, μ i ^ (m + 1) =
      ∑ i : Fin n, μ i ^ m * (μmax - μ i) := by
    rw [hPtr_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]
    ring
  have hnum_le : ∑ i : Fin n, μ i ^ m * (μmax - μ i) ≤
      (n : ℝ) * (μmax ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
    calc ∑ i : Fin n, μ i ^ m * (μmax - μ i)
        ≤ ∑ _i : Fin n, μmax ^ (m + 1) / ((m + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun i _ =>
            pow_mul_sub_le m (hμ_nonneg i) (hμmax_ge i) hμmax_pos
      _ = (n : ℝ) * (μmax ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hgap : μmax - matInner B ((1 / P.trace) • P) ≤ 2 * (n : ℝ) * M / ((m + 1 : ℕ) : ℝ) := by
    rw [hBY, show μmax - (∑ i : Fin n, μ i ^ (m + 1)) / P.trace =
        (∑ i : Fin n, μ i ^ m * (μmax - μ i)) / P.trace by
      rw [← hnum, sub_div, mul_div_cancel_right₀ _ hPtr_pos.ne']]
    calc (∑ i : Fin n, μ i ^ m * (μmax - μ i)) / P.trace
        ≤ ((n : ℝ) * (μmax ^ (m + 1) / ((m + 1 : ℕ) : ℝ))) / P.trace :=
          div_le_div_of_nonneg_right hnum_le hPtr_pos.le
      _ ≤ ((n : ℝ) * (μmax ^ (m + 1) / ((m + 1 : ℕ) : ℝ))) / μmax ^ m :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hμmax_pos m) hPtr_ge
      _ = (n : ℝ) * μmax / ((m + 1 : ℕ) : ℝ) := by
          rw [pow_succ]
          field_simp [(pow_pos hμmax_pos m).ne']
      _ ≤ 2 * (n : ℝ) * M / ((m + 1 : ℕ) : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
  linarith

/-- **Deterministic matrix-power LMO**: for a symmetric `n × n` matrix `A` (`n ≥ 1`) with
`frobSq A ≤ M^2` (`M > 0`) and `A.trace = n`, let `B = A + M • 1` and `P = B ^ (2 ^ r)`.
Then `P.trace > 0`, `Y = (1 / P.trace) • P` lies in the spectraplex, and for every `Z` in the
spectraplex, `⟨A, Z⟩ - ⟨A, Y⟩ ≤ 2 * n * M / (2 ^ r + 1)`. -/
theorem lmo_power_spec {n r : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {M : ℝ} (hM : 0 < M) (hfrob : frobSq A ≤ M ^ 2) (htr : A.trace = (n : ℝ)) :
    let B := A + M • (1 : Matrix (Fin n) (Fin n) ℝ)
    let P := B ^ (2 ^ r)
    0 < P.trace ∧
      IsSpectraplex ((1 / P.trace) • P) ∧
      ∀ Z : Matrix (Fin n) (Fin n) ℝ, IsSpectraplex Z →
        matInner A Z - matInner A ((1 / P.trace) • P) ≤
          2 * (n : ℝ) * M / ((2 ^ r + 1 : ℕ) : ℝ) := by
  intro B P
  let μ : Fin n → ℝ := fun i => hA.eigenvalues i + M
  have hγ_abs : ∀ i : Fin n, |hA.eigenvalues i| ≤ M :=
    eigenvalues_abs_le_of_frobSq hA hM.le hfrob
  have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i => by
    have := (abs_le.1 (hγ_abs i)).1
    dsimp [μ]
    linarith
  have hμ_le : ∀ i, μ i ≤ 2 * M := fun i => by
    have := (abs_le.1 (hγ_abs i)).2
    dsimp [μ]
    linarith
  obtain ⟨iMax, _, hiMax⟩ :=
    Finset.exists_max_image Finset.univ μ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let μmax := μ iMax
  have hμmax_ge : ∀ i : Fin n, μ i ≤ μmax := fun i => hiMax i (Finset.mem_univ i)
  have hμmax_pos : 0 < μmax := by
    have hsum_γ : ∑ i : Fin n, hA.eigenvalues i = (n : ℝ) := by
      simpa [htr] using hA.trace_eq_sum_eigenvalues.symm
    have hsum_μ : ∑ i : Fin n, μ i = (n : ℝ) * (M + 1) := by
      simp only [μ, Finset.sum_add_distrib, hsum_γ, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    have hle_sum : ∑ i : Fin n, μ i ≤ (n : ℝ) * μmax := by
      calc ∑ i : Fin n, μ i ≤ ∑ _i : Fin n, μmax := Finset.sum_le_sum fun i _ => hμmax_ge i
        _ = (n : ℝ) * μmax := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlt : M + 1 ≤ μmax :=
      le_of_mul_le_mul_left (hsum_μ ▸ hle_sum) (Nat.cast_pos.mpr hn)
    linarith
  have hPtr_eq : P.trace = ∑ i : Fin n, μ i ^ (2 ^ r) := by
    dsimp only [P, B, μ]
    rw [shifted_pow_diag hA M (2 ^ r), unitary_conj_trace, Matrix.trace_diagonal]
  have hPtr_ge : μmax ^ (2 ^ r) ≤ P.trace := by
    rw [hPtr_eq]
    exact Finset.single_le_sum (fun i _ => pow_nonneg (hμ_nonneg i) _) (Finset.mem_univ iMax)
  have hPtr_pos : 0 < P.trace := (pow_pos hμmax_pos _).trans_le hPtr_ge
  have hP_psd : P.PosSemidef := by
    rw [show P = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        diagonal (fun i => μ i ^ (2 ^ r)) *
        star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) from
      shifted_pow_diag hA M (2 ^ r)]
    have hD : (diagonal (fun i => μ i ^ (2 ^ r))).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i => pow_nonneg (hμ_nonneg i) _
    exact hD.mul_mul_conjTranspose_same _
  have hY_spec : IsSpectraplex ((1 / P.trace) • P) := by
    refine ⟨hP_psd.smul (by positivity), ?_⟩
    rw [Matrix.trace_smul, smul_eq_mul]
    field_simp [hPtr_pos.ne']
  refine ⟨hPtr_pos, hY_spec, fun Z hZ => ?_⟩
  have hAZ := matInner_le_max_eigenvalue hA hZ hμmax_ge
  have hgap := shifted_power_rayleigh_gap hA hμ_nonneg hμmax_ge hμmax_pos (hμ_le iMax) hPtr_ge
    hY_spec.2
  linarith

/-! ### Diagonal-dominance integer PSD rounding -/

/-- Pre-slack floored + diagonally-shifted integer matrix for rounding `P / Tr(P)`. -/
@[expose] def roundBaseInt {n : ℕ} (P : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    (roundScale n : ℤ) * P i j / P.trace + if i = j then (n : ℤ) else 0

/-- Diagonal-dominance rounded integer matrix with exact trace `roundDenom n`: adds the slack
`roundDenom n - Tr(roundBaseInt P)` to entry `(0, 0)`. -/
@[expose] def roundIntMatrix {n : ℕ} (hn : 1 ≤ n) (P : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  let base := roundBaseInt P
  let slack := (roundDenom n : ℤ) - base.trace
  Matrix.of fun i j => base i j + if i = ⟨0, hn⟩ ∧ j = ⟨0, hn⟩ then slack else 0

private theorem roundIntMatrix_apply {n : ℕ} (hn : 1 ≤ n) (P : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) :
    roundIntMatrix hn P i j =
      (roundScale n : ℤ) * P i j / P.trace + (if i = j then (n : ℤ) else 0) +
        if i = ⟨0, hn⟩ ∧ j = ⟨0, hn⟩ then (roundDenom n : ℤ) - (roundBaseInt P).trace else 0 :=
  rfl

private theorem roundIntMatrix_ediv_bounds {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ}
    (hW_pos : 0 < P.trace) (i j : Fin n) :
    (((roundScale n : ℤ) * P i j / P.trace : ℤ) : ℝ) ≤
        (roundScale n : ℝ) * (((1 / (P.trace : ℝ)) • P.map (Int.cast : ℤ → ℝ)) i j) ∧
      (roundScale n : ℝ) * (((1 / (P.trace : ℝ)) • P.map (Int.cast : ℤ → ℝ)) i j) - 1 <
        (((roundScale n : ℤ) * P i j / P.trace : ℤ) : ℝ) := by
  have hW_posR : (0 : ℝ) < P.trace := by exact_mod_cast hW_pos
  have hdivR : (P.trace : ℝ) * (((roundScale n : ℤ) * P i j / P.trace : ℤ) : ℝ) +
      (((roundScale n : ℤ) * P i j % P.trace : ℤ) : ℝ) =
      (roundScale n : ℝ) * (P i j : ℝ) := by
    exact_mod_cast Int.mul_ediv_add_emod ((roundScale n : ℤ) * P i j) P.trace
  have hmod0R : (0 : ℝ) ≤ (((roundScale n : ℤ) * P i j % P.trace : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg ((roundScale n : ℤ) * P i j) hW_pos.ne'
  have hmodltR : (((roundScale n : ℤ) * P i j % P.trace : ℤ) : ℝ) < (P.trace : ℝ) := by
    exact_mod_cast Int.emod_lt_of_pos ((roundScale n : ℤ) * P i j) hW_pos
  have hYij : (roundScale n : ℝ) * (((1 / (P.trace : ℝ)) • P.map (Int.cast : ℤ → ℝ)) i j) =
      (roundScale n : ℝ) * (P i j : ℝ) / (P.trace : ℝ) := by
    simp
    ring
  rw [hYij]
  constructor
  · rw [le_div_iff₀ hW_posR]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hW_posR]
    linarith

private theorem roundIntMatrix_slack_bounds {n : ℕ} (hn : 1 ≤ n) {P : Matrix (Fin n) (Fin n) ℤ}
    (hW_pos : 0 < P.trace)
    (hY_tr : ((1 / (P.trace : ℝ)) • P.map (Int.cast : ℤ → ℝ)).trace = 1) :
    0 ≤ (roundDenom n : ℤ) - (roundBaseInt P).trace ∧
      (roundDenom n : ℤ) - (roundBaseInt P).trace < (n : ℤ) ∧
      (roundIntMatrix hn P).trace = (roundDenom n : ℤ) := by
  let Y : Matrix (Fin n) (Fin n) ℝ := (1 / (P.trace : ℝ)) • P.map Int.cast
  let q : Fin n → Fin n → ℤ := fun i j => (roundScale n : ℤ) * P i j / P.trace
  have hed := fun i => roundIntMatrix_ediv_bounds (n := n) hW_pos i i
  have hbase_tr_eq : ((roundBaseInt P).trace : ℝ) = ∑ i : Fin n, ((q i i : ℝ) + (n : ℝ)) := by
    simp [roundBaseInt, q, Matrix.trace, Matrix.diag]
  have hbase_tr_le : (roundBaseInt P).trace ≤ (roundDenom n : ℤ) := by
    have hleR : ((roundBaseInt P).trace : ℝ) ≤ (roundDenom n : ℝ) := by
      rw [hbase_tr_eq]
      calc ∑ i : Fin n, ((q i i : ℝ) + (n : ℝ))
          ≤ ∑ i : Fin n, ((roundScale n : ℝ) * Y i i + (n : ℝ)) :=
            Finset.sum_le_sum fun i _ => by linarith [(hed i).1]
        _ = (roundScale n : ℝ) * Y.trace + (n : ℝ) ^ 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have : ∑ i : Fin n, Y i i = Y.trace := rfl
            rw [this]
            ring
        _ = (roundDenom n : ℝ) := by
            rw [hY_tr, mul_one]
            unfold roundDenom
            push_cast
            ring
    exact_mod_cast hleR
  have hbase_tr_gt : (roundDenom n : ℤ) - (n : ℤ) < (roundBaseInt P).trace := by
    have hgtR : (roundDenom n : ℝ) - (n : ℝ) < ((roundBaseInt P).trace : ℝ) := by
      rw [hbase_tr_eq]
      calc (roundDenom n : ℝ) - (n : ℝ)
          = (roundScale n : ℝ) * Y.trace - (n : ℝ) + (n : ℝ) ^ 2 := by
              rw [hY_tr, mul_one]
              unfold roundDenom
              push_cast
              ring
        _ = ∑ i : Fin n, ((roundScale n : ℝ) * Y i i - 1 + (n : ℝ)) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have : ∑ i : Fin n, Y i i = Y.trace := rfl
              rw [this]
              ring
        _ < ∑ i : Fin n, ((q i i : ℝ) + (n : ℝ)) := by
              refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ => ?_
              linarith [(hed i).2]
    exact_mod_cast hgtR
  have hQ_tr : (roundIntMatrix hn P).trace = (roundDenom n : ℤ) := by
    have h1 : (roundIntMatrix hn P).trace =
        (roundBaseInt P).trace + ((roundDenom n : ℤ) - (roundBaseInt P).trace) := by
      simp only [roundIntMatrix, Matrix.trace, Matrix.diag, Matrix.of_apply,
        Finset.sum_add_distrib, and_self, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1]
    ring
  exact ⟨by omega, by omega, hQ_tr⟩

private theorem roundIntMatrix_err_sym {n : ℕ} (hn : 1 ≤ n) {P : Matrix (Fin n) (Fin n) ℤ}
    (hP_sym : ∀ i j : Fin n, P j i = P i j) :
    ((1 / (roundScale n : ℝ)) • (roundIntMatrix hn P).map (Int.cast : ℤ → ℝ) -
      (1 / (P.trace : ℝ)) • P.map (Int.cast : ℤ → ℝ))ᵀ =
    (1 / (roundScale n : ℝ)) • (roundIntMatrix hn P).map (Int.cast : ℤ → ℝ) -
      (1 / (P.trace : ℝ)) • P.map (Int.cast : ℤ → ℝ) := by
  ext i j
  have hQsym : roundIntMatrix hn P j i = roundIntMatrix hn P i j := by
    rw [roundIntMatrix_apply, roundIntMatrix_apply, hP_sym i j]
    have heq1 : (if j = i then (n : ℤ) else 0) = if i = j then (n : ℤ) else 0 := by
      by_cases h : i = j
      · subst h
        simp
      · simp [h, Ne.symm h]
    have heq2 : (if j = ⟨0, hn⟩ ∧ i = ⟨0, hn⟩ then (roundDenom n : ℤ) - (roundBaseInt P).trace
          else 0) =
        if i = ⟨0, hn⟩ ∧ j = ⟨0, hn⟩ then (roundDenom n : ℤ) - (roundBaseInt P).trace else 0 := by
      by_cases h : i = ⟨0, hn⟩ ∧ j = ⟨0, hn⟩
      · simp [h.1, h.2]
      · have h' : ¬ (j = ⟨0, hn⟩ ∧ i = ⟨0, hn⟩) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
        simp [h, h']
    rw [heq1, heq2]
  simp [hP_sym i j, hQsym]

private theorem roundIntMatrix_err_off_le {n : ℕ} (hn : 1 ≤ n) {P : Matrix (Fin n) (Fin n) ℤ}
    (hW_pos : 0 < P.trace) {i j : Fin n} (hij : i ≠ j) :
    |((1 / (roundScale n : ℝ)) • (roundIntMatrix hn P).map (Int.cast : ℤ → ℝ) -
        (1 / (P.trace : ℝ)) • P.map (Int.cast : ℤ → ℝ)) i j| ≤
      1 / (roundScale n : ℝ) := by
  have hD_posR : (0 : ℝ) < roundScale n := by exact_mod_cast roundScale_pos hn
  let Y : Matrix (Fin n) (Fin n) ℝ := (1 / (P.trace : ℝ)) • P.map Int.cast
  let q : ℤ := (roundScale n : ℤ) * P i j / P.trace
  have hQij : roundIntMatrix hn P i j = q := by
    simp only [roundIntMatrix, roundBaseInt, Matrix.of_apply, hij, ↓reduceIte, add_zero, q]
    split_ifs with h0
    · exact absurd (h0.1.trans h0.2.symm) hij
    · ring
  have hΔij : ((1 / (roundScale n : ℝ)) • (roundIntMatrix hn P).map (Int.cast : ℤ → ℝ) - Y) i j =
      (q : ℝ) / (roundScale n : ℝ) - Y i j := by
    simp [hQij, one_div, inv_mul_eq_div]
  rw [show ((1 / (roundScale n : ℝ)) • (roundIntMatrix hn P).map (Int.cast : ℤ → ℝ) -
      (1 / (P.trace : ℝ)) • P.map (Int.cast : ℤ → ℝ)) i j =
      (q : ℝ) / (roundScale n : ℝ) - Y i j from hΔij, abs_le]
  have hed := roundIntMatrix_ediv_bounds (n := n) hW_pos i j
  constructor
  · rw [← neg_div, le_sub_iff_add_le]
    have h4 := div_le_div_of_nonneg_right
      (show -1 + (roundScale n : ℝ) * Y i j ≤ (q : ℝ) by linarith [hed.2]) hD_posR.le
    rw [add_div, mul_div_cancel_left₀ _ hD_posR.ne'] at h4
    linarith
  · rw [sub_le_iff_le_add]
    have h4 := div_le_div_of_nonneg_right
      (show (q : ℝ) ≤ 1 + (roundScale n : ℝ) * Y i j by linarith [hed.1]) hD_posR.le
    rw [add_div, mul_div_cancel_left₀ _ hD_posR.ne'] at h4
    linarith

private theorem roundIntMatrix_err_psd {n : ℕ} (hn : 1 ≤ n) {P : Matrix (Fin n) (Fin n) ℤ}
    (hP_sym : ∀ i j : Fin n, P j i = P i j) (hW_pos : 0 < P.trace)
    (hslack_nonneg : 0 ≤ (roundDenom n : ℤ) - (roundBaseInt P).trace) :
    ((1 / (roundScale n : ℝ)) • (roundIntMatrix hn P).map (Int.cast : ℤ → ℝ) -
      (1 / (P.trace : ℝ)) • P.map (Int.cast : ℤ → ℝ)).PosSemidef := by
  have hD_posR : (0 : ℝ) < roundScale n := by exact_mod_cast roundScale_pos hn
  set Y : Matrix (Fin n) (Fin n) ℝ := (1 / (P.trace : ℝ)) • P.map Int.cast
  set Δ : Matrix (Fin n) (Fin n) ℝ :=
    (1 / (roundScale n : ℝ)) • (roundIntMatrix hn P).map Int.cast - Y
  refine Matrix.posSemidef_of_diagDominant (roundIntMatrix_err_sym hn hP_sym) fun i => ?_
  have hsum_eq : (∑ j : Fin n, if i = j then (0 : ℝ) else |Δ i j|) =
      ∑ j ∈ Finset.univ.erase i, |Δ i j| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [(Finset.ne_of_mem_erase hj).symm]
  have hΔ_diag : ((n - 1 : ℕ) : ℝ) / (roundScale n : ℝ) ≤ Δ i i := by
    have hQii : (roundScale n : ℤ) * P i i / P.trace + (n : ℤ) ≤ roundIntMatrix hn P i i := by
      rw [roundIntMatrix_apply]
      simp only [↓reduceIte]
      split_ifs <;> omega
    have hQiiR : (((roundScale n : ℤ) * P i i / P.trace : ℤ) : ℝ) + (n : ℝ) ≤
        (roundIntMatrix hn P i i : ℝ) := by exact_mod_cast hQii
    have hΔii : Δ i i = (roundIntMatrix hn P i i : ℝ) / (roundScale n : ℝ) - Y i i := by
      simp [Δ, one_div, inv_mul_eq_div]
    rw [hΔii, le_sub_iff_add_le, Nat.cast_sub hn, Nat.cast_one]
    have h4 := div_le_div_of_nonneg_right
      (show (n : ℝ) - 1 + (roundScale n : ℝ) * Y i i ≤ (roundIntMatrix hn P i i : ℝ) by
        linarith [(roundIntMatrix_ediv_bounds (n := n) hW_pos i i).2])
      hD_posR.le
    rwa [add_div, mul_div_cancel_left₀ _ hD_posR.ne'] at h4
  rw [hsum_eq]
  calc ∑ j ∈ Finset.univ.erase i, |Δ i j|
      ≤ ∑ _j ∈ Finset.univ.erase i, (1 / (roundScale n : ℝ)) :=
        Finset.sum_le_sum fun j hj =>
          roundIntMatrix_err_off_le hn hW_pos (Finset.ne_of_mem_erase hj).symm
    _ = ((n - 1 : ℕ) : ℝ) / (roundScale n : ℝ) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    _ ≤ Δ i i := hΔ_diag

private theorem roundIntMatrix_err_diag_le {n : ℕ} (hn : 1 ≤ n) {P : Matrix (Fin n) (Fin n) ℤ}
    (hW_pos : 0 < P.trace)
    (hslack_nonneg : 0 ≤ (roundDenom n : ℤ) - (roundBaseInt P).trace)
    (hslack_lt : (roundDenom n : ℤ) - (roundBaseInt P).trace < (n : ℤ))
    (i : Fin n) :
    |((1 / (roundScale n : ℝ)) • (roundIntMatrix hn P).map (Int.cast : ℤ → ℝ) -
        (1 / (P.trace : ℝ)) • P.map (Int.cast : ℤ → ℝ)) i i| ≤
      2 * (n : ℝ) / (roundScale n : ℝ) := by
  have hD_posR : (0 : ℝ) < roundScale n := by exact_mod_cast roundScale_pos hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set Q := roundIntMatrix hn P
  set Y : Matrix (Fin n) (Fin n) ℝ := (1 / (P.trace : ℝ)) • P.map Int.cast
  have hQlo : (roundScale n : ℤ) * P i i / P.trace + (n : ℤ) ≤ Q i i := by
    rw [show Q i i = roundIntMatrix hn P i i from rfl, roundIntMatrix_apply]
    simp only [↓reduceIte]
    split_ifs <;> omega
  have hQhi : Q i i ≤ (roundScale n : ℤ) * P i i / P.trace + 2 * (n : ℤ) := by
    rw [show Q i i = roundIntMatrix hn P i i from rfl, roundIntMatrix_apply]
    simp only [↓reduceIte]
    split_ifs <;> omega
  have hQloR : (((roundScale n : ℤ) * P i i / P.trace : ℤ) : ℝ) + (n : ℝ) ≤ (Q i i : ℝ) := by
    exact_mod_cast hQlo
  have hQhiR :
      (Q i i : ℝ) ≤ (((roundScale n : ℤ) * P i i / P.trace : ℤ) : ℝ) + 2 * (n : ℝ) := by
    exact_mod_cast hQhi
  have hΔii : ((1 / (roundScale n : ℝ)) • Q.map (Int.cast : ℤ → ℝ) - Y) i i =
      (Q i i : ℝ) / (roundScale n : ℝ) - Y i i := by
    simp [one_div, inv_mul_eq_div]
  rw [show ((1 / (roundScale n : ℝ)) • (roundIntMatrix hn P).map (Int.cast : ℤ → ℝ) -
      (1 / (P.trace : ℝ)) • P.map (Int.cast : ℤ → ℝ)) i i =
      (Q i i : ℝ) / (roundScale n : ℝ) - Y i i from hΔii, abs_le]
  have hed := roundIntMatrix_ediv_bounds (n := n) hW_pos i i
  constructor
  · rw [← neg_div, le_sub_iff_add_le]
    have h4 := div_le_div_of_nonneg_right
      (show -(2 * (n : ℝ)) + (roundScale n : ℝ) * Y i i ≤ (Q i i : ℝ) by linarith [hed.2])
      hD_posR.le
    rwa [add_div, mul_div_cancel_left₀ _ hD_posR.ne'] at h4
  · rw [sub_le_iff_le_add]
    have h4 := div_le_div_of_nonneg_right
      (show (Q i i : ℝ) ≤ 2 * (n : ℝ) + (roundScale n : ℝ) * Y i i by linarith [hed.1])
      hD_posR.le
    rwa [add_div, mul_div_cancel_left₀ _ hD_posR.ne'] at h4

private theorem roundIntMatrix_entry_err {n : ℕ} (hn : 1 ≤ n) {P : Matrix (Fin n) (Fin n) ℤ}
    (hW_pos : 0 < P.trace)
    (hslack_nonneg : 0 ≤ (roundDenom n : ℤ) - (roundBaseInt P).trace)
    (hslack_lt : (roundDenom n : ℤ) - (roundBaseInt P).trace < (n : ℤ))
    (hY'_spec : IsSpectraplex
      ((1 / (roundDenom n : ℝ)) • (roundIntMatrix hn P).map (Int.cast : ℤ → ℝ)))
    (i j : Fin n) :
    |((1 / (roundDenom n : ℝ)) • (roundIntMatrix hn P).map (Int.cast : ℤ → ℝ)) i j -
        ((1 / (P.trace : ℝ)) • P.map (Int.cast : ℤ → ℝ)) i j| ≤
      4 * (n : ℝ) ^ 2 / (roundScale n : ℝ) := by
  have hD_posR : (0 : ℝ) < roundScale n := by exact_mod_cast roundScale_pos hn
  have hD'_posR : (0 : ℝ) < roundDenom n := by exact_mod_cast roundDenom_pos hn
  set Q := roundIntMatrix hn P
  set Y : Matrix (Fin n) (Fin n) ℝ := (1 / (P.trace : ℝ)) • P.map Int.cast
  set Y' : Matrix (Fin n) (Fin n) ℝ := (1 / (roundDenom n : ℝ)) • Q.map Int.cast
  set Δ : Matrix (Fin n) (Fin n) ℝ := (1 / (roundScale n : ℝ)) • Q.map Int.cast - Y
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hΔ_bound : |Δ i j| ≤ 2 * (n : ℝ) / (roundScale n : ℝ) := by
    by_cases hij : i = j
    · subst hij
      exact roundIntMatrix_err_diag_le hn hW_pos hslack_nonneg hslack_lt i
    · exact (roundIntMatrix_err_off_le hn hW_pos hij).trans
        (div_le_div_of_nonneg_right (by linarith) hD_posR.le)
  have hY'abs : |Y' i j| ≤ 1 := isSpectraplex_abs_entry_le_one hY'_spec i j
  have hdiff_scale : Y' i j - (Y i j + Δ i j) = -((n : ℝ) ^ 2 / (roundScale n : ℝ)) * Y' i j := by
    have h1 : Y i j + Δ i j = (Q i j : ℝ) / (roundScale n : ℝ) := by
      simp [Δ, one_div, inv_mul_eq_div]
    have h2 : Y' i j = (Q i j : ℝ) / (roundDenom n : ℝ) := by
      simp [Y', one_div, inv_mul_eq_div]
    have hD' : (roundDenom n : ℝ) = (roundScale n : ℝ) + (n : ℝ) ^ 2 := by
      unfold roundDenom
      push_cast
      ring
    rw [h1, h2]
    field_simp [hD_posR.ne', hD'_posR.ne']
    rw [hD']
    ring
  have htri : |Y' i j - Y i j| ≤ |Y' i j - (Y i j + Δ i j)| + |Δ i j| := by
    rw [show Y' i j - Y i j = (Y' i j - (Y i j + Δ i j)) + Δ i j by ring]
    exact abs_add_le _ _
  have hscale_le : |Y' i j - (Y i j + Δ i j)| ≤ (n : ℝ) ^ 2 / (roundScale n : ℝ) := by
    rw [hdiff_scale, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hY'abs (by positivity)).trans_eq (mul_one _)
  have h2n : 2 * (n : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by nlinarith
  calc |Y' i j - Y i j|
      ≤ (n : ℝ) ^ 2 / (roundScale n : ℝ) + 2 * (n : ℝ) / (roundScale n : ℝ) := by linarith
    _ = ((n : ℝ) ^ 2 + 2 * (n : ℝ)) / (roundScale n : ℝ) := (add_div _ _ _).symm
    _ ≤ (4 * (n : ℝ) ^ 2) / (roundScale n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hD_posR.le

/-- **Diagonal-dominance rounding specification**: for any symmetric PSD integer matrix `P`
(`P.map Int.cast` PSD) with `0 < P.trace` and `n ≥ 1`, `Q = roundIntMatrix hn P` satisfies:
1. `(1 / roundDenom n) • Q.map Int.cast` lies strictly in the spectraplex;
2. every entry approximates `P i j / P.trace` to within `4 * n ^ 2 / roundScale n`;
3. every integer entry satisfies `|Q i j| ≤ roundDenom n`. -/
theorem roundIntMatrix_spec {n : ℕ} (hn : 1 ≤ n) {P : Matrix (Fin n) (Fin n) ℤ}
    (hP_psd : (P.map (Int.cast : ℤ → ℝ)).PosSemidef) (hW_pos : 0 < P.trace) :
    let Q := roundIntMatrix hn P
    let Y : Matrix (Fin n) (Fin n) ℝ := (1 / (P.trace : ℝ)) • P.map Int.cast
    let Y' : Matrix (Fin n) (Fin n) ℝ := (1 / (roundDenom n : ℝ)) • Q.map Int.cast
    IsSpectraplex Y' ∧
      (∀ i j : Fin n, |Y' i j - Y i j| ≤ 4 * (n : ℝ) ^ 2 / (roundScale n : ℝ)) ∧
      (∀ i j : Fin n, |Q i j| ≤ (roundDenom n : ℤ)) := by
  intro Q Y Y'
  have hW_posR : (0 : ℝ) < P.trace := by exact_mod_cast hW_pos
  have hD_posR : (0 : ℝ) < roundScale n := by exact_mod_cast roundScale_pos hn
  have hD'_posR : (0 : ℝ) < roundDenom n := by exact_mod_cast roundDenom_pos hn
  have hY_spec : IsSpectraplex Y := by
    refine ⟨hP_psd.smul (by positivity), ?_⟩
    dsimp [Y]
    rw [Matrix.trace_smul, smul_eq_mul]
    have htr : (P.map (Int.cast : ℤ → ℝ)).trace = (P.trace : ℝ) := by
      simp [Matrix.trace, Matrix.diag]
    rw [htr]
    field_simp [hW_posR.ne']
  have hP_sym : ∀ i j : Fin n, P j i = P i j := by
    intro i j
    have h := congrFun (congrFun hP_psd.1 i) j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial] at h
    exact_mod_cast h
  obtain ⟨hslack_nonneg, hslack_lt, hQ_tr⟩ := roundIntMatrix_slack_bounds hn hW_pos hY_spec.2
  have hΔ_psd := roundIntMatrix_err_psd hn hP_sym hW_pos hslack_nonneg
  have hQ_psd : (Q.map (Int.cast : ℤ → ℝ)).PosSemidef := by
    have hQeq : Q.map (Int.cast : ℤ → ℝ) =
        (roundScale n : ℝ) • (Y + ((1 / (roundScale n : ℝ)) • Q.map Int.cast - Y)) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul]
      field_simp [hD_posR.ne']
      ring
    rw [hQeq]
    exact (hY_spec.1.add hΔ_psd).smul hD_posR.le
  have hY'_spec : IsSpectraplex Y' := by
    refine ⟨hQ_psd.smul (by positivity), ?_⟩
    dsimp [Y']
    rw [Matrix.trace_smul, smul_eq_mul]
    have htr : (Q.map (Int.cast : ℤ → ℝ)).trace = (roundDenom n : ℝ) := by
      have : (Q.map (Int.cast : ℤ → ℝ)).trace = (Q.trace : ℝ) := by
        simp [Matrix.trace, Matrix.diag]
      rw [this, hQ_tr]
      norm_cast
    rw [htr]
    field_simp [hD'_posR.ne']
  refine ⟨hY'_spec, roundIntMatrix_entry_err hn hW_pos hslack_nonneg hslack_lt hY'_spec,
    fun i j => ?_⟩
  have h1 := isSpectraplex_abs_entry_le_one hY'_spec i j
  have h2 : |Y' i j| = |(Q i j : ℝ)| / (roundDenom n : ℝ) := by
    simp [Y', one_div, inv_mul_eq_div, abs_div, abs_of_pos hD'_posR]
  rw [h2, div_le_one hD'_posR] at h1
  exact_mod_cast h1

private theorem rounded_power_frob_gap {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {X Y Y' : Matrix (Fin n) (Fin n) ℝ} (hX : IsSpectraplex X)
    (herr : ∀ i j : Fin n, |Y' i j - Y i j| ≤ 4 * (n : ℝ) ^ 2 / (roundScale n : ℝ)) :
    |matInner (penalizedGrad G X) (Y - Y')| ≤ 1 / (8 * (n : ℝ) ^ 2) := by
  have hM_pos : (0 : ℝ) < shiftCoeff n := by
    unfold shiftCoeff
    positivity
  have hfrob_diff : frobSq (Y - Y') ≤ (4 * (n : ℝ) ^ 3 / (roundScale n : ℝ)) ^ 2 := by
    unfold frobSq matInner
    calc ∑ i : Fin n, ∑ j : Fin n, (Y - Y') i j * (Y - Y') i j
        = ∑ i : Fin n, ∑ j : Fin n, |Y' i j - Y i j| ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [sq_abs]
            simp only [Matrix.sub_apply]
            ring
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (4 * (n : ℝ) ^ 2 / (roundScale n : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              pow_le_pow_left₀ (abs_nonneg _) (herr i j) 2
      _ = (4 * (n : ℝ) ^ 3 / (roundScale n : ℝ)) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  refine (abs_matInner_le_of_sq hM_pos.le (by positivity)
    (frobSq_penalizedGrad_le hn G hX) hfrob_diff).trans ?_
  unfold shiftCoeff roundScale
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have heq : 12 * (n : ℝ) ^ 4 * (4 * (n : ℝ) ^ 3) * (8 * (n : ℝ) ^ 2) =
      1 * (384 * (n : ℝ) ^ 9) := by ring
  linarith

/-- Combined LMO gap of exact integer matrix squaring followed by diagonal-dominance rounding:
given `X` in the spectraplex (`n ≥ 1`), the rounded matrix `Y'` satisfies
`⟨∇F_G(X), Z⟩ - ⟨∇F_G(X), Y'⟩ ≤ 1 / (4 * n ^ 2)` for every `Z` in the spectraplex. -/
theorem rounded_power_lmo_gap {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsSpectraplex X)
    {P : Matrix (Fin n) (Fin n) ℤ} {c : ℝ} (hc : 0 < c)
    (hP_eq : P.map (Int.cast : ℤ → ℝ) =
      c • (penalizedGrad G X + (shiftCoeff n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ^
        (2 ^ powerSteps n)) :
    0 < P.trace ∧
      let Q := roundIntMatrix hn P
      let Y' : Matrix (Fin n) (Fin n) ℝ := (1 / (roundDenom n : ℝ)) • Q.map Int.cast
      IsSpectraplex Y' ∧
      (∀ Z : Matrix (Fin n) (Fin n) ℝ, IsSpectraplex Z →
        matInner (penalizedGrad G X) Z - matInner (penalizedGrad G X) Y' ≤
          1 / (4 * (n : ℝ) ^ 2)) ∧
      (∀ i j : Fin n, |Q i j| ≤ (roundDenom n : ℤ)) := by
  have hM_pos : (0 : ℝ) < shiftCoeff n := by
    unfold shiftCoeff
    positivity
  obtain ⟨hBtr_pos, hY_spec, hpow_gap⟩ := lmo_power_spec hn
    (isHermitian_penalizedGrad G hX.1.1) hM_pos (frobSq_penalizedGrad_le hn G hX)
    (trace_penalizedGrad G X)
  set B := penalizedGrad G X + (shiftCoeff n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  set Bp := B ^ (2 ^ powerSteps n)
  have hPtrR : (P.trace : ℝ) = c * Bp.trace := by
    have htr : (P.map (Int.cast : ℤ → ℝ)).trace = (P.trace : ℝ) := by
      simp [Matrix.trace, Matrix.diag]
    rw [← htr, hP_eq, Matrix.trace_smul, smul_eq_mul]
  have hP_trace_pos : 0 < P.trace := by
    have hposR : (0 : ℝ) < P.trace := by
      rw [hPtrR]
      positivity
    exact_mod_cast hposR
  have hP_psd : (P.map (Int.cast : ℤ → ℝ)).PosSemidef := by
    rw [hP_eq]
    have hBp_psd : Bp.PosSemidef := by
      rw [show Bp = Bp.trace • ((1 / Bp.trace) • Bp) by
        rw [smul_smul, mul_one_div_cancel hBtr_pos.ne', one_smul]]
      exact hY_spec.1.smul hBtr_pos.le
    exact hBp_psd.smul hc.le
  obtain ⟨hY'_spec, hY'_err, hQ_bound⟩ := roundIntMatrix_spec hn hP_psd hP_trace_pos
  have hY_eq : (1 / (P.trace : ℝ)) • P.map (Int.cast : ℤ → ℝ) = (1 / Bp.trace) • Bp := by
    rw [hP_eq, hPtrR, smul_smul]
    congr 1
    field_simp [hc.ne', hBtr_pos.ne']
  refine ⟨hP_trace_pos, hY'_spec, fun Z hZ => ?_, hQ_bound⟩
  have h1 : matInner (penalizedGrad G X) Z - matInner (penalizedGrad G X) ((1 / Bp.trace) • Bp) ≤
      1 / (8 * (n : ℝ) ^ 2) := by
    refine (hpow_gap Z hZ).trans ?_
    have hr : (192 * (n : ℝ) ^ 7) ≤ (2 : ℝ) ^ powerSteps n := by
      exact_mod_cast le_two_pow_powerSteps n
    have hden_pos : (0 : ℝ) < ((2 ^ powerSteps n + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    unfold shiftCoeff
    push_cast
    have h9 : 2 * (n : ℝ) * (12 * (n : ℝ) ^ 4) * (8 * (n : ℝ) ^ 2) = 192 * (n : ℝ) ^ 7 := by ring
    linarith
  have h2 := rounded_power_frob_gap hn G hX fun i j => by
    simpa only [hY_eq] using hY'_err i j
  have hsub : matInner (penalizedGrad G X) Z -
        matInner (penalizedGrad G X)
          ((1 / (roundDenom n : ℝ)) • (roundIntMatrix hn P).map Int.cast) =
      (matInner (penalizedGrad G X) Z - matInner (penalizedGrad G X) ((1 / Bp.trace) • Bp)) +
        matInner (penalizedGrad G X)
          ((1 / Bp.trace) • Bp -
            (1 / (roundDenom n : ℝ)) • (roundIntMatrix hn P).map Int.cast) := by
    rw [matInner_sub_right]
    ring
  have h88 : 1 / (8 * (n : ℝ) ^ 2) + 1 / (8 * (n : ℝ) ^ 2) = 1 / (4 * (n : ℝ) ^ 2) := by ring
  rw [hsub]
  linarith [(abs_le.1 h2).2]

/-! ### Triangular-weighted Frank–Wolfe convergence -/

private theorem triWeight_step_quad_le (t : ℕ) :
    (((t + 2 : ℕ) : ℝ) / (triWeight (t + 1) : ℝ)) ^ 2 * (triWeight (t + 1) : ℝ) ≤ 2 := by
  have hS1_pos : (0 : ℝ) < (triWeight (t + 1) : ℝ) := by exact_mod_cast triWeight_pos (t + 1)
  have h2S1 : 2 * (triWeight (t + 1) : ℝ) = ((t + 2 : ℕ) : ℝ) * ((t + 3 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_triWeight (t + 1)
  have hcalc : (((t + 2 : ℕ) : ℝ) / (triWeight (t + 1) : ℝ)) ^ 2 * (triWeight (t + 1) : ℝ) =
      2 * ((t + 2 : ℕ) : ℝ) / ((t + 3 : ℕ) : ℝ) := by
    have ht3 : (0 : ℝ) < ((t + 3 : ℕ) : ℝ) := by positivity
    field_simp [hS1_pos.ne', ht3.ne']
    nlinarith
  rw [hcalc, div_le_iff₀ (by positivity)]
  exact_mod_cast (show 2 * (t + 2) ≤ 2 * (t + 3) by omega)

private theorem frankWolfe_step_recurrence {n t : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {Xt Xnext Y : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hXt : IsSpectraplex Xt) (hY : IsSpectraplex Y)
    (hLMO : ∀ Z : Matrix (Fin n) (Fin n) ℝ, IsSpectraplex Z →
      matInner (penalizedGrad G Xt) Z - matInner (penalizedGrad G Xt) Y ≤ δ)
    (hXsucc : Xnext = ((triWeight t : ℝ) / (triWeight (t + 1) : ℝ)) • Xt +
      (((t + 2 : ℕ) : ℝ) / (triWeight (t + 1) : ℝ)) • Y) :
    IsSpectraplex Xnext ∧
      (triWeight (t + 1) : ℝ) * (penalizedTheta G - penalizedObj G Xnext) ≤
        (triWeight t : ℝ) * (penalizedTheta G - penalizedObj G Xt) +
          ((t + 2 : ℕ) : ℝ) * δ + 8 * (penaltyCoeff n : ℝ) := by
  set S0 : ℝ := (triWeight t : ℝ)
  set S1 : ℝ := (triWeight (t + 1) : ℝ)
  set γ : ℝ := ((t + 2 : ℕ) : ℝ) / S1
  have hS1_pos : 0 < S1 := by
    dsimp [S1]
    exact_mod_cast triWeight_pos (t + 1)
  have hS1_eq : S1 = S0 + ((t + 2 : ℕ) : ℝ) := by
    dsimp [S0, S1]
    exact_mod_cast triWeight_succ t
  have h1mγ : 1 - γ = S0 / S1 := by
    dsimp [γ]
    field_simp [hS1_pos.ne']
    linarith
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : γ ≤ 1 := by
    dsimp [γ]
    rw [div_le_one hS1_pos]
    have : (0 : ℝ) ≤ S0 := by positivity
    linarith
  have hXsucc' : Xnext = (1 - γ) • Xt + γ • Y := by rw [hXsucc, h1mγ]
  have hXt1 : IsSpectraplex Xnext := hXsucc' ▸ isSpectraplex_convex_comb hXt hY hγ0 hγ1
  have hlin : (penalizedTheta G - penalizedObj G Xt) - δ ≤
      matInner (penalizedGrad G Xt) (Y - Xt) := by
    have hsup : penalizedTheta G ≤
        penalizedObj G Xt + matInner (penalizedGrad G Xt) (Y - Xt) + δ := by
      refine csSup_le ⟨_, _, isSpectraplex_inv_smul_one hn, rfl⟩ ?_
      rintro _ ⟨Z, hZ, rfl⟩
      have hconc := penalizedObj_sub_le_matInner G Xt Z
      have hlmo := hLMO Z hZ
      have hsub1 := matInner_sub_right (penalizedGrad G Xt) Z Xt
      have hsub2 := matInner_sub_right (penalizedGrad G Xt) Y Xt
      linarith
    linarith
  have hquad := penalizedObj_convex_comb G Xt Y γ
  rw [← hXsucc'] at hquad
  have hcurv := penaltyQuad_sub_le G hXt hY
  have hstep_gap : penalizedTheta G - penalizedObj G Xnext ≤
      (1 - γ) * (penalizedTheta G - penalizedObj G Xt) + γ * δ +
        γ ^ 2 * (4 * (penaltyCoeff n : ℝ)) := by
    nlinarith [sq_nonneg γ]
  have hγS1 : γ * S1 = ((t + 2 : ℕ) : ℝ) := div_mul_cancel₀ _ hS1_pos.ne'
  have h1mγS1 : (1 - γ) * S1 = S0 := by rw [h1mγ, div_mul_cancel₀ _ hS1_pos.ne']
  have hγ2S1 : γ ^ 2 * S1 ≤ 2 := triWeight_step_quad_le t
  refine ⟨hXt1, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hstep_gap hS1_pos.le
  have h2 : S1 * ((1 - γ) * (penalizedTheta G - penalizedObj G Xt) + γ * δ +
        γ ^ 2 * (4 * (penaltyCoeff n : ℝ))) =
      ((1 - γ) * S1) * (penalizedTheta G - penalizedObj G Xt) + (γ * S1) * δ +
        (γ ^ 2 * S1) * (4 * (penaltyCoeff n : ℝ)) := by ring
  rw [h2, h1mγS1, hγS1] at h1
  have hlam0 : (0 : ℝ) ≤ penaltyCoeff n := by positivity
  nlinarith

private theorem frankWolfe_final_arith {n : ℕ} (hn : 1 ≤ n) {h0 : ℝ} (h0_le : h0 ≤ (n : ℝ)) :
    let T := fwSteps n
    h0 + ((triWeight T : ℝ) - 1) * (1 / (4 * (n : ℝ) ^ 2)) +
        (T : ℝ) * (8 * (penaltyCoeff n : ℝ)) <
      (triWeight T : ℝ) * (1 / (2 * (n : ℝ) ^ 2)) := by
  intro T
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hST_ge : (T : ℝ) ^ 2 / 2 < (triWeight T : ℝ) := by
    have hnat : T ^ 2 < 2 * triWeight T := by
      rw [two_mul_triWeight]
      nlinarith
    have hR : (T : ℝ) ^ 2 < 2 * (triWeight T : ℝ) := by exact_mod_cast hnat
    exact (div_lt_iff₀' (by norm_num : (0 : ℝ) < 2)).2 hR
  have h1 : (triWeight T : ℝ) * (1 / (2 * (n : ℝ) ^ 2)) -
      ((triWeight T : ℝ) - 1) * (1 / (4 * (n : ℝ) ^ 2)) =
      ((triWeight T : ℝ) + 1) * (1 / (4 * (n : ℝ) ^ 2)) := by ring
  have hTval : (T : ℝ) = 512 * (n : ℝ) ^ 6 := by
    dsimp [T, fwSteps]
    push_cast
    ring
  have hlamval : (penaltyCoeff n : ℝ) = 4 * (n : ℝ) ^ 4 := by
    unfold penaltyCoeff
    push_cast
    ring
  have hST_lb : (512 * (n : ℝ) ^ 6) ^ 2 / 2 < (triWeight T : ℝ) := by
    rwa [hTval] at hST_ge
  have hrhs_lb : 32768 * (n : ℝ) ^ 10 <
      ((triWeight T : ℝ) + 1) * (1 / (4 * (n : ℝ) ^ 2)) := by
    rw [mul_one_div, lt_div_iff₀ (by positivity)]
    nlinarith [pow_pos (by exact_mod_cast hn : (0 : ℝ) < n) 10]
  have hn_le_n10 : (n : ℝ) ≤ (n : ℝ) ^ 10 := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 9 := one_le_pow₀ hn1
    nlinarith
  have h2 : h0 + (T : ℝ) * (8 * (penaltyCoeff n : ℝ)) <
      ((triWeight T : ℝ) + 1) * (1 / (4 * (n : ℝ) ^ 2)) := by
    rw [hTval, hlamval]
    linarith
  linarith

/-- **Frank–Wolfe convergence for `penalizedObj`** (cf. [FrankWolfe1956]): starting from
`X 0 = (1 / n) • 1` and taking triangular-weighted steps
`X (t + 1) = (S_t / S_{t+1}) • X t + ((t + 2) / S_{t+1}) • Y_{t+1}` with
`δ = 1 / (4 n^2)` approximate LMO matrices `Y_{t+1}`, after `T = fwSteps n = 512 n^6` steps we
have `IsSpectraplex (X T)` and `penalizedTheta G - penalizedObj G (X T) < 1 / (2 * n ^ 2)`. -/
theorem frankWolfe_gap_lt {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (X : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hX0 : X 0 = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hstep : ∀ t < fwSteps n, ∃ Y : Matrix (Fin n) (Fin n) ℝ,
      IsSpectraplex Y ∧
      (∀ Z : Matrix (Fin n) (Fin n) ℝ, IsSpectraplex Z →
        matInner (penalizedGrad G (X t)) Z - matInner (penalizedGrad G (X t)) Y ≤
          1 / (4 * (n : ℝ) ^ 2)) ∧
      X (t + 1) = ((triWeight t : ℝ) / (triWeight (t + 1) : ℝ)) • X t +
        (((t + 2 : ℕ) : ℝ) / (triWeight (t + 1) : ℝ)) • Y) :
    IsSpectraplex (X (fwSteps n)) ∧
      penalizedTheta G - penalizedObj G (X (fwSteps n)) < 1 / (2 * (n : ℝ) ^ 2) := by
  let δ : ℝ := 1 / (4 * (n : ℝ) ^ 2)
  let h : ℕ → ℝ := fun t => penalizedTheta G - penalizedObj G (X t)
  have hinv : ∀ t ≤ fwSteps n,
      IsSpectraplex (X t) ∧
        (triWeight t : ℝ) * h t ≤
          h 0 + ((triWeight t : ℝ) - 1) * δ + (t : ℝ) * (8 * (penaltyCoeff n : ℝ)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨hX0 ▸ isSpectraplex_inv_smul_one hn, ?_⟩
      simp [triWeight]
    | succ t ih =>
      intro ht
      obtain ⟨hXt, hprev⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨Y, hY, hLMO, hXsucc⟩ := hstep t (Nat.lt_of_succ_le ht)
      obtain ⟨hXt1, hmul⟩ := frankWolfe_step_recurrence hn G hXt hY hLMO hXsucc
      have hS1_eq : (triWeight (t + 1) : ℝ) = (triWeight t : ℝ) + ((t + 2 : ℕ) : ℝ) := by
        exact_mod_cast triWeight_succ t
      have hδeq : ((triWeight t : ℝ) - 1) * δ + ((t + 2 : ℕ) : ℝ) * δ =
          ((triWeight (t + 1) : ℝ) - 1) * δ := by
        rw [hS1_eq]
        ring
      have hteq : (t : ℝ) * (8 * (penaltyCoeff n : ℝ)) + 8 * (penaltyCoeff n : ℝ) =
          ((t + 1 : ℕ) : ℝ) * (8 * (penaltyCoeff n : ℝ)) := by
        push_cast
        ring
      exact ⟨hXt1, by linarith⟩
  obtain ⟨hXT, hbound⟩ := hinv (fwSteps n) le_rfl
  refine ⟨hXT, ?_⟩
  have h0_le : h 0 ≤ (n : ℝ) := by
    have hcol : G.Colorable n := ⟨SimpleGraph.Coloring.mk id fun h => h.ne⟩
    have hth := penalizedTheta_le_colorable hcol
    have hX0_obj : penalizedObj G (X 0) = 1 := hX0 ▸ penalizedObj_inv_smul_one hn G
    dsimp [h]
    linarith
  have hST_pos : (0 : ℝ) < triWeight (fwSteps n) := by exact_mod_cast triWeight_pos (fwSteps n)
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hbound (frankWolfe_final_arith hn h0_le)) hST_pos.le

end Cslib.Circuits.Monotone.Tardos
