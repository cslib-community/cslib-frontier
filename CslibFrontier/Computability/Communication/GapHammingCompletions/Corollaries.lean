/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.FactorizationNorm
public import CslibFrontier.Computability.Communication.GapHamming.LowerBound
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Communication.GapHammingCompletions.TraceNormBounds
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Completion, Deterministic Communication, and Matrix-Rank Corollaries

This module derives direct corollaries of the exponential trace-norm and `γ₂` lower bounds in
`GapHammingCompletions.TraceNormBounds`, isolating the `Matrix.Rank` and `Matrix.Spectrum`
dependencies:

* Direct `2 ^ (n / 400)` (`signMatrix`) and `2 ^ (n / 500)` (`communicationMatrix`) trace-norm and
  `γ₂` lower bounds for every total Boolean completion `f` of `GapHammingRel n g` (`0 ≤ g ≤ n / 4`);
* Linear deterministic communication complexity lower bound `n ≤ 200 * p.depth` for every
  deterministic protocol `p` solving `GapHammingRel n g` (`0 ≤ g ≤ n / 4`, `n ≥ 1000`);
* Cauchy–Schwarz trace-norm–rank–Frobenius inequality `‖M‖_tr ^ 2 ≤ M.rank * ∑_{x, y} M x y ^ 2`
  (`traceNorm_sq_le_rank_mul_sum_sq`) and resulting `2 ^ (n / 200)` matrix-rank lower bounds for
  `K`-bounded real completions and total Boolean completions of `GapHammingRel n g`.

## Main results

* `Cslib.Communication.two_rpow_le_traceNorm_div_signMatrix_of_gapHammingRel`,
  `Cslib.Communication.two_rpow_le_gamma2Norm_signMatrix_of_gapHammingRel`,
  `Cslib.Communication.two_rpow_le_traceNorm_div_communicationMatrix_of_gapHammingRel`,
  `Cslib.Communication.two_rpow_le_gamma2Norm_communicationMatrix_of_gapHammingRel`: exponential
  trace-norm and `γ₂` lower bounds for total Boolean completions.
* `Cslib.Communication.Protocol.depth_ge_of_solves_gapHammingRel`: `n ≤ 200 * p.depth`
  deterministic communication lower bound.
* `Cslib.Communication.traceNorm_sq_le_rank_mul_sum_sq`,
  `Cslib.Communication.two_rpow_le_mul_rank_of_gapHamming_pmOne_bounded`,
  `Cslib.Communication.two_rpow_le_rank_signMatrix_of_gapHammingRel`: `2 ^ (n / 200)` matrix-rank
  lower bounds.

## References

* [K. Hosseini, *Complex-Analytic Lower Bounds for Completions of Gap
  Hamming*][Hosseini2026GapHamming], ECCC TR26-344 (Nov. 2026)
* [N. Linial and A. Shraibman, *Lower Bounds in Communication Complexity Based on Factorization
  Norms*][LinialShraibman2009]
-/

public section

namespace Cslib.Communication

open Finset Matrix BitString
open scoped BigOperators MatrixOrder ComplexOrder

/-- Direct `2 ^ (n / 400)` normalized trace-norm lower bound for the sign matrix of every total
Boolean completion `f` of `GapHammingRel n g` (`0 ≤ g ≤ n / 4`, `n ≥ 1000`). -/
theorem two_rpow_le_traceNorm_div_signMatrix_of_gapHammingRel {n : ℕ} {g : ℝ}
    (hn : 1000 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {f : BitString n → BitString n → Bool}
    (hf : ∀ x y, GapHammingRel n g x y (f x y)) :
    (2 : ℝ) ^ ((n : ℝ) / 400) ≤
      ((signMatrix ℝ f).map Complex.ofReal).traceNorm / (2 : ℝ) ^ n :=
  two_rpow_le_traceNorm_div_of_gapHamming_pmOne hn hg0 hg
    (fun x y h => by simp [signMatrix_apply, (hf x y).1 h])
    (fun x y h => by simp [signMatrix_apply, (hf x y).2 h])

/-- Direct `2 ^ (n / 400)` factorization-norm `γ₂` lower bound for the sign matrix of every total
Boolean completion `f` of `GapHammingRel n g` (`0 ≤ g ≤ n / 4`, `n ≥ 1000`). -/
theorem two_rpow_le_gamma2Norm_signMatrix_of_gapHammingRel {n : ℕ} {g : ℝ}
    (hn : 1000 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {f : BitString n → BitString n → Bool}
    (hf : ∀ x y, GapHammingRel n g x y (f x y)) :
    (2 : ℝ) ^ ((n : ℝ) / 400) ≤ gamma2Norm (signMatrix ℝ f) :=
  two_rpow_le_gamma2Norm_of_gapHamming_pmOne hn hg0 hg
    (fun x y h => by simp [signMatrix_apply, (hf x y).1 h])
    (fun x y h => by simp [signMatrix_apply, (hf x y).2 h])

/-- Direct `2 ^ (n / 500)` normalized trace-norm lower bound for the `{0, 1}` communication matrix
of every total Boolean completion `f` of `GapHammingRel n g` (`0 ≤ g ≤ n / 4`, `n ≥ 1500`). -/
theorem two_rpow_le_traceNorm_div_communicationMatrix_of_gapHammingRel {n : ℕ} {g : ℝ}
    (hn : 1500 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {f : BitString n → BitString n → Bool}
    (hf : ∀ x y, GapHammingRel n g x y (f x y)) :
    (2 : ℝ) ^ ((n : ℝ) / 500) ≤
      ((communicationMatrix ℝ f).map Complex.ofReal).traceNorm / (2 : ℝ) ^ n :=
  two_rpow_le_traceNorm_div_of_gapHamming_zeroOne hn hg0 hg
    (fun x y h => by simp [communicationMatrix_apply, (hf x y).1 h])
    (fun x y h => by simp [communicationMatrix_apply, (hf x y).2 h])

/-- Direct `2 ^ (n / 500)` factorization-norm `γ₂` lower bound for the `{0, 1}` communication matrix
of every total Boolean completion `f` of `GapHammingRel n g` (`0 ≤ g ≤ n / 4`, `n ≥ 1500`). -/
theorem two_rpow_le_gamma2Norm_communicationMatrix_of_gapHammingRel {n : ℕ} {g : ℝ}
    (hn : 1500 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {f : BitString n → BitString n → Bool}
    (hf : ∀ x y, GapHammingRel n g x y (f x y)) :
    (2 : ℝ) ^ ((n : ℝ) / 500) ≤ gamma2Norm (communicationMatrix ℝ f) :=
  two_rpow_le_gamma2Norm_of_gapHamming_zeroOne hn hg0 hg
    (fun x y h => by simp [communicationMatrix_apply, (hf x y).1 h])
    (fun x y h => by simp [communicationMatrix_apply, (hf x y).2 h])

/-- **Linear deterministic communication complexity lower bound for linear-gap Hamming**: every
deterministic protocol `p` solving `GapHammingRel n g` at any gap `0 ≤ g ≤ n / 4` (`n ≥ 1000`)
requires `n ≤ 200 * p.depth` bits of communication (in contrast to `R_{1/3}(GHD_{n, n/4}) = O(1)`).
-/
theorem Protocol.depth_ge_of_solves_gapHammingRel {n : ℕ} {g : ℝ}
    (hn : 1000 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    (p : Protocol (BitString n) (BitString n) Bool)
    (hp : ∀ x y, GapHammingRel n g x y (p.run x y)) :
    n ≤ 200 * p.depth := by
  have hlb := two_rpow_le_gamma2Norm_signMatrix_of_gapHammingRel hn hg0 hg hp
  have h1 := gamma2Norm_le (Protocol.hasFactorNorm_sqrt_two_pow_depth p)
  have hexp : (n : ℝ) / 400 * Real.log 2 ≤ (p.depth : ℝ) / 2 * Real.log 2 := by
    real_log [hlb.trans h1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact Nat.cast_le.mp (by cast_nlinarith : (n : ℝ) ≤ ((200 * p.depth : ℕ) : ℝ))

/-- **Cauchy–Schwarz trace-norm–rank–Frobenius inequality**: for any real square matrix
`M : Matrix α α ℝ`, `‖M‖_tr ^ 2 ≤ M.rank * ∑ x, ∑ y, M x y ^ 2`. -/
theorem traceNorm_sq_le_rank_mul_sum_sq {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) :
    ((M.map Complex.ofReal).traceNorm) ^ 2 ≤
      (M.rank : ℝ) * ∑ x : α, ∑ y : α, M x y ^ 2 := by
  let A : Matrix α α ℂ := M.map Complex.ofReal
  let H : Matrix α α ℂ := CFC.sqrt (Aᴴ * A)
  have hH_psd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  have hH_herm : H.IsHermitian := hH_psd.isHermitian
  have hH_rank : H.rank = M.rank := by
    obtain ⟨U, hU, hUA⟩ := A.exists_unitary_polar
    have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
    have hHA : H = Uᴴ * A := by
      rw [← hUA, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    have hrankA : H.rank = A.rank := le_antisymm
      (hHA ▸ Matrix.rank_mul_le_right Uᴴ A)
      (hUA ▸ Matrix.rank_mul_le_right U H)
    have hmap : A.rank = M.rank := Matrix.rank_map_of_field Complex.ofRealHom M
    exact hrankA.trans hmap
  let ev : α → ℝ := hH_herm.eigenvalues
  have htr_eq : A.traceNorm = ∑ i : α, ev i := by
    unfold Matrix.traceNorm
    change H.trace.re = ∑ i : α, ev i
    rw [hH_herm.trace_eq_sum_eigenvalues, Complex.re_sum]
    refine sum_congr rfl fun i _ => Complex.ofReal_re (ev i)
  have hHH_eq : H * H = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self (Aᴴ * A) (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have hsq_eq : ∑ i : α, ev i ^ 2 = ∑ x : α, ∑ y : α, M x y ^ 2 := by
    have h1 : (H * H).trace.re = ∑ i : α, ev i ^ 2 := by
      let U := hH_herm.eigenvectorUnitary
      let D : Matrix α α ℂ := Matrix.diagonal (RCLike.ofReal ∘ ev)
      have hspec : H = (Unitary.conjStarAlgAut ℂ (Matrix α α ℂ) U) D := hH_herm.spectral_theorem
      have hsq : H * H = (Unitary.conjStarAlgAut ℂ (Matrix α α ℂ) U) (D * D) := by
        rw [hspec, map_mul]
      rw [hsq, Unitary.conjStarAlgAut_apply]
      have htr :
          ((U : Matrix α α ℂ) * (D * D) * star (U : Matrix α α ℂ)).trace = (D * D).trace := by
        rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
      rw [htr]
      have hDD : D * D = Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) := by
        simp only [D, Matrix.diagonal_mul_diagonal, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal]
        congr 1
        funext i
        push_cast
        ring
      rw [hDD, Matrix.trace_diagonal, Complex.re_sum]
      exact sum_congr rfl fun i _ => Complex.ofReal_re (ev i ^ 2)
    have h2 : (Aᴴ * A).trace.re = ∑ x : α, ∑ y : α, M x y ^ 2 := by
      sum_ring [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A,
        Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, Complex.re_sum,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [← h1, hHH_eq, h2]
  let S : Finset α := univ.filter fun i => ev i ≠ 0
  have hS_sum : ∑ i : α, ev i = ∑ i ∈ S, ev i := by
    symm
    refine Finset.sum_subset (subset_univ S) fun i _ hi => ?_
    simp only [S, mem_filter, mem_univ, true_and, not_not] at hi
    exact hi
  have hS_card : S.card = M.rank := by
    rw [← hH_rank, hH_herm.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hcs : (∑ i ∈ S, ev i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ev i ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsub : ∑ i ∈ S, ev i ^ 2 ≤ ∑ i : α, ev i ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg (ev i)
  calc (A.traceNorm) ^ 2
      = (∑ i ∈ S, ev i) ^ 2 := by rw [htr_eq, hS_sum]
    _ ≤ (S.card : ℝ) * ∑ i ∈ S, ev i ^ 2 := hcs
    _ ≤ (S.card : ℝ) * ∑ i : α, ev i ^ 2 :=
        mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
    _ = (M.rank : ℝ) * ∑ x : α, ∑ y : α, M x y ^ 2 := by rw [hS_card, hsq_eq]

/-- **Exponential matrix-rank lower bound for bounded-entry real completions of Gap Hamming**:
if `M` is any real completion equal to `-1` on `hammingDist x y ≤ n / 2 - g` and `1` on
`n / 2 + g ≤ hammingDist x y` (`0 ≤ g ≤ n / 4`, `n ≥ 1000`) whose entries satisfy `|M x y| ≤ K`
everywhere, then `2 ^ (n / 200) ≤ K ^ 2 * M.rank`. -/
theorem two_rpow_le_mul_rank_of_gapHamming_pmOne_bounded {n : ℕ} {g K : ℝ}
    (hn : 1000 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {M : Matrix (BitString n) (BitString n) ℝ}
    (hM1 : ∀ x y, (hammingDist x y : ℝ) ≤ (n : ℝ) / 2 - g → M x y = -1)
    (hM2 : ∀ x y, (n : ℝ) / 2 + g ≤ (hammingDist x y : ℝ) → M x y = 1)
    (hbd : ∀ x y, |M x y| ≤ K) :
    (2 : ℝ) ^ ((n : ℝ) / 200) ≤ K ^ 2 * (M.rank : ℝ) := by
  have htr := two_rpow_le_traceNorm_div_of_gapHamming_pmOne hn hg0 hg hM1 hM2
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have htr_mul : (2 : ℝ) ^ ((n : ℝ) / 400) * (2 : ℝ) ^ n ≤ (M.map Complex.ofReal).traceNorm :=
    (le_div_iff₀ h2n_pos).mp htr
  have hsq : ((2 : ℝ) ^ ((n : ℝ) / 400) * (2 : ℝ) ^ n) ^ 2 ≤
      ((M.map Complex.ofReal).traceNorm) ^ 2 :=
    pow_le_pow_left₀ (by positivity) htr_mul 2
  have hfro : ∑ x : BitString n, ∑ y : BitString n, M x y ^ 2 ≤ K ^ 2 * ((2 : ℝ) ^ n) ^ 2 := by
    calc ∑ x : BitString n, ∑ y : BitString n, M x y ^ 2
        ≤ ∑ _x : BitString n, ∑ _y : BitString n, K ^ 2 := by
          refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
          rw [← sq_abs (M x y)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbd x y) 2
      _ = K ^ 2 * ((2 : ℝ) ^ n) ^ 2 := by
          simp only [sum_const, card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat]
          ring
  have hcomb : ((2 : ℝ) ^ ((n : ℝ) / 400) * (2 : ℝ) ^ n) ^ 2 ≤
      (K ^ 2 * (M.rank : ℝ)) * ((2 : ℝ) ^ n) ^ 2 := by
    calc ((2 : ℝ) ^ ((n : ℝ) / 400) * (2 : ℝ) ^ n) ^ 2
        ≤ ((M.map Complex.ofReal).traceNorm) ^ 2 := hsq
      _ ≤ (M.rank : ℝ) * ∑ x : BitString n, ∑ y : BitString n, M x y ^ 2 :=
          traceNorm_sq_le_rank_mul_sum_sq M
      _ ≤ (M.rank : ℝ) * (K ^ 2 * ((2 : ℝ) ^ n) ^ 2) :=
          mul_le_mul_of_nonneg_left hfro (Nat.cast_nonneg _)
      _ = (K ^ 2 * (M.rank : ℝ)) * ((2 : ℝ) ^ n) ^ 2 := by ring
  have hlhs : ((2 : ℝ) ^ ((n : ℝ) / 400) * (2 : ℝ) ^ n) ^ 2 =
      (2 : ℝ) ^ ((n : ℝ) / 200) * ((2 : ℝ) ^ n) ^ 2 := by real_log
  rw [hlhs] at hcomb
  exact le_of_mul_le_mul_right hcomb (by positivity)

/-- **Exponential real matrix-rank lower bound for every total Boolean completion of Gap Hamming**:
every total Boolean completion `f` of `GapHammingRel n g` (`0 ≤ g ≤ n / 4`, `n ≥ 1000`) satisfies
`2 ^ (n / 200) ≤ (signMatrix ℝ f).rank`. -/
theorem two_rpow_le_rank_signMatrix_of_gapHammingRel {n : ℕ} {g : ℝ}
    (hn : 1000 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {f : BitString n → BitString n → Bool}
    (hf : ∀ x y, GapHammingRel n g x y (f x y)) :
    (2 : ℝ) ^ ((n : ℝ) / 200) ≤ ((signMatrix ℝ f).rank : ℝ) := by
  have h := two_rpow_le_mul_rank_of_gapHamming_pmOne_bounded hn hg0 hg
    (M := signMatrix ℝ f) (K := 1)
    (fun x y h => by simp [signMatrix_apply, (hf x y).1 h])
    (fun x y h => by simp [signMatrix_apply, (hf x y).2 h])
    (fun x y => by
      simp only [signMatrix_apply]
      split_ifs <;> norm_num)
  simpa only [one_pow, one_mul] using h

end Cslib.Communication
