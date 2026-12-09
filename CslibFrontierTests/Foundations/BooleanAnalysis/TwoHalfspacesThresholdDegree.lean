/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.TwoHalfspacesThresholdDegree
import Mathlib.Tactic.NormNum

/-!
# Tests for threshold degree of the intersection of two halfspaces

Concrete instantiations and non-vacuity witnesses for
`CslibFrontier.Foundations.BooleanAnalysis.TwoHalfspacesThresholdDegree`:

* Beigel–Reingold–Spielman / Newman `O(log W)` rational-approximation and PTF upper bounds on
  concrete 3-bit integer-weight halfspaces (`hasRationalApprox_ltfEval`, `isPTF_and_ltfEval`,
  `isPTF_and_ltfEval_min`, `isPTF_all_ltfEval`), together with concrete inputs separating `true`
  and `false`;
* Sherstov's one-way rational-approximation necessity lemma and two-factor converse
  (`hasRationalApprox_or_of_isPTF_and`, `isPTF_and_of_hasRationalApprox`);
* Newman's univariate lower bound and tight `Θ(log n)` bounds on `majority n ∧ majority n`
  at concrete sizes `n = 1` and `n = 83521` (`289 ^ 2`);
* concrete evaluations and simultaneous upper/lower bounds on `dyadicBlockHalfspace` and
  `twoHalfspacesFin` at `(d = 1, L = 21, N = 88)` and `(d = 2, L = 41, N = 252)`;
* pattern-matrix discrepancy (`≤ 1 / 4` at `d = 1`) and weakly unbounded-error / bounded-error
  public-coin and private-coin randomized communication lower bounds.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.Foundations.BooleanAnalysis.TwoHalfspacesThresholdDegree

open Cslib Cslib.BitString Cslib.Circuits.Boolean.WeightedThreshold Cslib.Communication Finset

/-! ### Part 1: Concrete Beigel–Reingold–Spielman / Newman upper bounds -/

-- Non-vacuity: concrete 3-bit two-halfspace intersection takes both `true` and `false`,
-- and satisfies the BRS / Newman rational-approximation and PTF upper bounds.
example :
    let w1 : Fin 3 → ℤ := ![1, 2, -1]
    let w2 : Fin 3 → ℤ := ![-1, 1, 2]
    let w3 : Fin 3 → ℤ := ![2, -1, 1]
    ((ltfEval (fun i => (w1 i : ℝ)) (1 : ℤ) (fun _ => true) &&
      ltfEval (fun i => (w2 i : ℝ)) (1 : ℤ) (fun _ => true)) = true) ∧
    ((ltfEval (fun i => (w1 i : ℝ)) (1 : ℤ) (fun _ => false) &&
      ltfEval (fun i => (w2 i : ℝ)) (1 : ℤ) (fun _ => false)) = false) ∧
    HasRationalApprox 8 (2 / (3 : ℝ) ^ 2) (ltfEval (fun i => (w1 i : ℝ)) (1 : ℤ)) ∧
    IsPTF 16 (fun x : Fin 3 → Bool =>
      ltfEval (fun i => (w1 i : ℝ)) (1 : ℤ) x &&
      ltfEval (fun i => (w2 i : ℝ)) (1 : ℤ) x) ∧
    IsPTF 3 (fun x : Fin 3 → Bool =>
      ltfEval (fun i => (w1 i : ℝ)) (1 : ℤ) x &&
      ltfEval (fun i => (w2 i : ℝ)) (1 : ℤ) x) ∧
    IsPTF 24 (fun x : Fin 3 → Bool =>
      decide (∀ r : Fin 3,
        ltfEval (fun i => ((![w1, w2, w3] r) i : ℝ))
          ((![(1 : ℤ), 1, 1] r : ℤ) : ℝ) x = true)) := by
  intro w1 w2 w3
  have hm1 (x : Fin 3 → Bool) : |2 * (∑ i : Fin 3, w1 i * (x i).toNat - 1) + 1| ≤ 2 ^ 3 := by
    rw [Fin.sum_univ_three]
    simp only [w1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
  have hm2 (x : Fin 3 → Bool) : |2 * (∑ i : Fin 3, w2 i * (x i).toNat - 1) + 1| ≤ 2 ^ 3 := by
    rw [Fin.sum_univ_three]
    simp only [w2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
  have hm3 (x : Fin 3 → Bool) : |2 * (∑ i : Fin 3, w3 i * (x i).toNat - 1) + 1| ≤ 2 ^ 3 := by
    rw [Fin.sum_univ_three]
    simp only [w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
  refine ⟨?_, ?_, hasRationalApprox_ltfEval w1 1 3 1 hm1,
    isPTF_and_ltfEval w1 w2 1 1 3 hm1 hm2,
    by simpa [Fintype.card_fin] using isPTF_and_ltfEval_min w1 w2 1 1 3 hm1 hm2, ?_⟩
  · simp only [ltfEval, Fin.sum_univ_three, w1, w2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Bool.toNat_true, Nat.cast_one, mul_one, Int.cast_one, Int.cast_ofNat,
      Int.cast_neg]
    norm_num
  · simp only [ltfEval, Fin.sum_univ_three, Bool.toNat_false, Nat.cast_zero, mul_zero,
      Int.cast_one]
    norm_num
  · refine isPTF_all_ltfEval (by decide : 1 ≤ 3) ![w1, w2, w3] ![1, 1, 1] 3 1 (by decide) ?_
    intro r x
    fin_cases r
    · exact hm1 x
    · exact hm2 x
    · exact hm3 x

/-! ### Parts 2 & 3: One-way rational-approximation lemma and `MAJ_n ∧ MAJ_n = Θ(log n)` -/

-- Concrete non-vacuity for `MAJ_1 ∧ MAJ_1` (`d = 0`, `289 ^ 0 = 1 ≤ 1`): `¬ IsPTF 0` and UB.
example :
    ¬ IsPTF 0 (fun z : Fin 1 ⊕ Fin 1 → Bool =>
        majority 1 (z ∘ Sum.inl) && majority 1 (z ∘ Sum.inr)) ∧
    IsPTF (4 * (Nat.clog 2 3 + 1)) (fun z : Fin 1 ⊕ Fin 1 → Bool =>
        majority 1 (z ∘ Sum.inl) && majority 1 (z ∘ Sum.inr)) :=
  ⟨not_isPTF_and_majority_of_pow_le (n := 1) (d := 0) (by decide),
   isPTF_and_majority 1⟩

-- Concrete super-linear separation for `MAJ_{83521} ∧ MAJ_{83521}` (`289 ^ 2 = 83521`):
-- `¬ IsPTF 1` while BRS gives `IsPTF 76` (`4 * (Nat.clog 2 167043 + 1) = 76`).
example :
    ¬ HasRationalApprox 1 (4 / 5) (majority 83521) ∧
    ¬ IsPTF 1 (fun z : Fin 83521 ⊕ Fin 83521 → Bool =>
        majority 83521 (z ∘ Sum.inl) && majority 83521 (z ∘ Sum.inr)) ∧
    IsPTF (4 * (Nat.clog 2 (2 * 83521 + 1) + 1)) (fun z : Fin 83521 ⊕ Fin 83521 → Bool =>
        majority 83521 (z ∘ Sum.inl) && majority 83521 (z ∘ Sum.inr)) :=
  ⟨not_hasRationalApprox_majority_of_pow_le (n := 83521) (d := 1) (by decide),
   not_isPTF_and_majority_of_pow_le (n := 83521) (d := 1) (by decide),
   isPTF_and_majority 83521⟩

/-! ### Part 4: Concrete evaluations and `Θ(√N)` / `Ω(min(√N, log W))` bounds -/

-- Non-vacuity: `dyadicBlockHalfspace 2 1` takes both `true` and `false` on concrete inputs.
example :
    dyadicBlockHalfspace 2 1 (Sum.elim (fun _ => true) (fun _ => false)) = true ∧
    dyadicBlockHalfspace 2 1 (Sum.elim (fun _ => false) (fun _ => true)) = false := by
  constructor
  · simp only [dyadicBlockHalfspace, ltfEval, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      dyadicBlockWeights, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, mul_one,
      mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, Int.cast_one, Int.cast_ofNat]
    norm_num
  · simp only [dyadicBlockHalfspace, ltfEval, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      dyadicBlockWeights, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, mul_one,
      mul_zero, Finset.sum_const_zero, zero_add, Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
    norm_num

-- Concrete lower/upper instantiation at `d = 1, L = 21, N = 88`: `deg_± > 1` and BRS `deg_± ≤ 100`
-- (both halves beat the trivial ceiling `N` starting at `d = 2, N = 252` below, `180 < 252`).
example :
    ¬ HasRationalApprox 1 (4 / 5) (dyadicBlockHalfspace 21 1) ∧
    ¬ IsPTF 1 (twoHalfspacesFin 88 21 1) ∧
    IsPTF (4 * (21 + Nat.clog 2 5 + 1)) (twoHalfspacesFin 88 21 1) :=
  ⟨not_hasRationalApprox_dyadicBlockHalfspace (L := 21) (d := 1) (by decide),
   not_isPTF_twoHalfspacesFin (N := 88) (L := 21) (d := 1) (by decide) (by decide),
   isPTF_twoHalfspacesFin (N := 88) (L := 21) (d := 1) (by decide)⟩

-- Concrete simultaneous non-trivial witness at `d = 2, L = 41, N = 252, W = 2 ^ 41`:
-- `deg_± > 2` and BRS upper bound `deg_± ≤ 180 < N = 252`.
example :
    ∃ a₁ a₂ : Fin 252 → ℤ,
      (∀ i, |a₁ i| ≤ ((2 ^ 41 : ℕ) : ℤ) ∧ |a₂ i| ≤ ((2 ^ 41 : ℕ) : ℤ)) ∧
      ¬ IsPTF 2 (fun x =>
          ltfEval (fun i => (a₁ i : ℝ)) 0 x && ltfEval (fun i => (a₂ i : ℝ)) 0 x) ∧
      IsPTF (4 * (41 + Nat.clog 2 7 + 1)) (fun x =>
          ltfEval (fun i => (a₁ i : ℝ)) 0 x && ltfEval (fun i => (a₂ i : ℝ)) 0 x) :=
  exists_two_ltfEval_threshold_degree_bounds (N := 252) (W := 2 ^ 41) (d := 2)
    (by decide) le_rfl

/-! ### Part 5: Pattern-matrix discrepancy and randomized communication lower bounds -/

example :
    ∃ ν : PMF ((Fin 88 → Fin 4 → Bool) × ((Fin 88 → Fin 4) × (Fin 88 → Bool))),
      discrepancy ν (patternFun 88 4 (twoHalfspacesFin 88 21 1)) ≤ 1 / (2 : ℝ) ^ 2 :=
  exists_discrepancy_patternFun_twoHalfspacesFin_le (N := 88) (L := 21) (d := 1)
    (by decide) (by decide)

example :
    ((2 : ℕ) : ℕ∞) ≤ PublicCoin.ecomplexityFun (1 / 3)
        (patternFun 252 4 (twoHalfspacesFin 252 41 2)) ∧
    ((2 : ℕ) : ℕ∞) ≤ PrivateCoin.ecomplexityFun (1 / 3)
        (patternFun 252 4 (twoHalfspacesFin 252 41 2)) :=
  ⟨publicCoin_ecomplexityFun_patternFun_twoHalfspacesFin_ge (N := 252) (L := 41) (d := 2)
      (by decide) (by decide),
   privateCoin_ecomplexityFun_patternFun_twoHalfspacesFin_ge (N := 252) (L := 41) (d := 2)
      (by decide) (by decide)⟩

end CslibFrontierTests.Foundations.BooleanAnalysis.TwoHalfspacesThresholdDegree
