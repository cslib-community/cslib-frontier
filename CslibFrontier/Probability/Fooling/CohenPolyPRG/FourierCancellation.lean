/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.BooleanAnalysis.MajorityFourier
import CslibFrontier.Foundations.BooleanAnalysis.PolynomialCorrelation
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed Level-`k` Fourier Cancellation Bounds for Low-Degree `𝔽₂`-Polynomials

This module derives level-wise signed Fourier cancellation bounds for low-degree `ZMod 2`
polynomials from the exponential `XOR ∘ MAJ` correlation bound of Chattopadhyay, Hatami, Lee,
Lovett, Tal, and Viola ([CHLLTV2026], formalized in
`CslibFrontier.Foundations.BooleanAnalysis.PolynomialCorrelation`), providing the core Fourier
engine behind Gil Cohen's expander-walk and polarizing-walk fooling theorems ([Cohen2026PolyPRG]):

1. **Affine and additive invariance of `lowDegree (ZMod 2)`:**
   Substituting any `ZMod 2`-affine map `x i = xor (c i) (parityOn (A i) w)` (and in particular any
   `AddMonoidHom` `BitString m →+ BitString n`, restriction, or disjoint-block parity involution)
   preserves `lowDegree (ZMod 2) · d` (`comp_affine_mem_lowDegree`, `comp_addHom_mem_lowDegree`).
2. **Disjoint-block signed level-`k` cancellation (`abs_sum_disjoint_fourierCoeff_polySign_le`):**
   Embedding `k` pairwise disjoint coordinate blocks `B₀, …, B_{k-1} ⊆ Fin n` into the `k` blocks
   of `xorMajority k (2 * m + 1)`, dividing by the singleton majority coefficient
   `C(2 m, m) / 4 ^ m ≥ 1 / √(4 m + 1)` (`four_pow_sq_le_mul_choose_sq`), and sending `m → ∞`
   (using `Cslib.BitString.abs_fourierCoeff_signVal_majority_le_of_card_le` to kill all blocks of
   size `≥ 3` at rate `O(1 / m)`) yields, for every `p ∈ lowDegree (ZMod 2) (Fin n) d` and every
   `v : Fin k → Fin n → ℝ` with `|v a i| ≤ 1`:
   `|∑ f ∈ piFinset B, fourierCoeff (polySign p) (univ.image f) * ∏ a, v a (f a)| ≤ (2 √2 d) ^ k`.
3. **Unrestricted signed level-`k` cancellation (`abs_sum_level_fourierCoeff_polySign_le`):**
   Averaging over uniform `k`-colorings `c : Fin n → Fin k` (where each `k`-subset is rainbow with
   probability `k! / k ^ k ≥ exp (-k)`) yields, for every `v : Fin n → ℝ` with `|v i| ≤ 1`:
   `|∑ S with #S = k, fourierCoeff (polySign p) S * ∏ i ∈ S, v i| ≤ (8 * d) ^ k`.

## Main results

* `Cslib.Probability.CohenPolyPRG.comp_affine_mem_lowDegree`,
  `Cslib.Probability.CohenPolyPRG.comp_addHom_mem_lowDegree`: affine and additive invariance of
  `lowDegree (ZMod 2)`.
* `Cslib.Probability.CohenPolyPRG.abs_sum_disjoint_fourierCoeff_polySign_le`: disjoint-block signed
  level-`k` Fourier bound `≤ (2 * √2 * d) ^ k`.
* `Cslib.Probability.CohenPolyPRG.abs_sum_level_fourierCoeff_polySign_le`: unrestricted signed
  level-`k` Fourier bound `≤ (8 * d) ^ k`.

## References

* [E. Chattopadhyay, P. Hatami, C. H. Lee, S. Lovett, A. Tal, E. Viola, *Exponential Correlation
  Bounds for Polynomials*, ECCC TR26-208][CHLLTV2026]
* [G. Cohen, *Fooling Low-Degree Polynomials: PRGs with Optimal Dependence on Input Length and
  Expander Walks*, ECCC TR26-243][Cohen2026PolyPRG]
-/

public section

namespace Cslib.Probability.CohenPolyPRG

open Finset Cslib.BitString
open scoped BigOperators

/-! ### 1. Affine and additive invariance of `lowDegree (ZMod 2)` -/

private theorem bitVal_zmod2_xor (a b : Bool) :
    bitVal (ZMod 2) (xor a b) = bitVal (ZMod 2) a + bitVal (ZMod 2) b := by
  cases a <;> cases b <;> decide

private theorem bitVal_zmod2_parityOn {m : ℕ} (A : Finset (Fin m)) (w : BitString m) :
    bitVal (ZMod 2) (parityOn A w) = ∑ j ∈ A, bitVal (ZMod 2) (w j) := by
  induction A using Finset.induction_on with
  | empty => simp [parityOn, bitVal]
  | insert j s hj ih =>
    rw [parityOn_insert hj, sum_insert hj, bitVal_zmod2_xor, ih]

/-- Every degree-`0` `ZMod 2`-polynomial on `BitString n` is constant. -/
theorem exists_const_of_mem_lowDegree_zero {n : ℕ} {p : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) 0) : ∃ c : ZMod 2, p = fun _ => c := by
  rw [lowDegree] at hp
  refine Submodule.span_induction ?_ ⟨0, rfl⟩ ?_ ?_ hp
  · rintro _ ⟨S, hS, rfl⟩
    have hS0 : S = ∅ := card_eq_zero.1 (Nat.le_zero.1 hS)
    exact ⟨1, by simp [hS0]; rfl⟩
  · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, rfl⟩
  · rintro a _ _ ⟨c, rfl⟩; exact ⟨a * c, rfl⟩

/-- Substituting any `ZMod 2`-affine map `w ↦ fun i => xor (c i) (parityOn (A i) w)` preserves
`lowDegree (ZMod 2) · d`. -/
theorem comp_affine_mem_lowDegree {n m d : ℕ} (A : Fin n → Finset (Fin m)) (c : BitString n)
    {p : BitString n → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) (Fin n) d) :
    (fun w : BitString m => p (fun i => xor (c i) (parityOn (A i) w))) ∈
      lowDegree (ZMod 2) (Fin m) d := by
  let L : BitString m → BitString n := fun w i => xor (c i) (parityOn (A i) w)
  have hcoord (i : Fin n) : (fun w : BitString m => bitVal (ZMod 2) (L w i)) ∈
      lowDegree (ZMod 2) (Fin m) 1 := by
    have heq : (fun w : BitString m => bitVal (ZMod 2) (L w i)) =
        (fun _ => bitVal (ZMod 2) (c i)) +
          ∑ j ∈ A i, fun w : BitString m => bitVal (ZMod 2) (w j) := by
      funext w
      simp only [L, Pi.add_apply, Finset.sum_apply, bitVal_zmod2_xor, bitVal_zmod2_parityOn]
    rw [heq]
    exact Submodule.add_mem _ (const_mem_lowDegree 1 _)
      (Submodule.sum_mem _ fun j _ => bitVal_mem_lowDegree j)
  exact comp_mem_lowDegree hcoord hp

/-- Substituting any additive map `L : BitString m →+ BitString n` preserves
`lowDegree (ZMod 2) · d`. -/
theorem comp_addHom_mem_lowDegree {n m d : ℕ} (L : BitString m →+ BitString n)
    {p : BitString n → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) (Fin n) d) :
    (fun w : BitString m => p (L w)) ∈ lowDegree (ZMod 2) (Fin m) d := by
  let A : Fin n → Finset (Fin m) := fun i =>
    univ.filter fun j : Fin m => L (Function.update (0 : BitString m) j true) i = true
  have hLw : ∀ w : BitString m, L w = fun i => xor false (parityOn (A i) w) := by
    intro w
    have hw : w = ∑ j : Fin m,
        if w j = true then Function.update (0 : BitString m) j true else 0 := by
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · cases w k
        · simp; rfl
        · simp
      · intro j _ hjk
        split_ifs <;> simp [Function.update_of_ne (Ne.symm hjk)]
      · intro h; exact absurd (mem_univ k) h
    conv_lhs => rw [hw]
    rw [map_sum]
    funext i
    rw [Finset.sum_apply, Bool.false_xor, parityOn_eq_sum]
    have hterm (j : Fin m) :
        L (if w j = true then Function.update (0 : BitString m) j true else 0) i =
          if j ∈ A i then w j else 0 := by
      simp only [A, mem_filter, mem_univ, true_and]
      cases h1 : w j
      · simp
      · cases h2 : L (Function.update (0 : BitString m) j true) i
        · simp [h2]; rfl
        · simp [h2]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext j; simp) fun j _ => rfl
  have hfun : (fun w : BitString m => p (L w)) =
      fun w => p (fun i => xor false (parityOn (A i) w)) := funext fun w => by rw [hLw w]
  rw [hfun]
  exact comp_affine_mem_lowDegree A (fun _ => false) hp

/-! ### 2. Central binomial lower bound and majority Fourier decay -/

/-- Elementary central binomial lower bound `4 ^ (2 * m) ≤ (4 * m + 1) * C(2 * m, m) ^ 2`. -/
private theorem four_pow_sq_le_mul_choose_sq (m : ℕ) :
    (4 : ℝ) ^ (2 * m) ≤ (4 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) ^ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hstep : ((2 * (m + 1)).choose (m + 1) : ℝ) * ((m : ℝ) + 1) =
        2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
      have hnat : (2 * (m + 1)).choose (m + 1) * (m + 1) =
          2 * (2 * m + 1) * (2 * m).choose m := by
        have h1 := Nat.add_one_mul_choose_eq (2 * m + 1) m
        have h2 := Nat.add_one_mul_choose_eq (2 * m) m
        have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
          rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
          congr 1; omega
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
        rw [hsym] at h2
        have hmul : (2 * m + 1 + 1).choose (m + 1) * (m + 1) * (m + 1) =
            2 * (2 * m + 1) * (2 * m).choose m * (m + 1) := by
          calc (2 * m + 1 + 1).choose (m + 1) * (m + 1) * (m + 1)
              = (2 * m + 1 + 1) * (2 * m + 1).choose m * (m + 1) := by rw [← h1]
            _ = 2 * (m + 1) * ((2 * m + 1).choose m * (m + 1)) := by ring
            _ = 2 * (m + 1) * ((2 * m + 1) * (2 * m).choose m) := by rw [← h2]
            _ = 2 * (2 * m + 1) * (2 * m).choose m * (m + 1) := by ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) hmul
      exact_mod_cast hnat
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hsq_eq : ((2 * (m + 1)).choose (m + 1) : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 =
        4 * (2 * (m : ℝ) + 1) ^ 2 * ((2 * m).choose m : ℝ) ^ 2 := by
      calc ((2 * (m + 1)).choose (m + 1) : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2
          = (((2 * (m + 1)).choose (m + 1) : ℝ) * ((m : ℝ) + 1)) ^ 2 := (mul_pow _ _ 2).symm
        _ = (2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ)) ^ 2 := by rw [hstep]
        _ = 4 * (2 * (m : ℝ) + 1) ^ 2 * ((2 * m).choose m : ℝ) ^ 2 := by ring
    have hpoly : (4 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) ^ 2 ≤
        (4 * ((m : ℝ) + 1) + 1) * (2 * (m : ℝ) + 1) ^ 2 := by nlinarith
    have hmul : (4 : ℝ) ^ (2 * (m + 1)) * ((m : ℝ) + 1) ^ 2 ≤
        (4 * ((m + 1 : ℕ) : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ) ^ 2 *
          ((m : ℝ) + 1) ^ 2 := by
      rw [Nat.cast_add, Nat.cast_one, mul_assoc, hsq_eq,
        show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, show (4 : ℝ) ^ 2 = 16 by norm_num]
      have h1 : (4 : ℝ) ^ (2 * m) * 16 * ((m : ℝ) + 1) ^ 2 =
          4 * (2 * (m : ℝ) + 2) ^ 2 * (4 : ℝ) ^ (2 * m) := by ring
      rw [h1]
      calc 4 * (2 * (m : ℝ) + 2) ^ 2 * (4 : ℝ) ^ (2 * m)
          ≤ 4 * (2 * (m : ℝ) + 2) ^ 2 * ((4 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = 4 * ((4 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) ^ 2) * ((2 * m).choose m : ℝ) ^ 2 := by ring
        _ ≤ 4 * ((4 * ((m : ℝ) + 1) + 1) * (2 * (m : ℝ) + 1) ^ 2) *
              ((2 * m).choose m : ℝ) ^ 2 := by gcongr
        _ = (4 * ((m : ℝ) + 1) + 1) * (4 * (2 * (m : ℝ) + 1) ^ 2 *
              ((2 * m).choose m : ℝ) ^ 2) := by ring
    exact le_of_mul_le_mul_right hmul (by positivity)

private theorem inv_sqrt_two_le_sqrt_mul_choose_div (m : ℕ) :
    1 / Real.sqrt 2 ≤ Real.sqrt ((2 * m + 1 : ℕ) : ℝ) * (((2 * m).choose m : ℝ) / 4 ^ m) := by
  have hsq := four_pow_sq_le_mul_choose_sq m
  have h1 : (1 : ℝ) ≤ (4 * (m : ℝ) + 1) * (((2 * m).choose m : ℝ) / 4 ^ m) ^ 2 := by
    rw [div_pow, mul_div_assoc', one_le_div (by positivity), ← pow_mul, mul_comm m 2]
    exact hsq
  have h2 : (4 * (m : ℝ) + 1) ≤ 2 * ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h3 : (1 / 2 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) * (((2 * m).choose m : ℝ) / 4 ^ m) ^ 2 := by
    have : (1 : ℝ) ≤ 2 * ((2 * m + 1 : ℕ) : ℝ) * (((2 * m).choose m : ℝ) / 4 ^ m) ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    linarith
  have h4 := Real.sqrt_le_sqrt h3
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (by positivity)] at h4
  exact h4

private theorem abs_fourierCoeff_signVal_majority_ge_three_le {m : ℕ} (hm : 2 ≤ m)
    {S : Finset (Fin (2 * m + 1))} (h3 : 3 ≤ #S) (hSm : #S ≤ m + 2) :
    |fourierCoeff (fun y => signVal (majority (2 * m + 1) y)) S| ≤
      (1 / (2 * (m : ℝ) - 1)) * (((2 * m).choose m : ℝ) / 4 ^ m) := by
  rcases Nat.even_or_odd #S with he | ho
  · rw [fourierCoeff_signVal_majority_of_even m he, abs_zero]
    have hm1 : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
      cast_linarith [hm]
    positivity
  · let S₃ : Finset (Fin (2 * m + 1)) :=
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
    have hS₃_card : #S₃ = 3 := by
      have h12 : (⟨1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2, by omega⟩ := by simp
      simp [S₃, h12]
    have hle := abs_fourierCoeff_signVal_majority_le_of_card_le m
      (S := S₃) (T := S) (by rw [hS₃_card]; exact ⟨1, rfl⟩) ho (by omega) hSm
    refine hle.trans_eq ?_
    rw [fourierCoeff_signVal_majority_of_card_eq m 1 (by rw [hS₃_card])]
    simp only [pow_one, neg_mul, one_mul, Nat.choose_one_right, mul_one, abs_mul, abs_div,
      abs_neg, Nat.abs_cast]
    have hch2 : ((2 * m).choose 2 : ℝ) = (m : ℝ) * (2 * (m : ℝ) - 1) := by
      have hnat : 2 * (2 * m).choose 2 = 2 * m * (2 * m - 1) := by
        rw [Nat.choose_two_right]
        have heven : Even (2 * m * (2 * m - 1)) := ⟨m * (2 * m - 1), by ring⟩
        have hdiv := Nat.mul_div_cancel' (even_iff_two_dvd.1 heven)
        omega
      have hreal : (2 : ℝ) * ((2 * m).choose 2 : ℝ) = 2 * (m : ℝ) * (2 * (m : ℝ) - 1) := by
        have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hnat
      linarith
    have hm_pos : (0 : ℝ) < m := by
      cast_linarith [hm]
    have h2m1 : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
      cast_linarith [hm]
    rw [hch2, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ m)]
    congr 1
    field_simp [hm_pos.ne', h2m1.ne']

/-! ### 3. Disjoint-block signed level-`k` Fourier bound -/

/-- The `{±1}` sign character `x ↦ (-1) ^ (p x).val` of a `ZMod 2`-valued function `p`. -/
@[expose] def polySign {ι : Type*} (p : (ι → Bool) → ZMod 2) (x : ι → Bool) : ℝ :=
  (-1 : ℝ) ^ (p x).val

/-- Every value of `polySign p` has absolute value `1`. -/
@[simp]
theorem abs_polySign {ι : Type*} (p : (ι → Bool) → ZMod 2) (x : ι → Bool) :
    |polySign p x| = 1 := by
  simp [polySign]

private theorem polySign_eq_signVal_decide {n : ℕ} (p : BitString n → ZMod 2) (x : BitString n) :
    polySign p x = signVal (decide (p x = 1)) := by
  have hlt : (p x).val < 2 := ZMod.val_lt (p x)
  have hcases : (p x).val = 0 ∨ (p x).val = 1 := by omega
  rcases hcases with h0 | h1
  · have hp0 : p x = 0 := (ZMod.val_eq_zero _).1 h0
    simp [polySign, hp0, signVal]
  · have hp1 : p x = 1 := by rw [← ZMod.natCast_zmod_val (p x), h1]; simp
    simp [polySign, hp1, signVal, ZMod.val_one]

private theorem bitVal_decide_eq_self {n : ℕ} (p : BitString n → ZMod 2) (x : BitString n) :
    bitVal (ZMod 2) (decide (p x = 1)) = p x := by
  have hlt : (p x).val < 2 := ZMod.val_lt (p x)
  have hcases : (p x).val = 0 ∨ (p x).val = 1 := by omega
  rcases hcases with h0 | h1
  · have hp0 : p x = 0 := (ZMod.val_eq_zero _).1 h0
    simp [hp0, bitVal]
  · have hp1 : p x = 1 := by rw [← ZMod.natCast_zmod_val (p x), h1]; simp
    simp [hp1, bitVal]

/-- Affine embedding of pairwise disjoint blocks `B : Fin k → Finset (Fin n)` into `k` blocks
of length `ℓ` via `emb : Fin n ↪ Fin ℓ`, using sign vector `s` on `⋃ a, B a` and `z` outside. -/
private noncomputable def disjointBlockLift {n k ℓ : ℕ} (B : Fin k → Finset (Fin n))
    (emb : Fin n ↪ Fin ℓ) (s z : BitString n) (w : BitString (k * ℓ)) (i : Fin n) : Bool :=
  if h : ∃ a : Fin k, i ∈ B a then xor (s i) (w (finProdFinEquiv (h.choose, emb i))) else z i

private theorem disjointBlockLift_mem_lowDegree {n k ℓ d : ℕ} {p : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) d) (B : Fin k → Finset (Fin n)) (emb : Fin n ↪ Fin ℓ)
    (s z : BitString n) :
    (fun w : BitString (k * ℓ) =>
        bitVal (ZMod 2) (decide (p (disjointBlockLift B emb s z w) = 1))) ∈
      lowDegree (ZMod 2) (Fin (k * ℓ)) d := by
  have heq : (fun w => bitVal (ZMod 2) (decide (p (disjointBlockLift B emb s z w) = 1))) =
      fun w => p (disjointBlockLift B emb s z w) :=
    funext fun w => bitVal_decide_eq_self p (disjointBlockLift B emb s z w)
  rw [heq]
  let A : Fin n → Finset (Fin (k * ℓ)) := fun i =>
    if h : ∃ a : Fin k, i ∈ B a then {finProdFinEquiv (h.choose, emb i)} else ∅
  let c : BitString n := fun i => if ∃ a : Fin k, i ∈ B a then s i else z i
  have hL_eq : disjointBlockLift B emb s z = fun w i => xor (c i) (parityOn (A i) w) := by
    funext w i
    dsimp only [disjointBlockLift, A, c]
    split_ifs with h
    · rw [parityOn_singleton]
    · rw [parityOn_empty, Bool.xor_false]
  rw [hL_eq]
  exact comp_affine_mem_lowDegree A c hp

private theorem expect_xorMajority_mul_chi_subset {n k ℓ : ℕ} (B : Fin k → Finset (Fin n))
    (hB : Pairwise fun a b => Disjoint (B a) (B b)) (emb : Fin n ↪ Fin ℓ) (s : BitString n)
    {S : Finset (Fin n)} (hSU : S ⊆ univ.biUnion B) :
    (𝔼 z : BitString n, 𝔼 w : BitString (k * ℓ),
        signVal (xorMajority k ℓ w) * chi ℝ S (disjointBlockLift B emb s z w)) =
      (∏ i ∈ S, signVal (s i)) *
        ∏ a : Fin k, fourierCoeff (fun y => signVal (majority ℓ y)) ((S ∩ B a).map emb) := by
  have hchi (z : BitString n) (w : BitString (k * ℓ)) :
      chi ℝ S (disjointBlockLift B emb s z w) = (∏ i ∈ S, signVal (s i)) *
        ∏ a : Fin k, chi ℝ ((S ∩ B a).map emb) (block w a) := by
    rw [chi_eq_prod_signVal]
    have hchoose (i : Fin n) (a : Fin k) (hia : i ∈ B a) :
        disjointBlockLift B emb s z w i = xor (s i) (block w a (emb i)) := by
      have hex : ∃ b : Fin k, i ∈ B b := ⟨a, hia⟩
      have heq : hex.choose = a := by
        by_contra hne
        exact Finset.disjoint_left.1 (hB hne) hex.choose_spec hia
      simp only [disjointBlockLift, hex, ↓reduceDIte, heq, block]
    have hpart : S = univ.biUnion fun a : Fin k => S ∩ B a := by
      ext i
      simp only [mem_biUnion, mem_univ, true_and, mem_inter]
      refine ⟨fun hi => ?_, fun ⟨_, hi, _⟩ => hi⟩
      obtain ⟨a, _, hia⟩ := mem_biUnion.1 (hSU hi)
      exact ⟨a, hi, hia⟩
    have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin k)) fun a => S ∩ B a :=
      fun a _ b _ hab => (hB hab).mono inter_subset_right inter_subset_right
    conv_lhs => rw [hpart, prod_biUnion hdisj]
    conv_rhs =>
      arg 1
      rw [hpart, prod_biUnion hdisj]
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    rw [chi_eq_prod_signVal, prod_map, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    rw [hchoose i a (mem_inter.1 hi).2, signVal_xor]
  have hpull (z : BitString n) (w : BitString (k * ℓ)) :
      signVal (xorMajority k ℓ w) * chi ℝ S (disjointBlockLift B emb s z w) =
        (∏ i ∈ S, signVal (s i)) *
          (signVal (xorMajority k ℓ w) *
            ∏ a : Fin k, chi ℝ ((S ∩ B a).map emb) (block w a)) := by
    rw [hchi z w]
    ring
  simp_rw [hpull, ← mul_expect]
  rw [expect_const (univ_nonempty : (univ : Finset (BitString n)).Nonempty)]
  congr 1
  have hxor (w : BitString (k * ℓ)) :
      signVal (xorMajority k ℓ w) = ∏ a : Fin k, signVal (majority ℓ (block w a)) := by
    rw [xorMajority, parity, ← chi_eq_signVal_parityOn, chi_eq_prod_signVal]
  simp_rw [hxor, ← prod_mul_distrib]
  rw [Fintype.expect_equiv (blocksEquiv (m := k) (k := ℓ) (α := Bool))
    (fun w : BitString (k * ℓ) =>
      ∏ a : Fin k, signVal (majority ℓ (block w a)) * chi ℝ ((S ∩ B a).map emb) (block w a))
    (fun y : Fin k → BitString ℓ =>
      ∏ a : Fin k, signVal (majority ℓ (y a)) * chi ℝ ((S ∩ B a).map emb) (y a))
    (fun _ => rfl)]
  simp only [fourierCoeff, Fintype.expect_eq_sum_div_card, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, prod_div_distrib, prod_const, card_univ]
  congr 1
  exact (Fintype.prod_sum fun a (y : BitString ℓ) =>
    signVal (majority ℓ y) * chi ℝ ((S ∩ B a).map emb) y).symm

private theorem expect_xorMajority_mul_chi_not_subset {n k ℓ : ℕ} (B : Fin k → Finset (Fin n))
    (emb : Fin n ↪ Fin ℓ) (s : BitString n) {S : Finset (Fin n)} (hSU : ¬ S ⊆ univ.biUnion B) :
    (𝔼 z : BitString n, 𝔼 w : BitString (k * ℓ),
        signVal (xorMajority k ℓ w) * chi ℝ S (disjointBlockLift B emb s z w)) = 0 := by
  set U : Finset (Fin n) := univ.biUnion B
  rw [expect_comm]
  refine expect_eq_zero fun w _ => ?_
  have hsplit (z : BitString n) :
      chi ℝ S (disjointBlockLift B emb s z w) =
        chi ℝ (S ∩ U) (disjointBlockLift B emb s z w) * chi ℝ (S \ U) z := by
    have hdisj_is : Disjoint (S ∩ U) (S \ U) :=
      Finset.disjoint_left.2 fun i h1 h2 => (mem_sdiff.1 h2).2 (mem_inter.1 h1).2
    have hiu : (S ∩ U) ∪ (S \ U) = S := by
      ext i
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    conv_lhs => rw [← hiu]
    rw [chi_union hdisj_is]
    congr 1
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal]
    refine prod_congr rfl fun i hi => ?_
    have hiU : i ∉ U := (mem_sdiff.1 hi).2
    have hnot : ¬∃ a : Fin k, i ∈ B a := fun ⟨a, ha⟩ => hiU (mem_biUnion.2 ⟨a, mem_univ a, ha⟩)
    simp only [disjointBlockLift, hnot, ↓reduceDIte]
  have hindep (z : BitString n) :
      chi ℝ (S ∩ U) (disjointBlockLift B emb s z w) =
        chi ℝ (S ∩ U) (disjointBlockLift B emb s (fun _ => false) w) := by
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal]
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨a, _, ha⟩ := mem_biUnion.1 (mem_inter.1 hi).2
    have hex : ∃ b : Fin k, i ∈ B b := ⟨a, ha⟩
    simp only [disjointBlockLift, hex, ↓reduceDIte]
  simp_rw [hsplit, hindep, ← mul_assoc, ← mul_expect]
  have hne : S \ U ≠ ∅ := fun h0 => hSU (sdiff_eq_empty_iff_subset.1 h0)
  rw [expect_chi, ite_eq_right hne, mul_zero]

private theorem expect_xorMajority_mul_polySign_eq {n k ℓ : ℕ} (p : BitString n → ZMod 2)
    (B : Fin k → Finset (Fin n)) (hB : Pairwise fun a b => Disjoint (B a) (B b))
    (emb : Fin n ↪ Fin ℓ) (s : BitString n) :
    (𝔼 z : BitString n, 𝔼 w : BitString (k * ℓ),
        signVal (xorMajority k ℓ w) * polySign p (disjointBlockLift B emb s z w)) =
      ∑ S ∈ (univ.biUnion B).powerset,
        fourierCoeff (polySign p) S * (∏ i ∈ S, signVal (s i)) *
          ∏ a : Fin k, fourierCoeff (fun y => signVal (majority ℓ y)) ((S ∩ B a).map emb) := by
  have h1 (z : BitString n) (w : BitString (k * ℓ)) :
      signVal (xorMajority k ℓ w) * polySign p (disjointBlockLift B emb s z w) =
        ∑ S : Finset (Fin n),
          fourierCoeff (polySign p) S *
            (signVal (xorMajority k ℓ w) * chi ℝ S (disjointBlockLift B emb s z w)) := by
    conv_lhs => rw [← sum_fourierCoeff_mul_chi (polySign p) (disjointBlockLift B emb s z w)]
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [h1, expect_sum_comm, ← mul_expect]
  have hterm (S : Finset (Fin n)) :
      (𝔼 z : BitString n, 𝔼 w : BitString (k * ℓ),
          signVal (xorMajority k ℓ w) * chi ℝ S (disjointBlockLift B emb s z w)) =
        if S ⊆ univ.biUnion B then
          (∏ i ∈ S, signVal (s i)) *
            ∏ a : Fin k, fourierCoeff (fun y => signVal (majority ℓ y)) ((S ∩ B a).map emb)
        else 0 := by
    by_cases hSU : S ⊆ univ.biUnion B
    · rw [ite_eq_left hSU]
      exact expect_xorMajority_mul_chi_subset B hB emb s hSU
    · rw [ite_eq_right hSU]
      exact expect_xorMajority_mul_chi_not_subset B emb s hSU
  simp_rw [hterm, mul_ite, mul_zero, ← sum_filter]
  refine sum_congr ?_ fun _ _ => by ring
  ext S
  simp [mem_powerset]

private theorem disjointBlock_good_sum_div_eq {n k m : ℕ} (p : BitString n → ZMod 2)
    (B : Fin k → Finset (Fin n)) (hB : Pairwise fun a b => Disjoint (B a) (B b))
    (emb : Fin n ↪ Fin (2 * m + 1)) (s : BitString n) :
    (∑ S ∈ (univ.biUnion B).powerset.filter (fun S => ∀ a : Fin k, #(S ∩ B a) = 1),
        fourierCoeff (polySign p) S * (∏ i ∈ S, signVal (s i)) *
          ∏ a : Fin k,
            fourierCoeff (fun y => signVal (majority (2 * m + 1) y)) ((S ∩ B a).map emb)) /
        (((2 * m).choose m : ℝ) / 4 ^ m) ^ k =
      ∑ f ∈ Fintype.piFinset B,
        fourierCoeff (polySign p) (univ.image f) * ∏ a : Fin k, signVal (s (f a)) := by
  set c_m : ℝ := ((2 * m).choose m : ℝ) / 4 ^ m
  have hcm_pow_pos : 0 < c_m ^ k := by
    have := Nat.choose_pos (by omega : m ≤ 2 * m)
    positivity
  set good : Finset (Finset (Fin n)) :=
    (univ.biUnion B).powerset.filter fun S => ∀ a : Fin k, #(S ∩ B a) = 1
  have hterm_good (S : Finset (Fin n)) (hS : S ∈ good) :
      (∏ a : Fin k,
          fourierCoeff (fun y => signVal (majority (2 * m + 1) y)) ((S ∩ B a).map emb)) =
        c_m ^ k := by
    have h1 (a : Fin k) :
        fourierCoeff (fun y => signVal (majority (2 * m + 1) y)) ((S ∩ B a).map emb) = c_m := by
      have hc : #((S ∩ B a).map emb) = 1 := by
        rw [card_map]
        exact (mem_filter.1 hS).2 a
      obtain ⟨j, hj⟩ := card_eq_one.1 hc
      rw [hj, fourierCoeff_signVal_majority_singleton]
    simp [h1]
  rw [sum_congr rfl fun S hS => by rw [hterm_good S hS], ← sum_mul,
    mul_div_cancel_right₀ _ hcm_pow_pos.ne']
  refine (sum_nbij (fun f : Fin k → Fin n => univ.image f) ?_ ?_ ?_ ?_).symm
  · intro f hf
    have hfb : ∀ a, f a ∈ B a := Fintype.mem_piFinset.1 hf
    refine mem_filter.2 ⟨mem_powerset.2 fun i hi => ?_, fun a => ?_⟩
    · obtain ⟨a, _, rfl⟩ := mem_image.1 hi
      exact mem_biUnion.2 ⟨a, mem_univ a, hfb a⟩
    · have hinter : univ.image f ∩ B a = {f a} := by
        ext i
        simp only [mem_inter, mem_image, mem_univ, true_and, mem_singleton]
        refine ⟨fun ⟨⟨b, hbi⟩, hia⟩ => ?_, fun h => ⟨⟨a, h.symm⟩, h ▸ hfb a⟩⟩
        have hba : b = a := by
          by_contra hne
          exact Finset.disjoint_left.1 (hB hne) (hbi ▸ hfb b) hia
        exact (hba ▸ hbi).symm
      rw [hinter, card_singleton]
  · intro f hf g hg hfg
    have hfb := Fintype.mem_piFinset.1 hf
    have hgb := Fintype.mem_piFinset.1 hg
    funext a
    have hmem : f a ∈ univ.image g := by
      rw [← show univ.image f = univ.image g from hfg]
      exact mem_image_of_mem f (mem_univ a)
    obtain ⟨b, _, hbg⟩ := mem_image.1 hmem
    have hba : b = a := by
      by_contra hne
      exact Finset.disjoint_left.1 (hB hne) (hbg ▸ hgb b) (hfb a)
    exact (hba ▸ hbg).symm
  · intro S hS
    obtain ⟨hSU, hcards⟩ := mem_filter.1 hS
    have hSU' : S ⊆ univ.biUnion B := mem_powerset.1 hSU
    have hex (a : Fin k) : ∃ i, S ∩ B a = {i} := card_eq_one.1 (hcards a)
    let f : Fin k → Fin n := fun a => (hex a).choose
    have hf_eq (a : Fin k) : S ∩ B a = {f a} := (hex a).choose_spec
    have hf_mem (a : Fin k) : f a ∈ B a :=
      (mem_inter.1 (hf_eq a ▸ mem_singleton_self (f a))).2
    refine ⟨f, Fintype.mem_piFinset.2 hf_mem, ?_⟩
    ext i
    simp only [mem_image, mem_univ, true_and]
    refine ⟨fun ⟨a, ha⟩ => ha ▸ (mem_inter.1 (hf_eq a ▸ mem_singleton_self (f a))).1,
      fun hi => ?_⟩
    obtain ⟨a, _, hia⟩ := mem_biUnion.1 (hSU' hi)
    have hmem : i ∈ ({f a} : Finset (Fin n)) := hf_eq a ▸ mem_inter.2 ⟨hi, hia⟩
    exact ⟨a, (mem_singleton.1 hmem).symm⟩
  · intro f hf
    have hfb := Fintype.mem_piFinset.1 hf
    have hinj : Function.Injective f := fun a b hab => by
      by_contra hne
      exact Finset.disjoint_left.1 (hB hne) (hfb a) (hab ▸ hfb b)
    congr 1
    rw [prod_image fun a _ b _ h => hinj h]

private theorem abs_disjointBlock_bad_sum_div_le {n k m : ℕ} (hk : 1 ≤ k) (hmn : n ≤ m)
    (hm2 : 2 ≤ m) (p : BitString n → ZMod 2) (B : Fin k → Finset (Fin n))
    (emb : Fin n ↪ Fin (2 * m + 1)) (s : BitString n) :
    |(∑ S ∈ (univ.biUnion B).powerset.filter (fun S => ¬∀ a : Fin k, #(S ∩ B a) = 1),
          fourierCoeff (polySign p) S * (∏ i ∈ S, signVal (s i)) *
            ∏ a : Fin k,
              fourierCoeff (fun y => signVal (majority (2 * m + 1) y)) ((S ∩ B a).map emb)) /
        (((2 * m).choose m : ℝ) / 4 ^ m) ^ k| ≤
      (2 : ℝ) ^ n / (2 * (m : ℝ) - 1) := by
  set c_m : ℝ := ((2 * m).choose m : ℝ) / 4 ^ m
  have hcm_pos : 0 < c_m := by
    have := Nat.choose_pos (by omega : m ≤ 2 * m)
    positivity
  have hcm_pow_pos : 0 < c_m ^ k := pow_pos hcm_pos k
  have h2m1 : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    cast_linarith [hm2]
  set bad : Finset (Finset (Fin n)) :=
    (univ.biUnion B).powerset.filter fun S => ¬∀ a : Fin k, #(S ∩ B a) = 1
  rw [abs_div, abs_of_pos hcm_pow_pos, div_le_iff₀ hcm_pow_pos]
  have hterm_bad (S : Finset (Fin n)) (hS : S ∈ bad) :
      |fourierCoeff (polySign p) S * (∏ i ∈ S, signVal (s i)) *
          ∏ a : Fin k,
            fourierCoeff (fun y => signVal (majority (2 * m + 1) y)) ((S ∩ B a).map emb)| ≤
        (1 / (2 * (m : ℝ) - 1)) * c_m ^ k := by
    have hfc : |fourierCoeff (polySign p) S| ≤ 1 := by
      rw [fourierCoeff]
      exact (abs_expect_le _ _).trans ((expect_le_expect fun x _ => by
        rw [abs_mul, abs_polySign, abs_chi, mul_one]).trans_eq (by simp))
    have hsprod : |∏ i ∈ S, signVal (s i)| = 1 := by
      rw [Finset.abs_prod]
      exact prod_eq_one fun i _ => abs_signVal (s i)
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin k, #(S ∩ B a₀) ≠ 1 := by
      have := (mem_filter.1 hS).2
      push Not at this
      exact this
    have hcard_each (a : Fin k) :
        |fourierCoeff (fun y => signVal (majority (2 * m + 1) y)) ((S ∩ B a).map emb)| ≤ c_m := by
      have h0 := abs_fourierCoeff_signVal_majority_le_singleton m ((S ∩ B a).map emb) ⟨0, by omega⟩
      rwa [fourierCoeff_signVal_majority_singleton] at h0
    have ha₀_bound :
        |fourierCoeff (fun y => signVal (majority (2 * m + 1) y)) ((S ∩ B a₀).map emb)| ≤
          (1 / (2 * (m : ℝ) - 1)) * c_m := by
      by_cases h0 : #(S ∩ B a₀) = 0
      · rw [fourierCoeff_signVal_majority_of_even m (by rw [card_map, h0]; exact ⟨0, rfl⟩),
          abs_zero]
        positivity
      · by_cases h2 : #(S ∩ B a₀) = 2
        · rw [fourierCoeff_signVal_majority_of_even m (by rw [card_map, h2]; exact ⟨1, rfl⟩),
            abs_zero]
          positivity
        · have hge3 : 3 ≤ #((S ∩ B a₀).map emb) := by
            rw [card_map]
            omega
          have hle : #((S ∩ B a₀).map emb) ≤ m + 2 := by
            rw [card_map]
            have : #(S ∩ B a₀) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
            omega
          exact abs_fourierCoeff_signVal_majority_ge_three_le hm2 hge3 hle
    have hprod_le :
        |∏ a : Fin k,
            fourierCoeff (fun y => signVal (majority (2 * m + 1) y)) ((S ∩ B a).map emb)| ≤
          (1 / (2 * (m : ℝ) - 1)) * c_m ^ k := by
      rw [Finset.abs_prod, ← mul_prod_erase univ _ (mem_univ a₀)]
      have herase :
          ∏ a ∈ univ.erase a₀,
            |fourierCoeff (fun y => signVal (majority (2 * m + 1) y)) ((S ∩ B a).map emb)| ≤
            c_m ^ (k - 1) := by
        calc _ ≤ ∏ _a ∈ univ.erase a₀, c_m := by
              gcongr with a _
              exact hcard_each a
          _ = c_m ^ (k - 1) := by
              rw [prod_const, card_erase_of_mem (mem_univ a₀), card_univ, Fintype.card_fin]
      calc _ ≤ ((1 / (2 * (m : ℝ) - 1)) * c_m) * c_m ^ (k - 1) :=
            mul_le_mul ha₀_bound herase (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = (1 / (2 * (m : ℝ) - 1)) * c_m ^ k := by
            rw [mul_assoc, ← pow_succ', show k - 1 + 1 = k by omega]
    rw [abs_mul, abs_mul, hsprod, mul_one]
    exact (mul_le_mul_of_nonneg_right hfc (abs_nonneg _)).trans (by simpa using hprod_le)
  calc |∑ S ∈ bad, fourierCoeff (polySign p) S * (∏ i ∈ S, signVal (s i)) *
          ∏ a : Fin k,
            fourierCoeff (fun y => signVal (majority (2 * m + 1) y)) ((S ∩ B a).map emb)|
      ≤ ∑ S ∈ bad, ((1 / (2 * (m : ℝ) - 1)) * c_m ^ k) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S hS => hterm_bad S hS)
    _ = (#bad : ℝ) * ((1 / (2 * (m : ℝ) - 1)) * c_m ^ k) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ n * ((1 / (2 * (m : ℝ) - 1)) * c_m ^ k) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : #bad ≤ 2 ^ n :=
          (card_le_univ bad).trans_eq (by simp [Fintype.card_finset, Fintype.card_fin])
        exact_mod_cast hcard
    _ = (2 : ℝ) ^ n / (2 * (m : ℝ) - 1) * c_m ^ k := by ring

/-- Core sign-vector case of the disjoint-block signed level-`k` Fourier bound:
for any `p ∈ lowDegree (ZMod 2) (Fin n) d`, `k ≥ 1`, pairwise disjoint blocks `B`, and sign vector
`s : BitString n`, the disjoint-block signed level-`k` Fourier sum is at most `(2 √2 d) ^ k`. -/
private theorem abs_sum_disjoint_fourierCoeff_polySign_sign_le {n k d : ℕ} (hk : 1 ≤ k)
    {p : BitString n → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) (Fin n) d)
    (B : Fin k → Finset (Fin n)) (hB : Pairwise fun a b => Disjoint (B a) (B b))
    (s : BitString n) :
    |∑ f ∈ Fintype.piFinset B,
        fourierCoeff (polySign p) (univ.image f) * ∏ a : Fin k, signVal (s (f a))| ≤
      (2 * Real.sqrt 2 * (d : ℝ)) ^ k := by
  set target : ℝ :=
    ∑ f ∈ Fintype.piFinset B,
      fourierCoeff (polySign p) (univ.image f) * ∏ a : Fin k, signVal (s (f a))
  set U : Finset (Fin n) := univ.biUnion B
  have hbound (m : ℕ) (hm : max n 2 ≤ m) :
      |target| ≤ (2 * Real.sqrt 2 * (d : ℝ)) ^ k + (2 : ℝ) ^ n / (2 * (m : ℝ) - 1) := by
    have hmn : n ≤ m := (le_max_left n 2).trans hm
    have hm2 : 2 ≤ m := (le_max_right n 2).trans hm
    set ℓ : ℕ := 2 * m + 1
    let emb : Fin n ↪ Fin ℓ :=
      ⟨fun i => ⟨i.val, by omega⟩, fun i j hij => Fin.ext (by simpa using hij)⟩
    have hcorr_z (z : BitString n) :
        |𝔼 w : BitString (k * ℓ),
            signVal (xorMajority k ℓ w) * polySign p (disjointBlockLift B emb s z w)| ≤
          (2 * (d : ℝ) / Real.sqrt ℓ) ^ k := by
      have h := abs_expect_signVal_xorMajority_mul_signVal_le (F := ZMod 2)
        (k := k) (ℓ := ℓ) (d := d) ⟨m, rfl⟩
        (p := fun w => decide (p (disjointBlockLift B emb s z w) = 1))
        (disjointBlockLift_mem_lowDegree hp B emb s z)
      simpa only [polySign_eq_signVal_decide] using h
    have havg :
        |∑ S ∈ U.powerset,
            fourierCoeff (polySign p) S * (∏ i ∈ S, signVal (s i)) *
              ∏ a : Fin k,
                fourierCoeff (fun y => signVal (majority ℓ y)) ((S ∩ B a).map emb)| ≤
          (2 * (d : ℝ) / Real.sqrt ℓ) ^ k := by
      rw [← expect_xorMajority_mul_polySign_eq p B hB emb s]
      exact (abs_expect_le _ _).trans
        ((expect_le_expect fun z _ => hcorr_z z).trans_eq (by simp))
    set c_m : ℝ := ((2 * m).choose m : ℝ) / 4 ^ m
    have hcm_pos : 0 < c_m := by
      have := Nat.choose_pos (by omega : m ≤ 2 * m)
      positivity
    have hcm_pow_pos : 0 < c_m ^ k := pow_pos hcm_pos k
    have hdiv_rhs : (2 * (d : ℝ) / Real.sqrt ℓ) ^ k / c_m ^ k ≤
        (2 * Real.sqrt 2 * (d : ℝ)) ^ k := by
      rw [← div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      have hlb := inv_sqrt_two_le_sqrt_mul_choose_div m
      have hsqrtℓ : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 (by positivity)
      rw [div_div, div_le_iff₀ (mul_pos hsqrtℓ hcm_pos)]
      have hlb' : (1 : ℝ) ≤ Real.sqrt 2 * (Real.sqrt ℓ * c_m) := by
        rwa [one_div, inv_le_iff_one_le_mul₀' (Real.sqrt_pos.2 zero_lt_two)] at hlb
      calc 2 * (d : ℝ) = 2 * (d : ℝ) * 1 := (mul_one _).symm
        _ ≤ 2 * (d : ℝ) * (Real.sqrt 2 * (Real.sqrt ℓ * c_m)) :=
            mul_le_mul_of_nonneg_left hlb' (by positivity)
        _ = 2 * Real.sqrt 2 * (d : ℝ) * (Real.sqrt ℓ * c_m) := by ring
    set good : Finset (Finset (Fin n)) := U.powerset.filter fun S => ∀ a : Fin k, #(S ∩ B a) = 1
    set bad : Finset (Finset (Fin n)) := U.powerset.filter fun S => ¬∀ a : Fin k, #(S ∩ B a) = 1
    have hsplit : U.powerset = good ∪ bad := by
      ext S
      simp only [good, bad, mem_union, mem_filter]
      tauto
    have hdisj_gb : Disjoint good bad :=
      disjoint_left.2 fun _ h1 h2 => (mem_filter.1 h2).2 (mem_filter.1 h1).2
    rw [hsplit, sum_union hdisj_gb] at havg
    set badSum : ℝ := (∑ S ∈ bad, fourierCoeff (polySign p) S * (∏ i ∈ S, signVal (s i)) *
        ∏ a : Fin k, fourierCoeff (fun y => signVal (majority ℓ y)) ((S ∩ B a).map emb)) /
          c_m ^ k
    have havg_div : |target + badSum| ≤ (2 * Real.sqrt 2 * (d : ℝ)) ^ k := by
      dsimp only [target]
      rw [← disjointBlock_good_sum_div_eq p B hB emb s, ← add_div, abs_div,
        abs_of_pos hcm_pow_pos]
      exact (div_le_div_of_nonneg_right havg hcm_pow_pos.le).trans hdiv_rhs
    have hbad : |badSum| ≤ (2 : ℝ) ^ n / (2 * (m : ℝ) - 1) :=
      abs_disjointBlock_bad_sum_div_le hk hmn hm2 p B emb s
    have htri : |target| ≤ |target + badSum| + |badSum| := by
      have := abs_sub (target + badSum) badSum
      rwa [add_sub_cancel_right] at this
    linarith
  by_contra hlt
  push Not at hlt
  set δ : ℝ := |target| - (2 * Real.sqrt 2 * (d : ℝ)) ^ k
  have hδ : 0 < δ := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 : ℝ) ^ n / δ + 1)
  let m := max (max n 2) M
  have hm_ge : max n 2 ≤ m := le_max_left _ _
  have hm2 : 2 ≤ m := (le_max_right n 2).trans hm_ge
  have hMm : M ≤ m := le_max_right (max n 2) M
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    cast_linarith [hm2]
  have herr_lt : (2 : ℝ) ^ n / (2 * (m : ℝ) - 1) < δ := by
    rw [div_lt_iff₀ h2m1_pos]
    have h1 : (2 : ℝ) ^ n / δ < 2 * (m : ℝ) - 1 := by
      cast_linarith [hM, hMm]
    have h2 := (div_lt_iff₀ hδ).1 h1
    linarith
  linarith [hbound m hm_ge]

/-- Multiaffine corner principle: if `F : (ι → ℝ) → ℝ` is affine in every coordinate individually
and bounded by `M` at every `±1` corner, then `|F v| ≤ M` on all of `[-1, 1] ^ ι`. -/
private theorem abs_le_of_multiaffine {ι : Type*} [Finite ι] [DecidableEq ι]
    (F : (ι → ℝ) → ℝ) (M : ℝ)
    (haff : ∀ (v : ι → ℝ) (i : ι) (t : ℝ),
      F (Function.update v i t) =
        ((1 + t) / 2) * F (Function.update v i 1) +
        ((1 - t) / 2) * F (Function.update v i (-1)))
    (hcorner : ∀ s : ι → Bool, |F (fun i => signVal (s i))| ≤ M)
    (v : ι → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    |F v| ≤ M := by
  let : Fintype ι := Fintype.ofFinite ι
  have haux : ∀ (S : Finset ι) (u : ι → ℝ),
      (∀ i, |u i| ≤ 1) → (∀ i ∉ S, u i = 1 ∨ u i = -1) → |F u| ≤ M := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro u _ hpm
      let s : ι → Bool := fun i => decide (u i = -1)
      have hu : u = fun i => signVal (s i) := funext fun i => by
        rcases hpm i (notMem_empty i) with h1 | hm1
        · simp [s, h1, signVal]
        · simp [s, hm1, signVal]
      rw [hu]
      exact hcorner s
    | insert i S hi ih =>
      intro u hu hpm
      have hui : |u i| ≤ 1 := hu i
      have h1 : 0 ≤ (1 + u i) / 2 := by linarith [(abs_le.1 hui).1]
      have h2 : 0 ≤ (1 - u i) / 2 := by linarith [(abs_le.1 hui).2]
      have hupd : u = Function.update u i (u i) := (Function.update_eq_self i u).symm
      rw [hupd, haff u i (u i)]
      have hstep (r : ℝ) (hr : r = 1 ∨ r = -1) : |F (Function.update u i r)| ≤ M := by
        refine ih _ (fun j => ?_) (fun j hj => ?_)
        · by_cases hji : j = i
          · subst hji
            rcases hr with rfl | rfl <;> simp
          · rw [Function.update_of_ne hji]
            exact hu j
        · by_cases hji : j = i
          · subst hji
            simpa using hr
          · rw [Function.update_of_ne hji]
            exact hpm j (by simp [mem_insert, hji, hj])
      have hle1 := hstep 1 (Or.inl rfl)
      have hlem1 := hstep (-1) (Or.inr rfl)
      calc |(1 + u i) / 2 * F (Function.update u i 1) +
              (1 - u i) / 2 * F (Function.update u i (-1))|
          ≤ |(1 + u i) / 2 * F (Function.update u i 1)| +
              |(1 - u i) / 2 * F (Function.update u i (-1))| := abs_add_le _ _
        _ = (1 + u i) / 2 * |F (Function.update u i 1)| +
              (1 - u i) / 2 * |F (Function.update u i (-1))| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
        _ ≤ (1 + u i) / 2 * M + (1 - u i) / 2 * M := by gcongr
        _ = M := by ring
  exact haux univ v hv (fun i hi => absurd (mem_univ i) hi)

/-- **Disjoint-block signed level-`k` Fourier cancellation bound** ([CHLLTV2026],
[Cohen2026PolyPRG]): for every `p ∈ lowDegree (ZMod 2) (Fin n) d`, `k ≥ 1`, pairwise disjoint
blocks `B : Fin k → Finset (Fin n)`, and vectors `v : Fin k → Fin n → ℝ` bounded in `[-1, 1]`,
`|∑ f ∈ piFinset B, fourierCoeff (polySign p) (univ.image f) * ∏ a, v a (f a)| ≤ (2 √2 d) ^ k`. -/
theorem abs_sum_disjoint_fourierCoeff_polySign_le {n k d : ℕ} (hk : 1 ≤ k)
    {p : BitString n → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) (Fin n) d)
    (B : Fin k → Finset (Fin n)) (hB : Pairwise fun a b => Disjoint (B a) (B b))
    (v : Fin k → Fin n → ℝ) (hv : ∀ a i, |v a i| ≤ 1) :
    |∑ f ∈ Fintype.piFinset B,
        fourierCoeff (polySign p) (univ.image f) * ∏ a : Fin k, v a (f a)| ≤
      (2 * Real.sqrt 2 * (d : ℝ)) ^ k := by
  -- Collapse `v` to a single vector `w : Fin n → ℝ` using pairwise disjointness of `B`.
  let w : Fin n → ℝ := fun i =>
    if h : ∃ a : Fin k, i ∈ B a then v h.choose i else 0
  have hw_le (i : Fin n) : |w i| ≤ 1 := by
    dsimp only [w]; split_ifs with h
    · exact hv h.choose i
    · simp
  have hw_eq (f : Fin k → Fin n) (hf : f ∈ Fintype.piFinset B) (a : Fin k) :
      w (f a) = v a (f a) := by
    have ha : f a ∈ B a := Fintype.mem_piFinset.1 hf a
    have hex : ∃ b : Fin k, f a ∈ B b := ⟨a, ha⟩
    have heq : hex.choose = a := by
      by_contra hne
      exact Finset.disjoint_left.1 (hB hne) hex.choose_spec ha
    simp only [w, hex, ↓reduceDIte, heq]
  let F : (Fin n → ℝ) → ℝ := fun u =>
    ∑ f ∈ Fintype.piFinset B, fourierCoeff (polySign p) (univ.image f) * ∏ a : Fin k, u (f a)
  have hFw : (∑ f ∈ Fintype.piFinset B,
      fourierCoeff (polySign p) (univ.image f) * ∏ a : Fin k, v a (f a)) = F w :=
    sum_congr rfl fun f hf => by
      congr 1; exact prod_congr rfl fun a _ => (hw_eq f hf a).symm
  rw [hFw]
  refine abs_le_of_multiaffine F ((2 * Real.sqrt 2 * (d : ℝ)) ^ k) (fun u i t => ?_)
    (fun s => abs_sum_disjoint_fourierCoeff_polySign_sign_le hk hp B hB s) w hw_le
  -- Verify `F` is affine in every coordinate `i : Fin n` (since `f` is injective on `piFinset B`).
  have hterm (f : Fin k → Fin n) (hf : f ∈ Fintype.piFinset B) :
      (∏ a : Fin k, Function.update u i t (f a)) =
        ((1 + t) / 2) * (∏ a : Fin k, Function.update u i 1 (f a)) +
        ((1 - t) / 2) * (∏ a : Fin k, Function.update u i (-1) (f a)) := by
    have hinj : Function.Injective f := fun a b hab => by
      by_contra hne
      exact Finset.disjoint_left.1 (hB hne) (Fintype.mem_piFinset.1 hf a)
        (hab ▸ Fintype.mem_piFinset.1 hf b)
    by_cases him : ∃ a₀ : Fin k, f a₀ = i
    · obtain ⟨a₀, ha₀⟩ := him
      have herase (r : ℝ) :
          (∏ a : Fin k, Function.update u i r (f a)) =
            r * ∏ a ∈ univ.erase a₀, u (f a) := by
        rw [← mul_prod_erase univ _ (mem_univ a₀), ha₀, Function.update_self]
        congr 1
        refine prod_congr rfl fun a ha => ?_
        have hne : f a ≠ i := fun h => ne_of_mem_erase ha (hinj (h.trans ha₀.symm))
        rw [Function.update_of_ne hne]
      rw [herase t, herase 1, herase (-1)]
      ring
    · push Not at him
      have hconst (r : ℝ) :
          (∏ a : Fin k, Function.update u i r (f a)) = ∏ a : Fin k, u (f a) :=
        prod_congr rfl fun a _ => Function.update_of_ne (him a) r u
      rw [hconst t, hconst 1, hconst (-1)]
      ring
  dsimp only [F]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun f hf => ?_
  rw [hterm f hf]
  ring

/-! ### 4. Unrestricted signed level-`k` Fourier bound via random `k`-coloring -/

private theorem two_sqrt_two_mul_exp_one_le_eight : 2 * Real.sqrt 2 * Real.exp 1 ≤ 8 := by
  have hsq : Real.sqrt 2 ≤ 1.415 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  nlinarith [Real.sqrt_nonneg 2, Real.exp_pos 1]

/-- Number of `k`-colorings `c : Fin n → Fin k` that act as a left inverse to an injective map
`f : Fin k → Fin n`: equals `k ^ (n - k)`. -/
private theorem card_filter_comp_eq_id {n k : ℕ} (hk : 0 < k) {f : Fin k → Fin n}
    (hinj : Function.Injective f) :
    #{c : Fin n → Fin k | ∀ a : Fin k, c (f a) = a} = k ^ (n - k) := by
  classical
  set img := univ.image f
  have himg_card : #img = k := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hcompl_card : #imgᶜ = n - k := by
    rw [card_compl, Fintype.card_fin, himg_card]
  let mk (g : {i : Fin n // i ∈ imgᶜ} → Fin k) : Fin n → Fin k :=
    Function.extend f id fun i => if hi : i ∈ imgᶜ then g ⟨i, hi⟩ else ⟨0, hk⟩
  have hmk_mem (g : {i : Fin n // i ∈ imgᶜ} → Fin k) :
      mk g ∈ univ.filter fun c : Fin n → Fin k => ∀ a : Fin k, c (f a) = a :=
    mem_filter.2 ⟨mem_univ _, fun a => hinj.extend_apply _ _ a⟩
  have hbij : #{c : Fin n → Fin k | ∀ a : Fin k, c (f a) = a} =
      Fintype.card ({i : Fin n // i ∈ imgᶜ} → Fin k) := by
    rw [← Fintype.card_coe]
    refine (Fintype.card_of_bijective (f := fun g =>
        (⟨mk g, hmk_mem g⟩ : {c : Fin n → Fin k // c ∈ univ.filter fun c => ∀ a, c (f a) = a}))
      ⟨?_, ?_⟩).symm
    · intro g₁ g₂ heq
      funext ⟨i, hi⟩
      have hnot : i ∉ Set.range f := fun ⟨a, ha⟩ =>
        (mem_compl.1 hi) (ha ▸ mem_image_of_mem f (mem_univ a))
      have h := congrFun (congrArg Subtype.val heq) i
      simpa only [mk, Function.extend_apply' _ _ _ hnot, dite_eq_left hi] using h
    · rintro ⟨c, hc⟩
      have hcf := (mem_filter.1 hc).2
      refine ⟨fun ⟨i, _⟩ => c i, Subtype.ext (funext fun i => ?_)⟩
      by_cases hi : i ∈ Set.range f
      · obtain ⟨a, rfl⟩ := hi
        dsimp only
        rw [show mk (fun x => c x.val) (f a) = a from hinj.extend_apply _ _ a, hcf a]
      · have hic : i ∈ imgᶜ := mem_compl.2 fun h => by
          obtain ⟨a, _, ha⟩ := mem_image.1 h
          exact hi ⟨a, ha⟩
        simp only [mk, Function.extend_apply' _ _ _ hi, dite_eq_left hic]
  rw [hbij, Fintype.card_fun, Fintype.card_coe, hcompl_card, Fintype.card_fin]

/-- Number of injective maps `f : Fin k → Fin n` with prescribed `k`-element image `S`: equals
`k!`. -/
private theorem card_filter_injective_image_eq {n k : ℕ} {S : Finset (Fin n)} (hScard : #S = k) :
    #(((univ : Finset (Fin k → Fin n)).filter Function.Injective).filter
        (fun f => univ.image f = S)) = Nat.factorial k := by
  classical
  let eS : Fin k ≃ S := (Fintype.equivOfCardEq (by simp [hScard])).symm
  have hbij :
      #(((univ : Finset (Fin k → Fin n)).filter Function.Injective).filter
          (fun f => univ.image f = S)) = Fintype.card (Equiv.Perm (Fin k)) := by
    rw [← Fintype.card_coe]
    refine (Fintype.card_of_bijective (f := fun σ : Equiv.Perm (Fin k) =>
        (⟨fun a => (eS (σ a)).val, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun a b hab =>
          σ.injective (eS.injective (Subtype.ext hab))⟩, by
          ext i
          simp only [mem_image, mem_univ, true_and]
          refine ⟨fun ⟨a, ha⟩ => ha ▸ (eS (σ a)).property, fun hi => ?_⟩
          refine ⟨σ.symm (eS.symm ⟨i, hi⟩), ?_⟩
          simp only [Equiv.apply_symm_apply]⟩⟩ :
          {f : Fin k → Fin n // f ∈ ((univ : Finset (Fin k → Fin n)).filter
            Function.Injective).filter fun f => univ.image f = S})) ⟨?_, ?_⟩).symm
    · intro σ₁ σ₂ heq
      ext a
      have h := congrFun (congrArg Subtype.val heq) a
      exact congrArg Fin.val (eS.injective (Subtype.ext h))
    · rintro ⟨f, hf⟩
      obtain ⟨hf1, hf2⟩ := mem_filter.1 hf
      have hinj := (mem_filter.1 hf1).2
      have hfS (a : Fin k) : f a ∈ S := hf2 ▸ mem_image_of_mem f (mem_univ a)
      let g : Fin k → Fin k := fun a => eS.symm ⟨f a, hfS a⟩
      have hginj : Function.Injective g := fun a b hab =>
        hinj (congrArg Subtype.val (eS.symm.injective hab))
      refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj),
        Subtype.ext (funext fun a => by simp [g])⟩
  rw [hbij, Fintype.card_perm, Fintype.card_fin]

private theorem expect_disjointBlock_coloring_eq {n k : ℕ} (hk : 0 < k)
    (p : BitString n → ZMod 2) (v : Fin n → ℝ) :
    (𝔼 c : Fin n → Fin k,
        ∑ f ∈ Fintype.piFinset (fun a : Fin k => univ.filter fun i : Fin n => c i = a),
          fourierCoeff (polySign p) (univ.image f) * ∏ a : Fin k, v (f a)) =
      ((Nat.factorial k : ℝ) / (k : ℝ) ^ k) *
        ∑ S : Finset (Fin n) with #S = k, fourierCoeff (polySign p) S * ∏ i ∈ S, v i := by
  let B (c : Fin n → Fin k) (a : Fin k) : Finset (Fin n) := univ.filter fun i => c i = a
  rw [Fintype.expect_eq_sum_div_card]
  have hcard_col : (Fintype.card (Fin n → Fin k) : ℝ) = (k : ℝ) ^ n := by
    simp [Fintype.card_fin]
  rw [hcard_col]
  have hswap :
      (∑ c : Fin n → Fin k, ∑ f ∈ Fintype.piFinset (B c),
          fourierCoeff (polySign p) (univ.image f) * ∏ a : Fin k, v (f a)) =
        ∑ f ∈ (univ : Finset (Fin k → Fin n)).filter Function.Injective,
          (k : ℝ) ^ (n - k) *
            (fourierCoeff (polySign p) (univ.image f) * ∏ a : Fin k, v (f a)) := by
    have hinner (c : Fin n → Fin k) :
        (∑ f ∈ Fintype.piFinset (B c),
            fourierCoeff (polySign p) (univ.image f) * ∏ a : Fin k, v (f a)) =
          ∑ f ∈ (univ : Finset (Fin k → Fin n)).filter Function.Injective,
            if ∀ a : Fin k, c (f a) = a then
              fourierCoeff (polySign p) (univ.image f) * ∏ a : Fin k, v (f a)
            else 0 := by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext f
      simp only [Fintype.mem_piFinset, B, mem_filter, mem_univ, true_and]
      exact ⟨fun hf => ⟨fun a b hab => by rw [← hf a, ← hf b, hab], hf⟩, fun h => h.2⟩
    simp_rw [hinner]
    rw [sum_comm]
    refine sum_congr rfl fun f hf => ?_
    rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
    congr 1
    exact_mod_cast card_filter_comp_eq_id hk (mem_filter.1 hf).2
  have hgroup :
      (∑ f ∈ (univ : Finset (Fin k → Fin n)).filter Function.Injective,
          (k : ℝ) ^ (n - k) *
            (fourierCoeff (polySign p) (univ.image f) * ∏ a : Fin k, v (f a))) =
        (k : ℝ) ^ (n - k) * (Nat.factorial k : ℝ) *
          ∑ S : Finset (Fin n) with #S = k, fourierCoeff (polySign p) S * ∏ i ∈ S, v i := by
    rw [← mul_sum, mul_assoc]
    congr 1
    have hmaps : ∀ f ∈ (univ : Finset (Fin k → Fin n)).filter Function.Injective,
        univ.image f ∈ (univ : Finset (Finset (Fin n))).filter fun S => #S = k := fun f hf => by
      rw [mem_filter]
      exact ⟨mem_univ _, by rw [card_image_of_injective _ (mem_filter.1 hf).2, card_univ,
        Fintype.card_fin]⟩
    rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have hterm_eq : ∀ f ∈ ((univ : Finset (Fin k → Fin n)).filter Function.Injective).filter
        (fun f => univ.image f = S),
        fourierCoeff (polySign p) (univ.image f) * ∏ a : Fin k, v (f a) =
          fourierCoeff (polySign p) S * ∏ i ∈ S, v i := fun f hf => by
      obtain ⟨hf1, hf2⟩ := mem_filter.1 hf
      rw [hf2]
      congr 1
      rw [← hf2, prod_image fun a _ b _ h => (mem_filter.1 hf1).2 h]
    rw [sum_congr rfl hterm_eq, sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast card_filter_injective_image_eq (mem_filter.1 hS).2
  rw [hswap, hgroup]
  by_cases hkn : k ≤ n
  · have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hpow : (k : ℝ) ^ n = (k : ℝ) ^ (n - k) * (k : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [hpow]
    field_simp [hk_ne]
  · have hempty : (univ : Finset (Finset (Fin n))).filter (fun S => #S = k) = ∅ := by
      rw [filter_eq_empty_iff]
      intro S _ hSk
      have := (card_le_univ S).trans_eq (Fintype.card_fin n)
      omega
    simp [hempty]

/-- **Unrestricted signed level-`k` Fourier cancellation bound** ([CHLLTV2026], [Cohen2026PolyPRG]):
for every `p ∈ lowDegree (ZMod 2) (Fin n) d`, `k ≥ 1`, and `v : Fin n → ℝ` with `|v i| ≤ 1`,
`|∑ S with #S = k, fourierCoeff (polySign p) S * ∏ i ∈ S, v i| ≤ (8 * d) ^ k`. -/
theorem abs_sum_level_fourierCoeff_polySign_le {n k d : ℕ} (hk : 1 ≤ k)
    {p : BitString n → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) (Fin n) d)
    (v : Fin n → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    |∑ S : Finset (Fin n) with #S = k, fourierCoeff (polySign p) S * ∏ i ∈ S, v i| ≤
      (8 * (d : ℝ)) ^ k := by
  have hk_pos : 0 < k := by omega
  have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  let B (c : Fin n → Fin k) (a : Fin k) : Finset (Fin n) := univ.filter fun i => c i = a
  have hB_disj (c : Fin n → Fin k) : Pairwise fun a b => Disjoint (B c a) (B c b) :=
    fun a b hab => by
      dsimp only
      rw [disjoint_left]
      intro i ha hb
      exact hab ((mem_filter.1 ha).2.symm.trans (mem_filter.1 hb).2)
  have hcol_bound (c : Fin n → Fin k) :
      |∑ f ∈ Fintype.piFinset (B c),
          fourierCoeff (polySign p) (univ.image f) * ∏ a : Fin k, v (f a)| ≤
        (2 * Real.sqrt 2 * (d : ℝ)) ^ k :=
    abs_sum_disjoint_fourierCoeff_polySign_le hk hp (B c) (hB_disj c) (fun _ => v) (fun _ => hv)
  have havg_le :
      |((Nat.factorial k : ℝ) / (k : ℝ) ^ k) *
          ∑ S : Finset (Fin n) with #S = k, fourierCoeff (polySign p) S * ∏ i ∈ S, v i| ≤
        (2 * Real.sqrt 2 * (d : ℝ)) ^ k := by
    rw [← expect_disjointBlock_coloring_eq hk_pos p v]
    exact (abs_expect_le _ _).trans
      ((expect_le_expect fun c _ => hcol_bound c).trans_eq (by simp))
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) / (k : ℝ) ^ k := by
    have := Nat.factorial_pos k
    positivity
  rw [abs_mul, abs_of_pos hfac_pos, ← le_div_iff₀' hfac_pos] at havg_le
  have hexp_le : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (k : ℝ)) (Nat.cast_nonneg k) (k + 1)
    have hsingle := single_le_sum (s := range (k + 1))
      (f := fun j => (k : ℝ) ^ j / (Nat.factorial j : ℝ))
      (fun j _ => by positivity) (mem_range.2 (Nat.lt_succ_self k))
    exact hsingle.trans hsum
  calc |∑ S : Finset (Fin n) with #S = k, fourierCoeff (polySign p) S * ∏ i ∈ S, v i|
      ≤ (2 * Real.sqrt 2 * (d : ℝ)) ^ k / ((Nat.factorial k : ℝ) / (k : ℝ) ^ k) := havg_le
    _ = ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) * (2 * Real.sqrt 2 * (d : ℝ)) ^ k := by
        rw [div_div_eq_mul_div]
        ring
    _ ≤ Real.exp (k : ℝ) * (2 * Real.sqrt 2 * (d : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_right hexp_le (by positivity)
    _ = (2 * Real.sqrt 2 * Real.exp 1 * (d : ℝ)) ^ k := by
        rw [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_natCast_mul, mul_one],
          ← mul_pow]
        congr 1
        ring
    _ ≤ (8 * (d : ℝ)) ^ k := by
        refine pow_le_pow_left₀ (by positivity) ?_ k
        exact mul_le_mul_of_nonneg_right two_sqrt_two_mul_exp_one_le_eight (Nat.cast_nonneg d)

end Cslib.Probability.CohenPolyPRG
