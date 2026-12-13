/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Grothendieck
public import CslibFrontier.Computability.Communication.PaturiSimon
public import CslibFrontier.Computability.Communication.SignRankMarginSeparation.OrCompose
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Separation of Sign-Rank and Margin Complexity for `OR` of Equality

Applies `oneSided_directSum_orCompose` with the involutory Householder reflection
`W₁ = (2 / m) J_m - I_m` (`oneSidedReflection`) to the `k`-fold `OR` of Equality tests `orEq k m`
over alphabet `Fin m`. For `m ≥ orEqAlphabet k = 6 ^ ((k + 2) * 2 ^ k)`, this yields
`2 ^ (k - 2) ≤ signRank (orEq k m)`, `(k - 2 : ℕ∞) ≤ PrivateCoin.uppComplexityFun (orEq k m)`,
and `Nat.log 2 |Fin k → Fin (orEqAlphabet k)| ≤ 12 * k * (k + 2) *`
`signRank (orEq k (orEqAlphabet k))`, while `marginComplexity (orEq k m) ≤ 2 * k + 1` holds
uniformly for all `k, m`.

## Main definitions

* `Cslib.Communication.orEq`: `OR` of `k` Equality tests over `Fin m`.
* `Cslib.Communication.orEqAlphabet`: explicit doubly-exponential alphabet size
  `6 ^ ((k + 2) * 2 ^ k)`.

## Main results

* `Cslib.Communication.two_pow_le_four_mul_signRank_orEq`,
  `Cslib.Communication.two_pow_sub_two_le_signRank_orEq`,
  `Cslib.Communication.sub_two_le_uppComplexityFun_orEq`,
  `Cslib.Communication.marginComplexity_orEq_le`: sign-rank, `UPP`, and margin-complexity bounds
  for `orEq`.
* `Cslib.Communication.exponential_signRank_marginComplexity_separation`,
  `Cslib.Communication.log_card_le_mul_signRank_orEq`: unconditional exponential separation of
  sign-rank and margin complexity and logarithmic matrix-size lower bound for `orEq`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Matrix
open scoped BigOperators RealInnerProductSpace

public section

namespace Cslib.Communication

/-! ### Section 6: Explicit `OR` of Equality Tests and Exponential Separation -/

/-- The `OR` of `k` Equality tests over the alphabet `Fin m`: `orEq k m x y = true` iff
`∃ i : Fin k, x i = y i`. -/
@[expose] def orEq (k m : ℕ) : (Fin k → Fin m) → (Fin k → Fin m) → Bool :=
  orCompose k (equality (X := Fin m))

/-- Explicit doubly-exponential alphabet size `6 ^ ((k + 2) * 2 ^ k)` guaranteeing the exponential
sign-rank lower bound for `orEq k m`. -/
@[expose] def orEqAlphabet (k : ℕ) : ℕ :=
  6 ^ ((k + 2) * 2 ^ k)

/-- The involutory Householder reflection `(2 / m) J_m - I_m` on `Fin m`: orthogonal (`‖W‖ = 1`),
uniformly equal to `2 / m` off the diagonal (`equality = false`), and `ℓ¹` mass at most `3 m`. -/
private noncomputable def oneSidedReflection (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun x y => if x = y then 2 / (m : ℝ) - 1 else 2 / (m : ℝ)

/-- Orthogonality of `oneSidedReflection m` on `ℓ²(Fin m)`. -/
private theorem oneSidedReflection_sum_mulVec_sq {m : ℕ} (hm : 1 ≤ m) (q : Fin m → ℝ) :
    ∑ x : Fin m, (oneSidedReflection m *ᵥ q) x ^ 2 = ∑ y : Fin m, q y ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  set S : ℝ := ∑ y : Fin m, q y
  have hmv : ∀ x : Fin m, (oneSidedReflection m *ᵥ q) x = (2 / (m : ℝ)) * S - q x := by
    intro x
    simp only [Matrix.mulVec, dotProduct, oneSidedReflection, Matrix.of_apply]
    have hsplit : (∑ y : Fin m, (if x = y then 2 / (m : ℝ) - 1 else 2 / (m : ℝ)) * q y) =
        ∑ y : Fin m, ((2 / (m : ℝ)) * q y - if x = y then q y else 0) :=
      sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [hsplit, sum_sub_distrib, ← mul_sum]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    rfl
  simp_rw [hmv]
  have hexp : ∀ x : Fin m, ((2 / (m : ℝ)) * S - q x) ^ 2 =
      (2 / (m : ℝ)) ^ 2 * S ^ 2 - (4 / (m : ℝ)) * S * q x + q x ^ 2 := fun x => by ring
  simp_rw [hexp]
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum]
  have hcancel : (m : ℝ) * ((2 / (m : ℝ)) ^ 2 * S ^ 2) - (4 / (m : ℝ)) * S * S = 0 := by
    have hm4 : (m : ℝ) * (2 / (m : ℝ)) ^ 2 = 4 / (m : ℝ) := by
      rw [div_pow, sq (m : ℝ), ← div_div, mul_div_cancel₀ _ hm_pos.ne']
      norm_num
    rw [← mul_assoc, hm4]
    ring
  linarith

/-- Entrywise `ℓ¹` bound `∑ |oneSidedReflection m| ≤ 3 m` for `m ≥ 2`. -/
private theorem oneSidedReflection_sum_abs_le {m : ℕ} (hm : 2 ≤ m) :
    ∑ x : Fin m, ∑ y : Fin m, |oneSidedReflection m x y| ≤ 3 * (m : ℝ) := by
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hrow : ∀ x : Fin m, ∑ y : Fin m, |oneSidedReflection m x y| ≤ 3 := by
    intro x
    have hterm : ∀ y : Fin m, |oneSidedReflection m x y| =
        if x = y then 1 - 2 / (m : ℝ) else 2 / (m : ℝ) := by
      intro y
      simp only [oneSidedReflection, Matrix.of_apply]
      split_ifs
      · rw [abs_of_nonpos]
        · ring
        · rw [sub_nonpos, div_le_one hm_pos]
          exact hm_ge2
      · exact abs_of_pos (div_pos two_pos hm_pos)
    simp_rw [hterm]
    have hsplit : (∑ y : Fin m, if x = y then 1 - 2 / (m : ℝ) else 2 / (m : ℝ)) =
        ∑ y : Fin m, ((2 / (m : ℝ)) + if x = y then 1 - 4 / (m : ℝ) else 0) :=
      sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [hsplit, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    have h1 : (m : ℝ) * (2 / (m : ℝ)) = 2 := mul_div_cancel₀ 2 hm_pos.ne'
    have h2 : 0 ≤ 4 / (m : ℝ) := by positivity
    linarith
  calc ∑ x : Fin m, ∑ y : Fin m, |oneSidedReflection m x y|
      ≤ ∑ _x : Fin m, (3 : ℝ) := sum_le_sum fun x _ => hrow x
    _ = 3 * (m : ℝ) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- Number of `true` entries of `equality` on `Fin m` is `m`. -/
private theorem card_equality_true (m : ℕ) :
    #{p : Fin m × Fin m | equality p.1 p.2 = true} = m := by
  have hfilter : (univ.filter fun p : Fin m × Fin m => equality p.1 p.2 = true) =
      univ.image (fun x : Fin m => (x, x)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, equality, decide_eq_true_eq, mem_image]
    constructor
    · intro hab
      exact ⟨a, hab ▸ rfl⟩
    · rintro ⟨x, hx⟩
      cases hx
      rfl
  rw [hfilter, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_univ,
    Fintype.card_fin]

/-- Any alphabet `m ≥ orEqAlphabet k` has size at least `6`. -/
private theorem six_le_of_orEqAlphabet_le {k m : ℕ} (hm : orEqAlphabet k ≤ m) : 6 ≤ m := by
  have h1 : 1 ≤ (k + 2) * 2 ^ k := Nat.mul_pos (by omega) (Nat.two_pow_pos k)
  have h2 : 6 ≤ 6 ^ ((k + 2) * 2 ^ k) := le_trans (by norm_num : 6 ≤ 6 ^ 1)
    (Nat.pow_le_pow_right (by norm_num) h1)
  exact h2.trans hm

/-- Covering-number sparsity verification for `orEq k m` when `m ≥ orEqAlphabet k`. -/
private theorem orEq_covering_bound {k m d : ℕ} (hm : orEqAlphabet k ≤ m)
    (hd : 4 * (d : ℝ) < (2 : ℝ) ^ k) :
    ((Nat.ceil (2 * √(d : ℝ) / (1 / 3 : ℝ) ^ k) + 1 : ℕ) : ℝ) ^ d *
      ((k : ℝ) * (1 / (m : ℝ))) ≤ 1 := by
  have hm_ge6 : 6 ≤ m := six_le_of_orEqAlphabet_le hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hd_le : (d : ℝ) ≤ (2 : ℝ) ^ k := by linarith
  have hd_nat : d ≤ 2 ^ k := by exact_mod_cast hd_le
  have hsqrt_d : √(d : ℝ) ≤ (2 : ℝ) ^ k := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    calc √(d : ℝ) ≤ √((2 : ℝ) ^ k) := Real.sqrt_le_sqrt hd_le
      _ ≤ √(((2 : ℝ) ^ k) ^ 2) :=
          Real.sqrt_le_sqrt (by simpa only [sq] using le_mul_of_one_le_left (by positivity) h1)
      _ = (2 : ℝ) ^ k := Real.sqrt_sq (by positivity)
  have hceil_arg : 2 * √(d : ℝ) / ((1 : ℝ) / 3) ^ k ≤ 2 * (6 : ℝ) ^ k := by
    rw [one_div, inv_pow, div_inv_eq_mul]
    calc 2 * √(d : ℝ) * (3 : ℝ) ^ k
        ≤ 2 * (2 : ℝ) ^ k * (3 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrt_d zero_le_two) (by positivity)
      _ = 2 * (6 : ℝ) ^ k := by
          rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
          ring
  have hm₀_le : ((Nat.ceil (2 * √(d : ℝ) / ((1 : ℝ) / 3) ^ k) + 1 : ℕ) : ℝ) ≤
      (6 : ℝ) ^ (k + 1) := by
    have hceil_lt : (Nat.ceil (2 * √(d : ℝ) / ((1 : ℝ) / 3) ^ k) : ℝ) < 2 * (6 : ℝ) ^ k + 1 := by
      have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * √(d : ℝ) / ((1 : ℝ) / 3) ^ k)
      linarith
    have h6k : (1 : ℝ) ≤ (6 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith
  have hpow_le : ((Nat.ceil (2 * √(d : ℝ) / ((1 : ℝ) / 3) ^ k) + 1 : ℕ) : ℝ) ^ d ≤
      (6 : ℝ) ^ ((k + 1) * 2 ^ k) := by
    calc ((Nat.ceil (2 * √(d : ℝ) / ((1 : ℝ) / 3) ^ k) + 1 : ℕ) : ℝ) ^ d
        ≤ ((6 : ℝ) ^ (k + 1)) ^ d := pow_le_pow_left₀ (by positivity) hm₀_le d
      _ = (6 : ℝ) ^ ((k + 1) * d) := (pow_mul (6 : ℝ) (k + 1) d).symm
      _ ≤ (6 : ℝ) ^ ((k + 1) * 2 ^ k) :=
          pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left (k + 1) hd_nat)
  have hk_le_6 : (k : ℝ) ≤ (6 : ℝ) ^ (2 ^ k) := by
    have h1 : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ 6 ^ (2 ^ k) :=
      le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by norm_num) _)
    exact_mod_cast h1.trans h2
  have hprod_le_m : (6 : ℝ) ^ ((k + 1) * 2 ^ k) * (k : ℝ) ≤ (m : ℝ) := by
    calc (6 : ℝ) ^ ((k + 1) * 2 ^ k) * (k : ℝ)
        ≤ (6 : ℝ) ^ ((k + 1) * 2 ^ k) * (6 : ℝ) ^ (2 ^ k) :=
          mul_le_mul_of_nonneg_left hk_le_6 (by positivity)
      _ = (6 : ℝ) ^ ((k + 2) * 2 ^ k) := by
          rw [← pow_add]
          congr 1
          ring
      _ ≤ (m : ℝ) := by exact_mod_cast hm
  have hfinal : ((Nat.ceil (2 * √(d : ℝ) / ((1 : ℝ) / 3) ^ k) + 1 : ℕ) : ℝ) ^ d *
        (k : ℝ) ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg k)).trans hprod_le_m
  rw [mul_one_div, ← mul_div_assoc, div_le_one hm_pos]
  exact hfinal

/-- Sparse-mass inequality `(2 ^ k) * (k / m) ≤ 1` when `k ≥ 1` and `m ≥ orEqAlphabet k`. -/
private theorem orEq_sparse_mass_bound {k m : ℕ} (hk : 1 ≤ k) (hm : orEqAlphabet k ≤ m) :
    (2 : ℝ) ^ k * ((k : ℝ) * (1 / (m : ℝ))) ≤ 1 := by
  have hm_ge6 : 6 ≤ m := six_le_of_orEqAlphabet_le hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  rw [mul_one_div, ← mul_div_assoc, div_le_one hm_pos]
  have h1 : 2 ^ k * k ≤ 6 ^ ((k + 2) * 2 ^ k) := by
    have hk2 : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    have h2k : 2 ^ k * k ≤ 2 ^ (2 * k) := by
      calc 2 ^ k * k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_left _ hk2
        _ = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
    have hexp : 2 * k ≤ (k + 2) * 2 ^ k := by
      have h2 : 2 ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk
      calc 2 * k = k * 2 := Nat.mul_comm 2 k
        _ ≤ (k + 2) * 2 ^ k := Nat.mul_le_mul (by omega) h2
    calc 2 ^ k * k ≤ 2 ^ (2 * k) := h2k
      _ ≤ 6 ^ (2 * k) := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 6 ^ ((k + 2) * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) hexp
  exact_mod_cast h1.trans hm

/-- **Exponential sign-rank lower bound for `orEq k m`:**
for every `k ≥ 1` and `m ≥ orEqAlphabet k = 6 ^ ((k + 2) * 2 ^ k)`,
`2 ^ k ≤ 4 * signRank (orEq k m)`. -/
theorem two_pow_le_four_mul_signRank_orEq {k m : ℕ} (hk : 1 ≤ k) (hm : orEqAlphabet k ≤ m) :
    2 ^ k ≤ 4 * signRank (orEq k m) := by
  have hm_ge6 : 6 ≤ m := six_le_of_orEqAlphabet_le hm
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hsqrtN : √((Fintype.card (Fin m) : ℝ) * Fintype.card (Fin m)) = (m : ℝ) := by
    simp only [Fintype.card_fin]
    exact Real.sqrt_mul_self hm_pos.le
  have hα : (2 / (m : ℝ)) * √((Fintype.card (Fin m) : ℝ) * Fintype.card (Fin m)) / 1 = 2 := by
    rw [hsqrtN, div_one, div_mul_cancel₀ 2 hm_pos.ne']
  have hp₀ : (#{p : Fin m × Fin m | equality p.1 p.2 = true} : ℝ) /
      ((Fintype.card (Fin m) : ℝ) * Fintype.card (Fin m)) = 1 / (m : ℝ) := by
    rw [card_equality_true]
    simp only [Fintype.card_fin, ← div_div, div_self hm_pos.ne']
  have hbase := oneSided_directSum_orCompose (equality (X := Fin m)) (oneSidedReflection m)
    (μ := 2 / (m : ℝ)) (lam := 1) (L := 3)
    (by positivity) zero_lt_one (by norm_num)
    (fun q => by
      rw [one_pow, one_mul]
      exact (oneSidedReflection_sum_mulVec_sq (by omega) q).le)
    (fun x y hxy => by
      simp only [equality, decide_eq_false_iff_not] at hxy
      simp only [oneSidedReflection, Matrix.of_apply, hxy, ↓reduceIte, le_rfl])
    (by
      rw [hsqrtN]
      exact oneSidedReflection_sum_abs_le (by omega))
    hk
    (fun d hd => by
      rw [hα] at hd
      rw [hp₀]
      exact orEq_covering_bound hm hd)
    (by
      rw [hα, hp₀]
      exact orEq_sparse_mass_bound hk hm)
  rw [hα] at hbase
  exact_mod_cast hbase

/-- For `k ≥ 2` and `m ≥ orEqAlphabet k`, `2 ^ (k - 2) ≤ signRank (orEq k m)`. -/
theorem two_pow_sub_two_le_signRank_orEq {k m : ℕ} (hk : 2 ≤ k) (hm : orEqAlphabet k ≤ m) :
    2 ^ (k - 2) ≤ signRank (orEq k m) := by
  have h := two_pow_le_four_mul_signRank_orEq (by omega) hm
  have hpow : 2 ^ k = 4 * 2 ^ (k - 2) := by
    have hk' : k = (k - 2) + 2 := by omega
    conv_lhs => rw [hk', pow_add]
    ring
  rw [hpow] at h
  exact Nat.le_of_mul_le_mul_left h (by norm_num)

/-- Unbounded-error communication complexity lower bound for `orEq k m` via Paturi–Simon:
for `k ≥ 2` and `m ≥ orEqAlphabet k`, `(k - 2 : ℕ∞) ≤ PrivateCoin.uppComplexityFun (orEq k m)`. -/
theorem sub_two_le_uppComplexityFun_orEq {k m : ℕ} (hk : 2 ≤ k) (hm : orEqAlphabet k ≤ m) :
    ((k - 2 : ℕ) : ℕ∞) ≤ PrivateCoin.uppComplexityFun (orEq k m) := by
  have hsr := two_pow_sub_two_le_signRank_orEq hk hm
  have hclog : k - 2 ≤ Nat.clog 2 (signRank (orEq k m)) := by
    calc k - 2 = Nat.clog 2 (2 ^ (k - 2)) := (Nat.clog_pow 2 (k - 2) one_lt_two).symm
      _ ≤ Nat.clog 2 (signRank (orEq k m)) := Nat.clog_mono_right 2 hsr
  exact (Nat.cast_le.2 hclog).trans (PrivateCoin.clog_signRank_le_uppComplexityFun (orEq k m))

/-- Factorization norm of the identity matrix is at most `1`. -/
private theorem hasFactorNorm_one_identity (m : ℕ) :
    HasFactorNorm 1 (1 : Matrix (Fin m) (Fin m) ℝ) := by
  let u : Fin m → EuclideanSpace ℝ (Fin m) := fun x =>
    WithLp.toLp 2 (fun i : Fin m => if i = x then (1 : ℝ) else 0)
  have hunorm : ∀ x : Fin m, ‖u x‖ ≤ 1 := by
    intro x
    have hsq : ‖u x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ i : Fin m, ‖if i = x then (1 : ℝ) else 0‖ ^ 2 = 1
      simp only [apply_ite norm, norm_one, norm_zero, apply_ite (· ^ 2), one_pow,
        zero_pow (by norm_num : 2 ≠ 0), sum_ite_eq', mem_univ, ↓reduceIte]
    exact ((sq_eq_sq₀ (norm_nonneg (u x)) zero_le_one).1 (by simpa only [one_pow] using hsq)).le
  refine ⟨zero_le_one, m, u, u, hunorm, hunorm, ?_⟩
  · intro x y
    change (1 : Matrix (Fin m) (Fin m) ℝ) x y = ⟪u x, u y⟫
    rw [PiLp.inner_apply, Matrix.one_apply]
    change (if x = y then (1 : ℝ) else 0) =
      ∑ i : Fin m, inner ℝ (if i = x then (1 : ℝ) else 0) (if i = y then (1 : ℝ) else 0)
    have hterm : ∀ i : Fin m,
        inner ℝ (if i = x then (1 : ℝ) else 0) (if i = y then (1 : ℝ) else 0) =
          if i = x then (if x = y then (1 : ℝ) else 0) else 0 := by
      intro i
      by_cases hix : i = x
      · subst hix
        by_cases hxy : i = y
        · subst hxy
          simp only [↓reduceIte, RCLike.inner_apply, conj_trivial, mul_one]
        · simp only [↓reduceIte, hxy, inner_zero_right]
      · simp only [hix, ↓reduceIte, inner_zero_left]
    simp only [hterm, sum_ite_eq', mem_univ, ↓reduceIte]

/-- **Linear margin complexity upper bound for `orEq k m`** (independent of alphabet size `m`!):
`marginComplexity (orEq k m) ≤ 2 * k + 1` for all `k, m`. -/
theorem marginComplexity_orEq_le (k m : ℕ) :
    marginComplexity (orEq k m) ≤ 2 * (k : ℝ) + 1 := by
  let E : Fin k → Matrix (Fin k → Fin m) (Fin k → Fin m) ℝ :=
    fun i => (1 : Matrix (Fin m) (Fin m) ℝ).submatrix (fun x => x i) (fun y => y i)
  have hEi : ∀ i : Fin k, HasFactorNorm 1 (E i) :=
    fun i => (hasFactorNorm_one_identity m).submatrix (fun x : Fin k → Fin m => x i)
      (fun y : Fin k → Fin m => y i)
  have hsum : HasFactorNorm (k : ℝ) (∑ i : Fin k, E i) := by
    have h := HasFactorNorm.finset_sum (univ : Finset (Fin k)) (fun _ => (1 : ℝ)) E
      (fun i _ => hEi i)
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using h
  have h2sum : HasFactorNorm (2 * (k : ℝ)) ((2 : ℝ) • ∑ i : Fin k, E i) := by
    simpa only [abs_of_pos (two_pos (α := ℝ))] using hsum.smul (2 : ℝ)
  let F : Matrix (Fin k → Fin m) (Fin k → Fin m) ℝ :=
    Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • ∑ i : Fin k, E i
  have hF : HasFactorNorm (2 * (k : ℝ) + 1) F := by
    have hc : HasFactorNorm 1 (Matrix.of fun (_ _ : Fin k → Fin m) => (1 : ℝ)) := by
      simpa only [abs_one] using HasFactorNorm.const (X := Fin k → Fin m) (Y := Fin k → Fin m) 1
    simpa only [add_comm] using hc.sub h2sum
  refine marginComplexity_le hF fun x y => ?_
  have hF_eval : F x y = 1 - 2 * ∑ i : Fin k, if x i = y i then (1 : ℝ) else 0 := by
    simp only [F, E, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sum_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [hF_eval]
  cases hf : orEq k m x y
  · simp only [signMatrix_apply, hf, Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [orEq, orCompose_eq_false_iff] at hf
    have hzero : (∑ i : Fin k, if x i = y i then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun i _ => by
        have hne : x i ≠ y i := by simpa only [equality, decide_eq_false_iff_not] using hf i
        simp only [hne, ↓reduceIte]
    rw [hzero]
    norm_num
  · simp only [signMatrix_apply, hf, ↓reduceIte, mul_neg, mul_one]
    rw [orEq, orCompose_eq_true_iff] at hf
    obtain ⟨i₀, hi₀⟩ := hf
    have heq : x i₀ = y i₀ := by simpa only [equality, decide_eq_true_eq] using hi₀
    have hge1 : (1 : ℝ) ≤ ∑ i : Fin k, if x i = y i then (1 : ℝ) else 0 := by
      have hsingle := single_le_sum (f := fun i : Fin k => if x i = y i then (1 : ℝ) else 0)
        (fun i _ => by split_ifs <;> norm_num) (mem_univ i₀)
      simpa only [heq, ↓reduceIte] using hsingle
    linarith

/-- **Headline Theorem: Exponential Separation of Sign-Rank and Margin Complexity for Explicit
Total Sign Matrices.**
For every `k ≥ 2`, the explicit total Boolean matrix `orEq k (orEqAlphabet k)` satisfies:
1. `marginComplexity (orEq k (orEqAlphabet k)) ≤ 2 * k + 1` (linear in `k`),
2. `2 ^ (k - 2) ≤ signRank (orEq k (orEqAlphabet k))` (exponential in `k`), and
3. `(k - 2 : ℕ∞) ≤ PrivateCoin.uppComplexityFun (orEq k (orEqAlphabet k))`. -/
theorem exponential_signRank_marginComplexity_separation {k : ℕ} (hk : 2 ≤ k) :
    marginComplexity (orEq k (orEqAlphabet k)) ≤ 2 * (k : ℝ) + 1 ∧
      2 ^ (k - 2) ≤ signRank (orEq k (orEqAlphabet k)) ∧
      ((k - 2 : ℕ) : ℕ∞) ≤ PrivateCoin.uppComplexityFun (orEq k (orEqAlphabet k)) :=
  ⟨marginComplexity_orEq_le k (orEqAlphabet k),
    two_pow_sub_two_le_signRank_orEq hk le_rfl,
    sub_two_le_uppComplexityFun_orEq hk le_rfl⟩

/-- **Logarithmic matrix-size lower bound on `signRank (orEq k (orEqAlphabet k))`:**
for `k ≥ 1`, letting `N = |Fin k → Fin (orEqAlphabet k)|` be the side length of
`orEq k (orEqAlphabet k)`, we have
`Nat.log 2 N ≤ 12 * k * (k + 2) * signRank (orEq k (orEqAlphabet k))` while
`marginComplexity (orEq k (orEqAlphabet k)) ≤ 2 * k + 1`. -/
theorem log_card_le_mul_signRank_orEq {k : ℕ} (hk : 1 ≤ k) :
    Nat.log 2 (Fintype.card (Fin k → Fin (orEqAlphabet k))) ≤
      12 * k * (k + 2) * signRank (orEq k (orEqAlphabet k)) := by
  have hcard : Fintype.card (Fin k → Fin (orEqAlphabet k)) ≤ 2 ^ (3 * k * (k + 2) * 2 ^ k) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, orEqAlphabet, ← pow_mul]
    calc 6 ^ ((k + 2) * 2 ^ k * k)
        ≤ (2 ^ 3) ^ ((k + 2) * 2 ^ k * k) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (3 * k * (k + 2) * 2 ^ k) := by
          rw [← pow_mul]
          congr 1
          ring
  have hlog : Nat.log 2 (Fintype.card (Fin k → Fin (orEqAlphabet k))) ≤
      3 * k * (k + 2) * 2 ^ k := by
    calc Nat.log 2 (Fintype.card (Fin k → Fin (orEqAlphabet k)))
        ≤ Nat.log 2 (2 ^ (3 * k * (k + 2) * 2 ^ k)) := Nat.log_mono_right hcard
      _ = 3 * k * (k + 2) * 2 ^ k := Nat.log_pow one_lt_two _
  have hsr := two_pow_le_four_mul_signRank_orEq hk le_rfl
  calc Nat.log 2 (Fintype.card (Fin k → Fin (orEqAlphabet k)))
      ≤ 3 * k * (k + 2) * 2 ^ k := hlog
    _ ≤ 3 * k * (k + 2) * (4 * signRank (orEq k (orEqAlphabet k))) :=
        Nat.mul_le_mul_left _ hsr
    _ = 12 * k * (k + 2) * signRank (orEq k (orEqAlphabet k)) := by ring

end Cslib.Communication
