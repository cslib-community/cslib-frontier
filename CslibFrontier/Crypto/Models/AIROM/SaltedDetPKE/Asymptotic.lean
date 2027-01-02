/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.BFROM
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.Bounds
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Balanced-Budget Asymptotic `AI-ROM` Lifts for Salted Encrypt-with-Hash

Defines the single balanced bit-fixing budget
`balancedBudget n S T q |Salt| := Nat.sqrt ((S + n + 1) * (T + q) * |Salt|) + 1` and lifts the
concrete `(S, T)`-`AI-ROM` bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.Bounds` to sharp `Filter.Eventually`
`Negligible` statements with closed `T = 1` concrete and asymptotic non-vacuity witnesses.

**Scope disclosure (tracking issue #25914):** Every conditional `*_of_pke_le` theorem assumes an
upper bound `epsPke` directly on `basePkeMultiIndCpaGame` instantiated with the proof-built
reductions `ewhHitAdv` and `ewhFwdAdv` without an adversary efficiency class or reduction
efficiency certificate. Standalone computational `IND-CPA` -> `PRIV-CDA` security remains open.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedDetPKE.balancedBudget`: single balanced bit-fixing budget `P*`.

## Main results

* `Cslib.Crypto.AIROM.SaltedDetPKE.negligible_airom_saltedEwH_real_rand_of_pke_le`,
  `negligible_airom_saltedEwH_priv_of_pke_le`,
  `negligible_airom_saltedEwH_priv1_of_pke_le`: sharp `Filter.Eventually` `Negligible` lifts at
  `balancedBudget`.
-/

namespace Cslib.Crypto.AIROM.SaltedDetPKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-- Single balanced bit-fixing budget `P* = Nat.sqrt ((S + n + 1) * (T + q) * |Salt|) + 1`,
balancing the bit-fixing hit term `P / |Salt|` against the presampling term
`(S + n + 1) * (T + q) / P`. -/
@[expose] public def balancedBudget (n S T q saltCard : ℕ) : ℕ :=
  Nat.sqrt ((S + (n + 1)) * (T + q) * saltCard) + 1

private theorem balancedBudget_bounds (n S T q saltCard : ℕ) (hs : 1 ≤ saltCard) :
    let P := balancedBudget n S T q saltCard
    let A := (S + (n + 1)) * (T + q)
    1 ≤ P ∧
      (P : ℝ) / (saltCard : ℝ) ≤ Real.sqrt ((A : ℝ) / (saltCard : ℝ)) + 1 / (saltCard : ℝ) ∧
      (A : ℝ) / (P : ℝ) ≤ Real.sqrt ((A : ℝ) / (saltCard : ℝ)) := by
  intro P A
  have hs_pos : (0 : ℝ) < (saltCard : ℝ) := by exact_mod_cast hs
  have hsq_le : (Nat.sqrt (A * saltCard) : ℝ) ≤ Real.sqrt ((A : ℝ) * (saltCard : ℝ)) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
    exact_mod_cast (by simpa [sq] using Nat.sqrt_le (A * saltCard))
  have hsq_ge : Real.sqrt ((A : ℝ) * (saltCard : ℝ)) ≤ (P : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast (Nat.lt_succ_sqrt (A * saltCard)).le.trans_eq (by
      dsimp only [P, balancedBudget]
      rw [sq])
  have hdiv1 : (P : ℝ) / (saltCard : ℝ) ≤
      Real.sqrt ((A : ℝ) / (saltCard : ℝ)) + 1 / (saltCard : ℝ) := by
    have hP_le : (P : ℝ) ≤ Real.sqrt ((A : ℝ) * (saltCard : ℝ)) + 1 := by
      dsimp only [P, balancedBudget]
      push_cast
      linarith
    have hsqrt_div : Real.sqrt ((A : ℝ) * (saltCard : ℝ)) / (saltCard : ℝ) =
        Real.sqrt ((A : ℝ) / (saltCard : ℝ)) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
      field_simp [(Real.sqrt_pos.mpr hs_pos).ne']
      rw [Real.sq_sqrt hs_pos.le]
    calc (P : ℝ) / (saltCard : ℝ)
        ≤ (Real.sqrt ((A : ℝ) * (saltCard : ℝ)) + 1) / (saltCard : ℝ) :=
          div_le_div_of_nonneg_right hP_le hs_pos.le
      _ = Real.sqrt ((A : ℝ) * (saltCard : ℝ)) / (saltCard : ℝ) + 1 / (saltCard : ℝ) :=
          add_div _ _ _
      _ = Real.sqrt ((A : ℝ) / (saltCard : ℝ)) + 1 / (saltCard : ℝ) := by rw [hsqrt_div]
  have hdiv2 : (A : ℝ) / (P : ℝ) ≤ Real.sqrt ((A : ℝ) / (saltCard : ℝ)) := by
    by_cases hA : A = 0
    · simp [hA]
    · have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA
      have hroot_pos : 0 < Real.sqrt ((A : ℝ) * (saltCard : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos hA_pos hs_pos)
      calc (A : ℝ) / (P : ℝ)
          ≤ (A : ℝ) / Real.sqrt ((A : ℝ) * (saltCard : ℝ)) :=
            div_le_div_of_nonneg_left hA_pos.le hroot_pos hsq_ge
        _ = Real.sqrt ((A : ℝ) / (saltCard : ℝ)) := by
            rw [Real.sqrt_mul hA_pos.le, Real.sqrt_div hA_pos.le]
            field_simp [(Real.sqrt_pos.mpr hA_pos).ne', (Real.sqrt_pos.mpr hs_pos).ne']
            rw [Real.sq_sqrt hA_pos.le]
  exact ⟨Nat.succ_pos _, hdiv1, hdiv2⟩

private theorem balanced_terms_le (n S T q saltCard : ℕ) (mu : ℝ)
    (hs : 2 ^ n ≤ saltCard) :
    let P := balancedBudget n S T q saltCard
    let rt := Real.sqrt ((((S + (n + 1)) * (T + q) : ℕ) : ℝ) / (saltCard : ℝ))
    1 ≤ P ∧
      (q : ℝ) * (P : ℝ) * min mu 1 / (saltCard : ℝ) ≤ (q : ℝ) * (rt + ((2 : ℝ) ^ n)⁻¹) ∧
      (q : ℝ) * (T : ℝ) * min mu 1 ≤ (q : ℝ) * (T : ℝ) * mu ∧
      2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T + q : ℕ) : ℝ) / (P : ℝ) ≤ 2 * rt := by
  intro P rt
  obtain ⟨hP, hd1, hd2⟩ := balancedBudget_bounds n S T q saltCard (le_trans Nat.one_le_two_pow hs)
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have hs' : 1 / (saltCard : ℝ) ≤ 1 / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hs)
  have ht1 : (q : ℝ) * (P : ℝ) * min mu 1 / (saltCard : ℝ) ≤ (q : ℝ) * (rt + ((2 : ℝ) ^ n)⁻¹) := by
    have heq : (q : ℝ) * (P : ℝ) * min mu 1 / (saltCard : ℝ) =
        (q : ℝ) * min mu 1 * ((P : ℝ) / (saltCard : ℝ)) := by ring
    rw [heq]
    calc _ ≤ (q : ℝ) * 1 * ((P : ℝ) / (saltCard : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) (by positivity)
      _ ≤ _ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left
            (hd1.trans (add_le_add le_rfl (by simpa [one_div] using hs'))) (by positivity)
  have ht3 : 2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T + q : ℕ) : ℝ) / (P : ℝ) ≤
      2 * rt := by
    have heq : 2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T + q : ℕ) : ℝ) / (P : ℝ) =
        2 * Real.log 2 * ((((S + (n + 1)) * (T + q) : ℕ) : ℝ) / (P : ℝ)) := by
      push_cast
      ring
    rw [heq]
    have hlog2 : 2 * Real.log 2 ≤ 2 := by linarith
    exact (mul_le_mul hlog2 hd2 (by positivity) zero_le_two).trans_eq (by ring)
  exact ⟨hP, ht1, mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity), ht3⟩

private theorem negligible_sqrt {f : ℕ → ℝ≥0} (hf : Negligible f) :
    Negligible (fun n => Real.toNNReal (Real.sqrt (f n))) := by
  refine negligible_iff_eventually_le_inv_pow.mpr fun k => ?_
  filter_upwards [negligible_iff_eventually_le_inv_pow.mp hf (2 * k)] with n hn
  apply NNReal.coe_le_coe.mp
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow,
    NNReal.coe_natCast]
  have hfn : (f n : ℝ) ≤ 1 / ((n : ℝ) ^ k) ^ 2 := by
    have h := NNReal.coe_le_coe.mpr hn
    push_cast at h
    simpa [pow_mul', one_div] using h
  refine (Real.sqrt_le_sqrt hfn).trans_eq ?_
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]

private theorem hasMaxMarginalProb_min_one {M : Type} {q : ℕ}
    (msgSamp : ProbComp (Fin q → M)) {mu : ℝ} (hmax : HasMaxMarginalProb msgSamp mu) :
    HasMaxMarginalProb msgSamp (min mu 1) :=
  fun i m => le_min (hmax i m) (Probability.PMF.toReal_apply_le_one _ _)

section Asymptotic

variable {Salt PK SK M R C : ℕ → Type} {q S T : ℕ → ℕ} {mu epsPke : ℕ → ℝ≥0}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (PK n)] [∀ n, DecidableEq (PK n)]
  [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
  [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)]

omit [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)] in
private theorem negligible_balanced_root
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n)) :
    Negligible fun n => Real.toNNReal (Real.sqrt
      ((((S n + (n + 1)) * (T n + q n) : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ))) := by
  let ratio : ℕ → ℝ≥0 := fun n =>
    (((S n + (n + 1)) * (T n + q n) : ℕ) : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)
  have hratio : Negligible ratio := by
    let maj : ℕ → ℝ≥0 := fun n =>
      ((T n + q n : ℕ) : ℝ≥0) * ((S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) +
        (((n + 1) * (T n + q n) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
    have hmaj : Negligible maj := by
      have h1 : Negligible fun n =>
          ((T n + q n : ℕ) : ℝ≥0) * ((S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) :=
        hSaltS.polynomiallyBounded_mul (hT.add hq)
      have h2 : Negligible fun n => (((n + 1) * (T n + q n) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := by
        have hp : PolynomiallyBounded fun n => (n + 1) * (T n + q n) :=
          (PolynomiallyBounded.id.add (.const 1)).mul (hT.add hq)
        negligible
      exact h1.add h2
    refine negligible_of_eventually_le hmaj ?_
    filter_upwards [hSalt] with n hs
    have hs' : (2 : ℝ≥0) ^ n ≤ (Fintype.card (Salt n) : ℝ≥0) := by exact_mod_cast hs
    dsimp only [ratio, maj]
    push_cast
    calc ((S n : ℝ≥0) + ((n : ℝ≥0) + 1)) * ((T n : ℝ≥0) + (q n : ℝ≥0)) /
            (Fintype.card (Salt n) : ℝ≥0)
        = ((T n : ℝ≥0) + (q n : ℝ≥0)) * ((S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) +
            (((n : ℝ≥0) + 1) * ((T n : ℝ≥0) + (q n : ℝ≥0))) /
              (Fintype.card (Salt n) : ℝ≥0) := by ring
      _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left zero_le (by positivity) hs') _
  convert negligible_sqrt hratio using 2 with n
  simp [ratio]

/-- Sharp `Filter.Eventually` `Negligible` lift for real-vs-rand at single balanced budget
`balancedBudget n (S n) (T n) (q n) |Salt n|` (tracking issue #25914; no adversary efficiency
class or reduction efficiency certificate). -/
public theorem negligible_airom_saltedEwH_real_rand_of_pke_le
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hQueryMu : Negligible fun n => ((q n * T n : ℕ) : ℝ≥0) * mu n)
    (hPkeNeg : Negligible epsPke)
    (E : ∀ n, BasePKE (PK n) (SK n) (M n) (R n) (C n))
    (msgSamp : ∀ n, ProbComp (Fin (q n) → M n))
    (huniq : ∀ᶠ n in Filter.atTop, IsDistinctTupleSampler (msgSamp n))
    (hmax : ∀ᶠ n in Filter.atTop, HasMaxMarginalProb (msgSamp n) (mu n))
    (A : ∀ n, SaltedEwHAdversary (Salt n) (PK n) (M n) (R n) (C n) (q n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hPke : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (EwHDomain (Salt n) (PK n) (M n)) (R n)
          (balancedBudget n (S n) (T n) (q n) (Fintype.card (Salt n))))
        (σ : BitString (S n)),
        (Game.advantage (basePkeMultiIndCpaGame (E n)
            (ewhHitAdv O (msgSamp n) ((A n).online σ)) false)
          (basePkeMultiIndCpaGame (E n)
            (ewhHitAdv O (msgSamp n) ((A n).online σ)) true) : ℝ) ≤ (epsPke n : ℝ)) :
    Negligible fun n =>
      Game.advantage (saltedEwHPrivGame (E n) (msgSamp n) (A n))
        (saltedEwHRandGame (E n) (msgSamp n) (A n)) := by
  let rt : ℕ → ℝ≥0 := fun n => Real.toNNReal (Real.sqrt
    ((((S n + (n + 1)) * (T n + q n) : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)))
  have hrt : Negligible rt := negligible_balanced_root hq hT hSaltS hSalt
  let maj : ℕ → ℝ≥0 := fun n =>
    (q n : ℝ≥0) * (rt n + ((2 : ℝ≥0) ^ n)⁻¹) + ((q n * T n : ℕ) : ℝ≥0) * mu n +
      epsPke n + 2 * rt n + ((2 : ℝ≥0) ^ (n + 1))⁻¹
  have hmaj : Negligible maj := by
    have h1 : Negligible fun n => (q n : ℝ≥0) * (rt n + ((2 : ℝ≥0) ^ n)⁻¹) :=
      (hrt.add (by negligible)).polynomiallyBounded_mul hq
    have h2 : Negligible fun n => 2 * rt n := by
      simpa using hrt.polynomiallyBounded_mul (PolynomiallyBounded.const 2)
    exact (((h1.add hQueryMu).add hPkeNeg).add h2).add (by negligible)
  refine negligible_of_eventually_le hmaj ?_
  filter_upwards [hSalt, huniq, hmax, hA, hPke] with n hs hu hm hAn hPken
  obtain ⟨hP, ht1, ht2, ht3⟩ := balanced_terms_le n (S n) (T n) (q n) (Fintype.card (Salt n))
    (mu n : ℝ) hs
  have hb := airom_saltedEwH_real_rand_le_of_pke_le (E n) (msgSamp n) hu
    (hasMaxMarginalProb_min_one (msgSamp n) hm) (A n) hAn hP
    (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hPken
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
  apply NNReal.coe_le_coe.mp
  dsimp only [maj, rt]
  push_cast [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hb ht1 ht3 ⊢
  linarith

/-- Sharp `Filter.Eventually` `Negligible` lift for multi-message distinct-tuple `PRIV-CDA` at
single balanced budget `balancedBudget n (S n) (T n) (q n) |Salt n|` (tracking issue #25914; no
adversary efficiency class or reduction efficiency certificate). -/
public theorem negligible_airom_saltedEwH_priv_of_pke_le
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hQueryMu : Negligible fun n => ((q n * T n : ℕ) : ℝ≥0) * mu n)
    (hPkeNeg : Negligible epsPke)
    (E : ∀ n, BasePKE (PK n) (SK n) (M n) (R n) (C n))
    (msgSamp₀ msgSamp₁ : ∀ n, ProbComp (Fin (q n) → M n))
    (huniq₀ : ∀ᶠ n in Filter.atTop, IsDistinctTupleSampler (msgSamp₀ n))
    (huniq₁ : ∀ᶠ n in Filter.atTop, IsDistinctTupleSampler (msgSamp₁ n))
    (hmax₀ : ∀ᶠ n in Filter.atTop, HasMaxMarginalProb (msgSamp₀ n) (mu n))
    (hmax₁ : ∀ᶠ n in Filter.atTop, HasMaxMarginalProb (msgSamp₁ n) (mu n))
    (A : ∀ n, SaltedEwHAdversary (Salt n) (PK n) (M n) (R n) (C n) (q n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hHit₀ : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (EwHDomain (Salt n) (PK n) (M n)) (R n)
          (balancedBudget n (S n) (T n) (q n) (Fintype.card (Salt n))))
        (σ : BitString (S n)),
        (Game.advantage (basePkeMultiIndCpaGame (E n)
            (ewhHitAdv O (msgSamp₀ n) ((A n).online σ)) false)
          (basePkeMultiIndCpaGame (E n)
            (ewhHitAdv O (msgSamp₀ n) ((A n).online σ)) true) : ℝ) ≤ (epsPke n : ℝ))
    (hFwd : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (EwHDomain (Salt n) (PK n) (M n)) (R n)
          (balancedBudget n (S n) (T n) (q n) (Fintype.card (Salt n))))
        (σ : BitString (S n)),
        (Game.advantage (basePkeMultiIndCpaGame (E n)
            (ewhFwdAdv O (msgSamp₀ n) (msgSamp₁ n) ((A n).online σ)) false)
          (basePkeMultiIndCpaGame (E n)
            (ewhFwdAdv O (msgSamp₀ n) (msgSamp₁ n) ((A n).online σ)) true) : ℝ) ≤ (epsPke n : ℝ))
    (hHit₁ : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (EwHDomain (Salt n) (PK n) (M n)) (R n)
          (balancedBudget n (S n) (T n) (q n) (Fintype.card (Salt n))))
        (σ : BitString (S n)),
        (Game.advantage (basePkeMultiIndCpaGame (E n)
            (ewhHitAdv O (msgSamp₁ n) ((A n).online σ)) false)
          (basePkeMultiIndCpaGame (E n)
            (ewhHitAdv O (msgSamp₁ n) ((A n).online σ)) true) : ℝ) ≤ (epsPke n : ℝ)) :
    Negligible fun n =>
      Game.advantage (saltedEwHPrivGame (E n) (msgSamp₀ n) (A n))
        (saltedEwHPrivGame (E n) (msgSamp₁ n) (A n)) := by
  let rt : ℕ → ℝ≥0 := fun n => Real.toNNReal (Real.sqrt
    ((((S n + (n + 1)) * (T n + q n) : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)))
  have hrt : Negligible rt := negligible_balanced_root hq hT hSaltS hSalt
  let maj : ℕ → ℝ≥0 := fun n =>
    2 * ((q n : ℝ≥0) * (rt n + ((2 : ℝ≥0) ^ n)⁻¹) + ((q n * T n : ℕ) : ℝ≥0) * mu n) +
      3 * epsPke n + 2 * rt n + ((2 : ℝ≥0) ^ (n + 1))⁻¹
  have hmaj : Negligible maj := by
    have h1 : Negligible fun n =>
        2 * ((q n : ℝ≥0) * (rt n + ((2 : ℝ≥0) ^ n)⁻¹) + ((q n * T n : ℕ) : ℝ≥0) * mu n) := by
      simpa using (((hrt.add (by negligible)).polynomiallyBounded_mul hq).add hQueryMu)
        |>.polynomiallyBounded_mul (PolynomiallyBounded.const 2)
    have h2 : Negligible fun n => 3 * epsPke n := by
      simpa using hPkeNeg.polynomiallyBounded_mul (PolynomiallyBounded.const 3)
    have h3 : Negligible fun n => 2 * rt n := by
      simpa using hrt.polynomiallyBounded_mul (PolynomiallyBounded.const 2)
    exact ((h1.add h2).add h3).add (by negligible)
  refine negligible_of_eventually_le hmaj ?_
  filter_upwards [hSalt, huniq₀, huniq₁, hmax₀, hmax₁, hA, hHit₀, hFwd, hHit₁] with
    n hs hu0 hu1 hm0 hm1 hAn h0 hF h1
  obtain ⟨hP, ht1, ht2, ht3⟩ := balanced_terms_le n (S n) (T n) (q n) (Fintype.card (Salt n))
    (mu n : ℝ) hs
  have hb := airom_saltedEwH_priv_le_of_pke_le (E n) (msgSamp₀ n) (msgSamp₁ n) hu0 hu1
    (hasMaxMarginalProb_min_one (msgSamp₀ n) hm0) (hasMaxMarginalProb_min_one (msgSamp₁ n) hm1)
    (A n) hAn hP (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) h0 hF h1
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
  apply NNReal.coe_le_coe.mp
  dsimp only [maj, rt]
  push_cast [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hb ht1 ht3 ⊢
  linarith

/-- Sharp `Filter.Eventually` `Negligible` lift for single-message `PRIV1-CDA` at single balanced
budget `balancedBudget n (S n) (T n) 1 |Salt n|` (tracking issue #25914; no adversary efficiency
class or reduction efficiency certificate). -/
public theorem negligible_airom_saltedEwH_priv1_of_pke_le
    (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hQueryMu : Negligible fun n => (T n : ℝ≥0) * mu n)
    (hPkeNeg : Negligible epsPke)
    (E : ∀ n, BasePKE (PK n) (SK n) (M n) (R n) (C n))
    (msgSamp₀ msgSamp₁ : ∀ n, ProbComp (M n))
    (hmax₀ : ∀ᶠ n in Filter.atTop, ∀ m : M n, (ProbComp.eval (msgSamp₀ n) m).toReal ≤ (mu n : ℝ))
    (hmax₁ : ∀ᶠ n in Filter.atTop, ∀ m : M n, (ProbComp.eval (msgSamp₁ n) m).toReal ≤ (mu n : ℝ))
    (A : ∀ n, SaltedEwH1Adversary (Salt n) (PK n) (M n) (R n) (C n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hHit₀ : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (EwHDomain (Salt n) (PK n) (M n)) (R n)
          (balancedBudget n (S n) (T n) 1 (Fintype.card (Salt n))))
        (σ : BitString (S n)),
        (Game.advantage (basePkeIndCpaGame (E n)
            (ewhHitAdv O (lift1Msg (msgSamp₀ n)) (lift1Online ((A n).online σ))) false)
          (basePkeIndCpaGame (E n)
            (ewhHitAdv O (lift1Msg (msgSamp₀ n)) (lift1Online ((A n).online σ))) true) : ℝ) ≤
          (epsPke n : ℝ))
    (hFwd : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (EwHDomain (Salt n) (PK n) (M n)) (R n)
          (balancedBudget n (S n) (T n) 1 (Fintype.card (Salt n))))
        (σ : BitString (S n)),
        (Game.advantage (basePkeIndCpaGame (E n)
            (ewhFwdAdv O (lift1Msg (msgSamp₀ n)) (lift1Msg (msgSamp₁ n))
              (lift1Online ((A n).online σ))) false)
          (basePkeIndCpaGame (E n)
            (ewhFwdAdv O (lift1Msg (msgSamp₀ n)) (lift1Msg (msgSamp₁ n))
              (lift1Online ((A n).online σ))) true) : ℝ) ≤ (epsPke n : ℝ))
    (hHit₁ : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (EwHDomain (Salt n) (PK n) (M n)) (R n)
          (balancedBudget n (S n) (T n) 1 (Fintype.card (Salt n))))
        (σ : BitString (S n)),
        (Game.advantage (basePkeIndCpaGame (E n)
            (ewhHitAdv O (lift1Msg (msgSamp₁ n)) (lift1Online ((A n).online σ))) false)
          (basePkeIndCpaGame (E n)
            (ewhHitAdv O (lift1Msg (msgSamp₁ n)) (lift1Online ((A n).online σ))) true) : ℝ) ≤
          (epsPke n : ℝ)) :
    Negligible fun n =>
      Game.advantage (saltedEwHPriv1Game (E n) (msgSamp₀ n) (A n))
        (saltedEwHPriv1Game (E n) (msgSamp₁ n) (A n)) := by
  simpa [saltedEwHPriv1Game, saltedEwHPriv1Exp, saltedEwHPrivGame, lift1Adv, airomGame] using
    negligible_airom_saltedEwH_priv_of_pke_le (q := fun _ => 1) (PolynomiallyBounded.const 1) hT
      hSaltS hSalt (by simpa using hQueryMu) hPkeNeg E
      (fun n => lift1Msg (msgSamp₀ n)) (fun n => lift1Msg (msgSamp₁ n))
      (.of_forall fun _ => isDistinctTupleSampler_fin_one _)
      (.of_forall fun _ => isDistinctTupleSampler_fin_one _)
      (hmax₀.mono fun _ h => hasMaxMarginalProb_of_maxProb _ h)
      (hmax₁.mono fun _ h => hasMaxMarginalProb_of_maxProb _ h)
      (fun n => lift1Adv (A n)) (hA.mono fun _ h => isQueryBounded_lift1Adv h)
      hHit₀ hFwd hHit₁

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

private def constUnitPKE (M R : Type) : BasePKE Unit Unit M R Unit where
  gen := pure ((), ())
  enc _ _ _ := ()
  dec _ _ := none

private theorem advantage_constUnitPKE_eq_zero {M R St : Type} {q : ℕ}
    [Fintype R] [Nonempty R] (D : BasePkeMultiIndCpaAdv Unit M Unit St q) :
    Game.advantage (basePkeMultiIndCpaGame (constUnitPKE M R) D false)
      (basePkeMultiIndCpaGame (constUnitPKE M R) D true) = 0 := by
  have heq : basePkeMultiIndCpaGame (constUnitPKE M R) D false =
      basePkeMultiIndCpaGame (constUnitPKE M R) D true := by
    simp [basePkeMultiIndCpaGame, constUnitPKE]
  simp [heq, Game.advantage]

private noncomputable def halfUniformBitString (k : ℕ) (b : Bool) :
    ProbComp (BitString (k + 1)) := do
  let r ← $ᵗ (BitString k)
  pure (Fin.cons b r)

private theorem eval_halfUniformBitString_le (k : ℕ) (b : Bool) (m : BitString (k + 1)) :
    (ProbComp.eval (halfUniformBitString k b) m).toReal ≤ ((2 : ℝ) ^ k)⁻¹ := by
  have heq : ProbComp.eval (halfUniformBitString k b) m =
      if m 0 = b then ((2 : ENNReal) ^ k)⁻¹ else 0 := by
    simp only [halfUniformBitString, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, tsum_fintype, BitString,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    by_cases hm : m 0 = b
    · rw [ite_eq_left hm, Finset.sum_eq_single (Fin.tail m)]
      · simp [← hm, Fin.cons_self_tail]
      · intro r _ hne
        simp only [mul_eq_zero, ite_eq_right_iff]
        right
        intro h
        exact absurd (by simpa [Fin.tail_cons] using congrArg Fin.tail h.symm) hne
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hm]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : m ≠ Fin.cons b r := fun h => hm (by simpa using congrFun h 0)
      simp [hne]
  rw [heq]
  split_ifs
  · simp
  · positivity

/-- Closed `T = 1` non-vacuity witnesses for `BF-ROM`, `AI-ROM`, and `S = 0` pure-ROM
`PRIV1-CDA` bounds over two distinct high-min-entropy samplers on `BitString 10` (fixed first bit
`false` vs `true`, `mu = 1 / 512`). -/
private example :
    let E := constUnitPKE (BitString 10) (BitString 4)
    let O : BitFixingOracle (EwHDomain (BitString 10) Unit (BitString 10)) (BitString 4) 16 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => fun _ => false }
    let B : SaltedEwH1Online (BitString 10) Unit (BitString 10) (BitString 4) Unit :=
      fun ch => do
        let _ ← ProbOracleComp.query (ch.salt, ch.pk, fun _ => false)
        pure false
    let A : SaltedEwH1Adversary (BitString 10) Unit (BitString 10) (BitString 4) Unit 4 :=
      { preprocess := fun _ _ => false, online := fun _ => B }
    let A0 : SaltedEwH1Adversary (BitString 10) Unit (BitString 10) (BitString 4) Unit 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ => B }
    let msg₀ := halfUniformBitString 9 false
    let msg₁ := halfUniformBitString 9 true
    (Game.advantage (bfromGame O (saltedEwHPriv1Exp E msg₀) B)
        (bfromGame O (saltedEwHPriv1Exp E msg₁) B) : ℝ) < 1 / 16 ∧
      (Game.advantage (saltedEwHPriv1Game E msg₀ A)
        (saltedEwHPriv1Game E msg₁ A) : ℝ) < 1 / 4 ∧
      (Game.advantage (saltedEwHPriv1Game E msg₀ A0)
        (saltedEwHPriv1Game E msg₁ A0) : ℝ) ≤ 2 / 512 := by
  intro E O B A A0 msg₀ msg₁
  have hmax (b : Bool) (m : BitString 10) :
      (ProbComp.eval (halfUniformBitString 9 b) m).toReal ≤ 1 / 512 :=
    (eval_halfUniformBitString_le 9 b m).trans_eq (by norm_num)
  have hB : ∀ ch, (B ch).IsQueryBounded 1 :=
    fun ch => (IsQueryBounded.query (ch.salt, ch.pk, fun _ => false)).bind fun _ => .pure _ 0
  have h1 := bfrom_saltedEwH_priv1_le_of_pke_le O E msg₀ msg₁
    (epsPke := 0) (hmax false) (hmax true) hB
    (by simp [basePkeIndCpaGame, E, advantage_constUnitPKE_eq_zero])
    (by simp [basePkeIndCpaGame, E, advantage_constUnitPKE_eq_zero])
    (by simp [basePkeIndCpaGame, E, advantage_constUnitPKE_eq_zero])
  have h2 := airom_saltedEwH_priv1_le_of_pke_le (S := 4) (T := 1) (P := 256) (slack := 4)
    (epsPke := 0) E msg₀ msg₁ (hmax false) (hmax true) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ => hB) (by norm_num) (by norm_num)
    (fun _ _ => by simp [basePkeIndCpaGame, E, advantage_constUnitPKE_eq_zero])
    (fun _ _ => by simp [basePkeIndCpaGame, E, advantage_constUnitPKE_eq_zero])
    (fun _ _ => by simp [basePkeIndCpaGame, E, advantage_constUnitPKE_eq_zero])
  have h3 := airom_saltedEwH_priv1_pure_le_of_pke_le (T := 1) (epsPke := 0)
    E msg₀ msg₁ (hmax false) (hmax true) A0
    (AIROMAdversary.isQueryBounded_of_forall fun _ => hB)
    (by simp [basePkeIndCpaGame, E, advantage_constUnitPKE_eq_zero])
    (by simp [basePkeIndCpaGame, E, advantage_constUnitPKE_eq_zero])
    (by simp [basePkeIndCpaGame, E, advantage_constUnitPKE_eq_zero])
  have hcard : (Fintype.card (BitString 10) : ℝ) = 1024 := by simp [BitString]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  rw [hcard] at h1 h2
  rw [h2pow] at h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Closed `T = 1` asymptotic `Negligible` witness for
`negligible_airom_saltedEwH_priv1_of_pke_le` on two distinct high-min-entropy samplers over
`Salt n = M n = BitString (n + 1)` (fixed first bit `false` vs `true`), `S n = n`, `T n = 1`. -/
private example :
    let E (n : ℕ) := constUnitPKE (BitString (n + 1)) (BitString 1)
    let A (n : ℕ) :
        SaltedEwH1Adversary (BitString (n + 1)) Unit (BitString (n + 1)) (BitString 1) Unit n :=
      { preprocess := fun _ _ => false
        online := fun _ ch => do
          let _ ← ProbOracleComp.query (ch.salt, ch.pk, fun _ => false)
          pure false }
    Negligible fun n =>
      Game.advantage (saltedEwHPriv1Game (E n) (halfUniformBitString n false) (A n))
        (saltedEwHPriv1Game (E n) (halfUniformBitString n true) (A n)) := by
  intro E A
  have hSaltS : Negligible fun n => (n : ℝ≥0) / (Fintype.card (BitString (n + 1)) : ℝ≥0) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString (n + 1)) : ℝ≥0) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by
      simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat]
      exact div_le_div_of_nonneg_left zero_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
    negligible using hle
  have hQueryMu : Negligible fun n => (1 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ := by negligible
  have hmax (b : Bool) (n : ℕ) (m : BitString (n + 1)) :
      (ProbComp.eval (halfUniformBitString n b) m).toReal ≤ ((((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ) := by
    simpa using eval_halfUniformBitString_le n b m
  exact negligible_airom_saltedEwH_priv1_of_pke_le (mu := fun n => ((2 : ℝ≥0) ^ n)⁻¹)
    (epsPke := fun _ => 0) (PolynomiallyBounded.const 1) hSaltS
    (.of_forall fun n => by
      simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Nat.pow_le_pow_right two_pos (Nat.le_succ n))
    (by simpa using hQueryMu) (by negligible) E
    (fun n => halfUniformBitString n false) (fun n => halfUniformBitString n true)
    (.of_forall (hmax false)) (.of_forall (hmax true)) A
    (.of_forall fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ ch =>
      (IsQueryBounded.query (ch.salt, ch.pk, fun _ => false)).bind fun _ => .pure _ 0)
    (.of_forall fun _ _ _ => by simp [basePkeIndCpaGame, E, advantage_constUnitPKE_eq_zero])
    (.of_forall fun _ _ _ => by simp [basePkeIndCpaGame, E, advantage_constUnitPKE_eq_zero])
    (.of_forall fun _ _ _ => by simp [basePkeIndCpaGame, E, advantage_constUnitPKE_eq_zero])

end Cslib.Crypto.AIROM.SaltedDetPKE
