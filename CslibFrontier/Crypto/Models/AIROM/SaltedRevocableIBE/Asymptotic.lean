/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Bounds
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Tactic.Negligible
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite -- shake: keep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Balanced-Budget Asymptotic `AI-ROM` Lifts for Salted Revocable IBE

Defines the single balanced bit-fixing budget
`revIbeBalancedBudget n S T q1 q2 |Salt| :=`
`Nat.sqrt ((S + n + 1) * revIbeExpQueries q1 q2 T * |Salt|) + 1`
and lifts the concrete `(S, T)`-`AI-ROM` adaptive `IND-RID-CPA` bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Bounds` to sharp `Filter.Eventually`
`Negligible` statements without redundant `2 ^ n <= |Salt n|` or `2 ^ n <= |G2 n|` assumptions.

Also includes closed `T = 1` concrete (`ZMod 257`, `Salt = BitString 16`) and closed asymptotic
(`Nat.exists_infinite_primes`) non-vacuity witnesses exercising the `BF-ROM`, `AI-ROM`, pure-ROM,
and asymptotic `Negligible` theorems end-to-end.

**Scope disclosure (tracking issue #25914):** Every conditional `*_of_bdh_le` theorem assumes an
upper bound `epsBdh` directly on `saltedRevIbeBDHGame` instantiated with `A.online sigma`,
without an adversary efficiency class or reduction efficiency certificate.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedRevocableIBE.revIbeBalancedBudget`: single balanced bit-fixing budget.

## Main results

* `Cslib.Crypto.AIROM.SaltedRevocableIBE.negligible_airom_saltedRevIbe_real_rand_of_bdh_le`
* `Cslib.Crypto.AIROM.SaltedRevocableIBE.negligible_airom_saltedRevIbe_lr_of_bdh_le`
-/

namespace Cslib.Crypto.AIROM.SaltedRevocableIBE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Single Balanced Bit-Fixing Budget -/

/-- Single balanced bit-fixing budget
`P* = Nat.sqrt ((S + n + 1) * revIbeExpQueries q1 q2 T * |Salt|) + 1`, balancing the bit-fixing
salt-collision term `P / |Salt|` against the presampling term
`(S + n + 1) * revIbeExpQueries q1 q2 T / P`. -/
@[expose] public def revIbeBalancedBudget (n S T q₁ q₂ saltCard : ℕ) : ℕ :=
  Nat.sqrt ((S + (n + 1)) * revIbeExpQueries q₁ q₂ T * saltCard) + 1

/-- Balancing inequalities for `revIbeBalancedBudget`: for `1 <= saltCard` and `1 <= S`, the
salt-collision and presampling terms are bounded by `rt + sr` and `2 * rt`. -/
public theorem revIbe_balanced_terms_le (n S T q₁ q₂ saltCard : ℕ)
    (hs : 1 ≤ saltCard) (hS : 1 ≤ S) :
    let P := revIbeBalancedBudget n S T q₁ q₂ saltCard
    let sr : ℝ≥0 := (S : ℝ≥0) / (saltCard : ℝ≥0)
    let rt : ℝ≥0 := NNReal.sqrt ((((n + 2) * revIbeExpQueries q₁ q₂ T : ℕ) : ℝ≥0) * sr)
    1 ≤ P ∧
      (P : ℝ) / (saltCard : ℝ) ≤ (rt : ℝ) + (sr : ℝ) ∧
      2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (revIbeExpQueries q₁ q₂ T : ℝ) / (P : ℝ) ≤
        2 * (rt : ℝ) := by
  intro P sr rt
  set A : ℕ := (S + (n + 1)) * revIbeExpQueries q₁ q₂ T
  have hs_pos : (0 : ℝ) < (saltCard : ℝ) := by exact_mod_cast hs
  have hA_pos : (0 : ℝ) < (A : ℝ) := by
    have : 0 < revIbeExpQueries q₁ q₂ T := Nat.succ_pos _
    have : 0 < A := Nat.mul_pos (Nat.add_pos_right _ (Nat.succ_pos _)) this
    exact_mod_cast this
  have hsq_le : (Nat.sqrt (A * saltCard) : ℝ) ≤ Real.sqrt ((A : ℝ) * (saltCard : ℝ)) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
    exact_mod_cast (by simpa [sq] using Nat.sqrt_le (A * saltCard))
  have hsq_ge : Real.sqrt ((A : ℝ) * (saltCard : ℝ)) ≤ (P : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast (Nat.lt_succ_sqrt (A * saltCard)).le.trans_eq (by
      dsimp only [P, revIbeBalancedBudget]
      rw [sq])
  have hrt_ge : Real.sqrt ((A : ℝ) / (saltCard : ℝ)) ≤ (rt : ℝ) := by
    rw [show (rt : ℝ) = Real.sqrt
      (((((n + 2) * revIbeExpQueries q₁ q₂ T : ℕ) : ℝ≥0) * sr : ℝ≥0) : ℝ) from by simp [rt]]
    refine Real.sqrt_le_sqrt ?_
    have hnat : A ≤ (n + 2) * revIbeExpQueries q₁ q₂ T * S := by
      have hS_le : S + (n + 1) ≤ (n + 2) * S := by nlinarith
      exact (Nat.mul_le_mul_right _ hS_le).trans_eq (by ring)
    exact (div_le_div_of_nonneg_right
      (Nat.cast_le (α := ℝ).mpr hnat) hs_pos.le).trans_eq (by
      dsimp only [sr]
      push_cast
      ring)
  have hd1 : (P : ℝ) / (saltCard : ℝ) ≤ (rt : ℝ) + (sr : ℝ) := by
    have hP_le : (P : ℝ) ≤ Real.sqrt ((A : ℝ) * (saltCard : ℝ)) + 1 := by
      dsimp only [P, revIbeBalancedBudget]
      push_cast
      linarith
    have hsqrt_div : Real.sqrt ((A : ℝ) * (saltCard : ℝ)) / (saltCard : ℝ) =
        Real.sqrt ((A : ℝ) / (saltCard : ℝ)) := by
      rw [Real.sqrt_mul hA_pos.le, Real.sqrt_div hA_pos.le]
      field_simp [(Real.sqrt_pos.mpr hs_pos).ne']
      rw [Real.sq_sqrt hs_pos.le]
    have hs' : 1 / (saltCard : ℝ) ≤ (sr : ℝ) := by
      simpa [sr] using div_le_div_of_nonneg_right (by exact_mod_cast hS : (1 : ℝ) ≤ S) hs_pos.le
    exact (div_le_div_of_nonneg_right hP_le hs_pos.le).trans
      ((add_div _ _ _).trans_le (by rw [hsqrt_div]; exact add_le_add hrt_ge hs'))
  have hd2 : (A : ℝ) / (P : ℝ) ≤ Real.sqrt ((A : ℝ) / (saltCard : ℝ)) :=
    (div_le_div_of_nonneg_left hA_pos.le (Real.sqrt_pos.mpr (mul_pos hA_pos hs_pos))
      hsq_ge).trans_eq (by
        rw [Real.sqrt_mul hA_pos.le, Real.sqrt_div hA_pos.le]
        field_simp [(Real.sqrt_pos.mpr hA_pos).ne', (Real.sqrt_pos.mpr hs_pos).ne']
        rw [Real.sq_sqrt hA_pos.le])
  have ht2 : 2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) *
      (revIbeExpQueries q₁ q₂ T : ℝ) / (P : ℝ) ≤ 2 * (rt : ℝ) := by
    have hlog2 : 2 * Real.log 2 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have heq : 2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        (revIbeExpQueries q₁ q₂ T : ℝ) / (P : ℝ) = 2 * Real.log 2 * ((A : ℝ) / (P : ℝ)) := by
      dsimp only [A]
      push_cast
      ring
    rw [heq]
    exact (mul_le_mul hlog2 (hd2.trans hrt_ge) (by positivity) zero_le_two).trans_eq (by ring)
  exact ⟨Nat.succ_pos _, hd1, ht2⟩

/-! ### Per-Parameter Balanced Bounds (Splitting `S = 0` vs `S = s + 1`) -/

private theorem airom_saltedRevIbe_balanced_of_bounds
    {F Salt Id Epoch G₁ G₂ Gₜ State Req : Type} {mLen q₁ q₂ S T c : ℕ}
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Id] [DecidableEq Id]
    [Fintype Epoch] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Module F G₂] [Fintype G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    (n : ℕ) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    {epsBdh : ℝ≥0} {adv : ℝ}
    (A : RevIbeAdversary Salt Id Epoch G₁ G₂ Gₜ State Req mLen S)
    (hBdh : ∀ (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen)
        (revIbeBalancedBudget n S T q₁ q₂ (Fintype.card Salt))) (σ : BitString S),
      (Game.succProbability (saltedRevIbeBDHGame pair g₁ g₂ q₁ q₂ T O (A.online σ)) : ℝ) ≤
        (epsBdh : ℝ))
    (hpure : S = 0 → ∀ (O₀ : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ)
        (RevIbeRange G₂ mLen) 0),
      (∀ σ : BitString S,
        (Game.succProbability (saltedRevIbeBDHGame pair g₁ g₂ q₁ q₂ T O₀ (A.online σ)) : ℝ) ≤
          (epsBdh : ℝ)) →
      adv ≤ ((c * (revIbeAdvQueries q₁ q₂ T + 1) * revIbeAdvQueries q₁ q₂ T : ℕ) : ℝ) *
        (epsBdh : ℝ))
    (hpos : 1 ≤ S →
      adv ≤ (revIbeBalancedBudget n S T q₁ q₂ (Fintype.card Salt) : ℝ) / (Fintype.card Salt : ℝ) +
        ((c * (revIbeAdvQueries q₁ q₂ T + 1) * revIbeAdvQueries q₁ q₂ T : ℕ) : ℝ) * (epsBdh : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (revIbeExpQueries q₁ q₂ T : ℝ) /
          (revIbeBalancedBudget n S T q₁ q₂ (Fintype.card Salt) : ℝ) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    let sr : ℝ≥0 := (S : ℝ≥0) / (Fintype.card Salt : ℝ≥0)
    let rt : ℝ≥0 := NNReal.sqrt ((((n + 2) * revIbeExpQueries q₁ q₂ T : ℕ) : ℝ≥0) * sr)
    adv ≤ ((3 * rt + sr +
        ((c * (revIbeAdvQueries q₁ q₂ T + 1) * revIbeAdvQueries q₁ q₂ T : ℕ) : ℝ≥0) * epsBdh +
        ((2 : ℝ≥0) ^ (n + 1))⁻¹ : ℝ≥0) : ℝ) := by
  intro sr rt
  cases S with
  | zero =>
    let v₀ : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen := fun _ => (0, fun _ => false)
    let O₀ : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) 0 :=
      ⟨∅, le_rfl, v₀⟩
    let OP : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen)
        (revIbeBalancedBudget n 0 T q₁ q₂ (Fintype.card Salt)) := ⟨∅, Nat.zero_le _, v₀⟩
    have hb := hpure rfl O₀ (fun σ => by
      rw [saltedRevIbeBDHGame_congr_empty pair g₁ g₂ q₁ q₂ T (O₁ := O₀) (O₂ := OP) rfl rfl]
      exact hBdh OP σ)
    have hnn1 : (0 : ℝ) ≤ ((3 * rt + sr : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    have hnn2 : (0 : ℝ) ≤ ((((2 : ℝ≥0) ^ (n + 1))⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    push_cast at hb hnn1 hnn2 ⊢
    linarith
  | succ s =>
    obtain ⟨_, ht1, ht2⟩ := revIbe_balanced_terms_le n (s + 1) T q₁ q₂ (Fintype.card Salt)
      Fintype.card_pos (Nat.succ_pos s)
    have hb := hpos (Nat.succ_pos s)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    push_cast [sr, rt] at hb ht1 ht2 ⊢
    linarith

private theorem airom_saltedRevIbe_real_rand_le_balanced
    {F Salt Id Epoch G₁ G₂ Gₜ State : Type} {mLen q₁ q₂ S T : ℕ}
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Id] [DecidableEq Id]
    [Fintype Epoch] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Module F G₂] [Fintype G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    (n : ℕ) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) {epsBdh : ℝ≥0}
    (A : RevIbeAdversary Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen) mLen S)
    (hA : A.IsQueryBounded T)
    (hBdh : ∀ (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen)
        (revIbeBalancedBudget n S T q₁ q₂ (Fintype.card Salt))) (σ : BitString S),
      (Game.succProbability (saltedRevIbeBDHGame pair g₁ g₂ q₁ q₂ T O (A.online σ)) : ℝ) ≤
        (epsBdh : ℝ)) :
    let sr : ℝ≥0 := (S : ℝ≥0) / (Fintype.card Salt : ℝ≥0)
    let rt : ℝ≥0 := NNReal.sqrt ((((n + 2) * revIbeExpQueries q₁ q₂ T : ℕ) : ℝ≥0) * sr)
    (Game.advantage
      (saltedRevIbeRealGame (F := F) pair g₁ q₁ q₂ A)
      (saltedRevIbeRandGame (F := F) g₁ q₁ q₂ A) : ℝ) ≤
      ((3 * rt + sr +
        ((2 * (revIbeAdvQueries q₁ q₂ T + 1) * revIbeAdvQueries q₁ q₂ T : ℕ) : ℝ≥0) * epsBdh +
        ((2 : ℝ≥0) ^ (n + 1))⁻¹ : ℝ≥0) : ℝ) :=
  airom_saltedRevIbe_balanced_of_bounds (c := 2) n pair g₁ g₂ A hBdh
    (fun h0 O₀ h => by
      subst h0
      exact airom_saltedRevIbe_real_rand_pure_le_of_bdh_le (epsBdh := (epsBdh : ℝ))
        pair g₁ g₂ hg₂ q₁ q₂ O₀ A hA (h Fin.elim0))
    (fun _ => airom_saltedRevIbe_real_rand_le_of_bdh_le pair g₁ g₂ hg₂ q₁ q₂ A hA
      (Nat.succ_pos _) (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hBdh)

private theorem airom_saltedRevIbe_lr_le_balanced
    {F Salt Id Epoch G₁ G₂ Gₜ State : Type} {mLen q₁ q₂ S T : ℕ}
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Id] [DecidableEq Id]
    [Fintype Epoch] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Module F G₂] [Fintype G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    (n : ℕ) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) {epsBdh : ℝ≥0}
    (A : RevIbeAdversary Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen × BitString mLen)
      mLen S)
    (hA : A.IsQueryBounded T)
    (hBdh : ∀ (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen)
        (revIbeBalancedBudget n S T q₁ q₂ (Fintype.card Salt))) (σ : BitString S),
      (Game.succProbability (saltedRevIbeBDHGame pair g₁ g₂ q₁ q₂ T O (A.online σ)) : ℝ) ≤
        (epsBdh : ℝ)) :
    let sr : ℝ≥0 := (S : ℝ≥0) / (Fintype.card Salt : ℝ≥0)
    let rt : ℝ≥0 := NNReal.sqrt ((((n + 2) * revIbeExpQueries q₁ q₂ T : ℕ) : ℝ≥0) * sr)
    (Game.advantage
      (saltedRevIbeLRGame (F := F) pair g₁ q₁ q₂ false A)
      (saltedRevIbeLRGame (F := F) pair g₁ q₁ q₂ true A) : ℝ) ≤
      ((3 * rt + sr +
        ((4 * (revIbeAdvQueries q₁ q₂ T + 1) * revIbeAdvQueries q₁ q₂ T : ℕ) : ℝ≥0) * epsBdh +
        ((2 : ℝ≥0) ^ (n + 1))⁻¹ : ℝ≥0) : ℝ) :=
  airom_saltedRevIbe_balanced_of_bounds (c := 4) n pair g₁ g₂ A hBdh
    (fun h0 O₀ h => by
      subst h0
      exact airom_saltedRevIbe_lr_pure_le_of_bdh_le (epsBdh := (epsBdh : ℝ))
        pair g₁ g₂ hg₂ q₁ q₂ O₀ A hA (h Fin.elim0))
    (fun _ => airom_saltedRevIbe_lr_le_of_bdh_le pair g₁ g₂ hg₂ q₁ q₂ A hA
      (Nat.succ_pos _) (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hBdh)

/-! ### Sharp `Filter.Eventually` `Negligible` Lifts -/

section Asymptotic

variable {F Salt Id Epoch G₁ G₂ Gₜ State : ℕ → Type} {mLen q₁ q₂ S T : ℕ → ℕ} {epsBdh : ℕ → ℝ≥0}
  [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (Id n)] [∀ n, DecidableEq (Id n)]
  [∀ n, Fintype (Epoch n)] [∀ n, DecidableEq (Epoch n)]
  [∀ n, LE (Epoch n)] [∀ n, DecidableLE (Epoch n)]
  [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (F n) (G₁ n)]
  [∀ n, Fintype (G₁ n)] [∀ n, DecidableEq (G₁ n)]
  [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (F n) (G₂ n)] [∀ n, Fintype (G₂ n)]
  [∀ n, AddCommGroup (Gₜ n)] [∀ n, Module (F n) (Gₜ n)]
  [∀ n, Fintype (Gₜ n)] [∀ n, DecidableEq (Gₜ n)]

omit [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)] in
private theorem negligible_revIbe_maj {c : ℕ}
    (hq₁ : PolynomiallyBounded q₁) (hq₂ : PolynomiallyBounded q₂) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hBdhNeg : Negligible epsBdh) :
    Negligible fun n =>
      let sr : ℝ≥0 := (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)
      let rt : ℝ≥0 :=
        NNReal.sqrt ((((n + 2) * revIbeExpQueries (q₁ n) (q₂ n) (T n) : ℕ) : ℝ≥0) * sr)
      3 * rt + sr +
        ((c * (revIbeAdvQueries (q₁ n) (q₂ n) (T n) + 1) *
          revIbeAdvQueries (q₁ n) (q₂ n) (T n) : ℕ) : ℝ≥0) * epsBdh n +
        ((2 : ℝ≥0) ^ (n + 1))⁻¹ := by
  have hQ : PolynomiallyBounded fun n => revIbeAdvQueries (q₁ n) (q₂ n) (T n) := by
    simpa [revIbeAdvQueries] using ((hq₁.add hq₂).add (.const 2)).mul hT
  have hExp : PolynomiallyBounded fun n => revIbeExpQueries (q₁ n) (q₂ n) (T n) := by
    simpa [revIbeExpQueries] using
      (((hq₁.add hq₂).add (.const 2)).mul (hT.add (.const 1))).add (.const 3)
  have hrt : Negligible fun n =>
      NNReal.sqrt ((((n + 2) * revIbeExpQueries (q₁ n) (q₂ n) (T n) : ℕ) : ℝ≥0) *
        ((S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))) :=
    (hSaltS.polynomiallyBounded_mul ((PolynomiallyBounded.id.add (.const 2)).mul hExp)).sqrt
  have h3rt : Negligible fun n => 3 * NNReal.sqrt
      ((((n + 2) * revIbeExpQueries (q₁ n) (q₂ n) (T n) : ℕ) : ℝ≥0) *
        ((S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))) := by
    simpa using hrt.polynomiallyBounded_mul (PolynomiallyBounded.const 3)
  have hBdhTerm : Negligible fun n =>
      ((c * (revIbeAdvQueries (q₁ n) (q₂ n) (T n) + 1) *
        revIbeAdvQueries (q₁ n) (q₂ n) (T n) : ℕ) : ℝ≥0) * epsBdh n :=
    hBdhNeg.polynomiallyBounded_mul (((PolynomiallyBounded.const c).mul (hQ.add (.const 1))).mul hQ)
  exact ((h3rt.add hSaltS).add hBdhTerm).add (by negligible)

/-- **Sharp Asymptotic `AI-ROM` Real-vs-Random Lift.** Assuming `q1, q2, T` are polynomially
bounded, `S n / |Salt n|` and `epsBdh n` are negligible, and eventually `k |-> k * g2 n` is
bijective, `A n` is `T n`-query bounded, and `saltedRevIbeBDHGame` is bounded by `epsBdh n` at the
single balanced budget `revIbeBalancedBudget`, the adaptive `IND-RID-CPA` Real-vs-Random advantage
is negligible. Requires no `2 ^ n <= |Salt n|` assumption (tracking issue #25914). -/
public theorem negligible_airom_saltedRevIbe_real_rand_of_bdh_le
    (hq₁ : PolynomiallyBounded q₁) (hq₂ : PolynomiallyBounded q₂) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hBdhNeg : Negligible epsBdh)
    (pair : ∀ n, G₁ n →ₗ[F n] G₂ n →ₗ[F n] Gₜ n) (g₁ : ∀ n, G₁ n) (g₂ : ∀ n, G₂ n)
    (hg₂ : ∀ᶠ n in Filter.atTop, Function.Bijective fun k : F n => k • g₂ n)
    (A : ∀ n, RevIbeAdversary (Salt n) (Id n) (Epoch n) (G₁ n) (G₂ n) (Gₜ n) (State n)
      (BitString (mLen n)) (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hBdh : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (RevIbeDomain (Salt n) (Id n) (Epoch n) (G₁ n) (Gₜ n))
          (RevIbeRange (G₂ n) (mLen n))
          (revIbeBalancedBudget n (S n) (T n) (q₁ n) (q₂ n) (Fintype.card (Salt n))))
        (σ : BitString (S n)),
        (Game.succProbability (saltedRevIbeBDHGame (pair n) (g₁ n) (g₂ n) (q₁ n) (q₂ n) (T n)
          O ((A n).online σ)) : ℝ) ≤ (epsBdh n : ℝ)) :
    Negligible fun n =>
      Game.advantage
        (saltedRevIbeRealGame (F := F n) (pair n) (g₁ n) (q₁ n) (q₂ n) (A n))
        (saltedRevIbeRandGame (F := F n) (g₁ n) (q₁ n) (q₂ n) (A n)) := by
  refine negligible_of_eventually_le
    (negligible_revIbe_maj (c := 2) hq₁ hq₂ hT hSaltS hBdhNeg) ?_
  filter_upwards [hg₂, hA, hBdh] with n hg₂n hAn hBdhn
  exact NNReal.coe_le_coe.mp
    (airom_saltedRevIbe_real_rand_le_balanced n (pair n) (g₁ n) (g₂ n) hg₂n (A n) hAn hBdhn)

/-- **Sharp Asymptotic `AI-ROM` Left-vs-Right Lift.** Assuming `q1, q2, T` are polynomially
bounded, `S n / |Salt n|` and `epsBdh n` are negligible, and eventually `k |-> k * g2 n` is
bijective, `A n` is `T n`-query bounded, and `saltedRevIbeBDHGame` is bounded by `epsBdh n` at the
single balanced budget `revIbeBalancedBudget`, the adaptive `IND-RID-CPA` Left-vs-Right advantage
is negligible. Requires no `2 ^ n <= |Salt n|` assumption (tracking issue #25914). -/
public theorem negligible_airom_saltedRevIbe_lr_of_bdh_le
    (hq₁ : PolynomiallyBounded q₁) (hq₂ : PolynomiallyBounded q₂) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hBdhNeg : Negligible epsBdh)
    (pair : ∀ n, G₁ n →ₗ[F n] G₂ n →ₗ[F n] Gₜ n) (g₁ : ∀ n, G₁ n) (g₂ : ∀ n, G₂ n)
    (hg₂ : ∀ᶠ n in Filter.atTop, Function.Bijective fun k : F n => k • g₂ n)
    (A : ∀ n, RevIbeAdversary (Salt n) (Id n) (Epoch n) (G₁ n) (G₂ n) (Gₜ n) (State n)
      (BitString (mLen n) × BitString (mLen n)) (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hBdh : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (RevIbeDomain (Salt n) (Id n) (Epoch n) (G₁ n) (Gₜ n))
          (RevIbeRange (G₂ n) (mLen n))
          (revIbeBalancedBudget n (S n) (T n) (q₁ n) (q₂ n) (Fintype.card (Salt n))))
        (σ : BitString (S n)),
        (Game.succProbability (saltedRevIbeBDHGame (pair n) (g₁ n) (g₂ n) (q₁ n) (q₂ n) (T n)
          O ((A n).online σ)) : ℝ) ≤ (epsBdh n : ℝ)) :
    Negligible fun n =>
      Game.advantage
        (saltedRevIbeLRGame (F := F n) (pair n) (g₁ n) (q₁ n) (q₂ n) false (A n))
        (saltedRevIbeLRGame (F := F n) (pair n) (g₁ n) (q₁ n) (q₂ n) true (A n)) := by
  refine negligible_of_eventually_le
    (negligible_revIbe_maj (c := 4) hq₁ hq₂ hT hSaltS hBdhNeg) ?_
  filter_upwards [hg₂, hA, hBdh] with n hg₂n hAn hBdhn
  exact NNReal.coe_le_coe.mp
    (airom_saltedRevIbe_lr_le_balanced n (pair n) (g₁ n) (g₂ n) hg₂n (A n) hAn hBdhn)

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

private theorem zmod_smul_one_bijective (p : ℕ) [Fact (Nat.Prime p)] :
    Function.Bijective fun k : ZMod p => k • (1 : ZMod p) := by
  have heq : (fun k : ZMod p => k • (1 : ZMod p)) = id := funext fun k => by simp
  rw [heq]
  exact Function.bijective_id

private theorem zmod_mul_one_one_injective (p : ℕ) [Fact (Nat.Prime p)] :
    Function.Injective fun k : ZMod p => k • LinearMap.mul (ZMod p) (ZMod p) 1 1 := by
  have heq : (fun k : ZMod p => k • LinearMap.mul (ZMod p) (ZMod p) 1 1) = id :=
    funext fun k => by simp
  rw [heq]
  exact Function.injective_id

private def constPadOnline {Salt G₁ G₂ Gₜ Req : Type} {mLen : ℕ}
    (req₀ : Req) (u₀ : G₁) (k₀ : Gₜ) :
    RevIbeOnline Salt Unit Unit G₁ G₂ Gₜ Unit Req mLen := fun inp =>
  match inp.reply with
  | .init => pure (.challenge () () req₀ ())
  | _ => ProbOracleComp.query (inp.salt, .padHash () () u₀ k₀) >>= fun _ => pure (.guess false)

private theorem isQueryBounded_constPadOnline {Salt G₁ G₂ Gₜ Req : Type} {mLen : ℕ}
    (req₀ : Req) (u₀ : G₁) (k₀ : Gₜ) :
    ∀ c, (constPadOnline (Salt := Salt) (G₂ := G₂) (mLen := mLen) req₀ u₀ k₀ c).IsQueryBounded 1 :=
  fun inp => by
    dsimp only [constPadOnline]
    cases inp.reply
    · exact OracleComp.IsCostBounded.pure _ 1
    all_goals
      exact (IsQueryBounded.query (spec := fun _ : RevIbeDomain Salt Unit Unit G₁ Gₜ =>
        RevIbeRange G₂ mLen) _).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Closed `T = 1` concrete non-vacuity witness at `F = G1 = G2 = Gt = ZMod 257`,
`Salt = BitString 16`, `S = 4`, `P = 2048`, `slack = 4`: the concrete `BF-ROM`, `AI-ROM`, and
pure-ROM (`S = 0`) bounds are all strictly below `1 / 4` (hence non-vacuously `< 1`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let B₁ := constPadOnline (Salt := BitString 16) (G₂ := ZMod 257) (mLen := 1)
      (fun _ : Fin 1 => false) (0 : ZMod 257) (0 : ZMod 257)
    let B₂ := constPadOnline (Salt := BitString 16) (G₂ := ZMod 257) (mLen := 1)
      ((fun _ : Fin 1 => false), (fun _ : Fin 1 => true)) (0 : ZMod 257) (0 : ZMod 257)
    let A₁ : RevIbeAdversary (BitString 16) Unit Unit (ZMod 257) (ZMod 257) (ZMod 257)
        Unit (BitString 1) 1 4 := ⟨fun _ => fun _ => false, fun _ => B₁⟩
    let A₂ : RevIbeAdversary (BitString 16) Unit Unit (ZMod 257) (ZMod 257) (ZMod 257)
        Unit (BitString 1 × BitString 1) 1 4 := ⟨fun _ => fun _ => false, fun _ => B₂⟩
    let A₀ : RevIbeAdversary (BitString 16) Unit Unit (ZMod 257) (ZMod 257) (ZMod 257)
        Unit (BitString 1) 1 0 := ⟨fun _ => Fin.elim0, fun _ => B₁⟩
    let O₂ : BitFixingOracle (RevIbeDomain (BitString 16) Unit Unit (ZMod 257) (ZMod 257))
        (RevIbeRange (ZMod 257) 1) 2048 := ⟨∅, Nat.zero_le _, fun _ => (0, fun _ => false)⟩
    (Game.advantage
      (bfromGame O₂ (saltedRevIbeRealExp (F := ZMod 257) (LinearMap.mul (ZMod 257) (ZMod 257))
        (1 : ZMod 257) 0 0) B₁)
      (bfromGame O₂ (saltedRevIbeRandExp (F := ZMod 257) (1 : ZMod 257) 0 0) B₁) : ℝ) < 1 / 4 ∧
    (Game.advantage
      (saltedRevIbeRealGame (F := ZMod 257) (LinearMap.mul (ZMod 257) (ZMod 257))
        (1 : ZMod 257) 0 0 A₁)
      (saltedRevIbeRandGame (F := ZMod 257) (1 : ZMod 257) 0 0 A₁) : ℝ) < 1 / 4 ∧
    (Game.advantage
      (saltedRevIbeLRGame (F := ZMod 257) (LinearMap.mul (ZMod 257) (ZMod 257))
        (1 : ZMod 257) 0 0 false A₂)
      (saltedRevIbeLRGame (F := ZMod 257) (LinearMap.mul (ZMod 257) (ZMod 257))
        (1 : ZMod 257) 0 0 true A₂) : ℝ) < 1 / 4 ∧
    (Game.advantage
      (saltedRevIbeRealGame (F := ZMod 257) (LinearMap.mul (ZMod 257) (ZMod 257))
        (1 : ZMod 257) 0 0 A₀)
      (saltedRevIbeRandGame (F := ZMod 257) (1 : ZMod 257) 0 0 A₀) : ℝ) < 1 / 4 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro B₁ B₂ A₁ A₂ A₀ O₂
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have hbf := bfrom_saltedRevIbe_real_rand_le_of_bdh_le O₂ (LinearMap.mul (ZMod 257) (ZMod 257))
    (1 : ZMod 257) (1 : ZMod 257) (zmod_smul_one_bijective 257) 0 0 (B := B₁)
    (isQueryBounded_constPadOnline (fun _ : Fin 1 => false) 0 0)
    (succProbability_saltedRevIbeBDHGame_const_pad_le (LinearMap.mul (ZMod 257) (ZMod 257)) 1 1
      (zmod_mul_one_one_injective 257) 0 0 1 O₂ () () (fun _ : Fin 1 => false) 0 0)
  have hai1 := airom_saltedRevIbe_real_rand_le_of_bdh_le (LinearMap.mul (ZMod 257) (ZMod 257))
    (1 : ZMod 257) (1 : ZMod 257) (zmod_smul_one_bijective 257) 0 0 A₁
    (AIROMAdversary.isQueryBounded_of_forall fun _ =>
      isQueryBounded_constPadOnline (fun _ : Fin 1 => false) 0 0)
    (P := 2048) (by norm_num) (slack := 4) (by norm_num) fun O _ =>
      succProbability_saltedRevIbeBDHGame_const_pad_le (LinearMap.mul (ZMod 257) (ZMod 257)) 1 1
        (zmod_mul_one_one_injective 257) 0 0 1 O () () (fun _ : Fin 1 => false) 0 0
  have hai2 := airom_saltedRevIbe_lr_le_of_bdh_le (LinearMap.mul (ZMod 257) (ZMod 257))
    (1 : ZMod 257) (1 : ZMod 257) (zmod_smul_one_bijective 257) 0 0 A₂
    (AIROMAdversary.isQueryBounded_of_forall fun _ =>
      isQueryBounded_constPadOnline ((fun _ : Fin 1 => false), (fun _ : Fin 1 => true)) 0 0)
    (P := 2048) (by norm_num) (slack := 4) (by norm_num) fun O _ =>
      succProbability_saltedRevIbeBDHGame_const_pad_le (LinearMap.mul (ZMod 257) (ZMod 257)) 1 1
        (zmod_mul_one_one_injective 257) 0 0 1 O () ()
        ((fun _ : Fin 1 => false), (fun _ : Fin 1 => true)) 0 0
  let O₀ : BitFixingOracle (RevIbeDomain (BitString 16) Unit Unit (ZMod 257) (ZMod 257))
      (RevIbeRange (ZMod 257) 1) 0 := ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩
  have hpure := airom_saltedRevIbe_real_rand_pure_le_of_bdh_le (LinearMap.mul (ZMod 257) (ZMod 257))
    (1 : ZMod 257) (1 : ZMod 257) (zmod_smul_one_bijective 257) 0 0 O₀ A₀
    (AIROMAdversary.isQueryBounded_of_forall fun _ =>
      isQueryBounded_constPadOnline (fun _ : Fin 1 => false) 0 0)
    (succProbability_saltedRevIbeBDHGame_const_pad_le (LinearMap.mul (ZMod 257) (ZMod 257)) 1 1
      (zmod_mul_one_one_injective 257) 0 0 1 O₀ () () (fun _ : Fin 1 => false) 0 0)
  simp only [revIbeAdvQueries, revIbeExpQueries, ZMod.card, hSalt, h2pow] at hbf hai1 hai2 hpure
  norm_num at hbf hai1 hai2 hpure ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Closed `T = 1` asymptotic non-vacuity witness using `Nat.exists_infinite_primes (2 ^ n)`,
`Salt n = BitString (n + 1)`, `S n = n`, `T n = 1`, `q1 n = q2 n = 0`, exercising both
`negligible_airom_saltedRevIbe_real_rand_of_bdh_le` and
`negligible_airom_saltedRevIbe_lr_of_bdh_le`. -/
private example :
    let p : ℕ → ℕ := fun n => (Nat.exists_infinite_primes (2 ^ n)).choose
    haveI : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
      ⟨(Nat.exists_infinite_primes (2 ^ n)).choose_spec.2⟩
    let A₁ : ∀ n, RevIbeAdversary (BitString (n + 1)) Unit Unit (ZMod (p n)) (ZMod (p n))
        (ZMod (p n)) Unit (BitString 1) 1 n := fun _ =>
      ⟨fun _ => fun _ => false, fun _ => constPadOnline (fun _ : Fin 1 => false) 0 0⟩
    let A₂ : ∀ n, RevIbeAdversary (BitString (n + 1)) Unit Unit (ZMod (p n)) (ZMod (p n))
        (ZMod (p n)) Unit (BitString 1 × BitString 1) 1 n := fun _ =>
      ⟨fun _ => fun _ => false, fun _ =>
        constPadOnline ((fun _ : Fin 1 => false), (fun _ : Fin 1 => true)) 0 0⟩
    (Negligible fun n =>
      Game.advantage
        (saltedRevIbeRealGame (F := ZMod (p n)) (LinearMap.mul (ZMod (p n)) (ZMod (p n)))
          (1 : ZMod (p n)) 0 0 (A₁ n))
        (saltedRevIbeRandGame (F := ZMod (p n)) (1 : ZMod (p n)) 0 0 (A₁ n))) ∧
    (Negligible fun n =>
      Game.advantage
        (saltedRevIbeLRGame (F := ZMod (p n)) (LinearMap.mul (ZMod (p n)) (ZMod (p n)))
          (1 : ZMod (p n)) 0 0 false (A₂ n))
        (saltedRevIbeLRGame (F := ZMod (p n)) (LinearMap.mul (ZMod (p n)) (ZMod (p n)))
          (1 : ZMod (p n)) 0 0 true (A₂ n))) := by
  intro p A₁ A₂
  have : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
    ⟨(Nat.exists_infinite_primes (2 ^ n)).choose_spec.2⟩
  have hp_ge : ∀ n, 2 ^ n ≤ p n := fun n => (Nat.exists_infinite_primes (2 ^ n)).choose_spec.1
  have hSaltS : Negligible fun n => (n : ℝ≥0) / (Fintype.card (BitString (n + 1)) : ℝ≥0) := by
    have hcard : ∀ n, (Fintype.card (BitString (n + 1)) : ℝ≥0) = (2 : ℝ≥0) ^ (n + 1) := fun n => by
      simp [BitString]
    simp_rw [hcard, div_eq_mul_inv]
    exact (by negligible : Negligible fun n => ((2 : ℝ≥0) ^ (n + 1))⁻¹).polynomiallyBounded_mul
      PolynomiallyBounded.id
  have hBdhNeg : Negligible fun n => ((p n : ℝ≥0)⁻¹) := by
    refine negligible_of_eventually_le (by negligible : Negligible fun n => ((2 : ℝ≥0) ^ n)⁻¹) ?_
    refine Filter.Eventually.of_forall fun n => ?_
    have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
    exact inv_anti₀ hpos (by exact_mod_cast hp_ge n)
  refine ⟨?_, ?_⟩
  · refine negligible_airom_saltedRevIbe_real_rand_of_bdh_le (PolynomiallyBounded.const 0)
      (PolynomiallyBounded.const 0) (PolynomiallyBounded.const 1) hSaltS hBdhNeg
      (fun n => LinearMap.mul (ZMod (p n)) (ZMod (p n))) (fun _ => 1) (fun _ => 1)
      (Filter.Eventually.of_forall fun n => zmod_smul_one_bijective (p n)) A₁
      (Filter.Eventually.of_forall fun _ =>
        AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_constPadOnline _ _ _)
      (Filter.Eventually.of_forall fun n O _ => ?_)
    have hb := succProbability_saltedRevIbeBDHGame_const_pad_le
      (LinearMap.mul (ZMod (p n)) (ZMod (p n))) 1 1 (zmod_mul_one_one_injective (p n)) 0 0 1
      O () () (fun _ : Fin 1 => false) 0 0
    rw [ZMod.card, one_div] at hb
    exact hb
  · refine negligible_airom_saltedRevIbe_lr_of_bdh_le (PolynomiallyBounded.const 0)
      (PolynomiallyBounded.const 0) (PolynomiallyBounded.const 1) hSaltS hBdhNeg
      (fun n => LinearMap.mul (ZMod (p n)) (ZMod (p n))) (fun _ => 1) (fun _ => 1)
      (Filter.Eventually.of_forall fun n => zmod_smul_one_bijective (p n)) A₂
      (Filter.Eventually.of_forall fun _ =>
        AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_constPadOnline _ _ _)
      (Filter.Eventually.of_forall fun n O _ => ?_)
    have hb := succProbability_saltedRevIbeBDHGame_const_pad_le
      (LinearMap.mul (ZMod (p n)) (ZMod (p n))) 1 1 (zmod_mul_one_one_injective (p n)) 0 0 1
      O () () ((fun _ : Fin 1 => false), (fun _ : Fin 1 => true)) 0 0
    rw [ZMod.card, one_div] at hb
    exact hb

end Cslib.Crypto.AIROM.SaltedRevocableIBE
