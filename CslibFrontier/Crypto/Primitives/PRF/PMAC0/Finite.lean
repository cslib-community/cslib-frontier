/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.HashThenPRF
public import CslibFrontier.Crypto.Primitives.PRF.PMAC0
public import CslibFrontier.Crypto.Primitives.UHF.XorHash.PRF
public import Mathlib.Data.Set.Finite.List

/-!
# Finite PMAC0 advantage bound

This is the fixed-instance comparison toward equation (6.28) of [BonehShoup2023], v0.6,
printed p. 244. It follows the two hash-then-PRF switches and the XOR-hash switch of §7.3.3.
The comparison tracks query counts. Theorem 6.11 requires computational reductions over
families of primes and digest widths.

## Main results

* `Cslib.Crypto.PRF.advantage_pmac0_finite_le`: two explicit wrappers with query budgets
  `Q` and `Q * ℓ`, and the finite advantage bound with exact unordered-pair terms.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Probability
open scoped ENNReal

/-- Bounded residue lists are finite by Mathlib's bounded-length theorem. -/
noncomputable local instance instFintypeBoundedResidueLists {p ℓ : ℕ} [NeZero p] :
    Fintype {xs : List (ZMod p) // xs.length ≤ ℓ} :=
  (List.finite_length_le (ZMod p) ℓ).fintype

/-- Fixed-instance step toward (6.28) of [BonehShoup2023], v0.6, printed p. 244.
The product key samples the mask and both component keys independently. The inner wrapper
uses at most `Q * ℓ` queries and the outer wrapper uses at most `Q`. The two collision terms
use unordered pairs of mask inputs and digest queries, respectively. Above the prime-sized
cap, the mask term already reaches one if the query budget is positive. -/
theorem advantage_pmac0_finite_le {p ℓ n : ℕ} [Fact p.Prime]
    {K₁ K₂ Z : Type} [Fintype K₁] [Nonempty K₁] [Fintype K₂] [Nonempty K₂] [Fintype Z] [Nonempty Z]
    (F₁ : K₁ → ZMod p → BitString n) (F₂ : K₂ → BitString n → Z)
    {A : Adversary {xs : List (ZMod p) // xs.length ≤ ℓ} Z} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    let innerTable := hashThenPRF (pmac0MaskedBlock (ℓ := ℓ)) F₁
    let digest := fun key m => UHF.xorHash (innerTable key) m
    let B₁ := hashReduction pmac0MaskedBlock
      (UHF.xorHashMultiQueryReduction (Y := BitString n) Q (idealQueries A))
    let B₂ := hashReduction digest A
    B₁.IsQueryBounded (Q * ℓ) ∧ B₂.IsQueryBounded Q ∧
      (advantage (fun
        | ((mask, inner), outer) => pmac0 F₁ F₂ (⟨mask, inner, outer⟩ : PMAC0Key p K₁ K₂)) A :
        ℝ≥0∞) ≤
      advantage F₂ B₂ + ((advantage F₁ B₁ + ((Q * ℓ).choose 2 : ℕ) / p) + Q.choose 2 / 2 ^ n) := by
  intro innerTable digest B₁ B₂
  have hXorQueries := UHF.isQueryBounded_xorHashMultiQueryReduction (Y := BitString n)
    Q (idealQueries A)
  refine ⟨isQueryBounded_hashReduction _ hXorQueries, isQueryBounded_hashReduction _ hQ, ?_⟩
  change (advantage (hashThenPRF digest F₂) A : ℝ≥0∞) ≤ _
  by_cases hcap : ℓ ≤ p
  · have hInner := advantage_hashThenPRF_le (isUniversalHash_pmac0MaskedBlock hcap) F₁ hXorQueries
    have hXor := UHF.eval_multiQueryExperiment_xorHash_le_prfAdvantage innerTable (idealQueries A)
      (fun _ hmem => length_le_of_mem_support_idealQueries hQ hmem)
    have hOuter := advantage_hashThenPRF_le_add_multiQuery digest F₂ A
    have hBound := hOuter.trans (add_le_add le_rfl (hXor.trans (add_le_add hInner le_rfl)))
    simpa only [B₁, B₂, BitString.card, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, one_mul]
      using hBound
  by_cases hzero : Q = 0
  · rw [advantage_eq_zero_of_isQueryBounded_zero _ (hzero ▸ hQ), ENNReal.coe_zero]
    exact zero_le
  have hle : p + 1 ≤ Q * ℓ :=
    (Nat.succ_le_of_lt (Nat.lt_of_not_ge hcap)).trans
      (Nat.le_mul_of_pos_left ℓ (Nat.pos_of_ne_zero hzero))
  have hchoose : p ≤ (Q * ℓ).choose 2 := by
    refine le_trans ?_ (Nat.choose_le_choose 2 hle)
    rw [Nat.choose_succ_succ' p 1, Nat.choose_one_right]
    exact Nat.le_add_right _ _
  have hmask : (1 : ℝ≥0∞) ≤ ((Q * ℓ).choose 2 : ℕ) / p := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
      (Or.inl (by simp)), one_mul]
    exact_mod_cast hchoose
  have hAdv : (advantage (hashThenPRF digest F₂) A : ℝ≥0∞) ≤ 1 := by
    exact_mod_cast Game.advantage_le_one _ _
  exact hAdv.trans (hmask.trans (le_add_left (le_add_right (le_add_left le_rfl))))

end Cslib.Crypto.PRF
