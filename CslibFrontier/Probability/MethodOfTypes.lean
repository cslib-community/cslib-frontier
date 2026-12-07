/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
public import Mathlib.Topology.Basic
import CslibFrontier.Foundations.Data.Nat.Factorial
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Basic

/-!
# Method of Types for Finite-Alphabet Distributions

This module provides the standard combinatorial and entropic foundations of the method of types for
finite-alphabet distributions in `Cslib.Probability.PMF`:

- `typeClass N count`: the `Finset` of length-`N` sequences `x : Fin N → Ω` whose empirical counts
  match `count : Ω → ℕ`.
- `empiricalPMF N hN count hsum`: the empirical distribution `ω ↦ count ω / N`.
- `typeClass_card_mul_prod_factorial`: multinomial cardinality identity
  `|(typeClass N count)| · ∏ ω, (count ω)! = N!`, and `typeClass_nonempty`.
- `prod_empiricalPMF_pow_eq_rpow`: `∏ ω, P(ω)^(count ω) = 2^(-N · H(P))` for the empirical
  distribution `P`.
- `typeClass_prob_le_self`: under the i.i.d. product law of `empiricalPMF N hN count hsum`, the
  type class `typeClass N count` maximizes probability among all types of length `N`.
- `typeClass_entropy_sandwich`:
  `(N + 1)^(-|Ω|) · 2^(N · H(P)) ≤ |(typeClass N count)| ≤ 2^(N · H(P))`.
- `roundCount`, `roundCount_sum`, `roundCount_abs_sub_le`, and `tendsto_empiricalPMF_roundCount`:
  rounding an arbitrary finite distribution `P : PMF Ω` to an `N`-type whose empirical PMFs converge
  pointwise to `P` at rate `|Ω| / N`.
-/

open Filter

namespace Cslib.Probability.PMF

public section

/-- The type class of length-`N` sequences `x : Fin N → Ω` whose symbol multiplicities equal
`count : Ω → ℕ`. -/
def typeClass {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (N : ℕ) (count : Ω → ℕ) :
    Finset (Fin N → Ω) :=
  Finset.univ.filter fun x : Fin N → Ω =>
    ∀ ω : Ω, (Finset.univ.filter fun t : Fin N => x t = ω).card = count ω

/-- Membership characterization for `typeClass`. -/
theorem mem_typeClass_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {N : ℕ} {count : Ω → ℕ}
    {x : Fin N → Ω} :
    x ∈ typeClass N count ↔
      ∀ ω : Ω, (Finset.univ.filter fun t : Fin N => x t = ω).card = count ω := by
  simp [typeClass]

/-- The empirical `PMF` on `Ω` induced by nonnegative symbol counts summing to `N > 0`. -/
noncomputable def empiricalPMF {Ω : Type*} [Fintype Ω] (N : ℕ) (hN : 0 < N)
    (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) : PMF Ω :=
  PMF.ofFintype (fun ω => ENNReal.ofReal ((count ω : ℝ) / (N : ℝ))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => by positivity), ← Finset.sum_div]
    have hR : (∑ ω : Ω, (count ω : ℝ)) = (N : ℝ) := by exact_mod_cast hsum
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [hR, div_self hNne, ENNReal.ofReal_one])

/-- Pointwise `ENNReal` probability mass of `empiricalPMF`. -/
theorem empiricalPMF_apply {Ω : Type*} [Fintype Ω] (N : ℕ) (hN : 0 < N)
    (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) (ω : Ω) :
    empiricalPMF N hN count hsum ω = ENNReal.ofReal ((count ω : ℝ) / (N : ℝ)) := by
  simp [empiricalPMF]

/-- Pointwise real probability mass of `empiricalPMF`. -/
@[simp]
theorem empiricalPMF_toReal {Ω : Type*} [Fintype Ω] (N : ℕ) (hN : 0 < N)
    (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) (ω : Ω) :
    (empiricalPMF N hN count hsum ω).toReal = (count ω : ℝ) / (N : ℝ) := by
  rw [empiricalPMF_apply]
  exact ENNReal.toReal_ofReal (by positivity)

private lemma typeClass_succ_fiber_card {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (count : Ω → ℕ) (ω₀ : Ω) (hpos : 0 < count ω₀) :
    ((typeClass (N + 1) count).filter fun x => x (Fin.last N) = ω₀).card =
      (typeClass N (Function.update count ω₀ (count ω₀ - 1))).card := by
  refine Finset.card_bij (fun x _ => fun t : Fin N => x t.castSucc) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxT, hxlast⟩
    simp only [mem_typeClass_iff] at hxT ⊢
    intro ω
    have hcnt := hxT ω
    have hsplit : (Finset.univ.filter fun t : Fin (N + 1) => x t = ω).card =
        (Finset.univ.filter fun t : Fin N => x t.castSucc = ω).card +
        (if ω₀ = ω then 1 else 0) := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc, hxlast]
    by_cases hω : ω = ω₀
    · subst hω
      simp only [Function.update_self, ↓reduceIte] at hsplit ⊢
      omega
    · have hne : ω₀ ≠ ω := fun h => hω h.symm
      simp only [Function.update_of_ne hω, hne, ↓reduceIte, add_zero] at hsplit ⊢
      omega
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_filter] at hx₁ hx₂
    funext t
    refine Fin.lastCases ?_ (fun i => congrFun heq i) t
    rw [hx₁.2, hx₂.2]
  · intro y hy
    rw [mem_typeClass_iff] at hy
    let x : Fin (N + 1) → Ω := Fin.snoc y ω₀
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨?_, by dsimp only [x]; exact Fin.snoc_last _ _⟩
      rw [mem_typeClass_iff]
      intro ω
      have hsplit : (Finset.univ.filter fun t : Fin (N + 1) => x t = ω).card =
          (Finset.univ.filter fun t : Fin N => y t = ω).card + (if ω₀ = ω then 1 else 0) := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun t _ => ?_
          have ht : x t.castSucc = y t := by dsimp only [x]; exact Fin.snoc_castSucc _ _ _
          by_cases h : y t = ω <;> simp [ht, h]
        · have hl : x (Fin.last N) = ω₀ := by dsimp only [x]; exact Fin.snoc_last _ _
          by_cases h : ω₀ = ω <;> simp [hl, h]
      have hyc := hy ω
      by_cases hω : ω = ω₀
      · subst hω
        simp only [Function.update_self, ↓reduceIte] at hyc hsplit
        omega
      · have hne : ω₀ ≠ ω := fun h => hω h.symm
        simp only [Function.update_of_ne hω, hne, ↓reduceIte, add_zero] at hyc hsplit
        omega
    · funext t
      dsimp only [x]
      exact Fin.snoc_castSucc _ _ _

private lemma typeClass_succ_card_eq_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (count : Ω → ℕ) :
    (typeClass (N + 1) count).card =
      ∑ ω₀ : Ω, (if 0 < count ω₀ then
        (typeClass N (Function.update count ω₀ (count ω₀ - 1))).card else 0) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (N + 1) → Ω => x (Fin.last N))
    (s := typeClass (N + 1) count) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ω₀ _ => ?_
  by_cases hpos : 0 < count ω₀
  · simp only [hpos, ↓reduceIte]
    exact typeClass_succ_fiber_card N count ω₀ hpos
  · simp only [hpos, ↓reduceIte]
    have h0 : count ω₀ = 0 := Nat.eq_zero_of_not_pos hpos
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hlast
    have hc := mem_typeClass_iff.mp hx ω₀
    have hpos_c : 0 < (Finset.univ.filter fun t : Fin (N + 1) => x t = ω₀).card :=
      Finset.card_pos.mpr ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩⟩
    omega

private lemma typeClass_succ_update_prod_factorial {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (count : Ω → ℕ) (ω₀ : Ω) (hpos : 0 < count ω₀) :
    let c' := Function.update count ω₀ (count ω₀ - 1)
    (∑ ω : Ω, c' ω) + 1 = ∑ ω : Ω, count ω ∧
    ∏ ω : Ω, (count ω).factorial = count ω₀ * ∏ ω : Ω, (c' ω).factorial := by
  intro c'
  refine ⟨?_, ?_⟩
  · have h1 := Finset.add_sum_erase Finset.univ count (Finset.mem_univ ω₀)
    have h2 := Finset.add_sum_erase Finset.univ c' (Finset.mem_univ ω₀)
    have her : ∑ ω ∈ Finset.univ.erase ω₀, c' ω = ∑ ω ∈ Finset.univ.erase ω₀, count ω :=
      Finset.sum_congr rfl fun ω hω => Function.update_of_ne (Finset.ne_of_mem_erase hω) _ _
    have hc0 : c' ω₀ = count ω₀ - 1 := Function.update_self _ _ _
    omega
  · rw [← Finset.mul_prod_erase Finset.univ (fun ω => (count ω).factorial) (Finset.mem_univ ω₀),
      ← Finset.mul_prod_erase Finset.univ (fun ω => (c' ω).factorial) (Finset.mem_univ ω₀)]
    have her : ∏ ω ∈ Finset.univ.erase ω₀, (c' ω).factorial =
        ∏ ω ∈ Finset.univ.erase ω₀, (count ω).factorial :=
      Finset.prod_congr rfl fun ω hω => by
        rw [show c' ω = count ω from Function.update_of_ne (Finset.ne_of_mem_erase hω) _ _]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hfac : (count ω₀).factorial = count ω₀ * (c' ω₀).factorial := by
      rw [show c' ω₀ = count ω₀ - 1 from Function.update_self _ _ _, hk,
        Nat.factorial_succ, Nat.succ_sub_one]
    rw [her, hfac, mul_assoc]

/-- Multinomial cardinality identity: `(typeClass N count).card * ∏ ω, (count ω)! = N!`. -/
theorem typeClass_card_mul_prod_factorial {Ω : Type*} [Fintype Ω] [DecidableEq Ω] :
    ∀ (N : ℕ) (count : Ω → ℕ), (∑ ω : Ω, count ω = N) →
      (typeClass N count).card * ∏ ω : Ω, (count ω).factorial = N.factorial := by
  intro N
  induction N with
  | zero =>
    intro count hsum
    have h0 : ∀ ω : Ω, count ω = 0 := fun ω =>
      (Finset.sum_eq_zero_iff.mp hsum) ω (Finset.mem_univ ω)
    have h1 : (typeClass 0 count).card = 1 := by
      have heq : typeClass 0 count = Finset.univ := by
        ext x
        simp only [mem_typeClass_iff, Finset.mem_univ, iff_true]
        intro ω
        rw [h0 ω, Finset.card_eq_zero]
        ext t
        exact Fin.elim0 t
      rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    simp [h1, h0]
  | succ N ih =>
    intro count hsum
    rw [typeClass_succ_card_eq_sum, Finset.sum_mul]
    have hterm : ∀ ω₀ : Ω,
        (if 0 < count ω₀ then (typeClass N (Function.update count ω₀ (count ω₀ - 1))).card else 0) *
          ∏ ω : Ω, (count ω).factorial = count ω₀ * N.factorial := fun ω₀ => by
      by_cases hpos : 0 < count ω₀
      · simp only [hpos, ↓reduceIte]
        obtain ⟨hsum_eq, hprod⟩ := typeClass_succ_update_prod_factorial count ω₀ hpos
        rw [hprod, mul_left_comm, ih _ (by omega)]
      · simp [Nat.eq_zero_of_not_pos hpos]
    simp_rw [hterm, ← Finset.sum_mul, hsum, Nat.factorial_succ]

/-- Every valid count vector summing to `N` realizes a nonempty type class. -/
theorem typeClass_nonempty {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) :
    (typeClass N count).Nonempty := by
  have hm := typeClass_card_mul_prod_factorial N count hsum
  have hpos : 0 < (typeClass N count).card := by
    by_contra h0
    have hz : (typeClass N count).card = 0 := by omega
    rw [hz, zero_mul] at hm
    exact (Nat.factorial_pos N).ne' hm.symm
  exact Finset.card_pos.mp hpos

/-- For the empirical distribution `P`, the i.i.d. probability of any sequence of its own type
equals `2 ^ (-(N * H(P)))`. -/
theorem prod_empiricalPMF_pow_eq_rpow {Ω : Type*} [Fintype Ω]
    (N : ℕ) (hN : 0 < N) (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) :
    let P := empiricalPMF N hN count hsum
    ∏ ω : Ω, ((P ω).toReal) ^ (count ω) = (2 : ℝ) ^ (-((N : ℝ) * entropy P)) := by
  intro P
  have hterm : ∀ ω : Ω, ((P ω).toReal) ^ (count ω) =
      (2 : ℝ) ^ ((N : ℝ) * ((P ω).toReal * Real.logb 2 (P ω).toReal)) := fun ω => by
    dsimp only [P]
    by_cases hc : count ω = 0
    · simp [hc]
    · have hcpos : 0 < count ω := Nat.pos_of_ne_zero hc
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hppos : 0 < (empiricalPMF N hN count hsum ω).toReal := by
        rw [empiricalPMF_toReal]
        exact div_pos (by exact_mod_cast hcpos) hNpos
      have hNmul : (N : ℝ) * (empiricalPMF N hN count hsum ω).toReal = (count ω : ℝ) := by
        rw [empiricalPMF_toReal]
        field_simp [hNpos.ne']
      rw [← Real.rpow_natCast ((empiricalPMF N hN count hsum ω).toReal) (count ω)]
      have hr := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hppos
      conv_lhs => rw [← hr]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc, hNmul, mul_comm]
  simp_rw [hterm]
  rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  rw [entropy_eq_sum_surprisal]
  simp only [surprisal, mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- Under the i.i.d. product distribution of `empiricalPMF N hN count hsum`, the type class
`typeClass N count` maximizes probability among all length-`N` type classes. -/
theorem typeClass_prob_le_self {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (hN : 0 < N) (count cNat : Ω → ℕ)
    (hsum : ∑ ω : Ω, count ω = N) (hsum_c : ∑ ω : Ω, cNat ω = N) :
    let P := empiricalPMF N hN count hsum
    ((typeClass N cNat).card : ℝ) * (∏ ω : Ω, ((P ω).toReal) ^ (cNat ω)) ≤
      ((typeClass N count).card : ℝ) * (∏ ω : Ω, ((P ω).toReal) ^ (count ω)) := by
  intro P
  have hfac_nat : (∏ ω : Ω, (count ω).factorial * (count ω) ^ (cNat ω)) ≤
      ∏ ω : Ω, (cNat ω).factorial * (count ω) ^ (count ω) :=
    Finset.prod_le_prod fun ω _ => Nat.factorial_mul_pow_le (count ω) (cNat ω)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hfac_nat
  have hm1 := typeClass_card_mul_prod_factorial N count hsum
  have hm2 := typeClass_card_mul_prod_factorial N cNat hsum_c
  have hcard_le : (typeClass N cNat).card * (∏ ω : Ω, (count ω) ^ (cNat ω)) ≤
      (typeClass N count).card * (∏ ω : Ω, (count ω) ^ (count ω)) := by
    have h1 := Nat.mul_le_mul_left N.factorial hfac_nat
    have hp1 : 0 < ∏ ω : Ω, (count ω).factorial :=
      Finset.prod_pos fun ω _ => Nat.factorial_pos _
    have hp2 : 0 < ∏ ω : Ω, (cNat ω).factorial :=
      Finset.prod_pos fun ω _ => Nat.factorial_pos _
    have hlhs : N.factorial * ((∏ ω : Ω, (count ω).factorial) * ∏ ω : Ω, (count ω) ^ (cNat ω)) =
        ((∏ ω : Ω, (count ω).factorial) * ∏ ω : Ω, (cNat ω).factorial) *
          ((typeClass N cNat).card * ∏ ω : Ω, (count ω) ^ (cNat ω)) := by
      rw [← hm2]
      ring
    have hrhs : N.factorial * ((∏ ω : Ω, (cNat ω).factorial) * ∏ ω : Ω, (count ω) ^ (count ω)) =
        ((∏ ω : Ω, (count ω).factorial) * ∏ ω : Ω, (cNat ω).factorial) *
          ((typeClass N count).card * ∏ ω : Ω, (count ω) ^ (count ω)) := by
      rw [← hm1]
      ring
    rw [hlhs, hrhs] at h1
    exact Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos hp1 hp2)
  have hcard_R : ((typeClass N cNat).card : ℝ) * (∏ ω : Ω, ((count ω : ℝ) ^ (cNat ω))) ≤
      ((typeClass N count).card : ℝ) * (∏ ω : Ω, ((count ω : ℝ) ^ (count ω))) := by
    exact_mod_cast hcard_le
  have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ N := pow_pos (by exact_mod_cast hN) N
  have hdiv_eq : ∀ f : Ω → ℕ, (∑ ω : Ω, f ω = N) →
      ∏ ω : Ω, ((P ω).toReal) ^ (f ω) = (∏ ω : Ω, (count ω : ℝ) ^ (f ω)) / (N : ℝ) ^ N :=
    fun f hf => by
      dsimp only [P]
      simp_rw [empiricalPMF_toReal, div_pow, Finset.prod_div_distrib,
        Finset.prod_pow_eq_pow_sum, hf]
  rw [hdiv_eq cNat hsum_c, hdiv_eq count hsum, ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hcard_R hNpow_pos.le

private lemma pmf_sum_toReal_eq_one {Ω : Type*} [Fintype Ω] (P : PMF Ω) :
    ∑ ω : Ω, (P ω).toReal = 1 := by
  have hts : ∑ ω : Ω, P ω = 1 := by
    rw [← P.tsum_coe, tsum_fintype]
  rw [← ENNReal.toReal_sum fun ω _ => PMF.apply_ne_top P ω, hts, ENNReal.toReal_one]

private lemma prod_pmf_on_typeClass {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (P : PMF Ω) (c : Ω → ℕ) {x : Fin N → Ω} (hx : x ∈ typeClass N c) :
    ∏ t : Fin N, (P (x t)).toReal = ∏ ω : Ω, ((P ω).toReal) ^ (c ω) := by
  rw [mem_typeClass_iff] at hx
  rw [← Finset.prod_fiberwise_of_maps_to (g := x) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun ω _ => ?_
  have hconst : ∏ t ∈ Finset.univ.filter (fun t : Fin N => x t = ω), (P (x t)).toReal =
      ∏ _t ∈ Finset.univ.filter (fun t : Fin N => x t = ω), (P ω).toReal :=
    Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
  rw [hconst, Finset.prod_const, hx ω]

private lemma sum_prod_pmf_eq_one {Ω : Type*} [Fintype Ω] (N : ℕ) (P : PMF Ω) :
    ∑ x : Fin N → Ω, ∏ t : Fin N, (P (x t)).toReal = 1 := by
  have hp := Fintype.prod_sum (fun (_ : Fin N) (ω : Ω) => (P ω).toReal)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pmf_sum_toReal_eq_one P, one_pow] at hp
  exact hp.symm

private lemma typeClass_entropy_upper {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (hN : 0 < N) (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) :
    let P := empiricalPMF N hN count hsum
    ((typeClass N count).card : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * entropy P) := by
  intro P
  let Q : (Fin N → Ω) → ℝ := fun x => ∏ t : Fin N, (P (x t)).toReal
  have hprod_eq := prod_empiricalPMF_pow_eq_rpow N hN count hsum
  have hpow_pos : 0 < (2 : ℝ) ^ ((N : ℝ) * entropy P) := Real.rpow_pos_of_pos (by norm_num) _
  have hsumT : ∑ x ∈ typeClass N count, Q x =
      ((typeClass N count).card : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * entropy P)) := by
    rw [← hprod_eq, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun x hx => prod_pmf_on_typeClass N P count hx
  have hle1 : ∑ x ∈ typeClass N count, Q x ≤ 1 :=
    (sum_prod_pmf_eq_one N P) ▸ Finset.sum_le_univ_sum_of_nonneg
      fun x => Finset.prod_nonneg fun t _ => ENNReal.toReal_nonneg
  rw [hsumT, Real.rpow_neg (by norm_num)] at hle1
  have hmul := mul_le_mul_of_nonneg_right hle1 hpow_pos.le
  simpa [mul_assoc, inv_mul_cancel₀ hpow_pos.ne'] using hmul

private lemma typeClass_sum_le_self_of_emp {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (hN : 0 < N) (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) (cNat : Ω → ℕ) :
    let P := empiricalPMF N hN count hsum
    (∑ x ∈ typeClass N cNat, ∏ t : Fin N, (P (x t)).toReal) ≤
      ((typeClass N count).card : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * entropy P)) := by
  intro P
  by_cases hempty : (typeClass N cNat).card = 0
  · rw [Finset.card_eq_zero.mp hempty, Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)
  · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
    have hsum_c : ∑ ω : Ω, cNat ω = N := by
      have h := Finset.card_eq_sum_card_fiberwise (f := x₀) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at h
      rw [h]
      exact Finset.sum_congr rfl fun ω _ => (mem_typeClass_iff.mp hx₀ ω).symm
    have hsum_Qc : ∑ x ∈ typeClass N cNat, ∏ t : Fin N, (P (x t)).toReal =
        ((typeClass N cNat).card : ℝ) * ∏ ω : Ω, ((P ω).toReal) ^ (cNat ω) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun x hx => prod_pmf_on_typeClass N P cNat hx
    rw [hsum_Qc, ← prod_empiricalPMF_pow_eq_rpow N hN count hsum]
    exact typeClass_prob_le_self N hN count cNat hsum hsum_c

/-- **Method-of-Types cardinality sandwich**: for `P = empiricalPMF N hN count hsum`,
`(N + 1)^(-|Ω|) · 2^(N · H(P)) ≤ |(typeClass N count)| ≤ 2^(N · H(P))`. -/
theorem typeClass_entropy_sandwich {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (hN : 0 < N) (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) :
    let P := empiricalPMF N hN count hsum
    ((N + 1 : ℝ) ^ (Fintype.card Ω))⁻¹ * (2 : ℝ) ^ ((N : ℝ) * entropy P) ≤
      ((typeClass N count).card : ℝ) ∧
    ((typeClass N count).card : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * entropy P) := by
  intro P
  refine ⟨?_, typeClass_entropy_upper N hN count hsum⟩
  let Q : (Fin N → Ω) → ℝ := fun x => ∏ t : Fin N, (P (x t)).toReal
  have hpow_pos : 0 < (2 : ℝ) ^ ((N : ℝ) * entropy P) := Real.rpow_pos_of_pos (by norm_num) _
  let empOf : (Fin N → Ω) → (Ω → Fin (N + 1)) := fun x ω =>
    ⟨(Finset.univ.filter fun t : Fin N => x t = ω).card,
      Nat.lt_succ_of_le (by
        simpa [Fintype.card_fin] using
          Finset.card_le_univ (Finset.univ.filter fun t : Fin N => x t = ω))⟩
  have hpart := Finset.sum_fiberwise_of_maps_to (g := empOf) (s := Finset.univ)
    (t := Finset.univ) (f := Q) (fun _ _ => Finset.mem_univ _)
  rw [sum_prod_pmf_eq_one N P] at hpart
  have hsum_le : (1 : ℝ) ≤ ((N + 1 : ℝ) ^ (Fintype.card Ω)) *
      (((typeClass N count).card : ℝ) * ((2 : ℝ) ^ ((N : ℝ) * entropy P))⁻¹) := by
    rw [← Real.rpow_neg (by norm_num)]
    calc (1 : ℝ)
        = ∑ c : Ω → Fin (N + 1), ∑ x ∈ Finset.univ.filter (fun x => empOf x = c), Q x :=
            hpart.symm
      _ ≤ ∑ _c : Ω → Fin (N + 1),
            ((typeClass N count).card : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * entropy P)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have hflt : Finset.univ.filter (fun x : Fin N → Ω => empOf x = c) =
              typeClass N (fun ω => (c ω).val) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_typeClass_iff, empOf,
              funext_iff, Fin.ext_iff]
          rw [hflt]
          exact typeClass_sum_le_self_of_emp N hN count hsum (fun ω => (c ω).val)
      _ = ((N + 1 : ℝ) ^ (Fintype.card Ω)) *
            (((typeClass N count).card : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * entropy P))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
          push_cast
          rfl
  have hbase_pos : (0 : ℝ) < (N + 1 : ℝ) ^ (Fintype.card Ω) := by positivity
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hbase_pos.le)) hpow_pos.le
  have hsimp_r : ((N + 1 : ℝ) ^ Fintype.card Ω)⁻¹ *
      ((N + 1 : ℝ) ^ Fintype.card Ω * (((typeClass N count).card : ℝ) *
        ((2 : ℝ) ^ ((N : ℝ) * entropy P))⁻¹)) * (2 : ℝ) ^ ((N : ℝ) * entropy P) =
      ((typeClass N count).card : ℝ) := by
    field_simp [hbase_pos.ne', hpow_pos.ne']
  linarith [hsimp_r, mul_one ((N + 1 : ℝ) ^ Fintype.card Ω)⁻¹]

/-- Floor-rounding a `PMF Ω` to an `N`-type by flooring all symbols except `ω₀` and assigning the
remainder to `ω₀`. -/
noncomputable def roundCount {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (ω₀ : Ω) (N : ℕ) (ω : Ω) : ℕ :=
  if ω = ω₀ then
    N - ∑ ω' ∈ Finset.univ.erase ω₀, Nat.floor ((N : ℝ) * (P ω').toReal)
  else
    Nat.floor ((N : ℝ) * (P ω).toReal)

/-- The rounded symbol counts sum to `N`. -/
theorem roundCount_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (ω₀ : Ω) (N : ℕ) : ∑ ω : Ω, roundCount P ω₀ N ω = N := by
  have hle : ∑ ω' ∈ Finset.univ.erase ω₀, Nat.floor ((N : ℝ) * (P ω').toReal) ≤ N := by
    have hR : (∑ ω' ∈ Finset.univ.erase ω₀, (Nat.floor ((N : ℝ) * (P ω').toReal) : ℝ)) ≤
        (N : ℝ) := by
      calc ∑ ω' ∈ Finset.univ.erase ω₀, (Nat.floor ((N : ℝ) * (P ω').toReal) : ℝ)
          ≤ ∑ ω' ∈ Finset.univ.erase ω₀, (N : ℝ) * (P ω').toReal :=
            Finset.sum_le_sum fun ω' _ => Nat.floor_le (by positivity)
        _ ≤ ∑ ω' : Ω, (N : ℝ) * (P ω').toReal :=
            Finset.sum_le_univ_sum_of_nonneg fun ω' => by positivity
        _ = (N : ℝ) * ∑ ω' : Ω, (P ω').toReal := (Finset.mul_sum ..).symm
        _ = (N : ℝ) := by rw [pmf_sum_toReal_eq_one P, mul_one]
    exact_mod_cast hR
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω₀)]
  have hrest : ∑ ω' ∈ Finset.univ.erase ω₀, roundCount P ω₀ N ω' =
      ∑ ω' ∈ Finset.univ.erase ω₀, Nat.floor ((N : ℝ) * (P ω').toReal) :=
    Finset.sum_congr rfl fun ω' hω' => by
      simp [roundCount, Finset.ne_of_mem_erase hω']
  rw [hrest]
  simp only [roundCount, ↓reduceIte]
  omega

private lemma roundCount_sub_bounds_of_ne {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (ω₀ ω : Ω) (hω : ω ≠ ω₀) (k : ℕ) :
    0 ≤ (P ω).toReal - (roundCount P ω₀ (k + 1) ω : ℝ) / ((k + 1 : ℕ) : ℝ) ∧
    (P ω).toReal - (roundCount P ω₀ (k + 1) ω : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
      1 / ((k + 1 : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  simp only [roundCount, hω, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · have hfl := Nat.floor_le (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) * (P ω).toReal)
    have := (div_le_iff₀ hNpos).mpr (by linarith :
      (Nat.floor (((k + 1 : ℕ) : ℝ) * (P ω).toReal) : ℝ) ≤ (P ω).toReal * ((k + 1 : ℕ) : ℝ))
    linarith
  · have hlt := Nat.lt_floor_add_one (((k + 1 : ℕ) : ℝ) * (P ω).toReal)
    have h1 : ((k + 1 : ℕ) : ℝ) * (P ω).toReal -
        (Nat.floor (((k + 1 : ℕ) : ℝ) * (P ω).toReal) : ℝ) ≤ 1 := by linarith
    have h2 := div_le_div_of_nonneg_right h1 hNpos.le
    rw [sub_div, mul_div_cancel_left₀ _ hNpos.ne'] at h2
    exact h2

/-- Quantitative pointwise approximation error for `roundCount`:
`|roundCount P ω₀ (k + 1) ω / (k + 1) - P(ω)| ≤ |Ω| / (k + 1)`. -/
theorem roundCount_abs_sub_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (ω₀ ω : Ω) (k : ℕ) :
    |(roundCount P ω₀ (k + 1) ω : ℝ) / ((k + 1 : ℕ) : ℝ) - (P ω).toReal| ≤
      (Fintype.card Ω : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  by_cases hω : ω = ω₀
  · rw [hω]
    have hsum1 : ∑ ω' : Ω, (P ω').toReal = 1 := pmf_sum_toReal_eq_one P
    have hsum2 : ∑ ω' : Ω, (roundCount P ω₀ (k + 1) ω' : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 := by
      rw [← Finset.sum_div]
      have hR : (∑ ω' : Ω, (roundCount P ω₀ (k + 1) ω' : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast roundCount_sum P ω₀ (k + 1)
      rw [hR, div_self hNpos.ne']
    have hdiff : (roundCount P ω₀ (k + 1) ω₀ : ℝ) / ((k + 1 : ℕ) : ℝ) - (P ω₀).toReal =
        ∑ ω' ∈ Finset.univ.erase ω₀,
          ((P ω').toReal - (roundCount P ω₀ (k + 1) ω' : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      have h1 := Finset.add_sum_erase Finset.univ (fun ω' => (P ω').toReal) (Finset.mem_univ ω₀)
      have h2 := Finset.add_sum_erase Finset.univ
        (fun ω' => (roundCount P ω₀ (k + 1) ω' : ℝ) / ((k + 1 : ℕ) : ℝ)) (Finset.mem_univ ω₀)
      rw [Finset.sum_sub_distrib]
      linarith
    rw [hdiff, abs_of_nonneg (Finset.sum_nonneg fun ω' hω' =>
      (roundCount_sub_bounds_of_ne P ω₀ ω' (Finset.ne_of_mem_erase hω') k).1)]
    calc ∑ ω' ∈ Finset.univ.erase ω₀,
          ((P ω').toReal - (roundCount P ω₀ (k + 1) ω' : ℝ) / ((k + 1 : ℕ) : ℝ))
        ≤ ∑ _ω' ∈ Finset.univ.erase ω₀, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun ω' hω' =>
            (roundCount_sub_bounds_of_ne P ω₀ ω' (Finset.ne_of_mem_erase hω') k).2
      _ = ((Finset.univ.erase ω₀).card : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (Fintype.card Ω : ℝ) / ((k + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hNpos.le
  · obtain ⟨hlo, hhi⟩ := roundCount_sub_bounds_of_ne P ω₀ ω hω k
    have hcard1 : (1 : ℝ) ≤ (Fintype.card Ω : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨ω₀⟩
    have hdiv1 : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (Fintype.card Ω : ℝ) / ((k + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hcard1 hNpos.le
    rw [abs_le]
    constructor <;> linarith

/-- The empirical distributions associated with `roundCount P ω₀ (k + 1)` converge pointwise to `P`
as `k → ∞`. -/
theorem tendsto_empiricalPMF_roundCount {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (ω₀ : Ω) (ω : Ω) :
    Tendsto (fun k : ℕ =>
      (empiricalPMF (k + 1) (Nat.succ_pos k) (roundCount P ω₀ (k + 1))
        (roundCount_sum P ω₀ (k + 1)) ω).toReal) atTop (nhds ((P ω).toReal)) := by
  simp_rw [empiricalPMF_toReal]
  have hzero : Tendsto (fun k : ℕ => (Fintype.card Ω : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (Fintype.card Ω : ℝ))).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (roundCount_abs_sub_le P ω₀ ω) hzero

end

end Cslib.Probability.PMF
