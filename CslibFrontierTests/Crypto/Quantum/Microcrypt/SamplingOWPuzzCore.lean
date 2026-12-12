/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Quantum.Microcrypt.SamplingOWPuzzCore
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.ClosedForm

/-!
# Tests for Oracle-Preserving Sampling-to-Distributional One-Way Puzzle Reduction

Strict `module` client tests exercising `CslibFrontier.Crypto.Quantum.Microcrypt.SamplingOWPuzzCore`
with concrete zero-hypothesis non-vacuity witnesses:

1. Chain-rule and small-conditional avoidance checks (`prod_condBitDist_eq`,
   `prod_condBitDist_toReal_eq`, `small_conditional_avoidance`) on a concrete non-uniform `2`-bit
   biased distribution (`Pr[00] = Pr[01] = 3 / 8`, `Pr[10] = Pr[11] = 1 / 8`).
2. Non-degenerate infinite XOR-masked family `xorBiasedFamily n` (`n ≥ 1`) witnessing
   `AntiConcentrates (xorBiasedFamily n) (3 / 2) (1 / 2)` and
   `HasHiding (xorBiasedFamily n) (xorHide n) 0`, with both an exact inverter (`TV = 0`,
   invoking `sum_coord_dist_eq_mul_prefixInverterTVError`) and an imperfect uniform inverter
   (`TV > 0` at `n = 2`).
3. Concrete zero-hypothesis instantiations of `telescopingSampleCount_le`,
   `telescoping_mult_approx_of_distInverter`, `telescoping_mult_approx_of_distInverter_le`,
   `zeroProbApproximator_joint_success_ge`, `zeroProbApproximator_instance_fraction_ge`, and
   `zeroProbApproximator_of_distInverter_le` at `n = 2`, `ε = 1 / 4`, `δ = 1 / 4`, `α = 3 / 2`,
   `c = 1 / 2`.
4. Infinite-family asymptotic instantiations (`zeroProbApproximator_infOften_of_not_distOWPuzz`,
   `isPrefixDistOWPuzz_of_zeroProbApproximator_fail`,
   `isPrefixDistOWPuzz_io_of_zeroProbApproximator_fail_io`) on `xorBiasedEnsemble`, including a
   zero-hypothesis witness that the exact inverter breaks `IsPrefixDistOWPuzzAgainst` and produces
   an infinitely-often `D_θ(0^n)` approximator.
-/

public section

namespace CslibFrontierTests.Crypto.Quantum.Microcrypt.SamplingOWPuzzCore

open Finset Cslib Cslib.Probability Cslib.Crypto.Quantum.Microcrypt
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### 1. Concrete Non-Uniform XOR-Masked Biased Product Family -/

/-- A biased coin assigning probability `3 / 4` to `false` and `1 / 4` to `true`. -/
noncomputable def biasedCoin34 : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal (1 / 4) else ENNReal.ofReal (3 / 4)) <| by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

private theorem biasedCoin34_false_toReal : (biasedCoin34 false).toReal = 3 / 4 := by
  change (ENNReal.ofReal (3 / 4)).toReal = 3 / 4
  exact ENNReal.toReal_ofReal (by norm_num)

private theorem biasedCoin34_true_toReal : (biasedCoin34 true).toReal = 1 / 4 := by
  change (ENNReal.ofReal (1 / 4)).toReal = 1 / 4
  exact ENNReal.toReal_ofReal (by norm_num)

/-- Non-uniform `n`-bit distribution (`n ≥ 1`): bit `0` is `biasedCoin34` (`3/4` vs `1/4`), and
all remaining bits are independent uniform coins. -/
noncomputable def baseDist (n : ℕ) : PMF (BitString n) :=
  PMF.pi fun i : Fin n => if i.val = 0 then biasedCoin34 else PMF.uniformOfFintype Bool

private theorem baseDist_apply_toReal {n : ℕ} (hn : 0 < n) (x : BitString n) :
    (baseDist n x).toReal =
      (if x ⟨0, hn⟩ then (1 / 2 : ℝ) else (3 / 2 : ℝ)) / (2 ^ n : ℝ) := by
  rw [baseDist, PMF.pi_apply, ENNReal.toReal_prod]
  have hsplit :
      (∏ i : Fin n,
          ((if i.val = 0 then biasedCoin34 else PMF.uniformOfFintype Bool) (x i)).toReal) =
        (biasedCoin34 (x ⟨0, hn⟩)).toReal *
          ∏ i ∈ Finset.univ.erase ⟨0, hn⟩, (PMF.uniformOfFintype Bool (x i)).toReal := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
    simp only [hne, ↓reduceIte]
  rw [hsplit]
  have hrest :
      (∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (PMF.uniformOfFintype Bool (x i)).toReal) =
        ((2 : ℝ)⁻¹) ^ (n - 1) := by
    have hconst : ∀ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
        (PMF.uniformOfFintype Bool (x i)).toReal = (2 : ℝ)⁻¹ := fun i _ => by
      simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hrest]
  have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel, pow_succ']
  cases hx : x ⟨0, hn⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, biasedCoin34_false_toReal, h2pow, inv_pow]
    field_simp
    norm_num
  · simp only [↓reduceIte, biasedCoin34_true_toReal, h2pow, inv_pow]
    field_simp
    norm_num

private def xorMask {n : ℕ} (s y : BitString n) : BitString n :=
  fun i => xor (y i) (s i)

private theorem xorMask_involutive {n : ℕ} (s : BitString n) :
    Function.Involutive (xorMask s) := fun y => by
  funext i
  change xor (xor (y i) (s i)) (s i) = y i
  cases y i <;> cases s i <;> rfl

/-- Infinite XOR-masked biased sampling family `F_n` on `n`-bit strings (`n ≥ 1`). -/
noncomputable def xorBiasedFamily (n : ℕ) : SamplingFamily (BitString n) n where
  prior := PMF.uniformOfFintype (BitString n)
  sample s := (baseDist n).map (xorMask s)

/-- Hiding map `Hide(s, x) := s ⊕ x`. -/
def xorHide (n : ℕ) (s x : BitString n) : BitString n :=
  fun i => xor (s i) (x i)

private theorem xorBiasedFamily_sample_apply {n : ℕ} (s y : BitString n) :
    (xorBiasedFamily n).sample s y = baseDist n (xorMask s y) := by
  rw [xorBiasedFamily, PMF.map_apply, tsum_eq_single (xorMask s y)]
  · rw [xorMask_involutive s y, ite_eq_left rfl]
  · intro z hz
    have hne : y ≠ xorMask s z := fun h => by
      apply hz
      have := congrArg (xorMask s) h
      rw [xorMask_involutive s z] at this
      exact this.symm
    simp only [hne, ↓reduceIte]

private theorem xorHide_involutive (n : ℕ) (s x : BitString n) :
    xorHide n (xorHide n s x) x = s := by
  funext i
  change xor (xor (s i) (x i)) (x i) = s i
  cases s i <;> cases x i <;> rfl

theorem xorBiasedFamily_hasHiding (n : ℕ) :
    HasHiding (xorBiasedFamily n) (xorHide n) 0 where
  prob_eq s x := by
    rw [xorBiasedFamily_sample_apply, xorBiasedFamily_sample_apply]
    congr 1
    funext i
    change xor (x i) (xor (s i) (x i)) = xor false (s i)
    cases x i <;> cases s i <;> rfl
  dist_le := by
    let e : BitString n × BitString n ≃ BitString n × BitString n :=
      { toFun := fun p => (xorHide n p.1 p.2, p.2)
        invFun := fun p => (xorHide n p.1 p.2, p.2)
        left_inv := fun ⟨s, x⟩ => Prod.ext (xorHide_involutive n s x) rfl
        right_inv := fun ⟨s, x⟩ => Prod.ext (xorHide_involutive n s x) rfl }
    have hpair : ∀ f : BitString n × BitString n → BitString n × BitString n,
        ((xorBiasedFamily n).prior.bind fun s =>
            (PMF.uniformOfFintype (BitString n)).map fun x => f (s, x)) =
          (PMF.uniformOfFintype (BitString n × BitString n)).map f := fun f => by
      rw [← PMF.uniformOfFintype_prod, xorBiasedFamily]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    have h1 :
        ((xorBiasedFamily n).prior.bind fun s =>
            (PMF.uniformOfFintype (BitString n)).map fun x => (xorHide n s x, x)) =
          (PMF.uniformOfFintype (BitString n × BitString n)).map e := hpair e
    have h2 :
        ((xorBiasedFamily n).prior.bind fun s =>
            (PMF.uniformOfFintype (BitString n)).map fun x => (s, x)) =
          (PMF.uniformOfFintype (BitString n × BitString n)).map id := hpair id
    rw [h1, h2, PMF.map_id, PMF.uniformOfFintype_map_equiv e, dist_self]

private theorem card_bitString_fst_false {n : ℕ} (hn : 0 < n) :
    2 * (Finset.univ.filter fun s : BitString n => s ⟨0, hn⟩ = false).card = 2 ^ n := by
  let flip : BitString n → BitString n := fun s i => if i = ⟨0, hn⟩ then !s i else s i
  have hbij :
      (Finset.univ.filter fun s : BitString n => s ⟨0, hn⟩ = false).card =
        (Finset.univ.filter fun s : BitString n => s ⟨0, hn⟩ = true).card :=
    Finset.card_bij (fun s _ => flip s)
      (fun s hs => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, flip, ↓reduceIte] at hs ⊢
        rw [hs]
        rfl)
      (fun s₁ _ s₂ _ h => by
        funext i
        have hi := congrFun h i
        by_cases h0 : i = ⟨0, hn⟩
        · subst h0
          simp only [flip, ↓reduceIte, Bool.not_inj_iff] at hi
          exact hi
        · simp only [flip, h0, ↓reduceIte] at hi
          exact hi)
      (fun t ht => by
        refine ⟨flip t, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, flip, ↓reduceIte] at ht ⊢
          rw [ht]
          rfl
        · funext i
          by_cases h0 : i = ⟨0, hn⟩
          · subst h0
            simp only [flip, ↓reduceIte, Bool.not_not]
          · simp only [flip, h0, ↓reduceIte])
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString n)))
    (p := fun s => s ⟨0, hn⟩ = false)
  have hnot : (Finset.univ.filter fun s : BitString n => ¬ s ⟨0, hn⟩ = false) =
      Finset.univ.filter fun s : BitString n => s ⟨0, hn⟩ = true := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false]
  rw [hnot, ← hbij, Finset.card_univ, Cslib.BitString.card] at htot
  omega

theorem xorBiasedFamily_antiConcentrates {n : ℕ} (hn : 0 < n) :
    AntiConcentrates (xorBiasedFamily n) (3 / 2) (1 / 2) := by
  rw [AntiConcentrates, PMF.toOuterMeasure_apply_toReal]
  have hchar : ∀ s : BitString n,
      ((3 / 2 : ℝ) / (2 ^ n : ℝ) ≤ ((xorBiasedFamily n).sample s (zeroBits n)).toReal) ↔
        s ⟨0, hn⟩ = false := by
    intro s
    have hzero : xorMask s (zeroBits n) = s := by
      funext i
      change xor false (s i) = s i
      cases s i <;> rfl
    rw [xorBiasedFamily_sample_apply, hzero, baseDist_apply_toReal hn]
    have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    cases hs : s ⟨0, hn⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, le_refl]
    · simp only [↓reduceIte, Bool.true_eq_false, iff_false, not_le]
      exact div_lt_div_of_pos_right (by norm_num) h2pos
  have hsum :
      (∑ s : BitString n,
          if s ∈ {θ | (3 / 2 : ℝ) / (2 ^ n : ℝ) ≤
              ((xorBiasedFamily n).sample θ (zeroBits n)).toReal}
          then ((xorBiasedFamily n).prior s).toReal else 0) =
        ((Finset.univ.filter fun s : BitString n => s ⟨0, hn⟩ = false).card : ℝ) / (2 ^ n : ℝ) := by
    have hterm : ∀ s : BitString n,
        (if s ∈ {θ | (3 / 2 : ℝ) / (2 ^ n : ℝ) ≤
            ((xorBiasedFamily n).sample θ (zeroBits n)).toReal}
          then ((xorBiasedFamily n).prior s).toReal else 0) =
        if s ⟨0, hn⟩ = false then ((2 ^ n : ℝ))⁻¹ else 0 := fun s => by
      simp only [Set.mem_ofPred_eq, hchar s]
      simp only [xorBiasedFamily, PMF.uniformOfFintype_apply, Cslib.BitString.card,
        ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hsum]
  have hcardR : (2 : ℝ) * ((Finset.univ.filter fun s : BitString n => s ⟨0, hn⟩ = false).card : ℝ) =
      (2 ^ n : ℝ) := by exact_mod_cast card_bitString_fst_false hn
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  rw [le_div_iff₀ h2pos]
  linarith

/-! ### 2. Zero-Hypothesis Chain-Rule, Small-Conditional, and Inverter Witnesses -/

/-- Concrete `n = 2` witness exercising `prod_condBitDist_eq`, `prod_condBitDist_toReal_eq`, and
`small_conditional_avoidance` on `baseDist 2`. -/
theorem witness_chainRule_and_smallConditional_n2 (x : BitString 2) :
    (∏ i : Fin 2, condBitDist (baseDist 2) i (bitPrefix i.isLt.le x) (x i)) = baseDist 2 x ∧
      (∏ i : Fin 2, (condBitDist (baseDist 2) i (bitPrefix i.isLt.le x) (x i)).toReal) =
        (baseDist 2 x).toReal ∧
      ((baseDist 2).toOuterMeasure
        {y | ∃ i : Fin 2, (condBitDist (baseDist 2) i (bitPrefix i.isLt.le y) (y i)).toReal <
          (1 / 4 : ℝ) / 2}).toReal ≤ 1 / 4 :=
  ⟨prod_condBitDist_eq (baseDist 2) x,
   prod_condBitDist_toReal_eq (baseDist 2) x,
   small_conditional_avoidance (by omega) (baseDist 2) (by norm_num) (by norm_num)⟩

/-- Exact conditional inverter achieving zero expected conditional TV error. -/
noncomputable def exactInverter {Θ : Type*} {n : ℕ} (F : SamplingFamily Θ n) :
    KeyedPrefixPuzzle Θ n → PMF Bool :=
  fun p => condBitDist (F.sample p.key) p.idx p.pref

private theorem prefixInverterTVError_exactInverter {Θ : Type*} [Fintype Θ] {n : ℕ}
    (F : SamplingFamily Θ n) (hn : 0 < n) :
    prefixInverterTVError F hn (exactInverter F) = 0 := by
  have hsum := sum_coord_dist_eq_mul_prefixInverterTVError F hn (exactInverter F)
  have hz :
      (∑ θ : Θ, (F.prior θ).toReal *
        ∑ x : BitString n, (F.sample θ x).toReal *
          ∑ i : Fin n,
            dist (condBitDist (F.sample θ) i (bitPrefix i.isLt.le x))
              (exactInverter F ⟨θ, i, bitPrefix i.isLt.le x⟩)) = 0 := by
    refine Finset.sum_eq_zero fun θ _ => ?_
    rw [Finset.sum_eq_zero, mul_zero]
    intro x _
    rw [Finset.sum_eq_zero, mul_zero]
    intro i _
    exact dist_self _
  rw [hz] at hsum
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact (mul_eq_zero.mp hsum.symm).resolve_left hn0

private theorem xorBiasedFamily2_condBitDist_zero :
    condBitDist ((xorBiasedFamily 2).sample (zeroBits 2)) 0
      (bitPrefix (0 : Fin 2).isLt.le (zeroBits 2)) = biasedCoin34 := by
  ext b
  have hfst : (prefixBitJoint ((xorBiasedFamily 2).sample (zeroBits 2)) 0).map Prod.fst =
      prefixDist ((xorBiasedFamily 2).sample (zeroBits 2)) (Nat.zero_le 2) := by
    rw [prefixBitJoint, prefixDist, PMF.map_comp]
    rfl
  have hzero1 : prefixDist ((xorBiasedFamily 2).sample (zeroBits 2)) (Nat.zero_le 2)
      (bitPrefix (0 : Fin 2).isLt.le (zeroBits 2)) = 1 := by
    rw [prefixDist, PMF.map_apply, ← ((xorBiasedFamily 2).sample (zeroBits 2)).tsum_coe]
    refine tsum_congr fun x => ?_
    have hEq : bitPrefix (0 : Fin 2).isLt.le (zeroBits 2) = bitPrefix (Nat.zero_le 2) x :=
      funext fun i => Fin.elim0 i
    rw [hEq]
    simp only [↓reduceIte]
  have hsup : bitPrefix (0 : Fin 2).isLt.le (zeroBits 2) ∈
      ((prefixBitJoint ((xorBiasedFamily 2).sample (zeroBits 2)) 0).map Prod.fst).support := by
    rw [PMF.mem_support_iff, hfst, hzero1]
    exact one_ne_zero
  rw [condBitDist, PMF.conditionalSnd_apply _ _ hsup, hfst, hzero1, div_one,
    prefixBitJoint, PMF.map_apply, tsum_fintype]
  have hmarg : (baseDist 2).map (fun x : BitString 2 => x 0) = biasedCoin34 := by
    simpa only [baseDist, Fin.val_zero, ↓reduceIte] using
      PMF.pi_map_eval (fun i : Fin 2 =>
        if i.val = 0 then biasedCoin34 else PMF.uniformOfFintype Bool) 0
  have hmb := congrArg (fun p : PMF Bool => p b) hmarg
  rw [PMF.map_apply, tsum_fintype] at hmb
  rw [← hmb]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsub : bitPrefix (0 : Fin 2).isLt.le (zeroBits 2) = bitPrefix (0 : Fin 2).isLt.le x :=
    funext fun j => Fin.elim0 j
  have hmask : xorMask (zeroBits 2) x = x := by
    funext j
    change xor (x j) false = x j
    cases x j <;> rfl
  rw [xorBiasedFamily_sample_apply, hmask]
  by_cases hb : b = x 0
  · simp only [hsub, hb, ↓reduceIte]
  · simp only [Prod.mk.injEq, hsub, hb, and_false, ↓reduceIte]

/-- Concrete witness confirming that the uniform inverter has strictly positive
`prefixInverterTVError > 0` on `xorBiasedFamily 2`. -/
theorem witness_imperfect_inverter_positive_tv :
    0 < prefixInverterTVError (xorBiasedFamily 2) (by omega)
      (fun _ => PMF.uniformOfFintype Bool) := by
  have hdist_coin : dist biasedCoin34 (PMF.uniformOfFintype Bool) = 1 / 4 := by
    rw [PMF.dist_bool, biasedCoin34_true_toReal]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    norm_num
  have hsum := sum_coord_dist_eq_mul_prefixInverterTVError (xorBiasedFamily 2) (by omega)
    (fun _ => PMF.uniformOfFintype Bool)
  have hterm_pos : 0 < ((xorBiasedFamily 2).prior (zeroBits 2)).toReal *
      (((xorBiasedFamily 2).sample (zeroBits 2) (zeroBits 2)).toReal *
        dist (condBitDist ((xorBiasedFamily 2).sample (zeroBits 2)) 0
          (bitPrefix (0 : Fin 2).isLt.le (zeroBits 2))) (PMF.uniformOfFintype Bool)) := by
    rw [xorBiasedFamily2_condBitDist_zero, hdist_coin]
    have h1 : 0 < ((xorBiasedFamily 2).prior (zeroBits 2)).toReal := by
      simp only [xorBiasedFamily, PMF.uniformOfFintype_apply, Cslib.BitString.card,
        ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat]
      norm_num
    have h2 : 0 < ((xorBiasedFamily 2).sample (zeroBits 2) (zeroBits 2)).toReal := by
      have hm : xorMask (zeroBits 2) (zeroBits 2) = zeroBits 2 := by
        funext i
        rfl
      rw [xorBiasedFamily_sample_apply, hm, baseDist_apply_toReal (by omega)]
      norm_num [zeroBits]
    positivity
  have hge : ((xorBiasedFamily 2).prior (zeroBits 2)).toReal *
      (((xorBiasedFamily 2).sample (zeroBits 2) (zeroBits 2)).toReal *
        dist (condBitDist ((xorBiasedFamily 2).sample (zeroBits 2)) 0
          (bitPrefix (0 : Fin 2).isLt.le (zeroBits 2))) (PMF.uniformOfFintype Bool)) ≤
      (2 : ℝ) * prefixInverterTVError (xorBiasedFamily 2) (by omega)
        (fun _ => PMF.uniformOfFintype Bool) := by
    have h2 : (2 : ℝ) * prefixInverterTVError (xorBiasedFamily 2) (by omega)
        (fun _ => PMF.uniformOfFintype Bool) =
        ∑ θ : BitString 2, ((xorBiasedFamily 2).prior θ).toReal *
          ∑ x : BitString 2, ((xorBiasedFamily 2).sample θ x).toReal *
            ∑ i : Fin 2, dist (condBitDist ((xorBiasedFamily 2).sample θ) i (bitPrefix i.isLt.le x))
              (PMF.uniformOfFintype Bool) := by
      simpa only [Nat.cast_ofNat] using hsum.symm
    rw [h2]
    refine le_trans ?_ (Finset.single_le_sum (f := fun θ => ((xorBiasedFamily 2).prior θ).toReal *
      ∑ x : BitString 2, ((xorBiasedFamily 2).sample θ x).toReal *
        ∑ i : Fin 2, dist (condBitDist ((xorBiasedFamily 2).sample θ) i (bitPrefix i.isLt.le x))
          (PMF.uniformOfFintype Bool))
      (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)))
      (Finset.mem_univ (zeroBits 2)))
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun x => ((xorBiasedFamily 2).sample (zeroBits 2) x).toReal *
        ∑ i : Fin 2, dist (condBitDist ((xorBiasedFamily 2).sample (zeroBits 2)) i
          (bitPrefix i.isLt.le x)) (PMF.uniformOfFintype Bool))
      (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg))
      (Finset.mem_univ (zeroBits 2)))
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact Finset.single_le_sum
      (f := fun i : Fin 2 => dist (condBitDist ((xorBiasedFamily 2).sample (zeroBits 2)) i
        (bitPrefix i.isLt.le (zeroBits 2))) (PMF.uniformOfFintype Bool))
      (fun _ _ => dist_nonneg) (Finset.mem_univ (0 : Fin 2))
  linarith

/-! ### 3. Concrete Zero-Hypothesis Reduction Step Witnesses (`n = 2`) -/

/-- Concrete zero-hypothesis instantiation of `telescopingSampleCount_le`,
`telescoping_mult_approx_of_distInverter`, `telescoping_mult_approx_of_distInverter_le`,
`zeroProbApproximator_joint_success_ge`, `zeroProbApproximator_instance_fraction_ge`, and
`zeroProbApproximator_of_distInverter_le` on `xorBiasedFamily 2`. -/
theorem witness_telescoping_and_zeroProbApproximator_n2 :
    (telescopingSampleCount 2 (1 / 4) (1 / 4) : ℝ) ≤
        1 + 64 * (2 : ℝ) ^ 5 / ((1 / 4 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 3) ∧
      (((xorBiasedFamily 2).prior.bind fun θ => ((xorBiasedFamily 2).sample θ).bind fun x =>
          (telescopingEstimator (exactInverter (xorBiasedFamily 2))
            (telescopingSampleCount 2 (1 / 4) (1 / 4)) θ x).map fun est =>
              (θ, x, est)).toOuterMeasure
        {t | let (θ, x, est) := t;
          ¬ IsMultApprox (1 / 4) ((xorBiasedFamily 2).sample θ x).toReal est}).toReal ≤
          3 * (1 / 4 : ℝ) ∧
      ApproximatesZeroProbAt (xorBiasedFamily 2)
        (zeroProbApproximator (xorHide 2) (exactInverter (xorBiasedFamily 2))
          (telescopingSampleCount 2 (1 / 4) (min (1 / 2) ((3 / 2) * (1 / 2) / 54))))
        (1 / 4) (1 / 3) (1 / 3) := by
  have htv0 : prefixInverterTVError (xorBiasedFamily 2) (by omega)
      (exactInverter (xorBiasedFamily 2)) = 0 :=
    prefixInverterTVError_exactInverter (xorBiasedFamily 2) (by omega)
  have h4 := telescopingSampleCount_le (n := 2) (by omega) (ε := 1 / 4) (δ := 1 / 4)
    (by norm_num) (by norm_num)
  have hm_pos : 0 < telescopingSampleCount 2 (1 / 4) (1 / 4) :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have h5_gen := telescoping_mult_approx_of_distInverter
    (m := telescopingSampleCount 2 (1 / 4) (1 / 4)) (by omega) hm_pos (xorBiasedFamily 2)
    (exactInverter (xorBiasedFamily 2)) (ε := 1 / 4) (δ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := telescoping_mult_approx_of_distInverter_le (by omega) (xorBiasedFamily 2)
    (exactInverter (xorBiasedFamily 2)) (ε := 1 / 4) (δ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [htv0]; positivity)
  have hjoint := zeroProbApproximator_joint_success_ge
    (m := telescopingSampleCount 2 (1 / 4) (1 / 4)) (by omega) hm_pos (xorBiasedFamily 2)
    (xorHide 2) (exactInverter (xorBiasedFamily 2)) (α := 3 / 2) (c := 1 / 2) (δ_hide := 0)
    (ε := 1 / 4) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (xorBiasedFamily_antiConcentrates (by omega)) (xorBiasedFamily_hasHiding 2)
  have hfrac := zeroProbApproximator_instance_fraction_ge
    (m := telescopingSampleCount 2 (1 / 4) (1 / 4)) (by omega) hm_pos (xorBiasedFamily 2)
    (xorHide 2) (exactInverter (xorBiasedFamily 2)) (α := 3 / 2) (c := 1 / 2) (δ_hide := 0)
    (ε := 1 / 4) (δ := 1 / 4) (β := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (xorBiasedFamily_antiConcentrates (by omega)) (xorBiasedFamily_hasHiding 2)
  have h6 := zeroProbApproximator_of_distInverter_le (by omega) (xorBiasedFamily 2)
    (xorHide 2) (exactInverter (xorBiasedFamily 2)) (α := 3 / 2) (c := 1 / 2) (δ_hide := 0)
    (ε := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (xorBiasedFamily_antiConcentrates (by omega)) (xorBiasedFamily_hasHiding 2) (by norm_num)
    (by rw [htv0]; positivity)
  have h6' : ApproximatesZeroProbAt (xorBiasedFamily 2)
      (zeroProbApproximator (xorHide 2) (exactInverter (xorBiasedFamily 2))
        (telescopingSampleCount 2 (1 / 4) (min (1 / 2) ((3 / 2) * (1 / 2) / 54))))
      (1 / 4) (1 / 3) (1 / 3) := by
    simpa only [show 2 * (1 / 2 : ℝ) / 3 = 1 / 3 by norm_num] using h6
  exact ⟨h4, h5.trans (by linarith [h5_gen, hjoint, hfrac] : _ ≤ _), h6'⟩

/-! ### 4. Infinite-Family Asymptotic Ensemble Non-Vacuity Witnesses -/

/-- Infinite asymptotic sampling ensemble with `outLen lam = lam + 1` and XOR-masked biased
distributions `xorBiasedFamily (lam + 1)`. -/
@[expose] noncomputable def xorBiasedEnsemble : SamplingEnsemble where
  Key lam := BitString (lam + 1)
  fintypeKey _ := inferInstance
  outLen lam := lam + 1
  outLen_pos lam := Nat.succ_pos lam
  family lam := xorBiasedFamily (lam + 1)

/-- Concrete infinite-ensemble witness exercising `zeroProbApproximator_infOften_of_not_distOWPuzz`,
`isPrefixDistOWPuzz_of_zeroProbApproximator_fail`, and
`isPrefixDistOWPuzz_io_of_zeroProbApproximator_fail_io` on `xorBiasedEnsemble`. -/
theorem witness_asymptotic_ensemble :
    (∃ m : ℕ → ℕ,
      (∀ lam, (m lam : ℝ) ≤
        1 + 64 * (((lam + 1 : ℕ) ^ 1 : ℕ) : ℝ) ^ 5 /
          ((1 / 4 : ℝ) ^ 2 * (min (1 / 2) ((3 / 2) * (1 / 2) / 54)) ^ 3)) ∧
      ∀ N : ℕ, ∃ lam, N ≤ lam ∧
        ApproximatesZeroProbAt (xorBiasedEnsemble.family lam)
          (zeroProbApproximator (xorHide (lam + 1))
            (exactInverter (xorBiasedEnsemble.family lam)) (m lam))
          (1 / 4) (1 / 3) (2 * (1 / 2) / 3)) ∧
    (∃ (d : ℕ) (m : ℕ → ℕ),
      ∀ (A : ∀ lam, KeyedPrefixPuzzle (xorBiasedEnsemble.Key lam)
          (xorBiasedEnsemble.outLen lam) → PMF Bool),
        (∃ N : ℕ, ∀ lam, N ≤ lam →
          ¬ ApproximatesZeroProbAt (xorBiasedEnsemble.family lam)
              (zeroProbApproximator (xorHide (lam + 1)) (A lam) (m lam))
              (1 / 4) (1 / 3) (2 * (1 / 2) / 3)) →
        (∃ N' : ℕ, ∀ lam, N' ≤ lam →
          1 / ((lam + 1 : ℝ) ^ d) <
            prefixInverterTVError (xorBiasedEnsemble.family lam)
              (xorBiasedEnsemble.outLen_pos lam) (A lam)) ∧
        IsPrefixDistOWPuzzAgainst xorBiasedEnsemble A) ∧
    (∃ (d : ℕ) (m : ℕ → ℕ),
      ∀ (A : ∀ lam, KeyedPrefixPuzzle (xorBiasedEnsemble.Key lam)
          (xorBiasedEnsemble.outLen lam) → PMF Bool),
        (∀ N : ℕ, ∃ lam, N ≤ lam ∧
          ¬ ApproximatesZeroProbAt (xorBiasedEnsemble.family lam)
              (zeroProbApproximator (xorHide (lam + 1)) (A lam) (m lam))
              (1 / 4) (1 / 3) (2 * (1 / 2) / 3)) →
        ∀ N : ℕ, ∃ lam, N ≤ lam ∧
          1 / ((lam + 1 : ℝ) ^ d) <
            prefixInverterTVError (xorBiasedEnsemble.family lam)
              (xorBiasedEnsemble.outLen_pos lam) (A lam)) := by
  have hout : ∀ lam, xorBiasedEnsemble.outLen lam ≤ (lam + 1) ^ 1 := fun lam => by
    simp only [xorBiasedEnsemble, pow_one, le_refl]
  have hac : ∀ lam, AntiConcentrates (xorBiasedEnsemble.family lam) (3 / 2) (1 / 2) :=
    fun lam => xorBiasedFamily_antiConcentrates (Nat.succ_pos lam)
  have hhide : ∀ lam, HasHiding (xorBiasedEnsemble.family lam) (xorHide (lam + 1)) 0 :=
    fun lam => xorBiasedFamily_hasHiding (lam + 1)
  have hδ : ∀ lam, 0 ≤ lam → (0 : ℝ) ≤ (1 / 2 : ℝ) / 18 := fun _ _ => by norm_num
  obtain ⟨m1, hm1_bd, hm1_app⟩ := zeroProbApproximator_infOften_of_not_distOWPuzz
    xorBiasedEnsemble (fun lam => xorHide (lam + 1)) (fun _ => 0)
    (d_n := 1) (N_hide := 0) (α := 3 / 2) (c := 1 / 2) (ε := 1 / 4)
    hout (by norm_num) (by norm_num) (by norm_num) (by norm_num) hac hhide hδ
  have hnot_ow : ¬ IsPrefixDistOWPuzzAgainst xorBiasedEnsemble
      (fun lam => exactInverter (xorBiasedEnsemble.family lam)) := by
    rintro ⟨d, N, hN⟩
    have hlt := hN N le_rfl
    rw [prefixInverterTVError_exactInverter] at hlt
    have hpos : (0 : ℝ) < 1 / ((N + 1 : ℝ) ^ d) := by positivity
    linarith
  obtain ⟨d2, m2, _, hm2⟩ := isPrefixDistOWPuzz_of_zeroProbApproximator_fail
    xorBiasedEnsemble (fun lam => xorHide (lam + 1)) (fun _ => 0)
    (d_n := 1) (N_hide := 0) (α := 3 / 2) (c := 1 / 2) (ε := 1 / 4)
    hout (by norm_num) (by norm_num) (by norm_num) (by norm_num) hac hhide hδ
  obtain ⟨d3, m3, _, hm3⟩ := isPrefixDistOWPuzz_io_of_zeroProbApproximator_fail_io
    xorBiasedEnsemble (fun lam => xorHide (lam + 1)) (fun _ => 0)
    (d_n := 1) (N_hide := 0) (α := 3 / 2) (c := 1 / 2) (ε := 1 / 4)
    hout (by norm_num) (by norm_num) (by norm_num) (by norm_num) hac hhide hδ
  exact ⟨⟨m1, hm1_bd, hm1_app (fun lam => exactInverter (xorBiasedEnsemble.family lam)) hnot_ow⟩,
    ⟨d2, m2, hm2⟩, ⟨d3, m3, hm3⟩⟩

end CslibFrontierTests.Crypto.Quantum.Microcrypt.SamplingOWPuzzCore
