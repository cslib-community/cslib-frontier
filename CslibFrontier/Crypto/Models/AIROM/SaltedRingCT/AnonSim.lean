/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.AnonDefs
import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.AnonSimCore
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Exact Zero-Knowledge Cyclic Programming Bound for Salted RingCT

Proves `real_sim_stage2_adv_le`: conditioned on a stage-1 challenge cache `cache` supported on
`Q`, replacing the real salted MLSAG signature and unprogrammed challenge slice with the cyclic
zero-knowledge simulator (`programRing`, `simCtx`) incurs distinguishing advantage at most
`(n * Q.card + n.choose 2) / |G|`.
-/

namespace Cslib.Crypto.AIROM.SaltedRingCT

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section AnonSimMain

variable {q n k : ℕ} {Salt G M : Type} [Fact q.Prime] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [NeZero n]

private def simGoodTuple (g h : G) (hp : G → G) (tx : RingCTTx G M q n k) (I : G)
    (Q : Finset (RingCTChalInput G M q n k))
    (c sK sB : Fin n → ZMod q) : Prop :=
  (∀ i : Fin n, simCtx g h hp tx I c sK sB i ∉ Q) ∧
    Function.Injective (simCtx g h hp tx I c sK sB)

omit [NeZero n] in
private theorem card_fix_coord (π : Fin n) (f : Fin n → ZMod q) :
    (Finset.univ.filter fun s : Fin n → ZMod q => ∀ i ≠ π, s i = f i).card = q := by
  have hinj : Function.Injective (fun y : ZMod q => Function.update f π y) := fun _ _ heq => by
    have h1 := congrFun heq π; simpa [Function.update_self] using h1
  have heq : (Finset.univ.filter fun s : Fin n → ZMod q => ∀ i ≠ π, s i = f i) =
      Finset.univ.image (fun y : ZMod q => Function.update f π y) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hs; exact ⟨s π, funext fun i => by by_cases hi : i = π <;> simp [hi, hs]⟩
    · rintro ⟨_, rfl⟩ i hi; simp [hi]
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]

omit [NeZero n] in
private theorem sum_match_pair (π : Fin n) (fK fB : Fin n → ZMod q) :
    (∑ sK : Fin n → ZMod q, ∑ sB : Fin n → ZMod q,
      (q : ℝ≥0∞)⁻¹ ^ n * ((q : ℝ≥0∞)⁻¹ ^ n *
        if (∀ i ≠ π, sK i = fK i) ∧ (∀ i ≠ π, sB i = fB i) then (1 : ℝ≥0∞) else 0)) =
      (q : ℝ≥0∞)⁻¹ ^ (2 * n) * ((q : ℝ≥0∞) * (q : ℝ≥0∞)) := by
  have hcard_s (sK : Fin n → ZMod q) :
      (Finset.univ.filter fun sB : Fin n → ZMod q =>
        (∀ i ≠ π, sK i = fK i) ∧ (∀ i ≠ π, sB i = fB i)).card =
      if (∀ i ≠ π, sK i = fK i) then q else 0 := by
    by_cases hs : ∀ i ≠ π, sK i = fK i
    · rw [ite_eq_left hs]
      convert card_fix_coord π fB using 2
      ext sB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨hs, h⟩⟩
    · rw [ite_eq_right hs]
      exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h => hs h.1)
  have hinner (sK : Fin n → ZMod q) :
      (∑ sB : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n * ((q : ℝ≥0∞)⁻¹ ^ n *
        if (∀ i ≠ π, sK i = fK i) ∧ (∀ i ≠ π, sB i = fB i) then (1 : ℝ≥0∞) else 0)) =
      (q : ℝ≥0∞)⁻¹ ^ (2 * n) * if (∀ i ≠ π, sK i = fK i) then (q : ℝ≥0∞) else 0 := by
    simp_rw [← Finset.mul_sum, ← mul_assoc, ← pow_add, ← two_mul]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one, hcard_s sK]
    split_ifs <;> simp
  simp_rw [hinner, ← Finset.mul_sum]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_fix_coord π fK]

omit [DecidableEq M] in
private theorem real_weight_le (g h : G) (a : Salt) (hp : G → G) (tx : RingCTTx G M q n k)
    (π : Fin n) (x z : ZMod q) (hpk : (tx.ring π).pk = x • g)
    (hbal : balanceDiff g tx π = z • h)
    (comp : (RingCTChalInput G M q n k → ZMod q) → ℝ≥0∞)
    (σ : RingCTSig Salt G q n) (hc : RingCTChalInput G M q n k → ZMod q)
    (hsalt : σ.salt = a) (hI : σ.keyImage = x • hp (tx.ring π).pk)
    (c : Fin n → ZMod q) (hc0 : c 0 = σ.c0)
    (hstep : ∀ i : Fin n, hc (simCtx g h hp tx (x • hp (tx.ring π).pk) c σ.sKey σ.sBal i) =
      c (i + 1)) :
    (q : ℝ≥0∞)⁻¹ ^ (2 * n) * comp hc =
      (∑' hc', comp hc' *
        (∑' uK, (q : ℝ≥0∞)⁻¹ * ∑' uB, (q : ℝ≥0∞)⁻¹ * ∑' sK, (q : ℝ≥0∞)⁻¹ ^ n *
          ∑' sB, (open scoped Classical in
            if (σ, hc) = (mlsagSign g h (fun p => hp p.2) (fun p => hc' p.2) a tx π x z uK uB sK sB,
              hc') then (q : ℝ≥0∞)⁻¹ ^ n else 0))) := by
  classical
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hinv : (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel hq0 (ENNReal.natCast_ne_top _)
  rw [tsum_eq_single hc (fun hc' hne => by
    have hneq : ∀ uK uB sK sB,
        (σ, hc) ≠ (mlsagSign g h (fun p => hp p.2) (fun p => hc' p.2) a tx π x z uK uB sK sB,
          hc') := fun _ _ _ _ heq => hne (Prod.mk.inj heq).2.symm
    simp only [hneq, ↓reduceIte, tsum_zero, mul_zero]), mul_comm (comp hc)]
  congr 1
  have hnorm : (∑' uK, (q : ℝ≥0∞)⁻¹ * ∑' uB, (q : ℝ≥0∞)⁻¹ * ∑' sK, (q : ℝ≥0∞)⁻¹ ^ n *
      ∑' sB, if (σ, hc) = (mlsagSign g h (fun p => hp p.2) (fun p => hc p.2) a tx π x z uK uB sK sB,
        hc) then (q : ℝ≥0∞)⁻¹ ^ n else 0) =
      ∑ uK : ZMod q, (q : ℝ≥0∞)⁻¹ * ∑ uB : ZMod q, (q : ℝ≥0∞)⁻¹ * ∑ sK : Fin n → ZMod q,
        (q : ℝ≥0∞)⁻¹ ^ n * ∑ sB : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
          if mlsagSign g h (fun p => hp p.2) (fun p => hc p.2) a tx π x z uK uB sK sB = σ
          then 1 else 0 := by
    simp only [tsum_fintype, Prod.mk.injEq, and_true, eq_comm (a := σ), mul_ite, mul_one, mul_zero]
  rw [hnorm]
  simp_rw [Internal.mlsagSign_eq_iff g h a hp tx π x z hpk hbal hc σ hsalt hI c hc0 hstep]
  rw [Finset.sum_eq_single (σ.sKey π + c π * x) (fun _ _ he => by simp [he]) (by simp),
    Finset.sum_eq_single (σ.sBal π + c π * z) (fun _ _ he => by simp [he]) (by simp)]
  simp only [true_and]
  have hmul : (q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞)⁻¹ *
      ∑ sK : Fin n → ZMod q, ∑ sB : Fin n → ZMod q,
        (q : ℝ≥0∞)⁻¹ ^ n * ((q : ℝ≥0∞)⁻¹ ^ n *
          if (∀ i ≠ π, sK i = σ.sKey i) ∧ (∀ i ≠ π, sB i = σ.sBal i) then (1 : ℝ≥0∞) else 0)) =
      (q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞)⁻¹ ^ (2 * n) * ((q : ℝ≥0∞) * (q : ℝ≥0∞)))) := by
    rw [sum_match_pair π σ.sKey σ.sBal]
  have hlhs : (∑ sK : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
      ∑ sB : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
        if (∀ i ≠ π, sK i = σ.sKey i) ∧ (∀ i ≠ π, sB i = σ.sBal i) then (1 : ℝ≥0∞) else 0) =
      ∑ sK : Fin n → ZMod q, ∑ sB : Fin n → ZMod q,
        (q : ℝ≥0∞)⁻¹ ^ n * ((q : ℝ≥0∞)⁻¹ ^ n *
          if (∀ i ≠ π, sK i = σ.sKey i) ∧ (∀ i ≠ π, sB i = σ.sBal i) then (1 : ℝ≥0∞) else 0) :=
    Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  rw [hlhs, hmul]
  calc (q : ℝ≥0∞)⁻¹ ^ (2 * n)
      = ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)) * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)) *
          (q : ℝ≥0∞)⁻¹ ^ (2 * n) := by rw [hinv, one_mul, one_mul]
    _ = _ := by ring

private theorem sim_good_term_eq (g h : G) (a : Salt) (hp : G → G) (tx : RingCTTx G M q n k)
    (I : G) (Q : Finset (RingCTChalInput G M q n k)) (σ : RingCTSig Salt G q n)
    (hc : RingCTChalInput G M q n k → ZMod q) (hsalt : σ.salt = a) (hI : σ.keyImage = I)
    (c : Fin n → ZMod q) (hc0 : c 0 = σ.c0)
    (hstep : ∀ i : Fin n, hc (simCtx g h hp tx I c σ.sKey σ.sBal i) = c (i + 1))
    (hunc : ∀ i : Fin n, simCtx g h hp tx I c σ.sKey σ.sBal i ∉ Q)
    (hinj : Function.Injective (simCtx g h hp tx I c σ.sKey σ.sBal))
    (hcBase : RingCTChalInput G M q n k → ZMod q) :
    (∑' c', (q : ℝ≥0∞)⁻¹ ^ n * ∑' sK', (q : ℝ≥0∞)⁻¹ ^ n * ∑' sB', (q : ℝ≥0∞)⁻¹ ^ n *
      (open scoped Classical in
        if simGoodTuple g h hp tx I Q c' sK' sB' ∧
          (⟨a, I, c' 0, sK', sB'⟩, programRing (simCtx g h hp tx I c' sK' sB') c' hcBase) =
          (σ, hc) then (1 : ℝ≥0∞) else 0)) =
      (q : ℝ≥0∞)⁻¹ ^ (3 * n) *
        (open scoped Classical in
          if programRing (simCtx g h hp tx I c σ.sKey σ.sBal) c hcBase = hc then 1 else 0) := by
  classical
  rw [tsum_eq_single c (fun c' hcne =>
    mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun sK' =>
      mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun sB' =>
        mul_eq_zero_of_right _ (ite_eq_right fun ⟨⟨_, hi'⟩, heq⟩ => by
          have hsig := (Prod.mk.inj heq).1
          have hsK := congrArg RingCTSig.sKey hsig
          have hsB := congrArg RingCTSig.sBal hsig
          subst hsK hsB
          exact hcne (Internal.simCtx_chain_unique g h hp tx I (congrArg RingCTSig.c0 hsig) hc0
            (fun i => by
              have h1 := (congrFun (Prod.mk.inj heq).2
                (simCtx g h hp tx I c' σ.sKey σ.sBal i)).symm
              rwa [Internal.programRing_apply_of_injective hi'] at h1)
            hstep))))),
    tsum_eq_single σ.sKey (fun sK' hne => by
      simp [Prod.mk.injEq, show (⟨a, I, c 0, sK', _⟩ : RingCTSig Salt G q n) ≠ σ from
        fun hs => hne (congrArg RingCTSig.sKey hs)]),
    tsum_eq_single σ.sBal (fun sB' hne => by
      simp [Prod.mk.injEq, show (⟨a, I, c 0, σ.sKey, sB'⟩ : RingCTSig Salt G q n) ≠ σ from
        fun hs => hne (congrArg RingCTSig.sBal hs)])]
  have hsig_eq : (⟨a, I, c 0, σ.sKey, σ.sBal⟩ : RingCTSig Salt G q n) = σ := by
    cases σ; simp_all
  simp only [hsig_eq, show simGoodTuple g h hp tx I Q c σ.sKey σ.sBal from ⟨hunc, hinj⟩,
    true_and, Prod.mk.injEq, ← mul_assoc, ← pow_add]
  congr 2; omega

omit [DecidableEq G] [Fintype M] [DecidableEq M] [NeZero n] in
private theorem sum_simGood_compl_le (hCard : Fintype.card G = q) (g h : G) (hg : g ≠ 0)
    (hp : G → G) (tx : RingCTTx G M q n k) (I : G)
    (Q : Finset (RingCTChalInput G M q n k)) :
    let sumGood : ℝ≥0∞ :=
      ∑ c : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n * ∑ sK : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
        ∑ sB : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
          (open scoped Classical in if simGoodTuple g h hp tx I Q c sK sB then (1 : ℝ≥0∞) else 0)
    (1 - sumGood).toReal ≤ ((n * Q.card + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ) := by
  classical
  intro sumGood
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hinv : (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel hq0 (ENNReal.natCast_ne_top _)
  have hpow : (q : ℝ≥0∞) ^ n * (q : ℝ≥0∞)⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_comm, hinv, one_pow]
  have htot : sumGood +
      ∑ c : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n * ∑ sB : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
        (PMF.uniformOfFintype (Fin n → ZMod q)).toOuterMeasure
          {sK | ¬ simGoodTuple g h hp tx I Q c sK sB} = 1 := by
    dsimp only [sumGood]
    rw [← Finset.sum_add_distrib]
    calc _ = ∑ _c : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
            ∑ _sB : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n * 1 := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← mul_add]; congr 1
          have hsw : (∑ sK : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
              ∑ sB : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
                (if simGoodTuple g h hp tx I Q c sK sB then (1 : ℝ≥0∞) else 0)) =
              ∑ sB : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
                ∑ sK : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
                  (if simGoodTuple g h hp tx I Q c sK sB then (1 : ℝ≥0∞) else 0) := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
          rw [hsw, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun sB _ => ?_
          rw [← mul_add]; congr 1
          simp only [PMF.toOuterMeasure_apply, tsum_fintype, ← Finset.sum_add_distrib]
          calc ∑ sK : Fin n → ZMod q, _
              = ∑ _sK : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n :=
                Finset.sum_congr rfl fun sK _ => by
                  by_cases hgt : simGoodTuple g h hp tx I Q c sK sB <;> simp [hgt, ENNReal.inv_pow]
            _ = 1 := by simp [Finset.sum_const, ZMod.card, nsmul_eq_mul, hpow]
      _ = 1 := by simp [Finset.sum_const, ZMod.card, nsmul_eq_mul, hpow]
  have hsum_fin : sumGood ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [← htot]; exact le_self_add)
  have hsub : 1 - sumGood =
      ∑ c : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n * ∑ sB : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
        (PMF.uniformOfFintype (Fin n → ZMod q)).toOuterMeasure
          {sK | ¬ simGoodTuple g h hp tx I Q c sK sB} := by
    rw [← htot, ENNReal.add_sub_cancel_left hsum_fin]
  have hqinv_fin : (q : ℝ≥0∞)⁻¹ ^ n ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hq0)
  have hterm_fin (c : Fin n → ZMod q) :
      (q : ℝ≥0∞)⁻¹ ^ n * ∑ sB : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
        (PMF.uniformOfFintype (Fin n → ZMod q)).toOuterMeasure
          {sK | ¬ simGoodTuple g h hp tx I Q c sK sB} ≠ ⊤ :=
    ENNReal.mul_ne_top hqinv_fin (ENNReal.sum_ne_top.mpr fun _ _ =>
      ENNReal.mul_ne_top hqinv_fin (Probability.PMF.toOuterMeasure_ne_top _ _))
  rw [hsub, ENNReal.toReal_sum (fun c _ => hterm_fin c)]
  calc ∑ c : Fin n → ZMod q, _
      ≤ ∑ _c : Fin n → ZMod q, ((q : ℝ≥0∞)⁻¹ ^ n).toReal *
          ∑ _sB : Fin n → ZMod q, ((q : ℝ≥0∞)⁻¹ ^ n).toReal *
            (((n * Q.card + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ)) :=
        Finset.sum_le_sum fun c _ => by
          rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun _ _ =>
            ENNReal.mul_ne_top hqinv_fin (Probability.PMF.toOuterMeasure_ne_top _ _))]
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun sB _ => ?_) ENNReal.toReal_nonneg
          rw [ENNReal.toReal_mul]
          exact mul_le_mul_of_nonneg_left
            (Internal.prob_sim_bad_le hCard g h hg hp tx I Q c sB) ENNReal.toReal_nonneg
    _ = ((n * Q.card + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ) := by
        have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          ZMod.card, nsmul_eq_mul, Nat.cast_pow, ENNReal.toReal_pow, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hqr, one_pow, one_mul,
          ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hqr, one_pow, one_mul]

/-- Exact stage-2 zero-knowledge simulation bound conditioned on stage-1 cache `cache` supported
on `Q`. -/
public theorem real_sim_stage2_adv_le (hCard : Fintype.card G = q) (g h : G) (hg : g ≠ 0)
    (a : Salt) (hp : G → G) (tx : RingCTTx G M q n k)
    (π : Fin n) (x z : ZMod q) (hpk : (tx.ring π).pk = x • g)
    (hbal : balanceDiff g tx π = z • h)
    (cache : RandomOracle.Cache (fun _ : RingCTChalInput G M q n k => ZMod q))
    (Q : Finset (RingCTChalInput G M q n k)) (hQ : ∀ d, (cache d).isSome = true → d ∈ Q)
    (stage2 : RingCTSig Salt G q n × (RingCTChalInput G M q n k → ZMod q) → PMF Bool) :
    let I := x • hp (tx.ring π).pk
    let comp := RandomOracle.complete
      (fun _ : RingCTChalInput G M q n k => PMF.uniformOfFintype (ZMod q)) cache
    let pReal := comp.bind fun hc =>
      (PMF.uniformOfFintype (ZMod q)).bind fun uK =>
      (PMF.uniformOfFintype (ZMod q)).bind fun uB =>
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun sK =>
      (PMF.uniformOfFintype (Fin n → ZMod q)).map fun sB =>
        (mlsagSign g h (fun p => hp p.2) (fun p => hc p.2) a tx π x z uK uB sK sB, hc)
    let pSim := comp.bind fun hc =>
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun c =>
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun sK =>
      (PMF.uniformOfFintype (Fin n → ZMod q)).map fun sB =>
        (⟨a, I, c 0, sK, sB⟩, programRing (simCtx g h hp tx I c sK sB) c hc)
    (Game.advantage (pReal.bind stage2) (pSim.bind stage2) : ℝ) ≤
      ((n * Q.card + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ) := by
  intro I comp pReal pSim
  let Good (y : RingCTSig Salt G q n × (RingCTChalInput G M q n k → ZMod q)) : Prop :=
    y.1.salt = a ∧ y.1.keyImage = I ∧
      ∃ c : Fin n → ZMod q, c 0 = y.1.c0 ∧
        (∀ i : Fin n, y.2 (simCtx g h hp tx I c y.1.sKey y.1.sBal i) = c (i + 1)) ∧
        simGoodTuple g h hp tx I Q c y.1.sKey y.1.sBal
  let w (y : RingCTSig Salt G q n × (RingCTChalInput G M q n k → ZMod q)) : ℝ≥0∞ :=
    open scoped Classical in if Good y then ((q : ℝ≥0∞)⁻¹) ^ (2 * n) * comp y.2 else 0
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hinv : (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel hq0 (ENNReal.natCast_ne_top _)
  have hw_real (y) : w y ≤ pReal y := by
    classical
    rcases y with ⟨σ, hc⟩
    by_cases hy : Good (σ, hc)
    · have ⟨hsalt, hI, c, hc0, hstep, _⟩ := hy
      simp only [w, ite_eq_left hy, pReal, PMF.bind_apply, PMF.map_apply,
        PMF.uniformOfFintype_apply, ZMod.card, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow, ENNReal.inv_pow]
      exact le_of_eq (real_weight_le g h a hp tx π x z hpk hbal comp σ hc hsalt hI c hc0 hstep)
    · simp [w, hy]
  let pGood (y : RingCTSig Salt G q n × (RingCTChalInput G M q n k → ZMod q)) : ℝ≥0∞ :=
    open scoped Classical in
    ∑' hc0, comp hc0 * ∑' c, (q : ℝ≥0∞)⁻¹ ^ n * ∑' sK, (q : ℝ≥0∞)⁻¹ ^ n *
      ∑' sB, (q : ℝ≥0∞)⁻¹ ^ n *
        if simGoodTuple g h hp tx I Q c sK sB ∧
          (⟨a, I, c 0, sK, sB⟩, programRing (simCtx g h hp tx I c sK sB) c hc0) = y
        then 1 else 0
  have hpGood_eq_w (y) : pGood y = w y := by
    classical
    rcases y with ⟨σ, hc⟩
    by_cases hy : Good (σ, hc)
    · have ⟨hsalt, hI, c, hc0, hstep, hunc, hinj⟩ := hy
      simp only [pGood, sim_good_term_eq g h a hp tx I Q σ hc hsalt hI c hc0 hstep hunc hinj,
        w, ite_eq_left hy]
      calc ∑' hc0, comp hc0 * ((q : ℝ≥0∞)⁻¹ ^ (3 * n) *
              if programRing (simCtx g h hp tx I c σ.sKey σ.sBal) c hc0 = hc then 1 else 0)
          = (q : ℝ≥0∞)⁻¹ ^ (3 * n) * ∑' hc0, comp hc0 *
              (if programRing (simCtx g h hp tx I c σ.sKey σ.sBal) c hc0 = hc then 1 else 0) := by
            rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ => by ring
        _ = (q : ℝ≥0∞)⁻¹ ^ (3 * n) * ((q : ℝ≥0∞) ^ n * comp hc) := by
            rw [Internal.sum_complete_programRing cache Q hQ _ c hc hstep hunc hinj]
        _ = (q : ℝ≥0∞)⁻¹ ^ (2 * n) * comp hc := by
            rw [show 3 * n = 2 * n + n by omega, pow_add, mul_assoc, ← mul_assoc ((q : ℝ≥0∞)⁻¹ ^ n),
              ← mul_pow, hinv, one_pow, one_mul]
    · simp only [pGood, w, ite_eq_right hy]
      refine tsum_eq_zero_iff.mpr fun hc0 => mul_eq_zero_of_right _
        (tsum_eq_zero_iff.mpr fun c' => mul_eq_zero_of_right _
        (tsum_eq_zero_iff.mpr fun sK' => mul_eq_zero_of_right _
        (tsum_eq_zero_iff.mpr fun sB' => mul_eq_zero_of_right _
        (ite_eq_right fun ⟨⟨hunc', hinj'⟩, heq⟩ => hy ?_))))
      have ⟨hsig, hpr⟩ := Prod.mk.inj heq
      have hsK : sK' = σ.sKey := congrArg RingCTSig.sKey hsig
      have hsB : sB' = σ.sBal := congrArg RingCTSig.sBal hsig
      subst hsK hsB
      refine ⟨(congrArg RingCTSig.salt hsig).symm, (congrArg RingCTSig.keyImage hsig).symm,
        c', congrArg RingCTSig.c0 hsig,
        fun i => by rw [← hpr]; exact Internal.programRing_apply_of_injective hinj' c' hc0 i,
        hunc', hinj'⟩
  have hw_sim (y) : w y ≤ pSim y := by
    rw [← hpGood_eq_w]
    simp only [pGood, pSim, PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, ENNReal.inv_pow]
    refine tsum_le_tsum fun hc0 => mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun c' => mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun sK' => mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun sB' => by
        classical
        by_cases h1 : simGoodTuple g h hp tx I Q c' sK' sB' ∧
            (⟨a, I, c' 0, sK', sB'⟩, programRing (simCtx g h hp tx I c' sK' sB') c' hc0) = y
        · simp [h1.1, h1.2]
        · simp [h1]) zero_le) zero_le) zero_le
  have hsum_w : ∑' y, w y =
      ∑ c : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n * ∑ sK : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
        ∑ sB : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
          (open scoped Classical in if simGoodTuple g h hp tx I Q c sK sB then (1 : ℝ≥0∞) else 0) :=
    by
      classical
      simp_rw [← hpGood_eq_w, pGood]
      rw [tsum_comm]
      have hbody (hc0 : RingCTChalInput G M q n k → ZMod q) :
          (∑' y, comp hc0 * ∑' c, (q : ℝ≥0∞)⁻¹ ^ n * ∑' sK, (q : ℝ≥0∞)⁻¹ ^ n *
            ∑' sB, (q : ℝ≥0∞)⁻¹ ^ n *
              if simGoodTuple g h hp tx I Q c sK sB ∧
                ((⟨a, I, c 0, sK, sB⟩ : RingCTSig Salt G q n),
                  programRing (simCtx g h hp tx I c sK sB) c hc0) = y
              then 1 else 0) =
          comp hc0 * ∑ c, (q : ℝ≥0∞)⁻¹ ^ n * ∑ sK, (q : ℝ≥0∞)⁻¹ ^ n *
            ∑ sB, (q : ℝ≥0∞)⁻¹ ^ n * if simGoodTuple g h hp tx I Q c sK sB then 1 else 0 := by
        rw [ENNReal.tsum_mul_left]; refine congrArg (comp hc0 * ·) ?_
        rw [tsum_comm, tsum_fintype]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [ENNReal.tsum_mul_left]; refine congrArg ((q : ℝ≥0∞)⁻¹ ^ n * ·) ?_
        rw [tsum_comm, tsum_fintype]; refine Finset.sum_congr rfl fun sK _ => ?_
        rw [ENNReal.tsum_mul_left]; refine congrArg ((q : ℝ≥0∞)⁻¹ ^ n * ·) ?_
        rw [tsum_comm, tsum_fintype]; refine Finset.sum_congr rfl fun sB _ => ?_
        rw [ENNReal.tsum_mul_left]; refine congrArg ((q : ℝ≥0∞)⁻¹ ^ n * ·) ?_
        simp only [ite_and]; by_cases hg' : simGoodTuple g h hp tx I Q c sK sB <;> simp [hg']
      simp_rw [hbody, ENNReal.tsum_mul_right, comp.tsum_coe, one_mul]
  refine Internal.advantage_le_of_sub_pmf pReal pSim w stage2 hw_real hw_sim ?_
  rw [hsum_w]
  exact sum_simGood_compl_le hCard g h hg hp tx I Q

end AnonSimMain

end Cslib.Crypto.AIROM.SaltedRingCT
