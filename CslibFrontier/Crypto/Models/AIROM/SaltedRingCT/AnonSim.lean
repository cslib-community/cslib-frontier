/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.AnonDefs
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.AnonSimCore
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Exact Zero-Knowledge Cyclic Programming Bound for Salted RingCT

Proves `Internal.real_sim_stage2_adv_le`: conditioned on a stage-1 challenge cache `cache`
supported on `Q`, replacing the real salted MLSAG signature and unprogrammed challenge slice with
the cyclic zero-knowledge simulator (`programRing`, `simCtx`) incurs distinguishing advantage at
most `(n * Q.card + n.choose 2) / |G|`.
-/

namespace Cslib.Crypto.AIROM.SaltedRingCT.Internal

open Cslib.Probability
open scoped ENNReal

section AnonSimMain

variable {q n k : ℕ} {Salt G M : Type} [Fact q.Prime] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [NeZero n]

private def simGoodTuple (g h : G) (hp : G → G) (tx : RingCTTx G M q n k) (I : G)
    (Q : Finset (RingCTChalInput G M q n k)) (c sK sB : Fin n → ZMod q) : Prop :=
  (∀ i : Fin n, simCtx g h hp tx I c sK sB i ∉ Q) ∧
    Function.Injective (simCtx g h hp tx I c sK sB)

private theorem q_inv_mul_cancel : (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞) = 1 :=
  ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)
    (ENNReal.natCast_ne_top _)

omit [NeZero n] in
private theorem card_fix_coord (π : Fin n) (f : Fin n → ZMod q) :
    (Finset.univ.filter fun s : Fin n → ZMod q => ∀ i ≠ π, s i = f i).card = q := by
  have hinj : Function.Injective (fun y : ZMod q => Function.update f π y) := fun _ _ heq => by
    simpa [Function.update_self] using congrFun heq π
  have heq : (Finset.univ.filter fun s : Fin n → ZMod q => ∀ i ≠ π, s i = f i) =
      Finset.univ.image (fun y : ZMod q => Function.update f π y) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hs => ⟨s π, funext fun i => by by_cases hi : i = π <;> simp [hi, hs]⟩,
      fun ⟨_, hs⟩ i hi => by
        rw [← hs]
        simp [hi]⟩
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]

omit [DecidableEq M] in
private theorem real_weight_eq (g h : G) (a : Salt) (hp : G → G) (tx : RingCTTx G M q n k)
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
  have hqinv : (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞) = 1 := q_inv_mul_cancel
  rw [tsum_eq_single hc (fun hc' hne => by
    have hneq : ∀ uK uB sK sB,
        (σ, hc) ≠ (mlsagSign g h (fun p => hp p.2) (fun p => hc' p.2) a tx π x z uK uB sK sB,
          hc') := fun _ _ _ _ heq => hne (Prod.mk.inj heq).2.symm
    simp only [hneq, ↓reduceIte, tsum_zero, mul_zero]), mul_comm (comp hc)]
  congr 1
  simp only [tsum_fintype, Prod.mk.injEq, and_true, eq_comm (a := σ),
    mlsagSign_eq_iff g h a hp tx π x z hpk hbal hc σ hsalt hI c hc0 hstep]
  rw [Finset.sum_eq_single (σ.sKey π + c π * x) (fun _ _ he => by simp [he]) (by simp),
    Finset.sum_eq_single (σ.sBal π + c π * z) (fun _ _ he => by simp [he]) (by simp)]
  have hinner (sK : Fin n → ZMod q) :
      (∑ sB : Fin n → ZMod q,
        if (∀ i ≠ π, sK i = σ.sKey i) ∧ (∀ i ≠ π, sB i = σ.sBal i) then (q : ℝ≥0∞)⁻¹ ^ n
        else 0) =
      if (∀ i ≠ π, sK i = σ.sKey i) then (q : ℝ≥0∞)⁻¹ ^ n * q else 0 := by
    by_cases hs : ∀ i ≠ π, sK i = σ.sKey i
    · rw [ite_eq_left hs]
      have hflt : (∑ sB : Fin n → ZMod q,
          if (∀ i ≠ π, sK i = σ.sKey i) ∧ (∀ i ≠ π, sB i = σ.sBal i) then (q : ℝ≥0∞)⁻¹ ^ n
          else 0) =
          ∑ sB : Fin n → ZMod q,
            if (∀ i ≠ π, sB i = σ.sBal i) then (q : ℝ≥0∞)⁻¹ ^ n else 0 :=
        Finset.sum_congr rfl fun sB _ => by
          exact if_congr (and_iff_right hs) rfl rfl
      rw [hflt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, card_fix_coord, mul_comm (q : ℝ≥0∞)]
    · rw [ite_eq_right hs]
      exact Finset.sum_eq_zero fun sB _ => by simp [hs]
  simp only [true_and]
  rw [← Finset.mul_sum, Finset.sum_congr rfl fun sK _ => hinner sK, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, card_fix_coord]
  calc (q : ℝ≥0∞)⁻¹ ^ (2 * n)
      = ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)) * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)) *
          (q : ℝ≥0∞)⁻¹ ^ (2 * n) := by rw [hqinv, one_mul, one_mul]
    _ = _ := by
        rw [show 2 * n = n + n by omega, pow_add]
        ring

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
          exact hcne (simCtx_chain_unique g h hp tx I (congrArg RingCTSig.c0 hsig) hc0
            (fun i => by
              have h1 := (congrFun (Prod.mk.inj heq).2
                (simCtx g h hp tx I c' σ.sKey σ.sBal i)).symm
              rwa [programRing_apply_of_injective hi'] at h1)
            hstep))))),
    tsum_eq_single σ.sKey (fun sK' hne => by
      simp [Prod.mk.injEq, show (⟨a, I, c 0, sK', _⟩ : RingCTSig Salt G q n) ≠ σ from
        fun hs => hne (congrArg RingCTSig.sKey hs)]),
    tsum_eq_single σ.sBal (fun sB' hne => by
      simp [Prod.mk.injEq, show (⟨a, I, c 0, σ.sKey, sB'⟩ : RingCTSig Salt G q n) ≠ σ from
        fun hs => hne (congrArg RingCTSig.sBal hs)])]
  have hsig_eq : (⟨a, I, c 0, σ.sKey, σ.sBal⟩ : RingCTSig Salt G q n) = σ := by
    cases σ
    simp_all
  simp only [hsig_eq, show simGoodTuple g h hp tx I Q c σ.sKey σ.sBal from ⟨hunc, hinj⟩,
    true_and, Prod.mk.injEq, ← mul_assoc, ← pow_add]
  congr 2
  omega

private theorem sum_q_inv_pow_const {q n : ℕ} [Fact q.Prime] (x : ℝ) :
    (∑ _c : Fin n → ZMod q, ((q : ℝ≥0∞)⁻¹ ^ n).toReal *
      ∑ _s : Fin n → ZMod q, ((q : ℝ≥0∞)⁻¹ ^ n).toReal * x) = x := by
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, nsmul_eq_mul, Nat.cast_pow, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hqr, one_pow, one_mul,
    ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hqr, one_pow, one_mul]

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
  have hpow : (q : ℝ≥0∞) ^ n * (q : ℝ≥0∞)⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_comm, q_inv_mul_cancel, one_pow]
  let badSum : ℝ≥0∞ := ∑ c : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
    ∑ sB : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
      (PMF.uniformOfFintype (Fin n → ZMod q)).toOuterMeasure
        {sK | ¬ simGoodTuple g h hp tx I Q c sK sB}
  have htot : sumGood + badSum = 1 := by
    dsimp only [sumGood, badSum]
    rw [← Finset.sum_add_distrib]
    trans (∑ _c : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
      ∑ _sB : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n * 1)
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [← mul_add, show (∑ sK : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
          ∑ sB : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
            if simGoodTuple g h hp tx I Q c sK sB then (1 : ℝ≥0∞) else 0) =
          ∑ sB : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
            ∑ sK : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
              if simGoodTuple g h hp tx I Q c sK sB then (1 : ℝ≥0∞) else 0 by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm, ← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun sB _ => ?_)
      rw [← mul_add, PMF.toOuterMeasure_apply, tsum_fintype, ← Finset.sum_add_distrib]
      have hpt (sK : Fin n → ZMod q) :
          (q : ℝ≥0∞)⁻¹ ^ n * (if simGoodTuple g h hp tx I Q c sK sB then 1 else 0) +
            Set.indicator {sK | ¬simGoodTuple g h hp tx I Q c sK sB}
              (fun s => (PMF.uniformOfFintype (Fin n → ZMod q)) s) sK = (q : ℝ≥0∞)⁻¹ ^ n := by
        rw [Set.indicator_apply, PMF.uniformOfFintype_apply]
        by_cases hgt : simGoodTuple g h hp tx I Q c sK sB <;>
          simp [hgt, ZMod.card, ENNReal.inv_pow]
      exact congrArg _ ((Finset.sum_congr rfl fun sK _ => hpt sK).trans
        (by simp [Finset.sum_const, ZMod.card, nsmul_eq_mul, hpow]))
    · simp [Finset.sum_const, ZMod.card, nsmul_eq_mul, hpow]
  have hqf : (q : ℝ≥0∞)⁻¹ ^ n ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero))
  have htf (c : Fin n → ZMod q) :
      (q : ℝ≥0∞)⁻¹ ^ n * ∑ sB : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
        (PMF.uniformOfFintype (Fin n → ZMod q)).toOuterMeasure
          {sK | ¬ simGoodTuple g h hp tx I Q c sK sB} ≠ ⊤ :=
    ENNReal.mul_ne_top hqf (ENNReal.sum_ne_top.mpr fun _ _ =>
      ENNReal.mul_ne_top hqf (Probability.PMF.toOuterMeasure_ne_top _ _))
  rw [← htot, ENNReal.add_sub_cancel_left
    (ne_top_of_le_ne_top ENNReal.one_ne_top (htot ▸ le_self_add)),
    ENNReal.toReal_sum (fun c _ => htf c)]
  have hrow (c : Fin n → ZMod q) :
      ((q : ℝ≥0∞)⁻¹ ^ n * ∑ sB : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
        (PMF.uniformOfFintype (Fin n → ZMod q)).toOuterMeasure
          {sK | ¬ simGoodTuple g h hp tx I Q c sK sB}).toReal ≤
      ((q : ℝ≥0∞)⁻¹ ^ n).toReal * ∑ _sB : Fin n → ZMod q, ((q : ℝ≥0∞)⁻¹ ^ n).toReal *
        (((n * Q.card + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ)) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun _ _ =>
      ENNReal.mul_ne_top hqf (Probability.PMF.toOuterMeasure_ne_top _ _)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sB _ => ?_) ENNReal.toReal_nonneg
    rw [ENNReal.toReal_mul]
    exact mul_le_mul_of_nonneg_left
      (prob_sim_bad_le hCard g h hg hp tx I Q c sB) ENNReal.toReal_nonneg
  refine (Finset.sum_le_sum fun c _ => hrow c).trans_eq (sum_q_inv_pow_const _)

private theorem tsum_swap_fintype_mul {β γ : Type} [Fintype β] (w : ℝ≥0∞)
    (f : β → γ → ℝ≥0∞) (g : β → ℝ≥0∞) (h : ∀ b, (∑' y, f b y) = g b) :
    (∑' y : γ, ∑' b : β, w * f b y) = ∑ b : β, w * g b := by
  rw [tsum_comm, tsum_fintype]
  exact Finset.sum_congr rfl fun b _ => by rw [ENNReal.tsum_mul_left, h b]

private theorem tsum_simGood_mass_eq (g h : G) (a : Salt) (hp : G → G)
    (tx : RingCTTx G M q n k) (I : G) (Q : Finset (RingCTChalInput G M q n k))
    (comp : PMF (RingCTChalInput G M q n k → ZMod q)) :
    (∑' y : RingCTSig Salt G q n × (RingCTChalInput G M q n k → ZMod q),
      ∑' hc0, comp hc0 * ∑' c, (q : ℝ≥0∞)⁻¹ ^ n * ∑' sK, (q : ℝ≥0∞)⁻¹ ^ n *
        ∑' sB, (q : ℝ≥0∞)⁻¹ ^ n *
          (open scoped Classical in
            if simGoodTuple g h hp tx I Q c sK sB ∧
              (⟨a, I, c 0, sK, sB⟩, programRing (simCtx g h hp tx I c sK sB) c hc0) = y
            then (1 : ℝ≥0∞) else 0)) =
      ∑ c : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n * ∑ sK : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
        ∑ sB : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
          (open scoped Classical in if simGoodTuple g h hp tx I Q c sK sB then 1 else 0) := by
  classical
  rw [tsum_comm]
  have hrow (hc0 : RingCTChalInput G M q n k → ZMod q) :
      (∑' y, comp hc0 * ∑' c, (q : ℝ≥0∞)⁻¹ ^ n * ∑' sK, (q : ℝ≥0∞)⁻¹ ^ n *
        ∑' sB, (q : ℝ≥0∞)⁻¹ ^ n *
          if simGoodTuple g h hp tx I Q c sK sB ∧
            ((⟨a, I, c 0, sK, sB⟩ : RingCTSig Salt G q n),
              programRing (simCtx g h hp tx I c sK sB) c hc0) = y then 1 else 0) =
      comp hc0 * ∑ c : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n * ∑ sK : Fin n → ZMod q,
        (q : ℝ≥0∞)⁻¹ ^ n * ∑ sB : Fin n → ZMod q, (q : ℝ≥0∞)⁻¹ ^ n *
          if simGoodTuple g h hp tx I Q c sK sB then 1 else 0 := by
    rw [ENNReal.tsum_mul_left]
    exact congrArg (comp hc0 * ·) (tsum_swap_fintype_mul ((q : ℝ≥0∞)⁻¹ ^ n) _ _ fun c =>
      tsum_swap_fintype_mul ((q : ℝ≥0∞)⁻¹ ^ n) _ _ fun sK =>
        tsum_swap_fintype_mul ((q : ℝ≥0∞)⁻¹ ^ n) _ _ fun sB => by
          rw [tsum_eq_single ((⟨a, I, c 0, sK, sB⟩ : RingCTSig Salt G q n),
            programRing (simCtx g h hp tx I c sK sB) c hc0)
            (fun _ hne => by simp [Ne.symm hne])]
          simp)
  rw [tsum_congr hrow, ENNReal.tsum_mul_right, comp.tsum_coe, one_mul]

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
  classical
  intro I comp pReal pSim
  let Good (y : RingCTSig Salt G q n × (RingCTChalInput G M q n k → ZMod q)) : Prop :=
    y.1.salt = a ∧ y.1.keyImage = I ∧
      ∃ c : Fin n → ZMod q, c 0 = y.1.c0 ∧
        (∀ i : Fin n, y.2 (simCtx g h hp tx I c y.1.sKey y.1.sBal i) = c (i + 1)) ∧
        simGoodTuple g h hp tx I Q c y.1.sKey y.1.sBal
  let w (y : RingCTSig Salt G q n × (RingCTChalInput G M q n k → ZMod q)) : ℝ≥0∞ :=
    if Good y then (q : ℝ≥0∞)⁻¹ ^ (2 * n) * comp y.2 else 0
  let pGood (y : RingCTSig Salt G q n × (RingCTChalInput G M q n k → ZMod q)) : ℝ≥0∞ :=
    ∑' hc0, comp hc0 * ∑' c, (q : ℝ≥0∞)⁻¹ ^ n * ∑' sK, (q : ℝ≥0∞)⁻¹ ^ n * ∑' sB, (q : ℝ≥0∞)⁻¹ ^ n *
      if simGoodTuple g h hp tx I Q c sK sB ∧
        (⟨a, I, c 0, sK, sB⟩, programRing (simCtx g h hp tx I c sK sB) c hc0) = y then 1 else 0
  have hw_real : ∀ y, w y ≤ pReal y := fun ⟨σ, hc⟩ => by
    by_cases hy : Good (σ, hc)
    · have ⟨hsalt, hI, c, hc0, hstep, _⟩ := hy
      simp only [w, ite_eq_left hy, pReal, PMF.bind_apply, PMF.map_apply,
        PMF.uniformOfFintype_apply, ZMod.card, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow, ENNReal.inv_pow]
      exact (real_weight_eq g h a hp tx π x z hpk hbal comp σ hc hsalt hI c hc0 hstep).le
    · simp [w, hy]
  have hpGood_eq_w : ∀ y, pGood y = w y := fun ⟨σ, hc⟩ => by
    by_cases hy : Good (σ, hc)
    · have ⟨hsalt, hI, c, hc0, hstep, hunc, hinj⟩ := hy
      simp only [pGood, w, ite_eq_left hy]
      simp_rw [sim_good_term_eq g h a hp tx I Q σ hc hsalt hI c hc0 hstep hunc hinj,
        mul_left_comm (comp _)]
      rw [ENNReal.tsum_mul_left, sum_complete_programRing cache Q hQ _ c hc hstep hunc hinj,
        show 3 * n = 2 * n + n by omega, pow_add, mul_assoc, ← mul_assoc ((q : ℝ≥0∞)⁻¹ ^ n),
        ← mul_pow, q_inv_mul_cancel, one_pow, one_mul]
    · simp only [pGood, w, ite_eq_right hy]
      refine tsum_eq_zero_iff.mpr fun hc0 => mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun c' =>
        mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun sK' => mul_eq_zero_of_right _
          (tsum_eq_zero_iff.mpr fun sB' => mul_eq_zero_of_right _
            (ite_eq_right fun ⟨⟨hunc', hinj'⟩, heq⟩ => hy ?_))))
      obtain ⟨hsig, hpr⟩ := Prod.mk.inj heq
      have hsK : sK' = σ.sKey := congrArg RingCTSig.sKey hsig
      have hsB : sB' = σ.sBal := congrArg RingCTSig.sBal hsig
      subst hsK hsB
      exact ⟨(congrArg RingCTSig.salt hsig).symm, (congrArg RingCTSig.keyImage hsig).symm, c',
        congrArg RingCTSig.c0 hsig,
        fun i => hpr ▸ programRing_apply_of_injective hinj' c' hc0 i, hunc', hinj'⟩
  have hw_sim : ∀ y, w y ≤ pSim y := fun y => by
    rw [← hpGood_eq_w]
    simp only [pGood, pSim, PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, ENNReal.inv_pow]
    refine tsum_le_tsum fun hc0 => mul_le_mul_of_nonneg_left (tsum_le_tsum fun c' =>
      mul_le_mul_of_nonneg_left (tsum_le_tsum fun sK' => mul_le_mul_of_nonneg_left
        (tsum_le_tsum fun sB' => by split_ifs <;> simp_all) zero_le) zero_le) zero_le
  refine advantage_le_of_sub_pmf pReal pSim w stage2 hw_real hw_sim ?_
  rw [show ∑' y, w y = _ from (tsum_congr fun y => (hpGood_eq_w y).symm).trans
    (tsum_simGood_mass_eq g h a hp tx I Q comp)]
  exact sum_simGood_compl_le hCard g h hg hp tx I Q

end AnonSimMain

end Cslib.Crypto.AIROM.SaltedRingCT.Internal
