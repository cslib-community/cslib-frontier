/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.AnonDefs
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.AnonSimCore
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.StatisticalDistance.CloseTo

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
    (q : ℝ≥0∞)⁻¹ ^ (2 * n) * comp hc ≤
      ∑' hc', comp hc' * ∑' uK, (q : ℝ≥0∞)⁻¹ * ∑' uB, (q : ℝ≥0∞)⁻¹ * ∑' sK, (q : ℝ≥0∞)⁻¹ ^ n *
        ∑' sB, (open scoped Classical in
          if (σ, hc) = (mlsagSign g h (fun p => hp p.2) (fun p => hc' p.2) a tx π x z uK uB sK sB,
            hc') then (q : ℝ≥0∞)⁻¹ ^ n else 0) := by
  classical
  let uK₀ := σ.sKey π + c π * x
  let uB₀ := σ.sBal π + c π * z
  let term hc' uK uB sK sB : ℝ≥0∞ :=
    if (σ, hc) = (mlsagSign g h (fun p => hp p.2) (fun p => hc' p.2) a tx π x z uK uB sK sB, hc')
    then (q : ℝ≥0∞)⁻¹ ^ n else 0
  have hinj (f : Fin n → ZMod q) : Function.Injective (Function.update f π) :=
    fun _ _ h => by simpa using congrFun h π
  have hsum : (∑' _ : ZMod q, (q : ℝ≥0∞)⁻¹ ^ n * ∑' _ : ZMod q, (q : ℝ≥0∞)⁻¹ ^ n) ≤
      ∑' sK, (q : ℝ≥0∞)⁻¹ ^ n * ∑' sB, term hc uK₀ uB₀ sK sB :=
    (tsum_le_tsum fun rK => mul_le_mul_of_nonneg_left ((tsum_le_tsum fun rB => by
        have hm := (mlsagSign_eq_iff g h a hp tx π x z hpk hbal hc σ hsalt hI c hc0
          hstep _ _ _ _).mpr ⟨rfl, rfl, fun i hi => Function.update_of_ne hi rK σ.sKey,
            fun i hi => Function.update_of_ne hi rB σ.sBal⟩
        exact le_of_eq (Eq.symm (show term hc uK₀ uB₀ (Function.update σ.sKey π rK)
          (Function.update σ.sBal π rB) = (q : ℝ≥0∞)⁻¹ ^ n by
          dsimp only [term]
          rw [hm]
          simp only [↓reduceIte]))).trans
      (tsum_comp_le_tsum_of_injective (hinj σ.sBal) _)) zero_le).trans
      (tsum_comp_le_tsum_of_injective (hinj σ.sKey)
        fun sK => (q : ℝ≥0∞)⁻¹ ^ n * ∑' sB, term hc uK₀ uB₀ sK sB)
  have heq : (q : ℝ≥0∞)⁻¹ ^ (2 * n) * comp hc = comp hc * ((q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞)⁻¹ *
      ∑' _ : ZMod q, (q : ℝ≥0∞)⁻¹ ^ n * ∑' _ : ZMod q, (q : ℝ≥0∞)⁻¹ ^ n)) := by
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [show 2 * n = n + n by omega, pow_add, mul_comm _ (comp hc)]
    exact congrArg (comp hc * ·) (by
      have hq : (q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞)⁻¹ * (q * ((q : ℝ≥0∞)⁻¹ ^ n * (q * (q : ℝ≥0∞)⁻¹ ^ n)))) =
          ((q : ℝ≥0∞)⁻¹ * q) * ((q : ℝ≥0∞)⁻¹ * q) * ((q : ℝ≥0∞)⁻¹ ^ n * (q : ℝ≥0∞)⁻¹ ^ n) := by
        ring
      rw [hq, q_inv_mul_cancel, one_mul, one_mul])
  rw [heq]
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum zero_le) zero_le) zero_le)
    (le_trans (mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left
      (le_tsum (fun uB => (q : ℝ≥0∞)⁻¹ * ∑' sK, (q : ℝ≥0∞)⁻¹ ^ n * ∑' sB, term hc uK₀ uB sK sB)
        uB₀) zero_le)
      (le_tsum (fun uK => (q : ℝ≥0∞)⁻¹ * ∑' uB, (q : ℝ≥0∞)⁻¹ * ∑' sK, (q : ℝ≥0∞)⁻¹ ^ n *
        ∑' sB, term hc uK uB sK sB) uK₀)) zero_le)
      (le_tsum (fun hc' => comp hc' * ∑' uK, (q : ℝ≥0∞)⁻¹ * ∑' uB, (q : ℝ≥0∞)⁻¹ *
        ∑' sK, (q : ℝ≥0∞)⁻¹ ^ n * ∑' sB, term hc' uK uB sK sB) hc))

private theorem sim_good_term_le (g h : G) (a : Salt) (hp : G → G) (tx : RingCTTx G M q n k)
    (I : G) (Q : Finset (RingCTChalInput G M q n k)) (σ : RingCTSig Salt G q n)
    (hc : RingCTChalInput G M q n k → ZMod q) (c : Fin n → ZMod q) (hc0 : c 0 = σ.c0)
    (hstep : ∀ i : Fin n, hc (simCtx g h hp tx I c σ.sKey σ.sBal i) = c (i + 1))
    (hcBase : RingCTChalInput G M q n k → ZMod q) :
    (∑' c', (q : ℝ≥0∞)⁻¹ ^ n * ∑' sK', (q : ℝ≥0∞)⁻¹ ^ n * ∑' sB',
      (open scoped Classical in
        if simGoodTuple g h hp tx I Q c' sK' sB' ∧
          (⟨a, I, c' 0, sK', sB'⟩, programRing (simCtx g h hp tx I c' sK' sB') c' hcBase) =
          (σ, hc) then (q : ℝ≥0∞)⁻¹ ^ n else 0)) ≤
      (q : ℝ≥0∞)⁻¹ ^ (3 * n) *
        (if programRing (simCtx g h hp tx I c σ.sKey σ.sBal) c hcBase = hc then 1 else 0) := by
  classical
  rw [tsum_eq_single c (fun c' hcne => by
      simp only [tsum_eq_zero_iff, mul_eq_zero]
      refine Or.inr fun sK' => Or.inr fun sB' => ite_eq_right fun ⟨⟨_, hi'⟩, heq⟩ => ?_
      obtain ⟨hsig, hpr⟩ := Prod.mk.inj heq
      cases congrArg RingCTSig.sKey hsig
      cases congrArg RingCTSig.sBal hsig
      exact hcne (simCtx_chain_unique g h hp tx I (congrArg RingCTSig.c0 hsig) hc0
        (fun i => by simpa [programRing_apply_of_injective hi'] using
          (congrFun hpr (simCtx g h hp tx I c' σ.sKey σ.sBal i)).symm) hstep)),
    tsum_eq_single σ.sKey (fun sK' hne => by
      simp [Prod.mk.injEq, show (⟨a, I, c 0, sK', _⟩ : RingCTSig Salt G q n) ≠ σ from
        fun hs => hne (congrArg RingCTSig.sKey hs)]),
    tsum_eq_single σ.sBal (fun sB' hne => by
      simp [Prod.mk.injEq, show (⟨a, I, c 0, σ.sKey, sB'⟩ : RingCTSig Salt G q n) ≠ σ from
        fun hs => hne (congrArg RingCTSig.sBal hs)]),
    show 3 * n = n + n + n by omega, pow_add, pow_add, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by
      by_cases hpr : programRing (simCtx g h hp tx I c σ.sKey σ.sBal) c hcBase = hc
      · simp only [hpr, ↓reduceIte, mul_one]
        split_ifs <;> simp
      · simp [hpr]) zero_le) zero_le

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
  let τ := (RingCTChalInput G M q n k → ZMod q) × (Fin n → ZMod q) ×
    (Fin n → ZMod q) × (Fin n → ZMod q)
  let out (t : τ) := ((⟨a, I, t.2.1 0, t.2.2.1, t.2.2.2⟩ : RingCTSig Salt G q n),
    programRing (simCtx g h hp tx I t.2.1 t.2.2.1 t.2.2.2) t.2.1 t.1)
  let bad (t : τ) : Bool := decide (¬ simGoodTuple g h hp tx I Q t.2.1 t.2.2.1 t.2.2.2)
  let ν : PMF τ := comp.bind fun hc0 => (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun c =>
    (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun sK =>
    (PMF.uniformOfFintype (Fin n → ZMod q)).map fun sB => (hc0, c, sK, sB)
  have hgood (y) : (ν.map fun t => decide (bad t = false ∧ out t = y)) true ≤ pReal y := by
    rcases y with ⟨σ, hc⟩
    by_cases hy : ∃ t, bad t = false ∧ out t = (σ, hc)
    · obtain ⟨⟨hc0, c, sK, sB⟩, hgb, heq⟩ := hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq.symm
      obtain ⟨hunc, hinj⟩ := not_not.mp (of_decide_eq_false hgb)
      have hstep i := programRing_apply_of_injective hinj c hc0 i
      simp only [ν, out, bad, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_apply,
        PMF.map_apply, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        Nat.cast_pow, ENNReal.inv_pow, eq_comm (a := true), decide_eq_true_eq,
        decide_eq_false_iff_not, not_not]
      refine (tsum_le_tsum fun hcBase => mul_le_mul_of_nonneg_left
        (sim_good_term_le g h a hp tx I Q _ _ c rfl hstep hcBase) zero_le).trans ?_
      rw [(tsum_congr fun hcBase => mul_left_comm (comp hcBase) ((q : ℝ≥0∞)⁻¹ ^ (3 * n)) _).trans
          ENNReal.tsum_mul_left, sum_complete_programRing cache Q hQ _ c _ hstep hunc hinj,
        show 3 * n = 2 * n + n by omega, pow_add, mul_assoc, ← mul_assoc ((q : ℝ≥0∞)⁻¹ ^ n),
        ← mul_pow, q_inv_mul_cancel, one_pow, one_mul]
      simpa only [pReal, PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, ZMod.card,
        Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow] using
        real_weight_le g h a hp tx π x z hpk hbal comp _ _ rfl rfl c rfl hstep
    · rw [PMF.map_apply]
      refine le_trans (le_of_eq (tsum_eq_zero_iff.mpr fun t =>
        ite_eq_right fun ht => hy ⟨t, of_decide_eq_true (Eq.symm ht)⟩)) zero_le
  have hbad : (ν.map bad) true ≤
      ENNReal.ofReal (((n * Q.card + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ)) := by
    simp only [ν, bad, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine Probability.PMF.bind_apply_le_on_support _ fun _ _ =>
      Probability.PMF.bind_apply_le_on_support _ fun c _ => ?_
    simp_rw [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_apply_le_on_support _ fun sB _ => ?_
    dsimp only [Function.comp_def]
    rw [show ((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun sK =>
        PMF.pure (decide (¬ simGoodTuple g h hp tx I Q c sK sB))) true =
        (PMF.uniformOfFintype (Fin n → ZMod q)).toOuterMeasure
          {sK | ¬ simGoodTuple g h hp tx I Q c sK sB} by
      simp [PMF.bind_apply, PMF.pure_apply, Set.indicator_apply],
      ← ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (prob_sim_bad_le hCard g h hg hp tx I Q c sB)
  have hclose : CloseTo pSim pReal
      (ENNReal.ofReal (((n * Q.card + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ))) :=
    closeTo_iff_tsum_tsub_le.mpr <| le_trans ((tsum_le_tsum fun y => tsub_le_iff_left.mpr <|
      (show pSim y = (ν.map fun t => decide (bad t = false ∧ out t = y)) true +
          ∑' t, ν t * if bad t = true ∧ out t = y then 1 else 0 by
        rw [show pSim = ν.map out by
            simp [pSim, ν, out, PMF.map_bind, PMF.map_comp, Function.comp_def],
          PMF.map_apply, PMF.map_apply, ← tsum_add]
        exact tsum_congr fun t => by
          cases bad t <;> by_cases ho : y = out t <;> simp [ho, eq_comm]).le.trans
        (add_le_add (hgood y) le_rfl)).trans_eq <| by
      rw [tsum_comm, PMF.map_apply]
      refine tsum_congr fun t => ?_
      rw [ENNReal.tsum_mul_left, tsum_eq_single (out t) (fun _ hne => by simp [Ne.symm hne])]
      cases bad t <;> simp) hbad
  have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (Game.coe_advantage_bind_le_of_closeTo hclose.symm stage2)
  rw [ENNReal.toReal_ofReal (by positivity)] at htoR
  exact_mod_cast htoR

end AnonSimMain

end Cslib.Crypto.AIROM.SaltedRingCT.Internal
