/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.AnonDefs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith

/-!
# Core Lemmas for Zero-Knowledge Cyclic Programming in Salted RingCT

Helper lemmas for `AnonSim.lean`: sub-PMF advantage bounding, bad-event union bounds on simulated
MLSAG challenge contexts (`prob_sim_bad_le`), `programRing` lookup rules, cyclic chain uniqueness
(`simCtx_chain_unique`), signing characterization (`mlsagSign_eq_iff`), and the completion sum
identity (`sum_complete_programRing`).
-/

namespace Cslib.Crypto.AIROM.SaltedRingCT.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section AnonSimCoreHelpers

variable {q n k : ℕ} {Salt G M : Type}

/-- Bound the distinguishing advantage of `p.bind f` vs `r.bind f` by `1 - ∑' x, w x` for any
common lower bound `w ≤ p, r`. -/
public theorem advantage_le_of_sub_pmf {α : Type} (p r : PMF α) (w : α → ℝ≥0∞)
    (f : α → PMF Bool) {δ : ℝ} (hw_p : ∀ x, w x ≤ p x) (hw_r : ∀ x, w x ≤ r x)
    (hbad : (1 - ∑' x, w x).toReal ≤ δ) :
    (Game.advantage (p.bind f) (r.bind f) : ℝ) ≤ δ := by
  have hw_le_one : ∑' x, w x ≤ 1 := (tsum_le_tsum hw_r).trans_eq r.tsum_coe
  have hw_sum : (∑' x, w x) + (1 - ∑' x, w x) = 1 := add_tsub_cancel_of_le hw_le_one
  have hmass_ge (b : Bool) (μ : PMF α) (hμ : ∀ x, w x ≤ μ x) :
      (∑' x, w x * f x b) ≤ (μ.bind f) b := by
    rw [PMF.bind_apply]
    exact tsum_le_tsum fun x => mul_le_mul_of_nonneg_right (hμ x) zero_le
  have hsum_wf : (∑' x, w x * f x true) + (∑' x, w x * f x false) = ∑' x, w x := by
    rw [← tsum_add]
    exact tsum_congr fun x => by
      rw [← mul_add, show f x true + f x false = 1 by simpa [tsum_bool] using (f x).tsum_coe,
        mul_one]
  have hpt (μ ν : PMF α) (hμ : ∀ x, w x ≤ μ x) (hν : ∀ x, w x ≤ ν x) :
      ((μ.bind f) true).toReal - ((ν.bind f) true).toReal ≤ δ := by
    have h1 : (μ.bind f) true + (μ.bind f) false = 1 := by
      simpa [tsum_bool] using (μ.bind f).tsum_coe
    have hwf_ne : (∑' x, w x * f x false) ≠ ⊤ :=
      ne_top_of_le_ne_top (PMF.apply_ne_top (μ.bind f) false) (hmass_ge false μ hμ)
    have htot : (μ.bind f) true + ∑' x, w x * f x false ≤
        ((∑' x, w x * f x true) + (1 - ∑' x, w x)) + ∑' x, w x * f x false := by
      calc (μ.bind f) true + ∑' x, w x * f x false
          ≤ (μ.bind f) true + (μ.bind f) false := add_le_add le_rfl (hmass_ge false μ hμ)
        _ = 1 := h1
        _ = (∑' x, w x) + (1 - ∑' x, w x) := hw_sum.symm
        _ = _ := by rw [← hsum_wf, add_right_comm]
    have hdiff : (μ.bind f) true ≤ (ν.bind f) true + (1 - ∑' x, w x) :=
      (ENNReal.le_of_add_le_add_right hwf_ne htot).trans (add_le_add (hmass_ge true ν hν) le_rfl)
    have hr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.sub_ne_top ENNReal.one_ne_top⟩) hdiff
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.sub_ne_top ENNReal.one_ne_top)] at hr
    linarith
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, abs_le]
  exact ⟨by linarith [hpt r p hw_r hw_p], hpt p r hw_p hw_r⟩

private theorem card_lt_pairs (m : ℕ) :
    (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2).card = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    let e1 : Fin m × Fin m ↪ Fin (m + 1) × Fin (m + 1) :=
      ⟨fun p => (p.1.castSucc, p.2.castSucc), fun ⟨_, _⟩ ⟨_, _⟩ h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.castSucc_inj.mp h.1) (Fin.castSucc_inj.mp h.2)⟩
    let e2 : Fin m ↪ Fin (m + 1) × Fin (m + 1) :=
      ⟨fun i => (i.castSucc, Fin.last m), fun _ _ h => Fin.castSucc_inj.mp (Prod.mk.inj h).1⟩
    let s1 := (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2).map e1
    let s2 := (Finset.univ : Finset (Fin m)).map e2
    have hsplit :
        (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2) = s1 ∪ s2 := by
      ext ⟨a, b⟩
      refine Fin.lastCases ?_ (fun b' => ?_) b
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, s1, s2, e1, e2]
        constructor
        · intro h
          exact Or.inr ⟨⟨a.val, Fin.val_lt_last (ne_of_lt h)⟩, rfl⟩
        · rintro (⟨⟨_, _⟩, _, heq⟩ | ⟨i, heq⟩)
          · exact absurd (Prod.mk.inj heq).2 (Fin.castSucc_ne_last _)
          · rw [← (Prod.mk.inj heq).1]; exact Fin.castSucc_lt_last i
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, s1, s2, e1, e2]
        constructor
        · intro h
          have hlt : a.val < b'.val := h
          exact Or.inl ⟨(⟨a.val, lt_trans hlt b'.isLt⟩, b'), hlt, rfl⟩
        · rintro (⟨⟨_, _⟩, hp, heq⟩ | ⟨_, heq⟩)
          · have ⟨ha, hb⟩ := Prod.mk.inj heq
            rw [← ha, ← Fin.castSucc_inj.mp hb]; exact Fin.castSucc_lt_castSucc_iff.mpr hp
          · exact absurd (Prod.mk.inj heq).2.symm (Fin.castSucc_ne_last _)
    have hdisj : Disjoint s1 s2 := Finset.disjoint_left.mpr fun _ h1 h2 => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2
      exact Fin.castSucc_ne_last _ (Prod.mk.inj h).2.symm
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, ih,
      Finset.card_univ, Fintype.card_fin, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

section AnonSimBad

variable [Fact q.Prime] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [NeZero n]

omit [NeZero n] in
private theorem prob_sim_hit_single (hCard : Fintype.card G = q) (g h : G) (hg : g ≠ 0)
    (hp : G → G) (tx : RingCTTx G M q n k) (I : G) (Q : Finset (RingCTChalInput G M q n k))
    (c sB : Fin n → ZMod q) (i : Fin n) :
    (PMF.uniformOfFintype (Fin n → ZMod q)).toOuterMeasure
      {sK | simCtx g h hp tx I c sK sB i ∈ Q} ≤ (Q.card : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞) := by
  classical
  refine Probability.PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update i _ fun sK0 => ?_
  simp only [Probability.PMF.toOuterMeasure_uniformOfFintype, ZMod.card, ← hCard]
  let f (y : ZMod q) : RingCTChalInput G M q n k :=
    ⟨tx, I, y • g + c i • (tx.ring i).pk, y • hp (tx.ring i).pk + c i • I,
      sB i • h + c i • balanceDiff g tx i⟩
  have hinj : Function.Injective f := fun _ _ heq =>
    smul_injective_of_ne_zero hg (add_right_cancel (congrArg RingCTChalInput.lKey heq))
  have hcard : (Finset.univ.filter fun y : ZMod q =>
      simCtx g h hp tx I c (Function.update sK0 i y) sB i ∈ Q).card ≤ Q.card := by
    have heq : Finset.univ.filter (fun y =>
        simCtx g h hp tx I c (Function.update sK0 i y) sB i ∈ Q) =
        Finset.univ.filter fun y => f y ∈ Q := by ext y; simp [simCtx, f]
    rw [heq]
    calc (Finset.univ.filter fun y => f y ∈ Q).card
        = ((Finset.univ.filter fun y => f y ∈ Q).image f).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ Q.card := Finset.card_le_card fun _ hx => by
          obtain ⟨_, hy, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hy).2
  rw [ENNReal.div_eq_inv_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) zero_le

omit [NeZero n] in
private theorem prob_sim_coll_pair (hCard : Fintype.card G = q) (g h : G) (hg : g ≠ 0)
    (hp : G → G) (tx : RingCTTx G M q n k) (I : G)
    (c sB : Fin n → ZMod q) {i j : Fin n} (hne : i ≠ j) :
    (PMF.uniformOfFintype (Fin n → ZMod q)).toOuterMeasure
      {sK | simCtx g h hp tx I c sK sB i = simCtx g h hp tx I c sK sB j} ≤
      (1 : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞) := by
  classical
  refine Probability.PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update i _ fun sK0 => ?_
  simp only [Probability.PMF.toOuterMeasure_uniformOfFintype, ZMod.card, ← hCard]
  have hle1 : (Finset.univ.filter fun y : ZMod q =>
      simCtx g h hp tx I c (Function.update sK0 i y) sB i =
        simCtx g h hp tx I c (Function.update sK0 i y) sB j).card ≤ 1 :=
    Finset.card_le_one.mpr fun _ hy1 _ hy2 => by
      have hl1 := congrArg RingCTChalInput.lKey (Finset.mem_filter.mp hy1).2
      have hl2 := congrArg RingCTChalInput.lKey (Finset.mem_filter.mp hy2).2
      simp only [simCtx, Function.update_self, Function.update_of_ne hne.symm] at hl1 hl2
      exact smul_injective_of_ne_zero hg (add_right_cancel (hl1.trans hl2.symm))
  rw [one_div, mul_comm]
  calc (Fintype.card G : ℝ≥0∞)⁻¹ * (Finset.univ.filter _).card
      ≤ (Fintype.card G : ℝ≥0∞)⁻¹ * 1 := mul_le_mul_of_nonneg_left (by exact_mod_cast hle1) zero_le
    _ = (Fintype.card G : ℝ≥0∞)⁻¹ := mul_one _

omit [NeZero n] in
/-- Union bound on simulated MLSAG challenge contexts hitting `Q` or colliding internally. -/
public theorem prob_sim_bad_le (hCard : Fintype.card G = q) (g h : G) (hg : g ≠ 0)
    (hp : G → G) (tx : RingCTTx G M q n k) (I : G) (Q : Finset (RingCTChalInput G M q n k))
    (c sB : Fin n → ZMod q) :
    ((PMF.uniformOfFintype (Fin n → ZMod q)).toOuterMeasure
      {sK | ¬ ((∀ i : Fin n, simCtx g h hp tx I c sK sB i ∉ Q) ∧
        Function.Injective (simCtx g h hp tx I c sK sB))}).toReal ≤
      ((n * Q.card + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ) := by
  let μ := PMF.uniformOfFintype (Fin n → ZMod q)
  let pairs := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
  have hcov : {sK | ¬ ((∀ i : Fin n, simCtx g h hp tx I c sK sB i ∉ Q) ∧
      Function.Injective (simCtx g h hp tx I c sK sB))} ⊆
      (⋃ i : Fin n, {sK | simCtx g h hp tx I c sK sB i ∈ Q}) ∪
      (⋃ p ∈ pairs, {sK | simCtx g h hp tx I c sK sB p.1 = simCtx g h hp tx I c sK sB p.2}) := by
    intro sK hs
    simp only [Set.mem_ofPred_eq, not_and_or, not_forall, not_not] at hs
    rcases hs with ⟨i, hi⟩ | hni
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩)
    · rw [Function.Injective] at hni; push Not at hni
      obtain ⟨i, j, heq, hne⟩ := hni
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr (Set.mem_iUnion₂.mpr
          ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, heq⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
          heq.symm⟩)
  have hunion (s₁ s₂ : Set (Fin n → ZMod q)) :
      μ.toOuterMeasure (s₁ ∪ s₂) ≤ μ.toOuterMeasure s₁ + μ.toOuterMeasure s₂ := by
    simp only [PMF.toOuterMeasure_apply, ← tsum_add]
    exact tsum_le_tsum fun x => by
      by_cases h1 : x ∈ s₁ <;> by_cases h2 : x ∈ s₂ <;> simp [h1, h2]
  have hbd : μ.toOuterMeasure {sK | ¬ ((∀ i : Fin n, simCtx g h hp tx I c sK sB i ∉ Q) ∧
      Function.Injective (simCtx g h hp tx I c sK sB))} ≤
      ∑ i : Fin n, (Q.card : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞) +
      ∑ _p ∈ pairs, (1 : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞) := by
    calc _ ≤ μ.toOuterMeasure (⋃ i : Fin n, {sK | simCtx g h hp tx I c sK sB i ∈ Q}) +
              μ.toOuterMeasure (⋃ p ∈ pairs,
                {sK | simCtx g h hp tx I c sK sB p.1 = simCtx g h hp tx I c sK sB p.2}) :=
            (μ.toOuterMeasure.mono hcov).trans (hunion _ _)
      _ ≤ ∑ i : Fin n, μ.toOuterMeasure {sK | simCtx g h hp tx I c sK sB i ∈ Q} +
            ∑ p ∈ pairs, μ.toOuterMeasure
              {sK | simCtx g h hp tx I c sK sB p.1 = simCtx g h hp tx I c sK sB p.2} :=
            add_le_add (MeasureTheory.measure_iUnion_fintype_le _ _)
              (MeasureTheory.measure_biUnion_finset_le _ _)
      _ ≤ _ := add_le_add
            (Finset.sum_le_sum fun i _ => prob_sim_hit_single hCard g h hg hp tx I Q c sB i)
            (Finset.sum_le_sum fun p hp' =>
              prob_sim_coll_pair hCard g h hg hp tx I c sB (ne_of_lt (Finset.mem_filter.mp hp').2))
  have hft : ∀ x : ℝ≥0∞, x ≠ ⊤ → x / (Fintype.card G : ℝ≥0∞) ≠ ⊤ := fun x hx =>
    ENNReal.div_ne_top hx (Nat.cast_ne_zero.mpr (hCard ▸ (Fact.out : q.Prime).ne_zero))
  have h1t : (∑ _i : Fin n, (Q.card : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => hft _ (ENNReal.natCast_ne_top _)
  have h2t : (∑ _p ∈ pairs, (1 : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => hft _ ENNReal.one_ne_top
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1t, h2t⟩) hbd
  rw [ENNReal.toReal_add h1t h2t,
    ENNReal.toReal_sum (fun _ _ => hft _ (ENNReal.natCast_ne_top _)),
    ENNReal.toReal_sum (fun _ _ => hft _ ENNReal.one_ne_top)] at hr
  refine hr.trans_eq ?_
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show pairs.card = n.choose 2 from card_lt_pairs n]
  push_cast; ring

end AnonSimBad

/-- Evaluating `programRing` on an injective context table returns `c (i + 1)`. -/
public theorem programRing_apply_of_injective [DecidableEq G] [DecidableEq M] [NeZero n]
    {ctx : Fin n → RingCTChalInput G M q n k} (hinj : Function.Injective ctx)
    (c : Fin n → ZMod q) (hc : RingCTChalInput G M q n k → ZMod q) (i : Fin n) :
    programRing ctx c hc (ctx i) = c (i + 1) := by
  unfold programRing
  cases hf : (List.finRange n).find? (fun j => decide (ctx j = ctx i)) with
  | none =>
    exact absurd (by simp : decide (ctx i = ctx i) = true)
      (List.find?_eq_none.mp hf i (List.mem_finRange i))
  | some j =>
    rw [hinj (of_decide_eq_true
      (List.find?_some (p := fun j => decide (ctx j = ctx i)) hf))]

/-- Evaluating `programRing` off its programmed contexts falls through to `hc`. -/
public theorem programRing_apply_of_not_mem [DecidableEq G] [DecidableEq M] [NeZero n]
    {ctx : Fin n → RingCTChalInput G M q n k}
    (c : Fin n → ZMod q) (hc : RingCTChalInput G M q n k → ZMod q)
    {x : RingCTChalInput G M q n k} (hx : ∀ i, ctx i ≠ x) :
    programRing ctx c hc x = hc x := by
  unfold programRing
  cases hf : (List.finRange n).find? (fun j => decide (ctx j = x)) with
  | none => rfl
  | some j => exact absurd (of_decide_eq_true
      (List.find?_some (p := fun j => decide (ctx j = x)) hf)) (hx j)

section AnonSimChain

variable [Fact q.Prime] [AddCommGroup G] [Module (ZMod q) G] [NeZero n]

/-- Two cyclic challenge vectors agreeing at `0` and satisfying the same `simCtx` recurrence are
equal. -/
public theorem simCtx_chain_unique (g h : G) (hp : G → G) (tx : RingCTTx G M q n k) (I : G)
    {σ : RingCTSig Salt G q n} {hc : RingCTChalInput G M q n k → ZMod q}
    {c₁ c₂ : Fin n → ZMod q} (h0₁ : c₁ 0 = σ.c0) (h0₂ : c₂ 0 = σ.c0)
    (hs₁ : ∀ i : Fin n, hc (simCtx g h hp tx I c₁ σ.sKey σ.sBal i) = c₁ (i + 1))
    (hs₂ : ∀ i : Fin n, hc (simCtx g h hp tx I c₂ σ.sKey σ.sBal i) = c₂ (i + 1)) :
    c₁ = c₂ := by
  have hind : ∀ m : ℕ, (hm : m < n) → c₁ ⟨m, hm⟩ = c₂ ⟨m, hm⟩ := fun m => by
    induction m with
    | zero => intro _; exact h0₁.trans h0₂.symm
    | succ m ih =>
      intro hm
      have heq : (⟨m, by omega⟩ : Fin n) + 1 = ⟨m + 1, hm⟩ := Fin.ext (by
        rw [Fin.val_add, Fin.val_one']
        cases n with
        | zero => omega
        | succ n' =>
          cases n' with
          | zero => omega
          | succ n'' => rw [Nat.mod_eq_of_lt (by omega : 1 < n'' + 2), Nat.mod_eq_of_lt hm])
      have hih := ih (by omega)
      rw [← heq, ← hs₁ ⟨m, by omega⟩, ← hs₂ ⟨m, by omega⟩]
      simp only [simCtx, hih]
  funext ⟨m, hm⟩
  exact hind m hm

/-- Exact preimage characterization of `mlsagSign` given a consistent cyclic challenge vector. -/
public theorem mlsagSign_eq_iff (g h : G) (a : Salt) (hp : G → G) (tx : RingCTTx G M q n k)
    (π : Fin n) (x z : ZMod q) (hpk : (tx.ring π).pk = x • g)
    (hbal : balanceDiff g tx π = z • h) (hc : RingCTChalInput G M q n k → ZMod q)
    (σ : RingCTSig Salt G q n) (hsalt : σ.salt = a) (hI : σ.keyImage = x • hp (tx.ring π).pk)
    (c : Fin n → ZMod q) (hc0 : c 0 = σ.c0)
    (hstep : ∀ i : Fin n, hc (simCtx g h hp tx (x • hp (tx.ring π).pk) c σ.sKey σ.sBal i) =
      c (i + 1))
    (uK uB : ZMod q) (sK sB : Fin n → ZMod q) :
    mlsagSign g h (fun p => hp p.2) (fun p => hc p.2) a tx π x z uK uB sK sB = σ ↔
      uK = σ.sKey π + c π * x ∧ uB = σ.sBal π + c π * z ∧
        (∀ i ≠ π, sK i = σ.sKey i) ∧ (∀ i ≠ π, sB i = σ.sBal i) := by
  let I := x • hp (tx.ring π).pk
  have hwalk (hsK : ∀ i ≠ π, sK i = σ.sKey i) (hsB : ∀ i ≠ π, sB i = σ.sBal i)
      (hstart : hc ⟨tx, I, uK • g, uK • hp (tx.ring π).pk, uB • h⟩ = c (π + 1)) :
      ∀ m : ℕ, m < n →
        mlsagWalk g h (fun p => hp p.2) (fun p => hc p.2) a tx I sK sB (π + 1)
          (hc ⟨tx, I, uK • g, uK • hp (tx.ring π).pk, uB • h⟩) m =
        c (π + 1 + Fin.ofNat n m) := by
    intro m hm
    induction m with
    | zero => simp [mlsagWalk, hstart]
    | succ m ih =>
      have hm' : m < n := by omega
      have hne : π + 1 + Fin.ofNat n m ≠ π := fun heq => by
        have hsub : Fin.ofNat n m = π - (π + 1) := by
          calc Fin.ofNat n m = (π + 1 + Fin.ofNat n m) - (π + 1) := by abel
            _ = π - (π + 1) := by rw [heq]
        have hv : m = (π - (π + 1)).val := by
          simpa [Nat.mod_eq_of_lt hm'] using congrArg Fin.val hsub
        have hlast : (π - (π + 1)).val = n - 1 := by
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 :=
            ⟨n - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos n)).symm⟩
          have : π - (π + 1) = (-1 : Fin (n' + 1)) := by abel
          rw [this]; simp
        omega
      have hstep_m := hstep (π + 1 + Fin.ofNat n m)
      have hadd1 : π + 1 + Fin.ofNat n m + 1 = π + 1 + Fin.ofNat n (m + 1) := by
        rw [add_assoc]
        apply congrArg (π + 1 + ·)
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one']
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hadd1] at hstep_m
      rw [mlsagWalk, mlsagStep, ih hm']
      simp only [Fin.ofNat_eq_cast] at hstep_m hne ⊢
      rw [hsK _ hne, hsB _ hne]
      simpa [simCtx, balanceDiff, add_assoc] using hstep_m
  constructor
  · intro hsig
    have hsK : ∀ i ≠ π, sK i = σ.sKey i := fun i hi => by
      simpa [mlsagSign, Function.update_of_ne hi] using congrArg (fun s => s.sKey i) hsig
    have hsB : ∀ i ≠ π, sB i = σ.sBal i := fun i hi => by
      simpa [mlsagSign, Function.update_of_ne hi] using congrArg (fun s => s.sBal i) hsig
    have hc' : mlsagSignChal g h (fun p => hp p.2) (fun p => hc p.2) a tx I π uK uB sK sB = c :=
      simCtx_chain_unique g h hp tx I
        (by simpa [mlsagSign] using congrArg RingCTSig.c0 hsig) hc0
        (fun i => by
          have h1 := (mlsagSignChal_add_one g h (fun p => hp p.2) (fun p => hc p.2) a tx hpk hbal
            uK uB sK sB i).symm
          have hI_eq :
              (mlsagSign g h (fun p => hp p.2) (fun p => hc p.2) a tx π x z uK uB sK sB).keyImage =
                I := rfl
          rw [hI_eq] at h1
          rw [hsig] at h1
          simpa [mlsagStep, I, simCtx, balanceDiff] using h1) hstep
    have huK := congrArg (fun s => s.sKey π) hsig
    have huB := congrArg (fun s => s.sBal π) hsig
    dsimp only [I] at hc'
    simp only [mlsagSign, Function.update_self] at huK huB
    rw [hc'] at huK huB
    exact ⟨eq_add_of_sub_eq huK, eq_add_of_sub_eq huB, hsK, hsB⟩
  · rintro ⟨rfl, rfl, hsK, hsB⟩
    have hstart : hc ⟨tx, I, (σ.sKey π + c π * x) • g,
        (σ.sKey π + c π * x) • hp (tx.ring π).pk, (σ.sBal π + c π * z) • h⟩ = c (π + 1) := by
      simpa [simCtx, hpk, hbal, I, add_smul, mul_smul, add_assoc] using hstep π
    have hcw (i : Fin n) :
        mlsagSignChal g h (fun p => hp p.2) (fun p => hc p.2) a tx I π
          (σ.sKey π + c π * x) (σ.sBal π + c π * z) sK sB i = c i := by
      have := hwalk hsK hsB hstart (i - (π + 1)).val (i - (π + 1)).isLt
      have hof : Fin.ofNat n (i - (π + 1)).val = i - (π + 1) :=
        Fin.ext (Nat.mod_eq_of_lt (i - (π + 1)).isLt)
      simpa [mlsagSignChal, hof, add_sub_cancel] using this
    cases σ with
    | mk salt' keyImage' c0' sKey' sBal' =>
      simp only at hsalt hI hc0 hsK hsB
      subst hsalt
      rw [hI, ← hc0]
      simp only [mlsagSign, I, hcw, add_sub_cancel_right]
      congr 1
      · funext i; by_cases hi : i = π <;> simp [hi, hsK]
      · funext i; by_cases hi : i = π <;> simp [hi, hsB]

end AnonSimChain

/-- Total completion probability of base challenge oracles whose `programRing` equals `hc`. -/
public theorem sum_complete_programRing [Fact q.Prime] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [NeZero n]
    (cache : RandomOracle.Cache (fun _ : RingCTChalInput G M q n k => ZMod q))
    (Q : Finset (RingCTChalInput G M q n k)) (hQ : ∀ d, (cache d).isSome = true → d ∈ Q)
    (ctx : Fin n → RingCTChalInput G M q n k) (c : Fin n → ZMod q)
    (hc : RingCTChalInput G M q n k → ZMod q)
    (hstep : ∀ i : Fin n, hc (ctx i) = c (i + 1))
    (hunc : ∀ i : Fin n, ctx i ∉ Q) (hinj : Function.Injective ctx) :
    let comp := RandomOracle.complete
      (fun _ : RingCTChalInput G M q n k => PMF.uniformOfFintype (ZMod q)) cache
    ∑' hc0 : RingCTChalInput G M q n k → ZMod q,
      comp hc0 * (if programRing ctx c hc0 = hc then (1 : ℝ≥0∞) else 0) =
      (q : ℝ≥0∞) ^ n * comp hc := by
  intro comp
  let S : Finset (RingCTChalInput G M q n k) := Finset.univ.image ctx
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hprog_iff (hc0 : RingCTChalInput G M q n k → ZMod q) :
      programRing ctx c hc0 = hc ↔ ∀ x, x ∉ S → hc0 x = hc x := by
    refine ⟨fun heq x hx => ?_, fun hagree => funext fun x => ?_⟩
    · have := congrFun heq x
      rwa [programRing_apply_of_not_mem c hc0
        (fun i hi => hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩))] at this
    · by_cases hx : x ∈ S
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        rw [programRing_apply_of_injective hinj, hstep i]
      · rw [programRing_apply_of_not_mem c hc0
          (fun i hi => hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩))]
        exact hagree x hx
  have hcomp_eq (hc0 : RingCTChalInput G M q n k → ZMod q) (ha : ∀ x, x ∉ S → hc0 x = hc x) :
      comp hc0 = comp hc := by
    simp only [comp, RandomOracle.complete, Probability.PMF.pi_apply]
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have hnone : cache (ctx i) = none := by
        cases hcx : cache (ctx i) with
        | none => rfl
        | some _ => exact absurd (hQ _ (by simp [hcx])) (hunc i)
      simp [hnone, PMF.uniformOfFintype_apply]
    · rw [ha x hx]
  have hcard_agree : (Finset.univ.filter fun hc0 : RingCTChalInput G M q n k → ZMod q =>
      ∀ x, x ∉ S → hc0 x = hc x).card = q ^ n := by
    let eS : (RingCTChalInput G M q n k → ZMod q) ≃ (S → ZMod q) × ({x // x ∉ S} → ZMod q) :=
      { toFun := fun f => (fun x => f x.val, fun x => f x.val)
        invFun := fun p x => if hx : x ∈ S then p.1 ⟨x, hx⟩ else p.2 ⟨x, hx⟩
        left_inv := fun f => funext fun x => by by_cases hx : x ∈ S <;> simp [hx]
        right_inv := fun ⟨_, _⟩ => by ext ⟨x, hx⟩ <;> simp [hx] }
    let emb : (S → ZMod q) ↪ (RingCTChalInput G M q n k → ZMod q) :=
      ⟨fun u => eS.symm (u, fun x => hc x.val),
        fun _ _ h => (Prod.mk.inj (eS.symm.injective h)).1⟩
    have hflt : (Finset.univ.filter fun hc0 : RingCTChalInput G M q n k → ZMod q =>
        ∀ x, x ∉ S → hc0 x = hc x) = Finset.univ.map emb := by
      ext hc0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · intro ha
        exact ⟨fun x => hc0 x.val, funext fun x => by
          by_cases hx : x ∈ S <;> simp [eS, hx, ha]⟩
      · rintro ⟨_, hu⟩ x hx
        rw [← hu]; simp [eS, hx]
    rw [hflt, Finset.card_map, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_coe, hScard]
  rw [tsum_fintype]
  calc ∑ hc0, comp hc0 * (if programRing ctx c hc0 = hc then 1 else 0)
      = ∑ hc0 ∈ Finset.univ.filter (fun (hc0 : RingCTChalInput G M q n k → ZMod q) =>
          ∀ x, x ∉ S → hc0 x = hc x), comp hc := by
        simp_rw [hprog_iff, mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        exact Finset.sum_congr rfl fun hc0 hmem => hcomp_eq hc0 (Finset.mem_filter.mp hmem).2
    _ = (q : ℝ≥0∞) ^ n * comp hc := by
        rw [Finset.sum_const, hcard_agree, nsmul_eq_mul, Nat.cast_pow]

end AnonSimCoreHelpers

end Cslib.Crypto.AIROM.SaltedRingCT.Internal
