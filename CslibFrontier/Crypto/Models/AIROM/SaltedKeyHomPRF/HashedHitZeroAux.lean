/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.UniformFibers
import CslibFrontier.Probability.PMF.UniformPi

/-!
# Internal Uniform Masking and Latch Hitting-Probability Helpers

Domain-agnostic helper lemmas supporting
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedHitZero` and
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedPatchH2`:

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal.card_nonzero_pos`: positivity of `{u : G // u ≠ 0}`
  when `1 < |G|`.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal.maskZero`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal.uniform_bind_maskZero`: resampling a uniform
  function `X → G` by masking zeros against a uniform nonzero function preserves uniformity.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal.eval_map_snd_latchHandler`: real probability that
  the latched flag returned by `runWith (latchHandler ...)` is `true`.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal.predHitProb_le_add_of_imp`: union bound on
  `ProbOracleComp.predHitProb` from pointwise predicate implication.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal.avg_predHitProb_le_of_log`: uniform-average bound
  on `ProbOracleComp.predHitProb` from a worst-case query-log bound.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal.uniform_exists_zero_log_le`: union bound over
  uniform `g : X → G` that some projected query in a bounded log maps to `0`.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal

open scoped ENNReal
open Cslib.ProbOracleComp

/-- A finite type with `0` and more than one element has at least one nonzero element. -/
public theorem card_nonzero_pos {G : Type} [Fintype G] [DecidableEq G] [Zero G]
    (hG : 1 < Fintype.card G) : 0 < Fintype.card {u : G // u ≠ 0} := by
  have h1 : Fintype.card {u : G // u = 0} = 1 := Fintype.card_unique
  rw [Fintype.card_subtype_compl, h1]
  omega

/-- Replaces values of `h₁'` at points where `g x = 0` with `0`. -/
@[expose] public def maskZero {X G : Type} [DecidableEq G] [Zero G]
    (g : X → G) (h₁' : X → {u : G // u ≠ 0}) : X → G :=
  fun x => if g x = 0 then 0 else (h₁' x).val

private theorem card_maskZero_fiber {G : Type} [Fintype G] [DecidableEq G] [Zero G] (y : G) :
    (Finset.univ.filter fun p : G × {u : G // u ≠ 0} =>
      (if p.1 = 0 then (0 : G) else p.2.val) = y).card = Fintype.card {u : G // u ≠ 0} := by
  by_cases hy : y = 0
  · subst hy
    refine Finset.card_bij (fun p _ => p.2) (fun _ _ => Finset.mem_univ _) ?_
      (fun v _ => ⟨(0, v), by simp, rfl⟩)
    intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hv
    have h0₁ : u₁ = 0 := by_contra fun c =>
      v₁.property (by simpa [c] using (Finset.mem_filter.mp h₁).2)
    have h0₂ : u₂ = 0 := by_contra fun c =>
      v₂.property (by simpa [c] using (Finset.mem_filter.mp h₂).2)
    exact Prod.ext (h0₁.trans h0₂.symm) hv
  · refine Finset.card_bij (fun p hp =>
        ⟨p.1, fun h0 => hy (by simpa [h0] using (Finset.mem_filter.mp hp).2.symm)⟩)
      (fun _ _ => Finset.mem_univ _) ?_ (fun ⟨u, hu⟩ _ => ⟨(u, ⟨y, hy⟩), by simp [hu], rfl⟩)
    intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hu
    have h1 : u₁ ≠ 0 := fun h0 => hy (by simpa [h0] using (Finset.mem_filter.mp h₁).2.symm)
    have h2 : u₂ ≠ 0 := fun h0 => hy (by simpa [h0] using (Finset.mem_filter.mp h₂).2.symm)
    have hv1 : v₁.val = y := by simpa [h1] using (Finset.mem_filter.mp h₁).2
    have hv2 : v₂.val = y := by simpa [h2] using (Finset.mem_filter.mp h₂).2
    exact Prod.ext (congrArg Subtype.val hu) (Subtype.ext (hv1.trans hv2.symm))

/-- Resampling a uniform function `X → G` by masking zeros against a uniform nonzero function
`X → {u : G // u ≠ 0}` preserves the uniform distribution. -/
public theorem uniform_bind_maskZero {X G α : Type} [Fintype X] [DecidableEq X]
    [Fintype G] [DecidableEq G] [Zero G] (hG : 1 < Fintype.card G) (F : (X → G) → PMF α) :
    haveI : Nonempty G := ⟨0⟩
    haveI : Nonempty {u : G // u ≠ 0} := Fintype.card_pos_iff.mp (card_nonzero_pos hG)
    ((Probability.PMF.uniformOfFintype (X → G)).bind fun g =>
      (Probability.PMF.uniformOfFintype (X → {u : G // u ≠ 0})).bind fun h₁' =>
        F (maskZero g h₁')) =
    (Probability.PMF.uniformOfFintype (X → G)).bind F := by
  have : Nonempty G := ⟨0⟩
  have : Nonempty {u : G // u ≠ 0} := Fintype.card_pos_iff.mp (card_nonzero_pos hG)
  let Φ : (X → G × {u : G // u ≠ 0}) → (X → G) :=
    fun fp x => if (fp x).1 = 0 then 0 else (fp x).2.val
  have hmap : (Probability.PMF.uniformOfFintype (X → G × {u : G // u ≠ 0})).map Φ =
      Probability.PMF.uniformOfFintype (X → G) := by
    refine Cslib.Probability.PMF.map_uniformOfFintype_eq_uniformOfFinset Φ Finset.univ
      Finset.univ_nonempty (fun _ => Finset.mem_univ _)
      ⟨Fintype.card {u : G // u ≠ 0} ^ Fintype.card X, fun h _ => ?_⟩
    have hfilt : (Finset.univ.filter fun fp => Φ fp = h) =
        Fintype.piFinset fun x => Finset.univ.filter fun p : G × {u : G // u ≠ 0} =>
          (if p.1 = 0 then (0 : G) else p.2.val) = h x := by
      ext fp
      simp [Fintype.mem_piFinset, funext_iff, Φ]
    rw [hfilt, Fintype.card_piFinset]
    simp_rw [card_maskZero_fiber, Finset.prod_const, Finset.card_univ]
  let splitEquiv : (X → G × {u : G // u ≠ 0}) ≃ (X → G) × (X → {u : G // u ≠ 0}) :=
    { toFun := fun fp => (Prod.fst ∘ fp, Prod.snd ∘ fp)
      invFun := fun (g, h₁') x => (g x, h₁' x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc _ = (Probability.PMF.uniformOfFintype ((X → G) × (X → {u : G // u ≠ 0}))).bind
          (fun p => F (maskZero p.1 p.2)) := by
        rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
        simp_rw [PMF.bind_map, Function.comp_def]
    _ = (Probability.PMF.uniformOfFintype (X → G × {u : G // u ≠ 0})).bind (F ∘ Φ) := by
        rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv splitEquiv, PMF.bind_map]
        rfl
    _ = (Probability.PMF.uniformOfFintype (X → G)).bind F := by rw [← PMF.bind_map, hmap]

private theorem latch_outerMeasure_eq_tsum {D R : Type} (H : D → R) (pr : D → Bool)
    (p : ProbOracleComp (fun _ : D => R) Bool) :
    (runWith (OracleComp.latchHandler (fun d => PMF.pure (H d)) (fun d _ => pr d)) p
      false).toOuterMeasure {z | z.2 = true} =
    ∑' z, ProbComp.eval (p.runLog fun d => pure (H d)) z *
      if z.2.any (fun e => pr e.1) = true then (1 : ℝ≥0∞) else 0 := by
  have hr := runWith_latchHandler_eq_eval_runLog (fun d => pure (H d)) (fun d _ => pr d) p
  simp only [ProbComp.eval_pure] at hr
  rw [hr, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun z => ?_
  by_cases hb : z.2.any (fun e => pr e.1) = true
  · rw [Set.indicator_of_mem hb, ite_eq_left hb, mul_one]
  · rw [Set.indicator_of_notMem hb, ite_eq_right hb, mul_zero]

private theorem latch_outerMeasure_ne_top {D R : Type} (H : D → R) (pr : D → Bool)
    (p : ProbOracleComp (fun _ : D => R) Bool) :
    (runWith (OracleComp.latchHandler (fun d => PMF.pure (H d)) (fun d _ => pr d)) p
      false).toOuterMeasure {z | z.2 = true} ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top <| by
    rw [PMF.toOuterMeasure_apply]
    exact (tsum_le_tsum fun z => Set.indicator_le_self _ _ z).trans_eq (PMF.tsum_coe _)

/-- Real probability that the latched flag returned by `runWith (latchHandler ...)` is `true`. -/
public theorem eval_map_snd_latchHandler {D R : Type} (H : D → R) (pr : D → Bool)
    (p : ProbOracleComp (fun _ : D => R) Bool) :
    ((runWith (OracleComp.latchHandler (fun d => PMF.pure (H d)) (fun d _ => pr d)) p false).map
      Prod.snd true).toReal = predHitProb H pr p := by
  rw [predHitProb, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

/-- Pointwise union bound on `predHitProb` whenever `pr d` implies `pr₁ d` or `pr₂ d`. -/
public theorem predHitProb_le_add_of_imp {D R : Type} (H : D → R) (pr pr₁ pr₂ : D → Bool)
    (himp : ∀ d, pr d = true → pr₁ d = true ∨ pr₂ d = true)
    (p : ProbOracleComp (fun _ : D => R) Bool) :
    predHitProb H pr p ≤ predHitProb H pr₁ p + predHitProb H pr₂ p := by
  have henn : (runWith (OracleComp.latchHandler (fun d => PMF.pure (H d)) (fun d _ => pr d)) p
        false).toOuterMeasure {z | z.2 = true} ≤
      (runWith (OracleComp.latchHandler (fun d => PMF.pure (H d)) (fun d _ => pr₁ d)) p
        false).toOuterMeasure {z | z.2 = true} +
      (runWith (OracleComp.latchHandler (fun d => PMF.pure (H d)) (fun d _ => pr₂ d)) p
        false).toOuterMeasure {z | z.2 = true} := by
    simp_rw [latch_outerMeasure_eq_tsum]
    rw [← tsum_add]
    refine tsum_le_tsum fun z => ?_
    rw [← mul_add]
    gcongr
    by_cases h : z.2.any (fun e => pr e.1) = true
    · obtain ⟨e, hm, hc⟩ := List.any_eq_true.mp h
      rw [ite_eq_left h]
      rcases himp e.1 hc with h1 | h2
      · rw [ite_eq_left (List.any_eq_true.mpr ⟨e, hm, h1⟩)]
        exact le_add_of_le_left le_rfl
      · rw [add_comm, ite_eq_left (List.any_eq_true.mpr ⟨e, hm, h2⟩)]
        exact le_add_of_le_left le_rfl
    · rw [ite_eq_right h]
      exact zero_le
  simp_rw [predHitProb]
  rw [← ENNReal.toReal_add (latch_outerMeasure_ne_top H pr₁ p) (latch_outerMeasure_ne_top H pr₂ p)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨latch_outerMeasure_ne_top H pr₁ p, latch_outerMeasure_ne_top H pr₂ p⟩)
    henn

/-- Bounds the uniform average of `predHitProb H (pr i) p` by any worst-case query-log bound `r`
in `ℝ`. -/
public theorem avg_predHitProb_le_of_log {D R ι : Type} [Fintype ι] [Nonempty ι]
    (H : D → R) (pr : ι → D → Bool) {Q : ℕ}
    (p : ProbOracleComp (fun _ : D => R) Bool) (hp : p.IsQueryBounded Q) {r : ℝ}
    (hlog : ∀ log : List (D × R), log.length ≤ Q →
      ∑ i : ι, (Probability.PMF.uniformOfFintype ι i).toReal *
        (if log.any (fun e => pr i e.1) = true then (1 : ℝ) else 0) ≤ r) :
    ∑ i : ι, (Probability.PMF.uniformOfFintype ι i).toReal * predHitProb H (pr i) p ≤ r := by
  let μ := ProbComp.eval (p.runLog fun d => pure (H d))
  have hr0 : 0 ≤ r :=
    (Finset.sum_nonneg fun _ _ =>
      mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)).trans
      (hlog [] (Nat.zero_le Q))
  have hlog_enn (log : List (D × R)) (hlen : log.length ≤ Q) :
      ∑ i : ι, Probability.PMF.uniformOfFintype ι i *
        (if log.any (fun e => pr i e.1) = true then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal r := by
    have hne : ∑ i : ι, Probability.PMF.uniformOfFintype ι i *
        (if log.any (fun e => pr i e.1) = true then (1 : ℝ≥0∞) else 0) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by split_ifs <;> simp)
    rw [ENNReal.le_ofReal_iff_toReal_le hne hr0, ENNReal.toReal_sum fun i _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by split_ifs <;> simp)]
    simpa [ENNReal.toReal_mul, apply_ite ENNReal.toReal] using hlog log hlen
  have henn : ∑ i : ι, Probability.PMF.uniformOfFintype ι i *
      (runWith (OracleComp.latchHandler (fun d => PMF.pure (H d)) (fun d _ => pr i d)) p
        false).toOuterMeasure {z | z.2 = true} ≤ ENNReal.ofReal r := by
    simp_rw [latch_outerMeasure_eq_tsum, ← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    calc ∑' z, ∑ i : ι, Probability.PMF.uniformOfFintype ι i *
            (μ z * if z.2.any (fun e => pr i e.1) = true then (1 : ℝ≥0∞) else 0)
        = ∑' z, μ z * ∑ i : ι, Probability.PMF.uniformOfFintype ι i *
            (if z.2.any (fun e => pr i e.1) = true then (1 : ℝ≥0∞) else 0) :=
          tsum_congr fun z => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑' z, μ z * ENNReal.ofReal r :=
          tsum_le_tsum fun z => by
            by_cases hz : z ∈ μ.support
            · gcongr
              exact hlog_enn z.2 (hp.length_runLog_le _ z hz)
            · rw [(μ.apply_eq_zero_iff z).mpr hz]
              simp
      _ = ENNReal.ofReal r := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  have hfin (i : ι) : Probability.PMF.uniformOfFintype ι i *
      (runWith (OracleComp.latchHandler (fun d => PMF.pure (H d)) (fun d _ => pr i d)) p
        false).toOuterMeasure {z | z.2 = true} ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (latch_outerMeasure_ne_top H (pr i) p)
  have htoR : ∑ i : ι, (Probability.PMF.uniformOfFintype ι i).toReal * predHitProb H (pr i) p =
      (∑ i : ι, Probability.PMF.uniformOfFintype ι i *
        (runWith (OracleComp.latchHandler (fun d => PMF.pure (H d)) (fun d _ => pr i d)) p
          false).toOuterMeasure {z | z.2 = true}).toReal := by
    rw [ENNReal.toReal_sum fun i _ => hfin i]
    exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_mul.symm
  exact htoR.trans_le ((ENNReal.toReal_mono ENNReal.ofReal_ne_top henn).trans_eq
    (ENNReal.toReal_ofReal hr0))

/-- For any log of length at most `Q` and partial projection `proj : D → Option X`, the
probability over uniform `g : X → G` that `g x = 0` for some projected query is at most
`Q / |G|`. -/
public theorem uniform_exists_zero_log_le {D R X G : Type} [Fintype X] [DecidableEq X]
    [Fintype G] [DecidableEq G] [Zero G] {Q : ℕ} (proj : D → Option X)
    (log : List (D × R)) (hlen : log.length ≤ Q) :
    haveI : Nonempty G := ⟨0⟩
    ∑ g : X → G, (Probability.PMF.uniformOfFintype (X → G) g).toReal *
      (if log.any (fun e => (proj e.1).any fun x => decide (g x = 0)) = true
        then (1 : ℝ) else 0) ≤
      (Q : ℝ) / (Fintype.card G : ℝ) := by
  have : Nonempty G := ⟨0⟩
  let K : Finset X := (log.filterMap fun e => proj e.1).toFinset
  let targets : X → List G := fun x => if x ∈ K then [0] else []
  have hiff (g : X → G) :
      log.any (fun e => (proj e.1).any fun x => decide (g x = 0)) = true ↔
        ∃ x : X, g x ∈ targets x := by
    refine ⟨fun h => ?_, fun ⟨x, hx⟩ => ?_⟩
    · obtain ⟨e, hm, hc⟩ := List.any_eq_true.mp h
      cases hp : proj e.1 with
      | none => simp [hp] at hc
      | some x =>
        have hg0 : g x = 0 := by simpa [hp] using hc
        have hxK : x ∈ K := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨e, hm, hp⟩)
        exact ⟨x, by simp [targets, hxK, hg0]⟩
    · have hxK : x ∈ K := by
        by_contra hn
        simp [targets, hn] at hx
      have hg0 : g x = 0 := by simpa [targets, hxK] using hx
      obtain ⟨e, hm, hp⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hxK)
      exact List.any_eq_true.mpr ⟨e, hm, by simp [hp, hg0]⟩
  have hprob : ∑ g : X → G, Probability.PMF.uniformOfFintype (X → G) g *
      (if log.any (fun e => (proj e.1).any fun x => decide (g x = 0)) = true
        then (1 : ℝ≥0∞) else 0) =
      (Probability.PMF.uniformOfFintype (X → G)).toOuterMeasure {g | ∃ x : X, g x ∈ targets x} := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : ∃ x : X, g x ∈ targets x
    · rw [ite_eq_left ((hiff g).mpr h), mul_one, Set.indicator_of_mem h]
    · rw [ite_eq_right (mt (hiff g).mp h), mul_zero, Set.indicator_of_notMem h]
  have hsum_t : (∑ x : X, ((targets x).length : ℝ≥0∞)) = (K.card : ℝ≥0∞) := by
    simp_rw [targets, apply_ite List.length, List.length_singleton, List.length_nil]
    simp
  have hKc : K.card ≤ Q :=
    (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans hlen)
  have henn : ∑ g : X → G, Probability.PMF.uniformOfFintype (X → G) g *
      (if log.any (fun e => (proj e.1).any fun x => decide (g x = 0)) = true
        then (1 : ℝ≥0∞) else 0) ≤
      (Q : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞) :=
    calc _ = (Probability.PMF.uniformOfFintype (X → G)).toOuterMeasure
          {g | ∃ x : X, g x ∈ targets x} := hprob
      _ ≤ (∑ x : X, ((targets x).length : ℝ≥0∞)) / (Fintype.card G : ℝ≥0∞) :=
          Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_pi_exists_mem_le targets
      _ = (K.card : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞) := by rw [hsum_t]
      _ ≤ (Q : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞) := by gcongr
  have hdiv_ne_top : (Q : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have htoR := ENNReal.toReal_mono hdiv_ne_top henn
  rw [ENNReal.toReal_sum fun g _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by split_ifs <;> simp)] at htoR
  simpa [ENNReal.toReal_mul, ENNReal.toReal_div, apply_ite ENNReal.toReal] using htoR

end Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal
