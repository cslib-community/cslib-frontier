/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDVS.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformIndex
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete `(P, T)`-`BF-ROM` Unforgeability and Pseudorandomness Bounds for Salted SDVS

Proves concrete `(P, T)`-`BF-ROM` reductions for salted DH-based SDVS (valid at all boundaries
`P = 0`, `q = 0`, `T = 0`, `|Salt| = 1`), reusing `AIROM.SaltedSlice`, `Oracle.Latch`,
`Oracle.SimulateState`, and `Probability.PMF.Bool`.

## Main results

* `Cslib.Crypto.AIROM.SaltedDVS.bfrom_saltedDvsEuf_le`,
  `Cslib.Crypto.AIROM.SaltedDVS.bfrom_saltedDvsEuf_le_of_injective`: adaptive third-party EUF-CMA
  bounds in DH-slice hitting form.
* `Cslib.Crypto.AIROM.SaltedDVS.bfrom_saltedDvsHit_le_extractCDH`,
  `Cslib.Crypto.AIROM.SaltedDVS.bfrom_saltedDvsEuf_le_cdh`,
  `Cslib.Crypto.AIROM.SaltedDVS.bfrom_saltedDvsEuf_le_cdh_of_injective`: black-box CDH extraction
  bridge and CDH-form EUF-CMA bounds.
* `Cslib.Crypto.AIROM.SaltedDVS.bfrom_saltedDvsPrf_le`,
  `Cslib.Crypto.AIROM.SaltedDVS.bfrom_saltedDvsPrf_le_of_injective`: adaptive strong DVS
  pseudorandomness bounds.
* `Cslib.Crypto.AIROM.SaltedDVS.succProbability_saltedDvsHitExperiment_eq_zero_of_zero_queries`,
  `Cslib.Crypto.AIROM.SaltedDVS.succProbability_saltedDvsPrfHitExperiment_eq_zero_of_zero_queries`:
  zero-RO-query hit vanishing.
-/

namespace Cslib.Crypto.AIROM.SaltedDVS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

/-! ### Shared Slice-Latch Bridge and Averaging Helpers -/

section Helpers

variable {Salt G M Tag State : Type} {qMod : ℕ}

private def queryToSum : SaltedDvsQuery M Tag State → (M × State) ⊕ (M × Tag)
  | .sign m st => Sum.inl (m, st)
  | .forge m σ => Sum.inr (m, σ)

private theorem run_simulateState_logHandler_eq_runLog {α : Type}
    (H : SaltedDVSDomain Salt G M → Tag)
    (prog : ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) α) :
    ((simulateState logHandler prog).run []).run (fun d => pure (H d)) =
      prog.runLog (fun d => pure (H d)) := by
  rw [run_simulateState, runLog]
  rfl

private theorem predHitProb_eq_logHandler
    (H : SaltedDVSDomain Salt G M → Tag) (pred : SaltedDVSDomain Salt G M → Bool)
    (prog : ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) Bool) :
    predHitProb H pred prog =
      Pr[(((simulateState logHandler prog).run []).run fun d => pure (H d)) >>=
        fun z => pure (List.any z.2 fun e => pred e.1)] := by
  rw [predHitProb, run_simulateState_logHandler_eq_runLog]
  have hlog := runWith_latchHandler_eq_eval_runLog (fun d => pure (H d)) (fun d _ => pred d) prog
  simp only [ProbComp.eval_pure] at hlog
  rw [hlog, show {x : Bool × Bool | x.2 = true} = Prod.snd ⁻¹' {true} from rfl,
    ← PMF.toOuterMeasure_map_apply, PMF.map_comp, PMF.toOuterMeasure_apply_singleton,
    ProbComp.eval_bind]
  simp only [ProbComp.eval_pure]
  rfl

private theorem run_saltedDvsEufLoop_plant [AddCommGroup G] [Module (ZMod qMod) G]
    [DecidableEq Salt] [DecidableEq G] [DecidableEq M] [DecidableEq Tag]
    (g : G) (a : Salt) (skS skV : ZMod qMod)
    (H : SaltedDVSDomain Salt G M → Tag) (f : M → Tag)
    (B : SaltedDvsOnline Salt G M Tag State) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × Tag)),
      (saltedDvsEufLoop g a skS skV B r log st).run
          (fun d => pure (plantOracle a (honestSliceKey g skS skV) H f d)) =
        (saltedDvsBlindExecLoop a (skS • g) (skV • g) f B r log st).run
          (fun d => pure (plantOracle a (honestSliceKey g skS skV) H f d))
  | r, log, st => by
    unfold saltedDvsEufLoop saltedDvsBlindExecLoop
    rw [run_bind, run_bind]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | forge m σ =>
      simp only [run_bind, run_query, run_pure, pure_bind, plantOracle, and_self, ↓reduceIte]
    | sign m st' =>
      cases r with
      | zero => simp only [run_pure]
      | succ r' =>
        simp only [run_bind, run_query, pure_bind, plantOracle, and_self, ↓reduceIte]
        exact run_saltedDvsEufLoop_plant g a skS skV H f B r' (m :: log) (some (st', f m))

private theorem run_saltedDvsBlindExecLoop_eq_blindMacLoop
    [DecidableEq M] [DecidableEq Tag]
    (a : Salt) (pkS pkV : G) (H : SaltedDVSDomain Salt G M → Tag) (f : M → Tag)
    (B : SaltedDvsOnline Salt G M Tag State) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × Tag)),
      (saltedDvsBlindExecLoop a pkS pkV f B r log st).run (fun d => pure (H d)) =
        (blindMacLoop
          (fun s => (queryToSum <$> B ⟨a, pkS, pkV, s⟩).run fun d => pure (H d))
          r log st).run (fun m => pure (f m))
  | r, log, st => by
    unfold saltedDvsBlindExecLoop blindMacLoop
    rw [run_bind, run_bind, run_sample, run_map, map_eq_pure_bind, bind_assoc]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | forge m σ =>
      simp only [queryToSum, pure_bind, run_bind, run_query, run_pure]
    | sign m st' =>
      cases r with
      | zero => simp only [queryToSum, pure_bind, run_pure]
      | succ r' =>
        simp only [queryToSum, pure_bind, run_bind, run_query]
        exact run_saltedDvsBlindExecLoop_eq_blindMacLoop a pkS pkV H f B r' (m :: log)
          (some (st', f m))

private theorem run_saltedDvsPrfRealLoop_plant [AddCommGroup G] [Module (ZMod qMod) G]
    [DecidableEq Salt] [DecidableEq G]
    (g : G) (a : Salt) (skS skV : ZMod qMod)
    (H : SaltedDVSDomain Salt G M → Tag) (f : M → Tag)
    (B : SaltedDvsPrfOnline Salt G M Tag State) :
    ∀ (r : ℕ) (st : Option (State × Tag)),
      (saltedDvsPrfRealLoop g a skS skV B r st).run
          (fun d => pure (plantOracle a (honestSliceKey g skS skV) H f d)) =
        (saltedDvsPrfIdealLoop a (skS • g) (skV • g) f B r st).run
          (fun d => pure (plantOracle a (honestSliceKey g skS skV) H f d))
  | r, st => by
    unfold saltedDvsPrfRealLoop saltedDvsPrfIdealLoop
    rw [run_bind, run_bind]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | guess b => simp only [run_pure]
    | sign m st' =>
      cases r with
      | zero => simp only [run_pure]
      | succ r' =>
        simp only [run_bind, run_query, pure_bind, plantOracle, and_self, ↓reduceIte]
        exact run_saltedDvsPrfRealLoop_plant g a skS skV H f B r' (some (st', f m))

private theorem abs_avg_plant_sub_blind_le
    [Fintype Salt] [DecidableEq Salt] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] {P : ℕ}
    (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P)
    (a : Salt) (k : SaltedDvsSliceKey G) (hfree : ∀ m : M, (a, k, m) ∉ O.fixed)
    (realP : ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) Bool)
    (blindP : (M → Tag) → ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) Bool)
    (hplant : ∀ H f,
      realP.run (fun d => pure (plantOracle a k H f d)) =
        (blindP f).run (fun d => pure (plantOracle a k H f d))) :
    |(∑ H, (O.toPMF H).toReal * Pr[realP.run fun d => pure (H d)]) -
      (∑ H, (O.toPMF H).toReal * ∑ f : M → Tag, (uniformOracle M Tag f).toReal *
        Pr[(blindP f).run fun d => pure (H d)])| ≤
    ∑ H, (O.toPMF H).toReal *
      Pr[(ProbOracleComp.sample ($ᵗ (M → Tag)) >>= fun f =>
        (simulateState logHandler (blindP f)).run [] >>= fun z =>
          pure (List.any z.2 fun e =>
            let (qa, qk, _) := e.1
            decide (qa = a ∧ qk = k))).run fun d => pure (H d)] := by
  let pred : SaltedDVSDomain Salt G M → Bool := fun (qa, qk, _) => decide (qa = a ∧ qk = k)
  rw [sum_toReal_plantOracle_eq O a k hfree (fun H => Pr[realP.run fun d => pure (H d)]),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform, uniformOracle]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, hplant H f]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simp only [run_pure]
  rw [← predHitProb_eq_logHandler H pred (blindP f)]
  exact abs_run_agree_sub_le (plantOracle a k H f) H pred
    (fun (qa, qk, qm) hq => by
      simp only [pred, decide_eq_false_iff_not] at hq
      simp only [plantOracle, hq, ↓reduceIte]) (blindP f)

private theorem avg_triple_split_le [Fintype Salt] [Nonempty Salt] [NeZero qMod]
    (diff hit : Salt × ZMod qMod × ZMod qMod → ℝ) (bad : Finset (Salt × ZMod qMod × ZMod qMod))
    {c : ℝ} (hc : 0 ≤ c) (hdiff : ∀ t, diff t ≤ 1) (hhit : ∀ t, 0 ≤ hit t)
    (hgood : ∀ t, t ∉ bad → diff t ≤ c + hit t) :
    ((Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2)⁻¹ *
      ∑ t : Salt × ZMod qMod × ZMod qMod, diff t ≤
    (bad.card : ℝ) / ((Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2) + c +
      ((Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2)⁻¹ *
        ∑ t : Salt × ZMod qMod × ZMod qMod, hit t := by
  classical
  let N : ℝ := (Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2
  have hq : (0 : ℝ) < (qMod : ℝ) := by exact_mod_cast NeZero.pos qMod
  have hS : (0 : ℝ) < (Fintype.card Salt : ℝ) := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hN_pos : 0 < N := by positivity
  have hcard : (Fintype.card (Salt × ZMod qMod × ZMod qMod) : ℝ) = N := by
    simp only [N, Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  have hsum : ∑ t : Salt × ZMod qMod × ZMod qMod, diff t ≤
      ∑ t : Salt × ZMod qMod × ZMod qMod, ((if t ∈ bad then (1 : ℝ) else 0) + c + hit t) :=
    Finset.sum_le_sum fun t _ => by
      by_cases ht : t ∈ bad
      · rw [ite_eq_left ht]
        linarith [hdiff t, hhit t]
      · rw [ite_eq_right ht, zero_add]
        exact hgood t ht
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)).trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
  change N⁻¹ * ((bad.card : ℝ) + N * c + ∑ t, hit t) = (bad.card : ℝ) / N + c + N⁻¹ * ∑ t, hit t
  field_simp [hN_pos.ne']

private theorem succProb_sample3_eq [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag]
    [NeZero qMod] {P : ℕ}
    (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P)
    (loop : Salt → ZMod qMod → ZMod qMod →
      ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) Bool) :
    (Game.succProbability (evalAgainstOracle O.toPMF (do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let skS ← ProbOracleComp.sample ($ᵗ ZMod qMod)
      let skV ← ProbOracleComp.sample ($ᵗ ZMod qMod)
      loop a skS skV)) : ℝ) =
    ((Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2)⁻¹ *
      ∑ t : Salt × ZMod qMod × ZMod qMod,
        let (a, skS, skV) := t
        ∑ H, (O.toPMF H).toReal * Pr[(loop a skS skV).run fun d => pure (H d)] := by
  rw [Game.coe_succProbability, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, ZMod.card,
    Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun skS _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun skV _ => Finset.sum_congr rfl fun H _ => by
        rw [mul_inv, ← inv_pow, sq]
        ring))

private theorem card_badTriples_le [Fintype Salt] [DecidableEq Salt] [DecidableEq G] [NeZero qMod]
    [AddCommGroup G] [Module (ZMod qMod) G] {P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod qMod => k • g))
    (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P) :
    (Finset.univ.filter fun t : Salt × ZMod qMod × ZMod qMod =>
      let (a, skS, skV) := t
      (a, skS • g, skV • g) ∈ Finset.image (fun (a', k', _) =>
        (a', k'.pkSigner, k'.pkVerifier)) O.fixed).card ≤ P := by
  let img := Finset.image (fun (a', k', _) => (a', k'.pkSigner, k'.pkVerifier)) O.fixed
  let proj : Salt × ZMod qMod × ZMod qMod → Salt × G × G :=
    fun (a, skS, skV) => (a, skS • g, skV • g)
  refine (Finset.card_le_card_of_injOn proj (t := img)
    (fun _ ht => (Finset.mem_filter.mp ht).2)
    fun ⟨a₁, s₁, v₁⟩ _ ⟨a₂, s₂, v₂⟩ _ h => by
      simp only [proj, Prod.mk.injEq] at h
      rcases h with ⟨ha, hs, hv⟩
      exact Prod.ext ha (Prod.ext (hg hs) (hg hv))).trans ?_
  exact Finset.card_image_le.trans O.card_le

private theorem bfrom_euf_of_bad_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod qMod) G] [NeZero qMod]
    [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag] {P : ℕ}
    (g : G) (q : ℕ) (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P)
    (B : SaltedDvsOnline Salt G M Tag State)
    (bad : Finset (Salt × ZMod qMod × ZMod qMod))
    (hfree : ∀ a skS skV, (a, skS, skV) ∉ bad →
      ∀ m : M, (a, honestSliceKey g skS skV, m) ∉ O.fixed) :
    (Game.succProbability (bfromGame O (saltedDvsEufExperiment qMod g q) B) : ℝ) ≤
      (bad.card : ℝ) / ((Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2) +
        1 / (Fintype.card Tag : ℝ) +
        (Game.succProbability (bfromGame O (saltedDvsHitExperiment qMod g q) B) : ℝ) := by
  rw [bfromGame_eq, bfromGame_eq, saltedDvsEufExperiment, saltedDvsHitExperiment,
    succProb_sample3_eq, succProb_sample3_eq]
  refine avg_triple_split_le _ _ bad (by positivity) (fun ⟨a, skS, skV⟩ =>
    Probability.PMF.sum_mul_le O.toPMF _ 1 fun _ => Probability.PMF.toReal_apply_le_one _ _)
    (fun ⟨_, _, _⟩ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) fun ⟨a, skS, skV⟩ hnb => ?_
  have habs := abs_avg_plant_sub_blind_le O a (honestSliceKey g skS skV) (hfree a skS skV hnb)
    (saltedDvsEufLoop g a skS skV B q [] none)
    (fun f => saltedDvsBlindExecLoop a (skS • g) (skV • g) f B q [] none)
    (fun H f => run_saltedDvsEufLoop_plant g a skS skV H f B q [] none)
  have hblind : ∑ H, (O.toPMF H).toReal * ∑ f : M → Tag, (uniformOracle M Tag f).toReal *
      Pr[(saltedDvsBlindExecLoop a (skS • g) (skV • g) f B q [] none).run fun d => pure (H d)] ≤
      1 / (Fintype.card Tag : ℝ) :=
    Probability.PMF.sum_mul_le O.toPMF _ _ fun H => by
      simp_rw [run_saltedDvsBlindExecLoop_eq_blindMacLoop a (skS • g) (skV • g) H _ B q [] none]
      simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
        List.toFinset_nil, Finset.card_empty, pow_zero, div_one, mul_one] using
        cylinderAcc_blindMacLoop_le
          (fun s => (queryToSum <$> B ⟨a, skS • g, skV • g, s⟩).run fun d => pure (H d)) q [] none
          (fun _ => Classical.choice ‹Nonempty Tag›)
  linarith [(le_abs_self _).trans habs]

private theorem bfrom_prf_of_bad_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod qMod) G] [NeZero qMod]
    [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] {P : ℕ}
    (g : G) (q : ℕ) (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P)
    (B : SaltedDvsPrfOnline Salt G M Tag State)
    (bad : Finset (Salt × ZMod qMod × ZMod qMod))
    (hfree : ∀ a skS skV, (a, skS, skV) ∉ bad →
      ∀ m : M, (a, honestSliceKey g skS skV, m) ∉ O.fixed) :
    (Game.advantage (bfromGame O (saltedDvsPrfRealExperiment qMod g q) B)
      (bfromGame O (saltedDvsPrfIdealExperiment qMod g q) B) : ℝ) ≤
      (bad.card : ℝ) / ((Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2) +
        (Game.succProbability (bfromGame O (saltedDvsPrfHitExperiment qMod g q) B) : ℝ) := by
  rw [Game.coe_advantage, bfromGame_eq, bfromGame_eq, bfromGame_eq,
    saltedDvsPrfRealExperiment, saltedDvsPrfIdealExperiment, saltedDvsPrfHitExperiment,
    succProb_sample3_eq, succProb_sample3_eq, succProb_sample3_eq, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  have habs_le (p₁ p₂ : (SaltedDVSDomain Salt G M → Tag) → ℝ)
      (h₁ : ∀ H, 0 ≤ p₁ H ∧ p₁ H ≤ 1) (h₂ : ∀ H, 0 ≤ p₂ H ∧ p₂ H ≤ 1) :
      |(∑ H, (O.toPMF H).toReal * p₁ H) - (∑ H, (O.toPMF H).toReal * p₂ H)| ≤ 1 := by
    have ha : 0 ≤ ∑ H, (O.toPMF H).toReal * p₁ H :=
      Finset.sum_nonneg fun H _ => mul_nonneg ENNReal.toReal_nonneg (h₁ H).1
    have hb : 0 ≤ ∑ H, (O.toPMF H).toReal * p₂ H :=
      Finset.sum_nonneg fun H _ => mul_nonneg ENNReal.toReal_nonneg (h₂ H).1
    exact abs_sub_le_iff.mpr
      ⟨by linarith [Probability.PMF.sum_mul_le O.toPMF _ 1 fun H => (h₁ H).2],
       by linarith [Probability.PMF.sum_mul_le O.toPMF _ 1 fun H => (h₂ H).2]⟩
  simpa only [add_zero] using avg_triple_split_le _ _ bad le_rfl (fun ⟨_, _, _⟩ =>
    habs_le _ _ (fun _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
      (fun _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩))
    (fun _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    fun ⟨a, skS, skV⟩ hnb => by
      rw [zero_add]
      have habs := abs_avg_plant_sub_blind_le O a (honestSliceKey g skS skV)
        (hfree a skS skV hnb) (saltedDvsPrfRealLoop g a skS skV B q none)
        (fun f => saltedDvsPrfIdealLoop a (skS • g) (skV • g) f B q none)
        (fun H f => run_saltedDvsPrfRealLoop_plant g a skS skV H f B q none)
      have hideal : ∑ H, (O.toPMF H).toReal * ∑ f : M → Tag, (uniformOracle M Tag f).toReal *
          Pr[(saltedDvsPrfIdealLoop a (skS • g) (skV • g) f B q none).run fun d => pure (H d)] =
          ∑ H, (O.toPMF H).toReal * Pr[(ProbOracleComp.sample ($ᵗ (M → Tag)) >>= fun f =>
            saltedDvsPrfIdealLoop a (skS • g) (skV • g) f B q none).run fun d => pure (H d)] :=
        Finset.sum_congr rfl fun H _ => congrArg _ (by
          simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
            uniformOracle])
      rwa [hideal] at habs

private theorem log_any_eq_zero_of_zero_queries {α : Type}
    (H : SaltedDVSDomain Salt G M → Tag)
    (prog : ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) α)
    (hp : prog.IsQueryBounded 0)
    (pred : SaltedDVSDomain Salt G M × Tag → Bool) :
    ProbComp.eval (((simulateState logHandler prog).run []).run (fun d => pure (H d)) >>=
      fun z => pure (List.any z.2 pred)) true = 0 := by
  rw [run_simulateState_logHandler_eq_runLog, ProbComp.eval_bind]
  have hmap : ((ProbComp.eval (prog.runLog fun d => pure (H d))).bind fun z =>
      ProbComp.eval (pure (List.any z.2 pred))) =
      (ProbComp.eval (prog.runLog fun d => pure (H d))).map fun z => List.any z.2 pred := by
    simp only [ProbComp.eval_pure]
    rfl
  rw [hmap]
  have hle := Probability.PMF.map_true_mono (ProbComp.eval (prog.runLog fun d => pure (H d)))
    (E := fun z => List.any z.2 pred) (F := fun _ => false) fun z hz htrue => by
      have hlen : List.length z.2 = 0 := Nat.le_zero.mp (hp.length_runLog_le _ z hz)
      have hnil : z.2 = [] := List.length_eq_zero_iff.mp hlen
      simp [hnil] at htrue
  exact le_antisymm (hle.trans_eq (by simp [PMF.map_apply])) bot_le

private theorem hit_fiber_le_extractCDH_succ
    [DecidableEq Salt] [AddCommGroup G] [DecidableEq G] [Module (ZMod qMod) G]
    [DecidableEq M] [DecidableEq Tag] {q T Q' : ℕ}
    (g : G) (H : SaltedDVSDomain Salt G M → Tag) (a : Salt) (skS skV : ZMod qMod) (f : M → Tag)
    {B : SaltedDvsOnline Salt G M Tag State} (hB : ∀ c, (B c).IsQueryBounded T)
    (hQ : (q + 1) * T = Q' + 1) :
    let prog := saltedDvsBlindExecLoop a (skS • g) (skV • g) f B q [] none
    let dhOf : SaltedDVSDomain Salt G M × Tag → G := fun ⟨⟨_, qk, _⟩, _⟩ => qk.dhKey
    ProbComp.eval ((((simulateState logHandler prog).run []).run fun d => pure (H d)) >>=
      fun z => pure (List.any z.2 fun e =>
        let (qa, qk, _) := e.1
        decide (qa = a ∧ qk = honestSliceKey g skS skV))) true ≤
    ((Q' + 1 : ℕ) : ℝ≥0∞) * ProbComp.eval ((((simulateState logHandler prog).run [] >>= fun z =>
      ProbOracleComp.sample ($ᵗ Fin (Q' + 1)) >>= fun i =>
        pure (decide ((List.map dhOf z.2).getD i.val 0 = (skS * skV) • g)))).run
      fun d => pure (H d)) true := by
  intro prog dhOf
  have hprog : prog.IsQueryBounded (Q' + 1) :=
    hQ ▸ isQueryBounded_saltedDvsBlindExecLoop a (skS • g) (skV • g) f hB q [] none
  simp only [run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  rw [run_simulateState_logHandler_eq_runLog]
  refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun z hz => ?_
  let dhs := List.map dhOf z.2
  by_cases hany : List.any z.2 (fun e =>
      let (qa, qk, _) := e.1
      decide (qa = a ∧ qk = honestSliceKey g skS skV)) = true
  · obtain ⟨⟨⟨qa, qk, qm⟩, r⟩, hmem, hpred⟩ := List.any_eq_true.mp hany
    simp only [decide_eq_true_eq] at hpred
    have hlen : dhs.length ≤ Q' + 1 := by
      simpa only [dhs, List.length_map] using hprog.length_runLog_le _ z hz
    have htake : (skS * skV) • g ∈ dhs.take (Q' + 1) := by
      rw [List.take_of_length_le hlen]
      exact List.mem_map.mpr ⟨((qa, qk, qm), r), hmem, congrArg SaltedDvsSliceKey.dhKey hpred.2⟩
    have hmap : ((PMF.uniformOfFintype (Fin (Q' + 1))).bind fun i =>
        PMF.pure (decide (dhs.getD i.val 0 = (skS * skV) • g))) =
        ((PMF.uniformOfFintype (Fin (Q' + 1))).map
          (fun i : Fin (Q' + 1) => dhs.getD i.val 0)).bind
          fun w => PMF.pure (decide (w = (skS * skV) • g)) := by
      rw [PMF.bind_map]
      rfl
    rw [hany, PMF.pure_apply_self, hmap, Probability.PMF.bind_pure_decide_eq_apply_true']
    exact le_trans (ge_of_eq (ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero Q'))
      (ENNReal.natCast_ne_top _)))
      (mul_le_mul_right (Probability.PMF.inv_le_map_uniformOfFintype_getD 0 htake) _)
  · have hf : List.any z.2 (fun e =>
        let (qa, qk, _) := e.1
        decide (qa = a ∧ qk = honestSliceKey g skS skV)) = false :=
      Bool.eq_false_iff.mpr hany
    rw [hf, PMF.pure_apply]
    simp only [Bool.true_eq_false, ↓reduceIte]
    exact bot_le

private theorem card_badSalts_div_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [NeZero qMod] {P : ℕ} (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P) :
    ((((Finset.image Prod.fst O.fixed) ×ˢ
        (Finset.univ : Finset (ZMod qMod × ZMod qMod))).card : ℝ) /
      ((Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2)) ≤ (P : ℝ) / (Fintype.card Salt : ℝ) := by
  have hq_pos : (0 : ℝ) < (qMod : ℝ) := by exact_mod_cast NeZero.pos qMod
  have hS_pos : (0 : ℝ) < (Fintype.card Salt : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Salt)
  have hc : ((Finset.image Prod.fst O.fixed) ×ˢ
      (Finset.univ : Finset (ZMod qMod × ZMod qMod))).card ≤ P * qMod ^ 2 := by
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
    exact Nat.mul_le_mul_right _ (Finset.card_image_le.trans O.card_le)
  refine (div_le_div_of_nonneg_right
    (by exact_mod_cast hc : _ ≤ (P : ℝ) * (qMod : ℝ) ^ 2) (by positivity)).trans_eq ?_
  field_simp [hq_pos.ne', hS_pos.ne']

end Helpers

/-! ### Public `(P, T)`-`BF-ROM` Unforgeability and Pseudorandomness Bounds -/

section PublicBFROM

variable {Salt G M Tag State : Type} {qMod : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod qMod) G] [NeZero qMod]
  [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag]

/-- **BF-ROM Salted SDVS Adaptive Third-Party EUF-CMA Bound (arbitrary generator `g`).**
Valid unconditionally at all boundaries `P = 0`, `q = 0`, `T = 0`, and `|Salt| = 1`. -/
public theorem bfrom_saltedDvsEuf_le [DecidableEq Tag] {P q : ℕ} (g : G)
    (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P)
    (B : SaltedDvsOnline Salt G M Tag State) :
    (Game.succProbability (bfromGame O (saltedDvsEufExperiment qMod g q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        1 / (Fintype.card Tag : ℝ) +
        (Game.succProbability (bfromGame O (saltedDvsHitExperiment qMod g q) B) : ℝ) := by
  let bad := (Finset.image Prod.fst O.fixed) ×ˢ (Finset.univ : Finset (ZMod qMod × ZMod qMod))
  have hbd := bfrom_euf_of_bad_le g q O B bad fun a skS skV hnb m hm =>
    hnb (Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(a, honestSliceKey g skS skV, m), hm, rfl⟩,
      Finset.mem_univ _⟩)
  linarith [card_badSalts_div_le (qMod := qMod) O]

/-- **BF-ROM Salted SDVS Adaptive Third-Party EUF-CMA Bound (injective `k -> k smul g`).**
Charges fixed slices at `P / (|Salt| * qMod ^ 2)`. Valid unconditionally at all boundaries
`P = 0`, `q = 0`, `T = 0`, and `|Salt| = 1`. -/
public theorem bfrom_saltedDvsEuf_le_of_injective [DecidableEq Tag] {P q : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod qMod => k • g))
    (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P)
    (B : SaltedDvsOnline Salt G M Tag State) :
    (Game.succProbability (bfromGame O (saltedDvsEufExperiment qMod g q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2) +
        1 / (Fintype.card Tag : ℝ) +
        (Game.succProbability (bfromGame O (saltedDvsHitExperiment qMod g q) B) : ℝ) := by
  let bad := Finset.univ.filter fun t : Salt × ZMod qMod × ZMod qMod =>
    let (a, skS, skV) := t
    (a, skS • g, skV • g) ∈ Finset.image (fun (a', k', _) => (a', k'.pkSigner, k'.pkVerifier))
      O.fixed
  have hbd := bfrom_euf_of_bad_le g q O B bad fun a skS skV hnb m hm =>
    hnb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_image.mpr ⟨(a, honestSliceKey g skS skV, m), hm, rfl⟩⟩)
  have hcard : (bad.card : ℝ) / ((Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_badTriples_le g hg O) (by positivity)
  linarith

/-- **BF-ROM Salted SDVS Adaptive Strong Pseudorandomness Bound (arbitrary generator `g`).**
Valid unconditionally at all boundaries `P = 0`, `q = 0`, `T = 0`, and `|Salt| = 1`. -/
public theorem bfrom_saltedDvsPrf_le {P q : ℕ} (g : G)
    (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P)
    (B : SaltedDvsPrfOnline Salt G M Tag State) :
    (Game.advantage (bfromGame O (saltedDvsPrfRealExperiment qMod g q) B)
      (bfromGame O (saltedDvsPrfIdealExperiment qMod g q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (Game.succProbability (bfromGame O (saltedDvsPrfHitExperiment qMod g q) B) : ℝ) := by
  let bad := (Finset.image Prod.fst O.fixed) ×ˢ (Finset.univ : Finset (ZMod qMod × ZMod qMod))
  have hbd := bfrom_prf_of_bad_le g q O B bad fun a skS skV hnb m hm =>
    hnb (Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(a, honestSliceKey g skS skV, m), hm, rfl⟩,
      Finset.mem_univ _⟩)
  linarith [card_badSalts_div_le (qMod := qMod) O]

/-- **BF-ROM Salted SDVS Adaptive Strong Pseudorandomness Bound (injective `k -> k smul g`).**
Valid unconditionally at all boundaries `P = 0`, `q = 0`, `T = 0`, and `|Salt| = 1`. -/
public theorem bfrom_saltedDvsPrf_le_of_injective {P q : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod qMod => k • g))
    (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P)
    (B : SaltedDvsPrfOnline Salt G M Tag State) :
    (Game.advantage (bfromGame O (saltedDvsPrfRealExperiment qMod g q) B)
      (bfromGame O (saltedDvsPrfIdealExperiment qMod g q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2) +
        (Game.succProbability (bfromGame O (saltedDvsPrfHitExperiment qMod g q) B) : ℝ) := by
  let bad := Finset.univ.filter fun t : Salt × ZMod qMod × ZMod qMod =>
    let (a, skS, skV) := t
    (a, skS • g, skV • g) ∈ Finset.image (fun (a', k', _) => (a', k'.pkSigner, k'.pkVerifier))
      O.fixed
  have hbd := bfrom_prf_of_bad_le g q O B bad fun a skS skV hnb m hm =>
    hnb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_image.mpr ⟨(a, honestSliceKey g skS skV, m), hm, rfl⟩⟩)
  have hcard : (bad.card : ℝ) / ((Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_badTriples_le g hg O) (by positivity)
  linarith

/-! ### Zero-RO-Query Hit Vanishing and Black-Box CDH Query-Extraction Bridge -/

/-- Any `0`-RO-query online EUF-CMA adversary has zero DH-slice hitting probability. -/
public theorem succProbability_saltedDvsHitExperiment_eq_zero_of_zero_queries
    [DecidableEq Tag] {P q : ℕ} (g : G)
    (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P)
    {B : SaltedDvsOnline Salt G M Tag State} (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.succProbability (bfromGame O (saltedDvsHitExperiment qMod g q) B) = 0 := by
  have htrue : bfromGame O (saltedDvsHitExperiment qMod g q) B true = 0 := by
    simp only [bfromGame, evalAgainstOracle, saltedDvsHitExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun H => mul_eq_zero_of_right _ <|
      tsum_eq_zero_iff.mpr fun a => mul_eq_zero_of_right _ <|
        tsum_eq_zero_iff.mpr fun skS => mul_eq_zero_of_right _ <|
          tsum_eq_zero_iff.mpr fun skV => mul_eq_zero_of_right _ <|
            tsum_eq_zero_iff.mpr fun f => mul_eq_zero_of_right _ ?_
    have hloop := isQueryBounded_saltedDvsBlindExecLoop a (skS • g) (skV • g) f hB q [] none
    rw [Nat.mul_zero] at hloop
    simpa only [run_bind, run_pure, ProbComp.eval_bind, PMF.bind_apply] using
      log_any_eq_zero_of_zero_queries H _ hloop fun e =>
        let (qa, qk, _) := e.1
        decide (qa = a ∧ qk = honestSliceKey g skS skV)
  exact NNReal.coe_injective (by simp [Game.coe_succProbability, htrue])

/-- Any `0`-RO-query online strong-DVS PRF adversary has zero DH-slice hitting probability. -/
public theorem succProbability_saltedDvsPrfHitExperiment_eq_zero_of_zero_queries
    {P q : ℕ} (g : G)
    (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P)
    {B : SaltedDvsPrfOnline Salt G M Tag State} (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.succProbability (bfromGame O (saltedDvsPrfHitExperiment qMod g q) B) = 0 := by
  have htrue : bfromGame O (saltedDvsPrfHitExperiment qMod g q) B true = 0 := by
    simp only [bfromGame, evalAgainstOracle, saltedDvsPrfHitExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun H => mul_eq_zero_of_right _ <|
      tsum_eq_zero_iff.mpr fun a => mul_eq_zero_of_right _ <|
        tsum_eq_zero_iff.mpr fun skS => mul_eq_zero_of_right _ <|
          tsum_eq_zero_iff.mpr fun skV => mul_eq_zero_of_right _ <|
            tsum_eq_zero_iff.mpr fun f => mul_eq_zero_of_right _ ?_
    have hloop := isQueryBounded_saltedDvsPrfIdealLoop a (skS • g) (skV • g) f hB q none
    rw [Nat.mul_zero] at hloop
    simpa only [run_bind, run_pure, ProbComp.eval_bind, PMF.bind_apply] using
      log_any_eq_zero_of_zero_queries H _ hloop fun e =>
        let (qa, qk, _) := e.1
        decide (qa = a ∧ qk = honestSliceKey g skS skV)
  exact NNReal.coe_injective (by simp [Game.coe_succProbability, htrue])

/-- **Black-Box CDH Query-Extraction Bridge.** For any per-round `T`-query EUF-CMA adversary `B`,
hitting the hidden DH slice `(a, honestSliceKey g skS skV)` has probability at most `((q + 1) * T)`
times the probability that `saltedDvsExtractCDHExperiment` outputs `(skS * skV) smul g`. -/
public theorem bfrom_saltedDvsHit_le_extractCDH [DecidableEq Tag] {P q T : ℕ} (g : G)
    (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P)
    (B : SaltedDvsOnline Salt G M Tag State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedDvsHitExperiment qMod g q) B) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) *
        (Game.succProbability (bfromGame O (saltedDvsExtractCDHExperiment qMod g q T) B) : ℝ) := by
  have henn : bfromGame O (saltedDvsHitExperiment qMod g q) B true ≤
      (((q + 1) * T : ℕ) : ℝ≥0∞) *
        bfromGame O (saltedDvsExtractCDHExperiment qMod g q T) B true := by
    cases hQ : (q + 1) * T with
    | zero =>
      have hT0 : T = 0 := (Nat.mul_eq_zero.mp hQ).resolve_left (Nat.succ_ne_zero q)
      subst hT0
      have hz := succProbability_saltedDvsHitExperiment_eq_zero_of_zero_queries
        (qMod := qMod) (q := q) g O hB
      have ht : bfromGame O (saltedDvsHitExperiment qMod g q) B true = 0 := by
        have h1 : (bfromGame O (saltedDvsHitExperiment qMod g q) B true).toReal = 0 := by
          simpa only [Game.coe_succProbability, NNReal.coe_zero] using congrArg NNReal.toReal hz
        exact (ENNReal.toReal_eq_zero_iff _).mp h1 |>.resolve_right (PMF.apply_ne_top _ _)
      rw [ht]
      exact bot_le
    | succ Q' =>
      simp only [bfromGame, evalAgainstOracle, saltedDvsHitExperiment,
        saltedDvsExtractCDHExperiment, run_bind, run_sample, ProbComp.eval_bind,
        ProbComp.eval_uniform]
      refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support O.toPMF fun H _ =>
        Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun a _ =>
          Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun skS _ =>
            Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun skV _ =>
              Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun f _ => ?_
      rw [hQ]
      simpa only [run_bind, run_pure, ProbComp.eval_bind] using
        hit_fiber_le_extractCDH_succ (q := q) g H a skS skV f hB hQ
  rw [Game.coe_succProbability, Game.coe_succProbability]
  exact (ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) henn).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast])

/-- **BF-ROM Salted SDVS Adaptive EUF-CMA Bound (CDH extraction form, arbitrary `g`).** -/
public theorem bfrom_saltedDvsEuf_le_cdh [DecidableEq Tag] {P q T : ℕ} (g : G)
    (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P)
    (B : SaltedDvsOnline Salt G M Tag State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedDvsEufExperiment qMod g q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        1 / (Fintype.card Tag : ℝ) +
        (((q + 1) * T : ℕ) : ℝ) *
          (Game.succProbability
            (bfromGame O (saltedDvsExtractCDHExperiment qMod g q T) B) : ℝ) :=
  (bfrom_saltedDvsEuf_le g O B).trans
    (add_le_add le_rfl (bfrom_saltedDvsHit_le_extractCDH g O B hB))

/-- **BF-ROM Salted SDVS Adaptive EUF-CMA Bound (CDH extraction form,
injective `k -> k smul g`).** -/
public theorem bfrom_saltedDvsEuf_le_cdh_of_injective [DecidableEq Tag] {P q T : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod qMod => k • g))
    (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P)
    (B : SaltedDvsOnline Salt G M Tag State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedDvsEufExperiment qMod g q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2) +
        1 / (Fintype.card Tag : ℝ) +
        (((q + 1) * T : ℕ) : ℝ) *
          (Game.succProbability
            (bfromGame O (saltedDvsExtractCDHExperiment qMod g q T) B) : ℝ) :=
  (bfrom_saltedDvsEuf_le_of_injective g hg O B).trans
    (add_le_add le_rfl (bfrom_saltedDvsHit_le_extractCDH g O B hB))

end PublicBFROM

end Cslib.Crypto.AIROM.SaltedDVS
