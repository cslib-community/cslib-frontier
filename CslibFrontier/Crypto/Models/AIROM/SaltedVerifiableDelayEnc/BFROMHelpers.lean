/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.LazyUnlock
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Oracle.RunProb
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Helper Lemmas for `(P, T)`-`BF-ROM` Salted Verifiable Delay Encryption

Shared `badSalts`, stage-1 latch hit-probability (`stage1HitProb`), and `PMF` summation helpers
used by `BFROMStage`, `BFROM`, and `BFROMQuery`.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc

open Cslib.Probability Cslib.ProbOracleComp Cslib.OracleComp
open scoped NNReal Probability

section Helpers

variable {Salt X State : Type} {mLen d : ℕ}

/-- Salts touched by the fixed entries of bit-fixing oracle `O`. -/
public def badSalts [DecidableEq Salt] {P : ℕ}
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P) : Finset Salt :=
  O.fixed.image Prod.fst

public theorem card_badSalts_le [DecidableEq Salt] {P : ℕ}
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P) :
    (badSalts O).card ≤ P :=
  Finset.card_image_le.trans O.card_le

public theorem not_mem_badSalts_free [DecidableEq Salt] {P : ℕ}
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P) {a : Salt}
    (ha : a ∉ badSalts O) : ∀ q ∈ O.fixed, q.1 ≠ a := fun q hq he =>
  ha (Finset.mem_image.mpr ⟨q, hq, he⟩)

/-- Stage-1 probability that `B none` queries any domain point under salt `a`. -/
@[expose] public noncomputable def stage1HitProb [DecidableEq Salt]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt)
    (B : VdeOnline Salt X State mLen d) : ℝ :=
  predHitProb H (fun q => decide (q.1 = a)) (B none >>= fun _ => pure false)

public theorem abs_run_stage1_plantChain_sub_le [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt)
    (x : Fin (d + 1) → X) (y : BitString mLen)
    (B : VdeOnline Salt X State mLen d)
    (cont : (((BitString mLen × BitString mLen) × State) ⊕ Bool) → PMF Bool) :
    |((ProbComp.eval ((B none).run fun q => pure (plantChain H a x y q))).bind cont true).toReal -
        ((ProbComp.eval ((B none).run fun q => pure (H q))).bind cont true).toReal| ≤
      stage1HitProb H a B := by
  let pred : VdeDomain Salt X d → Bool := fun q => decide (q.1 = a)
  have hiub := identicalUntilBad_latchHandler
    (fun q => PMF.pure (plantChain H a x y q)) (fun q => PMF.pure (H q))
    (fun q _ => pred q) fun q _ hq => by
      simp only [pred, decide_eq_false_iff_not] at hq
      rw [plantChain_apply_of_ne_salt H a x y hq]
  have hdiff := hiub.abs_sub_le (B none) false (fun z => cont z.1) true
  have hfst (K : VdeDomain Salt X d → VdeRange X mLen) :
      ((runWith (latchHandler (fun q => PMF.pure (K q)) (fun q _ => pred q)) (B none)
          false).bind fun z => cont z.1) =
        (ProbComp.eval ((B none).run fun q => pure (K q))).bind cont := by
    rw [show ((runWith (latchHandler (fun q => PMF.pure (K q)) (fun q _ => pred q)) (B none)
          false).bind fun z => cont z.1) =
        ((runWith (latchHandler (fun q => PMF.pure (K q)) (fun q _ => pred q)) (B none)
          false).map Prod.fst).bind cont from by simp [PMF.bind_map, Function.comp_def],
      runWith_latchHandler_map_fst, eval_run]
    simp [OracleComp.interpret]
  rw [hfst, hfst, hiub.bad_eq (B none) false] at hdiff
  refine hdiff.trans_eq ?_
  unfold stage1HitProb predHitProb
  have hmap : (runWith (latchHandler (fun q => PMF.pure (H q)) (fun q _ => pred q))
        (B none >>= fun _ => pure false) false).map (fun z => ((), z.2)) =
      (runWith (latchHandler (fun q => PMF.pure (H q)) (fun q _ => pred q))
        (B none) false).map (fun z => ((), z.2)) := by
    have hcomp : runWith (latchHandler (fun q => PMF.pure (H q)) (fun q _ => pred q))
          (B none >>= fun _ => pure false) false =
        (runWith (latchHandler (fun q => PMF.pure (H q)) (fun q _ => pred q))
          (B none) false).map (Prod.map (fun _ => false) id) := by
      rw [ProbOracleComp.runWith_bind]
      simp only [ProbOracleComp.runWith_pure]
      rfl
    rw [hcomp, PMF.map_comp]
    rfl
  have hmeas (α : Type) (μ : PMF (α × Bool)) :
      μ.toOuterMeasure {z | z.2 = true} =
        (μ.map fun z => ((), z.2)).toOuterMeasure {z | z.2 = true} := by
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  exact congrArg ENNReal.toReal ((hmeas _ _).trans (by rw [← hmap, ← hmeas]))

public theorem sum_stage1HitProb_le [Fintype Salt] [DecidableEq Salt]
    (H : VdeDomain Salt X d → VdeRange X mLen)
    {B : VdeOnline Salt X State mLen d}
    {T₁ : ℕ} (hp : (B none).IsQueryBounded T₁) :
    ∑ a : Salt, stage1HitProb H a B ≤ (T₁ : ℝ) := by
  let pBool : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) Bool :=
    B none >>= fun _ => pure false
  have hpBool : pBool.IsQueryBounded T₁ :=
    (hp.bind fun _ => .pure false 0).mono (by omega)
  have hpred : ∀ a : Salt,
      (fun q : VdeDomain Salt X d => decide ((some q.1 : Option Salt) = some a)) =
        fun q => decide (q.1 = a) := fun a => by funext q; simp
  simpa only [stage1HitProb, pBool, hpred] using sum_predHitProb_le H (fun q => some q.1) hpBool

public theorem pmf_toReal_le_one {α : Type} (μ : PMF α) (a : α) : (μ a).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using μ.coe_le_one a)

public theorem tsum_pmf_mul_sum {α β : Type} [Fintype β] (μ : PMF α) (f : α → β → ℝ) {C : ℝ}
    (hf : ∀ a b, 0 ≤ f a b ∧ f a b ≤ C) :
    ∑ b : β, ∑' a : α, (μ a).toReal * f a b = ∑' a : α, (μ a).toReal * ∑ b : β, f a b := by
  have hsum : ∀ b : β, Summable fun a : α => (μ a).toReal * f a b := fun b =>
    Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (hf a b).1)
      (fun a => mul_le_mul_of_nonneg_left (hf a b).2 ENNReal.toReal_nonneg)
      ((Probability.PMF.summable_toReal μ).mul_right C)
  rw [← Summable.tsum_finsetSum fun b _ => hsum b]
  exact tsum_congr fun a => (Finset.mul_sum _ _ _).symm

public theorem tsum_pmf_mul_le {α : Type} (μ : PMF α) (f : α → ℝ) {C : ℝ}
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ C) :
    ∑' a : α, (μ a).toReal * f a ≤ C := by
  have hs1 : Summable fun a : α => (μ a).toReal * f a :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (hf a).1)
      (fun a => mul_le_mul_of_nonneg_left (hf a).2 ENNReal.toReal_nonneg)
      ((Probability.PMF.summable_toReal μ).mul_right C)
  exact (hs1.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hf a).2 ENNReal.toReal_nonneg)
    ((Probability.PMF.summable_toReal μ).mul_right C)).trans_eq <| by
    rw [tsum_mul_right, Probability.PMF.tsum_toReal, one_mul]

public theorem abs_tsum_pmf_sub_le {α : Type} (μ : PMF α) (f g : α → ℝ) {C : ℝ}
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (hg : ∀ a, 0 ≤ g a ∧ g a ≤ 1)
    (hfg : ∀ a, |f a - g a| ≤ C) :
    |(∑' a : α, (μ a).toReal * f a) - (∑' a : α, (μ a).toReal * g a)| ≤ C := by
  have hsf : Summable fun a : α => (μ a).toReal * f a :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (hf a).1)
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (hf a).2)
      (Probability.PMF.summable_toReal μ)
  have hsg : Summable fun a : α => (μ a).toReal * g a :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (hg a).1)
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (hg a).2)
      (Probability.PMF.summable_toReal μ)
  have hsn : Summable fun a : α => ‖(μ a).toReal * (f a - g a)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
      ((Probability.PMF.summable_toReal μ).mul_right C)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hfg a) ENNReal.toReal_nonneg
  have hsub : (∑' a : α, (μ a).toReal * f a) - (∑' a : α, (μ a).toReal * g a) =
      ∑' a : α, (μ a).toReal * (f a - g a) := by
    rw [← hsf.tsum_sub hsg]
    exact tsum_congr fun _ => by ring
  rw [hsub, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  refine (hsn.tsum_le_tsum (fun a => ?_)
    ((Probability.PMF.summable_toReal μ).mul_right C)).trans_eq ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hfg a) ENNReal.toReal_nonneg
  · rw [tsum_mul_right, Probability.PMF.tsum_toReal, one_mul]

end Helpers

end Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc
