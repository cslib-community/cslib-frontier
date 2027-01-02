/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.LazyUnlock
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

/-- Uniform average bound for differences over a nonempty finite type. -/
public theorem abs_avg_sub_le {α : Type} [Fintype α] [Nonempty α]
    (f g : α → ℝ) {C : ℝ} (h : ∀ a, |f a - g a| ≤ C) :
    |(Fintype.card α : ℝ)⁻¹ * ∑ a : α, f a - (Fintype.card α : ℝ)⁻¹ * ∑ a : α, g a| ≤ C := by
  have hA : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hA.le)]
  exact (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_card_nsmul Finset.univ _ C fun a _ => h a))
    (inv_nonneg.mpr hA.le)).trans_eq
      (by rw [nsmul_eq_mul, Finset.card_univ, inv_mul_cancel_left₀ hA.ne'])

/-- Uniform average of a `[0, 1]`-valued function over two finite types lies in `[0, 1]`. -/
public theorem avg2_mem_Icc {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α → β → ℝ) (hf : ∀ a b, 0 ≤ f a b ∧ f a b ≤ 1) :
    0 ≤ (Fintype.card α : ℝ)⁻¹ * ∑ a : α, (Fintype.card β : ℝ)⁻¹ * ∑ b : β, f a b ∧
      (Fintype.card α : ℝ)⁻¹ * ∑ a : α, (Fintype.card β : ℝ)⁻¹ * ∑ b : β, f a b ≤ 1 := by
  have h1 : ∀ a, 0 ≤ (Fintype.card β : ℝ)⁻¹ * ∑ b : β, f a b ∧
      (Fintype.card β : ℝ)⁻¹ * ∑ b : β, f a b ≤ 1 := fun a =>
    ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun b _ => (hf a b).1),
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_card_nsmul Finset.univ _ 1 fun b _ => (hf a b).2)
        (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by
          have hB : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos (α := β)
          simp [hB.ne'])⟩
  exact ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun a _ => (h1 a).1),
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_card_nsmul Finset.univ _ 1 fun a _ => (h1 a).2)
      (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by
        have hA : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
        simp [hA.ne'])⟩

/-- Pulls a uniform sample out of the `Sum.inl` branch of a two-stage `B none` match. -/
public theorem eval_match_sample_eq_avg {γ : Type} [Fintype γ] [Nonempty γ]
    (H : VdeDomain Salt X d → VdeRange X mLen)
    (B : VdeOnline Salt X State mLen d)
    (f : ((BitString mLen × BitString mLen) × State) → γ →
      ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) Bool) :
    Pr[(do
      match ← B none with
      | .inr b => pure b
      | .inl p =>
        let g ← ProbOracleComp.sample ($ᵗ γ)
        f p g).run fun q => pure (H q)] =
      (Fintype.card γ : ℝ)⁻¹ * ∑ g : γ,
        (((ProbComp.eval ((B none).run fun q => pure (H q))).bind fun r =>
          match r with
          | .inr b => PMF.pure b
          | .inl p => ProbComp.eval ((f p g).run fun q => pure (H q))) true).toReal := by
  have hG : (0 : ℝ) < Fintype.card γ := by exact_mod_cast Fintype.card_pos (α := γ)
  rw [run_bind, ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum]
  have hrew : ∀ r : ((BitString mLen × BitString mLen) × State) ⊕ Bool,
      (((match r with
          | Sum.inr b => pure b
          | Sum.inl p => do let g ← ProbOracleComp.sample ($ᵗ γ); f p g).run
            fun q => pure (H q)).eval true).toReal =
        (Fintype.card γ : ℝ)⁻¹ * ∑ g : γ,
          ((match r with
            | Sum.inr b => PMF.pure b
            | Sum.inl p => ProbComp.eval ((f p g).run fun q => pure (H q))) true).toReal := by
    intro r
    cases r with
    | inr b =>
      simp only [run_pure, ProbComp.eval_pure, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        inv_mul_cancel_left₀ hG.ne']
    | inl p =>
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
        Probability.PMF.bind_apply_toReal, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
        div_eq_inv_mul]
  refine (tsum_congr fun r => congrArg ((((B none).run fun q => pure (H q)).eval r).toReal * ·)
    (hrew r)).trans ?_
  rw [show (∑' r, _ * ((Fintype.card γ : ℝ)⁻¹ * _)) =
      (Fintype.card γ : ℝ)⁻¹ * ∑' r, _ * ∑ g : γ, _ from by
    rw [← tsum_mul_left]; exact tsum_congr fun _ => by ring]
  rw [← tsum_pmf_mul_sum (C := 1) _ _ fun _ _ => ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩]
  exact congrArg ((Fintype.card γ : ℝ)⁻¹ * ·)
    (Finset.sum_congr rfl fun _ _ => (Probability.PMF.bind_apply_toReal_tsum _ _ _).symm)

/-- Rewrites a `bfromGame` probability with a uniform salt sampled in the `Sum.inl` branch. -/
public theorem prob_bfrom_match_eq [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] {P : ℕ}
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (B : VdeOnline Salt X State mLen d)
    (f : ((BitString mLen × BitString mLen) × State) → Salt →
      ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) Bool) :
    Pr[bfromGame O (fun B' => do
      match ← B' none with
      | .inr b => pure b
      | .inl p => let a ← ProbOracleComp.sample ($ᵗ Salt); f p a) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
        (((ProbComp.eval ((B none).run fun q => pure (H q))).bind fun r =>
          match r with
          | .inr b => PMF.pure b
          | .inl p => ProbComp.eval ((f p a).run fun q => pure (H q))) true).toReal := by
  rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [eval_match_sample_eq_avg _ B f,
    mul_left_comm (O.toPMF _).toReal (Fintype.card Salt : ℝ)⁻¹, ← Finset.mul_sum]
  exact congrArg _ (by simp_rw [Finset.mul_sum]; exact Finset.sum_comm)

/-- Rearranges the `sum_toReal_plantChain_eq` sum to average over `H` outside `(y, tail)`. -/
public theorem sum_plantChain_swap [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] {P : ℕ}
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (a : Salt) (x0 : X)
    (ψ : (Fin (d + 1) → X) → BitString mLen → (VdeDomain Salt X d → VdeRange X mLen) → ℝ) :
    ((Fintype.card X ^ d * Fintype.card (BitString mLen) : ℝ)⁻¹) *
        ∑ tail : Fin d → X, ∑ y : BitString mLen, ∑ H, (O.toPMF H).toReal *
          ψ (chainVec x0 tail) y (plantChain H a (chainVec x0 tail) y) =
      ∑ H, (O.toPMF H).toReal * ((Fintype.card (BitString mLen) : ℝ)⁻¹ *
        ∑ y : BitString mLen, (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
          ψ (chainVec x0 tail) y (plantChain H a (chainVec x0 tail) y)) := by
  have hcast : ((Fintype.card X ^ d * Fintype.card (BitString mLen) : ℝ)⁻¹) =
      (Fintype.card (BitString mLen) : ℝ)⁻¹ * (Fintype.card (Fin d → X) : ℝ)⁻¹ := by
    simp [mul_inv_rev]
  have hswap : ∑ tail : Fin d → X, ∑ y : BitString mLen, ∑ H, (O.toPMF H).toReal *
        ψ (chainVec x0 tail) y (plantChain H a (chainVec x0 tail) y) =
      ∑ H, (O.toPMF H).toReal * ∑ y : BitString mLen, ∑ tail : Fin d → X,
        ψ (chainVec x0 tail) y (plantChain H a (chainVec x0 tail) y) := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d → X)))]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun H _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
  rw [hcast, hswap, Finset.mul_sum]
  exact Finset.sum_congr rfl fun H _ => by simp_rw [← Finset.mul_sum]; ring

/-- Rewrites a `O.toPMF`-weighted expectation on an unfixed salt to average over `(y, tail)`. -/
public theorem sum_toReal_plantChain_avg_eq [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] {P : ℕ}
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    {a : Salt} (ha : a ∉ badSalts O) (x0 : X)
    (ψ : (Fin (d + 1) → X) → BitString mLen → (VdeDomain Salt X d → VdeRange X mLen) → ℝ) :
    ∑ H, (O.toPMF H).toReal *
        ψ (vdeEvalProof H a x0) (vdeH2 H a (vdeChain H a x0 d le_rfl)) H =
      ∑ H, (O.toPMF H).toReal * ((Fintype.card (BitString mLen) : ℝ)⁻¹ *
        ∑ y : BitString mLen, (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
          ψ (chainVec x0 tail) y (plantChain H a (chainVec x0 tail) y)) :=
  (sum_toReal_plantChain_eq O (not_mem_badSalts_free O ha) x0 ψ).trans
    (sum_plantChain_swap O a x0 ψ)

/-- Swaps a `PMF` expectation inside a double finite uniform average. -/
public theorem avg2_tsum_pmf_mul {α β γ : Type} [Fintype β] [Fintype γ]
    (μ : PMF α) (g : α → β → γ → ℝ) (hg : ∀ a b c, 0 ≤ g a b c ∧ g a b c ≤ 1) :
    (Fintype.card β : ℝ)⁻¹ * ∑ b : β, (Fintype.card γ : ℝ)⁻¹ * ∑ c : γ,
        ∑' a : α, (μ a).toReal * g a b c =
      ∑' a : α, (μ a).toReal *
        ((Fintype.card β : ℝ)⁻¹ * ∑ b : β, (Fintype.card γ : ℝ)⁻¹ * ∑ c : γ, g a b c) := by
  have hinner : ∀ b, ∑ c : γ, ∑' a : α, (μ a).toReal * g a b c =
      ∑' a : α, (μ a).toReal * ∑ c : γ, g a b c := fun b =>
    tsum_pmf_mul_sum (C := 1) μ (fun a c => g a b c) (fun a c => hg a b c)
  simp_rw [hinner]
  have hmid : ∀ b, (Fintype.card γ : ℝ)⁻¹ * ∑' a : α, (μ a).toReal * ∑ c : γ, g a b c =
      ∑' a : α, (μ a).toReal * ((Fintype.card γ : ℝ)⁻¹ * ∑ c : γ, g a b c) := fun b => by
    rw [← tsum_mul_left]; exact tsum_congr fun _ => by ring
  simp_rw [hmid]
  rw [tsum_pmf_mul_sum (C := (Fintype.card γ : ℝ)⁻¹ * (Fintype.card γ : ℝ)) μ
    (fun a b => (Fintype.card γ : ℝ)⁻¹ * ∑ c : γ, g a b c)
    (fun a b => ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun c _ => (hg a b c).1),
      mul_le_mul_of_nonneg_left
        ((Finset.sum_le_card_nsmul Finset.univ _ 1 fun c _ => (hg a b c).2).trans_eq (by simp))
        (inv_nonneg.mpr (Nat.cast_nonneg _))⟩),
    ← tsum_mul_left]
  exact tsum_congr fun _ => by ring

/-- Evaluates a nested double uniform `PMF.bind` at `c` as a swapped double average. -/
public theorem bind_uniform2_swap_toReal {α β γ : Type}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α → β → PMF γ) (c : γ) :
    (((PMF.uniformOfFintype α).bind fun a =>
        (PMF.uniformOfFintype β).bind fun b => f a b) c).toReal =
      (Fintype.card β : ℝ)⁻¹ * ∑ b : β, (Fintype.card α : ℝ)⁻¹ * ∑ a : α, (f a b c).toReal := by
  simp_rw [Probability.PMF.bind_apply_toReal,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Helpers

end Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc
