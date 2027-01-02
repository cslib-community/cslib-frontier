/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.BFROMStage
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Unconditional `(P, T)`-`BF-ROM` Pre-Depth-`d` Security for Salted Verifiable Delay Encryption

Proves unconditional `(P, T)`-`BF-ROM` bounds (zero computational assumptions, no collision term,
no factor of `d`) for salted random-oracle verifiable delay encryption.

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.bfrom_saltedVdeLR_le`
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.bfrom_saltedVdeRealIdeal_le`
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc

open Cslib.Probability Cslib.ProbOracleComp Cslib.OracleComp
open scoped NNReal Probability

section IdealHelpers

variable {Salt X State : Type} {mLen d : ℕ}

private theorem idealSaltProb_eq_saltExp_avg [Fintype X] [Nonempty X]
    (B : VdeOnline Salt X State mLen d) (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) :
    idealSaltProb B H a =
      (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ m : BitString mLen,
        saltExpProb (fun _ => m) B H a := by
  have hM : (0 : ℝ) < Fintype.card (BitString mLen) := by exact_mod_cast Fintype.card_pos
  have hI := eval_match_sample_eq_avg H B fun p x0 => do
    let r ← ProbOracleComp.sample ($ᵗ BitString mLen)
    saltedVdeStage2 B p.2 ⟨a, x0, r⟩
  have hmatch : idealSaltProb B H a = Pr[(do
      match ← B none with
      | .inr b => pure b
      | .inl p => do
        let g ← ProbOracleComp.sample ($ᵗ X)
        let r ← ProbOracleComp.sample ($ᵗ BitString mLen)
        saltedVdeStage2 B p.2 ⟨a, g, r⟩).run fun q => pure (H q)] := by
    unfold idealSaltProb
    congr 4
    exact congrArg (B none >>= ·) (funext fun r => by rcases r with ⟨⟨_, _⟩, _⟩ | _ <;> rfl)
  rw [hmatch]
  refine hI.trans ?_
  symm
  simp_rw [saltExpProb_eq_x0_avg _ B H a, ← Finset.mul_sum]
  rw [mul_left_comm, Finset.sum_comm]
  symm
  refine congrArg ((Fintype.card X : ℝ)⁻¹ * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  let μ₁ := ProbComp.eval ((B none).run fun q => pure (H q))
  rw [Probability.PMF.bind_apply_toReal_tsum]
  simp_rw [Probability.PMF.bind_apply_toReal_tsum]
  rw [tsum_pmf_mul_sum (C := 1) μ₁ _ fun _ _ =>
      ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩,
    ← tsum_mul_left]
  refine tsum_congr fun r => ?_
  cases r with
  | inr _ =>
    dsimp only [μ₁]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hM.ne']
  | inl p =>
    dsimp only [μ₁]
    rw [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      Probability.PMF.bind_apply_toReal, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
      div_eq_inv_mul, mul_left_comm]
    congr 2
    exact (Equiv.sum_comp (Equiv.addRight (vdeH2 H a (vdeChain H a x0 d le_rfl))) fun c =>
      Pr[(saltedVdeStage2 B p.2 ⟨a, x0, c⟩).run fun q => pure (H q)]).symm

private theorem abs_avg_idealSalt_sub_stubMid_le [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] {P T₂ : ℕ}
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (B : VdeOnline Salt X State mLen d)
    (hT₂ : ∀ st ct, (B (some (st, ct))).IsQueryBounded T₂) (hTd : T₂ ≤ d)
    {a : Salt} (ha : a ∉ badSalts O) :
    |∑ H, (O.toPMF H).toReal * (idealSaltProb B H a - stubMidProb B H a)| ≤
      ∑ H, (O.toPMF H).toReal *
        (stage1HitProb H a B + (T₂ : ℝ) / (Fintype.card X : ℝ)) := by
  have hM : (0 : ℝ) < Fintype.card (BitString mLen) := by exact_mod_cast Fintype.card_pos
  have hrew : ∑ H, (O.toPMF H).toReal * (idealSaltProb B H a - stubMidProb B H a) =
      (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ m : BitString mLen,
        ∑ H, (O.toPMF H).toReal * (saltExpProb (fun _ => m) B H a - stubMidProb B H a) := by
    simp_rw [idealSaltProb_eq_saltExp_avg B _ a]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_left_comm]
    field_simp [hM.ne']
  rw [hrew]
  simpa only [Finset.sum_const_zero, mul_zero, sub_zero] using
    abs_avg_sub_le
      (fun m => ∑ H, (O.toPMF H).toReal * (saltExpProb (fun _ => m) B H a - stubMidProb B H a))
      (fun _ => 0) fun m => by
        simpa only [sub_zero] using abs_avg_saltExp_sub_stubMid_le O (fun _ => m) B hT₂ hTd ha

private theorem prob_bfrom_real_eq {Salt X State : Type} {mLen d P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (side : Bool) (B : VdeOnline Salt X State mLen d) :
    Pr[bfromGame O (saltedVdeLRExp side d) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
        realSaltProb side B H a := by
  let f : ((BitString mLen × BitString mLen) × State) → Salt →
      ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) Bool :=
    fun ((m0, m1), st) a => do
      let x0 ← ProbOracleComp.sample ($ᵗ X)
      let ct ← vdeEncryptM a x0 (if side then m1 else m0)
      saltedVdeStage2 B st ct
  have h := prob_bfrom_match_eq O B f
  have hmatch : saltedVdeLRExp side d B = (do
      match ← B none with
      | .inr b => pure b
      | .inl p =>
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        f p a) :=
    congrArg (B none >>= ·) (funext fun r => by rcases r with ⟨⟨_, _⟩, _⟩ | _ <;> rfl)
  rw [bfromGame] at h ⊢
  rw [hmatch]
  refine h.trans (congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => ?_))
  congr 1
  unfold realSaltProb saltExpProb
  rw [run_bind, ProbComp.eval_bind]
  exact congrArg (fun μ : PMF Bool => (μ true).toReal)
    (congrArg (PMF.bind _) (funext fun r => by rcases r with ⟨⟨_, _⟩, _⟩ | _ <;>
      simp [f, run_pure, ProbComp.eval_pure]))

private theorem prob_bfrom_ideal_eq {Salt X State : Type} {mLen d P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (B : VdeOnline Salt X State mLen d) :
    Pr[bfromGame O (saltedVdeIdealExp d) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
        idealSaltProb B H a := by
  have h := prob_bfrom_match_eq O B fun p a => do
    let x0 ← ProbOracleComp.sample ($ᵗ X)
    let r ← ProbOracleComp.sample ($ᵗ BitString mLen)
    saltedVdeStage2 B p.2 ⟨a, x0, r⟩
  have hmatch : saltedVdeIdealExp d B = (do
      match ← B none with
      | .inr b => pure b
      | .inl p => do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let x0 ← ProbOracleComp.sample ($ᵗ X)
        let r ← ProbOracleComp.sample ($ᵗ BitString mLen)
        saltedVdeStage2 B p.2 ⟨a, x0, r⟩) :=
    congrArg (B none >>= ·) (funext fun r => by rcases r with ⟨⟨_, _⟩, _⟩ | _ <;> rfl)
  rw [bfromGame] at h ⊢
  rw [hmatch]
  refine h.trans (congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => ?_))
  congr 1
  unfold idealSaltProb
  rw [run_bind, ProbComp.eval_bind]
  exact congrArg (fun μ : PMF Bool => (μ true).toReal)
    (congrArg (PMF.bind _) (funext fun r => by rcases r with ⟨⟨_, _⟩, _⟩ | _ <;>
      simp [run_pure, ProbComp.eval_pure]))

end IdealHelpers

/-! ### Public `(P, T)`-`BF-ROM` Theorems -/

/-- **Unconditional `(P, T1, T2)`-`BF-ROM` left-vs-right IND-CPA bound.** For any stage-1 budget
`T1` and any stage-2 budget `T2 <= d`, the advantage is at most
`(P + 2 * T1) / |Salt| + 2 * T2 / |X|` with zero computational assumptions. -/
public theorem bfrom_saltedVdeLR_le {Salt X State : Type} {mLen d P T₁ T₂ : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (B : VdeOnline Salt X State mLen d) (hB : B.IsQueryBoundedTwo T₁ T₂) (hTd : T₂ ≤ d) :
    (Game.advantage (bfromGame O (saltedVdeLRExp false d) B)
        (bfromGame O (saltedVdeLRExp true d) B) : ℝ) ≤
      ((P + 2 * T₁ : ℕ) : ℝ) / (Fintype.card Salt : ℝ) +
        2 * (T₂ : ℝ) / (Fintype.card X : ℝ) := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    prob_bfrom_real_eq O false B, prob_bfrom_real_eq O true B, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  exact bfrom_saltedVde_avg_bound O B hB hTd (realSaltProb true B)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ ha => abs_avg_realSalt_sub_stubMid_le O true B hB.2 hTd ha)

/-- **Unconditional `(P, T1, T2)`-`BF-ROM` real-vs-ideal IND$-CPA bound.** For any stage-1 budget
`T1` and any stage-2 budget `T2 <= d`, the advantage between `saltedVdeLRExp false d` and
`saltedVdeIdealExp d` is at most `(P + 2 * T1) / |Salt| + 2 * T2 / |X|`. -/
public theorem bfrom_saltedVdeRealIdeal_le {Salt X State : Type} {mLen d P T₁ T₂ : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (B : VdeOnline Salt X State mLen d) (hB : B.IsQueryBoundedTwo T₁ T₂) (hTd : T₂ ≤ d) :
    (Game.advantage (bfromGame O (saltedVdeLRExp false d) B)
        (bfromGame O (saltedVdeIdealExp d) B) : ℝ) ≤
      ((P + 2 * T₁ : ℕ) : ℝ) / (Fintype.card Salt : ℝ) +
        2 * (T₂ : ℝ) / (Fintype.card X : ℝ) := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    prob_bfrom_real_eq O false B, prob_bfrom_ideal_eq O B, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  exact bfrom_saltedVde_avg_bound O B hB hTd (idealSaltProb B)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ ha => abs_avg_idealSalt_sub_stubMid_le O B hB.2 hTd ha)

end Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc
