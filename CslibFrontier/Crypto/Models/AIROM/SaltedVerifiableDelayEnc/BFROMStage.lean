/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.LazyUnlock
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.BFROMHelpers
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stage-1 and Fresh-Salt Hybrid Engine for `(P, T)`-`BF-ROM` Salted Verifiable Delay Encryption

Internal hybrid bridge proving:
* `saltExpProb` (generalizing `realSaltProb` over any message selector `mOf`), `idealSaltProb`,
  and `stubMidProb`.
* `saltExpProb_eq_x0_avg`.
* `abs_avg_saltExp_sub_stubMid_le` and `abs_avg_realSalt_sub_stubMid_le`.
* `bfrom_saltedVde_avg_bound`.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc

open Cslib.Probability Cslib.ProbOracleComp Cslib.OracleComp
open scoped NNReal Probability

section Helpers

variable {Salt X State : Type} {mLen d : ℕ}

/-- Intermediate hybrid acceptance probability under a stubbed fresh-salt oracle. -/
@[expose] public noncomputable def stubMidProb [Fintype X] [Nonempty X]
    [DecidableEq Salt] [DecidableEq X]
    (B : VdeOnline Salt X State mLen d) (H : VdeDomain Salt X d → VdeRange X mLen)
    (a : Salt) : ℝ :=
  ((ProbComp.eval ((B none).run fun q => pure (H q))).bind fun r =>
    match r with
    | .inr b => PMF.pure b
    | .inl (_, st) =>
      (PMF.uniformOfFintype X).bind fun x0 =>
        (PMF.uniformOfFintype (Fin d → X)).bind fun tail =>
          (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
            (runWith (stubNoYStep H a (chainVec x0 tail))
              (saltedVdeStage2 B st ⟨a, x0, c⟩) 0).map Prod.fst) true |>.toReal

/-- Real experiment acceptance probability for an arbitrary stage-1 message selector `mOf`,
conditioned on oracle `H` and salt `a`. -/
@[expose] public noncomputable def saltExpProb [Fintype X] [Nonempty X]
    (mOf : ((BitString mLen × BitString mLen) × State) → BitString mLen)
    (B : VdeOnline Salt X State mLen d)
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) : ℝ :=
  Pr[(do
    match ← B none with
    | .inr b => pure b
    | .inl p =>
      let x0 ← ProbOracleComp.sample ($ᵗ X)
      let ct ← vdeEncryptM a x0 (mOf p)
      saltedVdeStage2 B p.2 ct).run fun q => pure (H q)]

/-- Real left/right experiment acceptance probability conditioned on oracle `H` and salt `a`. -/
@[expose] public noncomputable def realSaltProb [Fintype X] [Nonempty X]
    (side : Bool) (B : VdeOnline Salt X State mLen d)
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) : ℝ :=
  saltExpProb (fun ((m0, m1), _) => if side then m1 else m0) B H a

/-- Ideal experiment acceptance probability conditioned on oracle `H` and salt `a`. -/
@[expose] public noncomputable def idealSaltProb [Fintype X] [Nonempty X]
    (B : VdeOnline Salt X State mLen d)
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) : ℝ :=
  Pr[(do
    match ← B none with
    | .inr b => pure b
    | .inl (_, st) =>
      let x0 ← ProbOracleComp.sample ($ᵗ X)
      let r ← ProbOracleComp.sample ($ᵗ BitString mLen)
      saltedVdeStage2 B st ⟨a, x0, r⟩).run fun q => pure (H q)]

/-- Expands `saltExpProb` by pulling out the uniform initial seed `x0 : X`. -/
public theorem saltExpProb_eq_x0_avg [Fintype X] [Nonempty X]
    (mOf : ((BitString mLen × BitString mLen) × State) → BitString mLen)
    (B : VdeOnline Salt X State mLen d)
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) :
    saltExpProb mOf B H a =
      (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
        (((ProbComp.eval ((B none).run fun q => pure (H q))).bind fun r =>
          match r with
          | .inr b => PMF.pure b
          | .inl p =>
            ProbComp.eval ((saltedVdeStage2 B p.2
              ⟨a, x0, mOf p + vdeH2 H a (vdeChain H a x0 d le_rfl)⟩).run
                fun q => pure (H q))) true).toReal := by
  unfold saltExpProb
  exact (eval_match_sample_eq_avg H B fun p x0 => do
    let ct ← vdeEncryptM a x0 (mOf p)
    saltedVdeStage2 B p.2 ct).trans (by
      simp only [run_bind, run_vdeEncryptM, pure_bind, vdeEncrypt]
      rfl)

private noncomputable def plantStage2PMF (mOf : ((BitString mLen × BitString mLen) × State) →
    BitString mLen) (B : VdeOnline Salt X State mLen d) (H : VdeDomain Salt X d → VdeRange X mLen)
    (a : Salt) (x0 : X) (y : BitString mLen) : PMF Bool :=
  (ProbComp.eval ((B none).run fun q => pure (H q))).bind fun
    | .inr b => PMF.pure b
    | .inl p => ProbComp.eval ((saltedVdeStage2 B p.2 ⟨a, x0, mOf p + y⟩).run fun q => pure (H q))

private noncomputable def stubStage2PMF [Fintype X] [Nonempty X]
    [DecidableEq Salt] [DecidableEq X] (B : VdeOnline Salt X State mLen d)
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X) : PMF Bool :=
  (ProbComp.eval ((B none).run fun q => pure (H q))).bind fun
    | .inr b => PMF.pure b
    | .inl (_, st) => (PMF.uniformOfFintype (Fin d → X)).bind fun tail =>
        (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
          (runWith (stubNoYStep H a (chainVec x0 tail)) (saltedVdeStage2 B st ⟨a, x0, c⟩) 0).map
            Prod.fst

private theorem abs_avg_stage1_sub_stub_le [Fintype X] [Nonempty X]
    [DecidableEq Salt] [DecidableEq X] {T₂ : ℕ}
    (mOf : ((BitString mLen × BitString mLen) × State) → BitString mLen)
    (B : VdeOnline Salt X State mLen d) (hT₂ : ∀ st ct, (B (some (st, ct))).IsQueryBounded T₂)
    (hTd : T₂ ≤ d) (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X) :
    |(Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ y, (Fintype.card (Fin d → X) : ℝ)⁻¹ *
          ∑ tail, (plantStage2PMF mOf B (plantChain H a (chainVec x0 tail) y) a x0 y true).toReal -
        (stubStage2PMF B H a x0 true).toReal| ≤
      stage1HitProb H a B + (T₂ : ℝ) / (Fintype.card X : ℝ) := by
  let μ₁ := ProbComp.eval ((B none).run fun q => pure (H q))
  let k y tail : ((BitString mLen × BitString mLen) × State) ⊕ Bool → PMF Bool := fun
    | .inr b => PMF.pure b
    | .inl p => ProbComp.eval ((saltedVdeStage2 B p.2 ⟨a, x0, mOf p + y⟩).run fun q =>
        pure (plantChain H a (chainVec x0 tail) y q))
  let fL r := (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ y,
    (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail, (k y tail r true).toReal
  refine (abs_sub_le _ ((Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ y,
      (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail, ((μ₁.bind (k y tail)) true).toReal) _).trans
    (add_le_add (abs_avg_sub_le _ _ fun y => abs_avg_sub_le _ _ fun tail =>
      abs_run_stage1_plantChain_sub_le H a (chainVec x0 tail) y B (k y tail)) ?_)
  rw [stubStage2PMF, show (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ y,
        (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail, ((μ₁.bind (k y tail)) true).toReal =
      ∑' r, (μ₁ r).toReal * fL r by
    simp_rw [Probability.PMF.bind_apply_toReal_tsum]
    exact avg2_tsum_pmf_mul μ₁ (fun r y tail => (k y tail r true).toReal)
      (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩),
    Probability.PMF.bind_apply_toReal_tsum]
  refine abs_tsum_pmf_sub_le μ₁ fL _
    (fun r => avg2_mem_Icc (fun y tail => (k y tail r true).toReal)
      (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩))
    (fun _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩) fun
    | .inr _ => by
      simp only [fL, k, avg_const, sub_self, abs_zero]
      positivity
    | .inl p => by
      have hL : fL (.inl p) = (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ c,
            (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail, Pr[(saltedVdeStage2 B p.2 ⟨a, x0, c⟩).run
              fun q => pure (plantChain H a (chainVec x0 tail) (c + mOf p) q)] := by
        dsimp only [fL, k]
        exact congrArg _ ((Equiv.sum_comp (Equiv.addRight (mOf p)) _).symm.trans <|
          Finset.sum_congr rfl fun c _ => congrArg _ (Finset.sum_congr rfl fun _ _ => by
            simp [add_comm c, BitString.add_cancel_left]))
      rw [hL, bind_uniform2_swap_toReal]
      exact abs_avg_sub_le _ _ fun c =>
        abs_plantChain_sub_stubNoY_le H a x0 (c + mOf p) (saltedVdeStage2 B p.2 ⟨a, x0, c⟩)
          (isQueryBounded_saltedVdeStage2 (hT₂ p.2 ⟨a, x0, c⟩)) hTd

/-- Bounds the distance between `saltExpProb mOf` and `stubMidProb` on any unfixed salt `a`. -/
public theorem abs_avg_saltExp_sub_stubMid_le [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] {P T₂ : ℕ}
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (mOf : ((BitString mLen × BitString mLen) × State) → BitString mLen)
    (B : VdeOnline Salt X State mLen d) (hT₂ : ∀ st ct, (B (some (st, ct))).IsQueryBounded T₂)
    (hTd : T₂ ≤ d) {a : Salt} (ha : a ∉ badSalts O) :
    |∑ H, (O.toPMF H).toReal * (saltExpProb mOf B H a - stubMidProb B H a)| ≤
      ∑ H, (O.toPMF H).toReal * (stage1HitProb H a B + (T₂ : ℝ) / (Fintype.card X : ℝ)) := by
  have hreal : ∑ H, (O.toPMF H).toReal * saltExpProb mOf B H a =
      ∑ H, (O.toPMF H).toReal * ((Fintype.card X : ℝ)⁻¹ * ∑ x0,
        (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ y, (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail,
          (plantStage2PMF mOf B (plantChain H a (chainVec x0 tail) y) a x0 y true).toReal) := by
    simp_rw [saltExpProb_eq_x0_avg mOf B _ a,
      mul_left_comm (O.toPMF _).toReal (Fintype.card X : ℝ)⁻¹, ← Finset.mul_sum]
    refine congrArg _ ((sum_weighted_swap _ _).trans <|
      (Finset.sum_congr rfl fun x0 _ => sum_toReal_plantChain_avg_eq O ha x0 fun _ y H' =>
        (plantStage2PMF mOf B H' a x0 y true).toReal).trans ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => by simp_rw [← Finset.mul_sum]
  have hstub (H) : stubMidProb B H a =
      (Fintype.card X : ℝ)⁻¹ * ∑ x0, (stubStage2PMF B H a x0 true).toReal := by
    unfold stubMidProb stubStage2PMF
    simp_rw [Probability.PMF.bind_apply_toReal_tsum]
    rw [tsum_pmf_mul_sum (C := 1) _ _ fun _ _ =>
        ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩, ← tsum_mul_left]
    refine tsum_congr fun
      | .inr _ => by simp [mul_left_comm]
      | .inl _ => by
        simp_rw [Probability.PMF.bind_apply_toReal,
          Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
        ring
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hreal, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, hstub H]
  exact mul_le_mul_of_nonneg_left
    (abs_avg_sub_le _ _ fun x0 => abs_avg_stage1_sub_stub_le mOf B hT₂ hTd H a x0)
    ENNReal.toReal_nonneg

/-- Bounds the distance between `realSaltProb side` and `stubMidProb` on any unfixed salt `a`. -/
public theorem abs_avg_realSalt_sub_stubMid_le [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] {P T₂ : ℕ}
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (side : Bool) (B : VdeOnline Salt X State mLen d)
    (hT₂ : ∀ st ct, (B (some (st, ct))).IsQueryBounded T₂) (hTd : T₂ ≤ d)
    {a : Salt} (ha : a ∉ badSalts O) :
    |∑ H, (O.toPMF H).toReal * (realSaltProb side B H a - stubMidProb B H a)| ≤
      ∑ H, (O.toPMF H).toReal *
        (stage1HitProb H a B + (T₂ : ℝ) / (Fintype.card X : ℝ)) := by
  unfold realSaltProb
  exact abs_avg_saltExp_sub_stubMid_le O _ B hT₂ hTd ha

/-- Combines the bad-salt and good-salt bounds across all salts `a : Salt`. -/
public theorem bfrom_saltedVde_avg_bound [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] {P T₁ T₂ : ℕ}
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (B : VdeOnline Salt X State mLen d) (hB : B.IsQueryBoundedTwo T₁ T₂) (hTd : T₂ ≤ d)
    (target : (VdeDomain Salt X d → VdeRange X mLen) → Salt → ℝ)
    (htarget01 : ∀ H a, 0 ≤ target H a ∧ target H a ≤ 1)
    (htarget : ∀ a, a ∉ badSalts O →
      |∑ H, (O.toPMF H).toReal * (target H a - stubMidProb B H a)| ≤
        ∑ H, (O.toPMF H).toReal *
          (stage1HitProb H a B + (T₂ : ℝ) / (Fintype.card X : ℝ))) :
    |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ H, (O.toPMF H).toReal * (realSaltProb false B H a - target H a)| ≤
      ((P + 2 * T₁ : ℕ) : ℝ) / (Fintype.card Salt : ℝ) +
        2 * (T₂ : ℝ) / (Fintype.card X : ℝ) := by
  have hS : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card Salt : ℝ)⁻¹)]
  let err : Salt → ℝ := fun a => ∑ H, (O.toPMF H).toReal *
    (stage1HitProb H a B + (T₂ : ℝ) / (Fintype.card X : ℝ))
  have htarget_sum := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    show |∑ H, (O.toPMF H).toReal * (realSaltProb false B H a - target H a)| ≤
        (if a ∈ badSalts O then (1 : ℝ) else 0) + 2 * err a by
      by_cases ha : a ∈ badSalts O
      · simp only [ha, ↓reduceIte]
        have h1 : |∑ H, (O.toPMF H).toReal * (realSaltProb false B H a - target H a)| ≤ 1 :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun H _ => by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            have := htarget01 H a
            have hr : 0 ≤ realSaltProb false B H a ∧ realSaltProb false B H a ≤ 1 :=
              ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩
            exact mul_le_of_le_one_right ENNReal.toReal_nonneg
              (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)).trans_eq
                (Probability.PMF.sum_toReal O.toPMF)
        linarith [show 0 ≤ err a from Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
          (add_nonneg ENNReal.toReal_nonneg (by positivity))]
      · simp only [ha, ↓reduceIte, zero_add]
        rw [show ∑ H, (O.toPMF H).toReal * (realSaltProb false B H a - target H a) =
            (∑ H, (O.toPMF H).toReal * (realSaltProb false B H a - stubMidProb B H a)) -
            (∑ H, (O.toPMF H).toReal * (target H a - stubMidProb B H a)) by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring]
        linarith [abs_sub
          (∑ H, (O.toPMF H).toReal * (realSaltProb false B H a - stubMidProb B H a))
          (∑ H, (O.toPMF H).toReal * (target H a - stubMidProb B H a)),
          abs_avg_realSalt_sub_stubMid_le O false B hB.2 hTd ha, htarget a ha]
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans htarget_sum
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hsum
  have hhit : ∑ a : Salt, err a ≤
      (T₁ : ℝ) + (Fintype.card Salt : ℝ) * ((T₂ : ℝ) / (Fintype.card X : ℝ)) := by
    refine (sum_weighted_swap _ _).symm.trans_le ((Finset.sum_le_sum fun H _ => ?_).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul]))
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (sum_stage1HitProb_le H hB.1) le_rfl)
      ENNReal.toReal_nonneg
  refine (mul_le_mul_of_nonneg_left (hsum.trans (add_le_add
    (by exact_mod_cast card_badSalts_le O : ((badSalts O).card : ℝ) ≤ P)
    (mul_le_mul_of_nonneg_left hhit (by norm_num)))) (by positivity)).trans_eq ?_
  push_cast
  field_simp [hS.ne']
  ring

end Helpers

end Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc
