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
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stage-1 and Fresh-Salt Hybrid Engine for `(P, T)`-`BF-ROM` Salted Verifiable Delay Encryption

Internal hybrid bridge proving:
* `saltExpProb` (generalizing `realSaltProb` over any message selector `mOf`), `idealSaltProb`,
  and `stubMidProb`.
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

private theorem saltExpProb_eq_avg [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] {P : ℕ}
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (mOf : ((BitString mLen × BitString mLen) × State) → BitString mLen)
    (B : VdeOnline Salt X State mLen d) {a : Salt} (ha : a ∉ badSalts O) :
    ∑ H, (O.toPMF H).toReal * saltExpProb mOf B H a =
      ∑ H, (O.toPMF H).toReal *
        ((Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
          (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ y : BitString mLen,
            (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
              (((ProbComp.eval ((B none).run fun q =>
                  pure (plantChain H a (chainVec x0 tail) y q))).bind fun r =>
                match r with
                | .inr b => PMF.pure b
                | .inl p =>
                  ProbComp.eval ((saltedVdeStage2 B p.2
                    ⟨a, x0, mOf p + y⟩).run fun q =>
                      pure (plantChain H a (chainVec x0 tail) y q))) true).toReal) := by
  simp_rw [saltExpProb_eq_x0_avg mOf B _ a, mul_left_comm (O.toPMF _).toReal (Fintype.card X : ℝ)⁻¹,
    ← Finset.mul_sum]
  refine congrArg ((Fintype.card X : ℝ)⁻¹ * ·) (by
    rw [show (∑ H, (O.toPMF H).toReal * ∑ x0, _) = ∑ x0, ∑ H, (O.toPMF H).toReal * _ by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm]
    refine (Finset.sum_congr rfl fun x0 _ => sum_toReal_plantChain_avg_eq O ha x0 fun _ y H' =>
      (((ProbComp.eval ((B none).run fun q => pure (H' q))).bind fun r =>
        match r with
        | .inr b => PMF.pure b
        | .inl p => ProbComp.eval ((saltedVdeStage2 B p.2 ⟨a, x0, mOf p + y⟩).run fun q =>
            pure (H' q))) true).toReal).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => by simp_rw [← Finset.mul_sum])

private theorem abs_avg_stage1_sub_stub_le [Fintype X] [Nonempty X]
    [DecidableEq Salt] [DecidableEq X] {T₂ : ℕ}
    (mOf : ((BitString mLen × BitString mLen) × State) → BitString mLen)
    (B : VdeOnline Salt X State mLen d)
    (hT₂ : ∀ st ct, (B (some (st, ct))).IsQueryBounded T₂)
    (hTd : T₂ ≤ d) (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X) :
    |((Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ y : BitString mLen,
          (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
            (((ProbComp.eval ((B none).run fun q =>
                pure (plantChain H a (chainVec x0 tail) y q))).bind fun r =>
              match r with
              | .inr b => PMF.pure b
              | .inl p =>
                ProbComp.eval ((saltedVdeStage2 B p.2 ⟨a, x0, mOf p + y⟩).run fun q =>
                  pure (plantChain H a (chainVec x0 tail) y q))) true).toReal) -
        (((ProbComp.eval ((B none).run fun q => pure (H q))).bind fun r =>
          match r with
          | .inr b => PMF.pure b
          | .inl (_, st) =>
            (PMF.uniformOfFintype (Fin d → X)).bind fun tail =>
              (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
                (runWith (stubNoYStep H a (chainVec x0 tail))
                  (saltedVdeStage2 B st ⟨a, x0, c⟩) 0).map Prod.fst) true).toReal| ≤
      stage1HitProb H a B + (T₂ : ℝ) / (Fintype.card X : ℝ) := by
  let μ₁ := ProbComp.eval ((B none).run fun q => pure (H q))
  let k : BitString mLen → (Fin d → X) → ((BitString mLen × BitString mLen) × State) ⊕ Bool →
      PMF Bool := fun y tail r => match r with
    | .inr b => PMF.pure b
    | .inl p => ProbComp.eval ((saltedVdeStage2 B p.2 ⟨a, x0, mOf p + y⟩).run fun q =>
        pure (plantChain H a (chainVec x0 tail) y q))
  let mid : ℝ := (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ y,
    (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail, ((μ₁.bind (k y tail)) true).toReal
  have h1 : _ ≤ stage1HitProb H a B :=
    abs_avg_sub_le _ _ fun y => abs_avg_sub_le _ _ fun tail =>
      abs_run_stage1_plantChain_sub_le H a (chainVec x0 tail) y B (k y tail)
  let fL := fun r => (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ y,
    (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail, (k y tail r true).toReal
  have hmid : mid = ∑' r, (μ₁ r).toReal * fL r := by
    dsimp only [mid, fL]; simp_rw [Probability.PMF.bind_apply_toReal_tsum]
    exact avg2_tsum_pmf_mul μ₁ (fun r y tail => (k y tail r true).toReal)
      (fun _ _ _ => ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩)
  have h2 : |mid - ((μ₁.bind fun r => match r with
      | .inr b => PMF.pure b
      | .inl (_, st) => (PMF.uniformOfFintype (Fin d → X)).bind fun tail =>
          (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
            (runWith (stubNoYStep H a (chainVec x0 tail))
              (saltedVdeStage2 B st ⟨a, x0, c⟩) 0).map Prod.fst) true).toReal| ≤
      (T₂ : ℝ) / (Fintype.card X : ℝ) := by
    rw [hmid, Probability.PMF.bind_apply_toReal_tsum]
    refine abs_tsum_pmf_sub_le μ₁ fL _
      (fun r => avg2_mem_Icc (fun y tail => (k y tail r true).toReal)
        (fun _ _ => ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩))
      (fun _ => ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩) fun r => ?_
    cases r with
    | inr _ =>
      have hT : (0 : ℝ) < Fintype.card (Fin d → X) := by exact_mod_cast Fintype.card_pos
      have hB : (0 : ℝ) < Fintype.card (BitString mLen) := by exact_mod_cast Fintype.card_pos
      simp only [fL, k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        inv_mul_cancel_left₀ hT.ne', inv_mul_cancel_left₀ hB.ne', sub_self, abs_zero]
      positivity
    | inl p =>
      have hL : fL (.inl p) = (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ c : BitString mLen,
          (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
            Pr[(saltedVdeStage2 B p.2 ⟨a, x0, c⟩).run fun q =>
              pure (plantChain H a (chainVec x0 tail) (c + mOf p) q)] := by
        dsimp only [fL, k]; congr 1
        exact (Equiv.sum_comp (Equiv.addRight (mOf p)) _).symm.trans <|
          Finset.sum_congr rfl fun c _ => congrArg _ (Finset.sum_congr rfl fun _ _ => by
            simp [show mOf p + (c + mOf p) = c by rw [add_comm c, ← add_assoc]; simp])
      rw [hL, bind_uniform2_swap_toReal]
      exact abs_avg_sub_le _ _ fun c =>
        abs_plantChain_sub_stubNoY_le H a x0 (c + mOf p) (saltedVdeStage2 B p.2 ⟨a, x0, c⟩)
          (isQueryBounded_saltedVdeStage2 (hT₂ p.2 ⟨a, x0, c⟩)) hTd
  exact (abs_sub_le _ mid _).trans (add_le_add h1 h2)

/-- Bounds the distance between `saltExpProb mOf` and `stubMidProb` on any unfixed salt `a`. -/
public theorem abs_avg_saltExp_sub_stubMid_le [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] {P T₂ : ℕ}
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (mOf : ((BitString mLen × BitString mLen) × State) → BitString mLen)
    (B : VdeOnline Salt X State mLen d)
    (hT₂ : ∀ st ct, (B (some (st, ct))).IsQueryBounded T₂) (hTd : T₂ ≤ d)
    {a : Salt} (ha : a ∉ badSalts O) :
    |∑ H, (O.toPMF H).toReal * (saltExpProb mOf B H a - stubMidProb B H a)| ≤
      ∑ H, (O.toPMF H).toReal *
        (stage1HitProb H a B + (T₂ : ℝ) / (Fintype.card X : ℝ)) := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [saltExpProb_eq_avg O mOf B ha, ← Finset.sum_sub_distrib]
  have hstub : ∀ H, stubMidProb B H a = (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
      (((ProbComp.eval ((B none).run fun q => pure (H q))).bind fun r =>
        match r with
        | .inr b => PMF.pure b
        | .inl (_, st) => (PMF.uniformOfFintype (Fin d → X)).bind fun tail =>
            (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
              (runWith (stubNoYStep H a (chainVec x0 tail))
                (saltedVdeStage2 B st ⟨a, x0, c⟩) 0).map Prod.fst) true).toReal := fun H => by
    unfold stubMidProb; simp_rw [Probability.PMF.bind_apply_toReal_tsum]
    rw [tsum_pmf_mul_sum (C := 1) _ _ fun _ _ => ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩,
      ← tsum_mul_left]
    refine tsum_congr fun r => ?_
    cases r with
    | inr _ =>
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hX.ne']
    | inl _ =>
      simp_rw [Probability.PMF.bind_apply_toReal,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]; ring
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
        (stage1HitProb H a B + (T₂ : ℝ) / (Fintype.card X : ℝ)) :=
  abs_avg_saltExp_sub_stubMid_le O (fun p => if side then p.1.2 else p.1.1) B hT₂ hTd ha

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
  have hterm : ∀ a : Salt,
      |∑ H, (O.toPMF H).toReal * (realSaltProb false B H a - target H a)| ≤
        (if a ∈ badSalts O then (1 : ℝ) else 0) + 2 * err a := fun a => by
    by_cases ha : a ∈ badSalts O
    · simp only [ha, ↓reduceIte]
      have h1 : |∑ H, (O.toPMF H).toReal * (realSaltProb false B H a - target H a)| ≤ 1 :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun H _ => by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          have hr1 : realSaltProb false B H a ≤ 1 := pmf_toReal_le_one _ _
          have hr0 : 0 ≤ realSaltProb false B H a := ENNReal.toReal_nonneg
          have ht := htarget01 H a
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg
            (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)).trans_eq
              (Probability.PMF.sum_toReal O.toPMF)
      have hnn : 0 ≤ err a := Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg (by positivity))
      linarith
    · simp only [ha, ↓reduceIte, zero_add]
      have hsp : ∑ H, (O.toPMF H).toReal * (realSaltProb false B H a - target H a) =
          (∑ H, (O.toPMF H).toReal * (realSaltProb false B H a - stubMidProb B H a)) -
          (∑ H, (O.toPMF H).toReal * (target H a - stubMidProb B H a)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsp]
      linarith [abs_sub
        (∑ H, (O.toPMF H).toReal * (realSaltProb false B H a - stubMidProb B H a))
        (∑ H, (O.toPMF H).toReal * (target H a - stubMidProb B H a)),
        abs_avg_realSalt_sub_stubMid_le O false B hB.2 hTd ha, htarget a ha]
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) fun a _ => hterm a)
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hsum
  have hhit : ∑ a : Salt, err a ≤
      (T₁ : ℝ) + (Fintype.card Salt : ℝ) * ((T₂ : ℝ) / (Fintype.card X : ℝ)) := by
    dsimp only [err]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun H _ => ?_).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul])
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (sum_stage1HitProb_le H hB.1) le_rfl)
      ENNReal.toReal_nonneg
  have hbad : ((badSalts O).card : ℝ) ≤ (P : ℝ) := by exact_mod_cast card_badSalts_le O
  exact (mul_le_mul_of_nonneg_left
    (hsum.trans (add_le_add hbad (mul_le_mul_of_nonneg_left hhit (by norm_num : (0 : ℝ) ≤ 2))))
    (by positivity)).trans_eq (by push_cast; field_simp [hS.ne']; ring)

end Helpers

end Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc
