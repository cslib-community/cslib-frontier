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
import CslibFrontier.Languages.Probabilistic.Oracle.RunProb
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unconditional `(P, T)`-`BF-ROM` Pre-Depth-`d` Security for Salted Verifiable Delay Encryption

Proves unconditional `(P, T)`-`BF-ROM` bounds (zero computational assumptions, no collision term,
no factor of `d`) for salted random-oracle verifiable delay encryption using:

* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.sum_toReal_plantChain_eq` (`Planting.lean`) and
  `abs_plantChain_sub_stubNoY_le` / `prob_plantChain_eq_last_le` (`LazyUnlock.lean`,
  `EndpointGuess.lean`).
* `Cslib.ProbOracleComp.identicalUntilBad_latchHandler` and `sum_predHitProb_le` from
  `CslibFrontier.Languages.Probabilistic.Oracle.Latch` to decouple stage 1 from the fresh per-puzzle
  salt `a`.

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.bfrom_saltedVdeLR_le`: for any `T1 : Nat` and
  `T2 <= d`, left-vs-right IND-CPA advantage is at most `(P + 2 * T1) / |Salt| + 2 * T2 / |X|`.
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.bfrom_saltedVdeRealIdeal_le`: same bound for
  real-vs-ideal IND$-CPA.
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.bfrom_saltedVdeSolve_le`: for any `T < d`,
  chain-endpoint recovery probability is at most `P / |Salt| + (T + 1) / |X|`.
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.bfrom_saltedVdeKey_le`: for any `T <= d`,
  mask recovery probability is at most `P / |Salt| + T / |X| + 1 / |BitString mLen|`.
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

/-- Real left/right experiment acceptance probability conditioned on oracle `H` and salt `a`. -/
@[expose] public noncomputable def realSaltProb [Fintype X] [Nonempty X]
    (side : Bool) (B : VdeOnline Salt X State mLen d)
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) : ℝ :=
  Pr[(do
    match ← B none with
    | .inr b => pure b
    | .inl ((m0, m1), st) =>
      let x0 ← ProbOracleComp.sample ($ᵗ X)
      let ct ← vdeEncryptM a x0 (if side then m1 else m0)
      saltedVdeStage2 B st ct).run fun q => pure (H q)]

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

private theorem realSaltProb_eq_avg [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] {P : ℕ}
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (side : Bool) (B : VdeOnline Salt X State mLen d) {a : Salt}
    (ha : a ∉ badSalts O) :
    ∑ H, (O.toPMF H).toReal * realSaltProb side B H a =
      ∑ H, (O.toPMF H).toReal *
        ((Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
          (Fintype.card (Fin d → X) : ℝ)⁻¹ * (Fintype.card (BitString mLen) : ℝ)⁻¹ *
            ∑ tail : Fin d → X, ∑ y : BitString mLen,
              (((ProbComp.eval ((B none).run fun q =>
                  pure (plantChain H a (chainVec x0 tail) y q))).bind fun r =>
                match r with
                | .inr b => PMF.pure b
                | .inl ((m0, m1), st) =>
                  ProbComp.eval ((saltedVdeStage2 B st
                    ⟨a, x0, (if side then m1 else m0) + y⟩).run fun q =>
                      pure (plantChain H a (chainVec x0 tail) y q))) true).toReal) := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hfree := not_mem_badSalts_free O ha
  have hinner : ∀ H : VdeDomain Salt X d → VdeRange X mLen,
      realSaltProb side B H a =
        (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
          (((ProbComp.eval ((B none).run fun q => pure (H q))).bind fun r =>
            match r with
            | .inr b => PMF.pure b
            | .inl ((m0, m1), st) =>
              ProbComp.eval ((saltedVdeStage2 B st
                ⟨a, x0, (if side then m1 else m0) +
                  vdeH2 H a (vdeChain H a x0 d le_rfl)⟩).run
                  fun q => pure (H q))) true).toReal := by
    intro H
    unfold realSaltProb
    rw [run_bind, ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum]
    have hrew : ∀ r : ((BitString mLen × BitString mLen) × State) ⊕ Bool,
        (((match r with
            | Sum.inr b => pure b
            | Sum.inl ((m0, m1), st) => do
              let x0 ← ProbOracleComp.sample ($ᵗ X)
              let ct ← vdeEncryptM a x0 (if side then m1 else m0)
              saltedVdeStage2 B st ct).run fun q => pure (H q)).eval true).toReal =
          (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
            ((match r with
              | Sum.inr b => PMF.pure b
              | Sum.inl ((m0, m1), st) =>
                ProbComp.eval ((saltedVdeStage2 B st
                  ⟨a, x0, (if side then m1 else m0) +
                    vdeH2 H a (vdeChain H a x0 d le_rfl)⟩).run fun q => pure (H q)))
                true).toReal := by
      intro r
      cases r with
      | inr b =>
        simp only [run_pure, ProbComp.eval_pure, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          inv_mul_cancel_left₀ hX.ne']
      | inl p =>
        rcases p with ⟨⟨m0, m1⟩, st⟩
        simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
          Probability.PMF.bind_apply_toReal, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
          div_eq_inv_mul, run_vdeEncryptM, pure_bind, vdeEncrypt]
    simp_rw [hrew]
    rw [show (∑' r, _ * ((Fintype.card X : ℝ)⁻¹ * _)) =
        (Fintype.card X : ℝ)⁻¹ * ∑' r, _ * ∑ x0 : X, _ from by
      rw [← tsum_mul_left]; exact tsum_congr fun _ => by ring]
    rw [← tsum_pmf_mul_sum (C := 1) _ _ fun _ _ => ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩]
    congr 1
    exact Finset.sum_congr rfl fun x0 _ => (Probability.PMF.bind_apply_toReal_tsum _ _ _).symm
  conv_lhs => arg 2; ext H; rw [hinner H, Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => arg 2; ext H; rw [← mul_assoc, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  simp_rw [show ∀ (a b c : ℝ), a * (b * c) = b * (a * c) from fun _ _ _ => by ring,
    ← Finset.mul_sum]
  conv_rhs =>
    rw [Finset.mul_sum]
    arg 2; ext i
    rw [show ∀ (u v w z : ℝ), u * (v * w * z) = w * (u * (v * z)) from fun _ _ _ _ => by ring]
  rw [← Finset.mul_sum]
  refine congrArg ((Fintype.card X : ℝ)⁻¹ * ·) ?_
  let ψ : (Fin (d + 1) → X) → BitString mLen → (VdeDomain Salt X d → VdeRange X mLen) → ℝ :=
    fun _ y H' =>
      (((ProbComp.eval ((B none).run fun q => pure (H' q))).bind fun r =>
        match r with
        | .inr b => PMF.pure b
        | .inl ((m0, m1), st) =>
          ProbComp.eval ((saltedVdeStage2 B st
            ⟨a, x0, (if side then m1 else m0) + y⟩).run fun q => pure (H' q))) true).toReal
  have hpl := sum_toReal_plantChain_eq O hfree x0 ψ
  refine hpl.trans ?_
  have hcast : ((Fintype.card X ^ d * Fintype.card (BitString mLen) : ℝ)⁻¹) =
      (Fintype.card (Fin d → X) : ℝ)⁻¹ * (Fintype.card (BitString mLen) : ℝ)⁻¹ := by
    simp [mul_inv_rev, mul_comm]
  rw [hcast]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext tail; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem abs_avg_stage1_real_sub_stub_le [Fintype X] [Nonempty X]
    [DecidableEq Salt] [DecidableEq X] {T₂ : ℕ}
    (side : Bool) (B : VdeOnline Salt X State mLen d)
    (hT₂ : ∀ st ct, (B (some (st, ct))).IsQueryBounded T₂)
    (hTd : T₂ ≤ d) (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X) :
    |((Fintype.card (Fin d → X) : ℝ)⁻¹ * (Fintype.card (BitString mLen) : ℝ)⁻¹ *
          ∑ tail : Fin d → X, ∑ y : BitString mLen,
            (((ProbComp.eval ((B none).run fun q =>
                pure (plantChain H a (chainVec x0 tail) y q))).bind fun r =>
              match r with
              | .inr b => PMF.pure b
              | .inl ((m0, m1), st) =>
                ProbComp.eval ((saltedVdeStage2 B st
                  ⟨a, x0, (if side then m1 else m0) + y⟩).run fun q =>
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
  let mid : ℝ := (Fintype.card (Fin d → X) : ℝ)⁻¹ * (Fintype.card (BitString mLen) : ℝ)⁻¹ *
    ∑ tail : Fin d → X, ∑ y : BitString mLen,
      ((μ₁.bind fun r =>
        match r with
        | .inr b => PMF.pure b
        | .inl ((m0, m1), st) =>
          ProbComp.eval ((saltedVdeStage2 B st
            ⟨a, x0, (if side then m1 else m0) + y⟩).run fun q =>
              pure (plantChain H a (chainVec x0 tail) y q))) true).toReal
  have h1 : |((Fintype.card (Fin d → X) : ℝ)⁻¹ * (Fintype.card (BitString mLen) : ℝ)⁻¹ *
          ∑ tail : Fin d → X, ∑ y : BitString mLen,
            (((ProbComp.eval ((B none).run fun q =>
                pure (plantChain H a (chainVec x0 tail) y q))).bind fun r =>
              match r with
              | .inr b => PMF.pure b
              | .inl ((m0, m1), st) =>
                ProbComp.eval ((saltedVdeStage2 B st
                  ⟨a, x0, (if side then m1 else m0) + y⟩).run fun q =>
                    pure (plantChain H a (chainVec x0 tail) y q))) true).toReal) - mid| ≤
      stage1HitProb H a B := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card (Fin d → X) : ℝ)⁻¹ *
      (Fintype.card (BitString mLen) : ℝ)⁻¹)]
    have hpt := fun tail y => abs_run_stage1_plantChain_sub_le H a (chainVec x0 tail) y B
      (fun r => match r with
        | .inr b => PMF.pure b
        | .inl ((m0, m1), st) =>
          ProbComp.eval ((saltedVdeStage2 B st
            ⟨a, x0, (if side then m1 else m0) + y⟩).run fun q =>
              pure (plantChain H a (chainVec x0 tail) y q)))
    refine (mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ Finset.univ).trans <| Finset.sum_le_sum fun tail _ =>
        (Finset.abs_sum_le_sum_abs _ Finset.univ).trans <| Finset.sum_le_sum fun y _ => hpt tail y)
      (by positivity : (0 : ℝ) ≤ (Fintype.card (Fin d → X) : ℝ)⁻¹ *
        (Fintype.card (BitString mLen) : ℝ)⁻¹)).trans_eq ?_
    have hT : (0 : ℝ) < Fintype.card (Fin d → X) := by exact_mod_cast Fintype.card_pos
    have hB : (0 : ℝ) < Fintype.card (BitString mLen) := by exact_mod_cast Fintype.card_pos
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hT.ne', hB.ne']
  have h2 : |mid - ((μ₁.bind fun r =>
        match r with
        | .inr b => PMF.pure b
        | .inl (_, st) =>
          (PMF.uniformOfFintype (Fin d → X)).bind fun tail =>
            (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
              (runWith (stubNoYStep H a (chainVec x0 tail))
                (saltedVdeStage2 B st ⟨a, x0, c⟩) 0).map Prod.fst) true).toReal| ≤
      (T₂ : ℝ) / (Fintype.card X : ℝ) := by
    have hmid : mid = ∑' r, (μ₁ r).toReal *
        match r with
        | .inr b => (PMF.pure b true).toReal
        | .inl ((m0, m1), st) =>
          (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ c : BitString mLen,
            (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
              Pr[(saltedVdeStage2 B st ⟨a, x0, c⟩).run fun q =>
                pure (plantChain H a (chainVec x0 tail) (c + (if side then m1 else m0)) q)] := by
      dsimp only [mid]
      let g : ((BitString mLen × BitString mLen) × State) ⊕ Bool →
          (Fin d → X) → BitString mLen → ℝ := fun r tail y =>
        ((match r with
          | .inr b => PMF.pure b
          | .inl ((m0, m1), st) =>
            ProbComp.eval ((saltedVdeStage2 B st
              ⟨a, x0, (if side then m1 else m0) + y⟩).run fun q =>
                pure (plantChain H a (chainVec x0 tail) y q))) true).toReal
      have hg01 : ∀ r tail y, 0 ≤ g r tail y ∧ g r tail y ≤ 1 :=
        fun _ _ _ => ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩
      have hswap1 : ∀ tail : Fin d → X,
          ∑ y : BitString mLen,
            ((μ₁.bind fun r =>
              match r with
              | .inr b => PMF.pure b
              | .inl ((m0, m1), st) =>
                ProbComp.eval ((saltedVdeStage2 B st
                  ⟨a, x0, (if side then m1 else m0) + y⟩).run fun q =>
                    pure (plantChain H a (chainVec x0 tail) y q))) true).toReal =
            ∑' r, (μ₁ r).toReal * ∑ y : BitString mLen, g r tail y := fun tail => by
        simp_rw [Probability.PMF.bind_apply_toReal_tsum]
        exact tsum_pmf_mul_sum (C := 1) μ₁ (fun r y => g r tail y) (fun r y => hg01 r tail y)
      simp_rw [hswap1]
      rw [tsum_pmf_mul_sum (C := (Fintype.card (BitString mLen) : ℝ)) μ₁
        (fun r tail => ∑ y : BitString mLen, g r tail y)
        (fun r tail => ⟨Finset.sum_nonneg fun y _ => (hg01 r tail y).1,
          (Finset.sum_le_card_nsmul Finset.univ _ 1 fun y _ => (hg01 r tail y).2).trans_eq
            (by simp)⟩)]
      · rw [← tsum_mul_left]
        refine tsum_congr fun r => ?_
        cases r with
        | inr b =>
          have hT : (0 : ℝ) < Fintype.card (Fin d → X) := by exact_mod_cast Fintype.card_pos
          have hB : (0 : ℝ) < Fintype.card (BitString mLen) := by exact_mod_cast Fintype.card_pos
          simp only [g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hT.ne', hB.ne']
        | inl p =>
          rcases p with ⟨⟨m0, m1⟩, st⟩
          let m := if side then m1 else m0
          have hrew : ∑ tail : Fin d → X, ∑ y : BitString mLen,
                Pr[(saltedVdeStage2 B st ⟨a, x0, m + y⟩).run fun q =>
                  pure (plantChain H a (chainVec x0 tail) y q)] =
              ∑ c : BitString mLen, ∑ tail : Fin d → X,
                Pr[(saltedVdeStage2 B st ⟨a, x0, c⟩).run fun q =>
                  pure (plantChain H a (chainVec x0 tail) (c + m) q)] := by
            rw [Finset.sum_comm]
            refine (Equiv.sum_comp (Equiv.addRight m) fun y =>
              ∑ tail : Fin d → X, Pr[(saltedVdeStage2 B st ⟨a, x0, m + y⟩).run fun q =>
                pure (plantChain H a (chainVec x0 tail) y q)]).symm.trans ?_
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun tail _ => ?_
            have h1' : m + (c + m) = c := by rw [add_comm c m, ← add_assoc]; simp
            simp [h1']
          rw [show (Fintype.card (Fin d → X) : ℝ)⁻¹ * (Fintype.card (BitString mLen) : ℝ)⁻¹ *
              ((μ₁ (Sum.inl ((m0, m1), st))).toReal *
                ∑ tail : Fin d → X, ∑ y : BitString mLen,
                  Pr[(saltedVdeStage2 B st ⟨a, x0, m + y⟩).run fun q =>
                    pure (plantChain H a (chainVec x0 tail) y q)]) =
              (μ₁ (Sum.inl ((m0, m1), st))).toReal *
                ((Fintype.card (BitString mLen) : ℝ)⁻¹ * (Fintype.card (Fin d → X) : ℝ)⁻¹ *
                  ∑ tail : Fin d → X, ∑ y : BitString mLen,
                    Pr[(saltedVdeStage2 B st ⟨a, x0, m + y⟩).run fun q =>
                      pure (plantChain H a (chainVec x0 tail) y q)]) by ring, hrew]
          simp_rw [← Finset.mul_sum]
          ring
    have hrhs : ((μ₁.bind fun r =>
          match r with
          | .inr b => PMF.pure b
          | .inl (_, st) =>
            (PMF.uniformOfFintype (Fin d → X)).bind fun tail =>
              (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
                (runWith (stubNoYStep H a (chainVec x0 tail))
                  (saltedVdeStage2 B st ⟨a, x0, c⟩) 0).map Prod.fst) true).toReal =
        ∑' r, (μ₁ r).toReal *
          match r with
          | .inr b => (PMF.pure b true).toReal
          | .inl (_, st) =>
            (Fintype.card (BitString mLen) : ℝ)⁻¹ * ∑ c : BitString mLen,
              (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
                (((runWith (stubNoYStep H a (chainVec x0 tail))
                  (saltedVdeStage2 B st ⟨a, x0, c⟩) 0).map Prod.fst) true).toReal := by
      rw [Probability.PMF.bind_apply_toReal_tsum]
      refine tsum_congr fun r => ?_
      cases r with
      | inr b => rfl
      | inl p =>
        congr 1
        simp_rw [Probability.PMF.bind_apply_toReal,
          Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        ring
    rw [hmid, hrhs]
    refine abs_tsum_pmf_sub_le μ₁ _ _ ?_ ?_ ?_
    · intro r
      cases r with
      | inr b => exact ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩
      | inl _ =>
        have hT : (0 : ℝ) < Fintype.card (Fin d → X) := by exact_mod_cast Fintype.card_pos
        have hB : (0 : ℝ) < Fintype.card (BitString mLen) := by exact_mod_cast Fintype.card_pos
        refine ⟨by positivity, ?_⟩
        refine (mul_le_mul_of_nonneg_left
          (Finset.sum_le_card_nsmul Finset.univ _ 1 fun _ _ =>
            (mul_le_mul_of_nonneg_left
              (Finset.sum_le_card_nsmul Finset.univ _ 1 fun _ _ =>
                pmf_toReal_le_one _ _) (by positivity)).trans_eq (by simp))
          (by positivity)).trans_eq (by simp)
    · intro r
      cases r with
      | inr b => exact ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩
      | inl _ =>
        have hT : (0 : ℝ) < Fintype.card (Fin d → X) := by exact_mod_cast Fintype.card_pos
        have hB : (0 : ℝ) < Fintype.card (BitString mLen) := by exact_mod_cast Fintype.card_pos
        refine ⟨by positivity, ?_⟩
        refine (mul_le_mul_of_nonneg_left
          (Finset.sum_le_card_nsmul Finset.univ _ 1 fun _ _ =>
            (mul_le_mul_of_nonneg_left
              (Finset.sum_le_card_nsmul Finset.univ _ 1 fun _ _ =>
                pmf_toReal_le_one _ _) (by positivity)).trans_eq (by simp))
          (by positivity)).trans_eq (by simp)
    · intro r
      cases r with
      | inr _ => simp only [PMF.pure_apply, Bool.true_eq, sub_self, abs_zero]; positivity
      | inl p =>
        rcases p with ⟨⟨m0, m1⟩, st⟩
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card (BitString mLen) : ℝ)⁻¹)]
        refine (mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun c _ =>
            abs_plantChain_sub_stubNoY_le H a x0 (c + if side then m1 else m0)
              (saltedVdeStage2 B st ⟨a, x0, c⟩)
              (isQueryBounded_saltedVdeStage2 (hT₂ st ⟨a, x0, c⟩)) hTd)
          (by positivity : (0 : ℝ) ≤ (Fintype.card (BitString mLen) : ℝ)⁻¹)).trans_eq ?_
        have hB : (0 : ℝ) < Fintype.card (BitString mLen) := by exact_mod_cast Fintype.card_pos
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hB.ne']
  exact (abs_sub_le _ mid _).trans (add_le_add h1 h2)

public theorem abs_avg_realSalt_sub_stubMid_le [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] {P T₂ : ℕ}
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P)
    (side : Bool) (B : VdeOnline Salt X State mLen d)
    (hT₂ : ∀ st ct, (B (some (st, ct))).IsQueryBounded T₂) (hTd : T₂ ≤ d)
    {a : Salt} (ha : a ∉ badSalts O) :
    |∑ H, (O.toPMF H).toReal * (realSaltProb side B H a - stubMidProb B H a)| ≤
      ∑ H, (O.toPMF H).toReal *
        (stage1HitProb H a B + (T₂ : ℝ) / (Fintype.card X : ℝ)) := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hsub : ∑ H, (O.toPMF H).toReal * (realSaltProb side B H a - stubMidProb B H a) =
      (∑ H, (O.toPMF H).toReal * realSaltProb side B H a) -
      (∑ H, (O.toPMF H).toReal * stubMidProb B H a) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsub, realSaltProb_eq_avg O side B ha, ← Finset.sum_sub_distrib]
  have hstub_rew : ∀ H, stubMidProb B H a =
      (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
        (((ProbComp.eval ((B none).run fun q => pure (H q))).bind fun r =>
          match r with
          | .inr b => PMF.pure b
          | .inl (_, st) =>
            (PMF.uniformOfFintype (Fin d → X)).bind fun tail =>
              (PMF.uniformOfFintype (BitString mLen)).bind fun c =>
                (runWith (stubNoYStep H a (chainVec x0 tail))
                  (saltedVdeStage2 B st ⟨a, x0, c⟩) 0).map Prod.fst) true).toReal := by
    intro H
    unfold stubMidProb
    simp_rw [Probability.PMF.bind_apply_toReal_tsum]
    rw [show (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X, ∑' r,
          (ProbComp.eval ((B none).run fun q => pure (H q)) r).toReal * _ =
        (Fintype.card X : ℝ)⁻¹ * ∑' r,
          (ProbComp.eval ((B none).run fun q => pure (H q)) r).toReal * ∑ x0 : X, _ by
      congr 1
      exact tsum_pmf_mul_sum (C := 1) _ _ fun _ _ => ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩,
      ← tsum_mul_left]
    refine tsum_congr fun r => ?_
    cases r with
    | inr b =>
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hX.ne']
    | inl p =>
      simp_rw [Probability.PMF.bind_apply_toReal,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
      ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [hstub_rew H, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card X : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun x0 _ =>
      abs_avg_stage1_real_sub_stub_le side B hT₂ hTd H a x0) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hX.ne']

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
  have hterm : ∀ a : Salt,
      |∑ H, (O.toPMF H).toReal * (realSaltProb false B H a - target H a)| ≤
        (if a ∈ badSalts O then (1 : ℝ) else 0) +
          2 * ∑ H, (O.toPMF H).toReal *
            (stage1HitProb H a B + (T₂ : ℝ) / (Fintype.card X : ℝ)) := fun a => by
    by_cases ha : a ∈ badSalts O
    · simp only [ha, ↓reduceIte]
      have h1 : |∑ H, (O.toPMF H).toReal * (realSaltProb false B H a - target H a)| ≤ 1 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun H _ => ?_).trans_eq
          (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul])
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hr0 : 0 ≤ realSaltProb false B H a := ENNReal.toReal_nonneg
        have hr1 : realSaltProb false B H a ≤ 1 := pmf_toReal_le_one _ _
        have ht := htarget01 H a
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hnn : 0 ≤ ∑ H, (O.toPMF H).toReal *
          (stage1HitProb H a B + (T₂ : ℝ) / (Fintype.card X : ℝ)) :=
        Finset.sum_nonneg fun H _ => mul_nonneg ENNReal.toReal_nonneg
          (add_nonneg ENNReal.toReal_nonneg (by positivity))
      linarith
    · simp only [ha, ↓reduceIte, zero_add]
      have hsplit : ∑ H, (O.toPMF H).toReal * (realSaltProb false B H a - target H a) =
          (∑ H, (O.toPMF H).toReal * (realSaltProb false B H a - stubMidProb B H a)) -
          (∑ H, (O.toPMF H).toReal * (target H a - stubMidProb B H a)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsplit]
      linarith [abs_sub
        (∑ H, (O.toPMF H).toReal * (realSaltProb false B H a - stubMidProb B H a))
        (∑ H, (O.toPMF H).toReal * (target H a - stubMidProb B H a)),
        abs_avg_realSalt_sub_stubMid_le O false B hB.2 hTd ha, htarget a ha]
  have hsum : |∑ a : Salt, ∑ H, (O.toPMF H).toReal * (realSaltProb false B H a - target H a)| ≤
      ∑ a : Salt, ((if a ∈ badSalts O then (1 : ℝ) else 0) +
        2 * ∑ H, (O.toPMF H).toReal *
          (stage1HitProb H a B + (T₂ : ℝ) / (Fintype.card X : ℝ))) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => hterm a)
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hsum
  have hhit : ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
        (stage1HitProb H a B + (T₂ : ℝ) / (Fintype.card X : ℝ)) ≤
      (T₁ : ℝ) + (Fintype.card Salt : ℝ) * ((T₂ : ℝ) / (Fintype.card X : ℝ)) := by
    rw [Finset.sum_comm]
    calc ∑ H, ∑ a : Salt, (O.toPMF H).toReal * _
        = ∑ H, (O.toPMF H).toReal *
            ((∑ a : Salt, stage1HitProb H a B) +
              (Fintype.card Salt : ℝ) * ((T₂ : ℝ) / (Fintype.card X : ℝ))) :=
          Finset.sum_congr rfl fun H _ => by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul]
      _ ≤ ∑ H, (O.toPMF H).toReal *
            ((T₁ : ℝ) + (Fintype.card Salt : ℝ) * ((T₂ : ℝ) / (Fintype.card X : ℝ))) :=
          Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
            (add_le_add (sum_stage1HitProb_le H hB.1) le_rfl) ENNReal.toReal_nonneg
      _ = _ := by rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul]
  have hbad : ((badSalts O).card : ℝ) ≤ (P : ℝ) := by exact_mod_cast card_badSalts_le O
  have htot := mul_le_mul_of_nonneg_left
    (hsum.trans (add_le_add hbad (mul_le_mul_of_nonneg_left hhit (by norm_num : (0 : ℝ) ≤ 2))))
    (by positivity : (0 : ℝ) ≤ (Fintype.card Salt : ℝ)⁻¹)
  refine htot.trans_eq ?_
  push_cast
  field_simp [hS.ne']
  ring


end Helpers

end Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc
