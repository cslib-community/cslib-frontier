/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.AnonDefs
import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.AnonHybrids
import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceMemo
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted RingCT Signer Anonymity in `BF-ROM` Reducing to DDH

Proves the concrete `(P, T)`-`BF-ROM` signer-anonymity bound reducing to the trapdoor-free DDH
target game `ringCTDDHGame`:

```
Adv_Anon(B) <= P / |Salt| + 2 * (n * T + n.choose 2) / |G| + n * (Adv_DDH(false) + Adv_DDH(true))
```

## Main results

* `Cslib.Crypto.AIROM.SaltedRingCT.bfrom_ringCTAnon_le`: concrete `(P, T)`-`BF-ROM`
  signer-anonymity bound reducing to `ringCTDDHGame`.
-/

namespace Cslib.Crypto.AIROM.SaltedRingCT

open Cslib.Probability Cslib.ProbOracleComp

section AnonProof

variable {q n k : ℕ} {Salt G M State : Type} [Fact q.Prime]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
  [Fintype M] [DecidableEq M] [NeZero n]

private theorem anonReal_eq_bind_slice {P : ℕ} (g h : G) (e : G ≃ ZMod q) (side : Bool)
    (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : RingCTAnonOnline Salt G M State q n k) :
    bfromGame O (ringCTAnonExp g h e side) B =
      (PMF.uniformOfFintype Salt).bind fun a => Internal.anonRealSlice g h e side a O B := by
  simp only [bfromGame_eq, evalAgainstOracle, ringCTAnonExp, Internal.anonRealSlice,
    run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm O.toPMF]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_comm O.toPMF]
  refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun H =>
    congrArg (PMF.bind _) (funext fun r1 => ?_)))
  cases r1 with
  | guess b => simp [ProbComp.eval_pure]
  | sign req st =>
    by_cases hv : ringCTAnonReqValid g h req
    · simp only [hv, ↓reduceIte, run_bind, ProbComp.eval_bind, PMF.monad_bind_eq_bind]
      refine congrArg (PMF.bind _) (funext fun _ =>
        congrArg (PMF.bind _) (funext fun r2 => ?_))
      cases r2 <;> simp [ProbComp.eval_pure]
    · simp [hv, ProbComp.eval_pure]

omit [Nonempty Salt] in
private theorem anonReal_vs_sim_slice {P T : ℕ} (g h : G) (hg : g ≠ 0) (e : G ≃ ZMod q)
    (side : Bool) (a : Salt) (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (ha : a ∉ O.fixed.image Prod.fst) (B : RingCTAnonOnline Salt G M State q n k)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (Internal.anonRealSlice g h e side a O B)
      (O.toPMF.bind fun H0 => Internal.anonSimSlice g h e side a H0 B) : ℝ) ≤
      ((n * T + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ) := by
  have hr : Internal.anonRealSlice g h e side a O B =
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun x =>
      O.toPMF.bind fun H0 =>
      (PMF.uniformOfFintype (G → G)).bind fun hp =>
      (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
      ProbComp.eval ((B ⟨a, fun i => x i • g, none⟩).run
        (fun d => pure (combineSlice e a H0 hp hc d))) >>= fun r1 =>
        match r1 with
        | .guess b => PMF.pure b
        | .sign req st =>
          if ringCTAnonReqValid g h req then
            let π := if side then req.i1 else req.i0
            let z := if side then req.z1 else req.z0
            let tx : RingCTTx G M q n k :=
              ⟨fun i => ⟨x i • g, req.comms i⟩, req.outs, req.fee, req.msg⟩
            ProbComp.eval ((mlsagSignOracle g h e a tx π (x π) z).run
                (fun d => pure (combineSlice e a H0 hp hc d))) >>=
              fun σ => Internal.stage2Law e a (fun i => x i • g) H0 hp B st (σ, hc)
          else PMF.pure false := by
    simp only [Internal.anonRealSlice]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    rw [Internal.bitFixing_bind_good_salt e O ha]
    rfl
  rw [hr]
  simp only [Internal.anonSimSlice]
  rw [PMF.bind_comm O.toPMF]
  refine Game.advantage_bind_le _ _ _ fun x => ?_
  refine Game.advantage_bind_le _ _ _ fun H0 => ?_
  refine Game.advantage_bind_le _ _ _ fun hp =>
    Internal.real_vs_sim_fixed_slice g h hg e side a x H0 hp B hB

private theorem anon_ddh_diff_eq {P : ℕ} (g h : G) (e : G ≃ ZMod q) (side : Bool)
    (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : RingCTAnonOnline Salt G M State q n k) :
    let badSalts : Finset Salt := O.fixed.image Prod.fst
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (if a ∉ badSalts then
      ((O.toPMF.bind fun H0 => Internal.anonSimSlice g h e side a H0 B) true).toReal -
        ((O.toPMF.bind fun H0 => Internal.anonRandSlice g h e a H0 B) true).toReal
      else 0) =
    (n : ℝ) * (((ringCTDDHGame g h e side false O B) true).toReal -
      ((ringCTDDHGame g h e side true O B) true).toReal) := by
  intro badSalts
  have hg_eq (ds : Bool) : ((ringCTDDHGame g h e side ds O B) true).toReal =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, if a ∉ badSalts then
        ((Internal.ringCTDDHSlice g h e side ds a O B) true).toReal else 0 := by
    rw [ringCTDDHGame, PMF.bind_apply_toReal,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    by_cases ha : a ∈ badSalts
    · rw [ite_eq_left ha, ite_eq_right (not_not.mpr ha)]
      simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero]
    · rw [ite_eq_right ha, ite_eq_left ha]
      rfl
  rw [hg_eq false, hg_eq true, ← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm (n : ℝ)]
  refine congrArg ((Fintype.card Salt : ℝ)⁻¹ * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∉ badSalts
  · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left ha]
    exact Internal.sim_sub_rand_eq_n_mul_ddh g h e side a O B
  · simp [ha]

private theorem anon_abs_triangle (b r0 d0 d1 r1 : ℝ) :
    |b + r0 + d0 - d1 + r1| ≤ |b| + |r0| + |d0| + |d1| + |r1| := by
  have h1 := abs_add_le (b + r0 + d0 - d1) r1
  have h2 := abs_sub (b + r0 + d0) d1
  have h3 := abs_add_le (b + r0) d0
  have h4 := abs_add_le b r0
  linarith

private theorem abs_avg_bad_le {α : Type} [Fintype α] [DecidableEq α] {P : ℕ}
    (bad : Finset α) (hbad : bad.card ≤ P) (p0 p1 : α → ℝ)
    (hp0 : ∀ a, 0 ≤ p0 a ∧ p0 a ≤ 1) (hp1 : ∀ a, 0 ≤ p1 a ∧ p1 a ≤ 1) :
    |(Fintype.card α : ℝ)⁻¹ * ∑ a : α, if a ∈ bad then p0 a - p1 a else 0| ≤
      (P : ℝ) / (Fintype.card α : ℝ) := by
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ (Fintype.card α : ℝ)⁻¹ * ∑ a : α, if a ∈ bad then (1 : ℝ) else 0 :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun a _ => by
            split_ifs
            · exact abs_le.mpr ⟨by linarith [(hp0 a).1, (hp1 a).2],
                by linarith [(hp0 a).2, (hp1 a).1]⟩
            · simp)) (by positivity)
    _ = ((bad.card : ℕ) : ℝ) / (Fintype.card α : ℝ) := by simp [div_eq_inv_mul]
    _ ≤ (P : ℝ) / (Fintype.card α : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hbad) (Nat.cast_nonneg _)

/-- Concrete `(P, T)`-`BF-ROM` signer-anonymity bound reducing to the trapdoor-free DDH target
game `ringCTDDHGame`. Valid at all boundaries `P = 0`, `T = 0`, `n = 1`, and `|Salt| = 1`. -/
public theorem bfrom_ringCTAnon_le {P T : ℕ} (g h : G) (hg : g ≠ 0) (e : G ≃ ZMod q)
    (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : RingCTAnonOnline Salt G M State q n k) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (ringCTAnonExp g h e false) B)
      (bfromGame O (ringCTAnonExp g h e true) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        2 * (((n * T + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ)) +
        (n : ℝ) * (Game.advantage
            (ringCTDDHGame g h e false false O B) (ringCTDDHGame g h e false true O B) : ℝ) +
        (n : ℝ) * (Game.advantage
            (ringCTDDHGame g h e true false O B) (ringCTDDHGame g h e true true O B) : ℝ) := by
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  let fBad : ℝ := (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, if a ∈ badSalts then
    (Internal.anonRealSlice g h e false a O B true).toReal -
      (Internal.anonRealSlice g h e true a O B true).toReal else 0
  let fRS (side : Bool) : ℝ := (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, if a ∉ badSalts then
    (Internal.anonRealSlice g h e side a O B true).toReal -
      ((O.toPMF.bind fun H0 => Internal.anonSimSlice g h e side a H0 B) true).toReal else 0
  let fSR (side : Bool) : ℝ := (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, if a ∉ badSalts then
    ((O.toPMF.bind fun H0 => Internal.anonSimSlice g h e side a H0 B) true).toReal -
      ((O.toPMF.bind fun H0 => Internal.anonRandSlice g h e a H0 B) true).toReal else 0
  rw [anonReal_eq_bind_slice g h e false O B, anonReal_eq_bind_slice g h e true O B,
    Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    PMF.bind_apply_toReal, PMF.bind_apply_toReal,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
    ← sub_div, ← Finset.sum_sub_distrib, div_eq_inv_mul]
  have hsplit : (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
      ((Internal.anonRealSlice g h e false a O B true).toReal -
        (Internal.anonRealSlice g h e true a O B true).toReal) =
      fBad + fRS false + fSR false - fSR true + (-fRS true) := by
    simp only [fBad, fRS, fSR, sub_eq_add_neg, ← mul_neg, ← Finset.sum_neg_distrib,
      ← mul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ badSalts <;> simp [ha])
  have hb_bad : |fBad| ≤ (P : ℝ) / (Fintype.card Salt : ℝ) :=
    abs_avg_bad_le badSalts (Finset.card_image_le.trans O.card_le)
      (fun a => (Internal.anonRealSlice g h e false a O B true).toReal)
      (fun a => (Internal.anonRealSlice g h e true a O B true).toReal)
      (fun a => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ true⟩)
      (fun a => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ true⟩)
  have hb_rs (side : Bool) : |fRS side| ≤
      ((n * T + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ (Fintype.card Salt : ℝ)⁻¹ * ∑ _a : Salt,
            ((n * T + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ => by
              by_cases ha : a ∉ badSalts
              · have hrs := anonReal_vs_sim_slice g h hg e side a O ha B hB
                rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at hrs
                rwa [ite_eq_left ha]
              · simp only [ha, ↓reduceIte, abs_zero]
                positivity)) (by positivity)
      _ = ((n * T + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  have hd (side : Bool) : |fSR side| = (n : ℝ) * (Game.advantage
      (ringCTDDHGame g h e side false O B) (ringCTDDHGame g h e side true O B) : ℝ) := by
    rw [show fSR side = _ from anon_ddh_diff_eq g h e side O B, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n), Game.coe_advantage,
      Game.coe_succProbability, Game.coe_succProbability]
  have htri := anon_abs_triangle fBad (fRS false) (fSR false) (fSR true) (-fRS true)
  rw [abs_neg, hd false, hd true] at htri
  rw [hsplit]
  linarith [hb_bad, hb_rs false, hb_rs true]

end AnonProof

end Cslib.Crypto.AIROM.SaltedRingCT
