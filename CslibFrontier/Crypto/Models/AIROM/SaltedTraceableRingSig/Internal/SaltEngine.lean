/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Games
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.SqrtExpect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Internal Salt-Freshness, Resampling, Routing, and Asymptotic Engine for Salted TRS

Internal proof scaffolding shared across `TagLink`, `ForkEngine`, `Forge`, `Exculp`, and `Anon`
(not re-exported from the public umbrella `SaltedTraceableRingSig.lean`):

* Salt-freshness `BF-ROM` splits (`bfrom_trs_search_le`, `bfrom_trs_dist_le`,
  `bfrom_trs_search_sqrt_le`) and slice resampling helpers (`bind_resample_chal`,
  `bind_resample_tag`, `bind_resample_msg`, `uniformOracle_map_comp_equiv`) built directly on
  `BitFixingOracle.toPMF_bind_bind_extend`.
* Single-coordinate oracle routing (`routeChalSnd`, `routeMsgFst`) for lazy-oracle simulation
  (the underlying lazy/planting/latch lemmas live in `LazyEngine`).
* Balanced-budget `Negligible` helpers (`negligible_trs_search`, `negligible_trs_search_sqrt`,
  `negligible_trs_dist`) and zero-advice oracle-widening helpers.
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Salt-Freshness `BF-ROM` Splits -/

section SaltSplit

variable {Salt E R : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype E] [DecidableEq E] [Fintype R] [Nonempty R]

omit [DecidableEq Salt] [Fintype E] [DecidableEq E] [Fintype R] [Nonempty R] in
private theorem avg_outside_bad_le {P : ℕ} (bad : Finset Salt) (hbad : bad.card ≤ P)
    (f : Salt → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hf1 : ∀ a, f a ≤ 1)
    (hf : ∀ a, a ∉ bad → f a ≤ ε) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, f a ≤ (P : ℝ) / (Fintype.card Salt : ℝ) + ε := by
  classical
  have hS : (0 : ℝ) < Fintype.card Salt := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ a : Salt, f a ≤ (bad.card : ℝ) + (Fintype.card Salt : ℝ) * ε := by
    calc ∑ a : Salt, f a
        ≤ ∑ a : Salt, ((if a ∈ bad then (1 : ℝ) else 0) + ε) := Finset.sum_le_sum fun a _ => by
          by_cases ha : a ∈ bad
          · simpa [ha] using (hf1 a).trans (le_add_of_nonneg_right hε)
          · simpa [ha] using hf a ha
      _ = (bad.card : ℝ) + (Fintype.card Salt : ℝ) * ε := by
          simp [Finset.sum_add_distrib, Finset.sum_ite_mem]
  have h1 : (Fintype.card Salt : ℝ)⁻¹ * (bad.card : ℝ) ≤ (P : ℝ) / (Fintype.card Salt : ℝ) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hbad) (by positivity)
  have h2 : (Fintype.card Salt : ℝ)⁻¹ * ((Fintype.card Salt : ℝ) * ε) = ε :=
    inv_mul_cancel_left₀ hS.ne' ε
  have h3 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hS.le)
  linarith

private theorem prob_sample_salt_eval {P : ℕ} (O : BitFixingOracle (Salt × E) R P)
    (body : Salt → ProbOracleComp (fun _ : Salt × E => R) Bool) :
    Pr[evalAgainstOracle O.toPMF (ProbOracleComp.sample ($ᵗ Salt) >>= body)] =
      (Fintype.card Salt : ℝ)⁻¹ *
        ∑ a : Salt, Pr[evalAgainstOracle O.toPMF (body a)] := by
  have heq : evalAgainstOracle O.toPMF (ProbOracleComp.sample ($ᵗ Salt) >>= body) =
      (PMF.uniformOfFintype Salt).bind fun a => evalAgainstOracle O.toPMF (body a) := by
    simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    exact PMF.bind_comm _ _ _
  rw [heq, Probability.PMF.bind_apply_toReal]
  simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]

/-- Salt-freshness `BF-ROM` search bound: if every salt-fresh `a` yields probability `<= eps`,
sampling `a` uniformly yields `<= P / |Salt| + eps`. -/
public theorem bfrom_trs_search_le {P : ℕ} (O : BitFixingOracle (Salt × E) R P)
    (body : Salt → ProbOracleComp (fun _ : Salt × E => R) Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (hfresh : ∀ a : Salt, (∀ d ∈ O.fixed, d.1 ≠ a) →
      Pr[evalAgainstOracle O.toPMF (body a)] ≤ ε) :
    Pr[evalAgainstOracle O.toPMF (ProbOracleComp.sample ($ᵗ Salt) >>= body)] ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ε := by
  rw [prob_sample_salt_eval]
  refine avg_outside_bad_le (O.fixed.image Prod.fst) (Finset.card_image_le.trans O.card_le) _
    hε (fun a => Probability.PMF.toReal_apply_le_one _ _) fun a ha =>
      hfresh a fun d hd hda => ha (Finset.mem_image.mpr ⟨d, hd, hda⟩)

/-- Salt-freshness `BF-ROM` distinguishing bound for non-negative `eps`. -/
public theorem bfrom_trs_dist_le {P : ℕ} (O : BitFixingOracle (Salt × E) R P)
    (body₀ body₁ : Salt → ProbOracleComp (fun _ : Salt × E => R) Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (hfresh : ∀ a : Salt, (∀ d ∈ O.fixed, d.1 ≠ a) →
      (Game.advantage (evalAgainstOracle O.toPMF (body₀ a))
        (evalAgainstOracle O.toPMF (body₁ a)) : ℝ) ≤ ε) :
    (Game.advantage (evalAgainstOracle O.toPMF (ProbOracleComp.sample ($ᵗ Salt) >>= body₀))
      (evalAgainstOracle O.toPMF (ProbOracleComp.sample ($ᵗ Salt) >>= body₁)) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ε := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    prob_sample_salt_eval, prob_sample_salt_eval, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  refine avg_outside_bad_le (O.fixed.image Prod.fst) (Finset.card_image_le.trans O.card_le) _ hε
    (fun a => by
      have h0 := Probability.PMF.toReal_apply_le_one (evalAgainstOracle O.toPMF (body₀ a)) true
      have h1 := Probability.PMF.toReal_apply_le_one (evalAgainstOracle O.toPMF (body₁ a)) true
      exact abs_sub_le_iff.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := evalAgainstOracle O.toPMF
        (body₁ a) true)], by linarith [ENNReal.toReal_nonneg (a := evalAgainstOracle O.toPMF
        (body₀ a) true)]⟩)
    fun a ha => by
      have h := hfresh a fun d hd hda => ha (Finset.mem_image.mpr ⟨d, hd, hda⟩)
      rwa [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at h

/-- Salt-freshness `BF-ROM` search-plus-square-root bound: if every fresh salt `a` satisfies
`Pr[eval O (body a)] <= c + sqrt (k * Pr[g a])`, then sampling `a` uniformly satisfies
`Pr[eval O (sample Salt >>= body)] <= P / |Salt| + c + sqrt (k * Pr[uniform Salt >>= g])`. -/
public theorem bfrom_trs_search_sqrt_le {P : ℕ} (O : BitFixingOracle (Salt × E) R P)
    (body : Salt → ProbOracleComp (fun _ : Salt × E => R) Bool) (g : Salt → PMF Bool)
    {c k : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hfresh : ∀ a : Salt, (∀ d ∈ O.fixed, d.1 ≠ a) →
      Pr[evalAgainstOracle O.toPMF (body a)] ≤ c + Real.sqrt (k * Pr[g a])) :
    Pr[evalAgainstOracle O.toPMF (ProbOracleComp.sample ($ᵗ Salt) >>= body)] ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + c +
        Real.sqrt (k * Pr[(PMF.uniformOfFintype Salt).bind g]) := by
  let bad := O.fixed.image Prod.fst
  have hbad : bad.card ≤ P := Finset.card_image_le.trans O.card_le
  have hS : (0 : ℝ) < Fintype.card Salt := Nat.cast_pos.mpr Fintype.card_pos
  rw [prob_sample_salt_eval]
  let clean : Salt → PMF Bool := fun a =>
    if a ∈ bad then PMF.pure false else evalAgainstOracle O.toPMF (body a)
  have hjen := Probability.PMF.bind_apply_toReal_le_add_sqrt (PMF.uniformOfFintype Salt)
    clean g true true hk (c := c) fun a _ => by
      by_cases ha : a ∈ bad
      · simp only [clean, ha, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false, ENNReal.toReal_zero]
        linarith [Real.sqrt_nonneg (k * Pr[g a])]
      · simp only [clean, ha, ↓reduceIte]
        exact hfresh a fun d hd hda => ha (Finset.mem_image.mpr ⟨d, hd, hda⟩)
  rw [Probability.PMF.bind_apply_toReal] at hjen
  simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum] at hjen
  have hdiff : ∑ a : Salt, Pr[evalAgainstOracle O.toPMF (body a)] ≤
      (bad.card : ℝ) + ∑ a : Salt, (clean a true).toReal := by
    calc ∑ a : Salt, Pr[evalAgainstOracle O.toPMF (body a)]
        ≤ ∑ a : Salt, ((if a ∈ bad then (1 : ℝ) else 0) + (clean a true).toReal) :=
          Finset.sum_le_sum fun a _ => by
            by_cases ha : a ∈ bad
            · simp only [clean, ha, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false,
                ENNReal.toReal_zero, add_zero]
              exact Probability.PMF.toReal_apply_le_one _ _
            · simp [clean, ha]
      _ = (bad.card : ℝ) + ∑ a : Salt, (clean a true).toReal := by
          simp [Finset.sum_add_distrib, Finset.sum_ite_mem]
  have h1 : (Fintype.card Salt : ℝ)⁻¹ * (bad.card : ℝ) ≤ (P : ℝ) / (Fintype.card Salt : ℝ) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hbad) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hS.le)
  linarith

/-- Average absolute difference of a pair of bounded distributions outside a bad set `bad`. -/
private theorem avg_diff_outside_bad_le {bad : Finset Salt} (p : Bool → Salt → PMF Bool) :
    (Fintype.card Salt : ℝ)⁻¹ *
      |(∑ a : Salt, if a ∈ bad then (0 : ℝ) else Pr[p true a] - Pr[p false a])| ≤
      (Game.advantage ((PMF.uniformOfFintype Salt).bind (p true))
        ((PMF.uniformOfFintype Salt).bind (p false)) : ℝ) +
        (bad.card : ℝ) / (Fintype.card Salt : ℝ) := by
  have hS : (0 : ℝ) < Fintype.card Salt := Nat.cast_pos.mpr Fintype.card_pos
  have habs_one (q₁ q₂ : PMF Bool) : |Pr[q₁] - Pr[q₂]| ≤ 1 := abs_sub_le_iff.mpr
    ⟨by linarith [ENNReal.toReal_nonneg (a := q₂ true),
          Probability.PMF.toReal_apply_le_one q₁ true],
     by linarith [ENNReal.toReal_nonneg (a := q₁ true),
          Probability.PMF.toReal_apply_le_one q₂ true]⟩
  let d (a : Salt) := Pr[p true a] - Pr[p false a]
  have hadv : (Game.advantage ((PMF.uniformOfFintype Salt).bind (p true))
      ((PMF.uniformOfFintype Salt).bind (p false)) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * |∑ a : Salt, d a| := by
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
    simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum, ← mul_sub,
      ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hS)]
    rfl
  have hsp : (∑ a : Salt, if a ∈ bad then (0 : ℝ) else d a) =
      (∑ a : Salt, d a) - (∑ a : Salt, if a ∈ bad then d a else 0) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  have hb : |∑ a : Salt, if a ∈ bad then d a else 0| ≤ (bad.card : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun a => if a ∈ bad then (1 : ℝ) else 0) fun a _ => by
        by_cases ha : a ∈ bad
        · simpa only [ha, ↓reduceIte] using habs_one _ _
        · simp [ha]).trans_eq (by simp [Finset.sum_ite_mem])
  rw [hadv, div_eq_inv_mul, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change |∑ a : Salt, if a ∈ bad then (0 : ℝ) else d a| ≤ _
  rw [hsp]
  linarith [abs_sub (∑ a : Salt, d a) (∑ a : Salt, if a ∈ bad then d a else 0)]

omit [DecidableEq Salt] [Fintype E] [DecidableEq E] [Fintype R] [Nonempty R] in
/-- Salt-freshness `BF-ROM` distinguishing bound with a paired auxiliary difference term: if every
fresh salt `a` satisfies
`|(Pr[pR false a] - Pr[pR true a]) - L * ((Pr[pD true false a] - Pr[pD false false a]) -`
`(Pr[pD true true a] - Pr[pD false true a]))| <= eps`, then averaging over uniform `a` yields
`Adv(pR false, pR true) <= (1 + 2 * L) * (P / |Salt|) + eps +`
`L * (Adv(pD true false, pD false false) + Adv(pD true true, pD false true))`. -/
public theorem bfrom_trs_dist_pair_le {P : ℕ} (O : BitFixingOracle (Salt × E) R P)
    (pR : Bool → Salt → PMF Bool) (pD : Bool → Bool → Salt → PMF Bool)
    {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hfresh : ∀ a : Salt, (∀ d ∈ O.fixed, d.1 ≠ a) →
      |(Pr[pR false a] - Pr[pR true a]) -
        L * ((Pr[pD true false a] - Pr[pD false false a]) -
          (Pr[pD true true a] - Pr[pD false true a]))| ≤ ε) :
    (Game.advantage ((PMF.uniformOfFintype Salt).bind (pR false))
      ((PMF.uniformOfFintype Salt).bind (pR true)) : ℝ) ≤
      (1 + 2 * L) * ((P : ℝ) / (Fintype.card Salt : ℝ)) + ε +
        L * ((Game.advantage ((PMF.uniformOfFintype Salt).bind (pD true false))
              ((PMF.uniformOfFintype Salt).bind (pD false false)) : ℝ) +
            (Game.advantage ((PMF.uniformOfFintype Salt).bind (pD true true))
              ((PMF.uniformOfFintype Salt).bind (pD false true)) : ℝ)) := by
  classical
  let bad := O.fixed.image Prod.fst
  have hS : (0 : ℝ) < Fintype.card Salt := Nat.cast_pos.mpr Fintype.card_pos
  have habs_one (q₁ q₂ : PMF Bool) : |Pr[q₁] - Pr[q₂]| ≤ 1 := abs_sub_le_iff.mpr
    ⟨by linarith [ENNReal.toReal_nonneg (a := q₂ true),
          Probability.PMF.toReal_apply_le_one q₁ true],
     by linarith [ENNReal.toReal_nonneg (a := q₁ true),
          Probability.PMF.toReal_apply_le_one q₂ true]⟩
  let r (a : Salt) := if a ∈ bad then Pr[pR false a] - Pr[pR true a] else
    (Pr[pR false a] - Pr[pR true a]) -
      L * ((Pr[pD true false a] - Pr[pD false false a]) -
        (Pr[pD true true a] - Pr[pD false true a]))
  let s₀ := ∑ a : Salt,
    if a ∈ bad then (0 : ℝ) else Pr[pD true false a] - Pr[pD false false a]
  let s₁ := ∑ a : Salt,
    if a ∈ bad then (0 : ℝ) else Pr[pD true true a] - Pr[pD false true a]
  have hdec : ∑ a : Salt, (Pr[pR false a] - Pr[pR true a]) = (∑ a : Salt, r a) + L * s₀ - L * s₁ :=
    by
      simp_rw [s₀, s₁, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by dsimp only [r]; split_ifs <;> ring
  have hrem : |∑ a : Salt, r a| ≤ (bad.card : ℝ) + (Fintype.card Salt : ℝ) * ε :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun a => (if a ∈ bad then (1 : ℝ) else 0) + ε) fun a _ => by
        dsimp only [r]
        split_ifs with ha
        · linarith [habs_one (pR false a) (pR true a)]
        · linarith [hfresh a fun d hd h => ha (Finset.mem_image.mpr ⟨d, hd, h⟩)]).trans_eq
        (by simp [Finset.sum_add_distrib, Finset.sum_ite_mem])
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
  simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hS)]
  have htri : |∑ a : Salt, (Pr[pR false a] - Pr[pR true a])| ≤
      |∑ a : Salt, r a| + L * (|s₀| + |s₁|) := by
    rw [hdec]
    have ha1 := abs_sub ((∑ a : Salt, r a) + L * s₀) (L * s₁)
    have ha2 := abs_add_le (∑ a : Salt, r a) (L * s₀)
    rw [abs_mul, abs_of_nonneg hL] at ha1 ha2
    linarith
  have hmul := mul_le_mul_of_nonneg_left (htri.trans (add_le_add hrem le_rfl))
    (inv_nonneg.mpr hS.le)
  rw [mul_add, mul_add, inv_mul_cancel_left₀ hS.ne', mul_left_comm, mul_add] at hmul
  have hbp : (bad.card : ℝ) / (Fintype.card Salt : ℝ) ≤ (P : ℝ) / (Fintype.card Salt : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_image_le.trans O.card_le)) hS.le
  have hbi := (div_eq_inv_mul (bad.card : ℝ) (Fintype.card Salt : ℝ)).symm
  nlinarith [avg_diff_outside_bad_le (bad := bad) (fun b => pD b false),
    avg_diff_outside_bad_le (bad := bad) (fun b => pD b true)]

end SaltSplit

/-! ### Oracle Projection Resampling on Fresh Salt `a` -/

section Resample

variable {Salt Issue M G : Type} {q n : ℕ}
  [Fintype Salt] [DecidableEq Salt] [Fintype Issue] [DecidableEq Issue]
  [Fintype M] [DecidableEq M] [Fintype G] [DecidableEq G] [Nonempty G] [NeZero q]

/-- Replace all challenge-oracle outputs `(a, inr ch)` by `(f1 ch, f2 ch)`. -/
@[expose] public def plantChal (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (f₂ : SaltedTRSChalQuery Issue M G n → ZMod q) :
    SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q
  | (a', .inr ch) => if a' = a then (f₁ ch, f₂ ch) else H₀ (a', .inr ch)
  | d => H₀ d

/-- Replace all tag-base outputs `(a, inl (inl tag))` by `(f1 tag, f2 tag)`. -/
@[expose] public def plantTag (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSTag Issue G n → G) (f₂ : SaltedTRSTag Issue G n → ZMod q) :
    SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q
  | (a', .inl (.inl tag)) => if a' = a then (f₁ tag, f₂ tag) else H₀ (a', .inl (.inl tag))
  | d => H₀ d

/-- Replace all message-base outputs `(a, inl (inr km))` by `(f1 km, f2 km)`. -/
@[expose] public def plantMsg (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSTag Issue G n × M → G) (f₂ : SaltedTRSTag Issue G n × M → ZMod q) :
    SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q
  | (a', .inl (.inr km)) => if a' = a then (f₁ km, f₂ km) else H₀ (a', .inl (.inr km))
  | d => H₀ d

/-- Split `uniformOracle X (A x B)` into independent `uniformOracle X A` and `uniformOracle X B`. -/
public theorem uniformOracle_prod_eq {X A B γ : Type} [Fintype X] [DecidableEq X] [Fintype A]
    [Nonempty A] [Fintype B] [Nonempty B] (φ : (X → A × B) → PMF γ) :
    (uniformOracle X (A × B)).bind φ =
      (uniformOracle X A).bind fun f₁ => (uniformOracle X B).bind fun f₂ =>
        φ (fun x => (f₁ x, f₂ x)) := by
  let e : (X → A) × (X → B) ≃ (X → A × B) :=
    { toFun := fun p x => (p.1 x, p.2 x)
      invFun := fun f => (fun x => (f x).1, fun x => (f x).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have h1 : uniformOracle X (A × B) =
      (PMF.uniformOfFintype ((X → A) × (X → B))).map e := by
    simpa [uniformOracle] using (Probability.PMF.uniformOfFintype_map_equiv e).symm
  have h2 : PMF.uniformOfFintype ((X → A) × (X → B)) =
      (uniformOracle X A).bind fun f₁ => (uniformOracle X B).map fun f₂ => (f₁, f₂) := by
    rw [← Probability.PMF.uniformOfFintype_prod]
    rfl
  rw [h1, h2, PMF.bind_map, PMF.bind_bind]
  simp only [PMF.bind_map]
  rfl

/-- Resample an unconstrained `uniformOracle K V` through an equivalence `e` from `U` to `V`. -/
public theorem uniformOracle_map_comp_equiv {K U V γ : Type} [Fintype K] [DecidableEq K]
    [Fintype U] [Nonempty U] [Fintype V] [Nonempty V] (e : U ≃ V) (φ : (K → V) → PMF γ) :
    (uniformOracle K V).bind φ = (uniformOracle K U).bind fun u => φ (fun k => e (u k)) := by
  let E : (K → U) ≃ (K → V) := Equiv.arrowCongr (Equiv.refl K) e
  have h : uniformOracle K V = (uniformOracle K U).map E := by
    simpa [uniformOracle] using (Probability.PMF.uniformOfFintype_map_equiv E).symm
  rw [h, PMF.bind_map]
  rfl

/-- Resample an injective slice into `SaltedTRSDomain` disjoint from `O.fixed` as independent
`G`- and `ZMod q`-valued uniform oracles. -/
private theorem resample_inj_prod {N ε : Type} [Fintype N] [DecidableEq N] {P : ℕ}
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    {e : N → SaltedTRSDomain Salt Issue M G n} (he : Function.Injective e)
    (hfree : ∀ x, e x ∉ O.fixed)
    (plant : (SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) →
      (N → G) → (N → ZMod q) → SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (hplant : ∀ H₀ f₁ f₂ d,
      Function.extend e (fun x => (f₁ x, f₂ x)) H₀ d = plant H₀ f₁ f₂ d)
    (φ : (SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) → PMF ε) :
    O.toPMF.bind φ = O.toPMF.bind fun H₀ =>
      (uniformOracle N G).bind fun f₁ => (uniformOracle N (ZMod q)).bind fun f₂ =>
        φ (plant H₀ f₁ f₂) := by
  rw [← O.toPMF_bind_bind_extend he hfree φ]
  refine congrArg (O.toPMF.bind ·) (funext fun H₀ => (uniformOracle_prod_eq _).trans ?_)
  exact congrArg _ (funext fun f₁ => congrArg _ (funext fun f₂ =>
    congrArg φ (funext (hplant H₀ f₁ f₂))))

/-- Resampling `(a, inr ch)` on a fresh salt equals `plantChal`. -/
public theorem bind_resample_chal {ε : Type} {P : ℕ}
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    {a : Salt} (ha : ∀ d ∈ O.fixed, d.1 ≠ a)
    (φ : (SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) → PMF ε) :
    O.toPMF.bind φ = O.toPMF.bind fun H₀ =>
      (uniformOracle (SaltedTRSChalQuery Issue M G n) G).bind fun f₁ =>
        (uniformOracle (SaltedTRSChalQuery Issue M G n) (ZMod q)).bind fun f₂ =>
          φ (plantChal a H₀ f₁ f₂) := by
  have he : Function.Injective (fun ch : SaltedTRSChalQuery Issue M G n =>
      ((a, Sum.inr ch) : SaltedTRSDomain Salt Issue M G n)) := fun _ _ h => by
    cases h
    rfl
  refine resample_inj_prod O he (fun _ h => ha _ h rfl) (plantChal a) (fun H₀ f₁ f₂ d => ?_) φ
  rcases d with ⟨a', _ | ch⟩
  · simp [plantChal, Function.extend_apply']
  · by_cases h : a' = a
    · subst h
      simp [plantChal, he.extend_apply]
    · have hn : ¬ ∃ c : SaltedTRSChalQuery Issue M G n,
          (a, Sum.inr c) = ((a', Sum.inr ch) : SaltedTRSDomain Salt Issue M G n) :=
        fun ⟨_, hc⟩ => h (Prod.mk.inj hc).1.symm
      simp [plantChal, h, Function.extend_apply' _ _ _ hn]

/-- Resampling `(a, inl (inl tag))` on a fresh salt equals `plantTag`. -/
public theorem bind_resample_tag {ε : Type} {P : ℕ}
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    {a : Salt} (ha : ∀ d ∈ O.fixed, d.1 ≠ a)
    (φ : (SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) → PMF ε) :
    O.toPMF.bind φ = O.toPMF.bind fun H₀ =>
      (uniformOracle (SaltedTRSTag Issue G n) G).bind fun f₁ =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun f₂ =>
          φ (plantTag a H₀ f₁ f₂) := by
  have he : Function.Injective (fun t : SaltedTRSTag Issue G n =>
      ((a, Sum.inl (Sum.inl t)) : SaltedTRSDomain Salt Issue M G n)) :=
    fun _ _ h => by
      cases h
      rfl
  refine resample_inj_prod O he (fun _ h => ha _ h rfl) (plantTag a) (fun H₀ f₁ f₂ d => ?_) φ
  rcases d with ⟨a', (t | _) | _⟩
  · by_cases h : a' = a
    · subst h
      simp [plantTag, he.extend_apply]
    · have hn : ¬ ∃ t' : SaltedTRSTag Issue G n,
          (a, Sum.inl (Sum.inl t')) =
            ((a', Sum.inl (Sum.inl t)) : SaltedTRSDomain Salt Issue M G n) :=
        fun ⟨_, hc⟩ => h (Prod.mk.inj hc).1.symm
      simp [plantTag, h, Function.extend_apply' _ _ _ hn]
  · simp [plantTag, Function.extend_apply']
  · simp [plantTag, Function.extend_apply']

/-- Resampling `(a, inl (inr km))` on a fresh salt equals `plantMsg`. -/
public theorem bind_resample_msg {ε : Type} {P : ℕ}
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    {a : Salt} (ha : ∀ d ∈ O.fixed, d.1 ≠ a)
    (φ : (SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) → PMF ε) :
    O.toPMF.bind φ = O.toPMF.bind fun H₀ =>
      (uniformOracle (SaltedTRSTag Issue G n × M) G).bind fun f₁ =>
        (uniformOracle (SaltedTRSTag Issue G n × M) (ZMod q)).bind fun f₂ =>
          φ (plantMsg a H₀ f₁ f₂) := by
  have he : Function.Injective (fun km : SaltedTRSTag Issue G n × M =>
      ((a, Sum.inl (Sum.inr km)) : SaltedTRSDomain Salt Issue M G n)) :=
    fun _ _ h => by
      cases h
      rfl
  refine resample_inj_prod O he (fun _ h => ha _ h rfl) (plantMsg a) (fun H₀ f₁ f₂ d => ?_) φ
  rcases d with ⟨a', (_ | km) | _⟩
  · simp [plantMsg, Function.extend_apply']
  · by_cases h : a' = a
    · subst h
      simp [plantMsg, he.extend_apply]
    · have hn : ¬ ∃ km' : SaltedTRSTag Issue G n × M,
          (a, Sum.inl (Sum.inr km')) =
            ((a', Sum.inl (Sum.inr km)) : SaltedTRSDomain Salt Issue M G n) :=
        fun ⟨_, hc⟩ => h (Prod.mk.inj hc).1.symm
      simp [plantMsg, h, Function.extend_apply' _ _ _ hn]
  · simp [plantMsg, Function.extend_apply']

/-- Route the challenge coordinate `(a, inr ch)` to an inner oracle `ChalQuery -> ZMod q`,
keeping all other queries fixed to `(H0, f1)`. -/
@[expose] public def routeChalSnd (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) :
    SaltedTRSDomain Salt Issue M G n →
      ProbOracleComp (fun _ : SaltedTRSChalQuery Issue M G n => ZMod q) (SaltedTRSOut G q)
  | (a', .inr ch) => if a' = a then (fun c => (f₁ ch, c)) <$> ProbOracleComp.query ch
      else pure (H₀ (a', .inr ch))
  | d => pure (H₀ d)

omit [Fintype Salt] [Fintype Issue] [DecidableEq Issue] [Fintype M] [DecidableEq M]
  [Fintype G] [DecidableEq G] [Nonempty G] [NeZero q] in
/-- Running `simulate (routeChalSnd ...)` against `f2` equals running `prog` against `plantChal`. -/
public theorem run_simulate_routeChalSnd {α : Type} (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) (f₂ : SaltedTRSChalQuery Issue M G n → ZMod q)
    (prog : SaltedTRSComp Salt Issue M G q n α) :
    (ProbOracleComp.simulate (routeChalSnd a H₀ f₁) prog).run (fun ch => pure (f₂ ch)) =
      prog.run (fun d => pure (plantChal a H₀ f₁ f₂ d)) := by
  rw [ProbOracleComp.run_simulate]
  congr 1
  funext d
  rcases d with ⟨a', _ | ch⟩
  · rfl
  · by_cases ha : a' = a
    · simp only [routeChalSnd, plantChal, ha, ↓reduceIte, run_map, run_query, map_pure]
    · simp only [routeChalSnd, plantChal, ha, ↓reduceIte, run_pure]

/-- Route the message-base coordinate `(a, inl (inr km))` to an inner oracle
`(Tag x M) -> G`, keeping all other queries fixed to `(H0, f2)`. -/
@[expose] public def routeMsgFst (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₂ : SaltedTRSTag Issue G n × M → ZMod q) :
    SaltedTRSDomain Salt Issue M G n →
      ProbOracleComp (fun _ : SaltedTRSTag Issue G n × M => G) (SaltedTRSOut G q)
  | (a', .inl (.inr km)) => if a' = a then (fun v => (v, f₂ km)) <$> ProbOracleComp.query km
      else pure (H₀ (a', .inl (.inr km)))
  | d => pure (H₀ d)

omit [Fintype Salt] [Fintype Issue] [DecidableEq Issue] [Fintype M] [DecidableEq M]
  [Fintype G] [DecidableEq G] [Nonempty G] [NeZero q] in
/-- Running `simulate (routeMsgFst ...)` against `f1` equals running `prog` against `plantMsg`. -/
public theorem run_simulate_routeMsgFst {α : Type} (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSTag Issue G n × M → G) (f₂ : SaltedTRSTag Issue G n × M → ZMod q)
    (prog : SaltedTRSComp Salt Issue M G q n α) :
    (ProbOracleComp.simulate (routeMsgFst a H₀ f₂) prog).run (fun km => pure (f₁ km)) =
      prog.run (fun d => pure (plantMsg a H₀ f₁ f₂ d)) := by
  rw [ProbOracleComp.run_simulate]
  congr 1
  funext d
  rcases d with ⟨a', (_ | km) | _⟩
  · rfl
  · by_cases ha : a' = a
    · simp only [routeMsgFst, plantMsg, ha, ↓reduceIte, run_map, run_query, map_pure]
    · simp only [routeMsgFst, plantMsg, ha, ↓reduceIte, run_pure]
  · rfl

/-- Converting a uniform oracle `K -> V` to lazy `memoize`. -/
public theorem bind_uniform_eq_memoize {K V α : Type} [Fintype K] [DecidableEq K]
    [Fintype V] [Nonempty V] (prog : ProbOracleComp (fun _ : K => V) α) :
    (uniformOracle K V).bind (fun f => ProbComp.eval (prog.run fun k => pure (f k))) =
      (ProbOracleComp.runWith (memoize fun _ : K => PMF.uniformOfFintype V)
        prog []).map Prod.fst := by
  simp_rw [← ProbOracleComp.interpret_pure_eq_eval_run]
  rw [uniformOracle, ← Probability.PMF.pi_uniformOfFintype]
  exact RandomOracle.interpret_prob_eq_memoize (fun _ => PMF.uniformOfFintype V) prog

end Resample

/-! ### Balanced-Budget `Negligible` Lifts -/

section AsymptoticHelpers

/-- Commute two independent `PMF.bind` layers past two inner `PMF.bind` layers. -/
public theorem bind_comm_2x2 {α₁ α₂ β₁ β₂ γ : Type} (μ₁ : PMF α₁) (μ₂ : PMF α₂)
    (ν₁ : PMF β₁) (ν₂ : PMF β₂) (f : α₁ → α₂ → β₁ → β₂ → PMF γ) :
    (μ₁.bind fun x₁ => μ₂.bind fun x₂ => ν₁.bind fun y₁ => ν₂.bind fun y₂ => f x₁ x₂ y₁ y₂) =
      ν₁.bind fun y₁ => ν₂.bind fun y₂ => μ₁.bind fun x₁ => μ₂.bind fun x₂ => f x₁ x₂ y₁ y₂ := by
  have swap1 : ∀ {A B C γ : Type} (p : PMF A) (q : PMF B) (r : PMF C) (g : A → B → C → PMF γ),
      (p.bind fun a => q.bind fun b => r.bind fun c => g a b c) =
        r.bind fun c => p.bind fun a => q.bind fun b => g a b c := fun p q r g => by
    simp_rw [PMF.bind_comm q r]
    exact PMF.bind_comm p r _
  rw [swap1 μ₁ μ₂ ν₁]
  refine congrArg (ν₁.bind ·) (funext fun y₁ => swap1 μ₁ μ₂ ν₂ _)

/-- Replacing coordinate `jStar` of a uniform finite vector by an independent uniform scalar
preserves uniformity. -/
public theorem uniform_update_coord {ι V β : Type} [Fintype ι] [DecidableEq ι]
    [Fintype V] [Nonempty V] (jStar : ι) (φ : (ι → V) → PMF β) :
    ((PMF.uniformOfFintype V).bind fun x =>
      (PMF.uniformOfFintype (ι → V)).bind fun r => φ (Function.update r jStar x)) =
      (PMF.uniformOfFintype (ι → V)).bind φ := by
  let e : V × (ι → V) ≃ V × (ι → V) :=
    { toFun := fun (x, r) => (r jStar, Function.update r jStar x)
      invFun := fun (y, sk) => (sk jStar, Function.update sk jStar y)
      left_inv := fun (x, r) => Prod.ext (Function.update_self jStar x r) (by
        ext j
        by_cases h : j = jStar <;> simp [h])
      right_inv := fun (y, sk) => Prod.ext (Function.update_self jStar y sk) (by
        ext j
        by_cases h : j = jStar <;> simp [h]) }
  have hL : ((PMF.uniformOfFintype V).bind fun x =>
      (PMF.uniformOfFintype (ι → V)).bind fun r => φ (Function.update r jStar x)) =
      (PMF.uniformOfFintype (V × (ι → V))).bind (fun p => φ (e p).2) := by
    rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, e]
    rfl
  rw [hL]
  conv_lhs => rw [← Probability.PMF.uniformOfFintype_map_equiv e.symm]
  simp only [PMF.bind_map, Function.comp_def, Equiv.apply_symm_apply]
  rw [← Probability.PMF.uniformOfFintype_prod_map_snd (α := V) (β := ι → V), PMF.bind_map]
  rfl

/-- Affine reparameterization `z => s^(-1) * (z * g - a0)` of a uniform scalar over `ZMod q`. -/
public theorem uniform_affine_equiv {q : ℕ} [Fact q.Prime] {G α : Type}
    [AddCommGroup G] [Module (ZMod q) G] {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g) {s : ZMod q} (hs : s ≠ 0)
    (a0 : G) (φ : G → PMF α) :
    (PMF.uniformOfFintype (ZMod q)).bind (fun z => φ (s⁻¹ • (z • g - a0))) =
      (PMF.uniformOfFintype (ZMod q)).bind fun u => φ (u • g) := by
  let eg := Equiv.ofBijective (fun w : ZMod q => w • g) hg
  let c := eg.symm a0
  let e : ZMod q ≃ ZMod q :=
    { toFun := fun u => s * u + c
      invFun := fun z => s⁻¹ * (z - c)
      left_inv := fun u => by simp [add_sub_cancel_right, inv_mul_cancel_left₀ hs]
      right_inv := fun z => by simp [mul_inv_cancel_left₀ hs, sub_add_cancel] }
  conv_lhs => rw [← Probability.PMF.uniformOfFintype_map_equiv e]
  rw [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun u => congrArg φ ?_)
  simp only [e, Equiv.coe_fn_mk]
  rw [add_smul, show c • g = a0 from eg.apply_symm_apply a0, add_sub_cancel_right, mul_smul,
    smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- Pointwise three-way real-probability bound survives `PMF.bind` (for any domain `alpha`). -/
public theorem bind_apply_toReal_le_three {α : Type} (μ : PMF α)
    (f g₁ g₂ g₃ : α → PMF Bool)
    (h : ∀ x, Pr[f x] ≤ Pr[g₁ x] + Pr[g₂ x] + Pr[g₃ x]) :
    Pr[μ.bind f] ≤ Pr[μ.bind g₁] + Pr[μ.bind g₂] + Pr[μ.bind g₃] := by
  have hne (p : PMF Bool) : p true ≠ ⊤ := PMF.apply_ne_top p true
  have htop (a b c : PMF Bool) : a true + b true + c true ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hne a, hne b⟩, hne c⟩
  have h1 : ∀ x, f x true ≤ g₁ x true + g₂ x true + g₃ x true := fun x => by
    have hx := h x
    rw [← ENNReal.toReal_add (hne _) (hne _),
      ← ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne _, hne _⟩) (hne _)] at hx
    exact (ENNReal.toReal_le_toReal (hne _) (htop _ _ _)).mp hx
  rw [← ENNReal.toReal_add (hne _) (hne _),
    ← ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne _, hne _⟩) (hne _)]
  refine ENNReal.toReal_mono (htop _ _ _) ?_
  simp only [PMF.bind_apply, ← tsum_add]
  exact tsum_le_tsum fun x => (mul_le_mul' le_rfl (h1 x)).trans_eq (by simp [mul_add])

/-- Balanced-budget search `Negligible` lift combining the `S = 0` pure-ROM bound with the
factor-2 presampling bound at `trsSearchBudget (S k) (T_exp k) k`. -/
public theorem negligible_trs_search {S T_exp saltCard : ℕ → ℕ} {rest : ℕ → ℝ≥0} {g : ℕ → ℝ≥0}
    (hT : PolynomiallyBounded T_exp)
    (hSalt : Negligible fun k => (S k : ℝ≥0) / (saltCard k : ℝ≥0))
    (hrest : Negligible rest)
    (hzero : ∀ᶠ k in Filter.atTop, S k = 0 → (g k : ℝ) ≤ (rest k : ℝ))
    (hpos : ∀ᶠ k in Filter.atTop, 1 ≤ S k →
      (g k : ℝ) ≤ 2 * ((trsSearchBudget (S k) (T_exp k) k : ℝ) / (saltCard k : ℝ) +
        (rest k : ℝ)) + (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) :
    Negligible g := by
  let poly : ℕ → ℕ := fun k => 2 * ((k + 2) * T_exp k)
  have hpoly : PolynomiallyBounded poly := by fun_prop
  have hle : ∀ᶠ k in Filter.atTop,
      (g k : ℝ) ≤ (poly k : ℝ) * ((S k : ℝ) / (saltCard k : ℝ)) + 2 * (rest k : ℝ) +
        ((2 : ℝ) ^ (k + 1))⁻¹ := by
    filter_upwards [hzero, hpos] with k hz hp
    by_cases hS : S k = 0
    · linarith [hz hS, NNReal.coe_nonneg (rest k),
        show (0 : ℝ) ≤ (poly k : ℝ) * ((S k : ℝ) / (saltCard k : ℝ)) by positivity,
        show (0 : ℝ) ≤ ((2 : ℝ) ^ (k + 1))⁻¹ by positivity]
    · have h1 := hp (Nat.one_le_iff_ne_zero.mpr hS)
      have hS1 : (1 : ℝ) ≤ (S k : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hS)
      have hnum : (trsSearchBudget (S k) (T_exp k) k : ℝ) ≤
          (((k + 2) * T_exp k : ℕ) : ℝ) * (S k : ℝ) := by
        simp only [trsSearchBudget]; push_cast
        have hsn : (S k : ℝ) + ((k : ℝ) + 1) ≤ ((k : ℝ) + 2) * (S k : ℝ) := by nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) (T_exp k)]
      have hdiv : (trsSearchBudget (S k) (T_exp k) k : ℝ) / (saltCard k : ℝ) ≤
          (((k + 2) * T_exp k : ℕ) : ℝ) * ((S k : ℝ) / (saltCard k : ℝ)) := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at h1
      simp only [poly, Nat.cast_mul, Nat.cast_ofNat]
      simp only [Nat.cast_mul] at hdiv
      linarith
  negligible eventually hle

private theorem sqrt_balance_le {num sc : ℕ} (hsc : 0 < sc) :
    let P : ℕ := Nat.sqrt (num * sc) + 1
    (P : ℝ) / (sc : ℝ) + 2 * Real.log 2 * (num : ℝ) / (P : ℝ) ≤
      3 * Real.sqrt ((num : ℝ) / (sc : ℝ)) + 1 / (sc : ℝ) := by
  intro P
  have hsc_pos : (0 : ℝ) < sc := Nat.cast_pos.mpr hsc
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hle_sqrt : (Nat.sqrt (num * sc) : ℝ) ≤ Real.sqrt ((num : ℝ) * (sc : ℝ)) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity), ← Nat.cast_mul, ← Nat.cast_pow]
    exact Nat.cast_le.mpr (by simpa [sq] using Nat.sqrt_le (num * sc))
  have hgt_sqrt : Real.sqrt ((num : ℝ) * (sc : ℝ)) ≤ (P : ℝ) := by
    rw [Real.sqrt_le_left hP_pos.le, ← Nat.cast_mul, ← Nat.cast_pow]
    exact Nat.cast_le.mpr (by simpa [sq] using (Nat.lt_succ_sqrt (num * sc)).le)
  have ht1 : (P : ℝ) / (sc : ℝ) ≤ Real.sqrt ((num : ℝ) / (sc : ℝ)) + 1 / (sc : ℝ) := by
    have hP_eq : (P : ℝ) = (Nat.sqrt (num * sc) : ℝ) + 1 := by simp [P]
    rw [hP_eq, add_div]
    refine add_le_add ((div_le_div_of_nonneg_right hle_sqrt hsc_pos.le).trans_eq ?_) le_rfl
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
    field_simp [(Real.sqrt_pos.mpr hsc_pos).ne']
    rw [Real.sq_sqrt hsc_pos.le]
  have ht2 : (num : ℝ) / (P : ℝ) ≤ Real.sqrt ((num : ℝ) / (sc : ℝ)) := by
    by_cases hn0 : num = 0
    · simp [hn0]
    · have hn_pos : (0 : ℝ) < num := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      refine (div_le_div_of_nonneg_left hn_pos.le
        (Real.sqrt_pos.mpr (mul_pos hn_pos hsc_pos)) hgt_sqrt).trans_eq ?_
      rw [Real.sqrt_mul hn_pos.le, Real.sqrt_div hn_pos.le]
      field_simp [(Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr hsc_pos).ne']
      rw [Real.sq_sqrt hn_pos.le]
  have hlog : 0 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 :=
    ⟨Real.log_nonneg (by norm_num), by linarith [Real.log_le_sub_one_of_pos two_pos]⟩
  rw [mul_div_assoc]
  have hmul : 2 * Real.log 2 * ((num : ℝ) / (P : ℝ)) ≤ 2 * Real.sqrt ((num : ℝ) / (sc : ℝ)) := by
    nlinarith [show 0 ≤ (num : ℝ) / (P : ℝ) by positivity]
  linarith

/-- Balanced-budget distinguishing `Negligible` lift combining the `S = 0` pure-ROM bound with the
linearized presampling bound at the single balanced budget `trsDistBudget`. -/
public theorem negligible_trs_dist {S T_exp saltCard : ℕ → ℕ} {rest : ℕ → ℝ≥0} {g : ℕ → ℝ≥0}
    (hT : PolynomiallyBounded T_exp) (hsc : ∀ k, 0 < saltCard k)
    (hSalt : Negligible fun k => (S k : ℝ≥0) / (saltCard k : ℝ≥0))
    (hrest : Negligible rest)
    (hzero : ∀ᶠ k in Filter.atTop, S k = 0 → (g k : ℝ) ≤ (rest k : ℝ))
    (hpos : ∀ᶠ k in Filter.atTop, 1 ≤ S k →
      let P := trsDistBudget (S k) (T_exp k) (saltCard k) k
      (g k : ℝ) ≤ (P : ℝ) / (saltCard k : ℝ) + (rest k : ℝ) +
        2 * Real.log 2 * ((S k : ℝ) + ((k + 1 : ℕ) : ℝ)) * (T_exp k : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) :
    Negligible g := by
  let poly : ℕ → ℕ := fun k => (k + 2) * T_exp k
  have hpoly : PolynomiallyBounded poly := by fun_prop
  have hps : Negligible fun k => (poly k : ℝ≥0) * ((S k : ℝ≥0) / (saltCard k : ℝ≥0)) := by
    negligible
  have hsq : Negligible fun k =>
      NNReal.sqrt ((poly k : ℝ≥0) * ((S k : ℝ≥0) / (saltCard k : ℝ≥0))) := hps.sqrt
  have hle : ∀ᶠ k in Filter.atTop,
      (g k : ℝ) ≤ 3 * (NNReal.sqrt
          ((poly k : ℝ≥0) * ((S k : ℝ≥0) / (saltCard k : ℝ≥0))) : ℝ) +
        ((S k : ℝ≥0) / (saltCard k : ℝ≥0) : ℝ) + (rest k : ℝ) + ((2 : ℝ) ^ (k + 1))⁻¹ := by
    filter_upwards [hzero, hpos] with k hz hp
    rw [Real.coe_sqrt]
    by_cases hS : S k = 0
    · have hsq_nn : 0 ≤ Real.sqrt
          (((poly k : ℝ≥0) * ((S k : ℝ≥0) / (saltCard k : ℝ≥0)) : ℝ≥0) : ℝ) := Real.sqrt_nonneg _
      linarith [hz hS, hsq_nn,
        show (0 : ℝ) ≤ ((S k : ℝ≥0) / (saltCard k : ℝ≥0) : ℝ) by positivity,
        show (0 : ℝ) ≤ ((2 : ℝ) ^ (k + 1))⁻¹ by positivity]
    · have hS1_nat : 1 ≤ S k := Nat.one_le_iff_ne_zero.mpr hS
      have h1 := hp hS1_nat
      dsimp only at h1
      have hbal := sqrt_balance_le (num := (S k + (k + 1)) * T_exp k) (hsc k)
      have hnum : ((((S k + (k + 1)) * T_exp k : ℕ) : ℝ) / (saltCard k : ℝ)) ≤
          (((poly k : ℝ≥0) * ((S k : ℝ≥0) / (saltCard k : ℝ≥0)) : ℝ≥0) : ℝ) := by
        simp only [poly, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        push_cast
        have hS1 : (1 : ℝ) ≤ S k := Nat.one_le_cast.mpr hS1_nat
        have hsn : (S k : ℝ) + ((k : ℝ) + 1) ≤ ((k : ℝ) + 2) * (S k : ℝ) := by nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) (T_exp k)]
      have hinv : 1 / (saltCard k : ℝ) ≤ ((S k : ℝ≥0) / (saltCard k : ℝ≥0) : ℝ) := by
        simp only [NNReal.coe_natCast]
        exact div_le_div_of_nonneg_right (Nat.one_le_cast.mpr hS1_nat) (Nat.cast_nonneg _)
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at h1
      have hcast : 2 * Real.log 2 * ((S k : ℝ) + ((k + 1 : ℕ) : ℝ)) * (T_exp k : ℝ) =
          2 * Real.log 2 * (((S k + (k + 1)) * T_exp k : ℕ) : ℝ) := by
            push_cast
            ring
      rw [hcast] at h1
      dsimp only at hbal
      rw [trsDistBudget] at h1
      linarith [Real.sqrt_le_sqrt hnum]
  negligible eventually hle

/-- View a `0`-bit-fixing oracle as a `P`-bit-fixing oracle with identical distribution. -/
public theorem widenEmptyOracle_toPMF {D R : Type} [Fintype D] [Fintype R] [Nonempty R]
    [DecidableEq D] {P : ℕ} (O₀ : BitFixingOracle D R 0) (v₀ : D → R) :
    O₀.toPMF =
      (⟨O₀.fixed, O₀.card_le.trans (Nat.zero_le P), v₀⟩ : BitFixingOracle D R P).toPMF := by
  have hf0 : O₀.fixed = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero O₀.card_le)
  let O_P : BitFixingOracle D R P := ⟨O₀.fixed, O₀.card_le.trans (Nat.zero_le P), v₀⟩
  rw [BitFixingOracle.toPMF_of_fixed_eq_empty O₀ hf0,
    BitFixingOracle.toPMF_of_fixed_eq_empty O_P hf0]

/-- Lift a `P`-bit-fixing uniform bound on `game` to a `0`-bit-fixing bound when `game` depends on
the oracle only through `BitFixingOracle.toPMF`. -/
public theorem succProb_zero_of_widen {D R : Type} [Fintype D] [Fintype R] [Nonempty R]
    [DecidableEq D] {P : ℕ} (v₀ : D → R) (game : ∀ {k}, BitFixingOracle D R k → PMF Bool)
    (hcong : ∀ {k₁ k₂} (O₁ : BitFixingOracle D R k₁) (O₂ : BitFixingOracle D R k₂),
      O₁.toPMF = O₂.toPMF → game O₁ = game O₂)
    {b : ℝ≥0} (hb : ∀ O : BitFixingOracle D R P, Game.succProbability (game O) ≤ b)
    (O₀ : BitFixingOracle D R 0) :
    (Game.succProbability (game O₀) : ℝ) ≤ (b : ℝ) := by
  rw [hcong O₀ ⟨O₀.fixed, O₀.card_le.trans (Nat.zero_le P), v₀⟩ (widenEmptyOracle_toPMF O₀ v₀)]
  exact_mod_cast hb _

/-- If a two-sample oracle experiment loop evaluates to `PMF.pure false` for every oracle, its
success probability is bounded by any non-negative `rhs`. -/
public theorem eval_succProb_le_of_pure_false {D R Salt K : Type} [Fintype D] [Fintype R]
    [Nonempty R] [DecidableEq D] [Fintype Salt] [Fintype K] [Nonempty Salt] [Nonempty K] {P : ℕ}
    (O : BitFixingOracle D R P) (exp : ProbOracleComp (fun _ : D => R) Bool)
    (loop : Salt → K → ProbOracleComp (fun _ : D => R) Bool)
    (hexp : exp = (ProbOracleComp.sample ($ᵗ Salt) >>= fun a =>
      ProbOracleComp.sample ($ᵗ K) >>= fun k => loop a k))
    {rhs : ℝ} (hrhs : 0 ≤ rhs)
    (hloop : ∀ (H : D → R) a k,
      ProbComp.eval ((loop a k).run fun d => pure (H d)) = PMF.pure false) :
    (Game.succProbability (evalAgainstOracle O.toPMF exp) : ℝ) ≤ rhs := by
  have hzero : evalAgainstOracle O.toPMF exp = PMF.pure false := by
    simp only [evalAgainstOracle, hexp, run_bind, run_sample, ProbComp.eval_bind,
      hloop, PMF.bind_const]
  simpa only [hzero, Game.coe_succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
    ENNReal.toReal_zero] using hrhs

/-- Asymptotic `AI-ROM` search lift with a `polyQ / q + sqrt ((Qro + 1) * dlogBound)` remainder. -/
public theorem negligible_trs_search_sqrt {q S T_exp Qro polyQ saltCard : ℕ → ℕ}
    {g dlogBound : ℕ → ℝ≥0} (hT : PolynomiallyBounded T_exp) (hQro : PolynomiallyBounded Qro)
    (hpolyQ : PolynomiallyBounded polyQ)
    (hSalt : Negligible fun k => (S k : ℝ≥0) / (saltCard k : ℝ≥0))
    (hq : Negligible fun k => (1 : ℝ≥0) / (q k : ℝ≥0)) (hdlog : Negligible dlogBound)
    (hzero : ∀ᶠ k in Filter.atTop, S k = 0 →
      (g k : ℝ) ≤ (polyQ k : ℝ) / (q k : ℝ) +
        Real.sqrt (((Qro k + 1 : ℕ) : ℝ) * (dlogBound k : ℝ)))
    (hpos : ∀ᶠ k in Filter.atTop, 1 ≤ S k →
      let P := trsSearchBudget (S k) (T_exp k) k
      (g k : ℝ) ≤ 2 * ((P : ℝ) / (saltCard k : ℝ) + (polyQ k : ℝ) / (q k : ℝ) +
        Real.sqrt (((Qro k + 1 : ℕ) : ℝ) * (dlogBound k : ℝ))) +
        (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) :
    Negligible g := by
  have hsq : Negligible fun k => NNReal.sqrt (((Qro k + 1 : ℕ) : ℝ≥0) * dlogBound k) :=
    (by negligible : Negligible fun k => ((Qro k + 1 : ℕ) : ℝ≥0) * dlogBound k).sqrt
  refine negligible_trs_search (S := S) (T_exp := T_exp) (saltCard := saltCard) hT hSalt
    (rest := fun k => (polyQ k : ℝ≥0) * ((1 : ℝ≥0) / (q k : ℝ≥0)) +
      NNReal.sqrt (((Qro k + 1 : ℕ) : ℝ≥0) * dlogBound k)) (by negligible) ?_ ?_
  · filter_upwards [hzero] with k hk hs
    simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_natCast, Real.coe_sqrt, mul_one_div] using hk hs
  · filter_upwards [hpos] with k hk hs
    simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_natCast, Real.coe_sqrt, mul_one_div, add_assoc] using hk hs

end AsymptoticHelpers

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
