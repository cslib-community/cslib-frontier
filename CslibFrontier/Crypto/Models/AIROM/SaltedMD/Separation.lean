/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Defs
import CslibFrontier.Crypto.Models.AIROM.AdaptivePRF
import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Collision
import CslibFrontier.Crypto.Models.AIROM.SaltedMD.MAC
import CslibFrontier.Crypto.Models.AIROM.SaltedMD.PRF
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Preprocessing Breaks, Separations, and Non-Vacuity Witnesses for Salted MD

This module constructs zero-RO-query preprocessing adversaries breaking unsalted (`Salt = Unit`)
salted Merkle-Damgard in collision resistance (exact probability `1`), secret-IV keyed PRF
(`>= 1 - (1 - 1 / |CV|) ^ |CV| - 1 / |CV|`), and prefix-free EUF-CMA
(`>= 1 - (1 - 1 / |CV|) ^ |CV|`), proves concrete salted-vs-unsalted separation witnesses
(`>= 1 / 2` unsalted vs `< 1 / 4` salted), and includes negative witnesses for every game and
experiment plus closed non-vacuity examples covering `T = 1`, `P = 0`, `L = 0`, and `q = 0`.
-/

namespace Cslib.Crypto.AIROM.SaltedMD

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted Collision Break -/

section UnsaltedCollision

variable {CV B : Type}

private noncomputable def unsaltedCollPair [Fintype B] {L : ℕ}
    (iv : CV) (H : OracleDom Unit CV B L → CV) : MDCollOutput B L :=
  open scoped Classical in
  if h : ∃ p : MDMsg B L × MDMsg B L, p.1 ≠ p.2 ∧
      saltedMDEval H () iv p.1 = saltedMDEval H () iv p.2 then
    let p := Classical.choose h
    ⟨p.1, p.2⟩
  else
    let m0 : MDMsg B L := ⟨[], Nat.zero_le L⟩
    ⟨m0, m0⟩

/-- Zero-query preprocessing collision adversary against unsalted (`Salt = Unit`) Merkle-Damgard. -/
public noncomputable def unsaltedMDCollAdversary [Fintype B]
    {L S : ℕ} (iv : CV) (hS : Fintype.card (MDMsg B L × MDMsg B L) ≤ 2 ^ S) :
    AIROMAdversary (OracleDom Unit CV B L) CV S Unit (MDCollOutput B L) where
  preprocess H :=
    let o := unsaltedCollPair iv H
    BitString.fintypeEncodingOfCardLe (MDMsg B L × MDMsg B L) hS (o.msg₁, o.msg₂)
  online σ _ :=
    letI : Nonempty (MDMsg B L × MDMsg B L) := ⟨(⟨[], Nat.zero_le L⟩, ⟨[], Nat.zero_le L⟩)⟩
    let p := Function.invFun (BitString.fintypeEncodingOfCardLe (MDMsg B L × MDMsg B L) hS) σ
    pure ⟨p.1, p.2⟩

/-- `unsaltedMDCollAdversary` makes zero online oracle queries. -/
public theorem isQueryBounded_unsaltedMDCollAdversary [Fintype B]
    {L S : ℕ} (iv : CV) (hS : Fintype.card (MDMsg B L × MDMsg B L) ≤ 2 ^ S) :
    (unsaltedMDCollAdversary iv hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted Merkle-Damgard collision break.** Whenever `|CV| < |MDMsg B L|` and
`|MDMsg B L x MDMsg B L| <= 2 ^ S`, the zero-query adversary finds a collision with probability
`1`. -/
public theorem succProbability_unsaltedMDColl_eq_one
    [Fintype CV] [Nonempty CV] [DecidableEq CV] [Fintype B] [DecidableEq B]
    {L S : ℕ} (iv : CV) (hS : Fintype.card (MDMsg B L × MDMsg B L) ≤ 2 ^ S)
    (hlt : Fintype.card CV < Fintype.card (MDMsg B L)) :
    Game.succProbability (saltedMDCollGame iv L (unsaltedMDCollAdversary iv hS)) = 1 := by
  classical
  have hgame : saltedMDCollGame iv L (unsaltedMDCollAdversary iv hS) = PMF.pure true := by
    unfold saltedMDCollGame airomGame saltedMDCollExp unsaltedMDCollAdversary
    simp only [run_bind, run_sample, run_saltedMDEvalM, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun u _ => ?_).trans
      (PMF.bind_const _ _)
    cases u
    obtain ⟨m₁, m₂, hne, hH⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun m : MDMsg B L => saltedMDEval H () iv m) hlt
    have hex : ∃ p : MDMsg B L × MDMsg B L, p.1 ≠ p.2 ∧
        saltedMDEval H () iv p.1 = saltedMDEval H () iv p.2 := ⟨(m₁, m₂), hne, hH⟩
    let _ : Nonempty (MDMsg B L × MDMsg B L) := ⟨(⟨[], Nat.zero_le L⟩, ⟨[], Nat.zero_le L⟩)⟩
    rw [Function.leftInverse_invFun
      (BitString.fintypeEncodingOfCardLe (MDMsg B L × MDMsg B L) hS).injective]
    simp only [unsaltedCollPair, dite_eq_left hex]
    obtain ⟨h1, h2⟩ := Classical.choose_spec hex
    exact congrArg PMF.pure (decide_eq_true ⟨h1, h2⟩)
  rw [hgame]
  simp [Game.succProbability]

/-- **Salted vs. Unsalted Merkle-Damgard Collision Separation.** At `L = 1`,
`B = CV = BitString 9`, `S = 20`, and `T = 0`: unsalted MD is broken with probability `1`,
whereas every `(20, 0)`-`AI-ROM` adversary against salted MD with `Salt = BitString 14` succeeds
with probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_md_coll_separation :
    (∃ (hS : Fintype.card (MDMsg (BitString 9) 1 × MDMsg (BitString 9) 1) ≤ 2 ^ 20),
      (unsaltedMDCollAdversary (fun _ => false : BitString 9) hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedMDCollGame (fun _ => false : BitString 9) 1
        (unsaltedMDCollAdversary (fun _ => false : BitString 9) hS)) = 1 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability (saltedMDCollGame (fun _ => false : BitString 9) 1
        (unsaltedMDCollAdversary (fun _ => false : BitString 9) hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary (OracleDom (BitString 14) (BitString 9) (BitString 9) 1)
        (BitString 9) 20 (BitString 14) (MDCollOutput (BitString 9) 1)),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedMDCollGame (fun _ => false) 1 A) : ℝ) < 1 / 4) := by
  have hcardMsg : Fintype.card (MDMsg (BitString 9) 1) = 513 := by
    let e : MDMsg (BitString 9) 1 ≃ Option (BitString 9) :=
      { toFun := fun m => match m.val with | [] => none | b :: _ => some b
        invFun := fun | none => ⟨[], by decide⟩ | some b => ⟨[b], by simp⟩
        left_inv := fun ⟨xs, hxs⟩ => by
          cases xs with
          | nil => rfl
          | cons b bs =>
            cases bs with
            | nil => rfl
            | cons _ _ => simp at hxs
        right_inv := fun o => by cases o <;> rfl }
    rw [Fintype.card_congr e, Fintype.card_option]
    simp [BitString]
  have hS : Fintype.card (MDMsg (BitString 9) 1 × MDMsg (BitString 9) 1) ≤ 2 ^ 20 := by
    rw [Fintype.card_prod, hcardMsg]; norm_num
  have hlt : Fintype.card (BitString 9) < Fintype.card (MDMsg (BitString 9) 1) := by
    rw [hcardMsg]; simp [BitString]
  constructor
  · have h1 := succProbability_unsaltedMDColl_eq_one (fun _ => false) hS hlt
    exact ⟨hS, isQueryBounded_unsaltedMDCollAdversary _ hS, h1, by rw [h1]; norm_num⟩
  · intro A hA
    have h := airom_saltedMDColl_le_two (fun _ => false) A hA (P := 100) (slack := 5)
      (by norm_num) (by norm_num)
    have hSalt : Fintype.card (BitString 14) = 2 ^ 14 := by simp [BitString]
    have hCV : Fintype.card (BitString 9) = 2 ^ 9 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by rw [Real.rpow_neg zero_le_two]; norm_num
    rw [hSalt, hCV, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

end UnsaltedCollision

/-! ### Unsalted Keyed-PRF and Prefix-Free MAC Breaks -/

section UnsaltedPRFMAC

variable {CV : Type}

private def msg0 : MDMsg Unit 1 := ⟨[], by decide⟩
private def msg1 : MDMsg Unit 1 := ⟨[()], by decide⟩

private theorem msg0_ne_msg1 : msg0 ≠ msg1 := by
  intro h; have := congrArg (fun m => m.val.length) h; simp [msg0, msg1] at this

private noncomputable def mdTable [Nonempty CV] (H : OracleDom Unit CV Unit 1 → CV) : CV → CV :=
  open scoped Classical in
  Function.extend (fun k : CV => saltedMDEval H () k msg0)
    (fun k => saltedMDEval H () k msg1) fun _ => Classical.choice ‹Nonempty CV›

/-- Zero-RO-query, two-PRF-query preprocessing distinguisher against unsalted (`Salt = Unit`)
secret-IV Merkle-Damgard (`B = Unit`, `L = 1`). -/
public noncomputable def unsaltedMDPrfAdversary [Fintype CV] [Nonempty CV] [DecidableEq CV]
    {S : ℕ} (hS : Fintype.card (CV → CV) ≤ 2 ^ S) :
    AIROMAdversary (OracleDom Unit CV Unit 1) CV S
      (Unit × Option (Option CV × CV)) ((MDMsg Unit 1 × Option CV) ⊕ Bool) where
  preprocess H := tableEmb hS (mdTable H)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl (msg0, none))
    | some (none, t0) => pure (Sum.inl (msg1, some t0))
    | some (some t0, t1) => pure (Sum.inr (decide (t1 = Function.invFun (tableEmb hS) σ t0)))

/-- Zero-RO-query, one-signing-query preprocessing EUF-CMA adversary against unsalted
(`Salt = Unit`) secret-IV Merkle-Damgard (`B = Unit`, `L = 1`). -/
public noncomputable def unsaltedMDMacAdversary [Fintype CV] [Nonempty CV] [DecidableEq CV]
    {S : ℕ} (hS : Fintype.card (CV → CV) ≤ 2 ^ S) :
    AIROMAdversary (OracleDom Unit CV Unit 1) CV S
      (Unit × Option (Unit × CV)) ((MDMsg Unit 1 × Unit) ⊕ (MDMsg Unit 1 × CV)) where
  preprocess H := tableEmb hS (mdTable H)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl (msg0, ()))
    | some (_, t0) => pure (Sum.inr (msg1, Function.invFun (tableEmb hS) σ t0))

/-- `unsaltedMDPrfAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedMDPrfAdversary
    [Fintype CV] [Nonempty CV] [DecidableEq CV] {S : ℕ} (hS : Fintype.card (CV → CV) ≤ 2 ^ S) :
    (unsaltedMDPrfAdversary hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedMDPrfAdversary]; split <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `unsaltedMDMacAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedMDMacAdversary
    [Fintype CV] [Nonempty CV] [DecidableEq CV] {S : ℕ} (hS : Fintype.card (CV → CV) ≤ 2 ^ S) :
    (unsaltedMDMacAdversary hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedMDMacAdversary]; split <;> exact OracleComp.IsCostBounded.pure _ 0

private def mdDomainEquiv : ((CV ⊕ CV) ⊕ CV) ≃ OracleDom Unit CV Unit 1 where
  toFun
    | Sum.inl (Sum.inl k) => ((), (k, .data ()))
    | Sum.inl (Sum.inr k) => ((), (k, .len 1))
    | Sum.inr k => ((), (k, .len 0))
  invFun
    | (_, (k, .data ())) => Sum.inl (Sum.inl k)
    | (_, (k, .len ⟨0, _⟩)) => Sum.inr k
    | (_, (k, .len ⟨1, _⟩)) => Sum.inl (Sum.inr k)
  left_inv := by rintro ((k | k) | k) <;> rfl
  right_inv := by
    rintro ⟨⟨⟩, k, blk⟩
    cases blk with
    | data u => cases u; rfl
    | len n => fin_cases n <;> rfl

private theorem expected_md_table_hits_ge
    [Fintype CV] [Nonempty CV] [DecidableEq CV] :
    1 - (1 - 1 / (Fintype.card CV : ℝ)) ^ Fintype.card CV ≤
      ∑ H : OracleDom Unit CV Unit 1 → CV,
        (uniformOracle (OracleDom Unit CV Unit 1) CV H).toReal *
          ((Fintype.card CV : ℝ)⁻¹ * ∑ k : CV,
            if saltedMDEval H () k msg1 = mdTable H (saltedMDEval H () k msg0)
            then (1 : ℝ) else 0) := by
  classical
  have hCV : (0 : ℝ) < Fintype.card CV := by exact_mod_cast Fintype.card_pos (α := CV)
  let eAll : (((CV ⊕ CV) → CV) × (CV → CV)) ≃ (OracleDom Unit CV Unit 1 → CV) :=
    (Equiv.sumArrowEquivProdArrow (CV ⊕ CV) CV CV).symm.trans
      (Equiv.arrowCongr (mdDomainEquiv (CV := CV)) (Equiv.refl CV))
  have hexp : (Fintype.card CV : ℝ) * (1 - (1 - 1 / (Fintype.card CV : ℝ)) ^ Fintype.card CV) =
      ∑ H : OracleDom Unit CV Unit 1 → CV,
        (uniformOracle (OracleDom Unit CV Unit 1) CV H).toReal *
          ((Finset.univ.image fun k : CV => saltedMDEval H () k msg0).card : ℝ) := by
    let eSwap : (((CV ⊕ CV) → CV) × (CV × Unit → CV)) ≃ (OracleDom Unit CV Unit 1 → CV) :=
      (Equiv.prodCongr (Equiv.refl _)
        (Equiv.arrowCongr (Equiv.prodUnique CV Unit) (Equiv.refl CV))).trans eAll
    exact (AdaptivePRF.expected_image_card_of_equiv_prod eSwap
      (fun H k => saltedMDEval H () k msg0) (fun _ _ => ()) fun _ _ _ => rfl).symm
  rw [show 1 - (1 - 1 / (Fintype.card CV : ℝ)) ^ Fintype.card CV =
      (Fintype.card CV : ℝ)⁻¹ * ((Fintype.card CV : ℝ) *
        (1 - (1 - 1 / (Fintype.card CV : ℝ)) ^ Fintype.card CV)) by field_simp,
    hexp, Finset.mul_sum]
  exact Finset.sum_le_sum fun H _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (image_card_le_sum_extend (fun k : CV => saltedMDEval H () k msg0)
        (fun k _ => saltedMDEval H () k msg1) (fun _ => Classical.choice ‹Nonempty CV›))
      (by positivity)) ENNReal.toReal_nonneg

private theorem unsaltedMDPrf_ideal_eq [Fintype CV] [Nonempty CV] [DecidableEq CV]
    {S : ℕ} (hS : Fintype.card (CV → CV) ≤ 2 ^ S) :
    (Game.succProbability (saltedMDIdealGame 1 2 (unsaltedMDPrfAdversary hS)) : ℝ) =
      1 / (Fintype.card CV : ℝ) := by
  set A := unsaltedMDPrfAdversary hS
  have hrun (H : OracleDom Unit CV Unit 1 → CV) :
      ProbComp.eval ((saltedMDIdealExp 1 2 (A.online (A.preprocess H))).run
        fun x => pure (H x)) true = (Fintype.card CV : ℝ≥0∞)⁻¹ := by
    have hrf : (PMF.uniformOfFintype (MDMsg Unit 1 → CV)).bind
        (fun rf => PMF.pure (decide (rf msg1 = mdTable H (rf msg0)))) true =
        (Fintype.card CV : ℝ≥0∞)⁻¹ := by
      rw [Probability.PMF.bind_uniformOfFintype_pi_pair msg0_ne_msg1
        (fun x₀ x₁ => PMF.pure (decide (x₁ = mdTable H x₀))), PMF.bind_apply]
      trans ∑' x₀ : CV, (PMF.uniformOfFintype CV) x₀ * (Fintype.card CV : ℝ≥0∞)⁻¹
      · exact tsum_congr fun x₀ => congrArg (_ * ·) (by simpa only [eq_comm] using
          Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (mdTable H x₀))
      · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    convert hrf using 1
    simp only [saltedMDIdealExp, AdaptivePRF.saltedPrfRandExperiment, AdaptivePRF.saltedPrfLoop, A,
      unsaltedMDPrfAdversary, run_bind, run_sample, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_apply, tsum_fintype, Fintype.sum_unique,
      PMF.uniformOfFintype_apply, Fintype.card_unique, Nat.cast_one, inv_one, one_mul]
    rw [Function.leftInverse_invFun (tableEmb hS).injective]
  rw [Game.coe_succProbability, saltedMDIdealGame, airomGame, PMF.bind_apply]
  simp_rw [hrun]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    one_div]

/-- **Unsalted Merkle-Damgard PRF Break.** -/
public theorem advantage_unsaltedMDPrfAdversary_ge [Fintype CV] [Nonempty CV] [DecidableEq CV]
    {S : ℕ} (hS : Fintype.card (CV → CV) ≤ 2 ^ S) :
    1 - (1 - 1 / (Fintype.card CV : ℝ)) ^ Fintype.card CV - 1 / (Fintype.card CV : ℝ) ≤
      (Game.advantage (saltedMDRealGame 1 2 (unsaltedMDPrfAdversary hS))
        (saltedMDIdealGame 1 2 (unsaltedMDPrfAdversary hS)) : ℝ) := by
  set A := unsaltedMDPrfAdversary hS
  have hreal : 1 - (1 - 1 / (Fintype.card CV : ℝ)) ^ Fintype.card CV ≤
      (Game.succProbability (saltedMDRealGame 1 2 A) : ℝ) := by
    refine expected_md_table_hits_ge.trans_eq ?_
    rw [Game.coe_succProbability, saltedMDRealGame, airomGame, Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun H _ => congrArg (_ * ·) ?_
    simp only [saltedMDRealExp, AdaptivePRF.saltedPrfRealExperiment, run_bind, run_sample,
      ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
      one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, ← Finset.mul_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ => ?_)
    simp only [AdaptivePRF.saltedPrfLoop, A, unsaltedMDPrfAdversary, run_bind, run_saltedMDEvalM,
      run_pure, pure_bind]
    change (if saltedMDEval H () k msg1 = mdTable H (saltedMDEval H () k msg0)
        then (1 : ℝ) else 0) =
      Pr[pure (decide (saltedMDEval H () k msg1 =
        Function.invFun (tableEmb hS) (tableEmb hS (mdTable H)) (saltedMDEval H () k msg0)))]
    rw [Function.leftInverse_invFun (tableEmb hS).injective]
    by_cases h : saltedMDEval H () k msg1 = mdTable H (saltedMDEval H () k msg0) <;>
      simp [h, ProbComp.eval_pure]
  have hid := unsaltedMDPrf_ideal_eq hS
  rw [Game.coe_advantage]
  linarith [le_abs_self ((Game.succProbability (saltedMDRealGame 1 2 A) : ℝ) -
    (Game.succProbability (saltedMDIdealGame 1 2 A) : ℝ))]

/-- **Unsalted Merkle-Damgard EUF-CMA Break.** -/
public theorem succProbability_unsaltedMDMacAdversary_ge [Fintype CV] [Nonempty CV] [DecidableEq CV]
    {S : ℕ} (hS : Fintype.card (CV → CV) ≤ 2 ^ S) :
    1 - (1 - 1 / (Fintype.card CV : ℝ)) ^ Fintype.card CV ≤
      (Game.succProbability (saltedMDMacGame 1 1 (unsaltedMDMacAdversary hS)) : ℝ) := by
  refine expected_md_table_hits_ge.trans_eq ?_
  rw [Game.coe_succProbability, saltedMDMacGame, airomGame, Probability.PMF.bind_apply_toReal]
  refine Finset.sum_congr rfl fun H _ => congrArg (_ * ·) ?_
  unfold saltedMDMacExp AdaptivePRF.saltedMacExperiment
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
    one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, ← Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ => ?_)
  simp only [AdaptivePRF.saltedMacLoop, unsaltedMDMacAdversary, run_bind, run_saltedMDEvalM,
    run_pure, pure_bind]
  change (if saltedMDEval H () k msg1 = mdTable H (saltedMDEval H () k msg0)
      then (1 : ℝ) else 0) =
    Pr[pure (decide (msg1 ∉ [msg0] ∧ saltedMDEval H () k msg1 =
      Function.invFun (tableEmb hS) (tableEmb hS (mdTable H)) (saltedMDEval H () k msg0)))]
  rw [Function.leftInverse_invFun (tableEmb hS).injective]
  by_cases h : saltedMDEval H () k msg1 = mdTable H (saltedMDEval H () k msg0) <;>
    simp [h, msg0_ne_msg1.symm, ProbComp.eval_pure]

end UnsaltedPRFMAC

/-! ### Concrete PRF/MAC Separation and Non-Vacuity Witnesses -/

/-- **Salted vs. Unsalted Merkle-Damgard PRF and MAC Separation.** On `CV = BitString 6`,
`B = Unit`, `L = 1`, `S = 384`, and `T = 0`: unsalted MD is broken with PRF advantage `>= 1 / 2`
(`q = 2`) and EUF-CMA probability `>= 1 / 2` (`q = 1`), whereas every `(384, 0)`-`AI-ROM` adversary
against salted MD with `Salt = BitString 32` achieves strictly below `1 / 4` in both. -/
public theorem salted_vs_unsalted_md_prf_mac_separation :
    (∃ (hS : Fintype.card (BitString 6 → BitString 6) ≤ 2 ^ 384),
      (unsaltedMDPrfAdversary hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage (saltedMDRealGame 1 2 (unsaltedMDPrfAdversary hS))
        (saltedMDIdealGame 1 2 (unsaltedMDPrfAdversary hS)) : ℝ) ∧
      (unsaltedMDMacAdversary hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability
        (saltedMDMacGame 1 1 (unsaltedMDMacAdversary hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (OracleDom (BitString 32) (BitString 6) Unit 1) (BitString 6) 384
        (BitString 32 × Option (State × BitString 6)) ((MDMsg Unit 1 × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedMDRealGame 1 2 A) (saltedMDIdealGame 1 2 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (OracleDom (BitString 32) (BitString 6) Unit 1) (BitString 6) 384
        (BitString 32 × Option (State × BitString 6))
        ((MDMsg Unit 1 × State) ⊕ (MDMsg Unit 1 × BitString 6))),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedMDMacGame 1 1 A) : ℝ) < 1 / 4) := by
  have hS : Fintype.card (BitString 6 → BitString 6) ≤ 2 ^ 384 := by
    rw [Fintype.card_fun, show Fintype.card (BitString 6) = 2 ^ 6 by simp [BitString], ← pow_mul,
      show 6 * 2 ^ 6 = 384 by norm_num]
  have hCV : Fintype.card (BitString 6) = 64 := by simp [BitString]
  have hSalt : Fintype.card (BitString 32) = 2 ^ 32 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by rw [Real.rpow_neg zero_le_two]; norm_num
  refine ⟨⟨hS, isQueryBounded_unsaltedMDPrfAdversary hS, ?_,
    isQueryBounded_unsaltedMDMacAdversary hS, ?_⟩, ?_, ?_⟩
  · have hb := advantage_unsaltedMDPrfAdversary_ge hS
    have hpow := one_sub_inv_pow_le_two_fifths
      (by simp [BitString] : 1 ≤ Fintype.card (BitString 6))
    rw [hCV] at hb hpow; linarith
  · have hb := succProbability_unsaltedMDMacAdversary_ge hS
    have hpow := one_sub_inv_pow_le_two_fifths
      (by simp [BitString] : 1 ≤ Fintype.card (BitString 6))
    rw [hCV] at hb hpow; linarith
  · intro State A hA
    have hb := airom_saltedMDPRF_le (q := 2) A hA (P := 65536) (slack := 5)
      (by norm_num) (by norm_num)
    rw [hSalt, hCV, h2pow] at hb
    have hlog : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    norm_num [Nat.choose_two_right] at hb
    exact lt_of_le_of_lt hb (by linarith)
  · intro State A hA
    have hb := airom_saltedMDMac_le_two (q := 1) A hA (P := 65536) (slack := 5) (by norm_num)
    rw [hSalt, hCV, h2pow] at hb
    norm_num [Nat.choose_two_right] at hb
    exact lt_of_le_of_lt hb (by norm_num)

/-! ### Negative Witnesses for Experiments and Closed `T = 1` / Boundary Examples -/

private example :
    ∃ (hS : Fintype.card (BitString 6 → BitString 6) ≤ 2 ^ 384),
      0 < (Game.succProbability (saltedMDIdealGame 1 2 (unsaltedMDPrfAdversary hS)) : ℝ) := by
  have hS : Fintype.card (BitString 6 → BitString 6) ≤ 2 ^ 384 := by
    rw [Fintype.card_fun, show Fintype.card (BitString 6) = 2 ^ 6 by simp [BitString], ← pow_mul,
      show 6 * 2 ^ 6 = 384 by norm_num]
  refine ⟨hS, ?_⟩
  rw [unsaltedMDPrf_ideal_eq hS]
  have : Fintype.card (BitString 6) = 64 := by simp [BitString]
  rw [this]; norm_num

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (OracleDom (Fin 1) (Fin 16) Unit 0) (Fin 16) 0)
      (saltedMDCollExp 0 0) fun _ => pure ⟨⟨[], by decide⟩, ⟨[], by decide⟩⟩) : ℝ) ≤ 9 / 16 :=
  (bfrom_saltedMDColl_le 0 _ _ fun _ => .pure _ 0).trans_eq (by simp; norm_num)

private example
    (A : AIROMAdversary (OracleDom (BitString 12) (BitString 9) Unit 1) (BitString 9) 4
      (BitString 12) (MDCollOutput Unit 1)) (hA : A.IsQueryBounded 1) :
    (Game.succProbability (saltedMDCollGame (fun _ => false) 1 A) : ℝ) < 1 := by
  have h := airom_saltedMDColl_le_two (fun _ => false) A hA (P := 40) (slack := 4)
    (by norm_num) (by norm_num)
  have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
  have hCV : Fintype.card (BitString 9) = 2 ^ 9 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by rw [Real.rpow_neg zero_le_two]; norm_num
  rw [hSalt, hCV, h2pow] at h
  exact lt_of_le_of_lt h (by norm_num)

private example
    (A : AIROMAdversary (OracleDom (BitString 12) (BitString 9) Unit 1) (BitString 9) 4
      (BitString 12 × Option (Unit × BitString 9)) ((MDMsg Unit 1 × Unit) ⊕ Bool))
    (hA : A.IsQueryBounded 1) :
    (Game.advantage (saltedMDRealGame 1 1 A) (saltedMDIdealGame 1 1 A) : ℝ) < 1 := by
  have h := airom_saltedMDPRF_le (q := 1) A hA (P := 128) (slack := 4) (by norm_num) (by norm_num)
  have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
  have hCV : Fintype.card (BitString 9) = 2 ^ 9 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by rw [Real.rpow_neg zero_le_two]; norm_num
  rw [hSalt, hCV, h2pow] at h
  have hlog : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  norm_num [Nat.choose_two_right] at h
  exact lt_of_le_of_lt h (by linarith)

private example
    (A : AIROMAdversary (OracleDom (BitString 12) (BitString 9) Unit 1) (BitString 9) 4
      (BitString 12 × Option (Unit × BitString 9))
      ((MDMsg Unit 1 × Unit) ⊕ (MDMsg Unit 1 × BitString 9)))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (saltedMDMacGame 1 1 A) : ℝ) < 1 := by
  have h := airom_saltedMDMac_le_two (q := 1) A hA (P := 48) (slack := 4) (by norm_num)
  have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
  have hCV : Fintype.card (BitString 9) = 2 ^ 9 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by rw [Real.rpow_neg zero_le_two]; norm_num
  rw [hSalt, hCV, h2pow] at h
  norm_num [Nat.choose_two_right] at h
  exact lt_of_le_of_lt h (by norm_num)

private example
    (A : AIROMAdversary (OracleDom (BitString 1) (BitString 9) Unit 0) (BitString 9) 0
      (BitString 1 × Option (Unit × BitString 9)) ((MDMsg Unit 0 × Unit) ⊕ Bool))
    (hA : A.IsQueryBounded 0) :
    (Game.advantage (saltedMDRealGame 0 0 A) (saltedMDIdealGame 0 0 A) : ℝ) ≤ 0 :=
  (airom_saltedMDPRF_le_of_advice_zero rfl A hA).trans_eq (by simp)

end Cslib.Crypto.AIROM.SaltedMD
