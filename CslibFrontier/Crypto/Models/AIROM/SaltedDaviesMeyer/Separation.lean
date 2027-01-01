/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDaviesMeyer.Collision
public import CslibFrontier.Crypto.Models.AIROM.SaltedDaviesMeyer.Preimage
import CslibFrontier.Foundations.Data.Finset.Sampling
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted vs. Unsalted Davies-Meyer Separation and Non-Vacuity Witnesses

This module constructs zero-online-query preprocessing attacks against the unsalted
(`Salt = Unit`) Davies-Meyer compression function `dmCompress H () (h, m) = H ((), m, h) + h`:

* `unsaltedDMPreimageAdversary`: stores a fixed-IV preimage lookup table `BitString n -> Msg` and
  inverts a uniform target with probability at least `1 - (1 - 1 / 2 ^ n) ^ |Msg|`.
* `unsaltedDMCollisionAdversary`: stores a colliding input pair `((h1, m1), (h2, m2))` and wins
  with probability `1` whenever `1 < |Msg|`.

Combining these with the salted `AI-ROM` bounds from `SaltedDaviesMeyer.Preimage` and
`SaltedDaviesMeyer.Collision` yields `salted_vs_unsalted_daviesMeyer_separation` at `n = 3`,
`Msg = BitString 3`, `S = 24`, `T = 0`, and `Salt = BitString 12`, followed by closed non-vacuity
and cheating satisfiability witnesses.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.unsaltedDMPreimageAdversary`
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.unsaltedDMCollisionAdversary`

## Main results

* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_unsaltedDMPreimageAdversary`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.succProbability_unsaltedDMPreimage_ge`
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_unsaltedDMCollisionAdversary`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.succProbability_unsaltedDMCollision_eq_one`
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.salted_vs_unsalted_daviesMeyer_separation`
-/

public section

namespace Cslib.Crypto.AIROM.SaltedDaviesMeyer

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted Zero-Query Preimage Table Attack -/

private noncomputable def preTableEmb {Msg : Type} [Fintype Msg] {n S : ℕ}
    (hS : Fintype.card (BitString n → Msg) ≤ 2 ^ S) : (BitString n → Msg) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hS))

private noncomputable def preTable {Msg : Type} [Nonempty Msg] {n : ℕ} (h₀ : BitString n)
    (H : Unit × Msg × BitString n → BitString n) : BitString n → Msg :=
  open scoped Classical in
  Function.extend (fun m : Msg => dmCompress H () (h₀, m)) id
    fun _ => Classical.choice ‹Nonempty Msg›

/-- Zero-query preprocessing adversary storing a fixed-IV preimage lookup table
`BitString n -> Msg` for the unsalted Davies-Meyer compression function (`Salt = Unit`). -/
noncomputable def unsaltedDMPreimageAdversary {Msg : Type} [Fintype Msg] [Nonempty Msg]
    {n S : ℕ} (h₀ : BitString n) (hS : Fintype.card (BitString n → Msg) ≤ 2 ^ S) :
    AIROMAdversary (Unit × Msg × BitString n) (BitString n) S
      (Unit × BitString n) (BitString n × Msg) where
  preprocess H := preTableEmb hS (preTable h₀ H)
  online σ c := pure (h₀, Function.invFun (preTableEmb hS) σ c.2)

/-- `unsaltedDMPreimageAdversary` makes zero online oracle queries. -/
theorem isQueryBounded_unsaltedDMPreimageAdversary {Msg : Type} [Fintype Msg] [Nonempty Msg]
    {n S : ℕ} (h₀ : BitString n) (hS : Fintype.card (BitString n → Msg) ≤ 2 ^ S) :
    (unsaltedDMPreimageAdversary h₀ hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

private theorem prob_dm_hit_target_eq {Msg : Type} [Fintype Msg] [DecidableEq Msg] {n : ℕ}
    (h₀ y : BitString n) :
    Pr[uniformOracle (Unit × Msg × BitString n) (BitString n),
      {H | ∃ m : Msg, dmCompress H () (h₀, m) = y}] =
      1 - (1 - 1 / (2 : ℝ) ^ n) ^ Fintype.card Msg := by
  let e : Fin (Fintype.card Msg) ↪ Unit × Msg × BitString n :=
    ⟨fun i => ((), (Fintype.equivFin Msg).symm i, h₀), fun i j hij => by simpa using hij⟩
  have hset : {H : Unit × Msg × BitString n → BitString n |
        ∃ m : Msg, dmCompress H () (h₀, m) = y} =
      (fun H i => H (e i)) ⁻¹' {v | ∃ i, v i ∈ ({y + h₀} : Set (BitString n))} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, dmCompress_eq_iff]
    exact ⟨fun ⟨m, hm⟩ => ⟨Fintype.equivFin Msg m, by
        change H ((), (Fintype.equivFin Msg).symm (Fintype.equivFin Msg m), h₀) = y + h₀
        simpa using hm⟩,
      fun ⟨i, hi⟩ => ⟨(Fintype.equivFin Msg).symm i, hi⟩⟩
  have hprob := Probability.PMF.toOuterMeasure_iid_exists
    (PMF.uniformOfFintype (BitString n)) ({y + h₀} : Set (BitString n)) (Fintype.card Msg)
  rw [Probability.PMF.iid_uniformOfFintype,
    ← Probability.PMF.uniformOfFintype_pi_map_comp_embedding e, PMF.toOuterMeasure_map_apply,
    ← hset, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
    BitString.card] at hprob
  have hle : ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.two_pow_pos n)
  rw [one_div]
  unfold uniformOracle
  have hreal : Pr[PMF.uniformOfFintype (Unit × Msg × BitString n → BitString n),
      {H | ∃ m : Msg, dmCompress H () (h₀, m) = y}] =
      1 - (1 - ((2 ^ n : ℕ) : ℝ)⁻¹) ^ Fintype.card Msg := by
    ennreal_to_real using hprob
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hreal

/-- **Unsalted Davies-Meyer Preimage Table Break.** Whenever `|BitString n -> Msg| <= 2 ^ S`,
`unsaltedDMPreimageAdversary` succeeds with probability at least
`1 - (1 - 1 / 2 ^ n) ^ |Msg|`. -/
theorem succProbability_unsaltedDMPreimage_ge {Msg : Type} [Fintype Msg] [Nonempty Msg]
    [DecidableEq Msg] {n S : ℕ} (h₀ : BitString n)
    (hS : Fintype.card (BitString n → Msg) ≤ 2 ^ S) :
    1 - (1 - 1 / (2 : ℝ) ^ n) ^ Fintype.card Msg ≤
      (Game.succProbability (saltedDMPreimageGame (unsaltedDMPreimageAdversary h₀ hS)) : ℝ) := by
  classical
  have hrun (H : Unit × Msg × BitString n → BitString n) (y : BitString n) :
      (if ∃ m : Msg, dmCompress H () (h₀, m) = y then (1 : ℝ) else 0) ≤
        Pr[(do
          let hm ← (unsaltedDMPreimageAdversary h₀ hS).online
            ((unsaltedDMPreimageAdversary h₀ hS).preprocess H) ((), y)
          let z ← ProbOracleComp.query ((), hm.2, hm.1)
          return decide (z + hm.1 = y)).run fun q => pure (H q)] := by
    by_cases h : ∃ m : Msg, dmCompress H () (h₀, m) = y
    · rw [ite_eq_left h]
      simp only [unsaltedDMPreimageAdversary, run_bind, run_pure, run_query, pure_bind,
        ProbComp.eval_pure, PMF.pure_apply]
      rw [Function.leftInverse_invFun (preTableEmb hS).injective (preTable h₀ H),
        preTable, Function.extend_def, dite_eq_left h, id_eq]
      have hspec : H ((), Classical.choose h, h₀) + h₀ = y := Classical.choose_spec h
      rw [hspec]
      simp
    · rw [ite_eq_right h]
      exact ENNReal.toReal_nonneg
  rw [Game.coe_succProbability, saltedDMPreimageGame, airomGame,
    Probability.PMF.bind_apply_toReal]
  have havg : 1 - (1 - 1 / (2 : ℝ) ^ n) ^ Fintype.card Msg =
      ((2 : ℝ) ^ n)⁻¹ * ∑ y : BitString n,
        ∑ H : Unit × Msg × BitString n → BitString n,
          (uniformOracle (Unit × Msg × BitString n) (BitString n) H).toReal *
            (if ∃ m : Msg, dmCompress H () (h₀, m) = y then (1 : ℝ) else 0) := by
    have hpt (y : BitString n) :
        ∑ H : Unit × Msg × BitString n → BitString n,
          (uniformOracle (Unit × Msg × BitString n) (BitString n) H).toReal *
            (if ∃ m : Msg, dmCompress H () (h₀, m) = y then (1 : ℝ) else 0) =
          1 - (1 - 1 / (2 : ℝ) ^ n) ^ Fintype.card Msg := by
      rw [← prob_dm_hit_target_eq h₀ y, Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun H _ => ?_
      by_cases h : ∃ m : Msg, dmCompress H () (h₀, m) = y
      · have hm : H ∈ {H | ∃ m : Msg, dmCompress H () (h₀, m) = y} := h
        rw [ite_eq_left h, ite_eq_left hm, mul_one]
      · have hm : H ∉ {H | ∃ m : Msg, dmCompress H () (h₀, m) = y} := h
        rw [ite_eq_right h, ite_eq_right hm, mul_zero]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, BitString.card,
      Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0),
      one_mul]
  rw [havg, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  unfold saltedDMPreimageExp
  rw [run_bind, run_sample, ProbComp.probability_bind]
  simp only [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal,
    Fintype.card_unique, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton]
  rw [run_bind, run_sample, ProbComp.probability_bind]
  simp only [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal,
    BitString.card, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hrun H y) (by positivity)

/-! ### Unsalted Zero-Query Collision Pair Attack -/

private noncomputable def collPairEmb {Msg : Type} [Fintype Msg] {n S : ℕ}
    (hS : Fintype.card ((BitString n × Msg) × (BitString n × Msg)) ≤ 2 ^ S) :
    ((BitString n × Msg) × (BitString n × Msg)) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hS))

private noncomputable def collPair {Msg : Type} [Nonempty Msg] {n : ℕ}
    (H : Unit × Msg × BitString n → BitString n) :
    (BitString n × Msg) × (BitString n × Msg) :=
  open scoped Classical in
  if h : ∃ p : (BitString n × Msg) × (BitString n × Msg),
      p.1 ≠ p.2 ∧ dmCompress H () p.1 = dmCompress H () p.2 then
    Classical.choose h
  else Classical.arbitrary _

/-- Zero-query preprocessing adversary storing a single colliding pair of inputs for the unsalted
Davies-Meyer compression function (`Salt = Unit`). -/
noncomputable def unsaltedDMCollisionAdversary {Msg : Type} [Fintype Msg] [Nonempty Msg]
    {n S : ℕ} (hS : Fintype.card ((BitString n × Msg) × (BitString n × Msg)) ≤ 2 ^ S) :
    AIROMAdversary (Unit × Msg × BitString n) (BitString n) S Unit
      ((BitString n × Msg) × (BitString n × Msg)) where
  preprocess H := collPairEmb hS (collPair H)
  online σ _ := pure (Function.invFun (collPairEmb hS) σ)

/-- `unsaltedDMCollisionAdversary` makes zero online oracle queries. -/
theorem isQueryBounded_unsaltedDMCollisionAdversary {Msg : Type} [Fintype Msg] [Nonempty Msg]
    {n S : ℕ} (hS : Fintype.card ((BitString n × Msg) × (BitString n × Msg)) ≤ 2 ^ S) :
    (unsaltedDMCollisionAdversary hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted Davies-Meyer Collision Break.** Whenever `1 < |Msg|` and advice stores one pair of
inputs, `unsaltedDMCollisionAdversary` wins with probability `1` by pigeonhole. -/
theorem succProbability_unsaltedDMCollision_eq_one {Msg : Type} [Fintype Msg] [Nonempty Msg]
    [DecidableEq Msg] {n S : ℕ}
    (hS : Fintype.card ((BitString n × Msg) × (BitString n × Msg)) ≤ 2 ^ S)
    (hMsg : 1 < Fintype.card Msg) :
    Game.succProbability (saltedDMCollisionGame (unsaltedDMCollisionAdversary hS)) = 1 := by
  classical
  have hlt : Fintype.card (BitString n) < Fintype.card (BitString n × Msg) := by
    rw [Fintype.card_prod]
    exact lt_mul_of_one_lt_right Fintype.card_pos hMsg
  have hgame : saltedDMCollisionGame (unsaltedDMCollisionAdversary hS) = PMF.pure true := by
    unfold saltedDMCollisionGame airomGame saltedDMCollisionExp unsaltedDMCollisionAdversary
    simp only [run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun u _ => ?_).trans
      (PMF.bind_const _ _)
    cases u
    obtain ⟨p₁, p₂, hne, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun p => dmCompress H () p) hlt
    have hex : ∃ p : (BitString n × Msg) × (BitString n × Msg),
        p.1 ≠ p.2 ∧ dmCompress H () p.1 = dmCompress H () p.2 := ⟨(p₁, p₂), hne, heq⟩
    obtain ⟨h1, h2⟩ := Classical.choose_spec hex
    rw [Function.leftInverse_invFun (collPairEmb hS).injective, collPair, dite_eq_left hex]
    refine congrArg PMF.pure ?_
    rw [decide_eq_true_eq]
    exact ⟨h1, h2⟩
  rw [hgame]
  simp [Game.succProbability]

/-! ### Salted vs. Unsalted Separation Witness -/

/-- **Salted vs. Unsalted Davies-Meyer Separation.** At `n = 3`, `Msg = BitString 3`, `S = 24`,
and `T = 0`: unsalted (`Salt = Unit`) zero-query preprocessing breaks preimage resistance with
probability at least `1 / 2` and collision resistance with probability `1`, whereas with
`Salt = BitString 12`, every `(24, 0)`-`AI-ROM` adversary has preimage probability `< 1 / 2` and
collision probability `< 1 / 2`. -/
theorem salted_vs_unsalted_daviesMeyer_separation :
    (∃ (hSp : Fintype.card (BitString 3 → BitString 3) ≤ 2 ^ 24)
       (hSc : Fintype.card ((BitString 3 × BitString 3) × (BitString 3 × BitString 3)) ≤ 2 ^ 24),
      (unsaltedDMPreimageAdversary (0 : BitString 3) hSp).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability
        (saltedDMPreimageGame (unsaltedDMPreimageAdversary (0 : BitString 3) hSp)) : ℝ) ∧
      (unsaltedDMCollisionAdversary hSc).IsQueryBounded 0 ∧
      Game.succProbability (saltedDMCollisionGame (unsaltedDMCollisionAdversary hSc)) = 1) ∧
    (∀ (A : AIROMAdversary (BitString 12 × BitString 3 × BitString 3) (BitString 3) 24
        (BitString 12 × BitString 3) (BitString 3 × BitString 3)),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedDMPreimageGame A) : ℝ) < 1 / 2) ∧
    (∀ (A : AIROMAdversary (BitString 12 × BitString 3 × BitString 3) (BitString 3) 24
        (BitString 12) ((BitString 3 × BitString 3) × (BitString 3 × BitString 3))),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedDMCollisionGame A) : ℝ) < 1 / 2) := by
  have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := BitString.card
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · have hSp : Fintype.card (BitString 3 → BitString 3) ≤ 2 ^ 24 := by simp [BitString]
    have hSc : Fintype.card ((BitString 3 × BitString 3) × (BitString 3 × BitString 3)) ≤ 2 ^ 24 :=
      by simp [BitString]
    have hpre := succProbability_unsaltedDMPreimage_ge (0 : BitString 3) hSp
    rw [BitString.card] at hpre
    have hpow : (1 - 1 / (2 : ℝ) ^ 3) ^ 2 ^ 3 ≤ 1 / 2 :=
      one_sub_pow_le_half (by norm_num) (by norm_num)
    exact ⟨hSp, hSc, isQueryBounded_unsaltedDMPreimageAdversary _ hSp, by linarith,
      isQueryBounded_unsaltedDMCollisionAdversary hSc,
      succProbability_unsaltedDMCollision_eq_one hSc (by simp [BitString])⟩
  · intro A hA
    have h := airom_saltedDMPreimage_le_two (T := 0) (P := 28) (slack := 4) A hA
      (by norm_num) (by norm_num)
    rw [hSalt, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)
  · intro A hA
    have h := airom_saltedDMCollision_le_two (T := 0) (P := 56) (slack := 4) A hA
      (by norm_num) (by norm_num)
    rw [hSalt, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### Non-Vacuity and Cheating Satisfiability Witnesses -/

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 4 × Bool × BitString 3) (BitString 3) 0)
      saltedDMPreimageExp fun _ => pure (0, false)) : ℝ) ≤ 1 / 8 :=
  (bfrom_saltedDMPreimage_le _ _ fun _ => .pure _ 0).trans_eq (by simp; norm_num)

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 4 × Bool × BitString 3) (BitString 3) 0)
      saltedDMCollisionExp fun _ => pure ((0, false), (0, true))) : ℝ) ≤ 1 / 8 :=
  (bfrom_saltedDMCollision_le _ _ fun _ => .pure _ 0).trans_eq (by simp; norm_num)

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 4 × Bool × BitString 3) (BitString 3) 0)
      (saltedDMMDPreimageExp (0 : BitString 3) 2) fun _ => pure [false, true]) : ℝ) ≤ 1 / 4 :=
  (bfrom_saltedDMMDPreimage_le (L := 2) 0 _ _ fun _ => .pure _ 0).trans_eq (by simp; norm_num)

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 4 × Bool × BitString 6) (BitString 6) 0)
      (saltedDMMDCollisionExp (0 : BitString 6) 1 (fun k => decide (k = 1)))
      fun _ => pure ([false], [true])) : ℝ) ≤ 25 / 64 := by
  have hpad : Set.InjOn (fun k => decide (k = 1)) (Set.Iic 1) := fun a ha b hb hab => by
    simp only [Set.mem_Iic] at ha hb
    by_cases ha1 : a = 1 <;> by_cases hb1 : b = 1 <;> simp_all
    omega
  exact (bfrom_saltedDMMDCollision_le (L := 1) 0 hpad _ _ fun _ => .pure _ 0).trans_eq
    (by simp; norm_num)

private example :
    let H : Unit × Bool × BitString 2 → BitString 2 := fun q => q.2.2
    ((0 : BitString 2), false) ≠ (0, true) ∧
      dmCompress H () (0, false) = 0 ∧
      dmCompress H () (0, false) = dmCompress H () (0, true) := by
  intro H
  simp [H, dmCompress]

private example :
    (1 / 4 : ℝ) ≤ (Game.succProbability (bfromGame
      ({ fixed := {((), false, (0 : BitString 2))}, card_le := by simp,
         vals := fun _ => 0 } :
        BitFixingOracle (Unit × Bool × BitString 2) (BitString 2) 1)
      saltedDMPreimageExp fun _ => pure (0, false)) : ℝ) := by
  let O : BitFixingOracle (Unit × Bool × BitString 2) (BitString 2) 1 :=
    { fixed := {((), false, 0)}, card_le := by simp, vals := fun _ => 0 }
  rw [Game.coe_succProbability, bfromGame_eq, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  have hterm (H : Unit × Bool × BitString 2 → BitString 2) (hH : H ∈ O.toPMF.support) :
      (1 / 4 : ℝ) ≤ Pr[(saltedDMPreimageExp fun _ => pure ((0 : BitString 2), false)).run
        fun q => pure (H q)] := by
    have h0 : H ((), false, 0) = 0 := (O.mem_support_toPMF_iff H).mp hH _ (by simp [O])
    unfold saltedDMPreimageExp
    simp only [run_bind, run_sample, run_pure, run_query, pure_bind, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique,
      Nat.cast_one, inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, h0, add_zero, BitString.card, Nat.cast_pow, Nat.cast_ofNat]
    have hge := Finset.single_le_sum (s := Finset.univ)
      (f := fun y : BitString 2 => ((2 : ℝ) ^ 2)⁻¹ * Pr[ProbComp.eval (pure (decide (0 = y)))])
      (fun _ _ => by positivity) (Finset.mem_univ (0 : BitString 2))
    have h0 : ((2 : ℝ) ^ 2)⁻¹ * Pr[ProbComp.eval (pure (decide ((0 : BitString 2) = 0)))] =
        1 / 4 := by
      simp [ProbComp.eval_pure, PMF.pure_apply]
      norm_num
    rw [h0] at hge
    exact hge
  calc (1 / 4 : ℝ) = ∑ H, (O.toPMF H).toReal * (1 / 4 : ℝ) := by
        rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun H _ => by
        by_cases hH : H ∈ O.toPMF.support
        · exact mul_le_mul_of_nonneg_left (hterm H hH) ENNReal.toReal_nonneg
        · rw [(O.toPMF.apply_eq_zero_iff H).mpr hH, ENNReal.toReal_zero, zero_mul, zero_mul]

private example :
    ∃ (A : ∀ n, AIROMAdversary (BitString n × BitString n × BitString n) (BitString n) (2 ^ n)
        (BitString n × BitString n) (BitString n × BitString n))
      (B : ∀ n, AIROMAdversary (BitString n × BitString n × BitString n) (BitString n) n
        (BitString n) ((BitString n × BitString n) × (BitString n × BitString n))),
      (∀ n, (A n).IsQueryBounded n) ∧
      (∀ n, (B n).IsQueryBounded n) ∧
      Negligible (fun n => Game.succProbability (saltedDMPreimageGame (A n))) ∧
      Negligible (fun n => Game.succProbability (saltedDMCollisionGame (B n))) := by
  let A : ∀ n, AIROMAdversary (BitString n × BitString n × BitString n) (BitString n) (2 ^ n)
      (BitString n × BitString n) (BitString n × BitString n) :=
    fun _ => { preprocess := fun _ _ => false, online := fun _ _ => pure (0, 0) }
  let B : ∀ n, AIROMAdversary (BitString n × BitString n × BitString n) (BitString n) n
      (BitString n) ((BitString n × BitString n) × (BitString n × BitString n)) :=
    fun _ => { preprocess := fun _ _ => false, online := fun _ _ => pure ((0, 0), (0, 0)) }
  have hA : ∀ n, (A n).IsQueryBounded n := fun n =>
    AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ n
  have hB : ∀ n, (B n).IsQueryBounded n := fun n =>
    AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ n
  have hpreRatio : Negligible (fun n : ℕ =>
      ((2 ^ n : ℕ) : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) * (2 : ℝ≥0) ^ n)) := by
    have hle : ∀ n : ℕ, ((2 ^ n : ℕ) : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) * (2 : ℝ≥0) ^ n) ≤
        ((1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by
      simp
    negligible using hle
  have hratio : Negligible (fun n : ℕ => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0)) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        ((n : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by
      simp
    negligible using hle
  refine ⟨A, B, hA, hB,
    negligible_airom_saltedDMPreimage (m := id) PolynomiallyBounded.id hpreRatio
      (Filter.Eventually.of_forall fun _ => le_rfl) A hA,
    negligible_airom_saltedDMCollision (m := id) PolynomiallyBounded.id hratio
      (Filter.Eventually.of_forall fun _ => le_rfl) B hB⟩

end Cslib.Crypto.AIROM.SaltedDaviesMeyer
