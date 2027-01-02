/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Engine
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Preprocessing Attack and Salted Separation for Even-Mansour in `AI-ROM`

This module gives a zero-online-RO-query, two-encryption-query preprocessing distinguisher
`unsaltedEMDiffAdversary` against unsalted (`Salt = Unit`) 1-round Even-Mansour over
`BitString m` (`1 <= m`) with `S >= 2 ^ m` bits of advice.

For a nonzero constant `delta = fun i => decide (i.val = 0)`, the offline stage stores the bitmap
of the set `diffImage H = { H((), k) + H((), k + delta) | k : BitString m }`. Because `k` and
`k + delta` produce the same XOR sum, `|diffImage H| <= 2 ^ (m - 1)` deterministically for every
`H`. Online, querying `x0 = 0` and `x1 = delta` produces `y0 + y1 = H((), k) + H((), k + delta)`
(always in `diffImage H` in the real world, probability `1`), whereas in the ideal world
`f 0 + f delta` is uniform (hitting `diffImage H` with probability at most `1 / 2`). Thus the
distinguishing advantage is at least `1 / 2`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedEvenMansour.unsaltedEMDiffAdversary`

## Main results

* `Cslib.Crypto.AIROM.SaltedEvenMansour.unsaltedEMDiffAdversary_isQueryBounded`
* `Cslib.Crypto.AIROM.SaltedEvenMansour.succProbability_unsaltedEMReal_eq_one`
* `Cslib.Crypto.AIROM.SaltedEvenMansour.succProbability_unsaltedEMIdeal_le_half`
* `Cslib.Crypto.AIROM.SaltedEvenMansour.advantage_unsaltedEMDiffAdversary_ge_half`
* `Cslib.Crypto.AIROM.SaltedEvenMansour.salted_vs_unsalted_evenMansour_separation`
-/

public section

namespace Cslib.Crypto.AIROM.SaltedEvenMansour

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

private def diffStep {m : ℕ} : BitString m :=
  fun i => decide (i.val = 0)

private theorem diffStep_ne_zero {m : ℕ} (hm : 1 ≤ m) : diffStep (m := m) ≠ 0 := by
  intro h
  have := congrFun h ⟨0, hm⟩
  simp [diffStep] at this

private def diffImage {m : ℕ} (H : Unit × BitString m → BitString m) : Finset (BitString m) :=
  Finset.univ.image fun k : BitString m => H ((), k) + H ((), k + diffStep)

private def encodeFinset {m S : ℕ} (s : Finset (BitString m)) : BitString S :=
  fun i => if h : i.val < 2 ^ m then decide ((BitString.equivFin m).symm ⟨i.val, h⟩ ∈ s) else false

private def decodeFinset {m S : ℕ} (hS : 2 ^ m ≤ S) (σ : BitString S) (y : BitString m) : Bool :=
  σ ⟨(BitString.equivFin m y).val, lt_of_lt_of_le (BitString.equivFin m y).isLt hS⟩

private theorem decodeFinset_encodeFinset {m S : ℕ} (hS : 2 ^ m ≤ S)
    (s : Finset (BitString m)) (y : BitString m) :
    decodeFinset hS (encodeFinset s) y = decide (y ∈ s) := by
  simp [decodeFinset, encodeFinset, (BitString.equivFin m y).isLt]

/-- Zero-online-RO-query, two-encryption-query preprocessing distinguisher against unsalted
(`Salt = Unit`) 1-round Even-Mansour over `BitString m` (`2 ^ m <= S`). The advice stores the
membership bitmap of `{ H((), k) + H((), k + diffStep) | k : BitString m }`. -/
def unsaltedEMDiffAdversary {m S : ℕ} (hS : 2 ^ m ≤ S) :
    AIROMAdversary (Unit × BitString m) (BitString m) S
      (Unit × Option (Option (BitString m) × BitString m))
      ((BitString m × Option (BitString m)) ⊕ Bool) where
  preprocess H := encodeFinset (diffImage H)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl (0, none))
    | some (none, y₀) => pure (Sum.inl (diffStep, some y₀))
    | some (some y₀, y₁) => pure (Sum.inr (decodeFinset hS σ (y₀ + y₁)))

/-- `unsaltedEMDiffAdversary` makes zero online random-oracle queries. -/
@[simp] theorem unsaltedEMDiffAdversary_isQueryBounded {m S : ℕ} (hS : 2 ^ m ≤ S) :
    (unsaltedEMDiffAdversary hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedEMDiffAdversary]
    cases c.2 with
    | none => exact OracleComp.IsCostBounded.pure _ 0
    | some p => rcases p with ⟨_ | y₀, y₁⟩ <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem card_diffImage_le {m : ℕ} (hm : 1 ≤ m)
    (H : Unit × BitString m → BitString m) :
    2 * (diffImage H).card ≤ 2 ^ m := by
  let half : Finset (BitString m) := Finset.univ.filter fun k => k ⟨0, hm⟩ = false
  have hsub : diffImage H ⊆ half.image fun k => H ((), k) + H ((), k + diffStep) := by
    intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    by_cases hk : k ⟨0, hm⟩ = false
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
    · have hk' : (k + diffStep : BitString m) ⟨0, hm⟩ = false := by
        change (k ⟨0, hm⟩ ^^ decide (0 = 0)) = false
        cases hb : k ⟨0, hm⟩ <;> simp_all
      refine Finset.mem_image.mpr ⟨k + diffStep,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, ?_⟩
      simp [add_left_comm, BitString.add_self, add_comm]
  have hbij : half.card = halfᶜ.card := by
    refine Finset.card_bij (fun k _ => k + diffStep) ?_ ?_ ?_
    · intro k hk
      have hk0 : k ⟨0, hm⟩ = false := (Finset.mem_filter.mp hk).2
      simp only [Finset.mem_compl, half, Finset.mem_filter, Finset.mem_univ, true_and]
      change (k ⟨0, hm⟩ ^^ decide (0 = 0)) ≠ false
      simp [hk0]
    · intro k₁ _ k₂ _ h
      exact add_right_cancel h
    · intro k hk
      have hk0 : k ⟨0, hm⟩ ≠ false := by
        simpa [half] using hk
      have hk' : (k + diffStep : BitString m) ⟨0, hm⟩ = false := by
        change (k ⟨0, hm⟩ ^^ decide (0 = 0)) = false
        cases hb : k ⟨0, hm⟩ <;> simp_all
      exact ⟨k + diffStep, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩,
        BitString.add_cancel_right k diffStep⟩
  have hcard_half : 2 * half.card = 2 ^ m := by
    have := Finset.card_add_card_compl half
    rw [← hbij, BitString.card] at this
    omega
  exact (Nat.mul_le_mul_left 2 ((Finset.card_le_card hsub).trans Finset.card_image_le)).trans_eq
    hcard_half

private theorem run_unsaltedEMDiff_eq {m S : ℕ} (hS : 2 ^ m ≤ S)
    (H : Unit × BitString m → BitString m)
    (reply : BitString m →
      ProbOracleComp (fun _ : Unit × BitString m => BitString m) (BitString m))
    (g : BitString m → BitString m)
    (hg : ∀ x, (reply x).run (fun q => pure (H q)) = pure (g x)) :
    (AdaptivePRF.saltedPrfLoop () reply ((unsaltedEMDiffAdversary hS).online
        ((unsaltedEMDiffAdversary hS).preprocess H)) 2 none).run
        (fun q => pure (H q)) =
      pure (decide (g 0 + g diffStep ∈ diffImage H)) := by
  unfold AdaptivePRF.saltedPrfLoop unsaltedEMDiffAdversary
  simp only [run_bind, hg, pure_bind]
  unfold AdaptivePRF.saltedPrfLoop
  simp only [run_bind, hg, pure_bind]
  unfold AdaptivePRF.saltedPrfLoop
  simp only [pure_bind, decodeFinset_encodeFinset, run_pure]

/-- The real single-key unsalted Even-Mansour game always accepts under
`unsaltedEMDiffAdversary`. -/
theorem succProbability_unsaltedEMReal_eq_one {m S : ℕ} (hS : 2 ^ m ≤ S) :
    Game.succProbability
      (saltedEMRealGame (Salt := Unit) 2 (unsaltedEMDiffAdversary hS)) = 1 := by
  have hgame : saltedEMRealGame (Salt := Unit) 2 (unsaltedEMDiffAdversary hS) = PMF.pure true := by
    unfold saltedEMRealGame airomGame saltedEMRealExp AdaptivePRF.saltedPrfRealExperiment
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    drop_uniform with H
    rw [Probability.PMF.uniformOfFintype_unit, PMF.pure_bind]
    drop_uniform with k
    rw [run_unsaltedEMDiff_eq hS H (evalM () k) (eval H () k) (fun x => run_evalM H () k x),
      ProbComp.eval_pure]
    have hmem : eval H () k 0 + eval H () k diffStep ∈ diffImage H :=
      Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by
        simp [eval, add_comm, add_left_comm, add_assoc]⟩
    simp [hmem]
  rw [hgame]
  simp [Game.succProbability]

private theorem prob_sum_mem_eq {m : ℕ} (hm : 1 ≤ m) (s : Finset (BitString m)) :
    Pr[(PMF.uniformOfFintype (BitString m → BitString m)).bind
        fun f => PMF.pure (decide (f 0 + f diffStep ∈ s))] =
      (s.card : ℝ) / (2 : ℝ) ^ m := by
  have hsum : (fun f : BitString m → BitString m => f 0 + f diffStep) =
      fun f => ∑ i ∈ ({0, diffStep} : Finset (BitString m)), f i :=
    funext fun f => (Finset.sum_pair (diffStep_ne_zero hm).symm).symm
  have hmap : (PMF.uniformOfFintype (BitString m → BitString m)).map
      (fun f => f 0 + f diffStep) = PMF.uniformOfFintype (BitString m) := by
    rw [hsum]
    exact Probability.PMF.uniformOfFintype_map_sum _ ⟨0, Finset.mem_insert_self _ _⟩
  have hbind : (PMF.uniformOfFintype (BitString m → BitString m)).bind
        (fun f => PMF.pure (decide (f 0 + f diffStep ∈ s))) =
      (PMF.uniformOfFintype (BitString m)).bind fun y => PMF.pure (decide (y ∈ s)) := by
    rw [← hmap, PMF.bind_map]
    rfl
  rw [hbind, Probability.PMF.bind_apply_toReal]
  simp [PMF.pure_apply, eq_comm (a := true), apply_ite ENNReal.toReal, div_eq_mul_inv, mul_comm]

private theorem prob_sum_mem_le_half {m : ℕ} (hm : 1 ≤ m) {s : Finset (BitString m)}
    (hs : 2 * s.card ≤ 2 ^ m) :
    Pr[(PMF.uniformOfFintype (BitString m → BitString m)).bind
        fun f => PMF.pure (decide (f 0 + f diffStep ∈ s))] ≤ 1 / 2 := by
  rw [prob_sum_mem_eq hm s, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hs' : 2 * (s.card : ℝ) ≤ (2 : ℝ) ^ m := by cast_linarith
  linarith

/-- In the ideal PRF game, `unsaltedEMDiffAdversary` outputs `true` with probability at most
`1 / 2` for every `m >= 1` and `2 ^ m <= S`. -/
theorem succProbability_unsaltedEMIdeal_le_half {m S : ℕ} (hm : 1 ≤ m) (hS : 2 ^ m ≤ S) :
    (Game.succProbability
      (saltedEMIdealGame (Salt := Unit) 2 (unsaltedEMDiffAdversary hS)) : ℝ) ≤ 1 / 2 := by
  rw [Game.coe_succProbability, saltedEMIdealGame, airomGame, Probability.PMF.bind_apply_toReal]
  calc ∑ H : Unit × BitString m → BitString m,
        (uniformOracle (Unit × BitString m) (BitString m) H).toReal *
          Pr[(saltedEMIdealExp 2 ((unsaltedEMDiffAdversary hS).online
            ((unsaltedEMDiffAdversary hS).preprocess H))).run fun q => pure (H q)]
      ≤ ∑ H : Unit × BitString m → BitString m,
          (uniformOracle (Unit × BitString m) (BitString m) H).toReal * (1 / 2) := by
        refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        unfold saltedEMIdealExp AdaptivePRF.saltedPrfRandExperiment
        simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
          Probability.PMF.uniformOfFintype_unit, PMF.pure_bind]
        have heq (f : BitString m → BitString m) :
            ProbComp.eval ((AdaptivePRF.saltedPrfLoop () (fun x => pure (f x))
              ((unsaltedEMDiffAdversary hS).online
                ((unsaltedEMDiffAdversary hS).preprocess H)) 2 none).run fun q => pure (H q)) =
            PMF.pure (decide (f 0 + f diffStep ∈ diffImage H)) := by
          rw [run_unsaltedEMDiff_eq hS H (fun x => pure (f x)) f (fun _ => rfl),
            ProbComp.eval_pure]
        simp_rw [heq]
        exact prob_sum_mem_le_half hm (card_diffImage_le hm H)
    _ = 1 / 2 := by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

/-- **Unsalted Even-Mansour Fixed-Advice Break.** For every `m >= 1` and `2 ^ m <= S`, the
zero-online-RO-query, two-encryption-query `unsaltedEMDiffAdversary` distinguishes unsalted
(`Salt = Unit`) 1-round Even-Mansour from a uniform random function with advantage at least
`1 / 2`. -/
theorem advantage_unsaltedEMDiffAdversary_ge_half {m S : ℕ} (hm : 1 ≤ m) (hS : 2 ^ m ≤ S) :
    (1 / 2 : ℝ) ≤ (Game.advantage
      (saltedEMRealGame (Salt := Unit) 2 (unsaltedEMDiffAdversary hS))
      (saltedEMIdealGame (Salt := Unit) 2 (unsaltedEMDiffAdversary hS)) : ℝ) := by
  rw [Game.coe_advantage, succProbability_unsaltedEMReal_eq_one hS, NNReal.coe_one]
  have hle := succProbability_unsaltedEMIdeal_le_half hm hS
  have h1 := NNReal.coe_le_one.mpr (Game.succProbability_le_one
    (saltedEMIdealGame (Salt := Unit) 2 (unsaltedEMDiffAdversary hS)))
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- **Salted vs. Unsalted Even-Mansour Separation Witness.** At `m = 3`, `S = 8`, `q = 2`, and
`T = 0` online random-oracle queries: unsalted (`Salt = Unit`) 1-round Even-Mansour is
distinguished with advantage at least `1 / 2`, whereas every `(8, 0)`-`AI-ROM` adversary against
salted Even-Mansour with `Salt = BitString 24` has advantage strictly below `1 / 8`. -/
theorem salted_vs_unsalted_evenMansour_separation :
    (∃ (hS : 2 ^ 3 ≤ 8),
      (unsaltedEMDiffAdversary hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedEMRealGame (Salt := Unit) 2 (unsaltedEMDiffAdversary hS))
        (saltedEMIdealGame (Salt := Unit) 2 (unsaltedEMDiffAdversary hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (BitString 24 × BitString 3) (BitString 3) 8
        (BitString 24 × Option (State × BitString 3)) ((BitString 3 × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedEMRealGame 2 A) (saltedEMIdealGame 2 A) : ℝ) < 1 / 8) := by
  constructor
  · exact ⟨by norm_num, unsaltedEMDiffAdversary_isQueryBounded _,
      advantage_unsaltedEMDiffAdversary_ge_half (by norm_num) (by norm_num)⟩
  · intro State A hA
    have h := airom_saltedEM_le (q := 2) (T := 0) (P := 2 ^ 15) (slack := 4)
      A hA (by norm_num) (by norm_num)
    have hcard : Fintype.card (BitString 24) = 2 ^ 24 := BitString.card
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    have hlog : Real.log 2 ≤ 1 := Real.log_two_lt_one.le
    rw [hcard, h2pow] at h
    exact lt_of_le_of_lt h (by cast_linarith)

/-! ### Non-vacuity and Satisfiability Witnesses -/

private example :
    (Game.advantage
      (bfromGame ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
          BitFixingOracle (BitString 1 × BitString 2) (BitString 2) 1)
        (saltedEMRealExp 1)
        fun _ : BitString 1 × Option (Unit × BitString 2) => pure (Sum.inr false))
      (bfromGame ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
          BitFixingOracle (BitString 1 × BitString 2) (BitString 2) 1)
        (saltedEMIdealExp 1)
        fun _ : BitString 1 × Option (Unit × BitString 2) => pure (Sum.inr false)) : ℝ) ≤ 1 / 8 :=
  (bfrom_saltedEM_le _ _ fun _ => .pure _ 0).trans_eq (by
    rw [BitString.card]
    norm_num)

private example :
    (1 / 2 : ℝ) ≤ (Game.advantage
      (saltedEMRealGame (Salt := Unit) 2 (unsaltedEMDiffAdversary (m := 1) (S := 2) (by norm_num)))
      (saltedEMIdealGame (Salt := Unit) 2
        (unsaltedEMDiffAdversary (m := 1) (S := 2) (by norm_num))) : ℝ) :=
  advantage_unsaltedEMDiffAdversary_ge_half (by norm_num) (by norm_num)

/-- Cheating witness for `saltedTwoKeyEMRealGame`: post-whitening `k2` cancels in `y0 + y1`,
so `unsaltedEMDiffAdversary` also achieves advantage at least `1 / 2` in the two-key game. -/
private example :
    (1 / 2 : ℝ) ≤ (Game.advantage
      (saltedTwoKeyEMRealGame (Salt := Unit) 2
        (unsaltedEMDiffAdversary (m := 1) (S := 2) (by norm_num)))
      (saltedEMIdealGame (Salt := Unit) 2
        (unsaltedEMDiffAdversary (m := 1) (S := 2) (by norm_num))) : ℝ) := by
  have hS : 2 ^ 1 ≤ 2 := by norm_num
  have hgame : saltedTwoKeyEMRealGame (Salt := Unit) 2 (unsaltedEMDiffAdversary hS) =
      PMF.pure true := by
    unfold saltedTwoKeyEMRealGame airomGame saltedTwoKeyEMRealExp
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    drop_uniform with H
    rw [Probability.PMF.uniformOfFintype_unit, PMF.pure_bind]
    drop_uniform with k₁
    drop_uniform with k₂
    rw [run_unsaltedEMDiff_eq hS H (evalTwoKeyM () k₁ k₂) (evalTwoKey H () k₁ k₂)
      (fun x => run_evalTwoKeyM H () k₁ k₂ x), ProbComp.eval_pure]
    have hmem : evalTwoKey H () k₁ k₂ 0 + evalTwoKey H () k₁ k₂ diffStep ∈ diffImage H :=
      Finset.mem_image.mpr ⟨k₁, Finset.mem_univ k₁, by
        simp [evalTwoKey, add_comm, add_left_comm, add_assoc]⟩
    simp [hmem]
  rw [Game.coe_advantage, Game.coe_succProbability, hgame]
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]
  have hle := succProbability_unsaltedEMIdeal_le_half (m := 1) (S := 2) (by norm_num) hS
  have h1 := NNReal.coe_le_one.mpr (Game.succProbability_le_one
    (saltedEMIdealGame (Salt := Unit) 2 (unsaltedEMDiffAdversary hS)))
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Cheating-satisfiability witness: when `P = 2` fixes the entire oracle `Unit x BitString 1` to
`0`, a zero-RO-query, two-encryption-query distinguisher checking `E(0) = E(1)` achieves exact
advantage `1 / 2`. -/
private example :
    let O : BitFixingOracle (Unit × BitString 1) (BitString 1) 2 :=
      ⟨Finset.univ, by simp, fun _ => 0⟩
    let B : Unit × Option (Option (BitString 1) × BitString 1) →
        ProbOracleComp (fun _ : Unit × BitString 1 => BitString 1)
          ((BitString 1 × Option (BitString 1)) ⊕ Bool) :=
      fun c => match c.2 with
        | none => pure (Sum.inl (0, none))
        | some (none, y₀) => pure (Sum.inl (diffStep, some y₀))
        | some (some y₀, y₁) => pure (Sum.inr (decide (y₀ = y₁)))
    (Game.advantage (bfromGame O (saltedEMRealExp 2) B)
      (bfromGame O (saltedEMIdealExp 2) B) : ℝ) = 1 / 2 := by
  intro O B
  have hO : O.toPMF = PMF.pure (fun _ => 0) := by
    ext H
    rw [PMF.pure_apply]
    by_cases hH : H = fun _ => 0
    · subst hH
      have hsup : (fun _ : Unit × BitString 1 => (0 : BitString 1)) ∈ O.toPMF.support :=
        (O.mem_support_toPMF_iff _).mpr fun _ _ => rfl
      have huni : ∀ H' ∈ O.toPMF.support, H' = fun _ => 0 := fun H' h' =>
        funext fun x => (O.mem_support_toPMF_iff H').mp h' x (Finset.mem_univ x)
      have := Probability.PMF.sum_toReal O.toPMF
      rw [Finset.sum_eq_single (fun _ => 0) (fun H' _ hne => by
        rw [(O.toPMF.apply_eq_zero_iff H').mpr (fun hs => hne (huni H' hs)),
          ENNReal.toReal_zero]) (fun h => absurd (Finset.mem_univ _) h)] at this
      have h1 : O.toPMF (fun _ => 0) = 1 :=
        (ENNReal.toReal_eq_one_iff _).mp this
      simp [h1]
    · have : H ∉ O.toPMF.support := fun hs =>
        hH (funext fun x => (O.mem_support_toPMF_iff H).mp hs x (Finset.mem_univ x))
      simp [hH, (O.toPMF.apply_eq_zero_iff H).mpr this]
  have hreal : bfromGame O (saltedEMRealExp 2) B = PMF.pure true := by
    rw [bfromGame, evalAgainstOracle, hO, PMF.pure_bind]
    simp only [saltedEMRealExp, AdaptivePRF.saltedPrfRealExperiment, B, AdaptivePRF.saltedPrfLoop,
      run_bind, run_sample, run_evalM, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, eval, zero_add, decide_true, PMF.bind_const]
  have hideal : Pr[bfromGame O (saltedEMIdealExp 2) B] = 1 / 2 := by
    rw [bfromGame, evalAgainstOracle, hO, PMF.pure_bind]
    simp only [saltedEMIdealExp, AdaptivePRF.saltedPrfRandExperiment, B, AdaptivePRF.saltedPrfLoop,
      run_bind, run_sample, run_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, Probability.PMF.uniformOfFintype_unit, PMF.pure_bind]
    have hiff (f : BitString 1 → BitString 1) :
        (f 0 = f diffStep) ↔ (f 0 + f diffStep ∈ ({0} : Finset (BitString 1))) := by
      simp only [Finset.mem_singleton]
      exact ⟨fun h => h ▸ BitString.add_self _,
        fun h => by
          have := congrArg (f 0 + ·) h
          simp only [BitString.add_cancel_left, add_zero] at this
          exact this.symm⟩
    simp_rw [hiff]
    rw [prob_sum_mem_eq (by norm_num) ({0} : Finset (BitString 1))]
    norm_num
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hreal, hideal]
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]
  norm_num

end Cslib.Crypto.AIROM.SaltedEvenMansour
