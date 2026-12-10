/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.FlipHeadBitConcrete
import Mathlib.Tactic.NormNum

/-!
# Checked concrete tests for `Cslib.Crypto` (`FlipHeadBitConcrete`)

Non-vacuous concrete checks for every public declaration in
`CslibFrontier/Crypto/Computational/FlipHeadBitConcrete.lean`:
1. Concrete evaluation of `flipHeadBit` on `[]` and `[false, true]` (`length_flipHeadBit_eq_max`
   word-length bound on `≤ 3`), exact PMF mass `1 / 4` of
   `(BitString.uniformList 2).map flipHeadBit` at `[true, false]` (`map_flipHeadBit_uniformList`),
   and zero guessing bias of `headBitDistinguisher 2`
   (`advantage_headBitDistinguisher_flipHeadBit_uniform_zero`).
2. Explicit `Game.WithinTimeUpTo` and `IsPPT` admissibility witnesses for `headBitDistinguisher`
   and `flipHeadDistinguisher headBitDistinguisher` via `isPPT_headBitDistinguisher`,
   `isPPT_flipHeadDistinguisher`, and `exists_computesInTime_flipHeadDistinguisher`, plus an
   asymptotic `ComputationallyIndistinguishable` refutation on `(BitString.uniformList ·).map
   (false :: ·)` vs `BitString.uniformList (· + 1)` using `flipHeadDistinguisher`.
3. Concrete `Game.WithinTimeUpTo` transfer (`≤ 1 / 2`) between the distinct ensembles
   `((BitString.uniformList n).map (false :: ·)).map flipHeadBit` and
   `BitString.uniformList (n + 1)` via `indistinguishableWithin_map_flipHeadBit_withinTimeUpTo`.
4. Concrete `Game.IndistinguishableWithin.not_of_lt` refutations against
   `Game.WithinTimeUpTo encBool (fun n => n + 1)` using the exact `= 1`, `= 1`, and `= 1 / 2`
   distinguishing advantages (`n = 0` boundary, `false :: _` head-false separation, and sharpness
   against `1 / 4 < 1 / 2`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteFlipHeadBit

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private theorem headBitDistinguisher_withinTimeUpTo (n : ℕ) (auxLen : ℕ → ℕ) :
    ∃ t₀ : ℕ, Game.WithinTimeUpTo encBool auxLen n t₀ headBitDistinguisher := by
  obtain ⟨T, hT, hcomp⟩ :=
    isPPT_iff_exists_polyBounded_computesInTime.mp isPPT_headBitDistinguisher
  obtain ⟨c, d, hle⟩ := hT.exists_le
  refine ⟨c * (n + auxLen n + 1) ^ d, T, fun m hm => ?_, hcomp⟩
  exact (hle (n, m)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))

private theorem headFalse_cons_false_support (n : ℕ) :
    ∀ w ∈ ((BitString.uniformList n).map (false :: ·)).support, w.headD false = false := by
  intro w hwSup
  simp only [PMF.mem_support_map_iff] at hwSup
  rcases hwSup with ⟨s, _, rfl⟩
  rfl

/-! ### 1. Length bounds, uniform invariance, and concrete evaluation -/

example :
    (∀ w : List Bool, w.length ≤ 3 → (flipHeadBit w).length ≤ 3) ∧
      (flipHeadBit []).length = 1 ∧
      ((BitString.uniformList 2).map flipHeadBit) [true, false] = 1 / 4 ∧
      ProbComp.eval (flipHeadDistinguisher headBitDistinguisher 2 [false, true]) = PMF.pure true ∧
      ProbComp.eval (flipHeadDistinguisher headBitDistinguisher 2 [true, false]) = PMF.pure false ∧
      Game.guessingAdvantage
        (distinguishingGame ((BitString.uniformList 2).map flipHeadBit)
          (headBitDistinguisher 2)) = 0 := by
  refine ⟨fun w hw => ?_, (length_flipHeadBit_eq_max []).trans (by decide), ?_, ?_, ?_, ?_⟩
  · rw [length_flipHeadBit_eq_max]
    omega
  · rw [map_flipHeadBit_uniformList 1]
    have hcard :
        (Finset.univ.filter fun r : Fin 2 → Bool => List.ofFn r = [true, false]).card = 1 := by
      decide
    have h := BitString.uniformList_map_apply id 2 [true, false]
    simp only [PMF.map_id, id_eq, hcard, Nat.cast_one] at h
    rw [h]
    norm_num
  · simp [flipHeadDistinguisher, headBitDistinguisher, flipHeadBit]
  · simp [flipHeadDistinguisher, headBitDistinguisher, flipHeadBit]
  · have hunif : distinguishingGame (BitString.uniformList 2) (headBitDistinguisher 2) =
        PMF.uniformOfFintype Bool := by
      rw [distinguishingGame_eq_bind, BitString.uniformList_succ, PMF.monad_bind_eq_bind,
        PMF.bind_bind]
      simp only [PMF.bind_map, Function.comp_def, headBitDistinguisher, ProbComp.eval_pure,
        List.headD_cons, PMF.bind_const, PMF.bind_pure]
    change Game.advantage
      (distinguishingGame ((BitString.uniformList 2).map flipHeadBit) (headBitDistinguisher 2))
      (PMF.uniformOfFintype Bool) = 0
    rw [← hunif]
    exact advantage_headBitDistinguisher_flipHeadBit_uniform_zero 1

/-! ### 2. Concrete runtime certificate and asymptotic separation via `flipHeadDistinguisher` -/

example :
    ∃ c d : ℕ, ∃ TA : ℕ → ℕ → ℕ,
      ComputesInTime encBool (fun n m => c * (n + m + 1) ^ d + TA n (max 1 m))
        (flipHeadDistinguisher headBitDistinguisher) ∧
      Game.WithinTimeUpTo encBool (fun n => n + 1) 2
        (c * (2 + 3 + 1) ^ d + TA 2 3) (flipHeadDistinguisher headBitDistinguisher) ∧
      (∀ m ≤ 3, TA 2 m ≤ TA 2 3) := by
  obtain ⟨T₀, hT₀, hTA⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp isPPT_headBitDistinguisher
  obtain ⟨ct, dt, hle⟩ := hT₀.exists_le
  let TA : ℕ → ℕ → ℕ := fun n m => ct * (n + m + 1) ^ dt
  have hTA_mono : ComputesInTime encBool TA headBitDistinguisher :=
    hTA.mono fun n m => hle (n, m)
  obtain ⟨c, d, htime⟩ := exists_computesInTime_flipHeadDistinguisher
  have hcomp := htime headBitDistinguisher TA hTA_mono
  refine ⟨c, d, TA, hcomp, ?_, fun m hm =>
    Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by omega) dt)⟩
  refine ⟨fun k m => c * (k + m + 1) ^ d + TA k (max 1 m), fun m hm => ?_, hcomp⟩
  dsimp only at hm
  refine Nat.add_le_add ?_ ?_
  · exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  · exact Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by omega) dt)

/-! ### 3. Distinct-ensemble `WithinTimeUpTo` transfer (`≤ 1 / 2`) and tightness (`¬ ≤ 1 / 4`) -/

example :
    (∃ _c _d : ℕ, Game.IndistinguishableWithin
      (fun adv n => distinguishingGame
        (((BitString.uniformList n).map (false :: ·)).map flipHeadBit) (adv n))
      (fun adv n => distinguishingGame (BitString.uniformList (n + 1)) (adv n))
      (Game.WithinTimeUpTo encBool (fun n => n + 1)) (fun _ _ => 1 / 2)) ∧
      ¬ Game.IndistinguishableWithin
        (fun adv n => distinguishingGame
          (((BitString.uniformList n).map (false :: ·)).map flipHeadBit) (adv n))
        (fun adv n => distinguishingGame (BitString.uniformList (n + 1)) (adv n))
        (Game.WithinTimeUpTo encBool (fun n => n + 1)) (fun _ _ => 1 / 4) := by
  have hhalf : Game.IndistinguishableWithin
      (fun adv n => distinguishingGame ((BitString.uniformList n).map (false :: ·)) (adv n))
      (fun adv n => distinguishingGame (BitString.uniformList (n + 1)) (adv n))
      (Game.WithinTimeUpTo encBool (fun n => n + 1)) (fun _ _ => 1 / 2) := by
    intro n _ adv _
    let dF := distinguishingGame ((BitString.uniformList n).map (false :: ·)) (adv n)
    let dT := distinguishingGame ((BitString.uniformList n).map (true :: ·)) (adv n)
    have hunif : distinguishingGame (BitString.uniformList (n + 1)) (adv n) =
        (PMF.uniformOfFintype Bool).bind fun b => if b then dT else dF := by
      simp only [distinguishingGame_eq_bind, BitString.uniformList_succ, PMF.monad_bind_eq_bind,
        PMF.bind_bind]
      congr 1
      funext b
      cases b <;> simp [dT, dF, distinguishingGame_eq_bind, PMF.bind_map, Function.comp_def]
    have hsucc : (Game.succProbability (distinguishingGame (BitString.uniformList (n + 1))
        (adv n)) : ℝ) = ((dT.succProbability : ℝ) + (dF.succProbability : ℝ)) / 2 := by
      rw [hunif]
      simp only [Game.succProbability, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
        PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ↓reduceIte,
        Bool.false_eq_true]
      rw [ENNReal.toNNReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
        ENNReal.toNNReal_mul, ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_ofNat]
      ring
    apply NNReal.coe_le_coe.mp
    rw [Game.coe_advantage, hsucc]
    let a : ℝ := dT.succProbability
    let b : ℝ := dF.succProbability
    have h0 : 0 ≤ a := NNReal.coe_nonneg _
    have h1 : a ≤ 1 := by exact_mod_cast dT.succProbability_le_one
    have h2 : 0 ≤ b := NNReal.coe_nonneg _
    have h3 : b ≤ 1 := by exact_mod_cast dF.succProbability_le_one
    change |b - (a + b) / 2| ≤ 1 / 2
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨c, d, htrans⟩ := indistinguishableWithin_map_flipHeadBit_withinTimeUpTo
    (fun n => n + 1) (fun _ => by omega) hhalf
  have htransUnif : Game.IndistinguishableWithin
      (fun adv n => distinguishingGame
        (((BitString.uniformList n).map (false :: ·)).map flipHeadBit) (adv n))
      (fun adv n => distinguishingGame (BitString.uniformList (n + 1)) (adv n))
      (Game.WithinTimeUpTo encBool (fun n => n + 1)) (fun _ _ => 1 / 2) := by
    simpa only [map_flipHeadBit_uniformList] using htrans
  obtain ⟨t₀, hw⟩ := headBitDistinguisher_withinTimeUpTo 2 (fun n => n + 1)
  refine ⟨⟨c, d, htransUnif⟩,
    Game.IndistinguishableWithin.not_of_lt 2 t₀ headBitDistinguisher hw ?_⟩
  rw [advantage_headBitDistinguisher_flipHeadBit_of_headFalse_vs_uniform
    ((BitString.uniformList 2).map (false :: ·)) 3 2 (by omega) (headFalse_cons_false_support 2)]
  exact NNReal.coe_lt_coe.mp (by norm_num)

/-! ### 4. Boundary and head-false `WithinTimeUpTo` separations + PPT refutation -/

example :
    ¬ Game.IndistinguishableWithin
        (fun adv n => distinguishingGame ((BitString.uniformList n).map flipHeadBit) (adv n))
        (fun adv n => distinguishingGame (BitString.uniformList n) (adv n))
        (Game.WithinTimeUpTo encBool (fun n => n + 1)) (fun _ _ => 3 / 4) ∧
      ¬ Game.IndistinguishableWithin
        (fun adv n => distinguishingGame
          (((BitString.uniformList n).map (false :: ·)).map flipHeadBit) (adv n))
        (fun adv n => distinguishingGame ((BitString.uniformList n).map (false :: ·)) (adv n))
        (Game.WithinTimeUpTo encBool (fun n => n + 1)) (fun _ _ => 3 / 4) ∧
      ¬ ComputationallyIndistinguishable
        (fun n => (BitString.uniformList n).map (false :: ·))
        (fun n => BitString.uniformList (n + 1)) := by
  obtain ⟨t₀, hw0⟩ := headBitDistinguisher_withinTimeUpTo 0 (fun n => n + 1)
  obtain ⟨t₂, hw2⟩ := headBitDistinguisher_withinTimeUpTo 2 (fun n => n + 1)
  refine ⟨?_, ?_, fun hCI => ?_⟩
  · exact Game.IndistinguishableWithin.not_of_lt 0 t₀ headBitDistinguisher hw0 <| by
      rw [advantage_headBitDistinguisher_flipHeadBit_zero_vs_uniform]
      exact NNReal.coe_lt_coe.mp (by norm_num)
  · exact Game.IndistinguishableWithin.not_of_lt 2 t₂ headBitDistinguisher hw2 <| by
      rw [advantage_headBitDistinguisher_flipHeadBit_of_headFalse
        ((BitString.uniformList 2).map (false :: ·)) 2 (headFalse_cons_false_support 2)]
      exact NNReal.coe_lt_coe.mp (by norm_num)
  have hneg := hCI (flipHeadDistinguisher headBitDistinguisher)
    (isPPT_flipHeadDistinguisher isPPT_headBitDistinguisher)
  have hadvConst : ∀ n, Game.advantage
      (distinguishingGame ((BitString.uniformList n).map (false :: ·))
        (flipHeadDistinguisher headBitDistinguisher n))
      (distinguishingGame (BitString.uniformList (n + 1))
        (flipHeadDistinguisher headBitDistinguisher n)) = 1 / 2 := by
    intro n
    have hFlip : ∀ X : PMF (List Bool),
        distinguishingGame X (flipHeadDistinguisher headBitDistinguisher n) =
          distinguishingGame (X.map flipHeadBit) (headBitDistinguisher n) := by
      intro X
      simp [distinguishingGame_eq_bind, flipHeadDistinguisher, PMF.bind_map, Function.comp_def]
    rw [hFlip, hFlip, map_flipHeadBit_uniformList]
    exact advantage_headBitDistinguisher_flipHeadBit_of_headFalse_vs_uniform
      ((BitString.uniformList n).map (false :: ·)) (n + 1) n (by omega)
      (headFalse_cons_false_support n)
  have hlim : Filter.Tendsto (fun _ : ℕ => (1 / 2 : ℝ≥0)) Filter.atTop (nhds 0) := by
    simpa using (hneg.congr hadvConst) 0
  exact (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds hlim)

end CslibFrontierTests.Crypto.ConcreteFlipHeadBit
