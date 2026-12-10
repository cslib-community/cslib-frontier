/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.BlumGoldwasser.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Tests for Concrete Blum–Goldwasser Security and Breaks

Exercises every public definition and theorem in
`CslibFrontier.Crypto.Computational.BlumGoldwasser.Concrete`, including concrete `< 1` bounds,
fixed-modulus breaks on `N = 21` and `N = 77`, fixed-seed and zero-mask structural ablations,
and the exact `5 / 8` partial-leakage break of `partialStateOneAdv` on `N = 21` at `n = 0`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteBlumGoldwasser

open Cslib Cslib.Crypto Cslib.Crypto.BlumGoldwasser Cslib.Crypto.Encryption
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private def d21 : BlumDesc where
  p := 3
  q := 7
  hp := by decide
  hq := by decide
  hpq := by decide
  hp3 := by decide
  hq3 := by decide

private def d77 : BlumDesc where
  p := 7
  q := 11
  hp := by decide
  hq := by decide
  hpq := by decide
  hp3 := by decide
  hq3 := by decide

private noncomputable def constGen21 : ℕ → ProbComp BlumDesc := fun _ => pure d21

private noncomputable def constGen77 : ℕ → ProbComp BlumDesc := fun _ => pure d77

/-! ### 1. Concrete hybrid bounds and numerical `< 1` regimes -/

example (gen : ℕ → ProbComp BlumDesc)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hpar : ∀ i : Fin 2,
      Game.guessingAdvantage (rabinParityGame (fun m => ProbComp.eval (gen m))
        (bgStepPredictor 2 i.val (fixedSeedAdv 2) true) 4) ≤ 1 / 64) :
    Game.advantage
      (ProbComp.eval (gameOn (validMessages 2) (keyGen gen) encrypt (fixedSeedAdv 2) true 4))
      (bgIdealPadGame 2 gen (fixedSeedAdv 2) 4) ≤ 11 / 32 ∧ (11 / 32 : ℝ≥0) < 1 := by
  refine ⟨(advantage_gameOn_bgIdealPadGame_le 2 gen hsize (fixedSeedAdv 2) true 4).trans ?_,
    by norm_num⟩
  rw [Fin.sum_univ_two]
  have h0 := hpar 0
  have h1 := hpar 1
  calc
    5 / 2 ^ 4 + (Game.guessingAdvantage _ + Game.guessingAdvantage _)
        ≤ 5 / 2 ^ 4 + (1 / 64 + 1 / 64) := add_le_add le_rfl (add_le_add h0 h1)
    _ = 11 / 32 := by norm_num

example (gen : ℕ → ProbComp BlumDesc)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : WordAdversary)
    (hpar : ∀ (b : Bool) (i : Fin 2),
      Game.guessingAdvantage (rabinParityGame (fun m => ProbComp.eval (gen m))
        (bgStepPredictor 2 i.val adversary b) 4) ≤ 1 / 64) :
    Encryption.advantage (gameOn (validMessages 2) (keyGen gen) encrypt adversary) 4 ≤
      11 / 16 ∧ (11 / 16 : ℝ≥0) < 1 := by
  refine ⟨(advantage_blumGoldwasser_le 2 gen hsize adversary 4).trans ?_, by norm_num⟩
  have hsum : (∑ b : Bool, ∑ i : Fin 2, Game.guessingAdvantage
      (rabinParityGame (fun m => ProbComp.eval (gen m))
        (bgStepPredictor 2 i.val adversary b) 4)) ≤ 4 * (1 / 64) := by
    rw [Fintype.sum_bool, Fin.sum_univ_two, Fin.sum_univ_two]
    have hf0 := hpar false 0
    have hf1 := hpar false 1
    have ht0 := hpar true 0
    have ht1 := hpar true 1
    calc
      _ ≤ (1 / 64 + 1 / 64) + (1 / 64 + 1 / 64) := add_le_add (add_le_add ht0 ht1)
        (add_le_add hf0 hf1)
      _ = 4 * (1 / 64) := by ring
  refine (add_le_add le_rfl hsum).trans_eq ?_
  norm_num

example (gen : ℕ → ProbComp BlumDesc)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : WordAdversary)
    (hpar : ∀ (b : Bool) (i : Fin 1),
      Game.guessingAdvantage (rabinParityGame (fun m => ProbComp.eval (gen m))
        (bgStepPredictor 1 i.val adversary b) 6) ≤ 1 / 128) :
    Encryption.advantage (gameOn (validMessages 1) (keyGen gen) encrypt adversary) 6 ≤
      11 / 64 ∧ (11 / 64 : ℝ≥0) < 1 := by
  refine ⟨(advantage_blumGoldwasser_le 1 gen hsize adversary 6).trans ?_, by norm_num⟩
  have hsum : (∑ b : Bool, ∑ i : Fin 1, Game.guessingAdvantage
      (rabinParityGame (fun m => ProbComp.eval (gen m))
        (bgStepPredictor 1 i.val adversary b) 6)) ≤ 2 * (1 / 128) := by
    rw [Fintype.sum_bool, Fin.sum_univ_one, Fin.sum_univ_one]
    have ht := hpar true 0
    have hf := hpar false 0
    calc
      _ ≤ 1 / 128 + 1 / 128 := add_le_add ht hf
      _ = 2 * (1 / 128) := by ring
  refine (add_le_add le_rfl hsum).trans_eq ?_
  norm_num

example (gen : ℕ → ProbComp BlumDesc)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {ParityWithin : ℕ → ℕ → (ℕ → (ℕ × ℕ) × List Bool → ProbComp Bool) → Prop}
    (hParity : Game.IndistinguishableWithin
      (fun P n => rabinParityGame (fun m => ProbComp.eval (gen m)) P n)
      (fun _ _ => Probability.PMF.uniformOfFintype Bool) ParityWithin (fun n _ => 1 / 2 ^ n)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (gameOn (validMessages 2) (keyGen gen) encrypt A true n))
      (fun A n => bgIdealPadGame 2 gen A n)
      (fun n (q : ℕ) A => ∀ i : Fin 2, ParityWithin n (q + 1) (bgStepPredictor 2 i.val A true))
      (fun n _ => 7 / 2 ^ n) := by
  have h := indistinguishableWithin_bgIdealPad_of_rabinParity (k := 2)
    (Within := fun n (q : ℕ) A =>
      ∀ i : Fin 2, ParityWithin n (q + 1) (bgStepPredictor 2 i.val A true))
    hsize hParity true (fun _ _ q => q + 1) (fun _ _ _ hA i => hA i)
  have hsum : ∀ n : ℕ, (5 : ℝ≥0) / 2 ^ n + ∑ _i : Fin 2, (1 : ℝ≥0) / 2 ^ n = 7 / 2 ^ n :=
    fun n => by rw [Fin.sum_univ_two]; ring
  simpa only [hsum] using h

example (gen : ℕ → ProbComp BlumDesc)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {ParityWithin : ℕ → ℕ → (ℕ → (ℕ × ℕ) × List Bool → ProbComp Bool) → Prop}
    (hParity : Game.IndistinguishableWithin
      (fun P n => rabinParityGame (fun m => ProbComp.eval (gen m)) P n)
      (fun _ _ => Probability.PMF.uniformOfFintype Bool) ParityWithin (fun n _ => 1 / 2 ^ n)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (gameOn (validMessages 2) (keyGen gen) encrypt A false n))
      (fun A n => ProbComp.eval (gameOn (validMessages 2) (keyGen gen) encrypt A true n))
      (fun n (q : ℕ) A =>
        ∀ (b : Bool) (i : Fin 2), ParityWithin n (q + 1) (bgStepPredictor 2 i.val A b))
      (fun n _ => 14 / 2 ^ n) := by
  have h := indistinguishableWithin_blumGoldwasser_of_rabinParity (k := 2)
    (Within := fun n (q : ℕ) A =>
      ∀ (b : Bool) (i : Fin 2), ParityWithin n (q + 1) (bgStepPredictor 2 i.val A b))
    hsize hParity (fun _ _ _ q => q + 1) (fun _ _ _ hA b i => hA b i)
  have hsum : ∀ n : ℕ,
      (10 : ℝ≥0) / 2 ^ n + ∑ _b : Bool, ∑ _i : Fin 2, (1 : ℝ≥0) / 2 ^ n = 14 / 2 ^ n :=
    fun n => by rw [Fintype.sum_bool, Fin.sum_univ_two]; ring
  simpa only [hsum] using h

example (gen : ℕ → ProbComp BlumDesc)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {ParityWithin : ℕ → ℕ → (ℕ → (ℕ × ℕ) × List Bool → ProbComp Bool) → Prop}
    (hParity : Game.IndistinguishableWithin
      (fun P n => rabinParityGame (fun m => ProbComp.eval (gen m)) P n)
      (fun _ _ => Probability.PMF.uniformOfFintype Bool) ParityWithin (fun n _ => 1 / 2 ^ n))
    (hsched : ∀ P, Probability.IsPPTOn encRabinPredictorInput encBool (fun x => P x.1 x.2) →
      ∃ r : ℕ → ℕ, (∃ B, ∀ n, r n ≤ B) ∧ ∀ᶠ n in Filter.atTop, ParityWithin n (r n) P) :
    INDCPAOn (validMessages 2) encBits (keyGen gen) encrypt :=
  indcpaOn_blumGoldwasser_of_rabinParityWithin (ParityRes := ℕ) 2 hsize
    (fun r => ∃ B, ∀ n, r n ≤ B) hParity hsched
    (fun _ _ => by simpa only [Nat.cast_one] using negligible_const_div_two_pow 1)

/-! ### 2. Fixed-modulus necessity breaks on `N = 21` and `N = 77` -/

example : WordAdversary.IsPPT (fixedModulusAdv d21 4) := isPPT_fixedModulusAdv d21 4

example (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn (validMessages 4) (keyGen constGen21) encrypt
      (fixedModulusAdv d21 4) bit n) = _root_.PMF.pure bit :=
  eval_gameOn_fixedModulusAdv (d := d21) (k := 4) (by decide) bit n

example (n : ℕ) :
    Encryption.advantage (gameOn (validMessages 4) (keyGen constGen21) encrypt
      (fixedModulusAdv d21 4)) n = 1 :=
  advantage_gameOn_fixedModulusAdv (d := d21) (k := 4) (by decide) n

example : ¬ INDCPAOn (validMessages 4) encBits (keyGen constGen21) encrypt :=
  not_indcpaOn_blumGoldwasser_fixedModulus (d := d21) (k := 4) (by decide)

example : ¬ INDCPAOn (validMessages 2) encBits (keyGen constGen77) encrypt :=
  not_indcpaOn_blumGoldwasser_fixedModulus (d := d77) (k := 2) (by decide)

private def queryWithin : ℕ → ℕ → WordAdversary → Prop :=
  fun _ q A => ∀ m x s ct, (A.choose m x).IsQueryBounded q ∧ (A.guess m s ct).IsQueryBounded q

example (n : ℕ) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval
        (gameOn (validMessages 2) (keyGen fun _ => pure d77) encrypt A false m))
      (fun A m => ProbComp.eval
        (gameOn (validMessages 2) (keyGen fun _ => pure d77) encrypt A true m))
      queryWithin (fun _ _ => 99 / 100) :=
  not_indistinguishableWithin_fixedModulus (d := d77) (k := 2) (by decide) (n := n) (r := 0)
    (fun _ _ _ _ => ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩)
    (by norm_num)

/-! ### 3. Structural ablations: fixed seed and zero mask -/

example : WordAdversary.IsPPT (fixedSeedAdv 4) := isPPT_fixedSeedAdv 4

example (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn (validMessages 4) (keyGen constGen21) bgFixedSeedEncrypt
      (fixedSeedAdv 4) bit n) = _root_.PMF.pure bit :=
  eval_gameOn_bgFixedSeed (k := 4) (by decide) constGen21 bit n

example (n : ℕ) :
    Encryption.advantage (gameOn (validMessages 4) (keyGen constGen21) bgFixedSeedEncrypt
      (fixedSeedAdv 4)) n = 1 :=
  advantage_bgFixedSeedEncrypt (k := 4) (by decide) constGen21 n

example : ¬ INDCPAOn (validMessages 4) encBits (keyGen constGen21) bgFixedSeedEncrypt :=
  not_indcpaOn_bgFixedSeedEncrypt (k := 4) (by decide) constGen21

example (n : ℕ) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (gameOn (validMessages 4) (keyGen constGen21)
        bgFixedSeedEncrypt A false m))
      (fun A m => ProbComp.eval (gameOn (validMessages 4) (keyGen constGen21)
        bgFixedSeedEncrypt A true m))
      queryWithin (fun _ _ => 3 / 4) :=
  not_indistinguishableWithin_bgFixedSeedEncrypt (k := 4) (by decide) constGen21 (n := n) (r := 0)
    (fun _ _ _ _ => ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩)
    (by norm_num)

example : WordAdversary.IsPPT (zeroMaskAdv 4) := isPPT_zeroMaskAdv 4

example (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn (validMessages 4) (keyGen constGen77) bgZeroMaskEncrypt
      (zeroMaskAdv 4) bit n) = _root_.PMF.pure bit :=
  eval_gameOn_bgZeroMask (k := 4) (by decide) constGen77 bit n

example (n : ℕ) :
    Encryption.advantage (gameOn (validMessages 4) (keyGen constGen77) bgZeroMaskEncrypt
      (zeroMaskAdv 4)) n = 1 :=
  advantage_bgZeroMaskEncrypt (k := 4) (by decide) constGen77 n

example : ¬ INDCPAOn (validMessages 4) encBits (keyGen constGen77) bgZeroMaskEncrypt :=
  not_indcpaOn_bgZeroMaskEncrypt (k := 4) (by decide) constGen77

example (n : ℕ) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (gameOn (validMessages 4) (keyGen constGen77)
        bgZeroMaskEncrypt A false m))
      (fun A m => ProbComp.eval (gameOn (validMessages 4) (keyGen constGen77)
        bgZeroMaskEncrypt A true m))
      queryWithin (fun _ _ => 3 / 4) :=
  not_indistinguishableWithin_bgZeroMaskEncrypt (k := 4) (by decide) constGen77 (n := n) (r := 0)
    (fun _ _ _ _ => ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩)
    (by norm_num)

/-! ### 4. Exact `5 / 8` partial-leakage break on the unablated scheme (`N = 21`, `n = 0`) -/

example : WordAdversary.IsPPT partialStateOneAdv := isPPT_partialStateOneAdv

example (n : ℕ) :
    ProbComp.eval (gameOn (validMessages 1) (keyGen constGen21) encrypt
      partialStateOneAdv false n) = _root_.PMF.pure false :=
  eval_gameOn_partialStateOneAdv_false constGen21 n

example (n : ℕ) :
    ProbComp.eval (gameOn (validMessages 1) (keyGen constGen21) encrypt
      partialStateOneAdv true n) =
      (ProbComp.eval (constGen21 n)).bind fun d =>
        (ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.modulus).length) d.modulus)).map
          fun r => decide (powMod d.modulus (unitOrOne d.modulus r) 2 = 1) :=
  eval_gameOn_partialStateOneAdv_true constGen21 n

private theorem advantage_partialStateOneAdv_d21_zero :
    Encryption.advantage (gameOn (validMessages 1) (keyGen constGen21) encrypt
      partialStateOneAdv) 0 = 5 / 8 := by
  rw [advantage_gameOn_partialStateOneAdv]
  dsimp only [constGen21]
  rw [ProbComp.eval_pure, _root_.PMF.pure_bind]
  have hlen : (encNat d21.modulus).length = 5 := by decide
  rw [hlen, zero_add, ProbComp.eval_sampleModNat, _root_.PMF.map_comp]
  apply NNReal.eq
  have hreal : (Game.succProbability ((Probability.PMF.uniformOfFintype (Fin (2 ^ 5))).map
      (fun x : Fin (2 ^ 5) => decide (powMod d21.modulus (unitOrOne d21.modulus
        (x.val % d21.modulus)) 2 = 1))) : ℝ) = 5 / 8 := by
    change (((Probability.PMF.uniformOfFintype (Fin (2 ^ 5))).map _) true).toReal = 5 / 8
    rw [Probability.PMF.toReal_uniformOfFintype_map_apply_true, Finset.dens_eq_card_div_card]
    have hcard : ({x : Fin (2 ^ 5) | decide (powMod d21.modulus (unitOrOne d21.modulus
        (x.val % d21.modulus)) 2 = 1) = true} : Finset (Fin (2 ^ 5))).card = 20 := by
      decide
    rw [hcard, Fintype.card_fin]
    norm_num
  simpa only [Function.comp_def, NNReal.coe_div, NNReal.coe_ofNat] using hreal

example : (5 / 8 : ℝ≥0) < 1 := by norm_num

example : ¬ Game.IndistinguishableWithin
    (fun A m => ProbComp.eval (gameOn (validMessages 1) (keyGen constGen21) encrypt A false m))
    (fun A m => ProbComp.eval (gameOn (validMessages 1) (keyGen constGen21) encrypt A true m))
    (fun (_ : ℕ) (_ : Unit) A => WordAdversary.IsPPT A) (fun _ _ => 1 / 2) :=
  Game.IndistinguishableWithin.not_of_lt (Resource := Unit) 0 () partialStateOneAdv
    isPPT_partialStateOneAdv
    (by rw [← Encryption.advantage, advantage_partialStateOneAdv_d21_zero]; norm_num)

end CslibFrontierTests.Crypto.ConcreteBlumGoldwasser
