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
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Tests for Concrete Blum–Goldwasser Security and Breaks

Exercises every new/concrete declaration in
`CslibFrontier.Crypto.Computational.BlumGoldwasser.Security` (`eval_gameOn_blumGoldwasser`,
`bgIdealPadGame`, `advantage_gameOn_bgIdealPadGame_le`, `advantage_blumGoldwasser_le`) and
`CslibFrontier.Crypto.Computational.BlumGoldwasser.Concrete`, including concrete `< 1` bounds on
an unconditional bounded Blum-modulus generator (`bgBoundedWitnessGen`), `k = 0` sharpness and
`0`-query
fixed-modulus breaks on `N = 21` and `N = 77`, and the exact `5 / 8` partial-leakage break of
`partialStateOneAdv` on `N = 21` at `n = 0`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteBlumGoldwasser

open Cslib Cslib.Crypto Cslib.Crypto.BlumGoldwasser Cslib.Crypto.Encryption
open Cslib.Probability Turing.MultiTapeTM Filter Topology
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

private def queryWithin : ℕ → ℕ → WordAdversary → Prop :=
  fun _ q A => ∀ m x s ct, (A.choose m x).IsQueryBounded q ∧ (A.guess m s ct).IsQueryBounded q

/-! ### 1. Concrete bounded Blum generator and assumption-free numerical bounds -/

private noncomputable def blumPrimesUpTo (m : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 m).filter fun p => p.Prime ∧ p ≡ 3 [MOD 4]

private noncomputable def blumLogSum (m : ℕ) : ℝ :=
  ∑ p ∈ blumPrimesUpTo m, Real.log p

private theorem eventually_exists_blumPrime_Ioc :
    ∀ᶠ m : ℕ in atTop, ∃ p : ℕ, (p.Prime ∧ p ≡ 3 [MOD 4]) ∧ m < p ∧ p ≤ 2 * m := by
  have hreal := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (q := 4) (a := 3) (by decide)
  have hφ4 : ((Nat.totient 4 : ℝ))⁻¹ = (1 / 2 : ℝ) := by
    have ht : Nat.totient 4 = 2 := by decide
    rw [ht]
    norm_num
  rw [hφ4] at hreal
  have hnat : Tendsto (fun m : ℕ => blumLogSum m / (m : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
    refine (hreal.comp tendsto_natCast_atTop_atTop).congr fun m => ?_
    simp only [Function.comp_apply, Nat.floor_natCast, blumLogSum, blumPrimesUpTo]
  have hmul2 : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun _ ha => by omega⟩
  have h2 : Tendsto (fun m : ℕ => blumLogSum (2 * m) / (m : ℝ)) atTop (𝓝 1) := by
    have hcomp := (hnat.comp hmul2).const_mul 2
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hmR]
  have hdiff : Tendsto (fun m : ℕ => (blumLogSum (2 * m) - blumLogSum m) / (m : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have hsub := h2.sub hnat
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
    exact hsub.congr fun m => (sub_div _ _ _).symm
  filter_upwards [hdiff.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_gt_atTop 0] with m hpos hm
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlt : blumLogSum m < blumLogSum (2 * m) := by
    have := (div_pos_iff_of_pos_right hmR).mp hpos
    linarith
  have hsub : blumPrimesUpTo m ⊆ blumPrimesUpTo (2 * m) := fun p hp => by
    simp only [blumPrimesUpTo, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (by omega)⟩, hp.2⟩
  have hne : (blumPrimesUpTo (2 * m) \ blumPrimesUpTo m).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have heq := Finset.Subset.antisymm hsub hemp
    simp only [blumLogSum, heq, lt_irrefl] at hlt
  obtain ⟨p, hp⟩ := hne
  simp only [Finset.mem_sdiff, blumPrimesUpTo, Finset.mem_filter, Finset.mem_Ioc] at hp
  have hmp : m < p := by
    by_contra hle
    exact hp.2 ⟨⟨hp.1.1.1, Nat.le_of_not_lt hle⟩, hp.1.2⟩
  exact ⟨p, ⟨hp.1.2.1, hp.1.2.2⟩, hmp, hp.1.1.2⟩

private theorem exists_blumThreshold :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∃ p : ℕ, (p.Prime ∧ p ≡ 3 [MOD 4]) ∧ m < p ∧ p ≤ 2 * m :=
  eventually_atTop.mp eventually_exists_blumPrime_Ioc

private theorem exists_bounded_blumDesc (n : ℕ) :
    ∃ d : BlumDesc, n ≤ d.p.size ∧ n ≤ d.q.size := by
  let M₀ := exists_blumThreshold.choose
  let B := max n M₀
  have hBM₀ : M₀ ≤ 2 ^ B := (le_max_right n M₀).trans (Nat.lt_two_pow_self (n := B)).le
  have hBM₁ : M₀ ≤ 2 ^ (B + 1) := hBM₀.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ B))
  obtain ⟨p, hp, hp_gt, hp_le⟩ := exists_blumThreshold.choose_spec (2 ^ B) hBM₀
  obtain ⟨q, hq, hq_gt, _⟩ := exists_blumThreshold.choose_spec (2 ^ (B + 1)) hBM₁
  have hp_lt_q : p < q := by
    calc p ≤ 2 * 2 ^ B := hp_le
      _ = 2 ^ (B + 1) := by ring
      _ < q := hq_gt
  have hn_le_B : 2 ^ n ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (le_max_left n M₀)
  exact ⟨⟨p, q, hp.1, hq.1, hp_lt_q.ne, by simpa [Nat.ModEq] using hp.2,
      by simpa [Nat.ModEq] using hq.2⟩,
    (Nat.lt_size.mpr (hn_le_B.trans hp_gt.le)).le,
    (Nat.lt_size.mpr (hn_le_B.trans (hp_gt.le.trans hp_lt_q.le))).le⟩

private noncomputable def bgBoundedWitnessGen (n : ℕ) : ProbComp BlumDesc :=
  pure (exists_bounded_blumDesc n).choose

private theorem hsize_bgBoundedWitnessGen (n : ℕ) :
    ∀ d ∈ (ProbComp.eval (bgBoundedWitnessGen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size := by
  intro d hd
  simp only [bgBoundedWitnessGen, ProbComp.eval_pure, PMF.support_pure,
    Set.mem_singleton_iff] at hd
  exact hd ▸ (exists_bounded_blumDesc n).choose_spec

private def constFalseAdv (k : ℕ) : WordAdversary where
  choose := fun _ _ => pure ((List.replicate k false, List.replicate k true), [])
  guess := fun _ _ _ => pure false

example :
    Game.advantage
      (ProbComp.eval (gameOn (validMessages 0) (keyGen bgBoundedWitnessGen) encrypt
        (constFalseAdv 0) true 4))
      (bgIdealPadGame 0 bgBoundedWitnessGen (constFalseAdv 0) 4) ≤ 5 / 16 ∧
    Encryption.advantage
      (gameOn (validMessages 0) (keyGen bgBoundedWitnessGen) encrypt (constFalseAdv 0)) 4 ≤
      5 / 8 ∧
    (5 / 8 : ℝ≥0) < 1 := by
  have h1 := advantage_gameOn_bgIdealPadGame_le 0 bgBoundedWitnessGen
    hsize_bgBoundedWitnessGen (constFalseAdv 0) true 4
  have h2 := advantage_blumGoldwasser_le 0 bgBoundedWitnessGen
    hsize_bgBoundedWitnessGen (constFalseAdv 0) 4
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1 h2
  refine ⟨h1.trans_eq (by norm_num), h2.trans_eq (by norm_num), by norm_num⟩

example :
    bgIdealPadGame 0 constGen21 (constFalseAdv 0) 0 = _root_.PMF.pure false ∧
    ProbComp.eval (gameOn (validMessages 1) (keyGen constGen21) encrypt
      (constFalseAdv 1) false 0) = _root_.PMF.pure false := by
  refine ⟨?_, ?_⟩
  · unfold bgIdealPadGame constGen21 constFalseAdv
    simp only [ProbComp.eval_pure, _root_.PMF.pure_bind, ChoiceOut.msg₀_mk, ChoiceOut.msg₁_mk,
      validMessages, List.length_replicate, and_self, decide_true, ↓reduceIte,
      _root_.PMF.bind_const]
  · rw [eval_gameOn_blumGoldwasser]
    simp only [constGen21, constFalseAdv, ProbComp.eval_pure, _root_.PMF.pure_bind,
      ChoiceOut.msg₀_mk, ChoiceOut.msg₁_mk, validMessages, List.length_replicate, and_self,
      decide_true, ↓reduceIte, _root_.PMF.bind_const]

example {ParityWithin : ℕ → ℕ → (ℕ → (ℕ × ℕ) × List Bool → ProbComp Bool) → Prop}
    (hParity : Game.IndistinguishableWithin
      (fun P n => rabinParityGame (fun m => ProbComp.eval (bgBoundedWitnessGen m)) P n)
      (fun _ _ => Probability.PMF.uniformOfFintype Bool) ParityWithin (fun n _ => 1 / 2 ^ n))
    (hsched : ∀ P, Probability.IsPPTOn encRabinPredictorInput encBool (fun x => P x.1 x.2) →
      ∃ r : ℕ → ℕ, (∃ B, ∀ n, r n ≤ B) ∧ ∀ᶠ n in Filter.atTop, ParityWithin n (r n) P) :
    INDCPAOn (validMessages 2) encBits (keyGen bgBoundedWitnessGen) encrypt :=
  indcpaOn_blumGoldwasser_of_rabinParityWithin (ParityRes := ℕ) 2 hsize_bgBoundedWitnessGen
    (fun r => ∃ B, ∀ n, r n ≤ B) hParity hsched
    (fun _ _ => by simpa only [Nat.cast_one] using negligible_const_div_two_pow 1)

/-! ### 2. Fixed-modulus breaks (`N = 21` and `N = 77`), `k = 0` sharpness, and refutation -/

example :
    WordAdversary.IsPPT (fixedModulusAdv d21 4) ∧
    (∀ n, Encryption.advantage (gameOn (validMessages 4) (keyGen constGen21) encrypt
      (fixedModulusAdv d21 4)) n = 1) ∧
    ¬ INDCPAOn (validMessages 4) encBits (keyGen constGen21) encrypt ∧
    Encryption.advantage (gameOn (validMessages 0) (keyGen constGen21) encrypt
      (fixedModulusAdv d21 0)) 0 = 0 := by
  refine ⟨isPPT_fixedModulusAdv d21 4,
    fun n => advantage_gameOn_fixedModulusAdv (d := d21) (k := 4) (by decide) n,
    not_indcpaOn_blumGoldwasser_fixedModulus (d := d21) (k := 4) (by decide), ?_⟩
  rw [Encryption.advantage, eval_gameOn_blumGoldwasser, eval_gameOn_blumGoldwasser]
  simp only [fixedModulusAdv, ProbComp.eval_pure, _root_.PMF.pure_bind, ChoiceOut.msg₀_mk,
    ChoiceOut.msg₁_mk, List.replicate_zero, ite_self, Game.advantage_self]

example :
    (ProbComp.eval (gameOn (validMessages 2) (keyGen constGen77) encrypt
      (fixedModulusAdv d77 2) true 0)) true = 1 ∧
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval
        (gameOn (validMessages 2) (keyGen constGen77) encrypt A false m))
      (fun A m => ProbComp.eval
        (gameOn (validMessages 2) (keyGen constGen77) encrypt A true m))
      queryWithin (fun _ _ => 99 / 100) := by
  refine ⟨?_, ?_⟩
  · unfold constGen77
    rw [eval_gameOn_fixedModulusAdv (d := d77) (k := 2) (by decide) true 0]
    simp
  · refine Game.IndistinguishableWithin.not_of_lt 0 0 (fixedModulusAdv d77 2)
      (fun _ _ _ _ => ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩) ?_
    unfold constGen77
    rw [← Encryption.advantage, advantage_gameOn_fixedModulusAdv (d := d77) (k := 2) (by decide) 0]
    norm_num

/-! ### 3. Exact `5 / 8` partial-leakage witness on the unablated scheme (`N = 21`, `n = 0`) -/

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

example :
    WordAdversary.IsPPT partialStateOneAdv ∧
    ProbComp.eval (gameOn (validMessages 1) (keyGen constGen21) encrypt
      partialStateOneAdv false 0) = _root_.PMF.pure false ∧
    Game.succProbability ((ProbComp.eval (constGen21 0)).bind fun d =>
      (ProbComp.eval (ProbComp.sampleModNat (0 + (encNat d.modulus).length) d.modulus)).map
        fun r => decide (powMod d.modulus (unitOrOne d.modulus r) 2 = 1)) = 5 / 8 ∧
    ((ProbComp.eval (gameOn (validMessages 1) (keyGen constGen21) encrypt
      partialStateOneAdv true 0) true).toNNReal : ℝ) = 5 / 8 ∧
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval
        (gameOn (validMessages 1) (keyGen constGen21) encrypt A false m))
      (fun A m => ProbComp.eval
        (gameOn (validMessages 1) (keyGen constGen21) encrypt A true m))
      queryWithin (fun _ _ => 1 / 2) := by
  refine ⟨isPPT_partialStateOneAdv, eval_gameOn_partialStateOneAdv_false constGen21 0, ?_, ?_, ?_⟩
  · rw [← advantage_gameOn_partialStateOneAdv constGen21 0]
    exact advantage_partialStateOneAdv_d21_zero
  · have hsucc : Game.succProbability (ProbComp.eval (gameOn (validMessages 1) (keyGen constGen21)
        encrypt partialStateOneAdv true 0)) = 5 / 8 := by
      rw [eval_gameOn_partialStateOneAdv_true, ← advantage_gameOn_partialStateOneAdv constGen21 0]
      exact advantage_partialStateOneAdv_d21_zero
    simpa [Game.succProbability] using congrArg ((↑) : ℝ≥0 → ℝ) hsucc
  · refine Game.IndistinguishableWithin.not_of_lt 0 0 partialStateOneAdv
      (fun _ _ _ _ => ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩) ?_
    rw [← Encryption.advantage, advantage_partialStateOneAdv_d21_zero]
    norm_num

end CslibFrontierTests.Crypto.ConcreteBlumGoldwasser
