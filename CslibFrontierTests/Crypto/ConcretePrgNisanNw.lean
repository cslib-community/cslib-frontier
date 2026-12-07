/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.RandomFunction
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Crypto.Primitives.PRG.Nisan.Concrete
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Concrete
import CslibFrontier.Crypto.Primitives.PRG.Parallel.Concrete

/-!
# Checked tests for concrete PRG bounds and sharpness attacks (Nisan, NW, Parallel)

This regression module checks ordinary imports and exports no declarations:

1. **Nisan (`Nisan/Concrete.lean`)**:
   * `bitGenerator_indistinguishableWithin` at `k = 0` (`0`-error boundary) and `(n, k) = (4, 2)`.
   * `bitGenerator_exp_indistinguishableWithin` specialized to `k = 1`, `a = 2`, `d = 2` (`1 / 4`
     bound for width `w ≤ 4`).
   * Width-`2` read-once parity break (`IsReadOnceTest 2`) for `bitGenerator 1 2` (`1 / 4`
     advantage, refuting `ε = 1 / 5` via `Game.IndistinguishableWithin.not_of_lt`).
   * Expanding support-avoidance break for `bitGenerator 1 3` using `Generator.rangeAdversary`
     (`≥ 1 / 2`, refuting `ε = 1 / 3`).
2. **Nisan–Wigderson (`NisanWigderson/Concrete.lean`)**:
   * Explicit `(4, 2, 1, 6)` combinatorial stretching design (`design4216`) and
     repeated-block design (`designDup`).
   * `0`-gate projection bias break (`1 / 4` on `x ↦ x 0 && x 1`, refuting `ε = 1 / 5`).
   * `5`-gate block-coincidence break on balanced `x ↦ x 0` (`1 / 2`, refuting `ε = 1 / 3`).
   * Stretching support-avoidance break on `design4216` using `Generator.rangeAdversary`
     (`≥ 3 / 4`, refuting `ε = 2 / 3`).
   * Unconditional non-vacuous existential stretching witness (`ℓ = 640000 < m = 640001`,
     `n = 400`, `a = 3`, `S ≤ 1000`, `ε = 1 / 10`) exercising both
     `nwGenerator_indistinguishableWithin` and
     `nwGenerator_averageCaseHard_indistinguishableWithin` via `Design.nonempty_four_mul_sq` and
     `exists_forall_complexity_le_card_agree_lt`, plus a non-vacuous exponential-hardness
     instantiation of `tableGenerator_indistinguishableWithin_one_sixth`.
3. **Parallel composition (`Parallel/Concrete.lean`)**:
   * `pairRepeat : Bool → Bool × Bool` (`b ↦ (b, b)`) with `n = 0` boundary (`0` advantage on a
     concrete test), `n = 2` coordinate-`1` projection (`1 / 2`), and `n = 3` conjunction
     amplification (`7 / 8`, refuting `ε = 3 / 4`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePrgNisanNw

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.PRG Finset
open scoped NNReal

/-! ### 1. Nisan concrete bounds and width-`2` / support breaks -/

/-- `k = 0` boundary: `bitGenerator 2 0` fools all read-once tests with `0` advantage. -/
private theorem nisan_k0_zero_error :
    Game.IndistinguishableWithin
      (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 0 * 2))) m =>
        (Nisan.bitGenerator 2 0).realExperiment (A m))
      (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 0 * 2))) m =>
        Generator.idealExperiment (A m))
      (fun m (w : ℕ) A => IsReadOnceTest w (A m))
      (fun _ _ => (0 : ℝ≥0)) := by
  have h := Nisan.bitGenerator_indistinguishableWithin (fun _ => 2) (fun _ => 0)
  refine h.mono ?_
  intro m w
  simp

/-- Concrete `bitGenerator` instantiation at `n = 4, k = 2` (`(2 ^ 2 - 1) * w / 8`). -/
private theorem nisan_bitGenerator_4_2 :
    Game.IndistinguishableWithin
      (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 2 * 4))) m =>
        (Nisan.bitGenerator 4 2).realExperiment (A m))
      (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 2 * 4))) m =>
        Generator.idealExperiment (A m))
      (fun m (w : ℕ) A => IsReadOnceTest w (A m))
      (fun _ w => (3 * w : ℝ≥0) / 8) := by
  have h := Nisan.bitGenerator_indistinguishableWithin (fun _ => 4) (fun _ => 2)
  refine h.mono ?_
  intro m w
  have hsq : NNReal.sqrt (2 ^ 4 : ℝ≥0) = 4 := by
    rw [← NNReal.coe_inj]
    norm_num [Real.sqrt_eq_iff_mul_self_eq]
  rw [← NNReal.coe_le_coe]
  push_cast [hsq, NNReal.coe_sub (show (1 : ℝ≥0) ≤ 2 ^ 2 by norm_num)]
  norm_num

/-- Concrete `(2 ^ d)⁻¹ = 1 / 4` specialization at `k = 1, a = 2, d = 2` (`w ≤ 4`). -/
private theorem nisan_bitGenerator_exp_2 :
    Game.IndistinguishableWithin
      (fun (A : ∀ d, PRG.Adversary (BitString (2 ^ 1 * (2 * (1 + 2 + d))))) d =>
        (Nisan.bitGenerator (2 * (1 + 2 + d)) 1).realExperiment (A d))
      (fun (A : ∀ d, PRG.Adversary (BitString (2 ^ 1 * (2 * (1 + 2 + d))))) d =>
        Generator.idealExperiment (A d))
      (fun d (w : ℕ) A => w ≤ 2 ^ 2 ∧ IsReadOnceTest w (A d))
      (fun d _ => (2 ^ d : ℝ≥0)⁻¹) :=
  Nisan.bitGenerator_exp_indistinguishableWithin (fun _ => 1) (fun _ => 2)

/-- `bitGenerator 1 2` is broken with exact advantage `1 / 4` by a width-`2` read-once program,
refuting `ε = 1 / 5`. -/
private theorem nisan_bitGenerator_1_2_width2_break :
    (Nisan.bitGenerator 1 2).advantage (Nisan.firstFourParityAdv (2 ^ 2 * 1)) = 1 / 4 ∧
      ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 2 * 1))) m =>
          (Nisan.bitGenerator 1 2).realExperiment (A m))
        (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 2 * 1))) m =>
          Generator.idealExperiment (A m))
        (fun m (w : ℕ) A => IsReadOnceTest w (A m))
        (fun _ _ => (1 / 5 : ℝ≥0)) := by
  have hadv := Nisan.advantage_bitGenerator_one_firstFourParity (k := 2) (by decide)
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 2
    (fun m => Nisan.firstFourParityAdv (2 ^ 2 * 1))
    (Nisan.isReadOnceTest_firstFourParityAdv _) ?_⟩
  rw [← NNReal.coe_lt_coe, ← Generator.advantage_eq_game, hadv]
  norm_num

/-- Expanding support-avoidance break for `bitGenerator 1 3` (`seed = 7`, `out = 8`, gap `≥ 1 / 2`,
refuting `ε = 1 / 3`). -/
private theorem nisan_bitGenerator_1_3_support_break :
    (1 / 2 : ℝ) ≤ (Nisan.bitGenerator 1 3).advantage
        (Nisan.bitGenerator 1 3).rangeAdversary ∧
      ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 3 * 1))) j =>
          (Nisan.bitGenerator 1 3).realExperiment (A j))
        (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 3 * 1))) j =>
          Generator.idealExperiment (A j))
        (fun _ (_ : Unit) _ => True)
        (fun _ _ => (1 / 3 : ℝ≥0)) := by
  have h1 : (1 / 2 : ℝ) ≤
      (Nisan.bitGenerator 1 3).advantage (Nisan.bitGenerator 1 3).rangeAdversary := by
    have hcard := (Nisan.bitGenerator 1 3).one_sub_card_div_le_advantage_rangeAdversary
    rw [Nisan.card_bitSeed, BitString.card] at hcard
    norm_num at hcard
    linarith
  refine ⟨h1, Game.IndistinguishableWithin.not_of_lt 0 ()
    (fun _ => (Nisan.bitGenerator 1 3).rangeAdversary) trivial ?_⟩
  rw [← NNReal.coe_lt_coe, ← Generator.advantage_eq_game]
  exact lt_of_lt_of_le (by norm_num) h1

/-! ### 2. Nisan–Wigderson concrete designs, attacks, and non-vacuous fooling witnesses -/

/-- Explicit `(4, 2, 1, 6)` combinatorial stretching design: all six `2`-subsets of `Fin 4`
have pairwise intersection size at most `1`. -/
private def design4216 : NisanWigderson.Design 4 2 1 6 where
  block
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {0, 2}
    | ⟨2, _⟩ => {0, 3}
    | ⟨3, _⟩ => {1, 2}
    | ⟨4, _⟩ => {1, 3}
    | ⟨5, _⟩ => {2, 3}
  card_block i := by fin_cases i <;> decide
  card_inter_le {i j} hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Degenerate repeated-block `(2, 2, 2, 2)` design where blocks `0` and `1` coincide. -/
private def designDup : NisanWigderson.Design 2 2 2 2 where
  block _ := {0, 1}
  card_block _ := by decide
  card_inter_le _ := by decide

/-- Biased `2`-bit predicate `x ↦ x 0 && x 1` (`dens = 1 / 4`). -/
private def fAnd : BooleanFunction 2 := fun x => x 0 && x 1

/-- Balanced `2`-bit predicate `x ↦ x 0` (`dens = 1 / 2`). -/
private def fBal : BooleanFunction 2 := fun x => x 0

/-- `0`-gate projection bias break: `nwWireTest` distinguishes `generator design4216 fAnd` with
exact advantage `1 / 4`, refuting `ε = 1 / 5` at `S = 0`. -/
private theorem nw_wire_bias_break :
    (NisanWigderson.generator design4216 fAnd).advantage (NisanWigderson.nwWireTest 6 0) = 1 / 4 ∧
      ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → PRG.Adversary (BitString 6)) j =>
          (NisanWigderson.generator design4216 fAnd).realExperiment (A j))
        (fun (A : ℕ → PRG.Adversary (BitString 6)) j =>
          Generator.idealExperiment (A j))
        (fun j (S : ℕ) A => IsCircuitTest S (A j))
        (fun _ _ => (1 / 5 : ℝ≥0)) := by
  have hdens : (Finset.dens {x : Fin 2 → Bool | fAnd x = true} : ℝ) = 1 / 4 := by
    rw [Finset.dens_eq_card_div_card]
    have hcard : #{x : Fin 2 → Bool | fAnd x = true} = 1 := by decide
    have htot : Fintype.card (Fin 2 → Bool) = 4 := by decide
    rw [hcard, htot]
    norm_num
  have hadv : (NisanWigderson.generator design4216 fAnd).advantage
      (NisanWigderson.nwWireTest 6 0) = 1 / 4 := by
    rw [NisanWigderson.advantage_nwGenerator_nwWireTest, hdens]
    norm_num
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 0
    (fun _ => NisanWigderson.nwWireTest 6 0) (NisanWigderson.isCircuitTest_nwWireTest 6 0) ?_⟩
  rw [← NNReal.coe_lt_coe, ← Generator.advantage_eq_game, hadv]
  norm_num

/-- `5`-gate block-equality break: even with balanced `fBal`, coinciding blocks in `designDup`
yield exact advantage `1 / 2`, refuting `ε = 1 / 3` at `S = 5`. -/
private theorem nw_block_eq_break :
    (NisanWigderson.generator designDup fBal).advantage
        (NisanWigderson.nwBlockEqTest 2 0 1) = 1 / 2 ∧
      ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → PRG.Adversary (BitString 2)) r =>
          (NisanWigderson.generator designDup fBal).realExperiment (A r))
        (fun (A : ℕ → PRG.Adversary (BitString 2)) r =>
          Generator.idealExperiment (A r))
        (fun r (S : ℕ) A => IsCircuitTest S (A r))
        (fun _ _ => (1 / 3 : ℝ≥0)) := by
  have hadv := NisanWigderson.advantage_nwGenerator_nwBlockEqTest_of_block_eq
    designDup fBal (i := 0) (j := 1) (by decide) rfl
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 5
    (fun _ => NisanWigderson.nwBlockEqTest 2 0 1)
    (NisanWigderson.isCircuitTest_nwBlockEqTest 2 0 1) ?_⟩
  rw [← NNReal.coe_lt_coe, ← Generator.advantage_eq_game, hadv]
  norm_num

/-- Support-avoidance break on `design4216` (`ℓ = 4`, `m = 6`): advantage `≥ 3 / 4`, refuting
`ε = 2 / 3`. -/
private theorem nw_design4216_support_break :
    (3 / 4 : ℝ) ≤ (NisanWigderson.generator design4216 fBal).advantage
        (NisanWigderson.generator design4216 fBal).rangeAdversary ∧
      ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → PRG.Adversary (BitString 6)) j =>
          (NisanWigderson.generator design4216 fBal).realExperiment (A j))
        (fun (A : ℕ → PRG.Adversary (BitString 6)) j =>
          Generator.idealExperiment (A j))
        (fun _ (_ : Unit) _ => True)
        (fun _ _ => (2 / 3 : ℝ≥0)) := by
  have h1 : (3 / 4 : ℝ) ≤ (NisanWigderson.generator design4216 fBal).advantage
      (NisanWigderson.generator design4216 fBal).rangeAdversary := by
    have hcard :=
      (NisanWigderson.generator design4216 fBal).one_sub_card_div_le_advantage_rangeAdversary
    rw [BitString.card, BitString.card] at hcard
    norm_num at hcard
    linarith
  refine ⟨h1, Game.IndistinguishableWithin.not_of_lt 0 ()
    (fun _ => (NisanWigderson.generator design4216 fBal).rangeAdversary) trivial ?_⟩
  rw [← NNReal.coe_lt_coe, ← Generator.advantage_eq_game]
  exact lt_of_lt_of_le (by norm_num) h1

/-- Non-vacuous stretching Nisan–Wigderson circuit-fooling witness (`ℓ = 640000 < m = 640001`,
`n = 400`, `a = 3`, fooling sizes `≤ 1000` and `≤ 2000` with error `1 / 10`), constructed
unconditionally from `Design.nonempty_four_mul_sq` and `exists_forall_complexity_le_card_agree_lt`
via both `nwGenerator_indistinguishableWithin` and
`nwGenerator_averageCaseHard_indistinguishableWithin`. -/
private theorem nw_stretching_fooling_witness :
    ∃ (D : NisanWigderson.Design (4 * 400 ^ 2) 400 3 (4 * 400 ^ 2 + 1))
      (f : BooleanFunction 400),
      Game.IndistinguishableWithin
        (fun (A : ℕ → PRG.Adversary (BitString (4 * 400 ^ 2 + 1))) k =>
          (NisanWigderson.generator D f).realExperiment (A k))
        (fun (A : ℕ → PRG.Adversary (BitString (4 * 400 ^ 2 + 1))) k =>
          Generator.idealExperiment (A k))
        (fun k (S : ℕ) A => S ≤ 1000 ∧ IsCircuitTest S (A k))
        (fun _ _ => (1 / 10 : ℝ≥0)) ∧
      Game.IndistinguishableWithin
        (fun (A : ℕ → PRG.Adversary (BitString (4 * 400 ^ 2 + 1))) k =>
          (NisanWigderson.generator D f).realExperiment (A k))
        (fun (A : ℕ → PRG.Adversary (BitString (4 * 400 ^ 2 + 1))) k =>
          Generator.idealExperiment (A k))
        (fun k (S : ℕ) A => S ≤ 2000 ∧ IsCircuitTest S (A k))
        (fun _ _ => (1 / 10 : ℝ≥0)) := by
  obtain ⟨D0⟩ := NisanWigderson.Design.nonempty_four_mul_sq 400 4
  let D : NisanWigderson.Design (4 * 400 ^ 2) 400 3 (4 * 400 ^ 2 + 1) :=
    D0.subfamily (Fin.castLEEmb (by decide))
  obtain ⟨f, S, hS, hf⟩ := exists_forall_complexity_le_card_agree_lt (n := 400) le_rfl
  have hS_pow : (2 ^ 40 : ℝ) ≤ S := by
    rw [show ((400 : ℕ) : ℝ) / 10 = (40 : ℕ) by norm_num, Real.rpow_natCast] at hS
    exact hS
  have hS_nat : 2 ^ 40 ≤ S := by exact_mod_cast hS_pow
  have hneed1 : 1000 + 1 + (4 * 400 ^ 2 + 1) * (2 ^ 3 * (2 * 3 + 3) + 1) + 1 ≤ S := by omega
  have hneed2 : 2000 + 1 + (4 * 400 ^ 2 + 1) * (2 ^ 3 * (2 * 3 + 3) + 1) + 1 ≤ S := by omega
  have hslack : ((4 * 400 ^ 2 + 1 : ℕ) : ℝ) < ((1 / 10 : ℝ≥0) : ℝ) * S := by
    have : (10 * (4 * 400 ^ 2 + 1) : ℝ) < S := by
      exact_mod_cast (by omega : 10 * (4 * 400 ^ 2 + 1) < S)
    push_cast
    linarith
  have h1 := NisanWigderson.nwGenerator_indistinguishableWithin (fun _ => D) (fun _ => f)
    (fun _ => 1000) (fun _ => (1 / 10 : ℝ≥0)) fun _ _ g hg => by
      refine (hf g (hg.trans hneed1)).trans_le ?_
      have hspos : (0 : ℝ) < S := by positivity
      have hmpos : (0 : ℝ) < (4 * 400 ^ 2 + 1 : ℕ) := by positivity
      rw [add_le_add_iff_left, div_le_div_iff₀ hspos hmpos]
      simpa using hslack.le
  have h2 := NisanWigderson.nwGenerator_averageCaseHard_indistinguishableWithin
    (fun _ => D) (fun _ => f) (fun _ => 2000) (fun _ => (1 / 10 : ℝ≥0))
    (fun _ g hg => (hf g hg).le) (fun _ => hneed2) (fun _ => hslack)
  exact ⟨D, f, h1, h2⟩

private theorem table_poly_lt_exp (c k : ℕ) :
    c * (10 * 2 ^ (k + c + 10) + k + (k + 1) + 1) ^ c < 2 ^ (2 ^ (k + c + 10)) := by
  let t := k + c + 10
  have hquad : ∀ y : ℕ, y * (y + 15) < 2 ^ (y + 10) := fun y => by
    induction y with
    | zero => norm_num
    | succ y ih =>
      have hy : 2 * y + 16 < 2 ^ (y + 10) := by
        have hlt := Nat.lt_two_pow_self (n := y)
        calc 2 * y + 16 ≤ 2 * 2 ^ y + 16 := by omega
          _ < 2 ^ 10 * 2 ^ y := by nlinarith [Nat.one_le_two_pow (n := y)]
          _ = 2 ^ (y + 10) := by rw [← pow_add, add_comm]
      rw [pow_succ']
      nlinarith
  have hk : k + 1 ≤ 2 ^ t := by
    refine (Nat.lt_two_pow_self (n := k)).trans_le (Nat.pow_le_pow_right (by omega) ?_)
    dsimp [t]
    omega
  have harg : 10 * 2 ^ t + k + (k + 1) + 1 ≤ 2 ^ (t + 4) := by
    rw [show 2 ^ (t + 4) = 16 * 2 ^ t by rw [pow_add, mul_comm]; norm_num]
    omega
  have hpoly : c * (10 * 2 ^ t + k + (k + 1) + 1) ^ c ≤ 2 ^ (c * (t + 5)) := by
    calc c * (10 * 2 ^ t + k + (k + 1) + 1) ^ c
        ≤ 2 ^ c * (2 ^ (t + 4)) ^ c :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left harg c)
      _ = 2 ^ (c * (t + 5)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  have hexp : c * (t + 5) < 2 ^ t := by
    dsimp only [t]
    exact (Nat.mul_le_mul (Nat.le_add_left c k) (le_of_eq (by omega))).trans_lt (hquad (k + c))
  exact hpoly.trans_lt (Nat.pow_lt_pow_right (by omega) hexp)

/-- Non-vacuous instantiation of `tableGenerator_indistinguishableWithin_one_sixth` using a hard
truth-table family above any polynomial circuit threshold. -/
private theorem tableGenerator_one_sixth_witness :
    ∃ (n : ℕ → ℕ) (f : ∀ k, BooleanFunction (n k)),
      Game.IndistinguishableWithin
        (fun (A : ∀ k, PRG.Adversary (BitString (k + 1))) k =>
          (Generator.mk (NisanWigderson.tableGenerator (n k) k (k + 1) (f k))).realExperiment (A k))
        (fun (A : ∀ k, PRG.Adversary (BitString (k + 1))) k =>
          Generator.idealExperiment (A k))
        (fun k (S : ℕ) A => S ≤ k ∧ IsCircuitTest S (A k))
        (fun _ _ => (1 / 6 : ℝ≥0)) := by
  obtain ⟨c, hc⟩ := NisanWigderson.tableGenerator_indistinguishableWithin_one_sixth
  let n : ℕ → ℕ := fun k => 10 * 2 ^ (k + c + 10)
  have hex : ∀ k, ∃ f : BooleanFunction (n k),
      c * (n k + k + (k + 1) + 1) ^ c < complexity interpretation (single f) := fun k => by
    have hn400 : 400 ≤ n k := (by norm_num : 400 ≤ 10 * 2 ^ 10).trans
      (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right (by omega) (by omega)))
    obtain ⟨f, S, hS, hf⟩ := exists_forall_complexity_le_card_agree_lt hn400
    have hSn : 2 ^ 2 ^ (k + c + 10) ≤ S := by
      have hdiv : ((n k : ℝ) / 10) = ((2 ^ (k + c + 10) : ℕ) : ℝ) := by
        simp only [n, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
        ring
      rw [hdiv, Real.rpow_natCast] at hS
      exact_mod_cast hS
    have hS2 : 2 ≤ S := (Nat.pow_le_pow_right (by omega) Nat.one_le_two_pow).trans hSn
    have hSlt : S < complexity interpretation (single f) := by
      by_contra! hle
      have hag := hf f hle
      rw [show (#{x : BitString (n k) | f x = f x} : ℝ) / 2 ^ n k = 1 by simp [BitString]] at hag
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (show (2 : ℝ) ≤ S by exact_mod_cast hS2)]
    exact ⟨f, ((table_poly_lt_exp c k).trans_le hSn).trans hSlt⟩
  choose f hf using hex
  exact ⟨n, f, hc n id (fun k => k + 1) f hf⟩

/-! ### 3. Parallel PRG composition bounds and amplification breaks -/

/-- Simple non-uniform PRG mapping `b : Bool` to `(b, b)`. -/
private def pairRepeat : Generator Bool (Bool × Bool) :=
  ⟨fun b => (b, b)⟩

/-- Equality test on `Bool × Bool`: true for `(false, false)` and `(true, true)`. -/
private def eqBoolTest (p : Bool × Bool) : Bool :=
  decide (p.1 = p.2)

private theorem ideal_eqBoolTest :
    (Generator.idealExperiment (fun x => PMF.pure (eqBoolTest x)) true).toReal = 1 / 2 := by
  rw [Generator.toReal_idealExperiment_pure, Finset.dens_eq_card_div_card]
  have hc : #{x : Bool × Bool | eqBoolTest x = true} = 2 := by decide
  have ht : Fintype.card (Bool × Bool) = 4 := by decide
  rw [hc, ht]
  norm_num

/-- `n = 0` boundary: `pairRepeat.parallel 0` has `0` distinguishing advantage on the constant
`true` test. -/
private theorem parallel_zero_pairRepeat_const :
    (pairRepeat.parallel 0).advantage (fun _ => PMF.pure true) = 0 := by
  have h := Generator.parallel_zero_indistinguishableWithin (fun _ => pairRepeat)
    (fun _ (_ : Unit) _ => True) 0 () (fun _ _ => PMF.pure true) trivial
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game] at h
  exact le_antisymm h (abs_nonneg _)

/-- Single-copy and `n = 2` coordinate-`1` projection / `n = 1` all-pass checks (`1 / 2`). -/
private theorem parallel_proj_and_allPass :
    pairRepeat.advantage (fun x => PMF.pure (eqBoolTest x)) = 1 / 2 ∧
      (pairRepeat.parallel 2).advantage
          (Generator.parallelProjAdv (1 : Fin 2) (fun x => PMF.pure (eqBoolTest x))) = 1 / 2 ∧
      (pairRepeat.parallel 1).advantage (Generator.parallelAllPassAdv 1 eqBoolTest) = 1 / 2 := by
  have hsingle : pairRepeat.advantage (fun x => PMF.pure (eqBoolTest x)) = 1 / 2 := by
    rw [Generator.advantage, Generator.toReal_realExperiment_pure,
      Generator.toReal_idealExperiment_pure]
    have h1 : (Finset.dens {s : Bool | eqBoolTest (pairRepeat s) = true} : ℝ) = 1 := by
      rw [Finset.dens_eq_card_div_card]
      have hc : #{s : Bool | eqBoolTest (pairRepeat s) = true} = 2 := by decide
      have ht : Fintype.card Bool = 2 := by decide
      rw [hc, ht]
      norm_num
    have h2 : (Finset.dens {x : Bool × Bool | eqBoolTest x = true} : ℝ) = 1 / 2 := by
      rw [Finset.dens_eq_card_div_card]
      have hc : #{x : Bool × Bool | eqBoolTest x = true} = 2 := by decide
      have ht : Fintype.card (Bool × Bool) = 4 := by decide
      rw [hc, ht]
      norm_num
    rw [h1, h2]
    norm_num
  have hproj : (pairRepeat.parallel 2).advantage
      (Generator.parallelProjAdv (1 : Fin 2) (fun x => PMF.pure (eqBoolTest x))) = 1 / 2 := by
    rw [Generator.advantage_parallel_proj_eq, hsingle]
  have hall : (pairRepeat.parallel 1).advantage (Generator.parallelAllPassAdv 1 eqBoolTest) =
      1 / 2 := by
    rw [Generator.advantage_parallel_allPass_of_support pairRepeat 1 eqBoolTest
      (fun b => by cases b <;> decide) (δ := 1 / 2)
      (by rw [ideal_eqBoolTest]; norm_num)]
    norm_num
  exact ⟨hsingle, hproj, hall⟩

/-- `n = 3` conjunction amplification on `pairRepeat`: exact advantage `1 - (1 / 2) ^ 3 = 7 / 8`,
refuting `ε = 3 / 4`. -/
private theorem parallel_three_amplification_break {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → PRG.Adversary (Fin 3 → Bool × Bool)) → Prop)
    {r : Resource}
    (hw : Within 0 r (fun _ => Generator.parallelAllPassAdv 3 eqBoolTest)) :
    (pairRepeat.parallel 3).advantage (Generator.parallelAllPassAdv 3 eqBoolTest) = 7 / 8 ∧
      ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → PRG.Adversary (Fin 3 → Bool × Bool)) k =>
          (pairRepeat.parallel 3).realExperiment (A k))
        (fun (A : ℕ → PRG.Adversary (Fin 3 → Bool × Bool)) k =>
          Generator.idealExperiment (A k))
        Within (fun _ _ => (3 / 4 : ℝ≥0)) := by
  have hadv : (pairRepeat.parallel 3).advantage (Generator.parallelAllPassAdv 3 eqBoolTest) =
      7 / 8 := by
    rw [Generator.advantage_parallel_allPass_of_support pairRepeat 3 eqBoolTest
      (fun b => by cases b <;> decide) (δ := 1 / 2)
      (by rw [ideal_eqBoolTest]; norm_num)]
    norm_num
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 r
    (fun _ => Generator.parallelAllPassAdv 3 eqBoolTest) hw ?_⟩
  rw [← NNReal.coe_lt_coe, ← Generator.advantage_eq_game, hadv]
  norm_num

end CslibFrontierTests.Crypto.ConcretePrgNisanNw
