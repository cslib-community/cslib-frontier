/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.PRG.ModReductionConcrete
import CslibFrontier.Tactic.Negligible

/-!
# Usability client for `CslibFrontier.Crypto.Primitives.PRG.ModReductionConcrete`

Temporary `module` usability client for `CslibFrontier.Crypto.Primitives.PRG.ModReductionConcrete`
under ordinary `import` (`0` user test exports). Exercises all `12` public exports using a
non-trivial deterministic-budget resource predicate `WithinDetBudget`:

* Remainder-tight `Game.advantage` and `Game.IndistinguishableWithin` transfers (`N = 8, m = 3`
  sharpening `3 / 8` to `1 / 4`), exact zero-error divisibility (`N = 6, m = 3`), degenerate
  `m = 1` zero advantage, and asymptotic `Game.Indistinguishable` recovery for
  `N n = 2 ^ (n + 2)` and `m n = 3`.
* Exact `0`-coin modular-residue bias separations (`N = 3, m = 2` giving `1 / 6`; `N = 3, m = 4`
  giving `1 / 4`; `N = 1, m = 2` giving `1 / 2`), `m ∣ N` vs `¬ m ∣ N` threshold (`N = 7, m = 3`),
  and `constZeroGenerator 6` mod `3` (`2 / 3`), via `Game.IndistinguishableWithin.not_of_lt`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePrgModReduction

open Cslib Cslib.Crypto Cslib.Crypto.PRG.Generator Cslib.Probability
open scoped NNReal

/-- Non-trivial deterministic-budget adversary predicate: requires budget `1 ≤ r` and point-mass
`Bool` outputs at security parameter `n`. -/
private def WithinDetBudget {Out : ℕ → Type*}
    (n r : ℕ) (A : ∀ k, PRG.Adversary (Out k)) : Prop :=
  1 ≤ r ∧ ∀ y, ∃ b : Bool, A n y = PMF.pure b

private theorem modRemainderDistinguisher_withinDetBudget (N m : ℕ → ℕ) (n : ℕ) :
    WithinDetBudget n 1 fun k => modRemainderDistinguisher (N k) (m k) :=
  ⟨le_rfl, fun _ => ⟨_, rfl⟩⟩

private theorem withinDetBudget_non_vacuity :
    ¬ WithinDetBudget (Out := fun _ => ZMod 3) 0 0 (fun _ => modRemainderDistinguisher 4 3) ∧
      ¬ WithinDetBudget (Out := fun _ => ZMod 3) 0 1 (fun _ _ => PMF.uniformOfFintype Bool) := by
  refine ⟨fun h => Nat.not_succ_le_zero 0 h.1, fun h => ?_⟩
  obtain ⟨b, hb⟩ := h.2 0
  have hval := congrArg (fun p : PMF Bool => (p true : ENNReal)) hb
  cases b <;> simp [PMF.uniformOfFintype_apply] at hval

private theorem idGenerator_eight_mod_three_concrete_advantage
    (A : PRG.Adversary (ZMod 3)) :
    Game.advantage (((idGenerator 8).modNat 3).realExperiment A)
        (idealExperiment A) ≤ 1 / 4 := by
  have h0 : Game.advantage ((idGenerator 8).realExperiment fun y : Fin 8 => A (y.val : ZMod 3))
      (idealExperiment fun y : Fin 8 => A (y.val : ZMod 3)) = 0 := by
    have hout : (idGenerator 8).outputDist = PMF.uniformOfFintype (Fin 8) := by
      simp [PRG.Generator.outputDist, idGenerator, PMF.map_id]
    simp [PRG.Generator.realExperiment, PRG.Generator.idealExperiment, hout]
  have hle := gameAdvantage_modNat_le_mod (idGenerator 8) 3 A
  rw [h0, zero_add] at hle
  exact hle.trans (by norm_num)

private theorem concrete_transfers_withinDetBudget :
    Game.advantage (((idGenerator 8).modNat 3).realExperiment (modRemainderDistinguisher 8 3))
        (idealExperiment (modRemainderDistinguisher 8 3)) ≤ 1 / 4 ∧
      Game.IndistinguishableWithin
        (fun A n => ((idGenerator 8).modNat 3).realExperiment (A n))
        (fun A n => idealExperiment (Output := ZMod 3) (A n))
        WithinDetBudget (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      Game.IndistinguishableWithin
        (fun A n => ((idGenerator 8).modNat 3).realExperiment (A n))
        (fun A n => idealExperiment (Output := ZMod 3) (A n))
        WithinDetBudget (fun _ _ => (3 / 8 : ℝ≥0)) ∧
      Game.IndistinguishableWithin
        (fun A n => ((idGenerator 6).modNat 3).realExperiment (A n))
        (fun A n => idealExperiment (Output := ZMod 3) (A n))
        WithinDetBudget (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (fun A n => ((constZeroGenerator 5).modNat 1).realExperiment (A n))
        (fun A n => idealExperiment (Output := ZMod 1) (A n))
        WithinDetBudget (fun _ _ => 0) := by
  have hwith : ∀ {M K : ℕ} (n r : ℕ) (A : ∀ k, PRG.Adversary (ZMod K)),
      WithinDetBudget n r A →
        WithinDetBudget n (r + 1) fun k (y : Fin M) => A k (y.val : ZMod K) :=
    fun _ _ _ ⟨hr, hdet⟩ => ⟨Nat.le_add_left 1 _, fun y => hdet _⟩
  have hmod := modNat_indistinguishableWithin_mod (N := fun _ => 8) (m := fun _ => 3)
    (fun _ => idGenerator 8) (fun _ r => r + 1)
    (idGenerator_indistinguishableWithin (N := fun _ => 8) (Within := WithinDetBudget))
    (fun n r A hw => hwith n r A hw)
  have hdiv : ((8 % 3 : ℕ) : ℝ≥0) / ((8 : ℕ) : ℝ≥0) = (1 / 4 : ℝ≥0) := by norm_num
  have hdiv' : ((3 : ℕ) : ℝ≥0) / ((8 : ℕ) : ℝ≥0) = (3 / 8 : ℝ≥0) := by norm_num
  refine ⟨idGenerator_eight_mod_three_concrete_advantage _, ?_, ?_, ?_, ?_⟩
  · simpa only [zero_add, hdiv] using hmod
  · simpa only [zero_add, hdiv'] using
      modNat_indistinguishableWithin (N := fun _ => 8) (m := fun _ => 3)
        (fun _ => idGenerator 8) (fun _ r => r + 1)
        (idGenerator_indistinguishableWithin (N := fun _ => 8) (Within := WithinDetBudget))
        (fun n r A hw => hwith n r A hw)
  · simpa only [zero_add] using
      modNat_indistinguishableWithin_of_dvd (N := fun _ => 6) (m := fun _ => 3)
        (fun _ => idGenerator 6) (fun _ r => r + 1) (fun _ => ⟨2, rfl⟩)
        (idGenerator_indistinguishableWithin (N := fun _ => 6) (Within := WithinDetBudget))
        (fun n r A hw => hwith n r A hw)
  · exact modNat_one_indistinguishableWithin (fun _ => constZeroGenerator 5)

private theorem asymptotic_det_exp_recovery :
    Game.Indistinguishable
      (fun (A : ℕ → PRG.Adversary (ZMod 3)) n =>
        ((idGenerator (2 ^ (n + 2))).modNat 3).realExperiment (A n))
      (fun (A : ℕ → PRG.Adversary (ZMod 3)) n => idealExperiment (Output := ZMod 3) (A n))
      (fun A => ∀ n y, ∃ b : Bool, A n y = PMF.pure b) := by
  refine modNat_indistinguishable (N := fun n => 2 ^ (n + 2)) (m := fun _ => 3)
    (SourceWithin := WithinDetBudget) (TargetWithin := WithinDetBudget)
    (fun r : ℕ → ℕ => ∃ c, ∀ n, r n ≤ c)
    (fun n => idGenerator (2 ^ (n + 2))) (fun _ r => r + 1)
    (idGenerator_indistinguishableWithin (N := fun n => 2 ^ (n + 2)))
    (fun _ _ _ ⟨hr, hdet⟩ => ⟨Nat.le_add_left 1 _, fun y => hdet _⟩)
    (fun A hA => ⟨fun _ => 1, ⟨1, fun _ => le_rfl⟩,
      Filter.Eventually.of_forall fun n => ⟨le_rfl, hA n⟩⟩)
    (fun _ _ => by simp) ?_
  have hle : ∀ n, ((3 : ℕ) : ℝ≥0) / (2 ^ (n + 2) : ℕ) ≤ (3 : ℝ≥0) / 2 ^ n := fun n => by
    refine div_le_div_of_nonneg_left (by norm_num) (pow_pos (by norm_num) n) ?_
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right n 2)
  negligible using hle

private theorem exact_residue_bias_separations :
    (¬ Game.IndistinguishableWithin
        (fun A n => ((idGenerator 3).modNat 2).realExperiment (A n))
        (fun A n => idealExperiment (Output := ZMod 2) (A n))
        WithinDetBudget (fun _ _ => (1 / 7 : ℝ≥0))) ∧
      (¬ Game.IndistinguishableWithin
        (fun A n => ((idGenerator 3).modNat 4).realExperiment (A n))
        (fun A n => idealExperiment (Output := ZMod 4) (A n))
        WithinDetBudget (fun _ _ => (1 / 5 : ℝ≥0))) ∧
      (¬ Game.IndistinguishableWithin
        (fun A n => ((idGenerator 1).modNat 2).realExperiment (A n))
        (fun A n => idealExperiment (Output := ZMod 2) (A n))
        WithinDetBudget (fun _ _ => (1 / 3 : ℝ≥0))) ∧
      (¬ Game.IndistinguishableWithin
        (fun A n => ((idGenerator 7).modNat 3).realExperiment (A n))
        (fun A n => idealExperiment (Output := ZMod 3) (A n))
        WithinDetBudget (fun _ _ => 0)) ∧
      (¬ Game.IndistinguishableWithin
        (fun A n => ((constZeroGenerator 6).modNat 3).realExperiment (A n))
        (fun A n => idealExperiment (Output := ZMod 3) (A n))
        WithinDetBudget (fun _ _ => (1 / 2 : ℝ≥0))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Game.IndistinguishableWithin.not_of_lt 0 1
      (fun _ => modRemainderDistinguisher 3 2)
      (modRemainderDistinguisher_withinDetBudget (fun _ => 3) (fun _ => 2) 0) ?_
    rw [advantage_idGenerator_modNat_modRemainderDistinguisher 3 2]
    norm_num
  · refine Game.IndistinguishableWithin.not_of_lt 0 1
      (fun _ => modRemainderDistinguisher 3 4)
      (modRemainderDistinguisher_withinDetBudget (fun _ => 3) (fun _ => 4) 0) ?_
    rw [advantage_idGenerator_modNat_modRemainderDistinguisher 3 4]
    norm_num
  · refine Game.IndistinguishableWithin.not_of_lt 0 1
      (fun _ => modRemainderDistinguisher 1 2)
      (modRemainderDistinguisher_withinDetBudget (fun _ => 1) (fun _ => 2) 0) ?_
    rw [advantage_idGenerator_modNat_modRemainderDistinguisher 1 2]
    norm_num
  · refine Game.IndistinguishableWithin.not_of_lt 0 1
      (fun _ => modRemainderDistinguisher 7 3)
      (modRemainderDistinguisher_withinDetBudget (fun _ => 7) (fun _ => 3) 0) ?_
    rw [advantage_idGenerator_modNat_modRemainderDistinguisher 7 3]
    norm_num
  · refine Game.IndistinguishableWithin.not_of_lt 0 1
      (fun _ => modRemainderDistinguisher 1 3)
      (modRemainderDistinguisher_withinDetBudget (fun _ => 1) (fun _ => 3) 0) ?_
    rw [advantage_constZeroGenerator_modNat 6 3]
    norm_num

example :
    ((idGenerator 8).modNat 3).realExperiment (modRemainderDistinguisher 8 3) ≠
      idealExperiment (modRemainderDistinguisher 8 3) := by
  intro h
  have hadv : Game.advantage
      (((idGenerator 8).modNat 3).realExperiment (modRemainderDistinguisher 8 3))
      (idealExperiment (modRemainderDistinguisher 8 3)) = 0 := by
    simp [h]
  rw [advantage_idGenerator_modNat_modRemainderDistinguisher 8 3] at hadv
  norm_num at hadv

end CslibFrontierTests.Crypto.ConcretePrgModReduction
