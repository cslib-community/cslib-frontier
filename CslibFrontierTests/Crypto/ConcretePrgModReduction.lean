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
# Tests for `CslibFrontier.Crypto.Primitives.PRG.ModReductionConcrete`

Exercises all public declarations of `CslibFrontier.Crypto.Primitives.PRG.ModReductionConcrete` on
concrete moduli and generator sizes:

* Remainder-tight `Game.advantage` and `Game.IndistinguishableWithin` transfers (`N = 8, m = 3`),
  exact zero-error divisibility (`N = 6, m = 3`), degenerate `m = 1` zero advantage, and
  asymptotic `Game.Indistinguishable` recovery for `N n = 2 ^ (n + 2)` and `m n = 3`.
* Exact `0`-coin modular-residue bias separations (`N = 3, m = 2` giving `1 / 6`; `N = 3, m = 4`
  giving `1 / 4`; `N = 1, m = 2` giving `1 / 2`), `m ∣ N` vs `¬ m ∣ N` zero-error threshold
  (`N = 6` vs `N = 7` mod `3`), and `constZeroGenerator 6` mod `3` (`2 / 3`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePrgModReduction

open Cslib Cslib.Crypto Cslib.Crypto.PRG.Generator Cslib.Probability
open scoped NNReal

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

example : Game.advantage (((idGenerator 8).modNat 3).realExperiment (modRemainderDistinguisher 8 3))
    (idealExperiment (modRemainderDistinguisher 8 3)) ≤ 1 / 4 :=
  idGenerator_eight_mod_three_concrete_advantage _

example : ((constZeroGenerator 5).modNat 1).advantage (modRemainderDistinguisher 1 1) = 0 :=
  advantage_modNat_one (constZeroGenerator 5) (modRemainderDistinguisher 1 1)

example :
    Game.IndistinguishableWithin
      (fun (A : ℕ → PRG.Adversary (ZMod 3)) n => ((idGenerator 8).modNat 3).realExperiment (A n))
      (fun (A : ℕ → PRG.Adversary (ZMod 3)) n => idealExperiment (Output := ZMod 3) (A n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have hmod := modNat_indistinguishableWithin_mod (N := fun _ => 8) (m := fun _ => 3)
    (TargetWithin := fun (_ : ℕ) (_ : Unit) _ => True)
    (fun _ => idGenerator 8) (fun _ _ => ())
    (idGenerator_indistinguishableWithin (N := fun _ => 8) (Within := fun _ (_ : Unit) _ => True))
    (fun _ _ _ _ => trivial)
  refine hmod.mono fun _ _ => ?_
  norm_num

example :
    Game.IndistinguishableWithin
      (fun (A : ℕ → PRG.Adversary (ZMod 3)) n => ((idGenerator 8).modNat 3).realExperiment (A n))
      (fun (A : ℕ → PRG.Adversary (ZMod 3)) n => idealExperiment (Output := ZMod 3) (A n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (3 / 8 : ℝ≥0)) := by
  have h := modNat_indistinguishableWithin (N := fun _ => 8) (m := fun _ => 3)
    (TargetWithin := fun (_ : ℕ) (_ : Unit) _ => True)
    (fun _ => idGenerator 8) (fun _ _ => ())
    (idGenerator_indistinguishableWithin (N := fun _ => 8) (Within := fun _ (_ : Unit) _ => True))
    (fun _ _ _ _ => trivial)
  simpa using h

example :
    Game.IndistinguishableWithin
      (fun (A : ℕ → PRG.Adversary (ZMod 3)) n => ((idGenerator 6).modNat 3).realExperiment (A n))
      (fun (A : ℕ → PRG.Adversary (ZMod 3)) n => idealExperiment (Output := ZMod 3) (A n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  have h := modNat_indistinguishableWithin_of_dvd (N := fun _ => 6) (m := fun _ => 3)
    (TargetWithin := fun (_ : ℕ) (_ : Unit) _ => True)
    (fun _ => idGenerator 6) (fun _ _ => ()) (fun _ => ⟨2, rfl⟩)
    (idGenerator_indistinguishableWithin (N := fun _ => 6) (Within := fun _ (_ : Unit) _ => True))
    (fun _ _ _ _ => trivial)
  simpa using h

example :
    Game.IndistinguishableWithin
      (fun (A : ℕ → PRG.Adversary (ZMod 1)) n =>
        ((constZeroGenerator 5).modNat 1).realExperiment (A n))
      (fun (A : ℕ → PRG.Adversary (ZMod 1)) n => idealExperiment (Output := ZMod 1) (A n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  modNat_one_indistinguishableWithin (fun _ => constZeroGenerator 5)

example :
    Game.Indistinguishable
      (fun (A : ℕ → PRG.Adversary (ZMod 3)) n =>
        ((idGenerator (2 ^ (n + 2))).modNat 3).realExperiment (A n))
      (fun (A : ℕ → PRG.Adversary (ZMod 3)) n => idealExperiment (Output := ZMod 3) (A n))
      (fun _ => True) := by
  refine modNat_indistinguishable (N := fun n => 2 ^ (n + 2)) (m := fun _ => 3)
    (SourceWithin := fun _ (_ : Unit) _ => True)
    (TargetWithin := fun _ (_ : Unit) _ => True)
    (fun _ => True) (fun n => idGenerator (2 ^ (n + 2))) (fun _ _ => ())
    (idGenerator_indistinguishableWithin (N := fun n => 2 ^ (n + 2)))
    (fun _ _ _ _ => trivial) (fun _ _ => ⟨fun _ => (), trivial, .of_forall fun _ => trivial⟩)
    (fun _ _ => by simp) ?_
  have hle : ∀ n, ((3 : ℕ) : ℝ≥0) / (2 ^ (n + 2) : ℕ) ≤ (3 : ℝ≥0) / 2 ^ n := fun n => by
    refine div_le_div_of_nonneg_left (by norm_num) (pow_pos (by norm_num) n) ?_
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right n 2)
  negligible using hle

example :
    Game.advantage (((idGenerator 3).modNat 2).realExperiment (modRemainderDistinguisher 3 2))
      (idealExperiment (modRemainderDistinguisher 3 2)) = 1 / 6 := by
  rw [advantage_idGenerator_modNat_modRemainderDistinguisher 3 2]
  norm_num

example :
    Game.advantage (((idGenerator 3).modNat 4).realExperiment (modRemainderDistinguisher 3 4))
      (idealExperiment (modRemainderDistinguisher 3 4)) = 1 / 4 := by
  rw [advantage_idGenerator_modNat_modRemainderDistinguisher 3 4]
  norm_num

example :
    Game.advantage (((idGenerator 1).modNat 2).realExperiment (modRemainderDistinguisher 1 2))
      (idealExperiment (modRemainderDistinguisher 1 2)) = 1 / 2 := by
  rw [advantage_idGenerator_modNat_modRemainderDistinguisher 1 2]
  norm_num

example :
    ¬ Game.IndistinguishableWithin
      (fun (A : ℕ → PRG.Adversary (ZMod 2)) n => ((idGenerator 3).modNat 2).realExperiment (A n))
      (fun (A : ℕ → PRG.Adversary (ZMod 2)) n => idealExperiment (Output := ZMod 2) (A n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 7 : ℝ≥0)) :=
  not_modNat_indistinguishableWithin_of_not_dvd (N := fun _ => 3) (m := fun _ => 2)
    (Within := fun _ (_ : Unit) _ => True) 0 () trivial (by norm_num)

example :
    ¬ Game.IndistinguishableWithin
      (fun (A : ℕ → PRG.Adversary (ZMod 4)) n => ((idGenerator 3).modNat 4).realExperiment (A n))
      (fun (A : ℕ → PRG.Adversary (ZMod 4)) n => idealExperiment (Output := ZMod 4) (A n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 5 : ℝ≥0)) :=
  not_modNat_indistinguishableWithin_of_not_dvd (N := fun _ => 3) (m := fun _ => 4)
    (Within := fun _ (_ : Unit) _ => True) 0 () trivial (by norm_num)

example :
    ¬ Game.IndistinguishableWithin
      (fun (A : ℕ → PRG.Adversary (ZMod 2)) n => ((idGenerator 1).modNat 2).realExperiment (A n))
      (fun (A : ℕ → PRG.Adversary (ZMod 2)) n => idealExperiment (Output := ZMod 2) (A n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 3 : ℝ≥0)) :=
  not_modNat_indistinguishableWithin_of_not_dvd (N := fun _ => 1) (m := fun _ => 2)
    (Within := fun _ (_ : Unit) _ => True) 0 () trivial (by norm_num)

example :
    ¬ Game.IndistinguishableWithin
      (fun (A : ℕ → PRG.Adversary (ZMod 3)) n => ((idGenerator 7).modNat 3).realExperiment (A n))
      (fun (A : ℕ → PRG.Adversary (ZMod 3)) n => idealExperiment (Output := ZMod 3) (A n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  not_modNat_indistinguishableWithin_zero_of_not_dvd (N := fun _ => 7) (m := fun _ => 3)
    (Within := fun _ (_ : Unit) _ => True) 0 () (by decide) trivial

example :
    Game.advantage
        (((constZeroGenerator 6).modNat 3).realExperiment (modRemainderDistinguisher 1 3))
        (idealExperiment (modRemainderDistinguisher 1 3)) = 2 / 3 := by
  rw [advantage_constZeroGenerator_modNat 6 3]
  norm_num

example :
    ¬ Game.IndistinguishableWithin
      (fun (A : ℕ → PRG.Adversary (ZMod 3)) n =>
        ((constZeroGenerator 6).modNat 3).realExperiment (A n))
      (fun (A : ℕ → PRG.Adversary (ZMod 3)) n => idealExperiment (Output := ZMod 3) (A n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_modNat_indistinguishableWithin_constZero (N := fun _ => 6) (m := fun _ => 3)
    (Within := fun _ (_ : Unit) _ => True) 0 () trivial (by norm_num)

end CslibFrontierTests.Crypto.ConcretePrgModReduction
