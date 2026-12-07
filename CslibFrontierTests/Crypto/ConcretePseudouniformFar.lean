/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.FarIndistinguishable
import CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Security
import CslibFrontier.Crypto.Computational.Pseudouniform
import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete checks for `Pseudouniform`, `FarIndistinguishable`, and `FixedKey.advantage_keyGen_le`

Exercises the deduplicated, non-vacuous constructions and exact pointwise bounds in
`CslibFrontier.Crypto.Computational.Pseudouniform`,
`CslibFrontier.Crypto.Computational.FarIndistinguishable`, and
`CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Security` as a standalone private
`module`:

1. `allFalseDist` (`isPPT_allFalseDist`) concrete bias on `fun v => List.replicate v.length false`
   at `n = 0` (`0`) and `n = 3` (`7 / 8`), refuting statistical `Game.IndistinguishableWithin` at
   `ε = 1 / 2` via `Game.IndistinguishableWithin.not_of_lt` (`Pseudouniform.not_constFalse`).
2. `truncPrefixDistinguisher` (`isPPT_truncPrefixDistinguisher`, `advantage_prg_truncPRG_eq`) on
   `fun v => v ++ [true]` at `n = 2`, and `advantage_hardCoreIdeal_padded_eq` on `id` at odd index
   `n = 3`.
3. `generatorImageDist` statistical separation on `fun v => false :: v` at boundary `n = 0` and
   `n = 2` (`≥ 1 / 2`) and exact `1 / 2` hard-core separation on `(id, headD false)` at `n = 1`,
   refuting `Game.IndistinguishableWithin` via `Game.IndistinguishableWithin.not_of_lt`.
4. `FixedKey.advantage_keyGen_le` (with no decryption-circuit argument) verified on a constant-key
   echo `Homomorphic.Scheme` at `n = 0`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePseudouniformFar

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private def constFalseLen (v : List Bool) : List Bool :=
  List.replicate v.length false

private def zeroHeadStretch (v : List Bool) : List Bool :=
  false :: v

private def snocTrue (v : List Bool) : List Bool :=
  v ++ [true]

private def echoScheme : Homomorphic.Scheme where
  keyGen _ := pure ([], [true])
  encrypt _ _ bit := pure [bit]
  decrypt _ _ ct := ct.headD false
  evaluate _ _ _ _ := pure []
  permitted _ _ := True

private def echoAdv : Encryption.Adversary where
  choose _ _ := pure ((false, true), [])
  guess _ _ ct := pure (ct.headD false)

example :
    IsPPT encBool allFalseDist ∧
      Game.advantage (ProbComp.eval (prgRealGame constFalseLen allFalseDist 0))
        (ProbComp.eval (prgIdealGame id allFalseDist 0)) = 0 ∧
      Game.advantage (ProbComp.eval (prgRealGame constFalseLen allFalseDist 3))
        (ProbComp.eval (prgIdealGame id allFalseDist 3)) = 7 / 8 ∧
      ¬ Game.IndistinguishableWithin
        (fun D m => ProbComp.eval (prgRealGame constFalseLen D m))
        (fun D m => ProbComp.eval (prgIdealGame id D m))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Pseudouniform constFalseLen := by
  refine ⟨isPPT_allFalseDist, ?_, ?_, ?_, ?_⟩
  · simpa using advantage_prg_allFalseDist_eq constFalseLen id 0 fun v hv => by
      simp [constFalseLen, hv]
  · rw [advantage_prg_allFalseDist_eq constFalseLen id 3 fun v hv => by simp [constFalseLen, hv]]
    simp only [id_eq]
    rw [show ((2 : ℝ≥0) ^ 3)⁻¹ = (1 / 8 : ℝ≥0) by norm_num]
    exact (eq_tsub_of_add_eq (by norm_num : (7 / 8 : ℝ≥0) + 1 / 8 = 1)).symm
  · refine Game.IndistinguishableWithin.not_of_lt 3 () allFalseDist trivial ?_
    rw [advantage_prg_allFalseDist_eq constFalseLen id 3 fun v hv => by simp [constFalseLen, hv]]
    simp only [id_eq]
    rw [show ((2 : ℝ≥0) ^ 3)⁻¹ = (1 / 8 : ℝ≥0) by norm_num,
      (eq_tsub_of_add_eq (by norm_num : (7 / 8 : ℝ≥0) + 1 / 8 = 1)).symm]
    norm_num
  · exact Pseudouniform.not_constFalse

example :
    IsPPT encBool (truncPrefixDistinguisher allFalseDist) ∧
      Game.advantage (ProbComp.eval (prgRealGame (truncPRG snocTrue) allFalseDist 2))
        (ProbComp.eval (prgIdealGame id allFalseDist 2)) =
      Game.advantage
        (ProbComp.eval (prgRealGame snocTrue (truncPrefixDistinguisher allFalseDist) 2))
        (ProbComp.eval
          (prgIdealGame (fun m => m + 1) (truncPrefixDistinguisher allFalseDist) 2)) ∧
      Game.advantage
        (distinguishingGame (hardCoreIdeal (GoldreichLevin.paddedFunction id) 3)
          (allFalseDist 3))
        (distinguishingGame (BitString.uniformList 4) (allFalseDist 3)) =
      Game.advantage
        (distinguishingGame (generatorEnsemble id 1) (padDistinguisher allFalseDist 1 1))
        (distinguishingGame (BitString.uniformList 1) (padDistinguisher allFalseDist 1 1)) :=
  ⟨isPPT_truncPrefixDistinguisher isPPT_allFalseDist,
    advantage_prg_truncPRG_eq snocTrue (fun m => m + 1) allFalseDist (Nat.le_succ 2),
    advantage_hardCoreIdeal_padded_eq id allFalseDist 3⟩

example :
    (0 : ℝ≥0) ≤
        Game.advantage
          (ProbComp.eval (prgRealGame zeroHeadStretch (generatorImageDist zeroHeadStretch) 0))
          (ProbComp.eval (prgIdealGame (fun m => m + 1) (generatorImageDist zeroHeadStretch) 0)) ∧
      (1 / 2 : ℝ≥0) ≤
        Game.advantage
          (ProbComp.eval (prgRealGame zeroHeadStretch (generatorImageDist zeroHeadStretch) 2))
          (ProbComp.eval (prgIdealGame (fun m => m + 1) (generatorImageDist zeroHeadStretch) 2)) ∧
      ¬ Game.IndistinguishableWithin
        (fun D m => ProbComp.eval (prgRealGame zeroHeadStretch D m))
        (fun D m => ProbComp.eval (prgIdealGame (fun m => m + 1) D m))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 3 : ℝ≥0)) := by
  have h0 := advantage_prg_generatorImageDist_ge zeroHeadStretch (fun m => m + 1) 0
  have h2 := advantage_prg_generatorImageDist_ge zeroHeadStretch (fun m => m + 1) 2
  have hdiv : (2 : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ (2 + 1) = 1 / 2 := by norm_num
  have hval : (1 : ℝ≥0) - (2 : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ (2 + 1) = 1 / 2 := by
    rw [hdiv]
    exact (eq_tsub_of_add_eq (add_halves (1 : ℝ≥0))).symm
  rw [hval] at h2
  refine ⟨le_trans zero_le h0, h2,
    Game.IndistinguishableWithin.not_of_lt 2 () (generatorImageDist zeroHeadStretch) trivial ?_⟩
  exact lt_of_lt_of_le (by norm_num) h2

example :
    Game.advantage
        (ProbComp.eval (prgRealGame (fun seed => id seed ++ [seed.headD false])
          (generatorImageDist (fun seed => id seed ++ [seed.headD false])) 1))
        (distinguishingGame (hardCoreIdeal id 1)
          (generatorImageDist (fun seed => id seed ++ [seed.headD false]) 1)) = 1 / 2 ∧
      ¬ Game.IndistinguishableWithin
        (fun D m => ProbComp.eval (prgRealGame (fun seed => id seed ++ [seed.headD false]) D m))
        (fun D m => distinguishingGame (hardCoreIdeal id m) (D m))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 3 : ℝ≥0)) := by
  have heq := advantage_hardCore_generatorImageDist_eq (f := id)
    (fun seed : List Bool => seed.headD false) (Set.injOn_id _) (n := 1)
  refine ⟨heq, Game.IndistinguishableWithin.not_of_lt 1 ()
    (generatorImageDist (fun seed => id seed ++ [seed.headD false])) trivial ?_⟩
  rw [heq]
  norm_num

example :
    Encryption.advantage
        (Encryption.game (Homomorphic.FixedKey.keyGen echoScheme)
          (Homomorphic.FixedKey.encrypt echoScheme) echoAdv) 0 ≤
      Encryption.advantage
        (Encryption.game echoScheme.keyGen echoScheme.encrypt
          (Homomorphic.FixedKey.zeroAdversary echoScheme echoAdv)) 0 := by
  have hle := Homomorphic.FixedKey.advantage_keyGen_le (E := echoScheme) echoAdv 0 1
    fun keys hk => by
      simp only [echoScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
      subst hk
      rfl
  have hzero (b : Bool) :
      ProbComp.eval (Encryption.circularPublicKey echoScheme.keyGen echoScheme.encrypt true 0 >>=
        Homomorphic.FixedKey.publicKeyGame echoScheme echoAdv b 0) =
      ProbComp.eval (Encryption.circularPublicKey echoScheme.keyGen echoScheme.encrypt false 0 >>=
        Homomorphic.FixedKey.publicKeyGame echoScheme echoAdv b 0) := by
    simp [Encryption.circularPublicKey, echoScheme, Homomorphic.FixedKey.publicKeyGame, echoAdv,
      ProbComp.eval_pure]
  simpa [hzero] using hle

end CslibFrontierTests.Crypto.ConcretePseudouniformFar
