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
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete checks for `Pseudouniform`, `FarIndistinguishable`, and `FixedKey.advantage_keyGen_le`

Exercises the deduplicated, non-vacuous constructions and exact pointwise bounds in
`CslibFrontier.Crypto.Computational.Pseudouniform`,
`CslibFrontier.Crypto.Computational.FarIndistinguishable`, and
`CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Security` as a standalone private
`module`:

1. `truncPrefixDistinguisher` (`advantage_prg_truncPRG_eq`) concrete `0` bias on `false :: ·`
   at boundary `n = 0` and `1 / 2` bias at `n = 1` (refuting `Game.IndistinguishableWithin` at
   `ε = 1 / 3`), plus `padDistinguisher` (`advantage_hardCoreIdeal_padded_eq`) exact `1 / 2`
   padding transfer on `fun v => List.replicate v.length false` at `n = 2`.
2. `generatorImageDist` statistical separation on `fun v => false :: v` at boundary `n = 0`
   (`≥ 1 / 2`) and `n = 2` (`≥ 1 / 2`) and exact `1 / 2` hard-core separation on `(id, headD false)`
   at `n = 1`, refuting `Game.IndistinguishableWithin` via `Game.IndistinguishableWithin.not_of_lt`.
3. `FixedKey.advantage_keyGen_le` (with no decryption-circuit argument) verified on a constant-key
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

private def zeroHeadDist : Distinguisher :=
  fun _ w => pure (!(w.headD true))

private def echoScheme : Homomorphic.Scheme where
  keyGen _ := pure ([], [true])
  encrypt _ _ bit := pure [bit]
  decrypt _ _ ct := ct.headD false
  evaluate _ _ _ _ := pure []
  permitted _ _ := True

private def echoAdv : Encryption.Adversary where
  choose _ _ := pure ((false, true), [])
  guess _ _ ct := pure (ct.headD false)

private theorem distinguishingGame_uniformList_succ_zeroHeadDist (n k : ℕ) :
    distinguishingGame (BitString.uniformList (k + 1)) (zeroHeadDist n) =
      PMF.uniformOfFintype Bool := by
  rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, BitString.uniformList_succ,
    PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, zeroHeadDist, ProbComp.eval_pure,
    List.headD_cons, PMF.bind_const]
  ext b
  rw [PMF.bind_apply]
  cases b <;> simp [PMF.uniformOfFintype_apply]

private theorem advantage_pure_true_uniformBool :
    Game.advantage (PMF.pure true) (PMF.uniformOfFintype Bool) = 1 / 2 := by
  rw [Game.advantage_pure_true_left, Game.failProbability_eq, Game.succProbability,
    PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_ofNat, ← one_div]
  exact (eq_tsub_of_add_eq (add_halves (1 : ℝ≥0))).symm

example :
    Game.advantage
        (ProbComp.eval (prgRealGame zeroHeadStretch (truncPrefixDistinguisher zeroHeadDist) 0))
        (ProbComp.eval (prgIdealGame (fun m => m + 1) (truncPrefixDistinguisher zeroHeadDist) 0)) =
        0 ∧
      Game.advantage
        (ProbComp.eval (prgRealGame zeroHeadStretch (truncPrefixDistinguisher zeroHeadDist) 1))
        (ProbComp.eval (prgIdealGame (fun m => m + 1) (truncPrefixDistinguisher zeroHeadDist) 1)) =
        1 / 2 ∧
      ¬ Game.IndistinguishableWithin
        (fun D m => ProbComp.eval (prgRealGame zeroHeadStretch D m))
        (fun D m => ProbComp.eval (prgIdealGame (fun k => k + 1) D m))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 3 : ℝ≥0)) := by
  have h0 :
      Game.advantage
        (ProbComp.eval (prgRealGame zeroHeadStretch (truncPrefixDistinguisher zeroHeadDist) 0))
        (ProbComp.eval (prgIdealGame (fun m => m + 1) (truncPrefixDistinguisher zeroHeadDist) 0)) =
        0 := by
    rw [← advantage_prg_truncPRG_eq zeroHeadStretch (fun m => m + 1) zeroHeadDist (Nat.zero_le 1)]
    have hsame :
        ProbComp.eval (prgRealGame (truncPRG zeroHeadStretch) zeroHeadDist 0) =
          ProbComp.eval (prgIdealGame id zeroHeadDist 0) := by
      simp only [prgRealGame, eval_prgIdealGame, distinguishingGame_eq_bind, id_eq,
        ProbComp.eval_bind, BitString.eval_sampleList, PMF.monad_bind_eq_bind]
      refine PMF.bind_congr_on_support _ _ _ fun v hv => ?_
      have hv0 : v = [] := List.eq_nil_of_length_eq_zero
        (BitString.length_of_mem_support_uniformList hv)
      simp [hv0, truncPRG]
    rw [hsame, Game.advantage_self]
  have h1 :
      Game.advantage
        (ProbComp.eval (prgRealGame zeroHeadStretch (truncPrefixDistinguisher zeroHeadDist) 1))
        (ProbComp.eval (prgIdealGame (fun m => m + 1) (truncPrefixDistinguisher zeroHeadDist) 1)) =
        1 / 2 := by
    rw [← advantage_prg_truncPRG_eq zeroHeadStretch (fun m => m + 1) zeroHeadDist (Nat.le_succ 1)]
    have hreal : ProbComp.eval (prgRealGame (truncPRG zeroHeadStretch) zeroHeadDist 1) =
        PMF.pure true := by
      simp only [prgRealGame, zeroHeadDist, ProbComp.eval_bind, BitString.eval_sampleList,
        ProbComp.eval_pure]
      refine (PMF.bind_congr_on_support _ _ _ fun v hv => ?_).trans (PMF.bind_const _ _)
      rcases List.length_eq_one_iff.mp (BitString.length_of_mem_support_uniformList hv) with
        ⟨b, rfl⟩
      simp [truncPRG, zeroHeadStretch]
    have hideal : ProbComp.eval (prgIdealGame id zeroHeadDist 1) = PMF.uniformOfFintype Bool := by
      rw [eval_prgIdealGame, id_eq]
      exact distinguishingGame_uniformList_succ_zeroHeadDist 1 0
    rw [hreal, hideal, advantage_pure_true_uniformBool]
  refine ⟨h0, h1, Game.IndistinguishableWithin.not_of_lt 1 ()
    (truncPrefixDistinguisher zeroHeadDist) trivial ?_⟩
  rw [h1]
  norm_num

example :
    Game.advantage
        (distinguishingGame (generatorEnsemble constFalseLen 1) (padDistinguisher zeroHeadDist 0 1))
        (distinguishingGame (BitString.uniformList 1) (padDistinguisher zeroHeadDist 0 1)) =
        1 / 2 := by
  rw [← advantage_hardCoreIdeal_padded_eq constFalseLen zeroHeadDist 2]
  have hreal :
      distinguishingGame (hardCoreIdeal (GoldreichLevin.paddedFunction constFalseLen) 2)
        (zeroHeadDist 2) = PMF.pure true := by
    rw [distinguishingGame_eq_bind]
    dsimp only [hardCoreIdeal]
    simp_rw [PMF.monad_bind_eq_bind]
    rw [PMF.bind_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_).trans (PMF.bind_const _ _)
    have hlen := BitString.length_of_mem_support_uniformList hseed
    simp only [PMF.bind_map, Function.comp_def, zeroHeadDist, ProbComp.eval_pure]
    refine (PMF.bind_congr_on_support _ _ _ fun bit _ => ?_).trans (PMF.bind_const _ _)
    simp [GoldreichLevin.paddedFunction, constFalseLen, hlen, List.replicate_succ]
  have hideal :
      distinguishingGame (BitString.uniformList 3) (zeroHeadDist 2) =
        PMF.uniformOfFintype Bool :=
    distinguishingGame_uniformList_succ_zeroHeadDist 2 2
  rw [hreal, hideal, advantage_pure_true_uniformBool]

example :
    (1 / 2 : ℝ≥0) ≤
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
  have hval0 : (1 : ℝ≥0) - (2 : ℝ≥0) ^ 0 / (2 : ℝ≥0) ^ (0 + 1) = 1 / 2 := by
    rw [show (2 : ℝ≥0) ^ 0 / (2 : ℝ≥0) ^ (0 + 1) = 1 / 2 by norm_num]
    exact (eq_tsub_of_add_eq (add_halves (1 : ℝ≥0))).symm
  have hval2 : (1 : ℝ≥0) - (2 : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ (2 + 1) = 1 / 2 := by
    rw [show (2 : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ (2 + 1) = 1 / 2 by norm_num]
    exact (eq_tsub_of_add_eq (add_halves (1 : ℝ≥0))).symm
  rw [hval0] at h0
  rw [hval2] at h2
  refine ⟨h0, h2,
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
