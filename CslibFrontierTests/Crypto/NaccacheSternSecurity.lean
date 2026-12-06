/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Computational.HigherResiduosity
import CslibFrontier.Crypto.Negligible.Basic

/-!
# Tests for `HigherResiduosityHard` nonvacuity and concrete `KeyDesc` witness

Provides the concrete `KeyDesc` witness `desc77` (`p = 7, q = 11, s = [3, 5], g = 2`) and proves
nonvacuity of `HigherResiduosityHard` for every fixed descriptor with `1 < d.sigma` via
`HigherResiduosityHard.modulusFactoringHard`.
-/

namespace CslibFrontierTests.Crypto.NaccacheSternSecurity

open Cslib Cslib.Crypto Cslib.Crypto.NaccacheStern Turing.MultiTapeTM

private theorem coprime_2_77 : Nat.Coprime 2 (7 * 11) := by decide

private theorem validKey_77 :
    ValidKey 7 11 [3, 5].length (listFactors [3, 5]) (ZMod.unitOfCoprime 2 coprime_2_77) := by
  decide

/-- Concrete Naccache–Stern key descriptor with `N = 77`, `σ = 15`, `g = 2`. -/
def desc77 : KeyDesc where
  p := 7
  q := 11
  s := [3, 5]
  gVal := 2
  g_lt := by decide
  g_coprime := coprime_2_77
  validKey := validKey_77

/-- **Nonvacuity of `HigherResiduosityHard`**: for every fixed key descriptor `d` with nontrivial
message modulus `1 < d.sigma`, the constant setup `fun _ => PMF.pure d` fails
`HigherResiduosityHard`, since it implies `ModulusFactoringHard` on `d.modulus`. -/
theorem not_higherResiduosityHard_const (d : KeyDesc) (hσ : 1 < d.sigma) :
    ¬ HigherResiduosityHard (fun _ => PMF.pure d) := by
  intro hhr
  have hfac : ModulusFactoringHard (fun _ => PMF.pure d.modulus) := by
    refine (hhr.modulusFactoringHard ?_).congr fun n => by simp
    exact Filter.Eventually.of_forall fun _ d' hd' => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd'
      subst hd'
      exact hσ
  have hneg := hfac (fun _ _ => pure (d.p, d.q)) (ComputableInPolyTime.const _).isPPTOn
  have hsucc : ∀ n, Game.succProbability
      (modulusFactoringGame (fun _ => PMF.pure d.modulus) (fun _ _ => pure (d.p, d.q)) n) =
      1 := fun n => by
    have hk := d.validKey
    simp [modulusFactoringGame, Game.succProbability, hk.p_prime.one_lt, hk.q_prime.one_lt]
  simp only [hsucc] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- Concrete nonvacuity instance on `desc77`. -/
theorem not_higherResiduosityHard_desc77 : ¬ HigherResiduosityHard (fun _ => PMF.pure desc77) :=
  not_higherResiduosityHard_const desc77 (by decide)

end CslibFrontierTests.Crypto.NaccacheSternSecurity
