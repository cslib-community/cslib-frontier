/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Computational.HigherResiduosity
import CslibFrontier.Crypto.Computational.NaccacheStern.Security
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.PPT

/-!
# Tests for Naccache–Stern IND-CPA security and HigherResiduosityHard nonvacuity

Exercises the concrete `KeyDesc` wrapper (`p = 7, q = 11, s = [3, 5], g = 2`), word-level
encryption/decryption correctness (`decryptDesc_encrypt`), and proves nonvacuity of
`HigherResiduosityHard` for every fixed descriptor with `1 < d.sigma` via
`HigherResiduosityHard.modulusFactoringHard`.
-/

namespace CslibFrontierTests.Crypto.NaccacheSternSecurity

open Cslib Cslib.Crypto Cslib.Crypto.NaccacheStern Cslib.Probability Turing.MultiTapeTM

private theorem coprime_2_77 : Nat.Coprime 2 (7 * 11) := by decide

private theorem validKey_77 :
    ValidKey 7 11 [3, 5].length (listFactors [3, 5]) (ZMod.unitOfCoprime 2 coprime_2_77) := by
  decide

/-- Concrete Naccache–Stern key descriptor with `N = 77`, `σ = 15`, `g = 2`. -/
def desc77 : KeyDesc :=
  ⟨((7, 11), ([3, 5], 2)), ⟨by decide, coprime_2_77, validKey_77⟩⟩

theorem desc77_modulus : desc77.modulus = 77 := rfl

theorem desc77_sigma : desc77.sigma = 15 := by decide

/-- Word-level correctness witness on `desc77` (`m = 11 < 15`). -/
theorem decryptDesc_encrypt_desc77 {n : ℕ} {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (encrypt n (encPK (desc77.modulus, desc77.sigma, desc77.gVal)) 11)).support) :
    decryptDesc desc77 ct = some 11 :=
  decryptDesc_encrypt (d := desc77) (n := n) (m := 11) (by decide) hct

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
    have hk := d.property.validKey
    simp [modulusFactoringGame, Game.succProbability, hk.p_prime.one_lt, hk.q_prime.one_lt]
  simp only [hsucc] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- Concrete nonvacuity instance on `desc77`. -/
theorem not_higherResiduosityHard_desc77 : ¬ HigherResiduosityHard (fun _ => PMF.pure desc77) :=
  not_higherResiduosityHard_const desc77 (by decide)

/-- Uniform strict PPT check for `keyGen` instantiated on constant `desc77` generator. -/
theorem isPPTOn_keyGen_desc77 :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen fun _ => pure desc77) :=
  isPPTOn_keyGen (ComputableInPolyTime.const desc77).isPPTOn

/-- Uniform strict PPT check for `encrypt`. -/
theorem isPPTOn_encrypt_check :
    IsPPTOn (encProd encUnary (encProd encBits encNat)) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m) :=
  isPPTOn_encrypt

end CslibFrontierTests.Crypto.NaccacheSternSecurity
