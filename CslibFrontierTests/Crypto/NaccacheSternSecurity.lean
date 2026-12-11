/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.HigherResiduosity
import CslibFrontier.Crypto.Computational.NaccacheStern
import CslibFrontier.Crypto.Computational.NaccacheStern.Security
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Tactic.NormNum.Prime

set_option linter.privateModule false

/-!
# Concrete and Non-Vacuity Tests for Naccache–Stern and `HigherResiduosityHard`

Consolidates executable CRT decryption, homomorphic wraparound, negative key boundaries, and
`HigherResiduosityHard` non-vacuity (`not_higherResiduosityHard_const`) for `NaccacheStern` and
`HigherResiduosity`.
-/

namespace CslibFrontierTests.Crypto.NaccacheSternSecurity

open Cslib Cslib.Crypto Cslib.Crypto.NaccacheStern Turing.MultiTapeTM

/-! ### 1. Executable 2-prime (`N = 77`) and 3-prime (`N = 713`) checks and negative boundaries -/

example :
    let g : (ZMod (7 * 11))ˣ := ZMod.unitOfCoprime 2 (by decide)
    let r₁ : (ZMod (7 * 11))ˣ := ZMod.unitOfCoprime 3 (by decide)
    let r₂ : (ZMod (7 * 11))ˣ := ZMod.unitOfCoprime 5 (by decide)
    ValidKey 7 11 2 ![3, 5] g ∧
    msgModulus ![3, 5] = 15 ∧
    (∀ m : Fin 15, dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g m.val r₁) = some m.val) ∧
    dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g 11 r₁ * enc 7 11 ![3, 5] g 9 r₂) = some 5 ∧
    dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g 11 r₁ ^ 4) = some 14 ∧
    (enc 7 11 ![3, 5] g 0 r₁) ^ 4 = 1 ∧
    (enc 7 11 ![3, 5] g 7 r₁) ^ 4 ≠ 1 ∧
    (enc 7 11 ![3, 5] g 11 r₁ * enc 7 11 ![3, 5] g 4 r₂) ^ 4 = 1 := by
  decide +kernel

example :
    let g : (ZMod (23 * 31))ˣ := ZMod.unitOfCoprime 3 (by decide)
    let r₁ : (ZMod (23 * 31))ˣ := ZMod.unitOfCoprime 5 (by decide)
    let r₂ : (ZMod (23 * 31))ˣ := ZMod.unitOfCoprime 7 (by decide)
    ValidKey 23 31 3 ![3, 5, 11] g ∧
    msgModulus ![3, 5, 11] = 165 ∧
    dec 23 31 ![3, 5, 11] g (enc 23 31 ![3, 5, 11] g 101 r₁) = some 101 ∧
    dec 23 31 ![3, 5, 11] g (enc 23 31 ![3, 5, 11] g 100 r₁ * enc 23 31 ![3, 5, 11] g 82 r₂) =
      some 17 ∧
    dec 23 31 ![3, 5, 11] g (enc 23 31 ![3, 5, 11] g 50 r₁ ^ 4) = some 35 := by
  decide +kernel

example :
    let g : (ZMod (7 * 11))ˣ := ZMod.unitOfCoprime 2 (by decide)
    let gBad : (ZMod (7 * 11))ˣ := g ^ 3
    let r : (ZMod (7 * 11))ˣ := ZMod.unitOfCoprime 3 (by decide)
    dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g 15 r) = some 0 ∧
    dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g 19 r) = some 4 ∧
    ¬ ValidKey 7 11 2 ![3, 5] gBad ∧
    dec 7 11 ![3, 5] gBad (enc 7 11 ![3, 5] gBad 5 r) = some 0 ∧
    (∀ u : (ZMod (7 * 13))ˣ, ¬ ValidKey 7 13 1 ![3] u) ∧
    ¬ ValidKey 7 11 2 ![3, 3] g ∧
    dec 7 11 ![3, 3] g (enc 7 11 ![3, 3] g 1 r) = none := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_,
    by decide +kernel, by decide +kernel⟩
  intro u
  exact not_validKey_of_dvd_both (p := 7) (q := 13) (k := 1) (s := ![3]) (g := u) 0
    (by decide) (by decide)

/-! ### 2. `HigherResiduosityHard` non-vacuity (`desc77`) -/

private theorem coprime_2_77 : Nat.Coprime 2 (7 * 11) := by decide

private theorem validKey_77 :
    ValidKey 7 11 [3, 5].length (listFactors [3, 5]) (ZMod.unitOfCoprime 2 coprime_2_77) := by
  decide

private def desc77 : KeyDesc where
  p := 7
  q := 11
  s := [3, 5]
  gVal := 2
  g_lt := by decide
  g_coprime := coprime_2_77
  validKey := validKey_77

/-- Non-vacuity of `HigherResiduosityHard`: any fixed key descriptor with `1 < d.sigma` fails
`HigherResiduosityHard`. -/
private theorem not_higherResiduosityHard_const (d : KeyDesc) (hσ : 1 < d.sigma) :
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

example : ¬ HigherResiduosityHard (fun _ => PMF.pure desc77) :=
  not_higherResiduosityHard_const desc77 (by decide)

/-! ### 3. Word-level admissibility boundary and `decryptDesc_encrypt` non-vacuity (`desc77`) -/

example :
    validMessages 0 (encPK (desc77.modulus, desc77.sigma, desc77.gVal)) 0 14 = true ∧
    validMessages 0 (encPK (desc77.modulus, desc77.sigma, desc77.gVal)) 15 0 = false := by
  simp only [validMessages, pkSigma_encPK]
  decide

example (ct : List Bool)
    (hct : ct ∈ (ProbComp.eval
      (encrypt 0 (encPK (desc77.modulus, desc77.sigma, desc77.gVal)) 11)).support) :
    decryptDesc desc77 ct = some 11 :=
  decryptDesc_encrypt (d := desc77) (by decide) hct

end CslibFrontierTests.Crypto.NaccacheSternSecurity
