/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SecretSharing.AsmuthBloomConcrete
import CslibFrontierTests.Crypto.AsmuthBloom

/-!
# Checked concrete security bounds and threshold refutations for Asmuth–Bloom sharing

Exercises the concrete `Game.IndistinguishableWithin`, `Game.SuccWithin`, and advantage-`1`
theorems in `CslibFrontier.Crypto.Protocols.SecretSharing.AsmuthBloomConcrete` against the shared
checked `(2, 3)` and `(3, 4)` instances `ab23`, `ab34`, and `mignotte23` imported from
`CslibFrontierTests.Crypto.AsmuthBloom`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteAsmuthBloom

open Cslib Cslib.Probability Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing
open CslibFrontierTests.Crypto.AsmuthBloom
open scoped NNReal

private lemma ab23_liftBound_eq : ab23.liftBound = 11 := by
  decide

/-- Degenerate `∅` (`1 ∣ 11`) and exact-divisibility `{2}` (`11 ∣ 11`) zero-error privacy on
`ab23`. -/
private theorem ab23_zero_privacy (s₀ s₁ : ℕ → ZMod ab23.secretMod) :
    Game.IndistinguishableWithin
        (asmuthBloomShareGame (fun _ => ab23) (fun _ => ∅) s₀)
        (asmuthBloomShareGame (fun _ => ab23) (fun _ => ∅) s₁)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (asmuthBloomShareGame (fun _ => ab23) (fun _ => {2}) s₀)
        (asmuthBloomShareGame (fun _ => ab23) (fun _ => {2}) s₁)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  refine ⟨asmuthBloom_indistinguishableWithin_of_dvd (fun _ => ab23) (fun _ => ∅)
      (fun _ => by simp) s₀ s₁ _, ?_⟩
  refine asmuthBloom_indistinguishableWithin_of_dvd (fun _ => ab23) (fun _ => {2})
    (fun _ => ?_) s₀ s₁ _
  have hm : ∏ i ∈ ({2} : Finset (Fin 3)), ab23.modulus i = 11 := by decide
  rw [hm, ab23_liftBound_eq]

/-- On `{0}` of `ab23` (`A = 11, m_0 = 5`), the exact remainder privacy bound is `1 / 11` and the
general secret-prediction bound gives `1 / 3 + 1 / 11 = 14 / 33` (tighter than `26 / 33`). -/
private theorem ab23_party0_remainder_and_predict (s₀ s₁ : ℕ → ZMod ab23.secretMod) :
    Game.IndistinguishableWithin
        (asmuthBloomShareGame (fun _ => ab23) (fun _ => {0}) s₀)
        (asmuthBloomShareGame (fun _ => ab23) (fun _ => {0}) s₁)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 11 : ℝ≥0)) ∧
      Game.SuccWithin (asmuthBloomPredictGame (fun _ => ab23) (fun _ => {0}))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (14 / 33 : ℝ≥0)) ∧
      Game.SuccWithin (asmuthBloomPredictGame (fun _ => ab23) (fun _ => {0}))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (26 / 33 : ℝ≥0)) := by
  have hm : ∏ i ∈ ({0} : Finset (Fin 3)), ab23.modulus i = 5 := by decide
  refine ⟨?_, ?_, ?_⟩
  · refine (asmuthBloom_indistinguishableWithin_min (fun _ => ab23) (fun _ => {0}) s₀ s₁
      _).mono fun _ _ => ?_
    dsimp only
    rw [hm, ab23_liftBound_eq]
    norm_num
  · refine (asmuthBloom_succWithin_predict_min (fun _ => ab23) (fun _ => {0}) _).mono
      fun _ _ => ?_
    dsimp only
    have hp : ab23.secretMod = 3 := rfl
    rw [hm, ab23_liftBound_eq, hp]
    norm_num
  · refine (asmuthBloom_succWithin_predict (fun _ => ab23) (fun _ => {0}) (fun _ => by decide)
      _).mono fun _ _ => ?_
    have hp : ab23.secretMod = 3 := rfl
    have htop : ab23.topProd = 11 := by decide
    rw [ab23_liftBound_eq, hp, htop]
    norm_num

/-- On `{2, 3}` of `ab34` (`A = 810, M_U = 323`), compares the remainder bounds `159 / 810` and
`143 / 270` (`1 / 3 + 159 / 810`) against the `< threshold` corollaries `161 / 810` and
`431 / 810`. -/
private theorem ab34_pair23_bounds_evaluated (s₀ s₁ : ℕ → ZMod ab34.secretMod) :
    Game.IndistinguishableWithin
        (asmuthBloomShareGame (fun _ => ab34) (fun _ => {2, 3}) s₀)
        (asmuthBloomShareGame (fun _ => ab34) (fun _ => {2, 3}) s₁)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (159 / 810 : ℝ≥0)) ∧
      Game.IndistinguishableWithin
        (asmuthBloomShareGame (fun _ => ab34) (fun _ => {2, 3}) s₀)
        (asmuthBloomShareGame (fun _ => ab34) (fun _ => {2, 3}) s₁)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (161 / 810 : ℝ≥0)) ∧
      Game.SuccWithin (asmuthBloomPredictGame (fun _ => ab34) (fun _ => {2, 3}))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (143 / 270 : ℝ≥0)) ∧
      Game.SuccWithin (asmuthBloomPredictGame (fun _ => ab34) (fun _ => {2, 3}))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (431 / 810 : ℝ≥0)) := by
  have hm : ∏ i ∈ ({2, 3} : Finset (Fin 4)), ab34.modulus i = 323 := by decide
  have hA : ab34.liftBound = 810 := by decide
  have htop : ab34.topProd = 323 := by decide
  have hp : ab34.secretMod = 3 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (asmuthBloom_indistinguishableWithin_min (fun _ => ab34) (fun _ => {2, 3}) s₀ s₁
      _).mono fun _ _ => ?_
    dsimp only
    rw [hm, hA]
    norm_num
  · refine (asmuthBloom_indistinguishableWithin_of_lt (fun _ => ab34) (fun _ => {2, 3})
      (fun _ => by decide) s₀ s₁ _).mono fun _ _ => ?_
    rw [htop, hA]
    norm_num
  · refine (asmuthBloom_succWithin_predict_min (fun _ => ab34) (fun _ => {2, 3}) _).mono
      fun _ _ => ?_
    dsimp only
    rw [hm, hA, hp]
    norm_num
  · refine (asmuthBloom_succWithin_predict (fun _ => ab34) (fun _ => {2, 3})
      (fun _ => by decide) _).mono fun _ _ => ?_
    rw [htop, hA, hp]
    norm_num

/-- Authorized pair `{0, 1}` in `ab23` separates `0` from `2` with advantage `1`, refuting any
`< 1` bound via `Game.IndistinguishableWithin.not_of_lt`. -/
private theorem ab23_pair_threshold_break :
    Game.advantage
      (asmuthBloomShareGame (fun _ => ab23) (fun _ => {0, 1}) (fun _ => (0 : ZMod ab23.secretMod))
        (asmuthBloomReconstructTest (fun _ => ab23) (fun _ => {0, 1}) fun _ => 0) 0)
      (asmuthBloomShareGame (fun _ => ab23) (fun _ => {0, 1}) (fun _ => (2 : ZMod ab23.secretMod))
        (asmuthBloomReconstructTest (fun _ => ab23) (fun _ => {0, 1}) fun _ => 0) 0) = 1 ∧
      ¬ Game.IndistinguishableWithin
        (asmuthBloomShareGame (fun _ => ab23) (fun _ => {0, 1}) fun _ => (0 : ZMod ab23.secretMod))
        (asmuthBloomShareGame (fun _ => ab23) (fun _ => {0, 1}) fun _ => (2 : ZMod ab23.secretMod))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hadv := advantage_asmuthBloomShareGame_reconstructTest (fun _ => ab23) (fun _ => {0, 1})
    (fun _ => 0) (fun _ => 2) 0 (by decide) (by decide)
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 ()
    (asmuthBloomReconstructTest (fun _ => ab23) (fun _ => {0, 1}) fun _ => 0) trivial ?_⟩
  rw [hadv]
  norm_num

/-- Single-share leakage witness in `mignotte23` (`topProd = 11`, `botProd = 35`): existence of
distinct valid secrets and advantage-`1` break between `12` and `13` at party `0`. -/
private theorem mignotte23_consecutive_single_share_break :
    (∃ s₀ s₁ : ℕ, mignotte23.topProd < s₀ ∧ s₀ < mignotte23.botProd ∧
        mignotte23.topProd < s₁ ∧ s₁ < mignotte23.botProd ∧
        s₀ ≠ s₁ ∧ mignotteShare mignotte23 s₁ 0 ≠ mignotteShare mignotte23 s₀ 0) ∧
      ((mignotte23.topProd < 12 ∧ 12 < mignotte23.botProd) ∧
        (mignotte23.topProd < 13 ∧ 13 < mignotte23.botProd) ∧
        Game.advantage
          (mignotteSingleShareGame (fun _ => mignotte23) (fun _ => 0) (fun _ => 12)
            (mignotteSingleShareTest (fun _ => mignotte23) (fun _ => 0) fun _ => 12) 0)
          (mignotteSingleShareGame (fun _ => mignotte23) (fun _ => 0) (fun _ => 13)
            (mignotteSingleShareTest (fun _ => mignotte23) (fun _ => 0) fun _ => 12) 0) = 1 ∧
        ¬ Game.IndistinguishableWithin
          (mignotteSingleShareGame (fun _ => mignotte23) (fun _ => 0) fun _ => 12)
          (mignotteSingleShareGame (fun _ => mignotte23) (fun _ => 0) fun _ => 13)
          (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (3 / 4 : ℝ≥0))) := by
  have hconsec := advantage_mignotteSingleShareGame_consecutive (fun _ => mignotte23)
    (fun _ => 0) 0 (by decide) (by decide)
  have htop : mignotte23.topProd = 11 := by decide
  rw [htop] at hconsec
  refine ⟨exists_mignotte_valid_secrets_singleShare_ne mignotte23 0 (by decide) (by decide),
    hconsec.1, hconsec.2.1, hconsec.2.2,
    Game.IndistinguishableWithin.not_of_lt 0 ()
      (mignotteSingleShareTest (fun _ => mignotte23) (fun _ => 0) fun _ => 12) trivial ?_⟩
  rw [hconsec.2.2]
  norm_num

end CslibFrontierTests.Crypto.ConcreteAsmuthBloom
