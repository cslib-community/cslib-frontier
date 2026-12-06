/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.SecretSharing.PVSS.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.TompaWoll.Concrete
import Mathlib.NumberTheory.LucasLehmer

/-!
# Tests of concrete cheating detection and of the PVSS distribution check

The tests are proved over `ZMod p` for a prime `p > 5`, with five parties, threshold `2` and party
`i` at the point `i + 1` (`params`), and are then read at `p = 7` and at the Mersenne prime
`p = 2 ^ 127 - 1`. Every parameter is instantiated and no security hypothesis is assumed: the
field, its primality (by `decide` for `7`, by the Lucas–Lehmer test for `2 ^ 127 - 1`), the
parties, the threshold, the evaluation points with their injectivity, the coalitions, and for PVSS
the group, the generators, the public keys and the challenge space.

1. Algebraic-MAC Shamir sharing with `m` keys, reconstructing coalition `{0, 1, 2}`. Two cheaters
   win with probability at most `1 / p ^ m` (`forge_bound`). One cheater attains it, so no smaller
   error holds, and for `m = 0` no error below `1` holds (`forge_tight`). If all three
   reconstructing parties cheat, no error below `1` holds either (`forge_authorized_refuted`).
2. PVSS distribution check in the additive group of `ZMod p` with both generators and all public
   keys `1`, challenges in `ZMod p`, checked by `{0, 1, 2}`. Every dealer wins with probability at
   most `1 / p` (`deal_sound`), and for the dealing with zero commitments and encrypted shares `1`
   the guessing dealer attains it (`deal_tight`).
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteTompaWollPVSS

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal

/-! ### Parameters -/

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `2 ^ 127 - 1` is prime, by the Lucas–Lehmer test. -/
local instance : Fact (Nat.Prime (2 ^ 127 - 1)) :=
  ⟨lucas_lehmer_sufficiency 127 (by norm_num) (by norm_num)⟩

/-- Threshold `2` among five parties over `ZMod p` for a prime `p > 5`, with party `i` at the
point `i + 1`. -/
def params (p : ℕ) [Fact p.Prime] (hp : 5 < p) : Shamir.Params (ZMod p) (Fin 5) where
  threshold := 2
  threshold_lt_card := by simp
  point i := ((i.val + 1 : ℕ) : ZMod p)
  point_injective i j h := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h
    exact Fin.ext (by omega)
  point_nonzero i := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- The coalition `{0, 1, 2}` is authorized under `params`. -/
theorem authorized_three (p : ℕ) [Fact p.Prime] (hp : 5 < p) :
    Shamir.authorized (params p hp) {0, 1, 2} :=
  show 2 + 1 ≤ ({0, 1, 2} : Finset (Fin 5)).card by decide

/-- The forgery game under `params` with `m` keys, cheaters `T` and reconstructing coalition
`{0, 1, 2}`, for the secret `0`. -/
noncomputable abbrev forgeFamily (p : ℕ) [Fact p.Prime] (hp : 5 < p) (m : ℕ)
    (T : Finset (Fin 5))
    (A : ℕ → (T → AuthShare (ZMod p) m) → ProbComp (T → AuthShare (ZMod p) m)) (κ : ℕ) : Game :=
  forgeGame (params p hp) m T {0, 1, 2} 0 (A κ)

/-- The PVSS setup under `params` in the additive group of `ZMod p`, with both generators `1`. -/
def setup (p : ℕ) [Fact p.Prime] (hp : 5 < p) : PVSS.Setup p (Fin 5) (ZMod p) where
  shamir := params p hp
  g := 1
  h := 1

/-- The PVSS soundness game under `setup` with all public keys `1`, challenges in `ZMod p` and
the checking coalition `{0, 1, 2}`. -/
noncomputable abbrev dealFamily (p : ℕ) [Fact p.Prime] (hp : 5 < p)
    (A : ℕ → ProbComp (PVSS.DealProof (setup p hp) (ZMod p))) (κ : ℕ) : Game :=
  PVSS.dealSoundnessGame (Function.Embedding.refl (ZMod p)) (fun _ => 1) {0, 1, 2} (A κ)

/-- The dealing with zero commitments and every encrypted share `1`. -/
def badDealing (p : ℕ) [Fact p.Prime] (hp : 5 < p) : PVSS.Dealing (setup p hp) where
  commit := 0
  encShare _ := 1

/-- `badDealing` is not valid on `{0, 1, 2}`: zero commitments force the zero polynomial, whose
encrypted shares are `0`. -/
theorem badDealing_not_validOn (p : ℕ) [Fact p.Prime] (hp : 5 < p) :
    ¬ (badDealing p hp).ValidOn (fun _ => 1) {0, 1, 2} := by
  rintro ⟨a, ha, henc⟩
  have ha0 : a = 0 := funext fun j => by simpa [badDealing, setup] using (ha j).symm
  simpa [badDealing, ha0, PVSS.evalPoly] using henc 0 (by simp)

/-! ### Algebraic-MAC Shamir sharing -/

/-- Two cheaters: every forger wins with probability at most `1 / p ^ m`. -/
theorem forge_bound (p : ℕ) [Fact p.Prime] (hp : 5 < p) (m : ℕ) :
    Game.SuccWithin (forgeFamily p hp m {0, 1}) (fun _ (_ : Unit) _ => True)
      (fun _ _ => ((p : ℝ≥0) ^ m)⁻¹) :=
  (forgeGame_succWithin (F := fun _ => ZMod p) (Party := fun _ => Fin 5) (fun _ => params p hp)
    (fun _ => m) (fun _ => {0, 1}) (fun _ => {0, 1, 2})
    (fun _ => show ({0, 1} : Finset (Fin 5)).card ≤ 2 by decide) (fun _ => authorized_three p hp)
    (fun _ => 0) _).mono fun _ _ => by simp [ZMod.card]

/-- One cheater: no error below `1 / p ^ m` holds. For `m = 0` this is every error below `1`. -/
theorem forge_tight (p : ℕ) [Fact p.Prime] (hp : 5 < p) (m : ℕ) {ε : ℝ≥0}
    (hε : ε < ((p : ℝ≥0) ^ m)⁻¹) :
    ¬ Game.SuccWithin (forgeFamily p hp m {0}) (fun _ (_ : Unit) _ => True) (fun _ _ => ε) :=
  fun H => by
    have hadv := succProbability_forgeGame_tompaWollForger (params p hp) m
      (show 1 ≤ 2 by decide) (authorized_three p hp) ⟨0, by simp⟩ 0 1 one_ne_zero
      (fun _ => 0) (fun _ => 0)
    rw [ZMod.card] at hadv
    exact not_le.mpr hε (hadv.ge.trans (H 0 () (fun _ => tompaWollForger (params p hp) {0, 1, 2}
      ⟨0, by simp⟩ 1 (fun _ => 0) (fun _ => 0)) trivial))

/-- Three cheaters who reconstruct alone: no error below `1` holds. -/
theorem forge_authorized_refuted (p : ℕ) [Fact p.Prime] (hp : 5 < p) (m : ℕ) {ε : ℝ≥0}
    (hε : ε < 1) :
    ¬ Game.SuccWithin (forgeFamily p hp m {0, 1, 2}) (fun _ (_ : Unit) _ => True)
      (fun _ _ => ε) := fun H =>
  not_le.mpr hε ((succProbability_forgeGame_reshareForger (params p hp) m
    (authorized_three p hp) 0).ge.trans (H 0 () (fun _ => reshareForger (params p hp) m _)
      trivial))

/-! ### PVSS distribution check -/

/-- Every dealer wins with probability at most `1 / p`. -/
theorem deal_sound (p : ℕ) [Fact p.Prime] (hp : 5 < p) :
    Game.SuccWithin (dealFamily p hp) (fun _ (_ : Unit) _ => True) (fun _ _ => (p : ℝ≥0)⁻¹) :=
  (PVSS.dealSoundnessGame_succWithin (q := fun _ => p) (Party := fun _ => Fin 5)
    (G := fun _ => ZMod p) (C := fun _ => ZMod p)
    (fun _ => Function.Embedding.refl (ZMod p)) (fun _ => setup p hp)
    (fun _ => one_ne_zero) (fun _ _ => 1) (fun _ => {0, 1, 2}) (fun _ => authorized_three p hp)
    _).mono fun _ _ => by simp [ZMod.card]

/-- No error below `1 / p` holds: the dealer that publishes `badDealing` and guesses the challenge
`0` wins with probability `1 / p`. -/
theorem deal_tight (p : ℕ) [Fact p.Prime] (hp : 5 < p) {ε : ℝ≥0} (hε : ε < (p : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (dealFamily p hp) (fun _ (_ : Unit) _ => True) (fun _ _ => ε) :=
  fun H => by
    have hadv := PVSS.succProbability_dealSoundnessGame_guessingDealer
      (Function.Embedding.refl (ZMod p)) (setup := setup p hp) (fun _ => 1)
      (authorized_three p hp) (badDealing p hp) (badDealing_not_validOn p hp) 0
    rw [ZMod.card] at hadv
    exact not_le.mpr hε (hadv.ge.trans (H 0 () (fun _ => pure (PVSS.guessingDealer
      (Function.Embedding.refl (ZMod p)) (badDealing p hp) 0)) trivial))

/-! ### The instances `p = 7` and `p = 2 ^ 127 - 1` -/

example :
    Game.SuccWithin (forgeFamily 7 (by decide) 2 {0, 1}) (fun _ (_ : Unit) _ => True)
      (fun _ _ => (49 : ℝ≥0)⁻¹) := by
  simpa using (forge_bound 7 (by decide) 2).mono fun _ _ => le_of_eq (by norm_num)

example :
    ¬ Game.SuccWithin (forgeFamily 7 (by decide) 2 {0}) (fun _ (_ : Unit) _ => True)
      (fun _ _ => (50 : ℝ≥0)⁻¹) :=
  forge_tight 7 _ 2 (by norm_num)

example :
    ¬ Game.SuccWithin (forgeFamily 7 (by decide) 0 {0}) (fun _ (_ : Unit) _ => True)
      (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  forge_tight 7 _ 0 (by norm_num)

example :
    ¬ Game.SuccWithin (forgeFamily 7 (by decide) 2 {0, 1, 2}) (fun _ (_ : Unit) _ => True)
      (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  forge_authorized_refuted 7 _ 2 (by norm_num)

example :
    Game.SuccWithin (dealFamily 7 (by decide)) (fun _ (_ : Unit) _ => True)
      (fun _ _ => (7 : ℝ≥0)⁻¹) := by
  simpa using deal_sound 7 (by decide)

example :
    ¬ Game.SuccWithin (dealFamily 7 (by decide)) (fun _ (_ : Unit) _ => True)
      (fun _ _ => (8 : ℝ≥0)⁻¹) :=
  deal_tight 7 _ (by norm_num)

example :
    Game.SuccWithin (forgeFamily (2 ^ 127 - 1) (by norm_num) 2 {0, 1})
      (fun _ (_ : Unit) _ => True) (fun _ _ => (((2 ^ 127 - 1 : ℕ) : ℝ≥0) ^ 2)⁻¹) :=
  forge_bound _ _ 2

example :
    ¬ Game.SuccWithin (forgeFamily (2 ^ 127 - 1) (by norm_num) 2 {0})
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  forge_tight _ _ 2 (by norm_num)

example :
    ¬ Game.SuccWithin (forgeFamily (2 ^ 127 - 1) (by norm_num) 2 {0, 1, 2})
      (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  forge_authorized_refuted _ _ 2 (by norm_num)

example :
    Game.SuccWithin (dealFamily (2 ^ 127 - 1) (by norm_num)) (fun _ (_ : Unit) _ => True)
      (fun _ _ => ((2 ^ 127 - 1 : ℕ) : ℝ≥0)⁻¹) :=
  deal_sound _ _

example :
    ¬ Game.SuccWithin (dealFamily (2 ^ 127 - 1) (by norm_num)) (fun _ (_ : Unit) _ => True)
      (fun _ _ => 0) :=
  deal_tight _ _ (by norm_num)

/-- Boundary witness: `PVSS.succProbability_dealSoundnessGame_guessingDealer` holds at
`setup.g = 0` as well (unlike `dealSoundnessGame_succWithin`). -/
example :
    let setup₀ : PVSS.Setup 7 (Fin 5) (ZMod 7) := { setup 7 (by decide) with g := 0 }
    let d₀ : PVSS.Dealing setup₀ := ⟨fun _ => 1, fun _ => 0⟩
    Game.succProbability (PVSS.dealSoundnessGame (Function.Embedding.refl (ZMod 7))
      (fun _ => 1) {0, 1, 2} (pure (PVSS.guessingDealer (Function.Embedding.refl (ZMod 7))
        d₀ 0))) = (7 : ℝ≥0)⁻¹ := by
  dsimp only
  have hd : ¬ (⟨fun _ => 1, fun _ => 0⟩ :
      PVSS.Dealing { setup 7 (by decide) with g := 0 }).ValidOn (fun _ => 1) {0, 1, 2} := by
    rintro ⟨a, ha, -⟩
    simpa using ha 0
  simpa [ZMod.card] using PVSS.succProbability_dealSoundnessGame_guessingDealer
    (Function.Embedding.refl (ZMod 7)) (fun _ => 1) (authorized_three 7 (by decide))
    ⟨fun _ => 1, fun _ => 0⟩ hd 0

end CslibFrontierTests.Crypto.ConcreteTompaWollPVSS
