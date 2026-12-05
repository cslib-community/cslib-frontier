/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.FlatSecurity

/-!
# Concrete security reduction bounds for leveled FHE from base key-generation schemes

This module lifts the concrete leveled-FHE hybrid reduction inequalities from
`CslibFrontier/Crypto/Computational/Homomorphic/Leveled/FlatSecurity.lean` and
`CslibFrontier/Crypto/Computational/Homomorphic/Leveled/Security.lean` into
`Game.IndistinguishableWithin` (`CslibFrontier/Crypto/Game/Concrete.lean`):

* **`flatLeveledFHE_indistinguishableWithin_of_reduction_le`**: conditional concrete reduction step
  helper (explicitly scoped per `#5285` / `#11120`) lifting
  `advantage_scheme_le_flatLeveledAdversary` into `Game.IndistinguishableWithin` for
  `Leveled.scheme D budget`, with concrete loss factor `(8 / 7) * (2 * (2 * budget n * capacity n)
  + 1)` when `attempts n ≥ 3`.
* **`leveledFHE_mul_indistinguishableWithin_of_reduction_le`**: conditional concrete reduction step
  helper lifting `advantage_scheme_le_mul_leveledAdversary` with factor
  `16 * (2 * budget n + 1) * (capacity n + 1)`.

Uniform strict PPT leveled security remains in `Leveled.indCPA_scheme`
(`CslibFrontier/Crypto/Computational/Homomorphic/Leveled/Security.lean`).
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Conditional concrete leveled-FHE reduction step helpers -/

section ConcreteReductionSteps

/-- Conditional concrete reduction step helper (explicitly documenting `#5285` / `#11120`
finite-transfer scope): lifts `advantage_scheme_le_flatLeveledAdversary` into
`Game.IndistinguishableWithin` for `Leveled.scheme D budget` under fixed key width
`width n ≤ capacity n` and `3 ≤ attempts n`, relative to a caller-supplied concrete base-scheme
IND-CPA bound `hBase` on `flatLeveledAdversary`. Uniform strict PPT leveled security is
`Leveled.indCPA_scheme`
(`CslibFrontier/Crypto/Computational/Homomorphic/Leveled/Security.lean`). -/
theorem flatLeveledFHE_indistinguishableWithin_of_reduction_le
    {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (attempts budget capacity width : ℕ → ℕ) {Resource : Type*}
    (Within : ℕ → Resource → Encryption.Adversary → Prop)
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hcapacity : ∀ n, width n ≤ capacity n)
    (hattempts : ∀ n, 3 ≤ attempts n)
    (εBase : ℕ → Resource → ℝ≥0)
    (hBase : ∀ n r adv, Within n r adv →
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (flatLeveledAdversary E attempts (fun k => 2 * budget k) capacity adv)) n ≤ εBase n r) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval
        (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt adv false n))
      (fun adv n => ProbComp.eval
        (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt adv true n))
      Within (fun n r =>
        (8 / 7 : ℝ≥0) * (2 * (2 * budget n * capacity n) + 1 : ℕ) * εBase n r) := by
  intro n r adv hW
  have h1 := advantage_scheme_le_flatLeveledAdversary D attempts budget capacity adv n (width n)
    (hwidth n) (hcapacity n) (hattempts n)
  have h2 := hBase n r adv hW
  exact h1.trans (mul_le_mul_of_nonneg_left h2 zero_le)

/-- Conditional concrete reduction step helper (explicitly documenting `#5285` / `#11120`
finite-transfer scope): lifts `advantage_scheme_le_mul_leveledAdversary` into
`Game.IndistinguishableWithin` for `Leveled.scheme D budget` with polynomial loss factor
`16 * (2 * budget n + 1) * (capacity n + 1)`, relative to a caller-supplied base-scheme bound
`hBase` on `leveledAdversary`. Uniform strict PPT leveled security is `Leveled.indCPA_scheme`. -/
theorem leveledFHE_mul_indistinguishableWithin_of_reduction_le
    {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (budget capacity width : ℕ → ℕ) {Resource : Type*}
    (Within : ℕ → Resource → Encryption.Adversary → Prop)
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hcapacity : ∀ n, width n ≤ capacity n)
    (εBase : ℕ → Resource → ℝ≥0)
    (hBase : ∀ n r adv, Within n r adv →
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (leveledAdversary E (fun k => 2 * budget k) capacity adv)) n ≤ εBase n r) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval
        (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt adv false n))
      (fun adv n => ProbComp.eval
        (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt adv true n))
      Within (fun n r => 16 * (2 * budget n + 1 : ℝ≥0) * (capacity n + 1) * εBase n r) := by
  intro n r adv hW
  have h1 := advantage_scheme_le_mul_leveledAdversary D budget capacity adv n (width n)
    (hwidth n) (hcapacity n)
  have h2 := hBase n r adv hW
  exact h1.trans (mul_le_mul_of_nonneg_left h2 zero_le)

end ConcreteReductionSteps

end Cslib.Crypto.Homomorphic.Leveled
