/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.GuillouQuisquater
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Guillou–Quisquater and Feige–Fiat–Shamir: checked instances

Concrete runs in RSA-style unit groups `(ZMod N)ˣ`, by `decide`:

1. **Extraction in `(ZMod 35)ˣ`** for the prime exponent `e = 5` (challenges `Fin 5`) and the
   composite exponent `e = 9` (challenges `Fin 3`, `3 = minFac 9`): two accepting conversations
   with a common commitment, and the extracted root. For `e = 5`, coprime to `|(ZMod 35)ˣ| = 24`,
   the extracted root is the prover's witness, and special soundness is strong.
2. **The coprimality hypothesis is needed**: for `e = 4` in `(ZMod 5)ˣ` and `y = 4`, the
   conversations `(1, 0, 1)` and `(1, 2, 2)` both accept (`gcd(4, 0 - 2) = 2`), but `4` has no
   fourth root, so no extractor exists.
3. **Unique responses fail for Fiat–Shamir in `(ZMod 15)ˣ`**: `14 ^ 2 = 1 ^ 2`.
4. **Feige–Fiat–Shamir in `(ZMod 21)ˣ`** with `k = 2` and distinct squares `y = (4, 16)`: the
   challenge vectors `(1, 0)` and `(0, 0)` differ only at position `0` and yield a square root
   of `y 0` alone, while `(1, 0)` and `(0, 1)` differ at both positions and yield a square root
   of `y 0 * y 1`.
-/

public section

namespace CslibFrontierTests.Crypto.SigmaGuillouQuisquater

open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol

/-- The unit `a` of `ZMod n`, for `a` coprime to `n`. -/
@[expose] def u (n a : ℕ) (h : a.Coprime n := by decide) : (ZMod n)ˣ := ZMod.unitOfCoprime a h

/-- Challenges `Fin m` as exponents. -/
@[expose] def finVal (m : ℕ) (c : Fin m) : ℕ := c

/-! ### Extraction in `(ZMod 35)ˣ` -/

-- `e = 5`, witness `x = 2`, statement `y = 2 ^ 5 = 32`, commitment `t = 3 ^ 5 = 33`; the
-- challenges `1` and `3` give the responses `3 * 2 = 6` and `3 * 2 ^ 3 = 24`, and Shamir's trick
-- returns the witness `2`.
example :
    (guillouQuisquater (ZMod 35)ˣ 5 (finVal 5)).Accepts (u 35 32) (u 35 33) 1 (u 35 6) ∧
      (guillouQuisquater (ZMod 35)ˣ 5 (finVal 5)).Accepts (u 35 32) (u 35 33) 3 (u 35 24) ∧
      gqExtract 5 (finVal 5) (u 35 32) (u 35 33) 1 (u 35 6) 3 (u 35 24) = u 35 2 := by
  decide +kernel

/-- For `e = 5`, coprime to `|(ZMod 35)ˣ| = 24`, special soundness of the Guillou–Quisquater
protocol with challenges `Fin 5` is strong. -/
theorem gq_zmod35_strongSpecialSoundness :
    (guillouQuisquater (ZMod 35)ˣ 5 (finVal 5)).StrongSpecialSoundness
      (fun (x : (ZMod 35)ˣ) y => x ^ 5 = y) (gqExtract 5 (finVal 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine (gq_specialSoundness_fin_prime (G := (ZMod 35)ˣ) 5).strong
    (gq_uniqueResponses_of_coprime 5 _ ?_)
  rw [ZMod.card_units_eq_totient]
  decide

-- The composite exponent `e = 9` with challenges `Fin 3`: witness `2`, statement `2 ^ 9 = 22`,
-- commitment `3 ^ 9 = 13`, responses `3` (challenge `0`) and `12` (challenge `2`); the extracted
-- value is a ninth root of `22`.
example :
    (guillouQuisquater (ZMod 35)ˣ 9 (finVal 3)).Accepts (u 35 22) (u 35 13) 0 (u 35 3) ∧
      (guillouQuisquater (ZMod 35)ˣ 9 (finVal 3)).Accepts (u 35 22) (u 35 13) 2 (u 35 12) ∧
      gqExtract 9 (finVal 3) (u 35 22) (u 35 13) 0 (u 35 3) 2 (u 35 12) ^ 9 = u 35 22 := by
  decide +kernel

/-! ### Boundary: special soundness needs coprimality -/

/-- For `e = 4` in `(ZMod 5)ˣ` with challenges `Fin 3`, the conversations `(1, 0, 1)` and
`(1, 2, 2)` for `y = 4` both accept, while `4` has no fourth root; so no extractor makes the
protocol special sound (`gcd(4, 0 - 2) = 2`). -/
theorem gq_zmod5_four_not_specialSound :
    (guillouQuisquater (ZMod 5)ˣ 4 (finVal 3)).Accepts (u 5 4) 1 0 1 ∧
      (guillouQuisquater (ZMod 5)ˣ 4 (finVal 3)).Accepts (u 5 4) 1 2 (u 5 2) ∧
      ∀ extract, ¬ (guillouQuisquater (ZMod 5)ˣ 4 (finVal 3)).SpecialSoundness
        (fun (x : (ZMod 5)ˣ) y => x ^ 4 = y) extract := by
  have h₀ : (guillouQuisquater (ZMod 5)ˣ 4 (finVal 3)).Accepts (u 5 4) 1 0 1 := by decide
  have h₂ : (guillouQuisquater (ZMod 5)ˣ 4 (finVal 3)).Accepts (u 5 4) 1 2 (u 5 2) := by decide
  have hroot : ∀ x : (ZMod 5)ˣ, x ^ 4 ≠ u 5 4 := by decide
  refine ⟨h₀, h₂, fun extract hss => ?_⟩
  obtain ⟨x, hx⟩ := hss.exists_witness (by decide) h₀ h₂
  exact hroot x hx

/-! ### Fiat–Shamir without unique responses -/

/-- In `(ZMod 15)ˣ`, `14 ^ 2 = 1 ^ 2`, so squaring is not injective and Fiat–Shamir responses
are not unique, although special soundness holds. -/
theorem fiatShamirId_zmod15_not_uniqueResponses :
    ¬ (fiatShamirId (ZMod 15)ˣ).UniqueResponses := by
  rw [gq_uniqueResponses_iff]
  intro h
  exact absurd (h (show u 15 14 ^ 2 = 1 ^ 2 by decide)) (by decide)

/-! ### Feige–Fiat–Shamir in `(ZMod 21)ˣ` -/

-- Witnesses `x = (2, 4)`, statements `y = (4, 16)`, commitment `4 ^ 2 = 16`. The challenge
-- vectors `(1, 0)` and `(0, 0)` give the responses `4 * 2 = 8` and `4`; they differ only at
-- position `0`, and the extractor returns `{0}` and the square root `2` of `y 0 = 4`.
example :
    (feigeFiatShamir (ZMod 21)ˣ 2).Accepts ![u 21 4, u 21 16] (u 21 16) ![true, false] (u 21 8) ∧
      (feigeFiatShamir (ZMod 21)ˣ 2).Accepts ![u 21 4, u 21 16] (u 21 16) ![false, false]
        (u 21 4) ∧
      ffsExtract ![u 21 4, u 21 16] (u 21 16) ![true, false] (u 21 8) ![false, false] (u 21 4) =
        ({0}, u 21 2) ∧
      u 21 2 ^ 2 = u 21 4 := by
  decide +kernel

-- With the challenge vector `(0, 1)` in place of `(0, 0)` the response is `4 * 4 = 16`, both
-- positions differ, and the extractor returns the square root `8` of `y 0 * y 1 = 1`.
example :
    (feigeFiatShamir (ZMod 21)ˣ 2).Accepts ![u 21 4, u 21 16] (u 21 16) ![false, true]
        (u 21 16) ∧
      ffsExtract ![u 21 4, u 21 16] (u 21 16) ![true, false] (u 21 8) ![false, true] (u 21 16) =
        (Finset.univ, u 21 8) ∧
      u 21 8 ^ 2 = u 21 4 * u 21 16 := by
  decide +kernel

end CslibFrontierTests.Crypto.SigmaGuillouQuisquater
