/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.ForwardSecureSig
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for `Cslib.Crypto.Protocols.ForwardSecureSig`

Non-vacuity and boundary witnesses over `(ZMod 21)ˣ` with `T = 2` and `k = 2`:
* `evolveKey` across `t = 0, 1, 2`, `pubKey 2 s21 = 4 (mod 21)`, and verifying acceptance /
  `parallelExtract` recovery under `BellareMiner.periodSigma` (`decide +kernel`);
* pre-compromise collision boundary between `5` and `s₀ = 2` yielding `unit21 13 ≠ 1` and
  `unit21 13 ≠ -1` (contrasting with `w₁ = -w₂`, which yields `-1` without factoring `21`);
* negative boundary witnesses (`decide +kernel`): period-`0` transcript checked at period `1`,
  wrong key `5` at period `1`, and rootless public key `unit21 2` for `2 ^ (2 + 1 - 1) = 4`.
-/

public section

namespace CslibFrontierTests.Crypto.ForwardSecureSig

open Cslib.Crypto.Protocols.ForwardSecureSig
open Cslib.Crypto.Protocols.SigmaProtocol

/-- Helper constructing a unit in `(ZMod 21)ˣ` from a natural number coprime to `21`. -/
def unit21 (a : ℕ) (ha : Nat.Coprime a 21 := by decide) : (ZMod 21)ˣ :=
  ZMod.unitOfCoprime a ha

/-- Initial secret key `s₀ = 2` in `(ZMod 21)ˣ`. -/
def s21 : (ZMod 21)ˣ := unit21 2

/-- Bellare–Miner public key `2 ^ (2 ^ 3) = 4 (mod 21)` for `T = 2`. -/
def pk21 : (ZMod 21)ˣ := BellareMiner.pubKey 2 s21

/-- Positive evolution, `periodSigma` acceptance, `parallelExtract` two-fork recovery, and
nontrivial pre-compromise square-root collision `5 / 2 = 13 ∉ {1, -1}` over `(ZMod 21)ˣ`. -/
example :
    (BellareMiner.evolveKey 1 s21).val = 4 ∧
      (BellareMiner.evolveKey 2 s21).val = 16 ∧
      pk21.val = 4 ∧
      (BellareMiner.periodSigma (ZMod 21)ˣ 2 2 1).Accepts pk21
        ![unit21 16, unit21 16] ![false, true] ![unit21 5, unit21 20] ∧
      (BellareMiner.periodSigma (ZMod 21)ˣ 2 2 1).Accepts pk21
        ![unit21 16, unit21 16] ![true, true] ![unit21 20, unit21 20] ∧
      BellareMiner.periodExtract (ZMod 21)ˣ 2 2 1 pk21
          ![unit21 16, unit21 16] ![false, true] ![unit21 5, unit21 20]
          ![true, true] ![unit21 20, unit21 20] = BellareMiner.evolveKey 1 s21 ∧
      BellareMiner.evolveKey 1 (unit21 5) = BellareMiner.evolveKey 1 s21 ∧
      (unit21 5 / s21) ^ 2 = 1 ∧
      unit21 5 / s21 ≠ 1 ∧
      unit21 5 / s21 ≠ -1 := by
  decide +kernel

/-- Negative boundary witnesses: wrong-period replay (`t = 0` commitment/response checked at
`t = 1`), wrong key `5` at `t = 1`, and rootlessness of `unit21 2` for period-`1` exponent `4`. -/
example :
    ¬ (BellareMiner.periodSigma (ZMod 21)ˣ 2 2 1).Accepts pk21
        ![(unit21 5) ^ 8, (unit21 11) ^ 8] ![false, true] ![unit21 5, unit21 11 * s21] ∧
      ¬ (BellareMiner.periodSigma (ZMod 21)ˣ 2 2 1).Accepts pk21
        ![(unit21 5) ^ 4, (unit21 11) ^ 4] ![false, true]
        ![unit21 5, unit21 11 * unit21 5] ∧
      ∀ w : (ZMod 21)ˣ, w ^ (2 ^ (2 + 1 - 1)) ≠ unit21 2 := by
  decide +kernel

end CslibFrontierTests.Crypto.ForwardSecureSig
