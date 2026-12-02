/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.ForwardSecureSig
public import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.NormNum

/-!
# Forward-secure key-evolving signatures: checked instances over `(ZMod 21)ˣ`

An ordinary `module` client of `CslibFrontier.Crypto.Protocols.ForwardSecureSig` instantiating
the Bellare–Miner scheme over the smallest odd Blum group `(ZMod 21)ˣ` (`21 = 3 * 7`) with
`T = 2` (`3` valid periods `0, 1, 2`) and `k = 2` parallel rounds.

* Positive & key-evolution checks (`decide +kernel`): squaring chain `2 → 4 → 16 → pubKey = 4`,
  honest signature verification across all periods `t = 0, 1, 2`, forward-compromise key
  derivation (`evolve 1 1 sk₁ = sk₂`), two-fork root extraction (`extractRoot`), and colliding
  pre-compromise roots (`w = 5` vs `s₀ = 2` giving nontrivial square root `13` of `1`).
* Negative & boundary witnesses (`decide +kernel`): out-of-range period `t = 3 > T`, wrong-period
  replay (`t = 0` signature checked at `t = 1`), wrong secret key (`5 ^ 4 = 16 ≠ 4`), and the
  non-square rootless public key `2` (used in the exact `2 ^ (-2) = 1 / 4` soundness bound).
* Exact `PMF` checks: `simTranscript_eq_honestTranscript`, `simTranscript_accepts`, and
  `toOuterMeasure_accepts_le` over `(ZMod 21)ˣ`.
-/

public section

namespace CslibFrontierTests.Crypto.ForwardSecureSig

open Cslib.Crypto.Protocols.ForwardSecureSig
open Cslib.Probability
open scoped ENNReal

/-- Helper constructing a unit in `(ZMod 21)ˣ` from a natural number coprime to `21`. -/
def unit21 (a : ℕ) (ha : Nat.Coprime a 21 := by decide) : (ZMod 21)ˣ :=
  ZMod.unitOfCoprime a ha

/-- Toy Fiat–Shamir hash function for `(ZMod 21)ˣ` with period, message bit, and `2` commitments. -/
def toyHash21 (t : ℕ) (m : Fin 2) (x : Fin 2 → (ZMod 21)ˣ) : Fin 2 → Bool :=
  fun i => ((t + m.val + (x i).val.val) % 2 == 1)

/-- Concrete Bellare–Miner instance over `(ZMod 21)ˣ` with `maxPeriod = 2` and `2` rounds. -/
abbrev bm21 :
    KeyEvolvingScheme (ZMod 21)ˣ (ZMod 21)ˣ (Fin 2 → (ZMod 21)ˣ) (Fin 2)
      (BellareMiner.Signature (ZMod 21)ˣ 2) :=
  BellareMiner.scheme 2 toyHash21

/-- Initial secret key `s₀ = 2` in `(ZMod 21)ˣ`. -/
def s21 : (ZMod 21)ˣ := unit21 2

/-- Public key `2 ^ (2 ^ 3) = 4 (mod 21)`. -/
def pk21 : (ZMod 21)ˣ := BellareMiner.pubKey 2 s21

/-- Deterministic randomness vector `r = (5, 11)` used in concrete checks. -/
def r21 : Fin 2 → (ZMod 21)ˣ := ![unit21 5, unit21 11]

/-- Positive multi-period evolution, verification across `t = 0, 1, 2`, forward-compromise key
derivation, two-fork root extraction, and pre-compromise collision checks. -/
example :
    (bm21.evolve 0 1 s21).val = 4 ∧
      (bm21.evolve 0 2 s21).val = 16 ∧
      pk21.val = 4 ∧
      bm21.verify pk21 0 0 (bm21.sign 0 s21 r21 0) ∧
      bm21.verify pk21 1 1 (bm21.sign 1 (bm21.evolve 0 1 s21) r21 1) ∧
      bm21.verify pk21 2 0 (bm21.sign 2 (bm21.evolve 0 2 s21) r21 0) ∧
      bm21.evolve 1 1 (bm21.evolve 0 1 s21) = bm21.evolve 0 2 s21 ∧
      bm21.verify pk21 2 0 (bm21.sign 2 (bm21.evolve 1 1 (bm21.evolve 0 1 s21)) r21 0) ∧
      BellareMiner.Accepts 2 pk21 1 ![unit21 16, unit21 16] ![false, true]
          ![unit21 5, unit21 20] ∧
      BellareMiner.Accepts 2 pk21 1 ![unit21 16, unit21 16] ![true, true]
          ![unit21 20, unit21 20] ∧
      BellareMiner.extractRoot ![false, true] ![true, true]
          ![unit21 5, unit21 20] ![unit21 20, unit21 20] = bm21.evolve 0 1 s21 ∧
      bm21.evolve 0 1 (unit21 5) = bm21.evolve 0 1 s21 ∧
      (unit21 5 / s21) ^ 2 = 1 ∧
      unit21 5 / s21 ≠ 1 := by
  dsimp only [bm21, KeyEvolvingScheme.verify, BellareMiner.scheme]
  decide +kernel

/-- Negative boundary witnesses: out-of-range period `t = 3 > 2`, period-`0` signature replayed at
`t = 1`, wrong secret key `5` at `t = 1`, and rootlessness of `unit21 2` for exponent `4`. -/
example :
    ¬ bm21.verify pk21 3 0 (bm21.sign 3 (bm21.evolve 0 3 s21) r21 0) ∧
      ¬ bm21.verify pk21 1 0 (bm21.sign 0 s21 r21 0) ∧
      ¬ bm21.verify pk21 1 0 (bm21.sign 1 (unit21 5) r21 0) ∧
      ∀ w : (ZMod 21)ˣ, w ^ (2 ^ (2 + 1 - 1)) ≠ unit21 2 := by
  dsimp only [bm21, KeyEvolvingScheme.verify, BellareMiner.scheme]
  decide +kernel

/-- Exact `PMF` special HVZK equality, simulator support validity, and `2 ^ (-2)` false-statement
soundness bound for `unit21 2` at period `1`. -/
theorem hvzk_and_soundness_zmod21 (resp : (Fin 2 → Bool) → Fin 2 → (ZMod 21)ˣ)
    {σ : BellareMiner.Signature (ZMod 21)ˣ 2}
    (hσ : σ ∈ (BellareMiner.simTranscript 2 2 pk21 1 ![false, true]).support) :
    BellareMiner.simTranscript 2 2 pk21 1 ![false, true] =
        BellareMiner.honestTranscript 2 2 (bm21.evolve 0 1 s21) 1 ![false, true] ∧
      BellareMiner.Accepts 2 pk21 1 σ.commit ![false, true] σ.response ∧
      (PMF.uniformOfFintype (Fin 2 → Bool)).toOuterMeasure
        {c | BellareMiner.Accepts 2 (unit21 2) 1 r21 c (resp c)} ≤ (4 : ℝ≥0∞)⁻¹ := by
  have hroot : (bm21.evolve 0 1 s21) ^ (2 ^ (2 + 1 - 1)) = pk21 :=
    BellareMiner.root_invariant toyHash21 (by decide) s21
  have hno : ∀ w : (ZMod 21)ˣ, w ^ (2 ^ (2 + 1 - 1)) ≠ unit21 2 := by decide +kernel
  refine ⟨BellareMiner.simTranscript_eq_honestTranscript hroot ![false, true],
    BellareMiner.simTranscript_accepts (by decide) pk21 ![false, true] hσ, ?_⟩
  simpa [show (2 ^ 2 : ℝ≥0∞) = 4 by norm_num] using
    BellareMiner.toOuterMeasure_accepts_le hno r21 resp

end CslibFrontierTests.Crypto.ForwardSecureSig
