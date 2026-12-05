/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Computational.SecondPreimageResistant.Relations
public import CslibFrontier.Crypto.Computational.SecondPreimageResistant.XorTarget

/-!
# Concrete transfers and boundary refutations for second-preimage resistance

This module lifts the second-preimage reductions and domain-restriction separations of
`CslibFrontier.Crypto.Computational.SecondPreimageResistant.Relations` and `.XorTarget` into
`Game.SuccWithin`:

* **Concrete SPR-to-OWF step helper** (`succWithin_inversionGameOn_of_reduction_le`): conditional
  step helper transferring `(SourceWithin, ε)` second-preimage resistance of `f` on `valid` to
  `(TargetWithin, fun n r => ε n (mapRes n r) + 2 ^ outLen n / 2 ^ n)` one-wayness of `f` on
  `valid`.
* **Concrete SPR-to-TCR step helper**
  (`succWithin_targetCollisionGame_xorTargetHash_of_reduction_le`): conditional zero-loss step
  helper transferring `(SourceWithin, ε)` second-preimage resistance of `H` on `valid` to
  `(TargetWithin, fun n r => ε n (mapRes n r))` target collision resistance of `xorTargetHash H` on
  `validFixedLengthInput`.
* **Head-bit separation refutation** (`not_succWithin_secondPreimageGameOn_ignoreHeadBit`):
  `flipHeadBit` breaks `secondPreimageGameOn (ignoreHeadBit f) valid` with probability `1`,
  refuting `Game.SuccWithin` for every `ε n₀ r₀ < 1`.
-/

public section

namespace Cslib.Crypto

open ProbComp Probability
open scoped ENNReal NNReal

section Transfers

/-- Step helper lifting `succProbability_inversionGameOn_le_secondPreimageGameOn_add`: conditional
on `(SourceWithin, ε)` concrete security of `secondPreimageGameOn f valid`, any `Inverter` class
`TargetWithin` mapped into `SourceWithin` via `inverterToSecondPreimage f` satisfies
`Game.SuccWithin` for `inversionGameOn f valid` with additive guessing loss
`(2 : ℝ≥0) ^ outLen n / (2 : ℝ≥0) ^ n`. Because `SourceWithin` and `TargetWithin` are arbitrary,
computational security holds only when `SourceWithin` enforces runtime or description budgets
rather than transitions alone. -/
theorem succWithin_inversionGameOn_of_reduction_le {SourceResource TargetResource : Type*}
    {f : List Bool → List Bool} {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    {SourceWithin : ℕ → SourceResource → SecondPreimageFinder → Prop}
    {TargetWithin : ℕ → TargetResource → Inverter → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsource : Game.SuccWithin (fun B n => ProbComp.eval (secondPreimageGameOn f valid B n))
      SourceWithin ε)
    (hlen : ∀ n (w : List Bool), w.length = n → (f w).length = outLen n)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (inverterToSecondPreimage f A)) :
    Game.SuccWithin (fun A n => ProbComp.eval (inversionGameOn f valid A n)) TargetWithin
      (fun n r => ε n (mapRes n r) + (2 : ℝ≥0) ^ outLen n / (2 : ℝ≥0) ^ n) := by
  refine (Game.SuccWithin.of_reduction hsource (inverterToSecondPreimage f) mapRes
    (fun _ _ => 1) (fun n _ => (2 : ℝ≥0) ^ outLen n / (2 : ℝ≥0) ^ n) hwithin
    fun n r A _ => ?_).mono fun _ _ => by simp
  simpa only [one_mul] using succProbability_inversionGameOn_le_secondPreimageGameOn_add (hlen n) A

/-- Step helper lifting `succProbability_targetCollisionGame_xorTargetHash_le`: conditional on
`(SourceWithin, ε)` concrete security of `secondPreimageGameOn H valid`, any
`TargetCollisionFinder` class `TargetWithin` mapped into `SourceWithin` via
`xorTargetToSecondPreimage` satisfies `Game.SuccWithin` for `targetCollisionGame id
(xorTargetHash H) validFixedLengthInput` with zero loss. Because `SourceWithin` and
`TargetWithin` are arbitrary, computational security holds only when `SourceWithin` enforces
runtime or description budgets rather than transitions alone. -/
theorem succWithin_targetCollisionGame_xorTargetHash_of_reduction_le
    {SourceResource TargetResource : Type*}
    {H : List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {SourceWithin : ℕ → SourceResource → SecondPreimageFinder → Prop}
    {TargetWithin : ℕ → TargetResource → TargetCollisionFinder → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsource : Game.SuccWithin (fun B n => ProbComp.eval (secondPreimageGameOn H valid B n))
      SourceWithin ε)
    (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (xorTargetToSecondPreimage A)) :
    Game.SuccWithin
      (fun A n =>
        ProbComp.eval (targetCollisionGame id (xorTargetHash H) validFixedLengthInput A n))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  refine (Game.SuccWithin.of_reduction hsource xorTargetToSecondPreimage mapRes
    (fun _ _ => 1) (fun _ _ => 0) hwithin fun n r A _ => ?_).mono fun _ _ => by simp
  simpa only [one_mul, add_zero] using succProbability_targetCollisionGame_xorTargetHash_le H
    (hvalid n) A

end Transfers

section Refutations

/-- **Section 8.11.1 separation refutation:** when `valid n₀` admits `flipHeadBit x` for every
`n₀`-bit word `x`, `fun _ w => pure (flipHeadBit w)` wins `secondPreimageGameOn (ignoreHeadBit f)
valid` at `n₀` with probability `1`, refuting `Game.SuccWithin` for every `ε n₀ r₀ < 1`. -/
theorem not_succWithin_secondPreimageGameOn_ignoreHeadBit {Resource : Type*}
    (f : List Bool → List Bool) (valid : ℕ → List Bool → Bool)
    (Within : ℕ → Resource → SecondPreimageFinder → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource}
    (hvalid : ∀ x : List Bool, x.length = n₀ → valid n₀ (flipHeadBit x) = true)
    (hw : Within n₀ r₀ (fun _ w => pure (flipHeadBit w))) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (fun A n => ProbComp.eval (secondPreimageGameOn (ignoreHeadBit f) valid A n))
      Within ε := by
  intro hsucc
  have h1 : Game.succProbability
      (ProbComp.eval (secondPreimageGameOn (ignoreHeadBit f) valid
        (fun _ w => pure (flipHeadBit w)) n₀)) = 1 :=
    succProbability_secondPreimageGameOn_pure_eq_one fun x hx =>
      ⟨hvalid x hx, flipHeadBit_ne_self x, rfl⟩
  exact not_le_of_gt hε (h1 ▸ hsucc n₀ r₀ (fun _ w => pure (flipHeadBit w)) hw)

end Refutations

end Cslib.Crypto
