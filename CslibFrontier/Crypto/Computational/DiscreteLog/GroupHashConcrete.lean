/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DiscreteLog.GroupHash
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# Concrete collision-to-discrete-log reduction and refutation for `groupHash`

This module lifts the exact zero-loss collision-to-discrete-logarithm reduction
`Cslib.Crypto.PrimeOrderGroupFamily.succProbability_collisionGameFor_groupHash_le_discreteLogGame`
([KatzLindell2020], Theorem 9.79) to resource-indexed `Cslib.Crypto.Game.SuccWithin`, together with
a sharp small-order collision attack proving necessity of `2 ^ blockLen d ≤ F.order d`:

1. **Conditional concrete collision-to-DL reduction
   (`groupHashCollisionGame`, `groupHash_collision_succWithin_of_discreteLog`)**:
   Under `∀ n, ∀ d ∈ (setup n).support, 2 ^ blockLen d ≤ F.order d`, any caller-supplied concrete
   `(DLWithin, ε)` discrete-logarithm bound transfers with zero loss to `groupHashCollisionGame`
   under a `CollWithin`-to-`DLWithin` resource map `hwithin` for `F.groupHashToDLAdversary`.
2. **Sharp small-order collision attack (`smallOrderCollider`,
   `not_groupHash_collision_succWithin_of_smallOrder`)**:
   Whenever every `d ∈ (setup n₀).support` satisfies `F.order d < 2 ^ blockLen d`, `0` and
   `F.order d` both fit in `blockLen d` bits, so `(0, 0)` and `(F.order d, 0)` form two distinct
   `2 * blockLen d`-bit valid inputs colliding deterministically under `F.groupHash blockLen`. Thus
   `smallOrderCollider` breaks `groupHashCollisionGame` with probability `1`, refuting
   `Game.SuccWithin` for every `ε n₀ r₀ < 1`.

**Scope note:** `groupHash_collision_succWithin_of_discreteLog` is a conditional reduction step
helper transferring a caller-supplied `(DLWithin, ε)` premise through `F.groupHashToDLAdversary`;
meaningful computational bounds require `DLWithin` and `CollWithin` to charge adversary
descriptions and runtime rather than transition bounds alone.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 9.4.2, Construction 9.78 and Theorem 9.79, pp. 357–359.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Conditional concrete `groupHash` collision-to-DL transfer -/

/-- Setup-parameterized `Game.SuccWithin` target game for collisions in `F.groupHash blockLen`. -/
@[expose] noncomputable def groupHashCollisionGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (blockLen : F.Desc → ℕ)
    (adv : CollisionFinderFor (F.Desc × List Bool)) (n : ℕ) : Game :=
  collisionGameFor (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
    (F.groupHashSetup setup) (F.groupHash blockLen) (F.validGroupHashInput blockLen) adv n

/-- Conditional reduction step helper: transfers a concrete `(DLWithin, ε)` discrete-logarithm
bound on `F.discreteLogGame setup` with zero loss to `groupHashCollisionGame F setup blockLen`
whenever `2 ^ blockLen d ≤ F.order d` across `(setup n).support` and `hwithin` maps target
collision finders through `F.groupHashToDLAdversary blockLen`. -/
theorem groupHash_collision_succWithin_of_discreteLog (F : PrimeOrderGroupFamily)
    {DLResource CollResource : Type*}
    (setup : ℕ → PMF F.Desc) (blockLen : F.Desc → ℕ)
    (hsize : ∀ n, ∀ d ∈ (setup n).support, 2 ^ blockLen d ≤ F.order d)
    (DLWithin : ℕ → DLResource → (ℕ → F.Desc × List Bool → ProbComp (List Bool)) → Prop)
    (CollWithin : ℕ → CollResource → CollisionFinderFor (F.Desc × List Bool) → Prop)
    (ε : ℕ → DLResource → ℝ≥0)
    (hDL : Game.SuccWithin (F.discreteLogGame setup) DLWithin ε)
    (mapRes : ℕ → CollResource → DLResource)
    (hwithin : ∀ n r adv, CollWithin n r adv →
      DLWithin n (mapRes n r) (F.groupHashToDLAdversary blockLen adv)) :
    Game.SuccWithin (groupHashCollisionGame F setup blockLen) CollWithin
      (fun n r => ε n (mapRes n r)) := by
  refine (Game.SuccWithin.of_reduction hDL (F.groupHashToDLAdversary blockLen)
    mapRes (fun _ _ => 1) (fun _ _ => 0) hwithin fun n r adv _ => ?_).mono fun n r => by simp
  simpa only [groupHashCollisionGame, one_mul, add_zero] using
    F.succProbability_collisionGameFor_groupHash_le_discreteLogGame setup blockLen adv n (hsize n)

/-! ### 2. Small-order collision attack (`F.order d < 2 ^ blockLen d`) -/

/-- Deterministic collision finder for `F.groupHash blockLen` when `F.order d < 2 ^ blockLen d`:
outputs `x = (0, 0)` and `y = (F.order d, 0)` encoded as `2 * blockLen d`-bit words. -/
@[expose] def smallOrderCollider (F : PrimeOrderGroupFamily) (blockLen : F.Desc → ℕ) :
    CollisionFinderFor (F.Desc × List Bool) :=
  fun _ pk =>
    let w := blockLen pk.1
    pure (List.replicate (2 * w) false,
      Cslib.BitString.lowBits w (F.order pk.1) ++ List.replicate w false)

private theorem isCollisionFor_smallOrderCollider (F : PrimeOrderGroupFamily)
    (blockLen : F.Desc → ℕ) (n : ℕ) (d : F.Desc) (h : F.Carrier d)
    (hlt : F.order d < 2 ^ blockLen d) :
    isCollisionFor (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
      (F.groupHash blockLen) (F.validGroupHashInput blockLen) n (d, F.encode d h)
      (List.replicate (2 * blockLen d) false)
      (Cslib.BitString.lowBits (blockLen d) (F.order d) ++
        List.replicate (blockLen d) false) = true := by
  set w := blockLen d
  let x := List.replicate (2 * w) false
  let y := Cslib.BitString.lowBits w (F.order d) ++ List.replicate w false
  have hxlen : x.length = 2 * w := List.length_replicate
  have hlowlen : (Cslib.BitString.lowBits w (F.order d)).length = w :=
    Cslib.BitString.length_lowBits w (F.order d)
  have hylen : y.length = 2 * w := by
    simp only [y, List.length_append, hlowlen, List.length_replicate]
    omega
  have hx0_1 : ofBits (x.take w) = 0 := by
    simp only [x, List.take_replicate, Nat.min_eq_left (by omega : w ≤ 2 * w),
      ofBits_replicate_false]
  have hx0_2 : ofBits (x.drop w) = 0 := by
    simp only [x, List.drop_replicate, show 2 * w - w = w by omega, ofBits_replicate_false]
  have hy_1 : ofBits (y.take w) = F.order d := by
    simp only [y, List.take_left' hlowlen, ofBits_lowBits hlt]
  have hy_2 : ofBits (y.drop w) = 0 := by
    simp only [y, List.drop_left' hlowlen, ofBits_replicate_false]
  have hne : x ≠ y := by
    intro heq
    have h1 := congrArg (fun l => ofBits (l.take w)) heq
    rw [hx0_1, hy_1] at h1
    exact (F.prime_order d).ne_zero h1.symm
  have hhash : F.groupHash blockLen (d, F.encode d h) x =
      F.groupHash blockLen (d, F.encode d h) y := by
    rw [groupHash_encode, groupHash_encode, hx0_1, hx0_2, hy_1, hy_2]
    simp only [pedersenCommit, Nat.cast_zero, ZMod.natCast_self, zero_smul]
  rw [isCollisionFor_eq_true_iff, validGroupHashInput_eq_true_iff,
    validGroupHashInput_eq_true_iff]
  exact ⟨hxlen, hylen, hne, hhash⟩

/-- **Necessity of `2 ^ blockLen d ≤ F.order d`**: whenever every group in `(setup n₀).support`
satisfies `F.order d < 2 ^ blockLen d`, `smallOrderCollider` succeeds with probability `1`, refuting
`Game.SuccWithin (groupHashCollisionGame F setup blockLen) Within ε` for every `ε n₀ r₀ < 1`. -/
theorem not_groupHash_collision_succWithin_of_smallOrder (F : PrimeOrderGroupFamily)
    {Resource : Type*} (setup : ℕ → PMF F.Desc) (blockLen : F.Desc → ℕ)
    {Within : ℕ → Resource → CollisionFinderFor (F.Desc × List Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n₀ : ℕ) (r₀ : Resource)
    (hlt : ∀ d ∈ (setup n₀).support, F.order d < 2 ^ blockLen d)
    (hW : Within n₀ r₀ (smallOrderCollider F blockLen))
    (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (groupHashCollisionGame F setup blockLen) Within ε := by
  have hgame :
      groupHashCollisionGame F setup blockLen (smallOrderCollider F blockLen) n₀ =
        PMF.pure true := by
    ext b
    simp only [groupHashCollisionGame, collisionGameFor, Game.withSetup, groupHashSetup,
      collisionExperiment, smallOrderCollider, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply,
      PMF.pure_apply, eq_comm (a := b)]
    have hterm : ∀ d, (setup n₀) d *
        (∑' α : ZMod (F.order d), (PMF.uniformOfFintype (ZMod (F.order d))) α *
          (if isCollisionFor (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
              (F.groupHash blockLen) (F.validGroupHashInput blockLen) n₀
              (d, F.encode d (α • F.generator d)) (List.replicate (2 * blockLen d) false)
              (Cslib.BitString.lowBits (blockLen d) (F.order d) ++
                List.replicate (blockLen d) false) = b then 1 else 0)) =
        (setup n₀) d * (if true = b then 1 else 0) := by
      intro d
      by_cases hd : d ∈ (setup n₀).support
      · congr 1
        have hinner : ∀ α : ZMod (F.order d),
            (PMF.uniformOfFintype (ZMod (F.order d))) α *
              (if isCollisionFor (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
                  (F.groupHash blockLen) (F.validGroupHashInput blockLen) n₀
                  (d, F.encode d (α • F.generator d)) (List.replicate (2 * blockLen d) false)
                  (Cslib.BitString.lowBits (blockLen d) (F.order d) ++
                    List.replicate (blockLen d) false) = b then 1 else 0) =
              (PMF.uniformOfFintype (ZMod (F.order d))) α * (if true = b then 1 else 0) := by
          intro α
          rw [isCollisionFor_smallOrderCollider F blockLen n₀ d (α • F.generator d) (hlt d hd)]
        rw [tsum_congr hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hd]
    rw [tsum_congr hterm, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  intro hsec
  have hle := hsec n₀ r₀ (smallOrderCollider F blockLen) hW
  rw [hgame, Game.succProbability, PMF.pure_apply] at hle
  simp only [↓reduceIte, ENNReal.toNNReal_one] at hle
  exact not_lt_of_ge hle hε

end Cslib.Crypto.PrimeOrderGroupFamily
