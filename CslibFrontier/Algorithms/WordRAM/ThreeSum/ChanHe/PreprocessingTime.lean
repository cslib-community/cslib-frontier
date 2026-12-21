/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.PreprocessingInput
import CslibFrontier.Algorithms.ThreeSum.ChanHe.ShiftedSizes

/-!
# Subquadratic charged native preprocessing cost

The bound counts complete initialized-input execution, trial division, all descriptor loads,
every recursion transition, native collision/heavy computation, array writes and the final halt.
Its polynomial factor is `(n+2)(sqrt(n+2)+1)` and its logarithm has fixed degree thirteen.

## Main definitions

* `rootCoefficient`, `costCoefficient`: explicit constants depending only on the fixed exponent.

## Main results

* `cost_bound`: the actual native instruction count is at most square-root times linear times
  a fixed logarithmic power, uniformly over physical width.

These charged estimates are original. The existing mathematical prime/instance bounds are reused.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Preprocessing

open Cslib.WordRAM

/-- Uniform complete-root coefficient after substituting the actual candidate bound. -/
def rootCoefficient (κ : ℕ) : ℕ :=
  let C := (5 * κ + 16) * (10 * κ + 40) + 1
  70 + 196608 * (C + 4 * C ^ 3)

/-- Explicit whole-program coefficient, independent of input length, data and physical width. -/
def costCoefficient (κ : ℕ) : ℕ :=
  let C := (5 * κ + 16) * (10 * κ + 40) + 1
  Frontend.costCoefficient κ + 60 * C ^ 2 + 77 +
    4 * (κ + 3) ^ 2 * (rootCoefficient κ + 17)

private abbrev paramFactor (κ : ℕ) : ℕ := (5 * κ + 16) * (10 * κ + 40) + 1

private theorem parameter_scale_bounds (κ n : ℕ) :
    let B := n + 2
    let L := Nat.log 2 B + 1
    let S := Nat.sqrt B + 1
    Cslib.Algorithms.ThreeSum.ChanHe.mPar n (2 * B ^ κ) + 1 ≤ paramFactor κ * S * L ^ 2 ∧
      S ^ 2 ≤ 4 * B := by
  let B := n + 2
  refine ⟨?_, ?_⟩
  · have hm := Cslib.Algorithms.ThreeSum.ChanHe.mPar_shifted_pow_le n κ
    have hu : 1 ≤ (Nat.sqrt B + 1) * (Nat.log 2 B + 1) ^ 2 :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
    simpa only [paramFactor, Nat.add_mul, Nat.one_mul] using Nat.add_le_add hm hu
  · have := Nat.sqrt_le B
    have := Nat.sqrt_le_self B
    change (Nat.sqrt B + 1) ^ 2 ≤ 4 * B
    rw [sq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

/-- The complete root cost at the actual magnitude-derived candidate window. -/
theorem root_cost_bound (κ n : ℕ) :
    let m := Cslib.Algorithms.ThreeSum.ChanHe.mPar n (2 * (n + 2) ^ κ)
    Traversal.rootTime (Cslib.Algorithms.ThreeSum.ChanHe.fuel n) (n + 1) m (2 * m ^ 2) ≤
      rootCoefficient κ * (n + 2) * (Nat.sqrt (n + 2) + 1) *
        (Nat.log 2 (n + 2) + 1) ^ 11 := by
  let B := n + 2
  let L := Nat.log 2 B + 1
  let S := Nat.sqrt B + 1
  let C := paramFactor κ
  let m := Cslib.Algorithms.ThreeSum.ChanHe.mPar n (2 * B ^ κ)
  obtain ⟨hmb, hsquare⟩ := parameter_scale_bounds κ n
  change m + 1 ≤ C * S * L ^ 2 at hmb
  change S ^ 2 ≤ 4 * B at hsquare
  have hcube : S ^ 3 ≤ 4 * B * S := Nat.pow_succ S 2 ▸ Nat.mul_le_mul_right S hsquare
  have hL7 : L ^ 7 ≤ L ^ 11 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have hu : 1 ≤ B * S * L ^ 11 :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
  have hlogs : 2 * Nat.log 2 n + 2 ≤ 2 * L :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.le_add_right n 2))) 2
  have halg {B S C L : ℕ} (hcube : S ^ 3 ≤ 4 * B * S) (hL7 : L ^ 7 ≤ L ^ 11)
      (hu : 1 ≤ B * S * L ^ 11) :
      70 + 6144 * (2 * L) ^ 5 * (B * (C * S * L ^ 2) + (C * S * L ^ 2) ^ 3) ≤
        (70 + 196608 * (C + 4 * C ^ 3)) * B * S * L ^ 11 := by
    have h2 := Nat.add_le_add (Nat.mul_le_mul_left (C * B * S) hL7)
      (Nat.mul_le_mul_right (L ^ 11) (Nat.mul_le_mul_left (C ^ 3) hcube))
    calc _ = 70 + 196608 * (C * B * S * L ^ 7 + C ^ 3 * S ^ 3 * L ^ 11) := by ring
      _ ≤ 70 + 196608 * (C * B * S * L ^ 11 + C ^ 3 * (4 * B * S) * L ^ 11) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 196608 h2) 70
      _ = 70 + 196608 * (C + 4 * C ^ 3) * (B * S * L ^ 11) := by ring
      _ ≤ 70 * (B * S * L ^ 11) + 196608 * (C + 4 * C ^ 3) * (B * S * L ^ 11) :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_right 70 hu) _
      _ = _ := by ring
  refine (Traversal.rootTime_fuel_square_le n (n + 1) m).trans (le_trans ?_ (halg hcube hL7 hu))
  change 70 + 6144 * (2 * Nat.log 2 n + 2) ^ 5 * (B * (m + 1) + (m + 1) ^ 3) ≤ _
  gcongr

private theorem forest_time_bound (κ n : ℕ) :
    let m := Cslib.Algorithms.ThreeSum.ChanHe.mPar n (2 * (n + 2) ^ κ)
    let F := Cslib.Algorithms.ThreeSum.ChanHe.fuel n
    (Frontend.layout κ n).count * (Traversal.rootTime F (n + 1) m (2 * m ^ 2) + 17) ≤
      (4 * (κ + 3) ^ 2 * (rootCoefficient κ + 17)) *
        ((n + 2) * (Nat.sqrt (n + 2) + 1) * (Nat.log 2 (n + 2) + 1) ^ 13) := by
  let L := Nat.log 2 (n + 2) + 1
  let U := (n + 2) * (Nat.sqrt (n + 2) + 1) * L ^ 11
  have hb : (Frontend.layout κ n).digits ≤ (κ + 3) * L :=
    (Cslib.Algorithms.ThreeSum.ChanHe.labelBits_pow_le (n + 2) κ).trans <|
      Nat.add_mul κ 3 L ▸ Nat.add_le_add_left (Nat.le_mul_of_pos_right 3 (Nat.succ_pos _)) (κ * L)
  have hD : (Frontend.layout κ n).count ≤ 4 * (κ + 3) ^ 2 * L ^ 2 :=
    (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hb 2))
      (Nat.le_mul_of_pos_right 2
        (show 0 < ((κ + 3) * L) ^ 2 from
          Nat.pow_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))))).trans_eq
      (by ring)
  have hroot := Nat.add_le_add
    (show _ ≤ rootCoefficient κ * U by simpa only [U, L, Nat.mul_assoc] using root_cost_bound κ n)
    (Nat.le_mul_of_pos_right 17 (show 0 < U from
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))))
  rw [← Nat.add_mul] at hroot
  exact (Nat.mul_le_mul hD hroot).trans_eq <| by
    generalize rootCoefficient κ = R
    dsimp only [U]
    ring

private theorem prime_time_bound {B S C L m : ℕ} (hB : 1 ≤ B) (hS : 1 ≤ S) (hL : 1 ≤ L)
    (hmb : m + 1 ≤ C * S * L ^ 2) (hsquare : S ^ 2 ≤ 4 * B) :
    (m + 1) * (7 * m + 15) + 8 ≤ (60 * C ^ 2 + 8) * (B * S * L ^ 13) := by
  have hs : B * L ^ 4 ≤ B * S * L ^ 13 := Nat.mul_assoc B S (L ^ 13) ▸
    Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_right hL (by decide)).trans (Nat.le_mul_of_pos_left _ hS))
  have hms : (m + 1) ^ 2 ≤ 4 * C ^ 2 * (B * L ^ 4) :=
    ((Nat.pow_le_pow_left hmb 2).trans_eq (by ring)).trans
      ((Nat.mul_le_mul_left (C ^ 2 * L ^ 4) hsquare).trans_eq (by ring))
  have hlin : (m + 1) * (7 * m + 15) ≤ 60 * C ^ 2 * (B * L ^ 4) :=
    ((Nat.mul_le_mul_left (m + 1) (by omega : 7 * m + 15 ≤ 15 * (m + 1))).trans_eq (by ring)).trans
      ((Nat.mul_le_mul_left 15 hms).trans_eq (by ring))
  exact (Nat.add_le_add (hlin.trans (Nat.mul_le_mul_left _ hs))
    (Nat.le_mul_of_pos_right 8 (Nat.mul_pos (Nat.mul_pos hB hS) (Nat.pow_pos hL)))).trans_eq
    (Nat.add_mul _ _ _).symm

/-- The actual native program has a genuinely subquadratic polynomial factor and fixed polylog. -/
theorem cost_bound (κ n : ℕ) :
    cost κ n ≤ costCoefficient κ * (n + 2) * (Nat.sqrt (n + 2) + 1) *
      (Nat.log 2 (n + 2) + 1) ^ 13 := by
  let B := n + 2
  let L := Nat.log 2 B + 1
  let S := Nat.sqrt B + 1
  let m := Cslib.Algorithms.ThreeSum.ChanHe.mPar n (2 * B ^ κ)
  let F := Cslib.Algorithms.ThreeSum.ChanHe.fuel n
  let V := B * S * L ^ 13
  obtain ⟨hmb, hsquare⟩ := parameter_scale_bounds κ n
  change m + 1 ≤ paramFactor κ * S * L ^ 2 at hmb
  change S ^ 2 ≤ 4 * B at hsquare
  have hV : 1 ≤ V :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
  have hforest : (Frontend.layout κ n).count * (Traversal.rootTime F (n + 1) m (2 * m ^ 2) + 17) ≤
      (4 * (κ + 3) ^ 2 * (rootCoefficient κ + 17)) * V := forest_time_bound κ n
  have hprime : (m + 1) * (7 * m + 15) + 8 ≤ (60 * paramFactor κ ^ 2 + 8) * V :=
    prime_time_bound (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) hmb hsquare
  have hfront : Frontend.cost κ n ≤ Frontend.costCoefficient κ * V := by
    have hclog : Nat.clog 2 B ≤ L :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) B).le
    have hh := Frontend.cost_bound κ n
    rw [Nat.mul_assoc] at hh
    exact hh.trans (Nat.mul_le_mul_left _ <|
      (Nat.mul_le_mul (by omega : n + 1 ≤ B)
        ((Nat.pow_le_pow_left hclog 2).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))).trans
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right B (Nat.succ_pos _))))
  have hlog : Nat.log 2 n ≤ Nat.log 2 B := Nat.log_mono_right (Nat.le_add_right n 2)
  have hheight : Cslib.Algorithms.ThreeSum.ChanHe.height n ≤ Nat.log 2 n + 2 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hLV : L ≤ V := (Nat.le_self_pow (by decide) L).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
  have hF : F ≤ 6 * L := by
    change 3 * Cslib.Algorithms.ThreeSum.ChanHe.height n - 2 ≤ 6 * (Nat.log 2 B + 1)
    omega
  change Frontend.cost κ n + (m + 1) * (7 * m + 15) + 8 + 4 * F + 45 +
    (Frontend.layout κ n).count * (Traversal.rootTime F (n + 1) m (2 * m ^ 2) + 17) ≤ _
  rw [show costCoefficient κ * B * S * L ^ 13 = (Frontend.costCoefficient κ +
      60 * paramFactor κ ^ 2 + 77 + 4 * (κ + 3) ^ 2 * (rootCoefficient κ + 17)) * V by
        simp only [costCoefficient, paramFactor, V, B, S, L, Nat.mul_assoc]]
  simp only [Nat.add_mul] at hprime ⊢
  omega

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Preprocessing
