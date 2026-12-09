/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.TompaWoll
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Tompa–Woll Attack and Cheating-Detectable Shamir Secret Sharing

Concrete `(2, 3)` (`ZMod 7`) and `(3, 4)` (`ZMod 11`) test witnesses covering:
- a multi-party coalition (`T = {0, 2}`) adaptive cheating-detection witness calling
  `authReconstruct_forge_eq` directly by unfolding `forgeSecretShift`,
- negative and boundary witnesses for silent `Δ_s = 0` tampering (`Δk = 2`) vs rejected `Δ_s ≠ 0`
  Tompa–Woll forgery.
-/

public section

namespace CslibFrontierTests.Crypto.TompaWoll

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped ENNReal

instance : Fact (Nat.Prime 7) := ⟨by decide⟩
instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ### `(2, 3)` and `(3, 4)` Shamir parameters -/

/-- `(2, 3)` Shamir parameters over `ZMod 7` with points `1, 2, 3`. -/
@[expose] def shamir23 : Shamir.Params (ZMod 7) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point := ![1, 2, 3]
  point_injective := by decide
  point_nonzero := by decide

/-- `(3, 4)` Shamir parameters over `ZMod 11` with points `1, 2, 3, 4`. -/
@[expose] def shamir34 : Shamir.Params (ZMod 11) (Fin 4) where
  threshold := 2
  threshold_lt_card := by decide
  point := ![1, 2, 3, 4]
  point_injective := by decide
  point_nonzero := by decide

/-- External-client witness calling `authReconstruct_forge_eq` directly: over `ZMod 11`, an
unauthorized two-party coalition `T = {0, 2}` inside `S = {0, 2, 3}` combines secret shifts `2` and
`3` so that the exposed `forgeSecretShift` evaluates to `5 ≠ 0`, yielding exact acceptance
probability `1 / 11`. -/
theorem auth34_two_cheater_forge_prob_eq :
    let T : Finset (Fin 4) := {0, 2}
    let S : Finset (Fin 4) := {0, 2, 3}
    let forge : (↥T → AuthShare (ZMod 11) 1) → (↥T → AuthShare (ZMod 11) 1) := fun σ_T i =>
      if i.val = 0 then
        ⟨tompaWollForge shamir34 S ⟨0, by decide⟩ 2 (σ_T i).secretShare,
          (σ_T i).keyShare, (σ_T i).tagShare⟩
      else
        ⟨tompaWollForge shamir34 S ⟨2, by decide⟩ 3 (σ_T i).secretShare,
          (σ_T i).keyShare, (σ_T i).tagShare⟩
    ((authGen shamir34 1).map fun r =>
        (authReconstruct shamir34 1 S
          (submitForgedShares T S (authShare shamir34 1 r 4)
            (forge fun i : ↥T => authShare shamir34 1 r 4 i.val))).isSome) true =
      (11 : ENNReal)⁻¹ := by
  intro T S forge
  refine (authReconstruct_forge_eq shamir34 1 T S (by decide)
    (by simp only [Shamir.authorized]; decide) 4 forge fun σ_T => ?_).trans (by simp)
  let c0 : ↥S := ⟨0, by decide⟩
  let c2 : ↥S := ⟨2, by decide⟩
  have hfun :
      (fun i : ↥S =>
        if hi : i.val ∈ T then (forge σ_T ⟨i.val, hi⟩ - σ_T ⟨i.val, hi⟩).secretShare else 0) =
        Pi.single c0 (2 * (shamirLagrangeWeight shamir34 S c0)⁻¹) +
          Pi.single c2 (3 * (shamirLagrangeWeight shamir34 S c2)⁻¹) := by
    ext ⟨i, hiS⟩
    fin_cases i
    · simp [T, c0, c2, forge, tompaWollForge]
    · simp [S] at hiS
    · simp [T, c0, c2, forge, tompaWollForge]
    · simp [T, c0, c2]
  have hshift : forgeSecretShift shamir34 1 T S σ_T (forge σ_T) = (5 : ZMod 11) := by
    unfold forgeSecretShift
    rw [hfun, Shamir.reconstruct_add]
    change Shamir.Polynomial.reconstruct (fun i : ↥S => shamir34.point i.val)
          (Pi.single c0 (2 * (shamirLagrangeWeight shamir34 S c0)⁻¹)) +
        Shamir.Polynomial.reconstruct (fun i : ↥S => shamir34.point i.val)
          (Pi.single c2 (3 * (shamirLagrangeWeight shamir34 S c2)⁻¹)) = 5
    rw [Shamir.Polynomial.reconstruct_single, Shamir.Polynomial.reconstruct_single,
      ← shamirLagrangeWeight_eq, ← shamirLagrangeWeight_eq,
      mul_assoc, inv_mul_cancel₀ (shamirLagrangeWeight_ne_zero shamir34 S c0), mul_one,
      mul_assoc, inv_mul_cancel₀ (shamirLagrangeWeight_ne_zero shamir34 S c2), mul_one]
    decide
  rw [hshift]
  decide

/-! ### Negative and boundary witnesses -/

/-- Boundary witness: tampering only `keyShare` and `tagShare` with zero secret shift
(`Δs = 0`, `Δk = 2`, `Δh = s * Δk`) passes verification while preserving the true secret `s`. -/
theorem zero_secret_shift_accepts_true_secret (r : AuthRandomness shamir23 1) :
    let T : Finset (Fin 3) := {0}
    let S : Finset (Fin 3) := {0, 1}
    let σHonest := authShare shamir23 1 r 3
    let forged_T : ↥T → AuthShare (ZMod 7) 1 := fun i =>
      let wInv := (shamirLagrangeWeight shamir23 S ⟨0, by decide⟩)⁻¹
      ⟨(σHonest i.val).secretShare,
        fun j => (σHonest i.val).keyShare j + (2 : ZMod 7) * wInv,
        fun j => (σHonest i.val).tagShare j + (6 : ZMod 7) * wInv⟩
    authReconstruct shamir23 1 S (submitForgedShares T S σHonest forged_T) = some 3 := by
  classical
  intro T S σHonest forged_T
  let c : ↥S := ⟨0, by decide⟩
  have hsEq :
      Shamir.reconstruct shamir23 S
          (fun i : ↥S => (submitForgedShares T S σHonest forged_T i).secretShare) = 3 := by
    have hfun :
        (fun i : ↥S => (submitForgedShares T S σHonest forged_T i).secretShare) =
          fun i : ↥S => (σHonest i.val).secretShare := by
      ext i
      dsimp only [submitForgedShares, forged_T]
      split_ifs <;> rfl
    rw [hfun]
    exact Shamir.reconstruct_share_eq_secret shamir23 r.secretCoeffs 3
      (by simp only [Shamir.authorized]; decide)
  have hkEq (j : Fin 1) :
      Shamir.reconstruct shamir23 S
          (fun i : ↥S => (submitForgedShares T S σHonest forged_T i).keyShare j) =
        r.macKeys j + 2 := by
    have hfun :
        (fun i : ↥S => (submitForgedShares T S σHonest forged_T i).keyShare j) =
          Function.update (fun i : ↥S => (σHonest i.val).keyShare j) c
            (tompaWollForge shamir23 S c 2 ((σHonest c.val).keyShare j)) := by
      ext i
      dsimp only [submitForgedShares, forged_T]
      by_cases hi : i = c
      · subst hi
        have hic : c.val ∈ T := by simp [T, c]
        rw [dite_eq_left hic, Function.update_self]
        rfl
      · have hnotin : i.val ∉ T := by
          intro him
          exact hi (Subtype.ext (Finset.mem_singleton.mp him))
        rw [dite_eq_right hnotin, Function.update_of_ne hi]
    rw [hfun, reconstruct_tompaWollForge_eq]
    dsimp only [σHonest, authShare]
    rw [Shamir.reconstruct_share_eq_secret shamir23 (r.keyCoeffs j) (r.macKeys j) (s := S)
      (by simp only [Shamir.authorized]; decide)]
  have htEq (j : Fin 1) :
      Shamir.reconstruct shamir23 S
          (fun i : ↥S => (submitForgedShares T S σHonest forged_T i).tagShare j) =
        r.macKeys j * 3 + 6 := by
    have hfun :
        (fun i : ↥S => (submitForgedShares T S σHonest forged_T i).tagShare j) =
          Function.update (fun i : ↥S => (σHonest i.val).tagShare j) c
            (tompaWollForge shamir23 S c 6 ((σHonest c.val).tagShare j)) := by
      ext i
      dsimp only [submitForgedShares, forged_T]
      by_cases hi : i = c
      · subst hi
        have hic : c.val ∈ T := by simp [T, c]
        rw [dite_eq_left hic, Function.update_self]
        rfl
      · have hnotin : i.val ∉ T := by
          intro him
          exact hi (Subtype.ext (Finset.mem_singleton.mp him))
        rw [dite_eq_right hnotin, Function.update_of_ne hi]
    rw [hfun, reconstruct_tompaWollForge_eq]
    dsimp only [σHonest, authShare]
    rw [Shamir.reconstruct_share_eq_secret shamir23 (r.tagCoeffs j) (r.macKeys j * 3) (s := S)
      (by simp only [Shamir.authorized]; decide)]
  have hv : authVerify shamir23 1 S (submitForgedShares T S σHonest forged_T) := by
    intro j
    rw [htEq j, hkEq j, hsEq]
    ring
  simp [authReconstruct, hv, hsEq]

/-- Negative witness: for `r.macKeys = ![2]` over `ZMod 7`, applying `tompaWollForge` with
`delta = 2` while leaving `keyShare` and `tagShare` untouched causes `authReconstruct` to reject
(`none`). -/
theorem naive_tompaWoll_rejected_concrete :
    let r : AuthRandomness shamir23 1 := ⟨![4], ![2], fun _ => ![1], fun _ => ![5]⟩
    let S : Finset (Fin 3) := {0, 1}
    let T : Finset (Fin 3) := {0}
    let σHonest := authShare shamir23 1 r 3
    let forged_T : ↥T → AuthShare (ZMod 7) 1 := fun i =>
      ⟨tompaWollForge shamir23 S ⟨0, by decide⟩ 2 (σHonest i.val).secretShare,
        (σHonest i.val).keyShare, (σHonest i.val).tagShare⟩
    authReconstruct shamir23 1 S (submitForgedShares T S σHonest forged_T) = none := by
  classical
  intro r S T σHonest forged_T
  have hsEq :
      Shamir.reconstruct shamir23 S
          (fun i : ↥S => (submitForgedShares T S σHonest forged_T i).secretShare) = 5 := by
    have hfun :
        (fun i : ↥S => (submitForgedShares T S σHonest forged_T i).secretShare) =
          Function.update (fun i : ↥S => (σHonest i.val).secretShare) ⟨0, by decide⟩
            (tompaWollForge shamir23 S ⟨0, by decide⟩ 2 ((σHonest 0).secretShare)) := by
      ext i
      dsimp only [submitForgedShares, forged_T]
      by_cases hi : i = ⟨0, by decide⟩
      · subst hi
        have hit : (0 : Fin 3) ∈ T := by simp [T]
        rw [dite_eq_left hit, Function.update_self]
      · have hnotin : i.val ∉ T := by
          intro him
          exact hi (Subtype.ext (Finset.mem_singleton.mp him))
        rw [dite_eq_right hnotin, Function.update_of_ne hi]
    rw [hfun]
    exact reconstruct_tompaWollForge_share shamir23 r.secretCoeffs 3 2 (S := S)
      (by simp only [Shamir.authorized]; decide) ⟨0, by decide⟩
  have hkEq :
      Shamir.reconstruct shamir23 S
          (fun i : ↥S => (submitForgedShares T S σHonest forged_T i).keyShare 0) = 2 := by
    have hfun :
        (fun i : ↥S => (submitForgedShares T S σHonest forged_T i).keyShare 0) =
          fun i : ↥S => (σHonest i.val).keyShare 0 := by
      ext i
      dsimp only [submitForgedShares, forged_T]
      split_ifs <;> rfl
    rw [hfun]
    exact Shamir.reconstruct_share_eq_secret shamir23 (r.keyCoeffs 0) (r.macKeys 0) (s := S)
      (by simp only [Shamir.authorized]; decide)
  have htEq :
      Shamir.reconstruct shamir23 S
          (fun i : ↥S => (submitForgedShares T S σHonest forged_T i).tagShare 0) = 6 := by
    have hfun :
        (fun i : ↥S => (submitForgedShares T S σHonest forged_T i).tagShare 0) =
          fun i : ↥S => (σHonest i.val).tagShare 0 := by
      ext i
      dsimp only [submitForgedShares, forged_T]
      split_ifs <;> rfl
    rw [hfun]
    exact Shamir.reconstruct_share_eq_secret shamir23 (r.tagCoeffs 0) (r.macKeys 0 * 3) (s := S)
      (by simp only [Shamir.authorized]; decide)
  have hnot : ¬ authVerify shamir23 1 S (submitForgedShares T S σHonest forged_T) := by
    intro hv
    have h0 := hv 0
    rw [htEq, hkEq, hsEq] at h0
    revert h0
    decide
  simp [authReconstruct, hnot]

end CslibFrontierTests.Crypto.TompaWoll
