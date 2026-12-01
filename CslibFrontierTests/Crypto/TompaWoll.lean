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
- deterministic secret shifting via `tompaWollForge`,
- completeness and exact `t`-threshold privacy for `AuthShamir` (`m = 1` and `m = 2` keys),
- exact `1 / 7`, `1 / 11`, and `1 / 49` adaptive cheating-detection bounds,
- negative witnesses for silent `Δ_s = 0` tampering vs rejected `Δ_s ≠ 0` Tompa–Woll forgery.
-/

public section

namespace CslibFrontierTests.Crypto.TompaWoll

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped ENNReal

instance : Fact (Nat.Prime 7) := ⟨by decide⟩
instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ### `(2, 3)` Shamir parameters over `ZMod 7` -/

/-- `(2, 3)` Shamir parameters over `ZMod 7` with points `1, 2, 3`. -/
@[expose] def shamir23 : Shamir.Params (ZMod 7) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point := ![1, 2, 3]
  point_injective := by decide
  point_nonzero := by decide

theorem tompaWoll_shift_23 (r : Shamir.Randomness shamir23) :
    Shamir.reconstruct shamir23 ({0, 1} : Finset (Fin 3))
        (Function.update (fun i : ↥({0, 1} : Finset (Fin 3)) => Shamir.share shamir23 r 3 i.val)
          ⟨0, by decide⟩
          (tompaWollForge shamir23 ({0, 1} : Finset (Fin 3)) ⟨0, by decide⟩ (5 - 3)
            (Shamir.share shamir23 r 3 0))) = 5 := by
  have h :=
    reconstruct_tompaWollForge_share shamir23 r 3 (5 - 3) (S := {0, 1})
      (by simp only [Shamir.authorized]; decide) ⟨0, by decide⟩
  simpa using h

theorem auth23_complete (r : AuthRandomness shamir23 1) (s : ZMod 7) :
    authReconstruct shamir23 1 {0, 2}
        (fun i : ↥({0, 2} : Finset (Fin 3)) => authShare shamir23 1 r s i.val) = some s :=
  authReconstruct_share_eq shamir23 1 r s (by simp only [Shamir.authorized]; decide)

theorem auth23_uniform_view (s : ZMod 7) :
    viewDistOf (authGen shamir23 1) (authShare shamir23 1) {1} s =
      PMF.uniformOfFintype (↥({1} : Finset (Fin 3)) → AuthShare (ZMod 7) 1) :=
  auth_viewDist_eq_uniform shamir23 1 {1} (by decide) s

theorem auth23_privacy :
    viewDistOf (authGen shamir23 1) (authShare shamir23 1) {1} 0 =
      viewDistOf (authGen shamir23 1) (authShare shamir23 1) {1} 5 :=
  auth_viewDist_eq shamir23 1 (by simp only [Shamir.authorized]; decide) 0 5

theorem auth23_tompaWoll_caught_prob
    (newKey newTag : (↥({0} : Finset (Fin 3)) → AuthShare (ZMod 7) 1) → Fin 1 → ZMod 7) :
    let T : Finset (Fin 3) := {0}
    let forge : (↥T → AuthShare (ZMod 7) 1) → (↥T → AuthShare (ZMod 7) 1) := fun σ_T i =>
      ⟨tompaWollForge shamir23 {0, 1} ⟨0, by decide⟩ 2 (σ_T i).secretShare,
        newKey σ_T, newTag σ_T⟩
    ((authGen shamir23 1).map fun r =>
        (authReconstruct shamir23 1 {0, 1}
          (submitForgedShares T {0, 1} (authShare shamir23 1 r 3)
            (forge fun i : ↥T => authShare shamir23 1 r 3 i.val))).isSome) true =
      (7 : ENNReal)⁻¹ := by
  have h :=
    authReconstruct_tompaWollForge_prob_eq shamir23 1 (by decide) (S := {0, 1})
      (by simp only [Shamir.authorized]; decide) ⟨0, by decide⟩ 3 2 (by decide) newKey newTag
  simpa using h

theorem auth23_m2_tompaWoll_caught_prob
    (newKey newTag : (↥({0} : Finset (Fin 3)) → AuthShare (ZMod 7) 2) → Fin 2 → ZMod 7) :
    let T : Finset (Fin 3) := {0}
    let forge : (↥T → AuthShare (ZMod 7) 2) → (↥T → AuthShare (ZMod 7) 2) := fun σ_T i =>
      ⟨tompaWollForge shamir23 {0, 1} ⟨0, by decide⟩ 2 (σ_T i).secretShare,
        newKey σ_T, newTag σ_T⟩
    ((authGen shamir23 2).map fun r =>
        (authReconstruct shamir23 2 {0, 1}
          (submitForgedShares T {0, 1} (authShare shamir23 2 r 3)
            (forge fun i : ↥T => authShare shamir23 2 r 3 i.val))).isSome) true =
      (49 : ENNReal)⁻¹ := by
  have h :=
    authReconstruct_tompaWollForge_prob_eq shamir23 2 (by decide) (S := {0, 1})
      (by simp only [Shamir.authorized]; decide) ⟨0, by decide⟩ 3 2 (by decide) newKey newTag
  simpa [show ((7 : ENNReal) ^ 2) = 49 by norm_num] using h

theorem auth23_adaptive_le (s : ZMod 7)
    (forge : (↥({1} : Finset (Fin 3)) → AuthShare (ZMod 7) 1) →
      (↥({1} : Finset (Fin 3)) → AuthShare (ZMod 7) 1)) :
    ((authGen shamir23 1).map fun r =>
        (authReconstruct shamir23 1 {0, 1}
            (submitForgedShares {1} {0, 1} (authShare shamir23 1 r s)
              (forge fun i : ↥({1} : Finset (Fin 3)) => authShare shamir23 1 r s i.val))).any
          (fun s' => decide (s' ≠ s))) true ≤
      (7 : ENNReal)⁻¹ := by
  have h := authReconstruct_forge_le shamir23 1 {1} {0, 1} (by decide)
    (by simp only [Shamir.authorized]; decide) s forge
  simpa using h

/-! ### `(3, 4)` Shamir parameters over `ZMod 11` -/

/-- `(3, 4)` Shamir parameters over `ZMod 11` with points `1, 2, 3, 4`. -/
@[expose] def shamir34 : Shamir.Params (ZMod 11) (Fin 4) where
  threshold := 2
  threshold_lt_card := by decide
  point := ![1, 2, 3, 4]
  point_injective := by decide
  point_nonzero := by decide

theorem tompaWoll_shift_34 (r : Shamir.Randomness shamir34) :
    Shamir.reconstruct shamir34 ({0, 2, 3} : Finset (Fin 4))
        (Function.update
          (fun i : ↥({0, 2, 3} : Finset (Fin 4)) => Shamir.share shamir34 r 4 i.val)
          ⟨2, by decide⟩
          (tompaWollForge shamir34 ({0, 2, 3} : Finset (Fin 4)) ⟨2, by decide⟩ 5
            (Shamir.share shamir34 r 4 2))) = 9 := by
  have h :=
    reconstruct_tompaWollForge_share shamir34 r 4 5 (S := {0, 2, 3})
      (by simp only [Shamir.authorized]; decide) ⟨2, by decide⟩
  simpa [show (4 + 5 : ZMod 11) = 9 by decide] using h

theorem auth34_complete (r : AuthRandomness shamir34 2) (s : ZMod 11) :
    authReconstruct shamir34 2 {0, 1, 3}
        (fun i : ↥({0, 1, 3} : Finset (Fin 4)) => authShare shamir34 2 r s i.val) = some s :=
  authReconstruct_share_eq shamir34 2 r s (by simp only [Shamir.authorized]; decide)

theorem auth34_uniform_view (s : ZMod 11) :
    viewDistOf (authGen shamir34 2) (authShare shamir34 2) {0, 2} s =
      PMF.uniformOfFintype (↥({0, 2} : Finset (Fin 4)) → AuthShare (ZMod 11) 2) :=
  auth_viewDist_eq_uniform shamir34 2 {0, 2} (by decide) s

theorem auth34_tompaWoll_caught_prob
    (newKey newTag : (↥({2} : Finset (Fin 4)) → AuthShare (ZMod 11) 1) → Fin 1 → ZMod 11) :
    let T : Finset (Fin 4) := {2}
    let forge : (↥T → AuthShare (ZMod 11) 1) → (↥T → AuthShare (ZMod 11) 1) := fun σ_T i =>
      ⟨tompaWollForge shamir34 {0, 2, 3} ⟨2, by decide⟩ 5 (σ_T i).secretShare,
        newKey σ_T, newTag σ_T⟩
    ((authGen shamir34 1).map fun r =>
        (authReconstruct shamir34 1 {0, 2, 3}
          (submitForgedShares T {0, 2, 3} (authShare shamir34 1 r 4)
            (forge fun i : ↥T => authShare shamir34 1 r 4 i.val))).isSome) true =
      (11 : ENNReal)⁻¹ := by
  have h :=
    authReconstruct_tompaWollForge_prob_eq shamir34 1 (by decide) (S := {0, 2, 3})
      (by simp only [Shamir.authorized]; decide) ⟨2, by decide⟩ 4 5 (by decide) newKey newTag
  simpa using h

/-! ### Negative and boundary witnesses -/

/-- Boundary witness: tampering only `keyShare` and `tagShare` with zero secret shift
(`Δs = 0`, `Δk = 3`, `Δh = s * Δk`) passes verification while preserving the true secret `s`. -/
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
