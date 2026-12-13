/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Feldman
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen
import CslibFrontier.Crypto.Protocols.SecretSharing.TompaWoll
import Mathlib.Algebra.Field.ZMod

/-!
# Verifiable secret sharing and Tompa-Woll cheating tests
-/

set_option linter.privateModule false

/-!
## Concrete Tests and Counterexamples for Feldman and Pedersen VSS

Exercises `Feldman` and `Pedersen` on `(n = 4, t = 2)` Shamir sharing over `ZMod 7` (with
evaluation points `1, 2, 3, 4` and group `ZMod 7`, generator `g = 2`,
Pedersen base `h = 5 = 6 * 2`):

1. **Feldman VSS (`q = 7, t = 2, n = 4`):** honest share verification, rejecting a tampered share,
   unique degree-`≤ 2` polynomial extraction from `3` verified shares (`J = {0, 1, 2}`), and
   cross-coalition consistency between `{0, 1, 2}` and `{1, 2, 3}`.
2. **Pedersen VSS (`q = 7, t = 2, n = 4`):** honest share verification, rejecting a tampered share,
   the honest dealing as a `Pedersen.Dealing` restricted to a coalition,
   perfect hiding across distinct secrets (`a₀ = 3` vs `a₁ = 5`) for an unauthorized coalition
   `I = {0, 2}` (`|I| = 2 ≤ 2`), and explicit discrete-log extraction `extractDLog = 6`
   (`6 • 2 = 5` in `ZMod 7`) from two inconsistent authorized share sets opening to `3 ≠ 5`.
3. **Boundary / necessity check (`g = 0`):** shows why `g ≠ 0` is needed for Feldman polynomial
   uniqueness (`2 ≠ 3` both verify when `g = 0`).
-/
namespace CslibFrontierTests.Crypto.VSS

open Finset Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def params4 : Params (ZMod 7) (Fin 4) where
  threshold := 2
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 7)
  point_injective := by decide
  point_nonzero := by decide

private def g7 : ZMod 7 := 2
private def h7 : ZMod 7 := 5 -- `6 • 2 = 5 (mod 7)`

private def ra7 : Randomness params4 := ![1, 4] -- `f(X) = 3 + X + 4 X^2`
private def rb7 : Randomness params4 := ![2, 3] -- `g_poly(X) = 1 + 2 X + 3 X^2`

/-! ### 1. Feldman VSS checks -/

private def feldC : Fin 3 → ZMod 7 := Feldman.commit params4 g7 ra7 3

example (i : Fin 4) : Feldman.verifyShare params4 g7 feldC i (share params4 ra7 3 i) :=
  Feldman.verifyShare_commit params4 g7 ra7 3 i

example : ¬ Feldman.verifyShare params4 g7 feldC 0 (share params4 ra7 3 0 + 1) := by
  have hv := Feldman.verifyShare_commit params4 g7 ra7 3 0
  intro hbad
  have heq : (share params4 ra7 3 0 + 1) • g7 = share params4 ra7 3 0 • g7 :=
    hbad.trans hv.symm
  have h0 : (1 : ZMod 7) • g7 = 0 := by
    apply add_left_cancel (a := share params4 ra7 3 0 • g7)
    rw [← add_smul, add_zero, heq]
  exact absurd h0 (by decide)

example :
    ∃! f : _root_.Polynomial (ZMod 7),
      f.degree < (params4.threshold + 1 : WithBot ℕ) ∧
      feldC = Feldman.commitPoly params4.threshold g7 f ∧
      (∀ i : Fin 4, ∀ s : ZMod 7,
        Feldman.verifyShare params4 g7 feldC i s ↔ s = f.eval (params4.point i)) := by
  refine Feldman.existsUnique_poly_of_verified params4 (by decide : g7 ≠ 0) feldC
    (J := {0, 1, 2}) (by unfold authorized params4; decide)
    (fun j => share params4 ra7 3 j.val)
    (fun j => Feldman.verifyShare_commit params4 g7 ra7 3 j.val)

example :
    let J₁ : Finset (Fin 4) := {0, 1, 2}
    let J₂ : Finset (Fin 4) := {1, 2, 3}
    reconstruct params4 J₁ (fun j : J₁ => share params4 ra7 3 j.val) =
      reconstruct params4 J₂ (fun j : J₂ => share params4 ra7 3 j.val) :=
  Feldman.reconstruct_eq_of_verified params4 (by decide : g7 ≠ 0) feldC
    (by unfold authorized params4; decide) (by unfold authorized params4; decide)
    (fun j => share params4 ra7 3 j.val) (fun j => share params4 ra7 3 j.val)
    (fun j => Feldman.verifyShare_commit params4 g7 ra7 3 j.val)
    (fun j => Feldman.verifyShare_commit params4 g7 ra7 3 j.val)

/-! ### 2. Pedersen VSS checks: completeness, perfect hiding, and discrete-log extraction -/

private def pedC : Fin 3 → ZMod 7 := Pedersen.commit params4 g7 h7 ra7 3 rb7 1

example (i : Fin 4) :
    Pedersen.verifyShare params4 g7 h7 pedC i (share params4 ra7 3 i) (share params4 rb7 1 i) :=
  Pedersen.verifyShare_commit params4 g7 h7 ra7 3 rb7 1 i

/- The honest dealing as a `Pedersen.Dealing`; restricting it to the coalition `{0, 2}` keeps the
commitments and each member's `Share`, which verifies through its named `value` and `blinding`. -/
private noncomputable def pedDealing :
    Pedersen.Dealing (ZMod 7) (ZMod 7) (Fin 4) params4.threshold where
  commitments := pedC
  shares i := ⟨share params4 ra7 3 i, share params4 rb7 1 i⟩

example (i : ({0, 2} : Finset (Fin 4))) :
    let d := pedDealing.restrict {0, 2}
    Pedersen.verifyShare params4 g7 h7 d.commitments i.val
      (d.shares i).value (d.shares i).blinding :=
  Pedersen.verifyShare_commit params4 g7 h7 ra7 3 rb7 1 i.val

example :
    ¬ Pedersen.verifyShare params4 g7 h7 pedC 1
      (share params4 ra7 3 1 + 1) (share params4 rb7 1 1) := by
  have hv := Pedersen.verifyShare_commit params4 g7 h7 ra7 3 rb7 1 1
  intro hbad
  have heq :
      (share params4 ra7 3 1 + 1) • g7 + share params4 rb7 1 1 • h7 =
        share params4 ra7 3 1 • g7 + share params4 rb7 1 1 • h7 :=
    hbad.trans hv.symm
  have heq' :
      (share params4 ra7 3 1 • g7 + share params4 rb7 1 1 • h7) + (1 : ZMod 7) • g7 =
        (share params4 ra7 3 1 • g7 + share params4 rb7 1 1 • h7) + 0 := by
    rw [add_zero]
    conv_rhs => rw [← heq, add_smul]
    abel
  have h0 : (1 : ZMod 7) • g7 = 0 := add_left_cancel heq'
  exact absurd h0 (by decide)

example :
    Pedersen.coalitionViewDist params4 g7 h7 ({0, 2} : Finset (Fin 4)) 3 =
      Pedersen.coalitionViewDist params4 g7 h7 ({0, 2} : Finset (Fin 4)) 5 :=
  Pedersen.coalitionViewDist_eq params4 ⟨6, by decide, by decide⟩ ({0, 2} : Finset (Fin 4))
    (by decide) 3 5

/- Two inconsistent authorized share sets opening to `3 ≠ 5` against `pedC` yield discrete-log
witness `6` solving `6 • g7 = h7` (`6 * 2 = 5 (mod 7)`).
Shifting the constant terms `a` by `+ 2` and `b` by `+ 2` (`2 • 2 + 2 • 5 = 14 ≡ 0`), while
keeping all non-constant coefficients `ra7, rb7` unchanged, yields `a₂ = 5, b₂ = 3` with
`(share ra7 5 x) • 2 + (share rb7 3 x) • 5 = (share ra7 3 x) • 2 + (share rb7 1 x) • 5`. -/
example :
    let J₁ : Finset (Fin 4) := {0, 1, 2}
    let J₂ : Finset (Fin 4) := {1, 2, 3}
    let σ₁ : J₁ → ZMod 7 := fun j => share params4 ra7 3 j.val
    let τ₁ : J₁ → ZMod 7 := fun j => share params4 rb7 1 j.val
    let σ₂ : J₂ → ZMod 7 := fun j => share params4 ra7 5 j.val
    let τ₂ : J₂ → ZMod 7 := fun j => share params4 rb7 3 j.val
    reconstruct params4 J₁ σ₁ ≠ reconstruct params4 J₂ σ₂ ∧
      Pedersen.extractDLog (reconstruct params4 J₁ σ₁) (reconstruct params4 J₁ τ₁)
        (reconstruct params4 J₂ σ₂) (reconstruct params4 J₂ τ₂) = 6 ∧
      Pedersen.extractDLog (reconstruct params4 J₁ σ₁) (reconstruct params4 J₁ τ₁)
        (reconstruct params4 J₂ σ₂) (reconstruct params4 J₂ τ₂) • g7 = h7 := by
  intro J₁ J₂ σ₁ τ₁ σ₂ τ₂
  have h1 : ∀ j : J₁, Pedersen.verifyShare params4 g7 h7 pedC j.val (σ₁ j) (τ₁ j) := fun j =>
    Pedersen.verifyShare_commit params4 g7 h7 ra7 3 rb7 1 j.val
  have h2 : ∀ j : J₂, Pedersen.verifyShare params4 g7 h7 pedC j.val (σ₂ j) (τ₂ j) := by
    intro j
    unfold Pedersen.verifyShare
    dsimp only [pedC]
    rw [Pedersen.evalCommit_commit]
    have hs : σ₂ j = share params4 ra7 3 j.val + 2 := by
      dsimp only [σ₂]
      rw [show (5 : ZMod 7) = 3 + 2 from rfl, share_add_const]
    have ht : τ₂ j = share params4 rb7 1 j.val + 2 := by
      dsimp only [τ₂]
      rw [show (3 : ZMod 7) = 1 + 2 from rfl, share_add_const]
    rw [hs, ht, add_smul, add_smul]
    have hzero : (2 : ZMod 7) • g7 + (2 : ZMod 7) • h7 = 0 := by decide
    calc share params4 ra7 3 j.val • g7 + (2 : ZMod 7) • g7 +
          (share params4 rb7 1 j.val • h7 + (2 : ZMod 7) • h7)
        = (share params4 ra7 3 j.val • g7 + share params4 rb7 1 j.val • h7) +
            ((2 : ZMod 7) • g7 + (2 : ZMod 7) • h7) := by abel
      _ = share params4 ra7 3 j.val • g7 + share params4 rb7 1 j.val • h7 := by
          rw [hzero, add_zero]
  have hr1 : reconstruct params4 J₁ σ₁ = 3 :=
    reconstruct_share_eq_secret params4 ra7 3 (by unfold authorized params4; decide)
  have hr2 : reconstruct params4 J₂ σ₂ = 5 :=
    reconstruct_share_eq_secret params4 ra7 5 (by unfold authorized params4; decide)
  have ht1 : reconstruct params4 J₁ τ₁ = 1 :=
    reconstruct_share_eq_secret params4 rb7 1 (by unfold authorized params4; decide)
  have ht2 : reconstruct params4 J₂ τ₂ = 3 :=
    reconstruct_share_eq_secret params4 rb7 3 (by unfold authorized params4; decide)
  have hne : reconstruct params4 J₁ σ₁ ≠ reconstruct params4 J₂ σ₂ := by
    rw [hr1, hr2]; decide
  have hex := Pedersen.extractDLog_smul_eq_of_reconstruct_ne params4 (by decide : g7 ≠ 0)
    pedC (by unfold authorized params4; decide) (by unfold authorized params4; decide)
    σ₁ τ₁ σ₂ τ₂ h1 h2 hne
  refine ⟨hne, ?_, hex.2⟩
  rw [hr1, hr2, ht1, ht2]
  unfold Pedersen.extractDLog
  rw [show (3 - 1 : ZMod 7)⁻¹ = (4 : ZMod 7) from inv_eq_of_mul_eq_one_right (by decide)]
  decide

/-! ### 3. Boundary check: `g ≠ 0` is necessary for Feldman share uniqueness -/

example :
    Feldman.verifyShare params4 (0 : ZMod 7) (fun _ => 0) 0 2 ∧
    Feldman.verifyShare params4 (0 : ZMod 7) (fun _ => 0) 0 3 ∧
    (2 : ZMod 7) ≠ 3 := by
  decide

end CslibFrontierTests.Crypto.VSS

/-!
## Tests for Tompa–Woll Attack and Cheating-Detectable Shamir Secret Sharing

Concrete `(2, 3)` (`ZMod 7`) and `(3, 4)` (`ZMod 11`) test witnesses covering:
- a multi-party coalition (`T = {0, 2}`) adaptive cheating-detection witness calling
  `authReconstruct_forge_eq` directly by unfolding `forgeSecretShift`,
- negative and boundary witnesses for silent `Δ_s = 0` tampering (`Δk = 2`) vs rejected `Δ_s ≠ 0`
  Tompa–Woll forgery.
-/

section

namespace CslibFrontierTests.Crypto.TompaWoll

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped ENNReal

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ### `(2, 3)` and `(3, 4)` Shamir parameters -/

/-- `(2, 3)` Shamir parameters over `ZMod 7` with points `1, 2, 3`. -/
def shamir23 : Shamir.Params (ZMod 7) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point := ![1, 2, 3]
  point_injective := by decide
  point_nonzero := by decide

/-- `(3, 4)` Shamir parameters over `ZMod 11` with points `1, 2, 3, 4`. -/
def shamir34 : Shamir.Params (ZMod 11) (Fin 4) where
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

end
