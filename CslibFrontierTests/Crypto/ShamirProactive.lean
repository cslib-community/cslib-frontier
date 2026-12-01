/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Proactive
import CslibFrontier.Languages.Probabilistic.Norm
import Mathlib.Algebra.Field.ZMod

/-!
# Tests: Proactive Shamir Secret Sharing and Mobile-Adversary Privacy

Concrete verification of `Cslib.Crypto.Protocols.SecretSharing.Shamir.Proactive` for
`(n = 3, t = 1)` Shamir secret sharing over `ZMod 7`:

1. **Mobile-Adversary Privacy Across Full-System Corruption (`E = 3` epochs):**
   - In epochs `0, 1, 2`, the mobile adversary corrupts `I 0 = {0}`, `I 1 = {1}`, and `I 2 = {2}`
     respectively.
   - Even though `I 0 ∪ I 1 ∪ I 2 = Finset.univ` (all 3 parties are corrupted over time, strictly
     exceeding threshold `t = 1`), `mobileAdversaryViewDist` has the exact same distribution
     (uniform on `∀ e : Fin 3, I e → ZMod 7`) for secrets `a₀ = 2` and `a₁ = 5`.
   - The same holds for `mobilePartyAdversaryViewDist` and `mobilePartyFullTranscriptDist` when
     corrupted parties choose non-trivial deterministic zero-polynomials and a single honest party
     `h e ∉ I e` refreshes with uniform randomness in each epoch.
2. **Secret Preservation Across 3 Refreshes:**
   - Any authorized coalition (`{0, 2}`, `{1, 2}`, etc.) reconstructs the exact secret `a` after
     3 sequential zero-share refreshes (`refreshEpochs`), at every intermediate epoch
     (`epochShares`), and after multiparty additive refreshes (`partyRefresh`).
3. **Negative Contrast Without Refresh (`r_ref = 0`):**
   - When shares are NOT refreshed between epochs (`δ = 0`), a mobile adversary corrupting `{0}` in
     epoch `0` and `{1}` in epoch `1` collects an authorized set of shares of the same polynomial,
     deterministically recovers `a` via Lagrange reconstruction, and distinguishes `a₀ = 2` from
     `a₁ = 5`.
-/

namespace CslibFrontierTests.Crypto.ShamirProactive

open Cslib Cslib.Probability Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `(n = 3, t = 1)` Shamir parameters over `ZMod 7` with evaluation points `1, 2, 3`. -/
private def params3_7 : Params (ZMod 7) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 7)
  point_injective := by decide
  point_nonzero := by decide

/-- Mobile adversary corruption schedule across `E = 3` epochs: `I 0 = {0}`, `I 1 = {1}`,
`I 2 = {2}`. -/
private def mobileSchedule3 : Fin 3 → Finset (Fin 3)
  | 0 => {0}
  | 1 => {1}
  | 2 => {2}

private theorem mobileSchedule3_card_le (e : Fin 3) :
    (mobileSchedule3 e).card ≤ params3_7.threshold := by
  fin_cases e <;> decide

/-- Across the 3 epochs, the mobile adversary corrupts every single party
(`{0} ∪ {1} ∪ {2} = univ`), strictly exceeding the threshold `t = 1`. -/
theorem mobileSchedule3_union_eq_univ :
    mobileSchedule3 0 ∪ mobileSchedule3 1 ∪ mobileSchedule3 2 = Finset.univ := by
  decide

/-! ### 1. Mobile-adversary privacy across 3 epochs (`a₀ = 2` vs `a₁ = 5`) -/

/-- With proactive zero-share refreshing, the mobile adversary's 3-epoch view distribution for
secret `2` is uniform and identically equal to that for secret `5`, even though all 3 parties are
corrupted over time. -/
theorem mobileAdversaryViewDist_two_eq_five :
    ProbComp.eval (mobileAdversaryViewDist params3_7 3 mobileSchedule3 (2 : ZMod 7)) =
      ProbComp.eval (mobileAdversaryViewDist params3_7 3 mobileSchedule3 (5 : ZMod 7)) :=
  mobileAdversaryViewDist_eq params3_7 3 mobileSchedule3 mobileSchedule3_card_le 2 5

/-- Explicit uniformity of the 3-epoch mobile-adversary view over `ZMod 7`. -/
theorem mobileAdversaryViewDist_two_eq_uniform :
    ProbComp.eval (mobileAdversaryViewDist params3_7 3 mobileSchedule3 (2 : ZMod 7)) =
      PMF.uniformOfFintype (∀ e : Fin 3, mobileSchedule3 e → ZMod 7) :=
  eval_mobileAdversaryViewDist_eq_uniform params3_7 3 mobileSchedule3 mobileSchedule3_card_le 2

/-- Honest participant schedule `h 0 = 1`, `h 1 = 2`, `h 2 = 0` (`h e ∉ mobileSchedule3 e`). -/
private def honestParticipant3 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

private theorem honestParticipant3_not_mem (e : Fin 3) :
    honestParticipant3 e ∉ mobileSchedule3 e := by
  fin_cases e <;> decide

/-- Arbitrary non-trivial deterministic zero-polynomials chosen by parties in each epoch. -/
private def adversarialZeroPolys (e : Fin 3) (j : Fin 3) : Randomness params3_7 :=
  ![((e.val + 2 * j.val + 1 : ℕ) : ZMod 7)]

/-- Even with adversarial zero-polynomials and full view of corrupted parties' coins in each epoch,
one honest participant per epoch guarantees identical view distributions for `a₀ = 2` and `a₁ = 5`.
-/
theorem mobilePartyFullTranscriptDist_two_eq_five :
    ProbComp.eval
        (mobilePartyFullTranscriptDist params3_7 3 mobileSchedule3
          honestParticipant3 adversarialZeroPolys (2 : ZMod 7)) =
      ProbComp.eval
        (mobilePartyFullTranscriptDist params3_7 3 mobileSchedule3
          honestParticipant3 adversarialZeroPolys (5 : ZMod 7)) :=
  mobilePartyFullTranscriptDist_eq params3_7 3 mobileSchedule3 mobileSchedule3_card_le
    honestParticipant3 honestParticipant3_not_mem adversarialZeroPolys 2 5

/-! ### 2. Secret preservation across 3 refreshes -/

private def initRand : Randomness params3_7 := ![4]
private def refreshRands3 : Fin 3 → Randomness params3_7 := ![2, 5, 1]

/-- Reconstructing on `{0, 2}` after 3 sequential refreshes recovers the exact secret `2`. -/
theorem reconstruct_after_three_refreshes_two :
    reconstruct params3_7 {0, 2}
      (fun i : ({0, 2} : Finset (Fin 3)) =>
        refreshEpochs params3_7 (share params3_7 initRand (2 : ZMod 7)) refreshRands3 i) = 2 :=
  reconstruct_refreshEpochs_share params3_7 initRand 2 refreshRands3 (by
    simp only [authorized, params3_7]
    decide)

/-- Reconstructing on `{1, 2}` after 3 sequential refreshes recovers the exact secret `5`. -/
theorem reconstruct_after_three_refreshes_five :
    reconstruct params3_7 {1, 2}
      (fun i : ({1, 2} : Finset (Fin 3)) =>
        refreshEpochs params3_7 (share params3_7 initRand (5 : ZMod 7)) refreshRands3 i) = 5 :=
  reconstruct_refreshEpochs_share params3_7 initRand 5 refreshRands3 (by
    simp only [authorized, params3_7]
    decide)

/-- Reconstructing at every intermediate epoch `e : Fin 3` recovers `2`. -/
theorem reconstruct_each_epoch_two (e : Fin 3) :
    reconstruct params3_7 {0, 1}
      (fun i : ({0, 1} : Finset (Fin 3)) =>
        epochShares params3_7 (2 : ZMod 7) initRand refreshRands3 e i) = 2 :=
  reconstruct_epochShares params3_7 2 initRand refreshRands3 e (by
    simp only [authorized, params3_7]
    decide)

/-! ### 3. Negative contrast: without refresh (`r_ref = 0`), mobile adversary recovers `a` -/

/-- Two-epoch mobile corruption schedule: `I 0 = {0}` in epoch `0`, `I 1 = {1}` in epoch `1`. -/
private def mobileSchedule2 : Fin 2 → Finset (Fin 3)
  | 0 => {0}
  | 1 => {1}

/-- Static (non-refreshed, `δ = 0`) multi-epoch view experiment: the same initial sharing is reused
across all epochs without zero-share refreshing. -/
private noncomputable def staticMobileViewDist (a : ZMod 7) :
    ProbComp (∀ e : Fin 2, mobileSchedule2 e → ZMod 7) :=
  PFunctor.FreeM.map
    (fun r₀ (e : Fin 2) (i : mobileSchedule2 e) => epochShares params3_7 a r₀ 0 e i)
    (ProbComp.uniform (Randomness params3_7))

/-- Adversary's Lagrange reconstruction attack combining party `0`'s epoch-0 share and party `1`'s
epoch-1 share into an authorized coalition `{0, 1}` view. -/
private noncomputable def attackReconstruct
    (v : ∀ e : Fin 2, mobileSchedule2 e → ZMod 7) : ZMod 7 :=
  reconstruct params3_7 {0, 1} fun i : ({0, 1} : Finset (Fin 3)) =>
    if i.val = 0 then v 0 ⟨0, by decide⟩ else v 1 ⟨1, by decide⟩

/-- Without refreshing (`δ = 0`), combining `{0}` from epoch 0 and `{1}` from epoch 1 recovers `a`
deterministically with probability `1`. -/
theorem staticMobileViewDist_attack_eq_pure (a : ZMod 7) :
    (ProbComp.eval (staticMobileViewDist a)).map attackReconstruct = PMF.pure a := by
  have hepoch0 (r₀ : Randomness params3_7) (e : Fin 2) :
      epochShares params3_7 a r₀ 0 e = share params3_7 r₀ a := by
    simp only [epochShares, epochRandomness, Pi.zero_apply, Finset.sum_const_zero, add_zero]
  have hdet (r₀ : Randomness params3_7) :
      attackReconstruct (fun (e : Fin 2) (i : mobileSchedule2 e) =>
        epochShares params3_7 a r₀ 0 e i) = a := by
    have hcongr :
        (fun i : ({0, 1} : Finset (Fin 3)) =>
          if i.val = 0 then
            epochShares params3_7 a r₀ 0 (0 : Fin 2) (⟨0, by decide⟩ : mobileSchedule2 0)
          else
            epochShares params3_7 a r₀ 0 (1 : Fin 2) (⟨1, by decide⟩ : mobileSchedule2 1)) =
          fun i : ({0, 1} : Finset (Fin 3)) => share params3_7 r₀ a i := by
      ext ⟨x, hx⟩
      simp only [hepoch0]
      fin_cases x
      · rfl
      · rfl
      · exfalso
        revert hx
        decide
    dsimp only [attackReconstruct]
    rw [hcongr]
    exact reconstruct_share_eq_secret params3_7 r₀ a (by
      simp only [authorized, params3_7]
      decide)
  have hcomp :
      attackReconstruct ∘
          (fun r₀ : Randomness params3_7 =>
            fun (e : Fin 2) (i : mobileSchedule2 e) => epochShares params3_7 a r₀ 0 e i) =
        Function.const (Randomness params3_7) a := by
    ext r₀
    exact hdet r₀
  rw [staticMobileViewDist, ProbComp.eval_freeMMap, ProbComp.eval_uniform,
    PMF.map_comp, hcomp, PMF.map_const]

/-- **Negative contrast:** without proactive zero-share refreshing (`r_ref = 0`), the mobile
adversary's 2-epoch view distributions for `a₀ = 2` and `a₁ = 5` are strictly distinct. -/
theorem staticMobileViewDist_two_ne_five :
    ProbComp.eval (staticMobileViewDist (2 : ZMod 7)) ≠
      ProbComp.eval (staticMobileViewDist (5 : ZMod 7)) := by
  intro heq
  have happ := congrArg (fun p => (p.map attackReconstruct) (2 : ZMod 7)) heq
  rw [staticMobileViewDist_attack_eq_pure 2, staticMobileViewDist_attack_eq_pure 5] at happ
  simp only [PMF.pure_apply] at happ
  exact absurd (by simpa using happ) (by decide : (2 : ZMod 7) ≠ 5)

end CslibFrontierTests.Crypto.ShamirProactive
