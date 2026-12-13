/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.ICPAuthenticatedShamir
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Concrete Witnesses for Honest-Dealer ICP-Authenticated Robust Shamir Sharing

Non-redundant finite witnesses for `CslibFrontier/Crypto/Protocols/MPC/ICPAuthenticatedShamir.lean`:

1. **`icAuthWitness5_forgery_satisfiability_and_rejection` (`ZMod 5`, `n = 3, t = 1`, `C = {0}`):**
   - Honest party acceptance (`icAuthAccepted ... 1 = true` and `2 = true`) alongside a concrete
     failing forgery when `b (0, 1) = 2` (rejected by verifier `1`, recovering exact `s = 0`).
   - Concrete **cheating-event satisfiability witness**: when unit keys satisfy `b (0, 1) = 1`
     and `b (0, 2) = 1`, party `0` shifts its share from `0` to `1` with mask `-1`, passing both
     honest verifiers and forcing `icAuthReconstruct` to output a nonzero secret (`≠ 0`) on a
     supported outcome of `icAuthAuthRun`.
2. **`icAuthWitness13_sound_lt_one` (`ZMod 13`, `n = 5, t = 2`, `2 * t + 1 ≤ n < 3 * t + 1`):**
   - Evaluates `icAuth_reconstruct_sound_le` to a concrete `< 1` regime (`≤ 6 / 12 = 1 / 2 < 1`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCICPAuthenticatedShamir

open Cslib.Crypto.Protocols.MPC.ICSignature
open Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir
open Cslib.Crypto.Protocols.SecretSharing

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- Explicit 3-party, threshold-1 Shamir parameters over `ZMod 5` (`2 * 1 + 1 ≤ 3 < 3 * 1 + 1`). -/
def icAuthParams5 : Shamir.Params (ZMod 5) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 5)
  point_injective := by decide
  point_nonzero := by decide

/-- Explicit 5-party, threshold-2 Shamir parameters over `ZMod 13` (`2 * 2 + 1 ≤ 5 < 3 * 2 + 1`). -/
def icAuthParams13 : Shamir.Params (ZMod 13) (Fin 5) where
  threshold := 2
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 13)
  point_injective := by decide
  point_nonzero := by decide

/-- Concrete cheating-event satisfiability and rejection boundary witness over `ZMod 5`
(`n = 3, t = 1`, corrupt coalition `C = {0}`, secret `s = 0`):
- With `bBad (0, 1) = 2`, party `0`'s shift forgery fails honest verifier `1`
  (`icAuthAccepted = false`) and `icAuthReconstruct` recovers the exact secret `0`.
- With `bGood _ = 1`, party `0`'s shift forgery fools both honest verifiers `1, 2`
  (`icAuthAccepted = true`) and yields a supported output of `icAuthAuthRun` strictly different from
  the dealt secret `0`. -/
theorem icAuthWitness5_forgery_satisfiability_and_rejection :
    let C : Finset (Fin 3) := {0}
    let sh : Fin 3 → ZMod 5 := Shamir.share icAuthParams5 0 0
    let y : Fin 3 → Fin 3 → ZMod 5 := 0
    let bGood : Fin 3 × Fin 3 → (ZMod 5)ˣ := fun _ => 1
    let u2 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
    let bBad : Fin 3 × Fin 3 → (ZMod 5)ˣ := fun ij => if ij.1 = 0 ∧ ij.2 = 1 then u2 else 1
    let adv : ICAuthAdversary (ZMod 5) 3 C :=
      { forgeSigs := fun _ _ _ => ⟨1, fun _ => -1⟩
        forgeVotes := fun _ _ _ _ => false }
    let stGood := icAuthStateOf sh y bGood
    let stBad := icAuthStateOf sh y bBad
    icAuthAccepted icAuthParams5 (icAuthVotes C adv stBad) 1 = true ∧
      icAuthAccepted icAuthParams5 (icAuthVotes C adv stBad) 0 = false ∧
      icAuthReconstruct icAuthParams5 (icAuthVotes C adv stBad) (icAuthOpenSigs C adv stBad) = 0 ∧
      icAuthAccepted icAuthParams5 (icAuthVotes C adv stGood) 0 = true ∧
      icAuthReconstruct icAuthParams5 (icAuthVotes C adv stGood) (icAuthOpenSigs C adv stGood) ≠ 0 ∧
      ∃ s' ∈ (icAuthAuthRun icAuthParams5 C adv 0 0).support, s' ≠ 0 := by
  intro C sh y bGood u2 bBad adv stGood stBad
  have hBad1 : icAuthAccepted icAuthParams5 (icAuthVotes C adv stBad) 1 = true :=
    icAuth_honest_always_accepted icAuthParams5 (by decide) C (by decide) adv sh y bBad
      (by decide)
  have hBad2 : icAuthAccepted icAuthParams5 (icAuthVotes C adv stBad) 2 = true :=
    icAuth_honest_always_accepted icAuthParams5 (by decide) C (by decide) adv sh y bBad
      (by decide)
  have hBad0 : icAuthAccepted icAuthParams5 (icAuthVotes C adv stBad) 0 = false := by
    have hv : Finset.univ.filter (fun j => icAuthVotes C adv stBad j 0 = true) = {2} := by
      have hsh0 : sh 0 = 0 := by simp [sh]
      have hj1 : icAuthVotes C adv stBad 1 0 = false := by
        suffices (1 : ZMod 5) + -2 ≠ 0 by
          simpa [icAuthVotes, icAuthOpenSigs, icAuthStateOf, CheckVec.Verify, C, adv, stBad,
            bBad, u2, hsh0, y] using this
        decide
      ext j
      fin_cases j
      · simp [Finset.mem_filter, icAuthVotes, C, adv]
      · simp [Finset.mem_filter, hj1]
      · simp [Finset.mem_filter, icAuthVotes, icAuthOpenSigs, icAuthStateOf, CheckVec.Verify, C,
          adv, stBad, bBad, sh, y]
    simp [icAuthAccepted, icAuthParams5, hv]
  have hBadSet : icAuthAcceptedSet icAuthParams5 (icAuthVotes C adv stBad) = {1, 2} := by
    ext j
    fin_cases j <;> simp [icAuthAcceptedSet, hBad0, hBad1, hBad2]
  have hRecBad :
      icAuthReconstruct icAuthParams5 (icAuthVotes C adv stBad)
        (icAuthOpenSigs C adv stBad) = 0 := by
    rw [icAuthReconstruct]
    have hauth : Shamir.authorized icAuthParams5
        (icAuthAcceptedSet icAuthParams5 (icAuthVotes C adv stBad)) := by
      rw [hBadSet]
      change icAuthParams5.threshold + 1 ≤ ({1, 2} : Finset (Fin 3)).card
      simp only [icAuthParams5]
      decide
    have hopen :
        (fun i : icAuthAcceptedSet icAuthParams5 (icAuthVotes C adv stBad) =>
            (icAuthOpenSigs C adv stBad i.val).val) =
          fun i => Shamir.share icAuthParams5 0 0 i.val := by
      ext ⟨i, hi⟩
      have hi0 : i ∉ C := by
        rw [hBadSet] at hi
        fin_cases i <;> simp_all [C]
      simp [icAuthOpenSigs, stBad, icAuthStateOf, sh, hi0]
    rw [hopen]
    exact Shamir.reconstruct_share_eq_secret icAuthParams5 0 0 hauth
  have hGood0 : icAuthAccepted icAuthParams5 (icAuthVotes C adv stGood) 0 = true := by
    have hsub : ({1, 2} : Finset (Fin 3)) ⊆
        Finset.univ.filter (fun j => icAuthVotes C adv stGood j 0 = true) := by
      intro j hj
      fin_cases j <;>
        simp_all [icAuthVotes, icAuthOpenSigs, icAuthStateOf, CheckVec.Verify, C, adv, stGood,
          bGood, sh, y]
    have hcard : ({1, 2} : Finset (Fin 3)).card ≤
        (Finset.univ.filter (fun j => icAuthVotes C adv stGood j 0 = true)).card :=
      Finset.card_le_card hsub
    have h12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    rw [h12] at hcard
    dsimp only [icAuthAccepted, icAuthParams5]
    exact decide_eq_true hcard
  have hGood1 : icAuthAccepted icAuthParams5 (icAuthVotes C adv stGood) 1 = true :=
    icAuth_honest_always_accepted icAuthParams5 (by decide) C (by decide) adv sh y bGood (by decide)
  have hGood2 : icAuthAccepted icAuthParams5 (icAuthVotes C adv stGood) 2 = true :=
    icAuth_honest_always_accepted icAuthParams5 (by decide) C (by decide) adv sh y bGood (by decide)
  have hGoodSet : icAuthAcceptedSet icAuthParams5 (icAuthVotes C adv stGood) = Finset.univ := by
    ext j
    fin_cases j <;> simp [icAuthAcceptedSet, hGood0, hGood1, hGood2]
  have hRecGood :
      icAuthReconstruct icAuthParams5 (icAuthVotes C adv stGood)
        (icAuthOpenSigs C adv stGood) ≠ 0 := by
    rw [icAuthReconstruct]
    let S := icAuthAcceptedSet icAuthParams5 (icAuthVotes C adv stGood)
    let i0 : S := ⟨0, by dsimp only [S]; rw [hGoodSet]; exact Finset.mem_univ 0⟩
    have hopen :
        (fun i : S => (icAuthOpenSigs C adv stGood i.val).val) = Pi.single i0 (1 : ZMod 5) := by
      ext ⟨i, hi⟩
      fin_cases i
      · simp [icAuthOpenSigs, adv, C, i0]
      · simp [icAuthOpenSigs, stGood, icAuthStateOf, C, sh, i0]
      · simp [icAuthOpenSigs, stGood, icAuthStateOf, C, sh, i0]
    change Shamir.reconstruct icAuthParams5 S
        (fun i : S => (icAuthOpenSigs C adv stGood i.val).val) ≠ 0
    rw [hopen, Shamir.reconstruct, Shamir.Polynomial.reconstruct_single, one_mul]
    exact Shamir.Polynomial.lagrangeWeightAtZero_ne_zero
      (fun a b hab => Subtype.ext (icAuthParams5.point_injective hab))
      (fun a => icAuthParams5.point_nonzero a.val) i0
  refine ⟨hBad1, hBad0, hRecBad, hGood0, hRecGood,
    icAuthReconstruct icAuthParams5 (icAuthVotes C adv stGood) (icAuthOpenSigs C adv stGood), ?_,
    hRecGood⟩
  rw [icAuthAuthRun, icAuthVectors, PMF.map_comp, PMF.mem_support_map_iff]
  refine ⟨(y, bGood), (PMF.mem_support_iff _ _).mpr ?_, rfl⟩
  rw [Cslib.Probability.PMF.uniformOfFintype_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Concrete `n = 5, t = 2` soundness bound evaluation over `ZMod 13` (`|Fˣ| = 12`):
failure probability is `≤ 6 / 12 = 1 / 2 < 1` (strictly in the non-vacuous `< 1` regime). -/
theorem icAuthWitness13_sound_lt_one (C : Finset (Fin 5)) (hC : C.card ≤ 2)
    (adv : ICAuthAdversary (ZMod 13) 5 C) (s : ZMod 13) :
    ((icAuthRun icAuthParams13 C adv s).toOuterMeasure {s' | s' ≠ s}).toReal ≤ (1 : ℝ) / 2 := by
  have h := icAuth_reconstruct_sound_le icAuthParams13 (by decide) C hC adv s
  rw [ZMod.card 13] at h
  change _ ≤ ((2 * (5 - 2) : ℕ) : ℝ) / ((13 : ℝ) - 1) at h
  exact h.trans (by norm_num)

end CslibFrontierTests.Crypto.MPCICPAuthenticatedShamir
