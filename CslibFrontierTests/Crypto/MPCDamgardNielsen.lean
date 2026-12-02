/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.DamgardNielsen
public import Mathlib.Algebra.Field.ZMod

/-!
# Concrete Tests for Damgård–Nielsen Double-Sharing and 1-Round Multiplication

Non-vacuous concrete evaluations and end-to-end protocol instantiations over `ZMod 7`
(`n = 3, t = 1`) and `ZMod 11` (`n = 5, t = 2`), plus explicit boundary and corruption tests:

1. **Concrete `(t, 2t)` double-sharings (`ZMod 7`, `n = 3, t = 1`):** explicit dealt witness,
   degree-`t` and degree-`2t` reconstruction agreement, support membership, marginal secret
   uniformity, and `t`-threshold joint-view independence for `I = {1}`.
2. **Vandermonde batch extraction (`ZMod 7`, `n = 3, t = 1` and `ZMod 11`, `n = 5, t = 2`):**
   explicit `3 → 2` and `5 → 3` extraction with adversarial corrupted shares, verifying identical
   degree-`t`/`2t` reconstruction, full distributional equivalence to `sampleDoubleShareBatch`,
   and joint uniformity of extracted secrets and coalition views.
3. **1-round DN07 multiplication and additive-to-Shamir conversion (`ZMod 7` and `ZMod 11`):**
   end-to-end execution output reconstruction (`4 * 5 = 6` in `ZMod 7`, `7 * 8 = 1` in `ZMod 11`),
   additive-to-Shamir conversion, and `PerfectSemiHonestPrivateLe` instantiations.
4. **Negative boundary and corruption tests:** explicit witness that `n = 4, t = 2` violates
   `2 * t < n`, and an explicit mismatched double-sharing (`r_t ≠ r_{2t}`) corrupting the DN07
   multiplication output (`3 ≠ 6` in `ZMod 7`).
-/

public section

namespace CslibFrontierTests.Crypto.DamgardNielsen

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.DamgardNielsen
open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.SecretSharing.Shamir

instance : Fact (Nat.Prime 7) := ⟨by decide⟩
instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ### 1. Concrete `ZMod 7` (`n = 3, t = 1`) double-sharings, Vandermonde extraction, and MPC -/

/-- Canonical 3-party degree-1 Shamir parameters over `ZMod 7`. -/
def params3 : Params (ZMod 7) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 7)
  point_injective := by decide
  point_nonzero := by decide

theorem h2t3 : 2 * params3.threshold < 3 := by decide
theorem h2t1_3 : 2 * params3.threshold + 1 = 3 := by decide

/-- Explicit dealt `(1, 2)` double-sharing of secret `5 : ZMod 7`. -/
noncomputable def ds3 : DealtDoubleShare params3 (h2tFin h2t3) where
  secret := 5
  randT := ![3]
  rand2T := ![2, 4]

example : Shamir.Polynomial.reconstruct params3.point (degTShares ds3.deal) = 5 :=
  ds3.reconstruct_degT_deal

example : Shamir.Polynomial.reconstruct params3.point (deg2TShares ds3.deal) = 5 :=
  ds3.reconstruct_deg2T_deal

example : ds3.deal ∈ (ProbComp.eval (sampleDoubleShare params3 (h2tFin h2t3))).support :=
  (mem_support_sampleDoubleShare_iff params3 (h2tFin h2t3)).mpr ⟨ds3, rfl⟩

example :
    (ProbComp.eval (sampleDoubleShare params3 (h2tFin h2t3))).map
        (fun sh => (Shamir.Polynomial.reconstruct params3.point (degTShares sh),
          ({1} : Finset (Fin 3)).restrict sh)) =
      PMF.uniformOfFintype (ZMod 7 × (({1} : Finset (Fin 3)) → DoubleShare (ZMod 7))) :=
  eval_map_secret_and_restrict_sampleDoubleShare params3 (h2tFin h2t3) {1} (by decide)

/-- Vandermonde extraction (`3 → 2` double-sharings) over `ZMod 7` against corrupt `{2}`. -/
noncomputable def adv3 : ({2} : Finset (Fin 3)) → DealtDoubleShare params3 (h2tFin h2t3) :=
  fun _ => ⟨4, ![6], ![1, 5]⟩

example :
    ((ProbComp.eval (dealWithCorrupt params3 h2t3 {2} adv3)).map
        (vandermondeExtract params3)).map
        (fun sh =>
          (fun l => Shamir.Polynomial.reconstruct params3.point (degTShares (sh l)),
           fun l => ({2} : Finset (Fin 3)).restrict (sh l))) =
      PMF.uniformOfFintype
        ((Fin (3 - params3.threshold) → ZMod 7) ×
          (Fin (3 - params3.threshold) → (({2} : Finset (Fin 3)) → DoubleShare (ZMod 7)))) :=
  eval_map_secrets_and_restrict_vandermondeExtract params3 h2t3 {2} (by decide) adv3

/-- End-to-end DN07 1-round multiplication over `ZMod 7`: `4 * 5 = 6`. -/
noncomputable def rA3 : Randomness params3 := ![2]
noncomputable def rB3 : Randomness params3 := ![6]

example :
    dn07MulFinish params3
        (fun j => dn07MulStep
          (Shamir.share params3 rA3 4 j, Shamir.share params3 rB3 5 j)
          (ds3.deal j).deg2T)
        (ds3.deal 0).degT =
      Shamir.share params3 ds3.randT (4 * 5 : ZMod 7) 0 :=
  dn07MulFinish_eq_share_of_deg2T params3 h2t3
    (fun j => (Shamir.share params3 rA3 4 j, Shamir.share params3 rB3 5 j))
    (Shamir.mulTailCoeffs 4 rA3 5 rB3) (4 * 5)
    (fun j => (Shamir.eval_sharingPolynomial_mul params3 rA3 rB3 4 5 j).symm) ds3 0

example :
    ∀ {res},
      res ∈ ((dn07MulProtocol params3).evalWith (doubleShareWorld params3 h2t3)
        (fun j => (Shamir.share params3 rA3 4 j, Shamir.share params3 rB3 5 j))).support →
      Shamir.Polynomial.reconstruct params3.point res.snd = (6 : ZMod 7) := by
  intro res hres
  exact (reconstruct_output_dn07MulProtocol params3 h2t3 rA3 rB3 4 5 hres).trans (by decide)

example :
    PerfectSemiHonestPrivateLe params3.threshold (dn07MulProtocol params3)
      (doubleShareWorld params3 h2t3) (dn07MulFunctionality params3)
      (dn07MulSim params3 h2t3) :=
  perfectSemiHonestPrivateLe_dn07Mul params3 h2t3 h2t1_3

/-- End-to-end 1-round additive-to-Shamir conversion over `ZMod 7`: `2 + 3 + 4 = 2`. -/
example :
    ∀ {res},
      res ∈ ((additiveToShamirProtocol params3).evalWith noOracleWorld ![2, 3, 4]).support →
      Shamir.Polynomial.reconstruct params3.point res.snd = (2 : ZMod 7) := by
  intro res hres
  have hrec := reconstruct_output_additiveToShamirProtocol params3 ![2, 3, 4] hres
  simpa [Fin.sum_univ_three] using hrec.trans (by decide)

example :
    PerfectSemiHonestPrivateLe params3.threshold (additiveToShamirProtocol params3)
      noOracleWorld (additiveToShamirFunctionality params3) (additiveToShamirSim params3) :=
  perfectSemiHonestPrivateLe_additiveToShamir params3

/-! ### 2. Concrete `ZMod 11` (`n = 5, t = 2`) Vandermonde extraction, multiplication, and sum -/

/-- Canonical 5-party degree-2 Shamir parameters over `ZMod 11`. -/
def params5 : Params (ZMod 11) (Fin 5) where
  threshold := 2
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 11)
  point_injective := by decide
  point_nonzero := by decide

theorem h2t5 : 2 * params5.threshold < 5 := by decide
theorem h2t1_5 : 2 * params5.threshold + 1 = 5 := by decide

/-- Adversarial dealt double-sharings for a size-2 coalition `I = {1, 3}` in `Fin 5`. -/
noncomputable def adv5 : ({1, 3} : Finset (Fin 5)) → DealtDoubleShare params5 (h2tFin h2t5) :=
  fun i => if i.val = 1 then ⟨3, ![4, 7], ![2, 9, 1, 5]⟩ else ⟨8, ![1, 6], ![0, 3, 4, 2]⟩

example :
    (ProbComp.eval (dealWithCorrupt params5 h2t5 {1, 3} adv5)).map
        (vandermondeExtract params5) =
      ProbComp.eval (sampleDoubleShareBatch params5 h2t5 (5 - params5.threshold)) :=
  eval_map_vandermondeExtract_dealWithCorrupt params5 h2t5 {1, 3} (by decide) adv5

example :
    ((ProbComp.eval (dealWithCorrupt params5 h2t5 {1, 3} adv5)).map
        (vandermondeExtract params5)).map
        (fun sh =>
          (fun l => Shamir.Polynomial.reconstruct params5.point (degTShares (sh l)),
           fun l => ({1, 3} : Finset (Fin 5)).restrict (sh l))) =
      PMF.uniformOfFintype
        ((Fin (5 - params5.threshold) → ZMod 11) ×
          (Fin (5 - params5.threshold) → (({1, 3} : Finset (Fin 5)) → DoubleShare (ZMod 11)))) :=
  eval_map_secrets_and_restrict_vandermondeExtract params5 h2t5 {1, 3} (by decide) adv5

example :
    ∀ {res},
      res ∈ ((dn07MulProtocol params5).evalWith (doubleShareWorld params5 h2t5)
        (fun j => (Shamir.share params5 ![1, 4] 7 j, Shamir.share params5 ![3, 2] 8 j))).support →
      Shamir.Polynomial.reconstruct params5.point res.snd = (1 : ZMod 11) := by
  intro res hres
  exact (reconstruct_output_dn07MulProtocol params5 h2t5 ![1, 4] ![3, 2] 7 8 hres).trans (by decide)

example :
    PerfectSemiHonestPrivateLe params5.threshold (dn07MulProtocol params5)
      (doubleShareWorld params5 h2t5) (dn07MulFunctionality params5)
      (dn07MulSim params5 h2t5) :=
  perfectSemiHonestPrivateLe_dn07Mul params5 h2t5 h2t1_5

example :
    PerfectSemiHonestPrivateLe params5.threshold (additiveToShamirProtocol params5)
      noOracleWorld (additiveToShamirFunctionality params5) (additiveToShamirSim params5) :=
  perfectSemiHonestPrivateLe_additiveToShamir params5

/-! ### 3. Negative threshold boundary and mismatched double-sharing corruption tests -/

/-- When `n = 4` and `t = 2`, the Shamir threshold `2 < 4` holds, yet `2 * t < n` fails:
a degree-`2t = 4` polynomial has `5` coefficients and cannot be uniquely shared or reconstructed
among `4` parties. -/
def params4InvalidBoundary : Params (ZMod 7) (Fin 4) where
  threshold := 2
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 7)
  point_injective := by decide
  point_nonzero := by decide

example : ¬ (2 * params4InvalidBoundary.threshold < 4) := by decide

/-- Concrete failure when a corrupted double-sharing mismatches its secrets (`rT = 5 ≠ 1 = r2T`):
DN07 multiplication reconstructs `a * b + (5 - 1) = 6 + 4 = 3 ≠ 6` in `ZMod 7`. -/
example :
    let rT : Randomness params3 := ![3]
    let r2T : Randomness (doubleParams params3 (h2tFin h2t3)) := ![2, 4]
    let badDS (i : Fin 3) : DoubleShare (ZMod 7) :=
      ⟨Shamir.share params3 rT 5 i, Shamir.share (doubleParams params3 (h2tFin h2t3)) r2T 1 i⟩
    let xy (i : Fin 3) : ZMod 7 × ZMod 7 :=
      (Shamir.share params3 rA3 4 i, Shamir.share params3 rB3 5 i)
    let msgs : Fin 3 → ZMod 7 := fun j => dn07MulStep (xy j) (badDS j).deg2T
    let out : Fin 3 → ZMod 7 := fun i => dn07MulFinish params3 msgs (badDS i).degT
    Shamir.Polynomial.reconstruct params3.point out = (3 : ZMod 7) ∧
      Shamir.Polynomial.reconstruct params3.point out ≠ (4 * 5 : ZMod 7) := by
  intro rT r2T badDS xy msgs out
  have hmul : ∀ j : Fin 3, (xy j).fst * (xy j).snd =
      Shamir.share (doubleParams params3 (h2tFin h2t3)) (Shamir.mulTailCoeffs 4 rA3 5 rB3)
        (4 * 5 : ZMod 7) j := fun j =>
    (Shamir.eval_sharingPolynomial_mul params3 rA3 rB3 4 5 j).symm
  have hmsgs : msgs = fun j =>
      Shamir.share (doubleParams params3 (h2tFin h2t3)) (Shamir.mulTailCoeffs 4 rA3 5 rB3 - r2T)
        ((4 * 5 : ZMod 7) - 1) j := by
    ext j
    have hsub := Shamir.share_add (doubleParams params3 (h2tFin h2t3))
      (Shamir.mulTailCoeffs 4 rA3 5 rB3 - r2T) r2T ((4 * 5 : ZMod 7) - 1) 1 j
    rw [sub_add_cancel] at hsub
    rw [sub_add_cancel] at hsub
    exact (eq_sub_of_add_eq (hsub.symm.trans (hmul j).symm)).symm
  have hrecMsgs : Shamir.Polynomial.reconstruct params3.point msgs = (4 * 5 : ZMod 7) - 1 := by
    rw [hmsgs]
    exact Shamir.Polynomial.reconstruct_share_eq_secret
      (doubleParams params3 (h2tFin h2t3)) _ _
  have hout : out = fun i =>
      Shamir.share params3 rT (((4 * 5 : ZMod 7) - 1) + 5) i := by
    ext i
    dsimp only [out, dn07MulFinish, badDS]
    rw [hrecMsgs, add_comm, ← Shamir.share_add_const, add_comm 5]
  rw [hout, Shamir.Polynomial.reconstruct_share_eq_secret]
  constructor <;> decide

end CslibFrontierTests.Crypto.DamgardNielsen
