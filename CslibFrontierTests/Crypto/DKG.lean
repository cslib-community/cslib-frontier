/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.Threshold.DKG
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Distributed Key Generation: Concrete Executable and Boundary Tests

Concrete verified instances and boundary/negative tests exercising
`Cslib.Crypto.Protocols.Threshold.DKG`:

* **2-of-3 `Π_sdkg` over `ZMod 7` (`g = 1`, `h = 3`):** executable checks of Phase-1 Pedersen and
  Phase-2 Feldman broadcasts and share verification across all `(dealer, receiver)` pairs,
  zero-shift vs. nonzero-shift `tamperPhase2Zero` detection, a discrete-log trapdoor collision
  `(s, s') = (3, 0)` (using `h = 3 • g`) that passes Phase 1 while failing Phase 2, concrete
  `interpCoeffCommit` recovery vs. an under-sized `L = ∅` failure witness, and concrete
  `sdkgRecoverPhase2` recovery from `{0, 1}`.
* **`threshold = 0` (1-of-2) boundary over `ZMod 5`:** executable checks of Phase-1 / Phase-2
  verification and tampering at degree `0`, plus `interpCoeffCommit` at `L = ∅`.
* **3-of-4 degree-2 boundary over `ZMod 11` (`g = 1`, `h = 2`):** executable checks of quadratic
  Phase-1 / Phase-2 broadcasts and tampering, `interpCoeffCommit` recovery at `L = {2, 3}`
  (covering `C = {3}` with `C.card < params.threshold`), and failure of under-sized `L' = {3}` at
  the quadratic coefficient `k = 2`.
* **Concrete distinguisher evaluation witnesses over `ZMod 7`:** explicit `JointOutcome` evaluations
  showing `keyConsistencyDistinguisher` returns `PMF.pure false` on a tampered outcome (and
  `PMF.pure true` on the honest one) while `disagreementDistinguisher` returns `PMF.pure true` on an
  equivocated outcome (and `PMF.pure false` on the honest one).
-/

public section

namespace CslibFrontierTests.DKG

open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Crypto.Protocols.Threshold.DKG

instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩
instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ### 2-of-3 instance over `ZMod 7` -/

/-- 2-of-3 Shamir parameters over `ZMod 7` (`threshold = 1`, evaluation points `1, 2, 3`). -/
@[expose] def params3 : Params (ZMod 7) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 7)
  point_nonzero i := by fin_cases i <;> decide
  point_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- Dealer 0 coins over `ZMod 7`: `f₀(X) = 2 + 4X`, `f'₀(X) = 5 + X`. -/
def dealer0 : DealerCoins params3 :=
  ⟨2, ![4], 5, ![1]⟩

/-- Dealer 1 coins over `ZMod 7`: `f₁(X) = 3 + X`, `f'₁(X) = 2 + 6X`. -/
def dealer1 : DealerCoins params3 :=
  ⟨3, ![1], 2, ![6]⟩

/-- Dealer 2 coins over `ZMod 7`: `f₂(X) = 4 + 5X`, `f'₂(X) = 1 + 2X`. -/
def dealer2 : DealerCoins params3 :=
  ⟨4, ![5], 1, ![2]⟩

/-- Concrete secret share table `secretShares3 d i = f_d(i + 1) mod 7`. -/
def secretShares3 : Fin 3 → Fin 3 → ZMod 7
  | 0 => ![6, 3, 0]
  | 1 => ![4, 5, 6]
  | 2 => ![2, 0, 5]

/-- Concrete blinding share table `blindShares3 d i = f'_d(i + 1) mod 7`. -/
def blindShares3 : Fin 3 → Fin 3 → ZMod 7
  | 0 => ![6, 0, 1]
  | 1 => ![1, 0, 6]
  | 2 => ![3, 5, 0]

/-- Concrete dealer lookup for the 2-of-3 `ZMod 7` instance. -/
def dealers3 : Fin 3 → DealerCoins params3
  | 0 => dealer0
  | 1 => dealer1
  | 2 => dealer2

/-- Concrete broadcasts match the expected `ZMod 7` vectors and every `(dealer, receiver)` pair
passes both Phase-1 Pedersen and Phase-2 Feldman checks (`g = 1`, `h = 3`). -/
theorem sdkg_zmod7_broadcast_and_checks :
    (dealer0.broadcast params3 (1 : ZMod 7) 3).phase1 0 = 3 ∧
    (dealer0.broadcast params3 (1 : ZMod 7) 3).phase1 1 = 0 ∧
    (dealer0.broadcast params3 (1 : ZMod 7) 3).phase2 0 = 2 ∧
    (dealer0.broadcast params3 (1 : ZMod 7) 3).phase2 1 = 4 ∧
    (dealer1.broadcast params3 (1 : ZMod 7) 3).phase1 0 = 2 ∧
    (dealer1.broadcast params3 (1 : ZMod 7) 3).phase1 1 = 5 ∧
    (dealer2.broadcast params3 (1 : ZMod 7) 3).phase1 0 = 0 ∧
    (dealer2.broadcast params3 (1 : ZMod 7) 3).phase1 1 = 4 ∧
    (∀ d i : Fin 3,
      ((dealers3 d).broadcast params3 (1 : ZMod 7) 3).phase1Holds params3 1 3 i
        (secretShares3 d i) (blindShares3 d i)) ∧
    (∀ d i : Fin 3,
      ((dealers3 d).broadcast params3 (1 : ZMod 7) 3).phase2Holds params3 1 i
        (secretShares3 d i)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_⟩
  · intro d i
    fin_cases d <;> fin_cases i <;>
      simp only [DealerBroadcast.phase1Holds, DealerCoins.broadcast, dealers3, dealer0, dealer1,
        dealer2, secretShares3, blindShares3, params3, smul_eq_mul] <;>
      decide
  · intro d i
    fin_cases d <;> fin_cases i <;>
      simp only [DealerBroadcast.phase2Holds, DealerCoins.broadcast, dealers3, dealer0, dealer1,
        dealer2, secretShares3, params3, smul_eq_mul] <;>
      decide

/-- Shifting `dealer2`'s `phase2 0` by `2 ≠ 0` in `ZMod 7` preserves `phase1Holds` for every party,
breaks `phase2Holds` for every party, preserves `phase2 1`, and breaks combined share-to-`vk`
consistency; shifting by `0` preserves `phase2Holds`. -/
theorem sdkg_zmod7_tamper_boundary :
    let bHon := dealer2.broadcast params3 (1 : ZMod 7) 3
    let bBad := tamperPhase2Zero bHon (2 : ZMod 7)
    let bZero := tamperPhase2Zero bHon (0 : ZMod 7)
    bBad.phase2 0 = 6 ∧
    bBad.phase2 1 = 5 ∧
    (∀ i : Fin 3, bBad.phase1Holds params3 1 3 i (secretShares3 2 i) (blindShares3 2 i)) ∧
    (∀ i : Fin 3, ¬ bBad.phase2Holds params3 1 i (secretShares3 2 i)) ∧
    (∀ i : Fin 3, bZero.phase2Holds params3 1 i (secretShares3 2 i)) ∧
    (∀ i : Fin 3,
      (secretShares3 0 i + secretShares3 1 i + secretShares3 2 i) * (1 : ZMod 7) ≠
        (∑ k : Fin 2, (params3.point i ^ k.val) *
          (dealer0.broadcast params3 1 3).phase2 k) +
        (∑ k : Fin 2, (params3.point i ^ k.val) *
          (dealer1.broadcast params3 1 3).phase2 k) +
        (∑ k : Fin 2, (params3.point i ^ k.val) * bBad.phase2 k)) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      simp only [DealerBroadcast.phase1Holds, tamperPhase2Zero, DealerCoins.broadcast, dealer2,
        secretShares3, blindShares3, params3, smul_eq_mul] <;>
      decide
  · intro i
    fin_cases i <;>
      simp only [DealerBroadcast.phase2Holds, tamperPhase2Zero, DealerCoins.broadcast, dealer2,
        secretShares3, params3, smul_eq_mul] <;>
      decide
  · intro i
    fin_cases i <;>
      simp only [DealerBroadcast.phase2Holds, tamperPhase2Zero, DealerCoins.broadcast, dealer2,
        secretShares3, params3, smul_eq_mul] <;>
      decide
  · intro i
    fin_cases i <;>
      simp only [tamperPhase2Zero, DealerCoins.broadcast, dealer0, dealer1, dealer2, secretShares3,
        params3, smul_eq_mul] <;>
      decide

/-- Trapdoor collision test (`h = 3 • g` in `ZMod 7`): opening `dealer0`'s commitment at party `0`
with the forged pair `(3, 0)` instead of `(6, 6)` satisfies `3 * 1 + 0 * 3 = 3 = 6 * 1 + 6 * 3` so
`phase1Holds` still passes, whereas `phase2Holds` rejects `3 ≠ 6`. A single-coordinate corruption
`(5, 6)` fails both checks. -/
theorem sdkg_zmod7_trapdoor_phase1_passes_phase2_rejects :
    let b0 := dealer0.broadcast params3 (1 : ZMod 7) 3
    b0.phase1Holds params3 1 3 0 (3 : ZMod 7) (0 : ZMod 7) ∧
    ¬ b0.phase2Holds params3 1 0 (3 : ZMod 7) ∧
    ¬ b0.phase1Holds params3 1 3 0 (5 : ZMod 7) (6 : ZMod 7) ∧
    ¬ b0.phase2Holds params3 1 0 (5 : ZMod 7) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [DealerBroadcast.phase1Holds, DealerBroadcast.phase2Holds, DealerCoins.broadcast,
      dealer0, params3, Fin.val_zero, smul_eq_mul] <;>
    decide

private theorem share_dealer0_eq (i : Fin 3) :
    share params3 dealer0.secretTail dealer0.secret i = secretShares3 0 i := by
  have h := dealer0.phase2Holds params3 (1 : ZMod 7) 3 i
  simp only [DealerBroadcast.phase2Holds, DealerCoins.broadcast, smul_eq_mul, mul_one] at h
  rw [h]
  fin_cases i <;> simp only [params3, dealer0, secretShares3] <;> decide

/-- Concrete simulator interpolation check over `ZMod 7`: `interpCoeffCommit` at `L = {2}` recovers
both monomial commitments `![2, 4]` of `dealer0` from `pk0 = 2` and `vk(2) = 0`, whereas the
under-sized set `L = ∅` (`0 < 1 = threshold`) fails to recover the degree-1 commitment `4`. -/
theorem sdkg_zmod7_interpCoeffCommit_and_undersized_boundary :
    interpCoeffCommit params3 ({2} : Finset (Fin 3)) (2 : ZMod 7) (secretShares3 0) 0 = 2 ∧
    interpCoeffCommit params3 ({2} : Finset (Fin 3)) (2 : ZMod 7) (secretShares3 0) 1 = 4 ∧
    interpCoeffCommit params3 (∅ : Finset (Fin 3)) (2 : ZMod 7) (secretShares3 0) 1 = 0 ∧
    interpCoeffCommit params3 (∅ : Finset (Fin 3)) (2 : ZMod 7) (secretShares3 0) 1 ≠ 4 := by
  have hfun : (fun i => share params3 dealer0.secretTail dealer0.secret i • (1 : ZMod 7)) =
      secretShares3 0 := by
    funext i
    rw [share_dealer0_eq i, smul_eq_mul, mul_one]
  have hL : params3.threshold ≤ ({2} : Finset (Fin 3)).card := by decide
  have hrec : ∀ k : Fin (params3.threshold + 1),
      interpCoeffCommit params3 ({2} : Finset (Fin 3)) (2 : ZMod 7) (secretShares3 0) k =
        (Fin.cons dealer0.secret (fun j => dealer0.secretTail j) :
          Fin (params3.threshold + 1) → ZMod 7) k := by
    intro k
    have key := interpCoeffCommit_eq_coeff_smul params3 hL (1 : ZMod 7) dealer0.secret
      dealer0.secretTail k
    rw [hfun] at key
    simp only [smul_eq_mul, mul_one] at key
    exact key
  have hempty :
      interpCoeffCommit params3 (∅ : Finset (Fin 3)) (2 : ZMod 7) (secretShares3 0) 1 = 0 := by
    have hne : Finset.insertNone (∅ : Finset (Fin 3)) = {none} := by decide
    simp only [interpCoeffCommit, hne, Lagrange.basis, Finset.erase_singleton, Finset.prod_empty,
      Finset.sum_empty, add_zero, _root_.Polynomial.coeff_one]
    decide
  refine ⟨(hrec 0).trans (by decide), (hrec 1).trans (by decide), hempty, ?_⟩
  rw [hempty]
  decide

/-- Concrete `sdkgRecoverPhase2` check over `ZMod 7`: authorized honest shares `{0 ↦ 6, 1 ↦ 3}`
recover `dealer0`'s full Phase-2 vector `![2, 4]`. -/
theorem sdkg_zmod7_recover_phase2 :
    let S : Finset (Fin 3) := {0, 1}
    let L : Finset (Fin 3) := {0}
    have hLS : L ⊆ S := by decide
    sdkgRecoverPhase2 params3 (1 : ZMod 7) S L hLS (fun i => secretShares3 0 i.val) 0 = 2 ∧
    sdkgRecoverPhase2 params3 (1 : ZMod 7) S L hLS (fun i => secretShares3 0 i.val) 1 = 4 := by
  have hS : authorized params3 ({0, 1} : Finset (Fin 3)) := by
    rw [authorized]
    decide
  have hLS : ({0} : Finset (Fin 3)) ⊆ {0, 1} := by decide
  have hL : params3.threshold ≤ ({0} : Finset (Fin 3)).card := by decide
  have hfun : (fun i : ({0, 1} : Finset (Fin 3)) => secretShares3 0 i.val) =
      fun i => share params3 dealer0.secretTail dealer0.secret i.val := by
    funext i
    exact (share_dealer0_eq i.val).symm
  constructor
  · change sdkgRecoverPhase2 params3 (1 : ZMod 7) {0, 1} {0} hLS
      (fun i => secretShares3 0 i.val) 0 = 2
    rw [hfun, sdkgRecoverPhase2_eq params3 (1 : ZMod 7) hS hLS hL dealer0.secret dealer0.secretTail]
    decide
  · change sdkgRecoverPhase2 params3 (1 : ZMod 7) {0, 1} {0} hLS
      (fun i => secretShares3 0 i.val) 1 = 4
    rw [hfun, sdkgRecoverPhase2_eq params3 (1 : ZMod 7) hS hLS hL dealer0.secret dealer0.secretTail]
    decide

/-! ### `threshold = 0` (1-of-2) boundary over `ZMod 5` -/

/-- 1-of-2 Shamir parameters over `ZMod 5` (`threshold = 0`, constant polynomials). -/
@[expose] def params2 : Params (ZMod 5) (Fin 2) where
  threshold := 0
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 5)
  point_nonzero i := by fin_cases i <;> decide
  point_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- At the `threshold = 0` boundary over `ZMod 5`, honest constant broadcasts verify, tampering by
`1` breaks `phase2Holds` while preserving `phase1Holds`, and `interpCoeffCommit` at `L = ∅`
recovers the constant commitment `3`. -/
theorem sdkg_zmod5_threshold_zero_boundary :
    let c : DealerCoins params2 := ⟨3, ![], 4, ![]⟩
    let b := c.broadcast params2 (1 : ZMod 5) 2
    let bBad := tamperPhase2Zero b (1 : ZMod 5)
    b.phase1 0 = 1 ∧
    b.phase2 0 = 3 ∧
    (∀ i : Fin 2, b.phase1Holds params2 1 2 i 3 4) ∧
    (∀ i : Fin 2, b.phase2Holds params2 1 i 3) ∧
    (∀ i : Fin 2, bBad.phase1Holds params2 1 2 i 3 4) ∧
    (∀ i : Fin 2, ¬ bBad.phase2Holds params2 1 i 3) ∧
    interpCoeffCommit params2 (∅ : Finset (Fin 2)) (3 : ZMod 5) (fun _ => 3) 0 = 3 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      simp only [DealerBroadcast.phase1Holds, DealerCoins.broadcast, params2, smul_eq_mul] <;>
      decide
  · intro i
    fin_cases i <;>
      simp only [DealerBroadcast.phase2Holds, DealerCoins.broadcast, params2, smul_eq_mul] <;>
      decide
  · intro i
    fin_cases i <;>
      simp only [DealerBroadcast.phase1Holds, tamperPhase2Zero, DealerCoins.broadcast, params2,
        smul_eq_mul] <;>
      decide
  · intro i
    fin_cases i <;>
      simp only [DealerBroadcast.phase2Holds, tamperPhase2Zero, DealerCoins.broadcast, params2,
        smul_eq_mul] <;>
      decide
  · have hne : Finset.insertNone (∅ : Finset (Fin 2)) = {none} := by decide
    simp [interpCoeffCommit, hne, Lagrange.basis]

/-! ### 3-of-4 degree-2 boundary over `ZMod 11` (`C.card < params.threshold`) -/

/-- 3-of-4 Shamir parameters over `ZMod 11` (`threshold = 2`, evaluation points `1, 2, 3, 4`). -/
@[expose] def params4 : Params (ZMod 11) (Fin 4) where
  threshold := 2
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 11)
  point_nonzero i := by fin_cases i <;> decide
  point_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- Quadratic dealer over `ZMod 11`: `f(X) = 1 + 2X + 3X²`, `f'(X) = 4 + X + 5X²`. -/
def quadDealer : DealerCoins params4 :=
  ⟨1, ![2, 3], 4, ![1, 5]⟩

/-- Evaluations of `f(X) = 1 + 2X + 3X²` at `1, 2, 3, 4` modulo `11`. -/
def quadSecretShares : Fin 4 → ZMod 11 :=
  ![6, 6, 1, 2]

/-- Evaluations of `f'(X) = 4 + X + 5X²` at `1, 2, 3, 4` modulo `11`. -/
def quadBlindShares : Fin 4 → ZMod 11 :=
  ![10, 4, 8, 0]

/-- Executable check of quadratic Phase-1 / Phase-2 verification and tampering over `ZMod 11`. -/
theorem sdkg_zmod11_quadratic_checks_and_tamper :
    let b := quadDealer.broadcast params4 (1 : ZMod 11) 2
    let bBad := tamperPhase2Zero b (4 : ZMod 11)
    (∀ i : Fin 4, b.phase1Holds params4 1 2 i (quadSecretShares i) (quadBlindShares i)) ∧
    (∀ i : Fin 4, b.phase2Holds params4 1 i (quadSecretShares i)) ∧
    (∀ i : Fin 4, bBad.phase1Holds params4 1 2 i (quadSecretShares i) (quadBlindShares i)) ∧
    (∀ i : Fin 4, ¬ bBad.phase2Holds params4 1 i (quadSecretShares i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      simp only [DealerBroadcast.phase1Holds, DealerCoins.broadcast, quadDealer, quadSecretShares,
        quadBlindShares, params4, smul_eq_mul] <;>
      decide
  · intro i
    fin_cases i <;>
      simp only [DealerBroadcast.phase2Holds, DealerCoins.broadcast, quadDealer, quadSecretShares,
        params4, smul_eq_mul] <;>
      decide
  · intro i
    fin_cases i <;>
      simp only [DealerBroadcast.phase1Holds, tamperPhase2Zero, DealerCoins.broadcast, quadDealer,
        quadSecretShares, quadBlindShares, params4, smul_eq_mul] <;>
      decide
  · intro i
    fin_cases i <;>
      simp only [DealerBroadcast.phase2Holds, tamperPhase2Zero, DealerCoins.broadcast, quadDealer,
        quadSecretShares, params4, smul_eq_mul] <;>
      decide

/-- Degree-2 interpolation sharpness over `ZMod 11`: with `L = {2, 3}` (`L.card = 2 = threshold`,
covering a strict sub-threshold coalition `C = {3}` with `C.card = 1 < 2`), `interpCoeffCommit`
recovers all three monomial commitments `![1, 2, 3]`, whereas under-sized `L' = {3}` (`1 < 2`)
gives `0 ≠ 3` at `k = 2`. -/
theorem sdkg_zmod11_interpCoeffCommit_sharp :
    interpCoeffCommit params4 ({2, 3} : Finset (Fin 4)) (1 : ZMod 11) quadSecretShares 0 = 1 ∧
    interpCoeffCommit params4 ({2, 3} : Finset (Fin 4)) (1 : ZMod 11) quadSecretShares 1 = 2 ∧
    interpCoeffCommit params4 ({2, 3} : Finset (Fin 4)) (1 : ZMod 11) quadSecretShares 2 = 3 ∧
    interpCoeffCommit params4 ({3} : Finset (Fin 4)) (1 : ZMod 11) quadSecretShares 2 = 0 ∧
    interpCoeffCommit params4 ({3} : Finset (Fin 4)) (1 : ZMod 11) quadSecretShares 2 ≠ 3 := by
  have hshare : ∀ i : Fin 4, share params4 quadDealer.secretTail quadDealer.secret i =
      quadSecretShares i := by
    intro i
    have h := quadDealer.phase2Holds params4 (1 : ZMod 11) 2 i
    simp only [DealerBroadcast.phase2Holds, DealerCoins.broadcast, smul_eq_mul, mul_one] at h
    rw [h]
    fin_cases i <;> simp only [params4, quadDealer, quadSecretShares] <;> decide
  have hfun : (fun i => share params4 quadDealer.secretTail quadDealer.secret i • (1 : ZMod 11)) =
      quadSecretShares := by
    funext i
    rw [hshare i, smul_eq_mul, mul_one]
  have hL : params4.threshold ≤ ({2, 3} : Finset (Fin 4)).card := by decide
  have hrec : ∀ k : Fin (params4.threshold + 1),
      interpCoeffCommit params4 ({2, 3} : Finset (Fin 4)) (1 : ZMod 11) quadSecretShares k =
        (Fin.cons quadDealer.secret (fun j => quadDealer.secretTail j) :
          Fin (params4.threshold + 1) → ZMod 11) k := by
    intro k
    have key := interpCoeffCommit_eq_coeff_smul params4 hL (1 : ZMod 11) quadDealer.secret
      quadDealer.secretTail k
    rw [hfun] at key
    simp only [smul_eq_mul, mul_one] at key
    exact key
  have hunder :
      interpCoeffCommit params4 ({3} : Finset (Fin 4)) (1 : ZMod 11) quadSecretShares 2 = 0 := by
    have hdeg_le : ∀ x ∈ Finset.insertNone ({3} : Finset (Fin 4)),
        (Lagrange.basis (Finset.insertNone ({3} : Finset (Fin 4)))
          params4.pointOrZero x).natDegree ≤ 1 := by
      intro x hx
      have hcard : (Finset.insertNone ({3} : Finset (Fin 4))).card = 2 := by decide
      have hd := Lagrange.degree_basis
        (params4.pointOrZero_injective.injOn
          (s := ↑(Finset.insertNone ({3} : Finset (Fin 4))))) hx
      rw [hcard] at hd
      exact _root_.Polynomial.natDegree_le_of_degree_le (by simpa using hd.le)
    have hc0 : (Lagrange.basis (Finset.insertNone ({3} : Finset (Fin 4)))
        params4.pointOrZero none).coeff 2 = 0 :=
      _root_.Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.lt_of_le_of_lt (hdeg_le none (by decide)) (by decide))
    have hc3 : (Lagrange.basis (Finset.insertNone ({3} : Finset (Fin 4)))
        params4.pointOrZero (some 3)).coeff 2 = 0 :=
      _root_.Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.lt_of_le_of_lt (hdeg_le (some 3) (by decide)) (by decide))
    rw [interpCoeffCommit, Finset.sum_singleton]
    change (Lagrange.basis (Finset.insertNone ({3} : Finset (Fin 4)))
        params4.pointOrZero none).coeff 2 • (1 : ZMod 11) +
      (Lagrange.basis (Finset.insertNone ({3} : Finset (Fin 4)))
        params4.pointOrZero (some 3)).coeff 2 • quadSecretShares 3 = 0
    rw [hc0, hc3, zero_smul, zero_smul, add_zero]
  refine ⟨(hrec 0).trans (by decide), (hrec 1).trans (by decide), (hrec 2).trans (by decide),
    hunder, ?_⟩
  rw [hunder]
  decide

/-! ### Concrete distinguisher evaluation witnesses over `ZMod 7` -/

/-- Concrete `JointOutcome` evaluation over `ZMod 7` with `C = {2}` and honest parties `{0, 1}`:
* On the honest combined outcome (`pk = 2`, `vk = ![5, 1, 4]`, `sk = ![5, 1, 4]`),
  `keyConsistencyDistinguisher` returns `PMF.pure true` and `disagreementDistinguisher` returns
  `PMF.pure false`.
* Shifting `vk` by `+2` (simulating an unchecked Phase-2 tamper) flips `keyConsistencyDistinguisher`
  to `PMF.pure false` even though `disagreementDistinguisher` stays `PMF.pure false`.
* Equivocating `pk` (`2` at party `0`, `4` at party `1`) flips `disagreementDistinguisher` to
  `PMF.pure true`. -/
theorem sdkg_zmod7_distinguisher_witnesses :
    let C : Finset (Fin 3) := {2}
    have h0 : (0 : Fin 3) ∉ C := by decide
    have h1 : (1 : Fin 3) ∉ C := by decide
    let i0 : {p : Fin 3 // p ∉ C} := ⟨0, h0⟩
    let i1 : {p : Fin 3 // p ∉ C} := ⟨1, h1⟩
    let vkHon : Fin 3 → ZMod 7 := ![5, 1, 4]
    let vkTamper : Fin 3 → ZMod 7 := ![0, 3, 6]
    let honestOut : JointOutcome (Fin 3) (ZMod 7) (Fin 3 → ZMod 7) (ZMod 7) Unit C :=
      ⟨(), fun i => ⟨2, vkHon, vkHon i.val⟩⟩
    let tamperOut : JointOutcome (Fin 3) (ZMod 7) (Fin 3 → ZMod 7) (ZMod 7) Unit C :=
      ⟨(), fun i => ⟨4, vkTamper, vkHon i.val⟩⟩
    let equivOut : JointOutcome (Fin 3) (ZMod 7) (Fin 3 → ZMod 7) (ZMod 7) Unit C :=
      ⟨(), fun i => if i.val = 0 then ⟨2, vkHon, vkHon 0⟩ else ⟨4, vkHon, vkHon i.val⟩⟩
    keyConsistencyDistinguisher (1 : ZMod 7) i0 honestOut = PMF.pure true ∧
    disagreementDistinguisher i0 i1 honestOut = PMF.pure false ∧
    keyConsistencyDistinguisher (1 : ZMod 7) i0 tamperOut = PMF.pure false ∧
    disagreementDistinguisher i0 i1 tamperOut = PMF.pure false ∧
    disagreementDistinguisher i0 i1 equivOut = PMF.pure true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [keyConsistencyDistinguisher, smul_eq_mul, mul_one, decide_true]
  · simp only [disagreementDistinguisher, ne_eq, not_true_eq_false, or_self, decide_false]
  · simp only [keyConsistencyDistinguisher, smul_eq_mul, mul_one, Matrix.cons_val_zero]
    congr 1
  · simp only [disagreementDistinguisher, ne_eq, not_true_eq_false, or_self, decide_false]
  · simp only [disagreementDistinguisher, ne_eq, ↓reduceIte]
    congr 1

end CslibFrontierTests.DKG
