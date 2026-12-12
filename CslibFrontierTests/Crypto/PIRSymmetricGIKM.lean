/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.CoveringCode
import CslibFrontier.Crypto.Protocols.PIR.Symmetric.GIKM
import CslibFrontier.Crypto.Protocols.PIR.Symmetric.Preprocessing
import CslibFrontier.Crypto.Protocols.PIR.Symmetric.Toy
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Tactic.UniformRelabel

/-!
# Witnesses for GIKM symmetric PIR, CDS, covering-code PIR, and preprocessing PIR

Concrete non-vacuity and boundary witnesses for `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM`,
`Cslib.Crypto.Protocols.PIR.CoveringCode`, and
`Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing`:
* a concrete one-time-pad CDS for two-bit equality (`bitEqCDS`) with executable `decide` checks;
* shared-randomness impossibility on CGKS two-server PIR, semi-honest/malicious failure on
  `twoServerSPIR`, and truth-table malicious-user `truthTableTwoServerSPIR` /
  `truthTableShamirSPIR` witnesses;
* radius-`1` covering code positive (`{000, 111}`) and negative (`{0000, 1111}`, volume bound)
  witnesses;
* symmetric PIR with client preprocessing: `2 ≤ n` sharpness witness (`downloadOneBitScheme` at
  `n = k = 1`), concrete `toyScheme 3 2` / `parallelToyScheme 3 2` batch evaluations, and
  repeated-query non-privacy of `toyScheme 2 2`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PIRSymmetricGIKM

open Cslib Cslib.Crypto.Protocols Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.PIR
open Cslib.Crypto.Protocols.PIR.Symmetric.GIKM

/-- Equality of the two parties' bits. -/
private def bitEqPred (x : Fin 2 → Bool) : Prop :=
  x 0 = x 1

private instance : DecidablePred bitEqPred :=
  fun x => inferInstanceAs (Decidable (x 0 = x 1))

/-- The one-time-pad CDS for equality of two bits over `ZMod 2`: Alice sends `σ + z` or `z`, Bob
sends `z` or `σ + z`, according to their bits. -/
private noncomputable def bitEqCDS :
    CDSScheme (Fin 2) (fun _ => Bool) (fun _ => Fin 1 → ZMod 2) (Fin 1 → ZMod 2)
      (Fin 1 → ZMod 2) where
  randDist := Probability.PMF.uniformOfFintype _
  enc j b σ z := if (j = 0) = b then σ + z else z
  dec x m := if x 0 then m 0 - m 1 else m 1 - m 0

private theorem isCorrect_bitEqCDS : bitEqCDS.IsCorrect bitEqPred :=
  CDSScheme.isCorrect_of_forall _ bitEqPred fun x hx σ c => by
    simp only [bitEqPred] at hx
    cases h : x 0 <;> simp [CDSScheme.msg, bitEqCDS, ← hx, h]

private theorem isPrivate_bitEqCDS : bitEqCDS.IsPrivate bitEqPred := by
  intro x σ₀ σ₁ hx
  simp only [bitEqPred] at hx
  dsimp only [CDSScheme.msgDist, bitEqCDS, CDSScheme.msg]
  relabel_uniform (Equiv.addLeft (if x 0 then σ₀ - σ₁ else 0)) with c
  funext j
  dsimp only [CDSScheme.msg]
  fin_cases j <;> cases h0 : x 0 <;> cases h1 : x 1 <;> simp_all
  all_goals abel

/-- Direct evaluation checks on `fixSum` and `truthTableMsg` over `ZMod 2`. -/
example :
    fixSum (0 : Fin 2) (1 : ZMod 2) (fun _ => 0) 0 = 1 ∧
      fixSum (0 : Fin 2) (1 : ZMod 2) (fun _ => 0) 1 = 0 ∧
      ∑ s : Fin 2, truthTableMsg bitEqPred 0 s true (1 : ZMod 2) (fun _ _ => 0) (fun _ => true) =
        1 := by
  decide

/-- The public `truthTableCDS` interface connects directly to `truthTableMsg` and summation. -/
example (x : Fin 2 → Bool) (c : (Fin 2 → Bool) → Fin 2 → ZMod 2) (σ : ZMod 2) :
    (truthTableCDS (G := ZMod 2) bitEqPred 0).dec x
        (fun s => (truthTableCDS (G := ZMod 2) bitEqPred 0).enc s (x s) σ c) =
      ∑ s : Fin 2, truthTableMsg bitEqPred 0 s (x s) σ c x := by
  rw [dec_truthTableCDS, enc_truthTableCDS]

/-- Non-vacuity of `bitEqCDS`: `CDSScheme` is inhabited by a concrete correct and private
two-party equality CDS. -/
example : bitEqCDS.IsCorrect bitEqPred ∧ bitEqCDS.IsPrivate bitEqPred :=
  ⟨isCorrect_bitEqCDS, isPrivate_bitEqCDS⟩

/-- Shared-randomness impossibility bites on a genuine scheme: CGKS two-server PIR on `Fin 2` is
correct and private, so with deterministic servers it leaks data to the honest user. -/
example : (SPIRScheme.ofPIR (PIR.twoServer (Fin 2))).IsCorrect ∧
    (SPIRScheme.ofPIR (PIR.twoServer (Fin 2))).IsUserPrivate ∧
    ¬ (SPIRScheme.ofPIR (PIR.twoServer (Fin 2))).IsHonestDataPrivate :=
  ⟨SPIRScheme.isCorrect_ofPIR PIR.isCorrect_twoServer,
    SPIRScheme.isTPrivate_ofPIR (PIR.IndexedScheme.isTPrivate_one_iff.mpr PIR.isPrivate_twoServer),
    SPIRScheme.not_isHonestDataPrivate_ofPIR PIR.isCorrect_twoServer PIR.isPrivate_twoServer⟩

/-- Shared randomness suffices against honest users but not against malicious ones: the masked
two-server scheme on `Fin 2`. -/
example : (twoServerSPIR (Fin 2)).IsCorrect ∧ (twoServerSPIR (Fin 2)).IsUserPrivate ∧
    (twoServerSPIR (Fin 2)).IsHonestDataPrivate ∧
    ¬ (twoServerSPIR (Fin 2)).IsMaliciousDataPrivate :=
  ⟨isCorrect_twoServerSPIR, isUserPrivate_twoServerSPIR, isHonestDataPrivate_twoServerSPIR,
    not_isMaliciousDataPrivate_twoServerZeroSum⟩

/-! ### Covering-code PIR radius-`1` and volume-bound witnesses -/

/-- The repetition code `{000, 111}` is a radius-`1` covering code (giving `38` bits for `27`),
whereas `{0000, 1111}` is not, and `RadiusOneCover Unit (Fin 3) (Fin 3)` is empty by the volume
bound `2 ^ 3 > 1 · 4`. -/
example :
    HasScheme (Fin 27) 2 38 ∧
      (¬ ∀ w : Fin 4 → Bool, ∃ b : Bool, hammingDist (fun _ : Fin 4 => b) w ≤ 1) ∧
      IsEmpty (RadiusOneCover Unit (Fin 3) (Fin 3)) := by
  have hrep : ∀ w : Fin 3 → Bool, ∃ b : Bool, hammingDist (fun _ : Fin 3 => b) w ≤ 1 := by
    decide
  refine ⟨?_, by decide, ⟨fun K => absurd K.two_pow_card_le (by decide)⟩⟩
  have h := RadiusOneCover.hasScheme_of_hammingDist (n := 27) (ℓ := 3) hrep (by decide)
  simpa only [Fintype.card_bool, Fintype.card_fin] using h

/-- Truth-table malicious-user two-server SPIR on `Fin 2`: correct, user private and data private
against malicious users. -/
example : (truthTableTwoServerSPIR (Fin 2)).IsCorrect ∧
    (truthTableTwoServerSPIR (Fin 2)).IsUserPrivate ∧
    (truthTableTwoServerSPIR (Fin 2)).IsMaliciousDataPrivate :=
  ⟨isCorrect_truthTableTwoServerSPIR, isUserPrivate_truthTableTwoServerSPIR,
    isMaliciousDataPrivate_truthTableTwoServerSPIR⟩

/-- Truth-table malicious-user `1`-private two-server Shamir SPIR over `ZMod 3`. -/
example : (truthTableShamirSPIR (Fin 2) (SecretSharing.Shamir.zmodShamirParams (t := 1) (k := 2)
      (p := 3) (by norm_num) (by norm_num)) 0).IsCorrect ∧
    (truthTableShamirSPIR (Fin 2) (SecretSharing.Shamir.zmodShamirParams (t := 1) (k := 2) (p := 3)
      (by norm_num) (by norm_num)) 0).IsTPrivate 1 ∧
    (truthTableShamirSPIR (Fin 2) (SecretSharing.Shamir.zmodShamirParams (t := 1) (k := 2) (p := 3)
      (by norm_num) (by norm_num)) 0).IsMaliciousDataPrivate :=
  ⟨isCorrect_truthTableShamirSPIR _ _, by
    have h := isTPrivate_truthTableShamirSPIR (ι := Fin 2)
      (SecretSharing.Shamir.zmodShamirParams (t := 1) (k := 2) (p := 3) (by norm_num) (by norm_num))
      0
    rwa [SecretSharing.Shamir.threshold_zmodShamirParams] at h,
    isMaliciousDataPrivate_truthTableShamirSPIR _ _⟩

/-! ### Symmetric PIR with client preprocessing: `2 ≤ n` sharpness and concrete toy batches -/

section SymmetricPreprocessing

open Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing

/-- At `n = k = 1`, a zero-storage scheme (`St = Unit`, `s = 0`) that downloads `D 0` online:
shows `2 ≤ n` cannot be dropped from `Scheme.batchSPIR_limitation`. -/
private def downloadOneBitScheme : Scheme 1 1 Unit Unit Unit Unit Bool where
  rLaw := pure ()
  setup _ _ := pure ((), ())
  query _ _ := ()
  answer D _ _ := D 0
  reconstruct _ _ b := fun _ => b

example :
    Fintype.card Unit ≤ 2 ^ 0 ∧
      downloadOneBitScheme.IsCorrectWith 1 ∧
      downloadOneBitScheme.IsPerfectlyPrivate ∧
      downloadOneBitScheme.IsPerfectlyDataPrivate := by
  have hcor : downloadOneBitScheme.IsCorrect := fun D Q => by
    have hQ : (fun _ : Fin 1 => D 0) = D ∘ Q := by
      funext j
      fin_cases j
      have h0 : Q 0 = 0 := Subsingleton.elim _ _
      simp [h0]
    simp [Symmetric.Preprocessing.Scheme.run, Symmetric.Preprocessing.Scheme.runAt,
      downloadOneBitScheme, hQ]
  refine ⟨by decide, hcor.isCorrectWith_one, fun _ _ _ => rfl, fun D₀ D₁ Q hD => ?_⟩
  have hQ0 : Q 0 = 0 := Subsingleton.elim _ _
  have hD0 : D₀ 0 = D₁ 0 := by
    have h := congrFun hD 0
    simpa [Function.comp_apply, hQ0] using h
  simp [Symmetric.Preprocessing.Scheme.clientView, Symmetric.Preprocessing.Scheme.clientViewAt,
    downloadOneBitScheme, hD0]

/-- Concrete execution of `toyScheme 3 2` and `parallelToyScheme 3 2` (on repeated tuple
`![1, 1]`), plus the repeated-query non-privacy witness at `n = k = 2`. -/
example :
    (let D : Fin 3 → Bool := ![true, false, true]
     let r : Fin 3 → Bool := ![false, true, true]
     let π : Equiv.Perm (Fin 3) := Equiv.swap 0 2
     let st : ToyState 3 := ⟨fun i => xor (D i) (r (π i)), π⟩
     let Q : Fin 2 → Fin 3 := ![2, 0]
     (toyScheme 3 2).reconstruct st Q ((toyScheme 3 2).answer D r ((toyScheme 3 2).query st Q)) =
       D ∘ Q) ∧
    (let D : Fin 3 → Bool := ![true, false, true]
     let r : Fin 2 → Fin 3 → Bool := ![![false, true, true], ![true, true, false]]
     let π : Fin 2 → Equiv.Perm (Fin 3) := ![Equiv.swap 0 2, Equiv.swap 1 2]
     let st : ParallelToyState 3 2 := ⟨fun j i => xor (D i) (r j (π j i)), π⟩
     let Q : Fin 2 → Fin 3 := ![1, 1]
     let τu := (parallelToyScheme 3 2).query st Q
     τu = ![1, 2] ∧
       (parallelToyScheme 3 2).reconstruct st Q ((parallelToyScheme 3 2).answer D r τu) = D ∘ Q) ∧
    ((toyScheme 2 2).IsPerfectlyPrivateOn {Q | Function.Injective Q} ∧
      ¬ (toyScheme 2 2).IsPerfectlyPrivate) :=
  ⟨by decide, by decide,
    ⟨toyScheme_isPerfectlyPrivateOn_injective 2 2,
      toyScheme_not_isPerfectlyPrivate (by decide) (by decide)⟩⟩

end SymmetricPreprocessing

end CslibFrontierTests.Crypto.PIRSymmetricGIKM
