/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Symmetric.GIKM
import CslibFrontier.Tactic.UniformRelabel

/-!
# Witnesses for GIKM multi-server symmetric PIR and CDS

Concrete non-vacuity and executable witnesses for `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM`:
* a concrete one-time-pad CDS for two-bit equality (`bitEqCDS`) with executable `decide` checks;
* the shared-randomness impossibility theorem instantiated on CGKS two-server PIR;
* semi-honest `twoServerSPIR`, `cubeSPIR`, and `shamirSPIR` witnesses;
* malicious-user `truthTableTwoServerSPIR` and `truthTableShamirSPIR` witnesses.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PIRSymmetricGIKM

open Cslib Cslib.Crypto.Protocols Cslib.Crypto.Protocols.MPC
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

/-- Direct evaluation check on `truthTableMsg` and `fixSum` over `ZMod 2`. -/
example :
    fixSum (0 : Fin 2) (1 : ZMod 2) (fun _ => 0) 0 = 1 ∧
      fixSum (0 : Fin 2) (1 : ZMod 2) (fun _ => 0) 1 = 0 := by
  decide

/-- Executable check of `truthTableMsg` on `bitEqPred`: matching inputs decode the secret. -/
example :
    let x : Fin 2 → Bool := fun _ => true
    let c : (Fin 2 → Bool) → Fin 2 → ZMod 2 := fun _ _ => 0
    ∑ s : Fin 2, truthTableMsg bitEqPred 0 s (x s) (1 : ZMod 2) c x = 1 := by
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

/-- The masked four-server subcube scheme on the cube `Fin 2 → Fin 2`. -/
example : (cubeSPIR (Fin 2) (Fin 2)).IsCorrect ∧ (cubeSPIR (Fin 2) (Fin 2)).IsUserPrivate ∧
    (cubeSPIR (Fin 2) (Fin 2)).IsHonestDataPrivate :=
  ⟨isCorrect_cubeSPIR, isUserPrivate_cubeSPIR, isHonestDataPrivate_cubeSPIR⟩

/-- The masked `1`-private two-server Shamir scheme over `ZMod 3`. -/
example : (shamirSPIR (Fin 2) (PIR.zmodShamirParams (t := 1) (k := 2) (p := 3) (by norm_num)
      (by norm_num)) 0).IsCorrect ∧
    (shamirSPIR (Fin 2) (PIR.zmodShamirParams (t := 1) (k := 2) (p := 3) (by norm_num)
      (by norm_num)) 0).IsTPrivate 1 ∧
    (shamirSPIR (Fin 2) (PIR.zmodShamirParams (t := 1) (k := 2) (p := 3) (by norm_num)
      (by norm_num)) 0).IsHonestDataPrivate :=
  ⟨isCorrect_shamirSPIR _ _, by
    have h := isTPrivate_shamirSPIR (ι := Fin 2)
      (PIR.zmodShamirParams (t := 1) (k := 2) (p := 3) (by norm_num) (by norm_num)) 0
    rwa [PIR.threshold_zmodShamirParams] at h,
    isHonestDataPrivate_shamirSPIR _ _⟩

/-- Truth-table malicious-user two-server SPIR on `Fin 2`: correct, user private and data private
against malicious users. -/
example : (truthTableTwoServerSPIR (Fin 2)).IsCorrect ∧
    (truthTableTwoServerSPIR (Fin 2)).IsUserPrivate ∧
    (truthTableTwoServerSPIR (Fin 2)).IsMaliciousDataPrivate :=
  ⟨isCorrect_truthTableTwoServerSPIR, isUserPrivate_truthTableTwoServerSPIR,
    isMaliciousDataPrivate_truthTableTwoServerSPIR⟩

/-- Truth-table malicious-user `1`-private two-server Shamir SPIR over `ZMod 3`. -/
example : (truthTableShamirSPIR (Fin 2) (PIR.zmodShamirParams (t := 1) (k := 2) (p := 3)
      (by norm_num) (by norm_num)) 0).IsCorrect ∧
    (truthTableShamirSPIR (Fin 2) (PIR.zmodShamirParams (t := 1) (k := 2) (p := 3)
      (by norm_num) (by norm_num)) 0).IsTPrivate 1 ∧
    (truthTableShamirSPIR (Fin 2) (PIR.zmodShamirParams (t := 1) (k := 2) (p := 3)
      (by norm_num) (by norm_num)) 0).IsMaliciousDataPrivate :=
  ⟨isCorrect_truthTableShamirSPIR _ _, by
    have h := isTPrivate_truthTableShamirSPIR (ι := Fin 2)
      (PIR.zmodShamirParams (t := 1) (k := 2) (p := 3) (by norm_num) (by norm_num)) 0
    rwa [PIR.threshold_zmodShamirParams] at h,
    isMaliciousDataPrivate_truthTableShamirSPIR _ _⟩

end CslibFrontierTests.Crypto.PIRSymmetricGIKM
