/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Symmetric.GIKM

/-!
# Witnesses for GIKM multi-server symmetric PIR

Concrete non-vacuity and executable witnesses for `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM`:
* executable `decide` checks on `fixSum`;
* the shared-randomness impossibility theorem instantiated on CGKS two-server PIR;
* semi-honest `twoServerSPIR`, `cubeSPIR`, and `shamirSPIR` witnesses.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PIRSymmetricGIKM

open Cslib Cslib.Crypto.Protocols Cslib.Crypto.Protocols.PIR.Symmetric.GIKM

/-- Direct evaluation check on `fixSum` over `ZMod 2`. -/
example :
    fixSum (0 : Fin 2) (1 : ZMod 2) (fun _ => 0) 0 = 1 ∧
      fixSum (0 : Fin 2) (1 : ZMod 2) (fun _ => 0) 1 = 0 := by
  decide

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

end CslibFrontierTests.Crypto.PIRSymmetricGIKM
