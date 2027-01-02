/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit.Binding
public import CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit.HidingBFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit.HidingAIROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit.Separation

/-!
# Salted Random-Oracle Verifiable Timed Commitments in `BF-ROM` and `AI-ROM`

This umbrella module re-exports the salted Wesolowski-style verifiable timed commitment of
`CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit.{Defs,Binding,HidingBFROM,HidingAIROM,
Separation}`: a single salted random oracle derives both the Wesolowski Fiat-Shamir challenge
(`SaltedTCTag.chal`) and the time-locked message mask (`SaltedTCTag.mask`); fast opening reveals
the message with a Wesolowski proof of `y = eval x t`, and forced opening recomputes `eval x t`
by sequential squaring.

## Main definitions

* `Cslib.Crypto.AIROM.saltedTcCommit`, `Cslib.Crypto.AIROM.saltedTcOpen`,
  `Cslib.Crypto.AIROM.saltedTcVerify`, `Cslib.Crypto.AIROM.saltedTcForceOpen`: the scheme.
* `Cslib.Crypto.AIROM.saltedTcBindGame`, `Cslib.Crypto.AIROM.saltedTcRootGame`,
  `Cslib.Crypto.AIROM.saltedTcHideRealGame`, `Cslib.Crypto.AIROM.saltedTcHideIdealGame`:
  `AI-ROM` games.
* `Cslib.Crypto.AIROM.unsaltedTcHideTableAdversary`: unsalted preprocessing attack.

## Main results

* `Cslib.Crypto.AIROM.saltedTcVerify_open`, `Cslib.Crypto.AIROM.saltedTcForceOpen_commit`:
  correctness of fast and forced opening.
* `Cslib.Crypto.AIROM.airom_saltedTcBind_le_root`: exact reduction of binding to the Fiat-Shamir
  non-interactive Wesolowski soundness experiment (`saltedTcRootExperiment`, distinct from
  interactive prime-challenge Adaptive Root), with `BF-ROM`, pure-ROM, `AI-ROM`, and `Negligible`
  reduction steps (`Cslib.Crypto.AIROM.airom_saltedTcBind_le_of_root_le`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedTcBind_of_root_le`) and divisor-hit soundness
  (`Cslib.Crypto.AIROM.saltedTcBindGame_eq_zero_of_card_dvd`).
* `Cslib.Crypto.AIROM.bfrom_saltedTcHide_le`, `Cslib.Crypto.AIROM.bfrom_saltedTcHideCpa_le`,
  `Cslib.Crypto.AIROM.bfrom_saltedTcHide_zero_le`,
  `Cslib.Crypto.AIROM.airom_saltedTcHide_le_of_hit_le`,
  `Cslib.Crypto.AIROM.airom_saltedTcHide_zero_le`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedTcHide_of_hit_le`: hiding-to-mask-hitting reduction
  steps and unconditional zero-query hiding.
* `Cslib.Crypto.AIROM.advantage_unsaltedTcHideTableAdversary_eq`,
  `Cslib.Crypto.AIROM.salted_vs_unsalted_tc_separation`: unsalted attack and separation.
-/
