/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.Scheme
public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.Blindness
public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.BFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.CDHGame
public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.ThresholdCDH
public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.AIROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.Separation

/-!
# Salted Random-Oracle Threshold Oblivious PRF (`AI-ROM` and `BF-ROM`)

Umbrella module re-exporting the public `SaltedThresholdOPRF` API:
- `Scheme`: domain-separated salted random oracle, `t`-out-of-`n` Shamir/Feldman threshold OPRF
  protocol, exact evaluation correctness, unconditional share soundness, cross-coalition/blinding
  uniqueness, single-share corruption sensitivity, and Chaum-Pedersen DLEQ integration.
- `Defs`: adaptive `q`-partial-evaluation-query real/ideal/hitting experiments, `AI-ROM` games,
  and experiment query bounds.
- `Blindness`: unconditional single-session and two-session malicious-server perfect blindness,
  unconditional RO-averaged blindness (`<= 2 / |G|`), and the nonzero-hash boundary witness.
- `BFROM`: concrete `(P, T)`-`BF-ROM` evaluation-hitting and unconditional `T = 0` bounds.
- `CDHGame`: trapdoor-free Bellare-Rogaway threshold CDH target game and `T = 1` sanity witness.
- `ThresholdCDH`: zero-loss Shamir/Feldman + Bellare-Rogaway `BF-ROM` reductions to
  `saltedThreshOPRFCDHGame` (intermediate reduction steps without an adversary efficiency class;
  standalone computational CDH hardness is tracked separately in `#25914`).
- `AIROM`: concrete `(S, T)`-`AI-ROM` bounds, junk-free `S = 0` pure-ROM corollaries, sharp
  `Filter.Eventually` `Negligible` lifts, and closed `T = 1` concrete/asymptotic non-vacuity
  witnesses.
- `Separation`: zero-query unsalted preprocessing break (`1 - 1 / |Out|`) and concrete 2-out-of-3
  `ZMod 5` salted-vs-unsalted separation witness.
-/
