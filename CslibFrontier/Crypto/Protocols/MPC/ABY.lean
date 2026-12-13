/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.ABY.Basic
public import CslibFrontier.Crypto.Protocols.MPC.ABY.OTConversions
public import CslibFrontier.Crypto.Protocols.MPC.ABY.GarbledAdder

/-!
# ABY: Mixed-protocol two-party share conversions (`A ↔ B ↔ Y`)

Barrel module for the ABY two-party mixed-protocol share-conversion suite of Demmler, Schneider,
and Zohner [DemmlerSchneiderZohner2015] (NDSS 2015, Sections III–IV, pp. 5–8):

* **`CslibFrontier.Crypto.Protocols.MPC.ABY.Basic`**: the Kolesnikov–Schneider 1-AND-gate `k`-bit
  ripple-carry adder (`rippleAdd`, verified against `Cslib.BitString.equivZModPow2`), the three ABY
  two-party sharing structures (`AShare`, `BShare`, `YGarblerShare`, `YShare`), colour-bit
  decoding via `Cslib.Crypto.Garbling.decode`, and active-label uniformity (`activeLabels_uniform`).
* **`CslibFrontier.Crypto.Protocols.MPC.ABY.OTConversions`**:
  - Zero-communication `Y2B` (§IV-A, p. 7) in `noOracleWorld`, bridged to
    `Cslib.Crypto.Garbling.PointPermute.decodeWord` (`y2b_correct`, `y2b_decodeWord_eq`,
    `y2b_share_uniform`, `y2bProtocol_correct`, `perfectSemiHonestPrivate_y2b`).
  - OT-based `B2Y` (§IV-B, p. 7) in `batchOTWorld k (L × Bool)` (`b2y_correct`,
    `b2yProtocol_correct`, `perfectSemiHonestPrivate_b2y`).
  - OT-based `B2A` (§IV-E, p. 7) in `batchOTWorld k (ZMod (2 ^ k))` (`b2a_correct`,
    `b2aProtocol_correct`, `perfectSemiHonestPrivate_b2a` for every `k : ℕ`).
  - ABY's preferred `Y2A = B2A ∘ Y2B` (§IV-F, p. 8) in `batchOTWorld k (ZMod (2 ^ k))` via
    `Protocol.mapInput` (`y2aViaB2A_correct`, `y2aViaB2AProtocol_correct`,
    `perfectSemiHonestPrivate_y2aViaB2A`).
* **`CslibFrontier.Crypto.Protocols.MPC.ABY.GarbledAdder`**:
  - Algebraic arithmetic–Yao conversions `a2y`, `a2b`, and sign-flipped `y2a` (`a2y_correct`,
    `a2b_correct`, `y2a_correct`) built on `rippleAdd`.
  - Ideal-oracle additive-masking step `y2aIdealAdderProtocol` (`y2aIdealAdderProtocol_correct`,
    `perfectSemiHonestPrivate_y2aIdealAdder`) in `idealOpenedAdderWorld`; instantiating the
    garbled-circuit `A2Y`, `A2B`, and `Y2A` protocols over `CslibFrontier.Crypto.Protocols.MPC.Yao`
    is tracked in #13261.

## Scope and modeling simplifications

* **Semi-honest hybrid-model privacy:** every OT-hybrid protocol proves output correctness and
  exact joint view-and-output `PerfectSemiHonestPrivate` against all static coalitions
  `I : Finset (Fin 2)` in `noOracleWorld` or `batchOTWorld` with unrestricted `ProbComp`
  simulators. No computational OT-extension instantiation, C-OT bit truncation (§IV-E), PPT
  simulator certification, or malicious security is formalized.
* **Garbled-circuit `A2Y`/`A2B`/`Y2A` instantiation:** `GarbledAdder` formalizes the algebraic
  `rippleAdd` conversions and the ideal-oracle `Y2A` masking step (`y2aIdealAdderProtocol`); full
  Yao garbled-circuit instantiation over `CslibFrontier.Crypto.Protocols.MPC.Yao` is tracked in
  #13261.
* **Yao wire keys:** `YGarblerShare` uses independent per-wire keys `(key j false, key j true)`
  with point-and-permute colour bits (as noted in [DemmlerSchneiderZohner2015] §III-C1, p. 6,
  matching `Cslib.Crypto.Garbling`), rather than free-XOR correlated offsets `k_1 = k_0 ⊕ R`.

## References

* [D. Demmler, T. Schneider, and M. Zohner, *ABY – A Framework for Efficient Mixed-Protocol
  Secure Two-Party Computation*][DemmlerSchneiderZohner2015], NDSS 2015, Sections III–IV (pp. 5–8).
* [V. Kolesnikov and T. Schneider, *Improved Garbled Circuit: Free XOR Gates and
  Applications*][KolesnikovSchneider2008], ICALP 2008.
* [D. Beaver, S. Micali, and P. Rogaway, *The Round Complexity of Secure
  Protocols*][BeaverMicaliRogaway1990], STOC 1990.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.2.2.1 (Definition 7.2.1, pp. 620–622) and Section 7.3.2 (Eq. 7.20, p. 640).
-/
