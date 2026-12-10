/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Core
public import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Security

/-!
# ReInsPIRe (`t = 1`) Partitioned-DB Single-Server cPIR

Hub module re-exporting:
* `CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Core` (asymmetric `(q_a, q_b)`
  modulus switching, shared-KSK multi-table `t = 1` correctness, and fixed-width wire codecs).
* `CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Security` (`PartitionedCPIR`
  instantiation and 1-round Palette / 2-round adaptive Palette² computational privacy).
-/
