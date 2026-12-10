/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Symmetric.GIKM.Basic
public import CslibFrontier.Crypto.Protocols.PIR.Symmetric.GIKM.Malicious

/-!
# Multi-server symmetric private information retrieval (GIKM)

Umbrella module re-exporting the GIKM multi-server information-theoretic SPIR development
([GertnerIshaiKushilevitzMalkin2000]):

* `CslibFrontier.Crypto.Protocols.PIR.Symmetric.GIKM.Basic`: multi-server SPIR model,
  impossibility without shared server randomness, zero-sum masking compiler for linear PIR, and
  semi-honest two-server, subcube, and Shamir SPIR instances.
* `CslibFrontier.Crypto.Protocols.PIR.Symmetric.GIKM.Malicious`: multi-party conditional disclosure
  of secrets (CDS), truth-table CDS, the PIR + CDS malicious-user SPIR compiler, and truth-table
  malicious-user two-server and Shamir SPIR instances.
-/
