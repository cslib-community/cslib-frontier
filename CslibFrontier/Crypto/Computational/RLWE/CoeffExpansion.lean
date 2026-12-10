/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CoeffExpansion.Basic
public import CslibFrontier.Crypto.Computational.RLWE.CoeffExpansion.Security

/-!
# Oblivious RLWE Coefficient Expansion

Root module re-exporting the Angel–Chen–Laine–Setty (SealPIR) oblivious RLWE coefficient expansion
development over `Negacyclic (ZMod Q) (2 ^ m')`:

* `CslibFrontier.Crypto.Computational.RLWE.CoeffExpansion.Basic`: expansion keys (`ExpandKey`,
  `IsExpandKey`), shifted half-trace difference identities, single-level butterfly step
  (`expandStep`), `m`-level binary expansion tree (`ExpandTree`, `expand`), exact `2 ^ m - 1`
  `automorphKeySwitch` call count, sharp `ℓ_∞` noise bounds, and BFV constant-slot decryption
  correctness.
* `CslibFrontier.Crypto.Computational.RLWE.CoeffExpansion.Security`: key and ciphertext laws,
  concrete hybrid advantage bounds from rank-1 `ModuleLWE`, uniform PPT approximate samplers for
  encoded uniform ciphertexts and expansion keys, the novel Galois circular-security assumption
  (`CircularSecure`), and asymptotic indistinguishability steps.
-/
