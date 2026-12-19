/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The `enc_simps` domain simp set

Declares the domain simp set `enc_simps` for computational encryption security reductions
(`CslibFrontier/Crypto/Computational/Encryption/`), in a file of its own because a registered simp
attribute cannot be used in the module that declares it.

## Main definitions

* `enc_simps`: normalizes encryption framing/encoding round-trips (`encProd`, `undelimit`,
  `dropDelimited`, `encSilentOption`), oracle state/log projections, policy-generic game equations,
  and deterministic cipher/nonce-counter algebraic reductions alongside `pmf_norm` and
  `runWith_norm`.
-/

public meta section

/-- The simp set `enc_simps` normalizes encryption framing and encoding round-trips (`encProd`,
`undelimit`, `dropDelimited`, `encSilentOption`), oracle state and query-log projections,
policy-generic AE/CCA/CI game normal forms, and deterministic cipher/nonce-counter algebraic
reductions while leaving black-box adversary runs and cryptographic primitives unexpanded.
Compose with `pmf_norm` and `runWith_norm` via `simp only [enc_simps, runWith_norm, pmf_norm]`. -/
register_simp_attr enc_simps

end
