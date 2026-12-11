/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulation
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Completeness

/-!
# Malicious `n`-Party Boolean-Circuit GMW Realization of `fsfe` in the `fAuthGMW`-Hybrid Model

Umbrella module re-exporting the original `fAuthGMW`-hybrid `n`-party Boolean-circuit construction
`maliciousGMWAuthProtocol n wIn wOut C := compose (maliciousGMWAuthHybrid n wIn wOut C)
(fAuthGMW n (gmwCap n wIn wOut C)).toProtocol`, its straight-line simulator `maliciousGMWAuthSim`,
exact zero-error call-bounded UC realization of `fsfe (MPC.circuitFunctionality n wIn wOut C)`,
honest-run completeness, and concrete circuit witnesses.

The OT-hybrid realization of `fAuthGMW` remains open under `#1212`. Uniform strict-PPT
`Computational.EmulatesOn` certificates are provided separately in
`CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.Certificates` (which certifies the
simulator, composed adversary, and admitted testers, not `Protocol.IsPPT` for the honest protocol).
No equivalence with polynomial-time ITM UC ([Canetti2020]) is claimed.

## Submodules

* `CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Protocol`: wire
  layout, hybrid protocol, finite-state simulator, call-budget bounds, and machine transition laws.
* `CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulation`: exact
  zero-error execution equality `exec_maliciousGMWAuth_eq` and `realizes_maliciousGMW_in_authGMW`.
* `CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Completeness`:
  honest-run completeness `eval_exec_maliciousGMWAuthHonestEnv` and concrete 2-party / 3-party
  circuit witnesses.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC execution and
  realization.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party Boolean circuit evaluation.
-/
