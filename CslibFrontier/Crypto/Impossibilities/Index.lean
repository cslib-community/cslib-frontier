/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Cryptographic Impossibility Results Index

This lightweight documentation hub indexes the formal cryptographic impossibility and
separation results developed across `CslibFrontier.Crypto`. It deliberately imports only
`CslibFrontier.Init` (no heavy public re-exports) so downstream modules can reference this
index without pulling in transitive cryptographic dependencies.

## Indexed Results

* `CslibFrontier.Crypto.Impossibilities.GoldreichOren` —
  **Goldreich–Oren (1994)**: every language admitting a 2-round auxiliary-input
  zero-knowledge interactive proof (with non-trivial constant gap between completeness and
  unbounded-prover soundness) lies in `Cslib.Complexity.BPP` (`goldreichOren_mem_BPP`,
  `not_exists_twoRoundAuxInputZK_of_not_mem_BPP`).
* `CslibFrontier.Crypto.Impossibilities.GoldreichKrawczyk` —
  **Goldreich–Krawczyk (1996)**: every language admitting a 3-round public-coin black-box
  zero-knowledge interactive proof with negligible soundness (or sufficiently small
  `q · s + 1 / |Challenge|`) lies in `Cslib.Complexity.BPP` (`goldreichKrawczyk_mem_BPP`,
  `goldreichKrawczyk_mem_BPP_of_eventually_gap`,
  `not_exists_threeRoundBBZK_of_not_mem_BPP`, `NP_subset_BPP_of_forall_threeRoundBBZK`).
* `CslibFrontier.Crypto.Protocols.UC.Impossibility.Commitment` —
  **Canetti–Fischlin (2001)**: impossibility of universally composable commitment in the
  plain model without trusted setup.
* `CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BarakMahmoody` —
  **Impagliazzo–Rudich (1989) / Barak–Mahmoody (2009)**: black-box separation between
  key exchange and one-way functions in the random-oracle model.
-/
