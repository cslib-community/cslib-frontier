/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ApproxAgreement.Model
public import CslibFrontier.Computability.Distributed.ApproxAgreement.Impossibility
public import CslibFrontier.Computability.Distributed.ApproxAgreement.AsyncProtocol

/-!
# Unit-interval fixed-horizon approximate Byzantine agreement

Unit-interval (`[0, 1]`), fixed-horizon (`R`-round) deterministic synchronous (`3t < n`) and
single-hop asynchronous (`5t < n`) approximate Byzantine agreement protocols
(`SolvesUnitSyncApproxAgreement`, `SolvesUnitAsyncApproxAgreement`), together with arbitrary-range
`(hi - lo) / 2 ^ R` multi-round contraction and `2 ≤ n ≤ 3t` unit-interval impossibility bounds.

These declarations formalize bounded-input, fixed-horizon milestone steps toward `#7116` and `#3261`
after the nonterminating approximation phases (Algorithm $S_0$ in Section 3, Lemma 6, p. 506;
Algorithm $A_0$ in Section 4, Lemma 8, p. 509; and the fixed-round problem variant in Section 7,
p. 516) of [Dolev, Lynch, Pinter, Stark and Weihl][DolevLynchPinterStarkWeihl1986] — not the
unbounded-input, dynamically halting Theorems 1 and 2 of that paper. Theorems 1 and 2 of
[DolevLynchPinterStarkWeihl1986] accept arbitrary real inputs without a pre-agreed horizon `R`,
computing process-dependent halting horizons `H = ⌈log_c(δ(V) / ε)⌉` from round-1 / round-0
`reduce^{2t}` views and echoing `(v, halted)` tags (Algorithms $S$ and $A$, Figures 1–2), and use
`f_{t, t}` / `f_{2t, t}` representative means rather than the two-endpoint midpoint `midTrim`.

## Contrast with exact consensus and FLP

* **Unit-interval synchronous threshold (`exists_solvesUnitSyncApproxAgreement_iff`):** for any
  `0 < ε < 1` over an Archimedean linearly ordered field `K`, a deterministic synchronous protocol
  on `P` solves `SolvesUnitSyncApproxAgreement t R ε` for some fixed horizon `R` **if and only if**
  `Fintype.card P ≤ 1 ∨ 3 * t < Fintype.card P`. Relaxing exact agreement (`ε = 0`) to `ε < 1` on
  `[0, 1]` inputs leaves the `3t + 1` synchronous fault threshold unchanged
  (`not_solvesUnitSyncApproxAgreement`, adapting
  [Fischer, Lynch and Merritt][FischerLynchMerritt1985]), while `syncApproxProtocol` contracts any
  honest input interval `[lo, hi]` by `2 ^ R` over `R` rounds without relay trees
  (`syncApproxProtocol_abs_decision_sub_le`).
* **Unit-interval asynchronous solvability despite FLP (`exists_solvesUnitAsyncApproxAgreement`):**
  whereas exact deterministic asynchronous binary consensus (`{0, 1}` inputs, `ε = 0`) is
  impossible on `n ≥ 2` processes even against a single crash fault (`Cslib.FLP`), for **every**
  `0 < ε` and `5 * t < Fintype.card P` there is a fixed horizon `R` for which the deterministic
  single-hop round-tagged protocol `asyncApproxProtocol` terminates under fair message delivery
  (`asyncApproxProtocol_terminates`), preserves every honest input interval `[lo, hi]`
  (`asyncApproxProtocol_mem_Icc`), contracts the honest output spread to `(hi - lo) / 2 ^ R`
  (`asyncApproxProtocol_abs_sub_le`), and therefore satisfies
  `SolvesUnitAsyncApproxAgreement t ε`.
* **Asynchronous `2 ≤ n ≤ 3t` impossibility (`not_solvesUnitAsyncApproxAgreement`):** no
  deterministic asynchronous protocol achieves `SolvesUnitAsyncApproxAgreement t ε` with `ε < 1`
  when `2 ≤ Fintype.card P ≤ 3 * t`, proved via `AsyncByzantine.Protocol.replay_subset_mTr`. Note
  that Theorem 2 of [Dolev, Lynch, Pinter, Stark and Weihl][DolevLynchPinterStarkWeihl1986]
  likewise requires `5t < n` (`n ≥ 5t + 1`); closing the asynchronous resilience gap `3t < n ≤ 5t`
  via multi-hop witness techniques beyond [DolevLynchPinterStarkWeihl1986] (see Section 7, p. 515)
  is tracked separately under `#3261`.

## Main definitions

* `Cslib.Distributed.ApproxAgreement.SolvesUnitSyncApproxAgreement`: unit-interval
  (`x k ∈ [0, 1]`), fixed-horizon (`R`-round) synchronous `ε`-approximate Byzantine agreement for
  `Cslib.Distributed.Byzantine.SyncProtocol P K K S M`.
* `Cslib.Distributed.ApproxAgreement.syncApproxProtocol`: fixed-horizon synchronous iterative
  `multisetMidTrim` protocol (`3 * t < Fintype.card P`), after Algorithm $S_0$ of
  [DolevLynchPinterStarkWeihl1986].
* `Cslib.Distributed.ApproxAgreement.AsyncProtocol`: deterministic multi-input asynchronous
  Byzantine protocol reusing `Cslib.Distributed.AsyncByzantine`'s authenticated LTS configurations.
* `Cslib.Distributed.ApproxAgreement.AsyncProtocol.SolvesUnitAsyncApproxAgreement`: unit-interval
  (`x k ∈ [0, 1]`) asynchronous `ε`-approximate Byzantine agreement under fair delivery.
* `Cslib.Distributed.ApproxAgreement.RoundMsg`,
  `Cslib.Distributed.ApproxAgreement.AsyncApproxState`,
  `Cslib.Distributed.ApproxAgreement.asyncApproxProtocol`: fixed-horizon (`R`-round) single-hop
  round-tagged asynchronous approximate agreement protocol (`5 * t < Fintype.card P`), after
  Algorithm $A_0$ of [DolevLynchPinterStarkWeihl1986].

## Main results

* `Cslib.Distributed.ApproxAgreement.syncApproxProtocol_decision_mem_Icc`,
  `Cslib.Distributed.ApproxAgreement.syncApproxProtocol_abs_decision_sub_le`: arbitrary-interval
  convex-hull validity and `(hi - lo) / 2 ^ R` contraction of `syncApproxProtocol` for
  `3 * t < Fintype.card P`.
* `Cslib.Distributed.ApproxAgreement.not_solvesUnitSyncApproxAgreement`: unit-interval
  synchronous impossibility for `2 ≤ Fintype.card P ≤ 3 * t` and `ε < 1`.
* `Cslib.Distributed.ApproxAgreement.exists_solvesUnitSyncApproxAgreement_iff`: sharp threshold
  `Fintype.card P ≤ 1 ∨ 3 * t < Fintype.card P` for `SolvesUnitSyncApproxAgreement` (`0 < ε < 1`).
* `Cslib.Distributed.ApproxAgreement.asyncApproxProtocol_terminates`,
  `Cslib.Distributed.ApproxAgreement.asyncApproxProtocol_mem_Icc`,
  `Cslib.Distributed.ApproxAgreement.asyncApproxProtocol_abs_sub_le`: fair-delivery termination,
  arbitrary-interval convex-hull validity, and `(hi - lo) / 2 ^ R` contraction of
  `asyncApproxProtocol` for `5 * t < Fintype.card P`.
* `Cslib.Distributed.ApproxAgreement.exists_solvesUnitAsyncApproxAgreement`: solvability of
  `SolvesUnitAsyncApproxAgreement t ε` for `0 < ε` and
  `Fintype.card P ≤ 1 ∨ 5 * t < Fintype.card P`.
* `Cslib.Distributed.ApproxAgreement.AsyncProtocol.not_solvesUnitAsyncApproxAgreement`:
  unit-interval asynchronous impossibility for `2 ≤ Fintype.card P ≤ 3 * t` and `ε < 1`.

## References

* [D. Dolev, N. A. Lynch, S. S. Pinter, E. W. Stark, W. E. Weihl, *Reaching approximate agreement
  in the presence of faults*][DolevLynchPinterStarkWeihl1986]
* [M. J. Fischer, N. A. Lynch, M. Merritt, *Easy impossibility proofs for distributed consensus
  problems*][FischerLynchMerritt1985]
-/
