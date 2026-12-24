/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.PrefixSums.CellProbe.FredmanSaksRandomized.Instance
public import CslibFrontier.DataStructure.PrefixSums.CellProbe.FredmanSaksRandomized.Amortized
public import CslibFrontier.DataStructure.PrefixSums.CellProbe.FredmanSaksRandomized.Randomized
public import CslibFrontier.DataStructure.PrefixSums.CellProbe.FredmanSaksRandomized.SpecBridge

/-!
# Amortized-update, single-query Fredman–Saks lower bounds for dynamic prefix parity

Barrel module extending `CslibFrontier/DataStructure/PrefixSums/CellProbe/LowerBound.lean` with
amortized-update, worst-case (expected) single-query **Fredman–Saks (1989)** lower bounds
`t_q = Ω(log n / log (t_u (w + 1)))` [FredmanSaks1989] for:

1. **Deterministic schemes with amortized updates and worst-case single-query probes**
   (`FredmanSaksRandomized.Amortized`): step-indexed schemes
   `D : Cslib.CellProbe.IndexedScheme Op Result S w` bounded in total (amortized) update probes
   across update-only sequences and in unamortized single-query probes on reachable post-update
   memories.
2. **Las Vegas (zero-error) randomized schemes with amortized expected updates and worst-case
   expected single-query probes** (`FredmanSaksRandomized.Randomized`):
   `Cslib.CellProbe.Randomized.Scheme`, via cell-probe Yao averaging
   (`Cslib.CellProbe.Randomized.Scheme.runSeq_eq_indexedSchemeLaw_bind`, [Yao1977]) with
   simultaneous two-budget coin fixing on update and single-query probes.
3. **Certified `PrefixSums.spec (ZMod 2)` implementations** (`FredmanSaksRandomized.SpecBridge`):
   amortized-update, worst-case (expected) single-query bridges to deterministic
   `DataStructure.CellProbe.StateTransitionImpl`, randomized
   `DataStructure.CellProbe.Randomized.StateTransitionImpl`, and `ObliviousSequenceImpl` (reading
   `C.charge` only on `.add` and taking an unamortized post-update single-query `.sum` probe
   bound).

## Main definitions

* `Cslib.DataStructure.PrefixSums.CellProbe.FSInput`: bit-assignment inputs for the `β ^ L`-step
  amortized chronogram sequence.
* `Cslib.DataStructure.PrefixSums.CellProbe.fsUpdates`,
  `Cslib.DataStructure.PrefixSums.CellProbe.fsPrefix`,
  `Cslib.DataStructure.PrefixSums.CellProbe.fsQueryIdx`,
  `Cslib.DataStructure.PrefixSums.CellProbe.fsFullSeq`,
  `Cslib.DataStructure.PrefixSums.CellProbe.fsAnswer`: the bit-reversed update sequence, prefixes,
  query indices, full sequences, and target parity answers.
* `Cslib.DataStructure.PrefixSums.CellProbe.FSAnswersOn`: pointwise correctness on a single
  `(t, X, q)` chronogram instance.
* `Cslib.DataStructure.PrefixSums.CellProbe.AnswersQueriesRandomized`: zero-error (Las Vegas)
  correctness for a randomized cell-probe scheme on dynamic prefix parity.

## Main results

* `Cslib.DataStructure.PrefixSums.CellProbe.card_fs_mul_le_sum_probes`,
  `Cslib.DataStructure.PrefixSums.CellProbe.le_mul_of_amortized`: sum-form (amortized-update,
  average single-query) and probe-depth (amortized-update, worst-case single-query) Fredman–Saks
  bounds for step-indexed deterministic schemes.
* `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_amortized`,
  `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_amortized_word`: logarithmic
  amortized-update, worst-case single-query Fredman–Saks lower bounds on `Op n`.
* `Cslib.DataStructure.PrefixSums.CellProbe.le_mul_expectedProbes_of_randomized`,
  `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_randomized`,
  `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_randomized_word`: Las Vegas randomized
  amortized-update, average/worst-case expected single-query Fredman–Saks lower bounds via
  two-budget Yao averaging [Yao1977].
* `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_prefixSums_det_stateTransitionImpl`,
  `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_prefixSums_rand_stateTransitionImpl`,
  `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_prefixSums_obliviousSequenceImpl`:
  amortized-update, worst-case (expected) single-query bridges to certified
  `PrefixSums.spec (ZMod 2)` implementations (reading `C.charge` on `.add` only).

## Scope

* **Initial potential inside the logarithm base:** the logarithmic lower bounds fold `initPot`
  (or `C.initPotential`) additively into the update cost `initPot + tu` inside the base
  `β = max 32 (32 * (initPot + tu) * ((c + 1) * w + 1))` (and `64 * (initPot + tu) * ...` in the
  randomized case), via the coarse bound `initPot ≤ β ^ L * initPot`. Consequently, the full
  asymptotic trade-off `t_q = Ω(log n / log (t_u (w + 1)))` applies when `initPot = O(tu)` (in
  particular `initPot = 0`), whereas `initPot = Θ(n)` makes `Nat.log β n` degenerate.
* **Unamortized single-query probes (mutating amortized-query schemes excluded):** every theorem in
  this directory amortizes only update-only sequences (`htu`), while bounding query probes per
  single query (`htq`) on memories reachable after update-only sequences `ops`: worst-case
  deterministic `(D.step ops.length (.query i)).probes (D.runSeq ops).2 ≤ tq` (or
  `(P.step (.sum len)).probes (P.runSeq ops).2 ≤ tq`), and in the randomized case worst-case
  expected `P.expectedStepProbes ops (.query i) ≤ tq` (or
  `P.expectedStepProbes ops (.sum len) ≤ tq`) averaged over `P.init` and all internal coins of
  `ops` and the query (rather than worst-case over arbitrary or unreachable memories). Mutating
  amortized-query schemes that spend potential saved during updates to rebuild or flush a buffer
  during a query are therefore excluded; see the buffered `StateTransitionImpl` scope witness in
  the `FredmanSaksRandomized` test suite (`witness_buffered_sum_charge_lt_postUpdate_probes`).
* **Unused `.sum` charges in `SpecBridge`:** all three bridges in
  `FredmanSaksRandomized.SpecBridge` read `C.charge` only on in-bounds `.add` operations (`htu`)
  and leave `C.charge` on `.sum` unused (`htq` bounds the single-query probe count directly, unlike
  the fully amortized Pătraşcu–Demaine bridge in `InformationTransfer.lean`, which reads `C.charge`
  on both `.add` and `.sum`).
* **Preserved public names:** existing public theorem names (`le_mul_of_amortized`,
  `log_le_of_amortized`, `log_le_of_amortized_word`, `log_le_of_randomized`, etc.) are retained for
  API stability; all have the amortized-update, single-query scope documented above.

## References

* [M. L. Fredman and M. E. Saks, *The cell probe complexity of dynamic data
  structures*][FredmanSaks1989]
* [A. C.-C. Yao, *Probabilistic Computations: Toward a Unified Measure of Complexity*][Yao1977]
-/
