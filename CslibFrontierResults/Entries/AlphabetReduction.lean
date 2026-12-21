/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.MultiTape.AlphabetReduction.TimeSpace

/-! # Collected results: alphabet reduction for multitape Turing machines -/

register_result "multitape-alphabet-reduction" where
  title := "Alphabet reduction: a k-tape machine over Γ is simulated by a k-tape machine whose \
    work tapes hold only the blank and one symbol, in 3⌈log₂ (|Γ| + 1)⌉ times the time and \
    2⌈log₂ (|Γ| + 1)⌉ + 1 times the space"
  topic := "time complexity"
  sources := [
    { paper := Reischuk1999, theorem := "Theorem 1.4.10 (Alphabet-Reduktion)",
      locator := "p. 54; the classes DTimeSpace_G p. 49, time and space Definition 1.4.2 p. 46, \
        space Definition 1.1.2 pp. 7–8, linear work tapes p. 9, k-tape TMs p. 11" },
    { paper := AroraBarak07, theorem := "Claim 1.8",
      locator := "Web draft 2007-01-08, Section 1.2.2, printed p. 19 (p1.9); PDF p. 35" }
  ]
  theorems := [Turing.MultiTapeTM.exists_computesFunInTimeAndSpace_of_finite_alphabet]
  corollaries := [Turing.MultiTapeTM.ComputableInTimeAndSpace.of_finite_alphabet,
    Turing.MultiTapeTM.ComputesInTimeAndSpace.alphabetReduce]
  review := .recorded
  scope := "Deterministic machine tm : Turing.MultiTapeTM k Γ Q (read-only two-way input tape \
    between blank end cells, k work tapes infinite in both directions, write-only output tape, \
    one alphabet for all tapes, the blank not in Γ) with finite Γ and Q, computing f on inputs \
    and outputs given by binary encodings embedded in Γ by ι : Bool ↪ Γ, within time t a and \
    space s a (work-tape cells visited by the heads, start cells included, summed over the tapes; \
    both bounds per input). The simulator has k work tapes over Bool and finitely many states, \
    reads the input unencoded, computes f within 3 * w * t a steps and (2 * w + 1) * s a cells \
    for w = Nat.clog 2 (card Γ + 1), and its work tapes hold only the blank and true. Reischuk: \
    every language in DTimeSpace_k(T, S) is accepted by an O(T)-time- and O(S)-space-bounded \
    k-tape DTM using only a two-element alphabet such as {β, 1} in its storage. His k tapes are \
    linear (Section 1.1.2, p. 11), with the natural numbers or the integers as cells, infinite in \
    one direction or in both (p. 9); ours are the two-way case, and the simulator uses cells left \
    of its start cell. His theorem leaves open whether the input has its own tape (nothing in \
    Section 1.4 says); we settle it with a separate input tape and output tape besides the k work \
    tapes, so his k is our k. His general rule (Section 1.1.2), the input on the first tape, is \
    not treated here. \
    His proof codes each symbol, the blank included, as log |Σ| bits with β for 0; that is \
    AlphabetReduction.BlockCode.blankZero. His time bound holds on every input (Definition \
    1.4.2), as ours. His space counts the cells a head enters (Definition 1.1.2), as ours, but \
    not a cell entered and never left with its blank unchanged, while ours counts start cells: on \
    the same computation the two differ by at most k, so a machine of space S in his measure has \
    space at most S + k here, and the simulator space at most (2 * w + 1) * (S + k) in either \
    measure, which is O(S) for fixed k and S ≥ 1. His convention allows computations using no \
    storage; here space 0 is possible only with no work tapes. Deviations: his input alphabet Σ_E \
    is arbitrary, ours binary, since one alphabet serves all tapes here; he states languages, we \
    compute functions (a language is its characteristic function). Arora and Barak: f : {0,1}* → \
    {0,1}, T time-constructible, bound 4⌈log |Γ|⌉T over {0,1,□,▷}, for machines whose k tapes \
    include the input tape and a read-write output tape, all infinite in one direction with ▷ in \
    the first cell. Covered only in part (audit row 1.8 Partial): the result is in the native \
    model, and no conversion between their tape model and the native one is supplied. Native \
    tapes are infinite in both directions, so no start symbol is needed; neither the Boolean \
    range nor constructibility is assumed; for comparison only, their alphabet for a machine over \
    Γ is Γ ∪ {□, ▷}, so our bound is numerically within theirs. The Archive of Formal Proofs \
    entry SalamonWehar2026 proves the reduction for nondeterministic machines on one-way tapes \
    with a left-end marker, over {□, ▷, 0, 1}."
