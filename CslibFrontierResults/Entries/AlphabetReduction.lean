/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.MultiTape.AlphabetReduction

/-! # Collected results: alphabet reduction for multitape Turing machines -/

register_result "multitape-alphabet-reduction" where
  title := "Alphabet reduction: a k-tape machine over Γ is simulated by a binary k-tape machine \
    in 3⌈log₂ |Γ|⌉ times the time and 2⌈log₂ |Γ|⌉ + 1 times the space"
  topic := "time complexity"
  sources := [
    { paper := Reischuk1999, theorem := "Theorem 1.4.10 (Alphabet-Reduktion)",
      locator := "p. 54" },
    { paper := AroraBarak07, theorem := "Claim 1.8",
      locator := "Web draft 2007-01-08, Section 1.2.2, printed p. 19 (p1.9); PDF p. 35" }
  ]
  theorems := [Turing.MultiTapeTM.exists_computesFunInTimeAndSpace_of_finite_alphabet,
    Turing.MultiTapeTM.ComputesInTimeAndSpace.alphabetReduce,
    Turing.MultiTapeTM.alphabetReduce_runFrom]
  corollaries := [Turing.MultiTapeTM.ComputableInTimeAndSpace.of_finite_alphabet]
  review := .recorded
  scope := "Deterministic machine tm : Turing.MultiTapeTM k Γ Q (read-only input tape, k two-way \
    work tapes, write-only output tape) with finite Γ and Q, computing f on inputs and outputs \
    given by binary encodings and embedded in Γ by ι : Bool ↪ Γ, within time t a and space \
    s a. The simulator has k work tapes over Bool and finitely many states, reads the input \
    unencoded, and computes f within 3 * Nat.clog 2 (card Γ) * t a steps and \
    (2 * Nat.clog 2 (card Γ) + 1) * s a work cells. Reischuk states (in translation) that every \
    language in DTimeSpace_k(T, S) can be accepted by an O(T)-time-bounded and \
    O(S)-space-bounded k-tape DTM that uses only a two-element alphabet, such as {β, 1}, in its \
    storage; his proof calls β the blank symbol. \
    His k-tape machines are introduced on p. 26 with k tapes and no separate input tape; that \
    the theorem uses this model was not checked. Here the input tape is separate from the k \
    work tapes. \
    Here the constants are explicit, and the work tapes are over Bool, with a blank besides, as \
    everywhere in this library. Arora and Barak \
    state f : {0,1}* → {0,1} with T time-constructible and the bound 4⌈log |Γ|⌉T over \
    {0,1,□,▷}; native tapes are infinite in both directions, so no start \
    symbol is needed, and neither the Boolean range nor constructibility is assumed. The \
    block code is that of the Archive of Formal Proofs entry SalamonWehar2026, which also \
    covers nondeterministic machines."
