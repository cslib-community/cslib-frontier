/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.MultiTape.ToSingleTape.Correct
import CslibFrontier.Computability.Machines.Turing.SingleTape.MultiTapeSim
import CslibFrontier.Computability.Machines.Turing.MultiTape.Palindrome

/-!
# Collected results: Single-tape / multi-tape Turing machine simulations and palindromes
-/

register_result "single-multi-tape-tm-simulation" where
  title := "Quadratic multi-tape to single-tape Turing machine simulation, linear reverse \
    simulation, and linear-time 2-tape palindrome decider"
  topic := "time complexity"
  sources := [
    { paper := AroraBarak07,
      theorem := "Section 1.2.1 Example 1.6, Section 1.2.2 Claim 1.9, and Exercise 1.10",
      locator := "Princeton web draft (book.pdf), printed p1.7–p1.11 and p1.23 \
        (PDF pp. 33–37 and 49)" }
  ]
  theorems := [
    Turing.MultiTapeTM.outputsWithinTime_toSingleTape,
    Turing.MultiTapeTM.outputsWithinTime_toSingleTape_of_computesInTimeAndSpace
  ]
  corollaries := [
    Cslib.Turing.SingleTapeTM.computesInTimeAndSpace_toMultiTapeTM,
    Turing.MultiTapeTM.computesInTimeAndSpace_palindromeDecider
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Checked both theorems and both corollaries in \
    SingleMultiTapeSimulation.lean for faithfulness and non-vacuity. Verified AroraBarak07 \
    against Princeton web draft (https://theory.cs.princeton.edu/complexity/book.pdf, SHA-256 \
    da0881782a35bde6) at §1.2.1 Ex. 1.6 (p1.7–p1.9 / PDF pp. 33–35), §1.2.2 Claim 1.9 \
    (p1.10–p1.11 / PDF pp. 36–37), and Exer. 1.10 (p1.23 / PDF p. 49). Moved paywalled \
    Hennie1965, Sipser2013, and AroraBarak09 credits to scope."
  scope := "Deterministic Turing machine simulation bridges between SingleTapeTM and MultiTapeTM: \
    (1) any k-work-tape MultiTapeTM over a finite alphabet halting in t steps with output y is \
    simulated by a canonical-output SingleTapeTM within 4 * (2 * k + 10) ^ 2 * (t + 1) * \
    (x.length + t + 1) steps (outputsWithinTime_toSingleTape and \
    outputsWithinTime_toSingleTape_of_computesInTimeAndSpace); (2) any SingleTapeTM over a finite \
    alphabet deciding under the head in t steps is simulated by a binary MultiTapeTM with \
    ⌈log₂ |Symbol|⌉ + 1 work tapes in 2 * x.length + t + 3 steps \
    (computesInTimeAndSpace_toMultiTapeTM); (3) an explicit 3-state, 1-work-tape binary \
    MultiTapeTM decides binary palindromes in 3 * x.length + 3 steps and 3 * x.length + 4 work \
    cells (computesInTimeAndSpace_palindromeDecider). Historical/paywalled textbook credits: \
    Hennie (1965), Sipser (2013), and Arora–Barak (2009, CUP)."
