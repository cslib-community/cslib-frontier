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
    { paper := Hennie1965, theorem := unverified, locator := unverified },
    { paper := Sipser2013, theorem := unverified, locator := unverified },
    { paper := AroraBarak09, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Turing.MultiTapeTM.outputsWithinTime_toSingleTape,
    Turing.MultiTapeTM.outputsWithinTime_toSingleTape_of_computesInTimeAndSpace
  ]
  corollaries := [
    Cslib.Turing.SingleTapeTM.computesInTimeAndSpace_toMultiTapeTM,
    Turing.MultiTapeTM.computesInTimeAndSpace_palindromeDecider
  ]
  review := .recorded
  scope := "Deterministic Turing machine simulation bridges between SingleTapeTM and MultiTapeTM: \
    (1) any k-work-tape MultiTapeTM over a finite alphabet halting in t steps with output y is \
    simulated by a canonical-output SingleTapeTM within 4 * (2 * k + 10) ^ 2 * (t + 1) * \
    (x.length + t + 1) steps (outputsWithinTime_toSingleTape and \
    outputsWithinTime_toSingleTape_of_computesInTimeAndSpace); (2) any SingleTapeTM over a finite \
    alphabet deciding under the head in t steps is simulated by a binary MultiTapeTM with \
    ⌈log₂ |Symbol|⌉ + 1 work tapes in 2 * x.length + t + 3 steps \
    (computesInTimeAndSpace_toMultiTapeTM); (3) an explicit 3-state, 1-work-tape binary \
    MultiTapeTM decides binary palindromes in 3 * x.length + 3 steps and 3 * x.length + 4 work \
    cells (computesInTimeAndSpace_palindromeDecider)."
