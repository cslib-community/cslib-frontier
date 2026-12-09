/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.SingleTape.MultiTapeSim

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
    Cslib.Turing.SingleTapeTM.decidesByHead_ofMultiTapeTM,
    Cslib.Turing.SingleTapeTM.computesInTimeAndSpace_toMultiTapeTM,
    Turing.MultiTapeTM.computesInTimeAndSpace_palindromeTM
  ]
  review := .recorded
  scope := "Deterministic Turing machine simulation bridges between SingleTapeTM and binary \
    MultiTapeTM: (1) any k-work-tape binary MultiTapeTM halting in T steps with single-bit output \
    [b] is simulated by a SingleTapeTM answering under the head within 25 * (n + T + 1) ^ 2 steps \
    via multi-track cells and four linear sweeps per step; (2) any SingleTapeTM over a finite \
    alphabet deciding under the head in t steps is simulated by a binary MultiTapeTM with \
    ⌈log₂ |Symbol|⌉ + 1 work tapes in 2 * n + t + 3 steps; (3) an explicit 4-state, 1-work-tape \
    binary MultiTapeTM decides binary palindromes in 3 * w.length + 4 steps."
