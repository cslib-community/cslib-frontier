/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Space.SubLogLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.ConstantSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SubLogLogSpace

/-!
# Collected results: sub-`log log n` space gap and regular languages
-/

register_result "subloglog-space-gap" where
  title := "Sub-log-log space collapses to the regular languages (DSPACE and NSPACE)"
  topic := "space complexity"
  sources := [
    { paper := StearnsHartmanisLewis1965, theorem := unverified, locator := unverified },
    { paper := HopcroftUllman1969, theorem := unverified, locator := unverified },
    { paper := CaludeHromkovic1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.DSPACE_eq_isRegular_of_isLittleO_log_log,
    Cslib.Complexity.NSPACE_eq_isRegular_of_isLittleO_log_log
  ]
  corollaries := [
    Turing.MultiTapeNTM.exists_const_runsInSpace_of_isLittleO_log_log,
    Turing.MultiTapeNTM.isRegular_of_isLittleO_log_log,
    Turing.MultiTapeNTM.isRegular_of_constSpace,
    Turing.MultiTapeTM.decidableInTimeAndSpace_zeroSpace_of_isRegular
  ]
  review := .recorded
  scope := "Native finite-state binary off-line multi-tape Turing machines (MultiTapeTM and \
    MultiTapeNTM, with read-only two-way endmarked input tape, k two-way work tapes, and \
    write-only output tape) on raw binary words (encBits), measuring space by visited work-tape \
    cells (RunsInSpace, absorbing affine constants c₁ * s n + c₂ in DSPACE and NSPACE). Proves \
    DSPACE encBits s = NSPACE encBits s = {L : Language Bool | L.IsRegular} whenever \
    s n = o(log log n), with no monotonicity, constructibility, or computability hypothesis on s, \
    plus the underlying constant-space collapse for arbitrary finite alphabets and the simulation \
    into Cslib.Automata.TwoWayNA. Cited texts StearnsHartmanisLewis1965, HopcroftUllman1969, and \
    CaludeHromkovic1997 were not inspected firsthand (locators unverified)."
