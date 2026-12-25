/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Selective.Chain
import CslibFrontier.Computability.Complexity.Classes.Selective.Downward

/-!
# Collected results: selectivity and downward self-reducibility
-/

register_result "downward-self-reducible-pspace-and-psel-eq-p" where
  title := "Downward self-reducible sets lie in PSPACE and intersect PSel in P"
  topic := "complexity classes"
  sources := [
    { paper := Balcazar1990, theorem := unverified, locator := unverified },
    { paper := BuhrmanTorenvliet1996, theorem := unverified, locator := unverified },
    { paper := HemaspaandraTorenvliet2003, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.DownwardSelfReducible.mem_PSPACE,
    Cslib.Complexity.DownwardSelfReducible.mem_P_of_mem_PSel,
    Cslib.Complexity.mem_P_iff_downwardSelfReducible_and_mem_PSel,
    Cslib.Complexity.DownwardSelfReducible.mem_P_of_mem_PSel_of_range_mem_P,
    Cslib.Complexity.DisjunctiveDownwardSelfReducible.mem_P_of_mem_PSel,
    Cslib.Complexity.ConjunctiveDownwardSelfReducible.mem_P_of_mem_PSel
  ]
  corollaries := [
    Cslib.Complexity.SAT.downwardSelfReducible,
    Cslib.Complexity.SAT.disjunctiveDownwardSelfReducible
  ]
  scope := "DownwardSelfReducible.mem_PSPACE and the disjunctive/conjunctive P-selective \
    collapses hold unconditionally over every instance encoding enc : α ↪ List Bool. General \
    adaptive Turing downward self-reducibility intersected with PSel equals P unconditionally on \
    encBits and over every encoding enc with Set.range enc ∈ P encBits."
  review := .recorded
  reviewNote := "Pending independent non-author source check of theorem numbers in Balcazar1990, \
    BuhrmanTorenvliet1996, and HemaspaandraTorenvliet2003."

register_result "psel-ptt-dtt-ctt-closure" where
  title := "P-selective sets are closed under positive, disjunctive, and conjunctive truth-table \
    reductions"
  topic := "complexity classes"
  sources := [
    { paper := Selman1979, theorem := unverified, locator := unverified },
    { paper := HemaspaandraTorenvliet2003, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.PolyTimePTTReducible.mem_PSel,
    Cslib.Complexity.PolyTimeDTTReducible.mem_PSel,
    Cslib.Complexity.PolyTimeCTTReducible.mem_PSel,
    Cslib.Complexity.P_eq_NP_of_mem_PSel_of_ptt,
    Cslib.Complexity.P_eq_NP_of_mem_PSel_of_dtt,
    Cslib.Complexity.P_eq_NP_of_mem_PSel_of_ctt
  ]
  corollaries := [
    Cslib.Complexity.SAT.mem_P_of_polyTimePTTReducible_mem_PSel
  ]
  scope := "Unconditional over every pair of instance encodings encA, encB. Proves the \
    Buhrman–Torenvliet–van Emde Boas positive truth-table closure theorem (textbook presentation \
    in HemaspaandraTorenvliet2003) using total non-transitive selector covering chains \
    (selectorChain, selectorIndexOrder) without assuming Inhabited or a decoder."
  review := .recorded
  reviewNote := "Pending independent non-author source check of theorem numbers in Selman1979 and \
    HemaspaandraTorenvliet2003 (which presents the Buhrman–Torenvliet–van Emde Boas PTT closure)."
