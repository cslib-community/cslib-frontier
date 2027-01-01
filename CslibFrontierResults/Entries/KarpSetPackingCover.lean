/-
Copyright (c) 2027 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.SetCover.NPComplete
import CslibFrontier.Computability.Complexity.Problems.SetPacking

/-! # NP-completeness of Set Packing and Set Cover (Karp's list) -/

register_result "karp-set-packing" where
  title := "Set Packing is NP-complete"
  topic := "NP-completeness"
  sources := [
    { paper := Karp1972, theorem := "SET PACKING", locator := unverified },
    { paper := GareyJohnson1979, theorem := "Problem SP3 (SET PACKING)", locator := unverified }
  ]
  theorems := [Cslib.Complexity.SetPacking_npComplete]
  corollaries := [
    Cslib.Complexity.SetPacking.mem_NP,
    Cslib.Complexity.polyTimeReducible_IndependentSet_SetPacking,
    Cslib.Complexity.SetPacking_npHard
  ]
  review := .recorded
  reviewNote := "Primary-source check pending (tracking issue \
    https://github.com/cslib-community/cslib-frontier/issues/25817)."
  scope := "Instances pair a list of sets of natural numbers (the indexed family {S_j}) with a \
    binary target k under encSetPacking; a yes-instance has at least k positions of the list \
    whose sets are pairwise disjoint. Any k is allowed, and a set listed twice occupies two \
    positions, as in an indexed family. Native NP (a certificate selects positions) and a \
    native polynomial-time Karp reduction from IndependentSet: one set per distinct declared \
    vertex, listing the positions of the proper edges at that vertex. The source's reduction \
    from CLIQUE is the same construction on the complement graph and is not stated \
    separately. Concrete witnesses are checked in \
    CslibFrontierTests/Computability/Complexity/Problems/SetSystems.lean."

register_result "karp-set-cover" where
  title := "Set Cover is NP-complete, in Karp's form"
  topic := "NP-completeness"
  sources := [
    { paper := Karp1972, theorem := "SET COVERING", locator := unverified },
    { paper := GareyJohnson1979, theorem := "Problem SP5 (MINIMUM COVER)", locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.SetCover_inter_groundIsUnion_npComplete,
    Cslib.Complexity.SetCover_npComplete
  ]
  corollaries := [
    Cslib.Complexity.SetCover_npHard,
    Cslib.Complexity.polyTimeReducible_HittingSet_SetCover,
    Cslib.Complexity.HittingSet.toUnionSetCover_mem_iff,
    Cslib.Complexity.HittingSet.groundIsUnion_toUnionSetCover
  ]
  review := .recorded
  reviewNote := "Primary-source check pending (tracking issue \
    https://github.com/cslib-community/cslib-frontier/issues/25817)."
  scope := "SetCover asks whether at most a binary budget of the listed sets, selected by \
    position, cover every element of a ground list (encSetCover); SetCover_npComplete is its \
    NP-completeness, the form of Problem SP5. Karp's SET COVERING has no separate ground list \
    and asks for at most k members of the family whose union is the union of the family: \
    these are the instances with SetSystem.GroundIsUnion, and \
    SetCover_inter_groundIsUnion_npComplete proves that SetCover restricted to them is \
    NP-complete (instances not of that form are rejected, and the form is decidable in \
    polynomial time). Any budget is allowed. Hardness is a native polynomial-time Karp \
    reduction from HittingSet through the incidence dual HittingSet.toSetCover, whose elements \
    to cover are the positions of the listed subsets; HittingSet.toUnionSetCover keeps the dual \
    when its ground list is the union of its sets and otherwise returns a fixed instance of \
    Karp's form without a cover. The source's reduction from NODE COVER is not stated \
    separately. Concrete witnesses are checked in \
    CslibFrontierTests/Computability/Complexity/Problems/SetSystems.lean."
