/-
Copyright (c) 2027 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.BinPacking

/-! # Strong NP-completeness of bin packing -/

register_result "garey-johnson-bin-packing" where
  title := "Bin Packing is strongly NP-complete"
  topic := "NP-completeness"
  sources := [
    { paper := GareyJohnson1979, theorem := "Problem SR1 (BIN PACKING)", locator := unverified }
  ]
  theorems := [Cslib.Complexity.BinPacking_npComplete_unary,
    Cslib.Complexity.BinPacking_positive_npHard_unary, Cslib.Complexity.BinPacking_npComplete,
    Cslib.Complexity.BinPacking_two_npHard]
  review := .recorded
  reviewNote := "No primary-source check: GareyJohnson1979 (W. H. Freeman, 1979, Problem SR1) \
    could not be retrieved, so the statement below has not been compared with the printed entry."
  scope := "Instances pair the library's BinPackingInstance (a list of item sizes and a \
    capacity) with a number of bins; a yes-instance has a packing (the library's IsPacking: bins \
    holding exactly the items, with multiplicity, each summing to at most the capacity) into at \
    most that many bins. BinPacking.mem_iff restates this as an assignment of a bin below the \
    number of bins to every item, a position of the list. Items of equal size are different \
    items. Sizes, capacity and number of bins may be any natural numbers; \
    BinPacking_positive_npHard_unary states hardness on the instances with positive sizes, \
    capacity and number of bins. Strong NP-completeness is stated as NP-completeness \
    with every number in unary (encBinPackingDecisionUnary), by a native reduction from \
    ThreePartition in unary with numGroups bins of capacity target; NP-completeness in binary \
    follows. Native NP, with one bin number per item as the certificate. BinPacking_two_npHard \
    gives hardness with two bins from Partition; other fixed numbers of bins, pseudo-polynomial \
    algorithms and approximation are not covered."
