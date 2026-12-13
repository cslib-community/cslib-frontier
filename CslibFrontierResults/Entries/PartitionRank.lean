/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Tensor.PartitionRank.AllFields
import CslibFrontier.Foundations.LinearAlgebra.Tensor.PartitionRank.LargeField
import CslibFrontier.Foundations.LinearAlgebra.Tensor.PartitionRank.Subadditivity

/-!
# Collected results: analytic-rank subadditivity and partition-rank bounds over finite fields
-/

register_result "lovett-analytic-rank-subadditivity" where
  title := "Lovett's analytic-rank subadditivity over every finite field"
  topic := "additive combinatorics and multilinear algebra"
  sources := [
    { paper := Lovett2019,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Tensor.card_sliceZeroFinset_mul_le
  ]
  review := .recorded
  scope := "Unconditional pure-integer subadditivity inequality \
    |(sliceZeroFinset j S)| * |(sliceZeroFinset j T)| ≤ \
    (∏ k ≠ j, |V k|) * |(sliceZeroFinset j (S + T))| for all d-linear forms S, T over \
    arbitrary finite fields F, proved via primitive complex additive characters."

register_result "moshkovitz-zhu-large-field-partition-rank" where
  title := "Linear partition-rank vs. analytic-rank bound over large finite fields"
  topic := "additive combinatorics and multilinear algebra"
  sources := [
    { paper := MoshkovitzZhu2022,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Tensor.hasPartitionRank_of_large_field
  ]
  review := .recorded
  scope := "Unconditional linear partition-rank bound HasPartitionRank ((2^(d - 1) - 1) * a) T \
    for d-linear forms (d ≥ 2) over any finite field F satisfying |F| ≥ prkFieldThreshold d a \
    (after MoshkovitzZhu2022)."

register_result "moshkovitz-zhu-all-fields-polylog-partition-rank" where
  title := "All-finite-fields polylogarithmic partition-rank vs. analytic-rank bound"
  topic := "additive combinatorics and multilinear algebra"
  sources := [
    { paper := MoshkovitzZhu2022,
      theorem := unverified,
      locator := unverified },
    { paper := Lovett2019,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Tensor.monotone_moshkovitzZhuPolylogBound,
    Cslib.Tensor.hasPartitionRank_moshkovitzZhuPolylogBound
  ]
  review := .recorded
  scope := "Unconditional all-finite-fields bound HasPartitionRank \
    (moshkovitzZhuPolylogBound (Fintype.card F) d a) T of order \
    O_d(a · (log_{|F|}(a + 1) + 1)^(d - 1)) via GaloisField base change from \
    hasPartitionRank_of_large_field and Lovett subadditivity. AllFields.lean also provides \
    conditional first-power logarithmic steps (analyticRank_extendTensor_le_of_multTensorRank_le \
    and hasPartitionRank_linear_log_of_multTensorRank_le) conditioned on linear-rank \
    d-fold multiplication-tensor decompositions; unconditional elimination of the (d - 1)-th \
    logarithmic power awaits algebraic-geometry function-field multiplication-rank bounds \
    (Riemann–Roch, Hasse–Weil, García–Stichtenoth)."
