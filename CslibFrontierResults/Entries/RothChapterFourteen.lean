/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.ConvolutionalGenerator
import CslibFrontier.Foundations.Data.Code.ConvolutionalGeneratorChange
import CslibFrontier.Foundations.Data.Code.LinearStateMachineMap
import CslibFrontier.Foundations.Data.Code.LinearStateMachineObservability
import CslibFrontier.Foundations.Data.Code.LinearStateMachineReachability
import CslibFrontier.Foundations.Data.Code.LinearStateMachineRealization
import CslibFrontier.Foundations.Data.Code.TrellisAnticipation
import CslibFrontier.Foundations.Data.Code.TrellisLinearDistance
import CslibFrontier.Foundations.Data.Code.WynerAsh
import CslibFrontier.Probability.Coding.Bhattacharyya
import CslibFrontier.Probability.Coding.TrellisErrorBound

/-!
# Convolutional codes in Roth’s Chapter 14

Reachability, observability and realizations of linear finite-state machines, changes of generator
matrix, free distance, and the error probability of maximum-likelihood decoding.
-/

register_result "roth-linear-machine-structure" where
  title := "Reachability and observability of linear finite-state machines"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problems 14.8–14.11 and 14.13",
      locator := "Ch. 14, Problems, pp. 504–507" }
  ]
  theorems := [
    Cslib.Code.LinearStateMachine.irreducible_iff_rank,
    Cslib.Code.LinearStateMachine.exists_irreducible_isHom]
  corollaries := [
    Cslib.Code.LinearStateMachine.forall_exists_state_eq_iff,
    Cslib.Code.LinearStateMachine.mem_reachable_iff,
    Cslib.Code.LinearStateMachine.observable_iff_rank,
    Cslib.Code.LinearStateMachine.distinguishable_tfae,
    Cslib.Code.LinearStateMachine.exists_observable_isHom,
    Cslib.Code.LinearStateMachine.isHom_conj,
    Cslib.Code.LinearStateMachine.Irreducible.exists_state_eq]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth14-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25764#issuecomment-8299021535 Checked \
    Roth 2006, Ch. 14, pp. 504–507. Lean allows any field."
  scope := "The machines have k inputs, n outputs and m state coordinates over a field. A machine \
    is irreducible exactly when its reachability matrix has rank m, and then any two states are \
    joined by a path of every length at least m. Two states are distinguishable exactly when \
    their difference is not annihilated by the observability matrix, and then the first m outputs \
    differ for every input. A change of basis of the states and of the tags gives an equivalent \
    machine. Every machine has an irreducible submachine on its reachable states and an \
    observable quotient with the same outputs."

register_result "roth-rational-realization" where
  title := "Realization of rational generator matrices"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problems 14.17–14.19",
      locator := "Ch. 14, Problems, pp. 509–511" }
  ]
  theorems := [
    Cslib.Code.LinearStateMachine.exists_response_eq]
  corollaries := [
    Cslib.Code.LinearStateMachine.coe_mul_response_realization]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth14-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25764#issuecomment-8299021535 Checked \
    Roth 2006, Ch. 14, pp. 509–511. Lean allows any field and states full rank as independence \
    over the power series."
  scope := "Let a matrix of rational power series over a field have rows that are independent \
    over the power series, which for such entries is full row rank over the rational functions. \
    Then it is the response of a lossless, irreducible and observable machine. The corollary is \
    the realization with one shift register for each row."

register_result "roth-generator-change" where
  title := "Generator matrices of the same convolutional code"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "The matrix criterion in Theorem 14.7, and Problems 14.20 \
        (in part), 14.21 and 14.33",
      locator := "Ch. 14, §14.8, p. 500, and Problems, pp. 511–512 and 517" }
  ]
  theorems := [
    Cslib.Code.span_row_eq_iff,
    Cslib.Code.systematic_tfae]
  corollaries := [
    Cslib.Code.nonCatastrophic_iff_fullRank_eval,
    Cslib.Code.exists_systematic_supercode,
    Cslib.Code.LinearStateMachine.range_output_constant]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth14-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25764#issuecomment-8299021535 Checked \
    Roth 2006, Ch. 14, pp. 500, 511–512 and 517. Lean allows any field, and systematic is meant \
    up to the order of the columns."
  scope := "Two rational matrices, the first with independent rows, have the same row span over \
    the power series exactly when they differ by a rational matrix whose constant term is \
    invertible. A code has a generator matrix that contains the identity matrix in some columns \
    exactly when the constant term of a generator matrix has full rank, and exactly when every \
    lossless machine that presents the code is deterministic. The source calls a matrix \
    systematic if the identity is in the first columns, so this is up to the order of the \
    columns. A polynomial matrix is noncatastrophic exactly when it has full rank at every \
    nonzero point of every finite extension; the theorem for machines is registered with the \
    catastrophic cycles. If the power r + 1 of the indeterminate x does not divide some maximal \
    minor of a polynomial generator matrix of C, then C lies in a code C′ with a generator matrix \
    that contains the identity matrix in some columns, and x^r C′ lies in C. A code with a \
    constant generator matrix consists of all sequences over its row space, and a machine with \
    one state has exactly these outputs. That this machine is lossless, and the dimension of the \
    block code, are not stated."

register_result "roth-trellis-distance" where
  title := "Anticipation and free distance of convolutional codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "The weight formula for the free distance, and Problems \
        14.5 (parts 1, 3 and 4), 14.12, 14.16(2), 14.22 and 14.23",
      locator := "Ch. 14, §14.5, pp. 478–479, and Problems, pp. 503, 506, 509 and 512" }
  ]
  theorems := [
    Cslib.Code.LinearStateMachine.lossless_iff_anticipation_lt_top]
  corollaries := [
    Cslib.Code.LinearStateMachine.exists_freeDist_le_minDist,
    Cslib.Code.freeDist_wynerAsh,
    Cslib.Code.Trellis.Encoder.anticipation_eq_zero_iff,
    Cslib.Code.Trellis.Encoder.DeterminesFirstTag.take_eq,
    Cslib.Code.Trellis.Encoder.lossless_of_anticipation_lt_top,
    Cslib.Code.LinearStateMachine.determinesFirstTag_of_not_dvd_det,
    Cslib.Code.LinearStateMachine.freeDist_eq_iInf_streamWeight,
    Cslib.Code.LinearStateMachine.coe_pathCode,
    Cslib.Code.LinearStateMachine.le_finrank_pathCode]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth14-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25764#issuecomment-8299021535 Checked \
    Roth 2006, Ch. 14, pp. 478–479, 503, 506, 509 and 512. Problem 14.5 is for regular digraphs \
    only."
  scope := "Over a finite field a linear machine is lossless exactly when its anticipation is \
    finite, and the exponent of the indeterminate in a nonzero maximal minor of the response \
    bounds it. Trellis encoders here are regular digraphs, with one edge out of each state for \
    each tag, while Problem 14.5 allows any labeled digraph. For them finite anticipation implies \
    losslessness, and if the start state and the labels of every path of length a + 1 determine \
    its first tag, then those of a longer path determine all its tags but the last a. An encoder \
    has anticipation zero exactly when it is deterministic. The free distance is the least weight \
    of a nonzero output sequence from the zero state. The labels of the paths of l steps from the \
    zero state, and of those that also return to it, form linear codes. For a lossless machine \
    with k inputs, n outputs and m state coordinates their dimension is at least (l − m)k, and \
    there is a linear code of length ln and dimension (l − m)k whose distance is at least the \
    free distance. For l ≤ m this dimension is 0 and the statement is empty. The Wyner–Ash codes, \
    given by distinct nonzero polynomials that include 1, have free distance 3. The source takes \
    all nonzero polynomials below a given degree."

register_result "roth-trellis-tag-error" where
  title := "Input error probability of maximum-likelihood trellis decoding"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Equations (14.33)–(14.34) and Problems 14.25, 14.27 (the \
        coefficient) and 14.30(3)",
      locator := "Ch. 14, §14.7.1, p. 488, §14.7.2, pp. 490–494, and Problems, pp. 513–516" }
  ]
  theorems := [
    Cslib.Code.LinearStateMachine.off_tag_le]
  corollaries := [
    Cslib.Code.bhattacharyya_erasureChannel,
    Cslib.Code.LinearStateMachine.mk_fundamentalSum,
    Cslib.Code.LinearStateMachine.fundamentalSum_eq_zero_of_subsingleton,
    Cslib.Code.LinearStateMachine.fundamentalSum_one_add]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth14-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25764#issuecomment-8299021535 Checked \
    Roth 2006, Ch. 14, pp. 488, 490–494 and 513–516. Lean allows a general memoryless channel, \
    and the bound can be infinite."
  scope := "The bound is for one input of a path of fixed length, for any decoder that returns an \
    input sequence with the same end state and the greatest likelihood. The channel is memoryless \
    with a finite output alphabet. The bound is a sum over fundamental cycles of the number of \
    nonzero tags times a power of a bound on the Bhattacharyya coefficient, and it can be \
    infinite. The condition of the source on cycles of weight zero, which gives convergence for \
    small values of the bound on the coefficient, is not assumed. The coefficient of the erasure \
    channel is 1 − η, where η is the probability that a symbol is received. The error bound of \
    Problem 14.27 follows from it by off_path_le, which another entry registers. A further \
    corollary gives the closed form of the enumerator of fundamental cycles as a power series in \
    the cycle length, for any weights of the edges. A machine with a single state has only \
    fundamental cycles of length one, and their total weight is given. Parts 1, 2 and 4 of \
    Problem 14.30 are not included."
