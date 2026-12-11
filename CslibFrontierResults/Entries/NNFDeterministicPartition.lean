/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.NNF.DeterministicPartition

/-!
# Disjoint balanced-rectangle partitions for deterministic decomposable NNFs
-/

register_result "nnf-ddnnf-disjoint-balanced-partition" where
  title := "Disjoint balanced-rectangle partitions for deterministic decomposable NNFs (d-DNNFs)"
  topic := "circuit complexity"
  sources := [
    { paper := BovaCapelliMengelSlivovsky2016,
      theorem := "Theorem 6",
      locator := "Section 3, pp. 1011–1012 (IJCAI 2016 proceedings PDF)" }
  ]
  theorems := [Cslib.Circuits.NNF.exists_disjoint_balanced_partition]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-c against IJCAI 2016 \
    proceedings PDF (SHA-256 547f2d6b, Section 3 Theorem 6, pp. 1011–1012); Darwiche2001 \
    (JACM 48(4)) paywalled/unverified; not human review."
  scope := "For any deterministic decomposable NNF (d-DNNF; Darwiche2001, JACM 48(4), historical \
    background, paywalled/unverified) C : NNF ι N with literal and constant leaves and node-count \
    size C.size = Fintype.card N over |ι| ≥ 2 variables, exists_disjoint_balanced_partition proves \
    that C.toFun ⁻¹' {true} admits a family R : Fin C.size → Set (ι → Bool) satisfying \
    MultiPartition.IsCover (C.toFun ⁻¹' {true}) R and Pairwise (Disjoint on R). This is an \
    existential partition bound with no polynomial-time construction claim."
