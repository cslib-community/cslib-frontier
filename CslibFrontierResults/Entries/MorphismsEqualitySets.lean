/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Morphism
import CslibFrontier.Computability.Languages.EqualitySet
import CslibFrontier.Computability.PostCorrespondence.Variants

/-!
# Collected results: morphisms, regular equality sets, and PCP variants
-/

register_result "harju-karhumaki-equality-set-structure-and-closure" where
  title := "Biprefix base, binary target reduction, and closure/non-closure of equality sets"
  topic := "automata theory"
  sources := [
    { paper := HarjuKarhumaki1997,
      theorem := "Lemma 3.1, Lemma 5.1, Lemma 5.2, Corollary 5.1, and Theorem 5.3",
      locator := unverified }
  ]
  theorems := [
    Cslib.Language.exists_binary_equalitySet,
    Cslib.Language.exists_binary_equalitySet_of_encodable,
    Cslib.Language.equalitySet_right_cancel,
    Cslib.Language.equalitySet_left_cancel,
    Cslib.Language.equalitySet_append_replicate,
    Cslib.Language.equalitySet_append_mul,
    Cslib.Language.equalityBase_biprefix,
    Cslib.Language.equalitySetZero_eq_kstar_base,
    Cslib.Language.equalityBase_unique_factorization,
    Cslib.Language.preimage_equalitySet_of_isPropagating,
    Cslib.Language.reverse_equalitySet,
    Cslib.Language.not_equalitySet_union_bool,
    Cslib.Language.not_equalitySet_mul_bool,
    Cslib.Language.not_equalitySet_compl_nonempty_bool,
    Cslib.Language.not_equalitySet_image_isPropagating,
    Cslib.Language.not_equalitySet_inter_equalCounts
  ]
  review := .recorded
  scope := "Formalizes free-monoid morphisms (`Language.Hom`, building on \
    `CslibFrontier.Computability.Languages.LanguageHom` and one-state CSLib \
    `SequentialTransducer`s) and equality sets `E(h, g) = {w ≠ [] | h w = g w}`, \
    `E₀(h, g) = {w | h w = g w}`, and `e(h, g) = E(h, g) ∖ E(h, g)²`. \
    Proves binary target reduction over finite domains (`exists_binary_equalitySet`, Lemma 5.1) \
    and encodable codomains (`exists_binary_equalitySet_of_encodable`, Lemma 3.1), cancellation \
    and pumping/insertion closure laws (`equalitySet_right_cancel`, `equalitySet_left_cancel`, \
    `equalitySet_append_replicate`, `equalitySet_append_mul`, Lemma 5.2), the biprefix \
    free-generator theorem for `e(h, g)` (Corollary 5.1), positive closure under reversal and \
    inverse images (`preimage_equalitySetZero` unconditionally, \
    `preimage_equalitySet_of_isPropagating` for propagating/nonerasing `f`, with an erasing \
    boundary witness), and explicit non-closure witnesses under union, concatenation, complement \
    in `Σ⁺`, propagating morphic image, and intersection (Theorem 5.3, reusing Fine–Wilf \
    periodicity). The primary Springer print text of HarjuKarhumaki1997 was not locally \
    inspected, so internal theorem and page locators remain pending source review."

register_result "harju-karhumaki-bounded-delay-regular-equality-set" where
  title := "Regularity characterizations of equality sets and bounded-delay regularity"
  topic := "automata theory"
  sources := [
    { paper := HarjuKarhumaki1997,
      theorem := "Theorems 5.4, 5.5, 5.6, and 5.7",
      locator := unverified }
  ]
  theorems := [
    Cslib.Language.isRegular_equalitySet_iff_finite_activeOverflow,
    Cslib.Language.isRegular_genEqualitySet_iff_finite_activeOverflow,
    Cslib.Language.isRegular_boundedEqualitySet,
    Cslib.Language.isRegular_equalitySet_iff_exists_boundedEqualitySet,
    Cslib.Language.isRegular_equalitySet_of_hasBoundedDelay
  ]
  review := .recorded
  scope := "Characterizes regularity (`Language.IsRegular`, via finite deterministic \
    acceptors `DA.FinAcc`) of equality sets `E(h, g)` and generalized equality sets \
    `E(h, g, u₁, u₂, v₁, v₂)` by finiteness of active overflow states (Theorems 5.4 and 5.7), \
    equates regularity over finite alphabets `[Finite α]` to bounded overflow \
    `E(h, g) = E_k(h, g)` \
    for some `k` (Theorem 5.5, with an infinite-alphabet counterexample showing `[Finite α]` \
    cannot be dropped), and proves `E(h, g)` is regular whenever both `h` and `g` have bounded \
    delay over a finite alphabet (Theorem 5.6). Non-regularity of binary PCP / Proposition 5.1 \
    and Ehrenfeucht's finite test-set theorem (§6) are outside the scope of this entry. The \
    primary Springer print text of HarjuKarhumaki1997 was not locally inspected, so internal \
    theorem and page locators remain pending source review."

register_result "harju-karhumaki-effective-regular-equality-set" where
  title := "Oracle-relative finite deterministic automata for regular (generalized) equality sets"
  topic := "automata theory"
  sources := [
    { paper := HarjuKarhumaki1997,
      theorem := "Lemma 5.4, Theorems 5.8, 5.9, and Corollary 5.2",
      locator := unverified }
  ]
  theorems := [
    Cslib.Language.leftQuotient_genEqualitySet_disjoint_or_eq,
    Cslib.Language.effectiveEqualityDA_language,
    Cslib.Language.effectiveEqualityZeroDA_language,
    Cslib.Language.effectiveGenEqualityDA_language,
    Cslib.Language.effectiveEqualityDAOfStrong_language
  ]
  review := .recorded
  scope := "Over a finite domain `[Fintype α]` and target alphabet `[DecidableEq β]`, given \
    caller-supplied Boolean oracle functions (`decideLeft`, `decideRight`, \
    `decideGPCP : ... → Bool`, without a Mathlib `Computable` predicate) satisfying the \
    solvability condition (`SolvabilityCondition h g`) or strong solvability / GPCP condition \
    (`StrongSolvabilityCondition h g`), constructs executable Lean finite deterministic automata \
    (`effectiveEqualityDA`, `effectiveEqualityZeroDA`, `effectiveGenEqualityDA`, \
    `effectiveEqualityDAOfStrong`) relative to that Boolean oracle via terminating breadth-first \
    exploration of coaccessible overflow states whenever the equality set is regular, and proves \
    the resulting automaton recognizes `E(h, g)`, `E₀(h, g)`, or `E(h, g, u₁, u₂, v₁, v₂)` \
    exactly. No Mathlib `Computable` / Turing-machine computability theorem is proved for the \
    oracle or automaton construction (under classical Lean any pair trivially inhabits the oracle \
    structures via `Classical.dec`); termination uses the regularity hypothesis `hreg` via \
    `Nat.find` on the BFS fixpoint step, and deciding regularity itself is not claimed. The \
    primary Springer print text of HarjuKarhumaki1997 was not locally inspected, so internal \
    theorem and page locators remain pending source review."

register_result "harju-karhumaki-periodic-and-gpcp-variants" where
  title := "Decidable periodic, unary, and bounded PCP and size reduction GPCP(n) <=_m PCP(n+2)"
  topic := "computability"
  sources := [
    { paper := HarjuKarhumaki1997,
      theorem := "Theorems 3.1 and 3.2",
      locator := unverified }
  ]
  theorems := [
    Cslib.PostCorrespondence.computablePred_periodic_solvable,
    Cslib.PostCorrespondence.gpcpSolvableOfSize_manyOneReducible,
    Cslib.PostCorrespondence.not_computablePred_pcpSolvableOfSize_of_gpcp
  ]
  corollaries := [
    Cslib.PostCorrespondence.exists_computable_decider_periodic_solvable,
    Cslib.PostCorrespondence.computablePred_isPeriodic_topHom,
    Cslib.PostCorrespondence.computablePred_boundedSolvable,
    Cslib.PostCorrespondence.computablePred_solvable_unit,
    Cslib.PostCorrespondence.not_computablePred_gpcpSolvable_bool
  ]
  review := .recorded
  scope := "Bridges `Cslib.PostCorrespondence` domino instances to `Language.Hom` equality sets \
    and generalized equality sets. Proves Mathlib `ComputablePred` decidability (and computable \
    `Decidable` instances) for periodic-morphism PCP (Theorem 3.1, via cyclic scanning and \
    bounded-walk decomposition over `List.listsUpTo`), unary-target PCP (§3.1), and \
    length-bounded restricted PCP (§3.1), contrasting with existing binary undecidability \
    (`not_computablePred_solvable_bool`). Formalizes `GPCPInstance`, proves GPCP undecidability \
    (`not_computablePred_gpcpSolvable_bool`), and constructs the shift-morphism reduction \
    `GPCPInstance.toPCP` showing `GPCPSolvableOfSize n <=_0 PCPSolvableOfSize (n + 2)` over `Bool` \
    (Theorem 3.2, filtering empty middle dominoes so the reduction is sound on all instances). \
    Decidability of binary `GPCP(2)`/`PCP(2)` (Theorem 3.4) and strictly bounded GPCP \
    (Theorem 3.3) are not included. The primary Springer print text of HarjuKarhumaki1997 was not \
    locally inspected, so internal theorem and page locators remain pending source review."
