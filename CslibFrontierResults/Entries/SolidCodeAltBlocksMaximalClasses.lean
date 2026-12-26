/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SolidAltBlocksMaximalClasses

/-!
# Collected results: maximal solid codes in `0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺`

Two entries: the characterization of the maximal solid codes in `0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺` over `{0, 1}`
(Theorem 11.9), and their finiteness, regularity and product decomposition (Theorems 11.10(1)–(3)
and 11.11).
-/

register_result "maximal-solid-codes-two-or-four-blocks" where
  title := "Maximal solid codes in 0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺ over {0, 1}"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 11.9",
      locator := "Section 11, pp. 593–594" }
  ]
  theorems := [
    Cslib.Language.maximal_isSolid_iff_of_subset_twoOrFourBlocks,
    Cslib.Language.NonExtendableType.solidityCondition_of_maximalHolds
  ]
  corollaries := [
    Cslib.Language.NonExtendableType.maximalHolds_of_maximal
  ]
  review := .recorded
  scope := "For distinct letters `a`, `b` (the source's `0`, `1`) that are the only letters of \
    the alphabet and `C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` (`twoOrFourBlocks`): `C` is a maximal solid code \
    (Mathlib's `Maximal IsSolid C`) iff there are `f`, `g` as in Lemma 11.1 such that \
    `(N, f, g)` is of one of the types `O`, `FF`, `II`, `IF`, `FI` of Theorem 11.8 \
    (`NonExtendableType.Holds`) and satisfies the corresponding conditions (2a)–(2d) of \
    Theorem 11.9 (`NonExtendableType.MaximalHolds`, with the monotonicity clauses \
    `ShapeMapsMonotone`); the last paragraph of Theorem 11.9 (these conditions imply \
    `Sol(N, f, g)`) is `NonExtendableType.solidityCondition_of_maximalHolds`. \
    Interpretations: \"increasing\" is read as non-decreasing, as the source itself requires: \
    the finite limits `g₁(j, l) → m` in (2c) and `f₁(l, i) → n` in (2d) are impossible for \
    strictly increasing maps, and the remark on p. 594 gives type-`FF` codes with `n = 2` and \
    `m = k`, where `f₁` takes values in `{1, 2}` on `k - 1` values of `j`, so for `k ≥ 4` it is \
    not strictly increasing (the strict reading \
    also fails for type `II`, with `f₁(j, i) = ⌈j / 2⌉` and `g₁(j, i) = 2i + 1`); \
    \"`g₁(j, i) = min G_i`\" is `IsLeast`; the clause that `f₁` and `g₁` \"determine each other \
    uniquely\" is what the `min` formulas express and is not a separate condition; the \
    hypothesis `C ≠ ∅` is not needed. The chapter credits Theorem 11.9 to its reference [55] and \
    gives no proof; the proof here is original, and [55] was not consulted. The remark after \
    the theorem (the dual formula for `f₁`, and the sizes of type-`O` and type-`FF` codes) is \
    not formalized."

register_result "maximal-solid-codes-two-or-four-blocks-classes" where
  title := "Finite, regular and context-free maximal solid codes in 0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺; C = PS"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorems 11.10(1)–(3) and 11.11",
      locator := "Section 11, pp. 594–595" }
  ]
  theorems := [
    Cslib.Language.finite_iff_of_nonExtendableType_holds,
    Cslib.Language.isRegular_iff_of_maximal_isSolid,
    Cslib.Language.infinite_setOf_maximal_isSolid_infinite_isRegular,
    Cslib.Language.infinite_setOf_maximal_isSolid_isContextFree_not_isRegular,
    Cslib.Language.exists_eq_image2_of_maximal_isSolid
  ]
  review := .recorded
  scope := "For letters `a`, `b` (the source's `0`, `1`; a maximal code here forces `a ≠ b`) \
    and `C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` of type `τ` (Theorem 11.8, `τ.Holds (N, f, g)`; in 11.10(1) the \
    maps `f`, `g` give the words of `C` as in Lemma 11.1(3)): Theorem 11.10(1), `C` is finite \
    iff `τ` is `O` or `FF` (for every such `C`, maximal or not); Theorem 11.10(2), a maximal \
    solid code `C` is regular (Mathlib's `Language.IsRegular`) iff `τ ≠ II` (the type is \
    determined by the sets `N_k`, so any `f`, `g` witnessing it may be used); the \
    first sentence of Theorem 11.10(3) is the contrapositive of (2) and is not stated \
    separately; the \"moreover\" parts of (2) and (3), over the alphabet `{a, b}`: infinitely \
    many infinite regular, and infinitely many context-free (Mathlib's \
    `Language.IsContextFree`) non-regular, maximal solid codes in `a⁺b⁺a⁺b⁺`, with the \
    examples `{a b^j a^i b^m | 0 < j < m, 0 < i}` (type `IF`) and \
    `{a^{j+c+1} b^j a^i b^{max(1, i-c)} | 0 < j, 0 < i}` (type `II`), which are not in the \
    source; Theorem 11.11, an infinite maximal solid code `C` is `PS` (`Set.image2 (· ++ ·)`) \
    for a suffix-free `P ⊆ a⁺b⁺` and a prefix-free `S ⊆ a⁺b⁺`, infinite or finite by type as \
    stated. Theorems 11.10(2) and 11.11 hold over any alphabet (over a larger one there is no \
    such maximal code). Not formalized: Theorem 11.10(4)–(6) (recursiveness for type `II`, \
    context-sensitive codes, a code that is not recursively enumerable). The chapter credits \
    Theorems 11.10 and 11.11 to its reference [55] and gives no proofs; the proofs here are \
    original, and [55] was not consulted."
