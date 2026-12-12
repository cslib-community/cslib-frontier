/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.PermutationPattern.MarcusTardos

/-! # Marcus–Tardos linear extremal bound for permutation-avoiding binary matrices -/

register_result "marcus-tardos-permutation-avoiding-matrices" where
  title := "Marcus–Tardos linear extremal bound for permutation-avoiding 0-1 matrices"
  topic := "combinatorics"
  sources := [
    { paper := MarcusTardos2004,
      theorem := "Theorem 1, Lemmas 4–7, and Theorem 8",
      locator := "§1 p. 2 and §2 pp. 3–4 (author PDF submatrix.pdf; published JCT-A pagination \
        unverified)" }
  ]
  theorems := [
    Cslib.PermutationPattern.permutationExtremal_block_recurrence,
    Cslib.PermutationPattern.permutationExtremal_le_linear,
    Cslib.PermutationPattern.card_le_permutationLinearConstant_mul_dimension,
    Cslib.PermutationPattern.card_le_permutationLinearConstant_mul_of_card_le
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR review against Marcus–Tardos author PDF \
    submatrix.pdf (published JCT-A pagination unverified); not human review."
  scope := "Proves the Füredi–Hajnal conjecture / Marcus–Tardos linear extremal bound: every \
    n × n 0-1 matrix (point set S : Finset (Fin n × Fin n)) avoiding a fixed k × k permutation \
    pattern p : Equiv.Perm (Fin k) has at most permutationLinearConstant k * n entries, for all \
    k, n : ℕ (and the compressed bound for arbitrary linearly ordered point sets using at most \
    m columns and m rows). Uses block side s = (k - 1)² + 1 giving \
    permutationLinearConstant k = (2 * s² * (k - 1) * Nat.choose s k + 1) * s rather than \
    Marcus–Tardos Theorem 8's block side k² and constant 2 k⁴ C(k², k). At k = 0, no point set \
    avoids p and permutationExtremal p n = 0 by empty Finset.sup. Klazar's reduction to the \
    Stanley–Wilf conjecture (Marcus–Tardos §3, Corollary 2 / Theorem 9) is not formalized here."
