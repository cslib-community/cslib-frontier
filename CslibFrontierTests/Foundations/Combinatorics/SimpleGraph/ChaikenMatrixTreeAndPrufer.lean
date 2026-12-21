/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer

/-!
# Tests for `ChaikenMatrixTreeAndPrufer`

Strict `module` client checks (`assert_not_exists Real`, `assert_not_exists Complex`) exercising
computable Prüfer encoding/decoding round-trips (`pruferDecode`, `pruferEncode`, `pruferEquiv`) and
positive/negative tree degree-sequence witnesses (`exists_tree_with_degreeSeq_iff`).
-/

set_option linter.privateModule false

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer

open Cslib.Combinatorics.ChaikenAndPrufer

/-- Explicit labelled tree on `Fin 5` with edges `{0-2, 3-2, 2-1, 1-4}` (Prüfer code `![2, 2, 1]`,
vertex `2` has degree `3`). -/
private def concreteTree5 : SimpleGraph (Fin 5) where
  Adj u v :=
    s(u, v) ∈ ({s((0 : Fin 5), 2), s(3, 2), s(2, 1), s(1, 4)} : Finset (Sym2 (Fin 5)))
  symm := ⟨fun _ _ h => by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun u => by fin_cases u <;> decide⟩

private instance instDecidableRelConcreteTree5Adj : DecidableRel concreteTree5.Adj :=
  fun u v => inferInstanceAs (Decidable
    (s(u, v) ∈ ({s((0 : Fin 5), 2), s(3, 2), s(2, 1), s(1, 4)} : Finset (Sym2 (Fin 5)))))

private theorem concreteTree5_eq_pruferDecode :
    concreteTree5 = pruferDecode 3 ![2, 2, 1] := by
  ext u v
  fin_cases u <;> fin_cases v <;> decide

private theorem concreteTree5_isTree : concreteTree5.IsTree :=
  concreteTree5_eq_pruferDecode.symm ▸ isTree_pruferDecode 3 ![2, 2, 1]

/-- Prüfer encode/decode bijection round-trip and positive/negative degree-sequence witnesses. -/
private theorem prufer_and_degreeSeq_witnesses :
    (pruferDecode 3 ![2, 2, 1]).IsTree ∧
    (pruferDecode 3 ![2, 2, 1]).degree 2 = 3 ∧
    pruferEncode 3 (pruferDecode 3 ![2, 2, 1]) = ![2, 2, 1] ∧
    pruferDecode 3 (pruferEncode 3 concreteTree5) = concreteTree5 ∧
    pruferEquiv 3 ⟨concreteTree5, concreteTree5_isTree⟩ = ![2, 2, 1] ∧
    ((pruferEquiv 3).symm ![2, 2, 1]).val = concreteTree5 ∧
    (∃ T : SimpleGraph (Fin 5),
      T.IsTree ∧ ∀ v : Fin 5, Set.ncard (T.neighborSet v) = (![1, 2, 3, 1, 1] : Fin 5 → ℕ) v) ∧
    ¬ (∃ T : SimpleGraph (Fin 5),
      T.IsTree ∧ ∀ v : Fin 5, Set.ncard (T.neighborSet v) = (![0, 2, 3, 2, 1] : Fin 5 → ℕ) v) ∧
    ¬ (∃ T : SimpleGraph (Fin 5),
      T.IsTree ∧ ∀ v : Fin 5, Set.ncard (T.neighborSet v) = (![1, 1, 1, 1, 1] : Fin 5 → ℕ) v) := by
  refine ⟨isTree_pruferDecode 3 ![2, 2, 1], ?_,
    pruferEncode_pruferDecode 3 ![2, 2, 1],
    pruferDecode_pruferEncode concreteTree5 concreteTree5_isTree,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [degree_pruferDecode 3 ![2, 2, 1] 2]
    decide
  · rw [pruferEquiv_apply ⟨concreteTree5, concreteTree5_isTree⟩]
    decide
  · exact (pruferEquiv_symm_apply 3 ![2, 2, 1]).trans concreteTree5_eq_pruferDecode.symm
  · exact (exists_tree_with_degreeSeq_iff (![1, 2, 3, 1, 1] : Fin 5 → ℕ)).mpr
      ⟨by decide, by decide⟩
  · intro hex
    have h := ((exists_tree_with_degreeSeq_iff (![0, 2, 3, 2, 1] : Fin 5 → ℕ)).mp hex).left 0
    exact absurd h (by decide)
  · intro hex
    have h := ((exists_tree_with_degreeSeq_iff (![1, 1, 1, 1, 1] : Fin 5 → ℕ)).mp hex).right
    exact absurd h (by decide)

end CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer
