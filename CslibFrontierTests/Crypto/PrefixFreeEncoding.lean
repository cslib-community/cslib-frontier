/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition
import CslibFrontier.Crypto.Computational.PseudorandomFunction.PrefixFreePair
import CslibFrontier.Crypto.Primitives.PRF.PrefixFreeEncoding
import CslibFrontier.Crypto.Primitives.UHF.CBCMAC

set_option linter.privateModule false

/-!
# Concrete and Boundary Tests for Prefix-Free Encodings and Prefix-Free PRF Wrappers

Consolidates concrete evaluation, boundary witnesses, and the choice-free axiom check for
`PrefixFreeEncoding`, `PrefixFreePair`, `PrefixFreePRF`, and guarded `Precomposition`:
1. `stopBitEncode` concrete evaluation, empty-list counterexample, `separatingBlock` /
   `freshBatchBlock` (including exhaustion `none`), and choice-free `#print axioms`.
2. Word-level `separatingWordBlock` and `freshBatchWordBlock` evaluations.
3. Concrete `wordQueryRunDist` runs for `prefixFreeCollisionReduction` (proper-prefix pair and
   repeated guess) and `prefixFreeBatchReduction` (dedup/filter and `prefixFreeBatchQueries`).
4. Guarded precomposition (`precompose_prefixFreeEncoding_of_guard`) with a permissive forwarding
   guard on a singleton valid domain, plus the empty-word identity counterexample.
-/

namespace CslibFrontierTests.Crypto.PrefixFreeEncoding

open Cslib Cslib.Crypto Cslib.Crypto.PRF Cslib.Crypto.UHF Cslib.Probability Turing.MultiTapeTM

private def blk01 : BitString 2 := fun i => decide (i.val = 1)
private def blk10 : BitString 2 := fun i => decide (i.val = 0)

/-! ### 1. Deterministic prefix-free encodings and separating blocks -/

example :
    stopBitEncode [blk01, blk10] =
      [Fin.snoc (α := fun _ => Bool) blk01 false, Fin.snoc (α := fun _ => Bool) blk10 true] ∧
    ¬ (stopBitEncode [blk01] <+: stopBitEncode [blk01, blk10]) ∧
    separatingBlock false true ([] : List Bool) [false] = true ∧
    freshBatchBlock (n := 1) [[fun _ => false], [fun _ => true]] = none ∧
    separatingWordBlock 2 [true, false, false, false] [true, false] = [true, true] := by
  decide

example (n : ℕ) : ¬ IsPrefixFreeEncoding (stopBitEncode (n := n)) :=
  fun h => h.ne_nil [] rfl

example :
    freshBatchWordBlock 1 [[false], [false, false]] = some [true] ∧
    freshBatchWordBlock 1 [[false], [true]] = none := by
  rw [freshBatchWordBlock_eq_map_freshBatchBlock, freshBatchWordBlock_eq_map_freshBatchBlock]
  decide

/-! ### 2. Prefix-free collision and batch reduction runs -/

private def properPrefixGuess : CollisionGuess (List Bool) :=
  ⟨[true, false], [true, false, false, false]⟩

private def batchGuesses : List (List Bool) :=
  [[false, false], [false, false], [false, true], [true], [true, true]]

example :
    wordQueryRunDist id
      (prefixFreeCollisionReduction id id (nonemptyBlockWordValid id (fun _ => 2))
        (fun _ => pure properPrefixGuess) 2 []) =
      PMF.pure (true, [[true, false, true, true], [true, false, false, false, true, true]]) ∧
    wordQueryRunDist id
      (prefixFreeCollisionReduction id id (nonemptyBlockWordValid id (fun _ => 2))
        (fun _ => pure ⟨[true, false], [true, false]⟩) 2 []) = PMF.pure (false, []) ∧
    wordQueryRunDist id
      (prefixFreeBatchReduction id (fun _ => 1) (fun _ => 4)
        (nonemptyBlockWordValid id (fun _ => 2))
        (fun _ => pure batchGuesses) 2 []) =
      PMF.pure (true, [[false, false, true, false], [false, true, true, false]]) := by
  refine ⟨?_, ?_, ?_⟩
  · have hvalid : (nonemptyBlockWordValid id (fun _ => 2) 2 properPrefixGuess.first &&
        nonemptyBlockWordValid id (fun _ => 2) 2 properPrefixGuess.second &&
        decide (properPrefixGuess.first ≠ properPrefixGuess.second)) = true := by decide
    simp only [prefixFreeCollisionReduction, prefixFreeCollisionReductionWithCap,
      wordQueryRunDist_sample_bind, ProbComp.eval_pure, PMF.pure_bind, ite_eq_left hvalid,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def,
      wordQueryRunDist_query_bind, wordQueryRunDist_pure, PMF.pure_map]
    rfl
  · simp [prefixFreeCollisionReduction, prefixFreeCollisionReductionWithCap]
  · have hqueries : prefixFreeBatchQueries 2 4 (nonemptyBlockWordValid id (fun _ => 2) 2)
        batchGuesses = [[false, false, true, false], [false, true, true, false]] := by
      unfold prefixFreeBatchQueries
      dsimp only
      rw [PRF.freshBatchWordBlock_eq_map_freshBatchBlock]
      decide
    simp only [prefixFreeBatchReduction, wordQueryRunDist_sample_bind, ProbComp.eval_pure,
      PMF.pure_bind, id_eq, hqueries, wordQueryRunDist_mapM_query_pure]
    rfl

example : boundedBlockWordValid id (fun _ => 2) 3 [] = true ∧
    (prefixFreeBatchQueries 3 2 (boundedBlockWordValid id (fun _ => 2) 3)
      [[], [false, false, false]]).length = 2 := by
  refine ⟨by decide, ?_⟩
  have hFresh : PRF.freshBatchWordBlock 3 [[], [false, false, false]] =
      some [true, false, false] := by
    rw [PRF.freshBatchWordBlock_eq_map_freshBatchBlock]
    decide
  change (if (PRF.freshBatchWordBlock 3 [[], [false, false, false]]).isSome then
    [[], [false, false, false]].map (fun w => w ++
      (PRF.freshBatchWordBlock 3 [[], [false, false, false]]).getD []) else []).length = 2
  rw [hFresh]
  rfl

/-! ### 3. Choice-free axiom guard -/

/--
info: 'Cslib.Crypto.PRF.isPrefixFreeEncoding_stopBitEncode' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms isPrefixFreeEncoding_stopBitEncode

private def acceptsSingleBit (_ : ℕ) (q : List Bool) : Bool := decide (q = [false])

/-- The forwarding guard accepts every request. The identity encoding needs to be prefix-free
only on the singleton valid domain. In particular the guard also forwards the empty word. -/
example {F : List Bool → List Bool → List Bool}
    (hF : PrefixFreePseudorandomFunctionOn acceptsSingleBit id F) :
    PseudorandomFunctionOn acceptsSingleBit id F := by
  refine hF.precompose_prefixFreeEncoding_of_guard (guard := fun _ _ => true)
    (encode := fun _ => id) (ComputableInPolyTime.const true)
    (ComputableInPolyTime.snd encUnary encBits) (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_
  intro n
  refine IsPrefixFreeEncoding.iff_forall_prefix.mpr ⟨?_, ?_⟩
  · intro q
    have h : q.val = [false] := of_decide_eq_true q.property
    simp [h]
  · intro q r _
    exact Subtype.ext ((of_decide_eq_true q.property : q.val = [false]).trans
      (of_decide_eq_true r.property : r.val = [false]).symm)

/-- The identity encoding fails prefix-freeness on the forwarding domain. -/
example :
    ¬ IsPrefixFreeEncoding (fun q : {_q : List Bool // true = true} => q.val) :=
  fun h => h.ne_nil ⟨[], rfl⟩ rfl

end CslibFrontierTests.Crypto.PrefixFreeEncoding
