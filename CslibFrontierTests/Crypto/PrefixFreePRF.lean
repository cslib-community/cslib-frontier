/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module

import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Primitives.UHF.CBCMAC
import CslibFrontier.Crypto.Primitives.UHF.Cascade

/-!
# Tests for the prefix-free collision wrapper

Use a proper-prefix pair in the CBC word domain with a two-block cap. Its queries use the
three-block domain. The advantage bound uses the CBC chaining identity for its real game.
A repeated valid guess makes no external query. The batch wrapper also skips repeated and
malformed guesses and respects a cap on the batch.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.UHF Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.PRF (boundedBlockWordValid nonemptyBlockWordValid
  boundedBlockWordValid_spec computableInPolyTime_boundedBlockWordValid
  computableInPolyTime_nonemptyBlockWordValid nonemptyBlockWordValid_spec
  nonemptyBlockWordValid_append)
open scoped ENNReal NNReal

private def properPrefixGuess : CollisionGuess (List Bool) :=
  ⟨[true, false], [true, false, false, false]⟩

private theorem aligned_of_cbcBlockValid {cap : ℕ → ℕ} {n : ℕ} {word : List Bool}
    (hv : nonemptyBlockWordValid id cap n word = true) : 0 < n ∧ n ∣ word.length := by
  obtain ⟨hNonempty, hAlign, _⟩ := nonemptyBlockWordValid_spec.mp hv
  exact ⟨Nat.pos_of_dvd_of_pos hAlign hNonempty, hAlign⟩

private theorem cbcBlockValid_append {cap : ℕ → ℕ} {n : ℕ} {word block : List Bool}
    (hWord : nonemptyBlockWordValid id cap n word = true) (hBlock : block.length = n) :
    nonemptyBlockWordValid id (fun k => cap k + 1) n (word ++ block) = true :=
  nonemptyBlockWordValid_append (aligned_of_cbcBlockValid hWord).1
    (Bool.and_eq_true_iff.mp hWord).2 hBlock

private theorem cbcMacFamily_extend (family : List Bool → List Bool → List Bool)
    {cap : ℕ → ℕ} {n : ℕ} {key left right block : List Bool} (hKey : key.length = n)
    (hLeft : nonemptyBlockWordValid id cap n left = true) (hRight :
      nonemptyBlockWordValid id cap n right = true)
    (_ : block.length = n)
    (hEq : cbcMacFamily family key left = cbcMacFamily family key right) :
    cbcMacFamily family key (left ++ block) = cbcMacFamily family key (right ++ block) := by
  subst n
  exact cbcMacFamily_append_congr family
    (aligned_of_cbcBlockValid hLeft).2 (aligned_of_cbcBlockValid hRight).2 hEq

example : IsPrefixFreeOraclePPT (nonemptyBlockWordValid id (fun _ => 3)) id
    (prefixFreeCollisionReduction id id (nonemptyBlockWordValid id (fun _ => 2))
      (fun _ => pure properPrefixGuess)) := by
  exact isPrefixFreeOraclePPT_prefixFreeCollisionReduction ComputableInPolyTime.id'
    ComputableInPolyTime.id' (computableInPolyTime_nonemptyBlockWordValid ComputableInPolyTime.id'
      (ComputableInPolyTime.const 2))
    (fun _ _ => aligned_of_cbcBlockValid) (ComputableInPolyTime.const properPrefixGuess).isPPTOn

example :
    wordQueryRunDist id
      (prefixFreeCollisionReduction id id (nonemptyBlockWordValid id (fun _ => 2))
        (fun _ => pure properPrefixGuess) 2 []) =
    PMF.pure (true, [[true, false, true, true], [true, false, false, false, true, true]]) := by
  have hvalid : (nonemptyBlockWordValid id (fun _ => 2) 2 properPrefixGuess.first &&
      nonemptyBlockWordValid id (fun _ => 2) 2 properPrefixGuess.second &&
      decide (properPrefixGuess.first ≠ properPrefixGuess.second)) = true := by decide
  simp only [prefixFreeCollisionReduction, prefixFreeCollisionReductionWithCap,
    wordQueryRunDist_sample_bind, ProbComp.eval_pure, PMF.pure_bind, ite_eq_left hvalid,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, wordQueryRunDist_query_bind,
    wordQueryRunDist_pure, PMF.pure_map]
  rfl

example :
    wordQueryRunDist id
      (prefixFreeCollisionReduction id id (nonemptyBlockWordValid id (fun _ => 2))
        (fun _ => pure ⟨[true, false], [true, false]⟩) 2 []) = PMF.pure (false, []) := by
  simp [prefixFreeCollisionReduction, prefixFreeCollisionReductionWithCap]

example (family : List Bool → List Bool → List Bool) :
    Game.succProbability (collisionGame pure (fun _ => nonemptyBlockWordValid id (fun _ => 2))
      (fun _ d (key : BitString d) => cbcMacFamily family (List.ofFn key))
      (fun _ => pure properPrefixGuess) 2) ≤
    let reduction := prefixFreeCollisionReduction id id (nonemptyBlockWordValid id (fun _ => 2))
      (fun _ => pure properPrefixGuess)
    Game.advantage
      (ProbComp.eval (prfRealGameOn (nonemptyBlockWordValid id (fun _ => 3)) (cbcMacFamily family)
        reduction 2))
      (ProbComp.eval (prfIdealGameOn (nonemptyBlockWordValid id (fun _ => 3)) id reduction 2)) +
      ((2 : ℝ≥0) ^ 2)⁻¹ := by
  exact succProbability_collisionGame_le_prefixFreeCollisionReduction
    (cbcMacFamily family) _ _ cbcBlockValid_append (cbcMacFamily_extend family)

private def batchGuesses : List (List Bool) :=
  [[false, false], [false, false], [false, true], [true], [true, true]]

example : IsPrefixFreeOraclePPT (nonemptyBlockWordValid id (fun _ => 3)) id
    (prefixFreeBatchReduction id id (fun _ => 4) (nonemptyBlockWordValid id (fun _ => 2))
      (fun _ => pure batchGuesses)) :=
  isPrefixFreeOraclePPT_prefixFreeBatchReduction ComputableInPolyTime.id' ComputableInPolyTime.id'
    (ComputableInPolyTime.const 4)
    (computableInPolyTime_nonemptyBlockWordValid ComputableInPolyTime.id'
      (ComputableInPolyTime.const 2))
    (fun _ _ hw => (aligned_of_cbcBlockValid hw).2)
    (ComputableInPolyTime.const batchGuesses).isPPTOn

/-- The width-zero batch certificate accepts the empty word as a valid input. -/
example : IsPrefixFreeOraclePPT (boundedBlockWordValid (fun _ => 0) (fun _ => 2)) id
    (prefixFreeBatchReduction (fun _ => 0) id (fun _ => 2)
      (boundedBlockWordValid (fun _ => 0) (fun _ => 2)) (fun _ => pure [[], [true]])) :=
  isPrefixFreeOraclePPT_prefixFreeBatchReduction (.const 0) .id' (.const 2)
    (computableInPolyTime_boundedBlockWordValid (.const 0) (.const 2))
    (fun _ _ hw => (boundedBlockWordValid_spec.mp hw).1)
    (ComputableInPolyTime.const [[], [true]]).isPPTOn

example :
    wordQueryRunDist id
      (prefixFreeBatchReduction id (fun _ => 1) (fun _ => 4)
        (nonemptyBlockWordValid id (fun _ => 2))
        (fun _ => pure batchGuesses) 2 []) =
    PMF.pure (true, [[false, false, true, false], [false, true, true, false]]) := by
  have hqueries : prefixFreeBatchQueries 2 4 (nonemptyBlockWordValid id (fun _ => 2) 2)
    batchGuesses =
      [[false, false, true, false], [false, true, true, false]] := by
    unfold prefixFreeBatchQueries
    dsimp only
    rw [PRF.separatingBatchWordBlock_eq_some_of_freshBatchWordBlock_eq_some
      (block := [true, false])]
    · decide
    rw [PRF.freshBatchWordBlock_eq_map_freshBatchBlock]
    decide
  simp only [prefixFreeBatchReduction, wordQueryRunDist_sample_bind, ProbComp.eval_pure,
    PMF.pure_bind, id_eq, hqueries, wordQueryRunDist_mapM_query_pure]
  rfl

/-- A width-one batch containing a proper-prefix pair uses the remaining block even when
the total block count exceeds the alphabet size. -/
example : InformationTheory.IsPrefixFree
    ((fun word => word ++ [true]) '' {word | word ∈ [[false], [false, false]]}) :=
  PRF.isPrefixFree_append_of_freshBatchWordBlock_eq_some (width := 1) (by decide) (by simp) (by
    rw [PRF.freshBatchWordBlock_eq_map_freshBatchBlock]
    decide)

/-- The combined bound applies when a proper-prefix batch uses every width-two block. -/
example (family : List Bool → List Bool → List Bool) :
    let guessBatch : ℕ × ℕ → ProbComp (List (List Bool)) :=
      fun _ => pure [[false, false], [false, false, true, false, false, true, true, true]]
    let wrapper := prefixFreeBatchReduction id id (fun _ => 2)
      (nonemptyBlockWordValid id (fun _ => 4))
      guessBatch
    Game.succProbability (multiQueryGame pure (fun _ d => nonemptyBlockWordValid id (fun _ => 4) d)
      (fun _ d (key : BitString d) => cbcMacFamily family (List.ofFn key)) guessBatch 2) ≤
    Game.advantage
      (ProbComp.eval (prfRealGameOn (nonemptyBlockWordValid id (fun _ => 5)) (cbcMacFamily family)
        wrapper 2))
      (ProbComp.eval (prfIdealGameOn (nonemptyBlockWordValid id (fun _ => 5)) id wrapper 2)) +
      (2 : ℕ).choose 2 / (2 : ℝ≥0) ^ 2 := by
  dsimp only
  refine succProbability_multiQueryGame_le_prefixFreeBatchReduction
    (cbcMacFamily family) _ 2 ?_ (by decide) cbcBlockValid_append (cbcMacFamily_extend family)
  · intro guesses hguesses
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hguesses
    subst guesses
    decide

/-- The ideal bound allows repeated and malformed guesses before batch preparation. -/
example :
    let guessBatch : ℕ × ℕ → ProbComp (List (List Bool)) := fun _ =>
      pure [[false, false, false], [false, false, false], [true],
        [false, false, false, true, false, false]]
    ProbComp.eval (prfIdealGameOn (nonemptyBlockWordValid id (fun _ => 3)) id
      (prefixFreeBatchReduction id id (fun _ => 4) (nonemptyBlockWordValid id (fun _ => 2))
        guessBatch)
      3) true ≤ (4 : ℕ).choose 2 / (2 : ℝ≥0∞) ^ 3 := by
  dsimp only
  exact eval_prfIdealGameOn_prefixFreeBatchReduction_le _ _ cbcBlockValid_append

example {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family)
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    IsComputationalUHF encUnary encBits pure (fun _ d => nonemptyBlockWordValid id cap d)
      (fun _ d (key : BitString d) => cbcMacFamily family (List.ofFn key)) := by
  have hPRF := hF.prefixFreePRF_cbcMac (hcap.unary_add' (ComputableInPolyTime.const 1))
  exact isComputationalUHF_of_extendable_prefixFreePRF hPRF ComputableInPolyTime.id'
    (computableInPolyTime_nonemptyBlockWordValid ComputableInPolyTime.id' hcap)
      (fun _ _ => aligned_of_cbcBlockValid)
    cbcBlockValid_append (by
      intro key left right block hl hr hb heq
      exact cbcMacFamily_extend family rfl hl hr hb heq) negligible_inv_two_pow

/-- The CBC-MAC application allows empty messages in the hash domain. -/
example {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family) :
    IsMultiQueryUHF encUnary encBits pure (fun _ d => boundedBlockWordValid id (fun _ => 2) d)
      (fun _ d (key : BitString d) => cbcMacFamily family (List.ofFn key)) := by
  exact hF.isMultiQueryUHF_cbcMac (.const 2)

example {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family) :
    IsComputationalUHF encUnary encBits pure (fun _ d => boundedBlockWordValid id (fun _ => 2) d)
      (fun _ d (key : BitString d) => cbcMacFamily family (List.ofFn key)) :=
  hF.isComputationalUHF_cbcMac (.const 2)

private def emptyWordPair : ℕ × ℕ → ProbComp (CollisionGuess (List Bool)) :=
  fun _ => pure ⟨[], [false, false, false]⟩

example : IsOraclePPT encBool
    (cbcMacMultiQueryReduction (fun _ => 4) (fun _ => 2)
      (fun p => collisionPairToBatch (emptyWordPair p))) :=
  isOraclePPT_cbcMacMultiQueryReduction (.const 4) (.const 2)
    (isPPTOn_collisionPairToBatch
      (ComputableInPolyTime.const
        (⟨[], [false, false, false]⟩ : CollisionGuess (List Bool))).isPPTOn)

/-- The pair bound specializes (7.10) to two messages, one of which can be empty. -/
example {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family) (n : ℕ) :
    let reduction := cbcMacMultiQueryReduction (fun _ => 4) (fun _ => 2)
      (fun p => collisionPairToBatch (emptyWordPair p))
    Game.succProbability (collisionGame pure (fun _ d => boundedBlockWordValid id (fun _ => 4) d)
      (fun _ d (key : BitString d) => cbcMacFamily family (List.ofFn key)) emptyWordPair n) ≤
    Game.advantage (ProbComp.eval (prfRealGame id family reduction n))
      (ProbComp.eval (prfIdealGame id id reduction n)) +
      (2 : ℝ≥0) ^ 2 * (4 + 1) ^ 2 / (2 * 2 ^ n) + 1 / (2 : ℝ≥0) ^ n :=
  succProbability_collisionGame_cbcMac_le hF.length_eq (fun _ => 4) emptyWordPair n

private def emptyWordBatch : ℕ × ℕ → ProbComp (List (List Bool)) :=
  fun _ => pure [[], [false, false, false]]

example : IsOraclePPT encBool
    (cbcMacMultiQueryReduction (fun _ => 4) (fun _ => 2) emptyWordBatch) :=
  isOraclePPT_cbcMacMultiQueryReduction (.const 4) (.const 2)
    (ComputableInPolyTime.const [[], [false, false, false]]).isPPTOn

/-- The concrete CBC bound applies at zero and at an exhausted alphabet budget (width one). -/
example {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family) (n : ℕ) :
    let reduction := cbcMacMultiQueryReduction (fun _ => 4) (fun _ => 2) emptyWordBatch
    Game.succProbability (multiQueryGame pure (fun _ d => boundedBlockWordValid id (fun _ => 4) d)
      (fun _ d (key : BitString d) => cbcMacFamily family (List.ofFn key)) emptyWordBatch n) ≤
    Game.advantage (ProbComp.eval (prfRealGame id family reduction n))
      (ProbComp.eval (prfIdealGame id id reduction n)) +
      (2 : ℝ≥0) ^ 2 * (4 + 1) ^ 2 / (2 * 2 ^ n) + (2 : ℕ).choose 2 / (2 : ℝ≥0) ^ n := by
  dsimp only
  refine succProbability_multiQueryGame_cbcMac_le hF.length_eq (fun _ => 4) (fun _ => 2)
    emptyWordBatch ?_
  intro guesses hGuesses
  simp only [emptyWordBatch, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hGuesses
  subst guesses
  decide

example : boundedBlockWordValid id (fun _ => 2) 3 [] = true ∧
    (prefixFreeBatchQueries 3 2 (boundedBlockWordValid id (fun _ => 2) 3) [[], [false, false,
      false]]).length =
      2 := by
  constructor
  · decide
  · have hFresh : PRF.freshBatchWordBlock 3 [[], [false, false, false]] =
        some [true, false, false] := by
      rw [PRF.freshBatchWordBlock_eq_map_freshBatchBlock]
      decide
    change (if (PRF.separatingBatchWordBlock 3 [[], [false, false, false]]).isSome then
      [[], [false, false, false]].map (fun w => w ++
        (PRF.separatingBatchWordBlock 3 [[], [false, false, false]]).getD []) else []).length = 2
    rw [PRF.separatingBatchWordBlock_eq_some_of_freshBatchWordBlock_eq_some hFresh]
    rfl

/-- The uniform cascade reduction handles a width-one proper-prefix batch of alphabet size
and certifies both strict oracle PPT and the query cap explicitly. -/
example {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family) :
    let messages := [[false], [false, true]]
    let guessBatch : ℕ × ℕ → ProbComp (List (List Bool)) := fun _ => pure messages
    let reduction := cascadeMultiQueryReduction id (fun _ => 2) (fun _ => 2)
      (boundedBlockWordValid id (fun _ => 2)) family guessBatch
    IsOraclePPT encBool reduction ∧ (reduction 1 []).IsQueryBounded 2 ∧
    Game.succProbability (multiQueryGame pure (fun _ d => boundedBlockWordValid id (fun _ => 2) d)
      (fun _ d (key : BitString d) => cascadeFamily id family (List.ofFn key)) guessBatch 1) ≤
    (16 : ℕ) * Game.advantage (ProbComp.eval (prfRealGame id family reduction 1))
      (ProbComp.eval (prfIdealGame id id reduction 1)) + (2 : ℕ).choose 2 / (2 : ℝ≥0) ^ 1 := by
  intro messages guessBatch reduction
  refine ⟨isOraclePPT_cascadeMultiQueryReduction ComputableInPolyTime.id' (.const 2) (.const 2)
      (computableInPolyTime_boundedBlockWordValid ComputableInPolyTime.id' (.const 2))
      hF.length_eq hF.polyTime (ComputableInPolyTime.const messages).isPPTOn,
    isQueryBounded_cascadeMultiQueryReduction id (fun _ => 2) (fun _ => 2)
      (boundedBlockWordValid id (fun _ => 2)) family guessBatch 1 [], ?_⟩
  refine succProbability_multiQueryGame_cascade_le (width := id) (ℓ := fun _ => 2)
    (Q := fun _ => 2) (valid := boundedBlockWordValid id (fun _ => 2)) (family := family)
    guessBatch 1 hF.length_eq
    (fun _ hWord => (boundedBlockWordValid_spec.mp hWord).1)
    (fun _ hWord => (boundedBlockWordValid_spec.mp hWord).2)
    (by decide) ?_
  intro guesses hGuesses
  simp only [guessBatch, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hGuesses
  subst guesses
  decide

-- At parameter zero the full domain includes the empty word. The multi-query theorem
-- still yields single-pair security through the shared two-message bridge.
example {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family) :
    boundedBlockWordValid id (fun _ => 2) 0 [] = true ∧
    IsComputationalUHF encUnary encBits pure (fun _ d => boundedBlockWordValid id (fun _ => 2) d)
      (fun _ d (key : BitString d) => cascadeFamily id family (List.ofFn key)) := by
  refine ⟨by decide, IsMultiQueryUHF.isComputationalUHF ?_⟩
  exact hF.isMultiQueryUHF_cascade ComputableInPolyTime.id' (.const 2)
    (computableInPolyTime_boundedBlockWordValid ComputableInPolyTime.id' (.const 2))
    (fun _ _ hWord => (boundedBlockWordValid_spec.mp hWord).1)
      (fun _ _ hWord => (boundedBlockWordValid_spec.mp hWord).2)
    negligible_inv_two_pow

-- The single-pair reduction works with the fixed two-symbol block alphabet.
example {family : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver (fun _ => 1) id family) :
    IsComputationalUHF encUnary encBits pure (fun _ _ => boundedBlockWordValid id (fun _ => 2) 1)
      (fun _ d (key : BitString d) => cascadeFamily (fun _ => 1) family (List.ofFn key)) := by
  have hValid : ComputableInPolyTime (fun p : ℕ × List Bool => boundedBlockWordValid id (fun
    _ => 2) 1 p.2)
      (encProd encUnary encBits) encBool :=
    (computableInPolyTime_boundedBlockWordValid ComputableInPolyTime.id' (.const 2)).comp
      ((ComputableInPolyTime.const 1).prod (.snd encUnary encBits))
  exact hF.isComputationalUHF_cascade (.const 1) (.const 2) hValid
    (fun _ _ hw => (boundedBlockWordValid_spec.mp hw).1)
      (fun _ _ hw => (boundedBlockWordValid_spec.mp hw).2)
    (Filter.Eventually.of_forall fun _ => Nat.zero_lt_one)
