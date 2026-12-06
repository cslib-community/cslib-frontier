/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Primitives.UHF.PrefixFreePRF.Concrete
import CslibFrontier.Probability.BitString.LinearHash

/-!
# Concrete test fixtures for PrefixFreePRF and universal hash-then-PRF composition

Non-trivial finite instantiations (with zero `False` or refutable premises) exercising
`CslibFrontier.Crypto.Primitives.UHF.PrefixFreePRF.Concrete`:
- 2-bit linear hashing via `Cslib.BitString.LinearHash.wordHash` (`ε_uhf = 1 / 2`) in
  `hashThenPRFWord_universalHash_indistinguishableWithin_of_reduction_within` (and the concrete
  multi-query, single-pair collision, and `PrefixFreePRF` transfer wrappers);
- exact `= 1` single-pair and multi-query collisions on `constHashFamily` and `prefixTruncHash`
  (covering both proper-prefix and equal-length colliding pairs via `PRF.hashThenPRFWordHash`);
- `Game.WithinQueries` (`q = 2`) concrete distinguishing breaks (`1 - 1 / 16` advantage) on
  `constHashFamily` and `prefixIgnoringFamily`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUhfPrefixFreePrf

open Cslib Cslib.Probability Cslib.Crypto Cslib.BitString
open scoped ENNReal NNReal

/-- Pairwise `1 / 2`-universality of `LinearHash.wordHash 1` on `2`-bit words, derived from
`LinearHash.isTwoUniversal_flat 2 1` and `LinearHash.wordHash_eq_ofFn`. -/
private theorem wordLinearHash21_isUniversal :
    ∀ n m₁ m₂, m₁ ≠ m₂ → (decide (m₁.length = 2)) = true → (decide (m₂.length = 2)) = true →
      (PMF.uniformOfFintype (BitString 2)).toOuterMeasure
        {k | PRF.hashThenPRFWordHash (fun _ => 2) (fun _ => 1)
          (fun _ => LinearHash.wordHash 1) n n k m₁ =
          PRF.hashThenPRFWordHash (fun _ => 2) (fun _ => 1)
            (fun _ => LinearHash.wordHash 1) n n k m₂} ≤
        (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  intro n m₁ m₂ hne hm₁ hm₂
  have hm₁' : m₁.length = 2 := decide_eq_true_eq.mp hm₁
  have hm₂' : m₂.length = 2 := decide_eq_true_eq.mp hm₂
  let x₁ : BitString 2 := BitString.ofList 2 m₁
  let x₂ : BitString 2 := BitString.ofList 2 m₂
  have hx : x₁ ≠ x₂ := fun heq => hne (by
    rw [← BitString.ofFn_ofList hm₁', ← BitString.ofFn_ofList hm₂']
    exact congrArg List.ofFn heq)
  have hbound :
      (PMF.uniformOfFintype (BitString (1 * 2))).toOuterMeasure
        {k | LinearHash.hash (BitString.blocksEquiv (m := 1) (k := 2) k) x₁ =
          LinearHash.hash (BitString.blocksEquiv (m := 1) (k := 2) k) x₂} ≤
        (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    have hu := LinearHash.isTwoUniversal_flat 2 1 x₁ x₂ hx
    simpa [BitString] using hu
  refine le_trans ?_ hbound
  refine le_of_eq (congrArg (PMF.uniformOfFintype (BitString 2)).toOuterMeasure
    (Set.ext fun k => ?_))
  have hrewrite : ∀ m : List Bool, m.length = 2 →
      PRF.hashThenPRFWordHash (fun _ => 2) (fun _ => 1)
        (fun _ => LinearHash.wordHash 1) n n k m =
      LinearHash.hash (BitString.blocksEquiv (m := 1) (k := 2) k) (BitString.ofList 2 m) := by
    intro m hm
    have heq := LinearHash.wordHash_eq_ofFn (n := 2) (m := 1) (List.ofFn k) (BitString.ofList 2 m)
    rw [BitString.ofFn_ofList hm, BitString.ofList_ofFn] at heq
    rw [PRF.hashThenPRFWordHash, heq, BitString.ofList_ofFn, BitString.blocksEquiv_apply]
  simp only [Set.mem_ofPred_eq, hrewrite m₁ hm₁', hrewrite m₂ hm₂']
  rfl

/-- Concrete universal-hash composition on `LinearHash.wordHash 1` (`ε_uhf = 1 / 2`) with any
fixed-length `4`-bit output family `F`. -/
private theorem wordLinearHash21_universalHash_concrete
    (F : List Bool → List Bool → List Bool)
    (hF : ∀ key q, q.length = 1 → (F key q).length = 4)
    {PRFResource : Type*} {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame (fun _ => 1) F B n))
      (fun B n => ProbComp.eval (prfIdealGame (fun _ => 1) (fun _ => 4) B n))
      PRFWithin ε_prf) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (PRF.hashThenPRFWordRealGame (fun _ => 2) (fun _ w => decide (w.length = 2))
          (fun _ => LinearHash.wordHash 1) F A n))
      (fun A n => (ProbComp.eval
        (PRF.hashThenPRFWordIdealRun (fun _ => 4) (fun _ w => decide (w.length = 2)) A
          (n, []))).map Prod.fst)
      (fun n (rp : ℕ × PRFResource) A => (A n []).IsQueryBounded rp.fst ∧
        PRFWithin n rp.snd
          (PRF.hashThenPRFWordReduction (fun _ => 2) (fun _ => 4)
            (fun _ w => decide (w.length = 2)) (fun _ => LinearHash.wordHash 1) A))
      (fun n rp => ε_prf n rp.snd + ((rp.fst.choose 2 : ℝ≥0) * (2 : ℝ≥0)⁻¹)) :=
  PRF.hashThenPRFWord_universalHash_indistinguishableWithin_of_reduction_within
    (keyLen := fun _ => 2) (inLen := fun _ => 1) (outLen := fun _ => 4)
    (fun _ w => decide (w.length = 2)) (fun _ => LinearHash.wordHash 1) F
    (fun _ _ _ _ _ => by simp) hF (fun _ => (2 : ℝ≥0)⁻¹) wordLinearHash21_isUniversal
    (TargetResource := ℕ × PRFResource)
    hPRF (fun _ rp => rp.snd) (fun _ rp => rp.fst) (fun _ _ _ h => h.1)
    (fun _ _ _ h => h.2)

/-- Exercise the prefix-free PRF-to-UHF reduction steps and multi-query / single-pair
hash-then-PRF steps at concrete word widths. -/
example
    (valid oracleValid : ℕ → List Bool → Bool) (family F : List Bool → List Bool → List Bool)
    (maxBlocks : ℕ → ℕ) {TargetResource PRFResource UHFResource : Type*}
    {TargetWithinC :
      ℕ → TargetResource → (ℕ × ℕ → ProbComp (UHF.CollisionGuess (List Bool))) → Prop}
    {TargetWithinB : ℕ → TargetResource → (ℕ × ℕ → ProbComp (List (List Bool))) → Prop}
    {TargetWithinO : ℕ → TargetResource → OracleDistinguisher → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {UHFWithinC : ℕ → UHFResource → (ℕ × ℕ → ProbComp (UHF.CollisionGuess (List Bool))) → Prop}
    {UHFWithinB : ℕ → UHFResource → (ℕ × ℕ → ProbComp (List (List Bool))) → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0} {ε_uhf : ℕ → UHFResource → ℝ≥0}
    (hPRFOn : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn oracleValid family B n))
      (fun B n => ProbComp.eval (prfIdealGameOn oracleValid (fun _ => 4) B n))
      PRFWithin ε_prf)
    (hPRF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame (fun _ => 1) F B n))
      (fun B n => ProbComp.eval (prfIdealGame (fun _ => 1) (fun _ => 4) B n))
      PRFWithin ε_prf)
    (hUHFC : Game.SuccWithin
      (UHF.collisionGame pure (fun k _ => valid k)
        (PRF.hashThenPRFWordHash (fun _ => 2) (fun _ => 1) (fun _ => LinearHash.wordHash 1)))
      UHFWithinC ε_uhf)
    (hUHFB : Game.SuccWithin
      (UHF.multiQueryGame pure (fun k _ => valid k)
        (PRF.hashThenPRFWordHash (fun _ => 2) (fun _ => 1) (fun _ => LinearHash.wordHash 1)))
      UHFWithinB ε_uhf)
    (hDomain : ∀ {n word block}, valid n word = true → block.length = 2 →
      oracleValid n (word ++ block) = true)
    (hExtend : ∀ {n key left right block}, key.length = n →
      valid n left = true → valid n right = true → block.length = 2 →
      family key left = family key right →
      family key (left ++ block) = family key (right ++ block))
    (hBlocks : ∀ n word, valid n word = true → word.length / 2 ≤ maxBlocks n)
    (hAlphabet : ∀ n, maxBlocks n * 3 < 2 ^ 2)
    (mapPrf : ℕ → TargetResource → PRFResource) (mapUhf : ℕ → TargetResource → UHFResource)
    (hWC : ∀ n r guessPair, TargetWithinC n r guessPair →
      PRFWithin n (mapPrf n r) (UHF.prefixFreeCollisionReduction (fun _ => 2) (fun _ => 4)
        valid guessPair))
    (hWB : ∀ n r guessBatch, TargetWithinB n r guessBatch →
      PRFWithin n (mapPrf n r) (UHF.prefixFreeBatchReduction (fun _ => 2) (fun _ => 4)
        (fun _ => 3) valid guessBatch))
    (hBud : ∀ n r guessBatch, TargetWithinB n r guessBatch →
      ∀ gs ∈ (ProbComp.eval (guessBatch (n, n))).support, gs.length ≤ 3)
    (hWO : ∀ n r A, TargetWithinO n r A →
      PRFWithin n (mapPrf n r)
        (PRF.hashThenPRFWordReduction (fun _ => 2) (fun _ => 4) valid
          (fun _ => LinearHash.wordHash 1) A))
    (hWUB : ∀ n r A, TargetWithinO n r A →
      UHFWithinB n (mapUhf n r) (fun p => PRF.hashThenPRFWordIdealQueries (fun _ => 4) valid A
        (p.fst, [])))
    (hWUC : ∀ n r A, TargetWithinO n r A →
      UHFWithinC n (mapUhf n r) (fun p => UHF.collisionPairReduction []
        (PRF.hashThenPRFWordIdealQueries (fun _ => 4) valid A (p.fst, []))))
    (hq : ∀ n r A, TargetWithinO n r A → (A n []).IsQueryBounded 3)
    (hH : ∀ n key msg, key.length = 2 → valid n msg = true →
      (LinearHash.wordHash 1 key msg).length = 1)
    (hF : ∀ key q, q.length = 1 → (F key q).length = 4) :
    Game.SuccWithin (UHF.collisionGame pure (fun _ d => valid d)
      (fun _ d (key : BitString d) => family (List.ofFn key))) TargetWithinC
      (fun n r => ε_prf n (mapPrf n r) + ((2 : ℝ≥0) ^ 4)⁻¹) ∧
    Game.SuccWithin (UHF.multiQueryGame pure (fun _ d => valid d)
      (fun _ d (key : BitString d) => family (List.ofFn key))) TargetWithinB
      (fun n r => ε_prf n (mapPrf n r) + ((3 : ℕ).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ 4) ∧
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (PRF.hashThenPRFWordRealGame (fun _ => 2) valid
        (fun _ => LinearHash.wordHash 1) F A n))
      (fun A n => (ProbComp.eval (PRF.hashThenPRFWordIdealRun (fun _ => 4) valid A
        (n, []))).map Prod.fst)
      TargetWithinO (fun n r => ε_prf n (mapPrf n r) + ε_uhf n (mapUhf n r)) ∧
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (PRF.hashThenPRFWordRealGame (fun _ => 2) valid
        (fun _ => LinearHash.wordHash 1) F A n))
      (fun A n => (ProbComp.eval (PRF.hashThenPRFWordIdealRun (fun _ => 4) valid A
        (n, []))).map Prod.fst)
      TargetWithinO
        (fun n r => ε_prf n (mapPrf n r) + ((3 : ℝ≥0) ^ 2 / 2) * ε_uhf n (mapUhf n r)) :=
  ⟨UHF.collisionGame_prefixFreePRF_succWithin_of_reduction_within family hPRFOn mapPrf hWC
      hDomain hExtend,
    UHF.multiQueryGame_prefixFreePRF_succWithin_of_reduction_within family maxBlocks hPRFOn mapPrf
      hWB hBud hBlocks hAlphabet hDomain hExtend,
    PRF.hashThenPRFWord_multiQuery_indistinguishableWithin_of_reduction_within valid
      (fun _ => LinearHash.wordHash 1) F hH hF hPRF hUHFB mapPrf mapUhf hWO hWUB,
    PRF.hashThenPRFWord_collision_indistinguishableWithin_of_reduction_within valid
      (fun _ => LinearHash.wordHash 1) F hH hF hPRF hUHFC mapPrf mapUhf (fun _ _ => 3) hq hWO
      hWUC⟩

/-- Exercise `UHF.prefixFreePseudorandomFunctionOn_of_indistinguishableWithin`. -/
example {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool}
    (hpoly : Turing.MultiTapeTM.ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (hlen : ∀ key query, valid key.length query = true →
      (family key query).length = outLen key.length)
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (h : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn valid family B n))
      (fun B n => ProbComp.eval (prfIdealGameOn valid outLen B n)) Within ε)
    (hsched : ∀ B : OracleDistinguisher, IsPrefixFreeOraclePPT valid outLen B →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) B)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible fun n => ε n (r n)) :
    PrefixFreePseudorandomFunctionOn valid outLen family :=
  UHF.prefixFreePseudorandomFunctionOn_of_indistinguishableWithin hpoly hlen PolyResource h hsched
    hneg

/-- Concrete `= 1` single-pair and multi-query collisions on `constHashFamily` via
`PRF.hashThenPRFWordHash` and `collisionPairToBatch`. -/
example :
    Game.succProbability (UHF.collisionGame pure (fun _ _ w => decide (2 ≤ w.length))
      (PRF.hashThenPRFWordHash (fun _ => 2) (fun _ => 4) (UHF.constHashFamily (fun _ => 4)))
      (UHF.constCollisionPair [false, false] [true, true]) 0) = 1 := by
  apply UHF.succProbability_collisionGame_constCollisionPair_eq_one
  · decide
  · simp
  · simp
  · intro d _ k
    simp [PRF.hashThenPRFWordHash, UHF.constHashFamily]

example :
    Game.succProbability (UHF.multiQueryGame pure (fun _ _ w => decide (2 ≤ w.length))
      (PRF.hashThenPRFWordHash (fun _ => 2) (fun _ => 4) (UHF.constHashFamily (fun _ => 4)))
      (fun p => UHF.collisionPairToBatch
        (UHF.constCollisionPair [false, false] [true, true] p)) 0) = 1 := by
  apply UHF.succProbability_multiQueryGame_constCollisionPair_eq_one
  · decide
  · simp
  · simp
  · intro d _ k
    simp [PRF.hashThenPRFWordHash, UHF.constHashFamily]

example :
    ¬ Game.SuccWithin (UHF.collisionGame pure (fun _ _ w => decide (2 ≤ w.length))
        (PRF.hashThenPRFWordHash (fun _ => 2) (fun _ => 4) (UHF.constHashFamily (fun _ => 4))))
      (fun _ (_ : Unit) A => A = UHF.constCollisionPair [false, false] [true, true])
      (fun _ _ => 1 / 2) := by
  apply UHF.not_collision_succWithin_of_constCollisionPair
    (m₀ := [false, false]) (m₁ := [true, true]) (hne := by decide) (n := 0) (r := ())
    (hv₀ := by simp) (hv₁ := by simp) (hw := rfl)
    (hε := NNReal.coe_lt_coe.mp (by norm_num))
  intro d _ k
  simp [PRF.hashThenPRFWordHash, UHF.constHashFamily]

/-- Concrete `Game.WithinQueries` (`q = 2`) break on constant-hash `hashThenPRFWord`. -/
example :
    (PRF.twoQueryEqualityDistinguisher [false, false] [true, true] 0 []).IsQueryBounded 2 ∧
    (Game.advantage
      (ProbComp.eval (PRF.hashThenPRFWordRealGame (fun _ => 2)
        (fun _ w => decide (2 ≤ w.length)) (UHF.constHashFamily (fun _ => 2))
        (fun _ _ => [false, false, false, false])
        (PRF.twoQueryEqualityDistinguisher [false, false] [true, true]) 0))
      ((ProbComp.eval (PRF.hashThenPRFWordIdealRun (fun _ => 4)
        (fun _ w => decide (2 ≤ w.length))
        (PRF.twoQueryEqualityDistinguisher [false, false] [true, true]) (0, []))).map Prod.fst) =
      1 - ((2 : ℝ≥0) ^ 4)⁻¹) := by
  have hne : ([false, false] : List Bool) ≠ [true, true] := by decide
  exact ⟨PRF.isQueryBounded_twoQueryEqualityDistinguisher [false, false] [true, true] 0,
    PRF.advantage_hashThenPRFWord_constHash_eq (fun _ => 2) (fun _ => 2) (fun _ => 4)
      (fun _ w => decide (2 ≤ w.length)) (fun _ _ => [false, false, false, false]) hne 0
      (by simp) (by simp)⟩

example :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (PRF.hashThenPRFWordRealGame (fun _ => 2)
        (fun _ w => decide (2 ≤ w.length)) (UHF.constHashFamily (fun _ => 2))
        (fun _ _ => [false, false, false, false]) A m))
      (fun A m => (ProbComp.eval (PRF.hashThenPRFWordIdealRun (fun _ => 4)
        (fun _ w => decide (2 ≤ w.length)) A (m, []))).map Prod.fst)
      Game.WithinQueries (fun _ _ => 1 / 2) := by
  have hlt : (1 / 2 : ℝ≥0) < 1 - ((2 : ℝ≥0) ^ 4)⁻¹ :=
    NNReal.coe_lt_coe.mp <| by
      rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))]
      norm_num
  exact PRF.not_hashThenPRFWord_constHash_indistinguishableWithin (fun _ => 2) (fun _ => 2)
    (fun _ => 4) (fun _ w => decide (2 ≤ w.length)) (fun _ _ => [false, false, false, false])
    (by decide) 0 2 (by simp) (by simp)
    (PRF.isQueryBounded_twoQueryEqualityDistinguisher [false, false] [true, true] 0) hlt

/-- Concrete `= 1` prefix-truncation collisions (proper-prefix & equal-length pairs),
`WordPrefixFree` violation, and `Game.WithinQueries` (`q = 2`) break on `prefixIgnoringFamily`. -/
example :
    Game.succProbability (UHF.collisionGame pure (fun _ _ w => decide (2 ≤ w.length))
      (PRF.hashThenPRFWordHash (fun _ => 2) (fun _ => 2) (UHF.prefixTruncHash (fun _ => 2)))
      (UHF.constCollisionPair [false, true] ([false, true] ++ [false])) 0) = 1 := by
  apply UHF.succProbability_collisionGame_constCollisionPair_eq_one
  · decide
  · simp
  · simp
  · intro d _ k
    simp [PRF.hashThenPRFWordHash, UHF.prefixTruncHash]

example :
    Game.succProbability (UHF.collisionGame pure (fun _ _ w => decide (2 ≤ w.length))
      (PRF.hashThenPRFWordHash (fun _ => 2) (fun _ => 2) (UHF.prefixTruncHash (fun _ => 2)))
      (UHF.constCollisionPair [false, false, false] [false, false, true]) 0) = 1 := by
  apply UHF.succProbability_collisionGame_constCollisionPair_eq_one
  · decide
  · simp
  · simp
  · intro d _ k
    simp [PRF.hashThenPRFWordHash, UHF.prefixTruncHash]

example :
    ¬ WordPrefixFree (fun w => decide (2 ≤ w.length))
      [[false, true], [false, true] ++ [false]] :=
  UHF.prefixPair_not_wordPrefixFree (fun w => decide (2 ≤ w.length))
    (m₀ := [false, true]) (by decide) (by simp) (by simp)

example :
    Game.advantage
      (ProbComp.eval (prfRealGameOn (fun _ w => decide (2 ≤ w.length))
        (PRF.prefixIgnoringFamily (fun _ => 2) (fun _ _ => [false, false, false, false]))
        (PRF.twoQueryEqualityDistinguisher [false, true] ([false, true] ++ [false])) 0))
      (ProbComp.eval (prfIdealGameOn (fun _ w => decide (2 ≤ w.length)) (fun _ => 4)
        (PRF.twoQueryEqualityDistinguisher [false, true] ([false, true] ++ [false])) 0)) =
      1 - ((2 : ℝ≥0) ^ 4)⁻¹ :=
  PRF.advantage_prfOn_prefixIgnoring_eq (fun _ => 2) (fun _ => 4)
    (fun _ w => decide (2 ≤ w.length)) (fun _ _ => [false, false, false, false])
    (m₀ := [false, true]) (by decide) 0 (by simp) (by simp) (by simp)

example :
    ¬ Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (prfRealGameOn (fun _ w => decide (2 ≤ w.length))
        (PRF.prefixIgnoringFamily (fun _ => 2) (fun _ _ => [false, false, false, false])) B m))
      (fun B m =>
        ProbComp.eval (prfIdealGameOn (fun _ w => decide (2 ≤ w.length)) (fun _ => 4) B m))
      Game.WithinQueries (fun _ _ => 1 / 2) := by
  have hlt : (1 / 2 : ℝ≥0) < 1 - ((2 : ℝ≥0) ^ 4)⁻¹ :=
    NNReal.coe_lt_coe.mp <| by
      rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))]
      norm_num
  exact PRF.not_prefixIgnoring_prf_indistinguishableWithin (fun _ => 2) (fun _ => 4)
    (fun _ w => decide (2 ≤ w.length)) (fun _ _ => [false, false, false, false])
    (m₀ := [false, true]) (by decide) 0 2 (by simp) (by simp) (by simp)
    (PRF.isQueryBounded_twoQueryEqualityDistinguisher [false, true] ([false, true] ++ [false]) 0)
    hlt

end CslibFrontierTests.Crypto.ConcreteUhfPrefixFreePrf
