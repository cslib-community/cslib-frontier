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
- 2-bit linear hashing via `Cslib.BitString.LinearHash.wordHash` (`ε_uhf = 1 / 2`) instantiating
  `PRF.hashThenPRFWord_universalHash_indistinguishableWithin_of_reduction_within`;
- resource-varying (`TargetResource := ℕ`) and `TargetWithin`-guarded (`2 ≤ n ∧ r ≤ 3` at
  `width = id`) instantiation of
  `UHF.multiQueryGame_prefixFreePRF_succWithin_of_reduction_within`;
- `= 1` single-pair collision via `UHF.succProbability_collisionGame_constCollisionPair_eq_one` and
  `Game.WithinQueries` (`q = 2`) breaks against `hashThenPRFWordRealGame` and `prfRealGameOn`
  (`1 - 1 / 16` advantage, covering proper-prefix and equal-length pairs).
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

/-- Resource-varying (`TargetResource := ℕ`) and `TargetWithin`-guarded instantiation of
`UHF.multiQueryGame_prefixFreePRF_succWithin_of_reduction_within` with `width := id` (`width 0 = 0`,
so global `hAlphabet` would be unsatisfiable at `n = 0`), guarded by `2 ≤ n ∧ r ≤ 3`. -/
private theorem test_multiQuery_prefixFreePRF_resource_varying
    {valid oracleValid : ℕ → List Bool → Bool}
    (family : List Bool → List Bool → List Bool)
    {PRFResource : Type*} {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn oracleValid family B n))
      (fun B n => ProbComp.eval (prfIdealGameOn oracleValid (fun _ => 4) B n))
      PRFWithin ε_prf)
    (mapRes : ℕ → ℕ → PRFResource)
    (hwithin : ∀ n r (guessBatch : ℕ × ℕ → ProbComp (List (List Bool))),
      (2 ≤ n ∧ r ≤ 3 ∧ ∀ guesses ∈ (ProbComp.eval (guessBatch (n, n))).support,
        guesses.length ≤ r) →
      PRFWithin n (mapRes n r)
        (UHF.prefixFreeBatchReduction id (fun _ => 4) (fun _ => r) valid guessBatch))
    (hBlocks : ∀ n word, valid n word = true → word.length / n ≤ 1)
    (hDomain : ∀ {n word block}, valid n word = true → block.length = n →
      oracleValid n (word ++ block) = true)
    (hExtend : ∀ {n key left right block}, key.length = n →
      valid n left = true → valid n right = true → block.length = n →
      family key left = family key right →
      family key (left ++ block) = family key (right ++ block)) :
    Game.SuccWithin
      (UHF.multiQueryGame pure (fun _ d => valid d)
        (fun _ d (key : BitString d) => family (List.ofFn key)))
      (fun n (r : ℕ) guessBatch => 2 ≤ n ∧ r ≤ 3 ∧
        ∀ guesses ∈ (ProbComp.eval (guessBatch (n, n))).support, guesses.length ≤ r)
      (fun n r => ε_prf n (mapRes n r) + (r.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ 4) :=
  UHF.multiQueryGame_prefixFreePRF_succWithin_of_reduction_within (width := id)
    (outLen := fun _ => 4) (valid := valid) (oracleValid := oracleValid) family (fun _ => 1)
    (TargetResource := ℕ)
    (TargetWithin := fun n r guessBatch => 2 ≤ n ∧ r ≤ 3 ∧
      ∀ guesses ∈ (ProbComp.eval (guessBatch (n, n))).support, guesses.length ≤ r)
    hPRF mapRes (fun _ r => r) hwithin (fun _ _ _ h => h.2.2) hBlocks
    (fun n r _ ⟨hn, hr, _⟩ => by
      have hpow : 4 ≤ 2 ^ n := by
        calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      simpa [id] using Nat.lt_of_le_of_lt hr hpow)
    hDomain hExtend

/-- Concrete `= 1` single-pair collision against `hashThenPRFWordHash` with a prefix-truncating
hash via `UHF.succProbability_collisionGame_constCollisionPair_eq_one`, paired with
`Game.WithinQueries` (`q = 2`) breaks against colliding `hashThenPRFWordRealGame` and
`prfRealGameOn` families (both proper-prefix and equal-length pairs). -/
private theorem test_collidingPair_concrete_breaks :
    Game.succProbability (UHF.collisionGame pure (fun _ _ w => decide (2 ≤ w.length))
      (PRF.hashThenPRFWordHash (fun _ => 2) (fun _ => 2) (fun _ _ msg => msg.take 2))
      (UHF.constCollisionPair [false, false, false] [false, false, true]) 0) = 1 ∧
    (¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (PRF.hashThenPRFWordRealGame (fun _ => 2)
        (fun _ w => decide (2 ≤ w.length)) (fun _ _ _ => [false, false])
        (fun _ _ => [false, false, false, false]) A m))
      (fun A m => (ProbComp.eval (PRF.hashThenPRFWordIdealRun (fun _ => 4)
        (fun _ w => decide (2 ≤ w.length)) A (m, []))).map Prod.fst)
      Game.WithinQueries (fun _ _ => 1 / 2)) ∧
    (¬ Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (prfRealGameOn (fun _ w => decide (2 ≤ w.length))
        (fun _ msg => msg.take 2 ++ [false, false]) B m))
      (fun B m =>
        ProbComp.eval (prfIdealGameOn (fun _ w => decide (2 ≤ w.length)) (fun _ => 4) B m))
      Game.WithinQueries (fun _ _ => 1 / 2)) ∧
    (Game.advantage
      (ProbComp.eval (prfRealGameOn (fun _ w => decide (2 ≤ w.length))
        (fun _ msg => msg.take 2 ++ [false, false])
        (PRF.twoQueryEqualityDistinguisher [false, false, false] [false, false, true]) 0))
      (ProbComp.eval (prfIdealGameOn (fun _ w => decide (2 ≤ w.length)) (fun _ => 4)
        (PRF.twoQueryEqualityDistinguisher [false, false, false] [false, false, true]) 0)) =
      1 - ((2 : ℝ≥0) ^ 4)⁻¹) := by
  have hlt : (1 / 2 : ℝ≥0) < 1 - ((2 : ℝ≥0) ^ 4)⁻¹ :=
    NNReal.coe_lt_coe.mp <| by
      rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))]
      norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply UHF.succProbability_collisionGame_constCollisionPair_eq_one (D := ℕ)
      (K := fun d => BitString ((fun _ => 2) d)) (Y := fun d => BitString ((fun _ => 2) d))
    · decide
    · simp
    · simp
    · intro d _ k
      simp [PRF.hashThenPRFWordHash]
  · refine Game.IndistinguishableWithin.not_of_lt 0 2
      (PRF.twoQueryEqualityDistinguisher [false, false] [true, true])
      (PRF.isQueryBounded_twoQueryEqualityDistinguisher [false, false] [true, true] 0) ?_
    rw [PRF.advantage_hashThenPRFWord_twoQueryEquality_eq (fun _ => 2) (fun _ => 4)
      (fun _ w => decide (2 ≤ w.length)) (fun _ _ _ => [false, false])
      (fun _ _ => [false, false, false, false]) (by decide) 0 (fun _ _ => rfl)
      (by simp) (by simp)]
    exact hlt
  · refine Game.IndistinguishableWithin.not_of_lt 0 2
      (PRF.twoQueryEqualityDistinguisher [false, true] [false, true, false])
      (PRF.isQueryBounded_twoQueryEqualityDistinguisher [false, true] [false, true, false] 0) ?_
    rw [PRF.advantage_prfOn_twoQueryEquality_eq (fun _ => 4)
      (fun _ w => decide (2 ≤ w.length)) (fun _ msg => msg.take 2 ++ [false, false])
      (m₀ := [false, true]) (m₁ := [false, true, false]) (by decide) 0 (fun _ _ => rfl)
      (by simp) (by simp)]
    exact hlt
  · exact PRF.advantage_prfOn_twoQueryEquality_eq (fun _ => 4)
      (fun _ w => decide (2 ≤ w.length)) (fun _ msg => msg.take 2 ++ [false, false])
      (m₀ := [false, false, false]) (m₁ := [false, false, true])
      (by decide) 0 (fun _ _ => rfl) (by simp) (by simp)

end CslibFrontierTests.Crypto.ConcreteUhfPrefixFreePrf
