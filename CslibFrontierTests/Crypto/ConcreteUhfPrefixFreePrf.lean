/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Primitives.UHF.PrefixFreePRF.Concrete

/-!
# Concrete test fixtures for PrefixFreePRF and Carter–Wegman hashing

Non-trivial finite instantiations (with zero `False` or refutable premises) exercising
`CslibFrontier.Crypto.Primitives.UHF.PrefixFreePRF.Concrete` over 2-bit Carter–Wegman inner-product
hashing (`ε_uhf = 1 / 2`), constant-hash collisions (`= 1`), and prefix-truncation breaks (`= 1`).
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteUhfPrefixFreePrf

open Cslib Cslib.Probability Cslib.Crypto
open scoped ENNReal NNReal

/-- `2`-bit inner-product Carter–Wegman hash mapping `2`-bit words to `1`-bit digests (`keyLen = 2`,
`inLen = 1`) with exact pairwise collision probability `1 / 2` on distinct 2-bit messages. -/
private def cwInnerHash : ℕ → List Bool → List Bool → List Bool
  | _, k, m => [Bool.xor (k.getD 0 false && m.getD 0 false) (k.getD 1 false && m.getD 1 false)]

private theorem cwInnerHash_isUniversal :
    ∀ n m₁ m₂, m₁ ≠ m₂ → (decide (m₁.length = 2)) = true → (decide (m₂.length = 2)) = true →
      (PMF.uniformOfFintype (BitString 2)).toOuterMeasure
        {k | PRF.hashThenPRFWordHash (fun _ => 2) (fun _ => 1) cwInnerHash n n k m₁ =
          PRF.hashThenPRFWordHash (fun _ => 2) (fun _ => 1) cwInnerHash n n k m₂} ≤
        (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  intro n m₁ m₂ hne hm₁ hm₂
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hcard : (Fintype.card (BitString 2) : ℝ≥0∞) = 4 := by simp [BitString]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, PMF.uniformOfFintype_apply, hcard]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hm₁' : m₁.length = 2 := decide_eq_true_eq.mp hm₁
  have hm₂' : m₂.length = 2 := decide_eq_true_eq.mp hm₂
  rcases m₁ with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, t₁⟩⟩⟩
  · exact absurd hm₁' (by decide)
  · exact absurd hm₁' (by simp)
  swap
  · exfalso; simp at hm₁'
  rcases m₂ with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, t₂⟩⟩⟩
  · exact absurd hm₂' (by decide)
  · exact absurd hm₂' (by simp)
  swap
  · exfalso; simp at hm₂'
  have hall : ∀ a₀ a₁ b₀ b₁ : Bool, [a₀, a₁] ≠ [b₀, b₁] →
      (Finset.univ.filter fun k : BitString 2 =>
        PRF.hashThenPRFWordHash (fun _ => 2) (fun _ => 1) cwInnerHash 0 0 k [a₀, a₁] =
          PRF.hashThenPRFWordHash (fun _ => 2) (fun _ => 1) cwInnerHash 0 0 k [b₀, b₁]).card ≤ 2 :=
    by decide
  have hfilter :
      ((Finset.univ.filter fun k : BitString 2 =>
          PRF.hashThenPRFWordHash (fun _ => 2) (fun _ => 1) cwInnerHash n n k [a₀, a₁] =
            PRF.hashThenPRFWordHash (fun _ => 2) (fun _ => 1) cwInnerHash n n k [b₀, b₁]).card :
          ℝ≥0∞) ≤ 2 := by
    exact_mod_cast hall a₀ a₁ b₀ b₁ hne
  have htwo : (2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  calc
    (↑(Finset.univ.filter fun k : BitString 2 =>
        PRF.hashThenPRFWordHash (fun _ => 2) (fun _ => 1) cwInnerHash n n k [a₀, a₁] =
          PRF.hashThenPRFWordHash (fun _ => 2) (fun _ => 1) cwInnerHash n n k [b₀, b₁]).card :
        ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹
      ≤ 2 * (4 : ℝ≥0∞)⁻¹ := mul_le_mul_of_nonneg_right hfilter (by positivity)
    _ = (2 : ℝ≥0∞)⁻¹ := htwo
    _ = (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by simp

/-- Concrete Carter–Wegman composition `hashThenPRFWord_carterWegman_indistinguishableWithin` on
`cwInnerHash` (`ε_uhf = 1 / 2`) with any fixed-length `4`-bit output family `F`. -/
private theorem cwInnerHash_carterWegman_concrete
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
          cwInnerHash F A n))
      (fun A n => (ProbComp.eval
        (PRF.hashThenPRFWordIdealRun (fun _ => 4) (fun _ w => decide (w.length = 2)) A
          (n, []))).map Prod.fst)
      (fun n (rp : ℕ × PRFResource) A => (A n []).IsQueryBounded rp.fst ∧
        PRFWithin n rp.snd
          (PRF.hashThenPRFWordReduction (fun _ => 2) (fun _ => 4)
            (fun _ w => decide (w.length = 2)) cwInnerHash A))
      (fun n rp => ε_prf n rp.snd + ((rp.fst.choose 2 : ℝ≥0) * (2 : ℝ≥0)⁻¹)) :=
  PRF.hashThenPRFWord_carterWegman_indistinguishableWithin
    (keyLen := fun _ => 2) (inLen := fun _ => 1) (outLen := fun _ => 4)
    (fun _ w => decide (w.length = 2)) cwInnerHash F
    (fun _ _ _ _ _ => rfl) hF (fun _ => (2 : ℝ≥0)⁻¹) cwInnerHash_isUniversal
    (TargetResource := ℕ × PRFResource)
    hPRF (fun _ rp => rp.snd) (fun _ rp => rp.fst) (fun _ _ _ h => h.1)
    (fun _ _ _ h => h.2)

/-- Concrete `= 1` constant-hash collision, `1 - 1 / 16` constant-hash 2-query break, `= 1`
dropped-prefix-freeness collision, and `1 - 1 / 16` non-prefix-free 2-query break. -/
theorem prefixFreePRF_sharpness_suite :
    (Game.succProbability (UHF.collisionGame pure (fun _ _ w => decide (2 ≤ w.length))
      (fun _ d (_ : BitString d) msg =>
        BitString.ofList 4 (UHF.constHashFamily (fun _ => 4) d [] msg))
      (UHF.constCollisionPair [false, false] [true, true]) 0) = 1) ∧
    (Game.advantage
      (ProbComp.eval (PRF.hashThenPRFWordRealGame (fun _ => 2)
        (fun _ w => decide (2 ≤ w.length)) (UHF.constHashFamily (fun _ => 2))
        (fun _ _ => [false, false, false, false])
        (UHF.twoQueryEqualityDistinguisher [false, false] [true, true]) 0))
      ((ProbComp.eval (PRF.hashThenPRFWordIdealRun (fun _ => 4)
        (fun _ w => decide (2 ≤ w.length))
        (UHF.twoQueryEqualityDistinguisher [false, false] [true, true]) (0, []))).map Prod.fst) =
      1 - ((2 : ℝ≥0) ^ 4)⁻¹) ∧
    (Game.succProbability (UHF.collisionGame pure (fun _ _ w => decide (2 ≤ w.length))
      (fun _ d (_ : BitString d) msg =>
        BitString.ofList 2 (UHF.prefixTruncHash (fun _ => 2) d [] msg))
      (UHF.constCollisionPair [false, true] ([false, true] ++ [false])) 0) = 1) ∧
    (¬ WordPrefixFree (fun w => decide (2 ≤ w.length))
      [[false, true], [false, true] ++ [false]]) ∧
    (Game.advantage
      (ProbComp.eval (prfRealGameOn (fun _ w => decide (2 ≤ w.length))
        (UHF.prefixIgnoringFamily (fun _ => 2) (fun _ _ => [false, false, false, false]))
        (UHF.twoQueryEqualityDistinguisher [false, true] ([false, true] ++ [false])) 0))
      (ProbComp.eval (prfIdealGameOn (fun _ w => decide (2 ≤ w.length)) (fun _ => 4)
        (UHF.twoQueryEqualityDistinguisher [false, true] ([false, true] ++ [false])) 0)) =
      1 - ((2 : ℝ≥0) ^ 4)⁻¹) := by
  have hne₁ : ([false, false] : List Bool) ≠ [true, true] := by decide
  have ht : ([false] : List Bool) ≠ [] := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact UHF.succProbability_collisionGame_constHash_eq_one pure
      (fun _ _ w => decide (2 ≤ w.length)) (fun _ => 4) hne₁ 0 (by simp) (by simp)
  · exact UHF.advantage_hashThenPRFWord_constHash_eq (fun _ => 2) (fun _ => 2) (fun _ => 4)
      (fun _ w => decide (2 ≤ w.length)) (fun _ _ => [false, false, false, false]) hne₁ 0
      (by simp) (by simp)
  · exact UHF.succProbability_collisionGame_prefixTrunc_eq_one pure
      (fun _ _ w => decide (2 ≤ w.length)) (fun _ => 2) (m₀ := [false, true]) ht 0
      (fun _ _ => by simp) (by simp) (by simp)
  · exact UHF.prefixPair_not_wordPrefixFree (fun w => decide (2 ≤ w.length))
      (m₀ := [false, true]) ht (by simp) (by simp)
  · exact UHF.advantage_prfOn_prefixIgnoring_eq (fun _ => 2) (fun _ => 4)
      (fun _ w => decide (2 ≤ w.length)) (fun _ _ => [false, false, false, false])
      (m₀ := [false, true]) ht 0 (by simp) (by simp) (by simp)

end CslibFrontierTests.Crypto.ConcreteUhfPrefixFreePrf
