/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.HashThenPRF
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.UHF.PrefixFreePRF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete security and sharpness for prefix-free PRFs and UHF-composed PRFs

Concrete finite-resource bounds (`Game.SuccWithin`, `Game.IndistinguishableWithin`) and sharpness
attacks for:
1. Extending a prefix-free PRF into a single-pair or multi-query computational UHF
   (`CslibFrontier/Crypto/Primitives/UHF/PrefixFreePRF.lean`, [BonehShoup2023], Theorem 7.3).
2. Composing a universal hash function (statistical Carter–Wegman or computational UHF) with a
   fixed-input or domain-restricted prefix-free PRF (`HashThenPRF.lean`, [BonehShoup2023],
   Theorem 7.7; [WegmanCarter1981]).

## Main results

* `Cslib.Crypto.UHF.collisionGame_succWithin_of_prefixFreePRF` and
  `Cslib.Crypto.UHF.multiQueryGame_succWithin_of_prefixFreePRF`: concrete `Game.SuccWithin` bounds
  from extendable prefix-free PRF indistinguishability over arbitrary `{Within}`.
* `Cslib.Crypto.PRF.hashThenPRFWord_carterWegman_indistinguishableWithin`: concrete Carter–Wegman
  `Game.IndistinguishableWithin` bound `ε_prf + (q.choose 2) * ε_uhf` over arbitrary `{Within}`.
* `Cslib.Crypto.PRF.hashThenPRFWord_indistinguishableWithin_of_collision` and
  `Cslib.Crypto.PRF.hashThenPRFWord_indistinguishableWithin_of_prefixFreePRF`: concrete
  computational UHF + PRF and fixed-domain prefix-free PRF compositions over arbitrary `{Within}`.
* Concrete-to-asymptotic recovery (`Cslib.Crypto.UHF.isComputationalUHF_of_within`,
  `Cslib.Crypto.UHF.isMultiQueryUHF_of_within`,
  `Cslib.Crypto.PRF.hashThenPRFWord_of_carterWegman_within`).
* Exact `= 1` collision and prefix-free separation attacks over arbitrary `{Within}`: constant-hash
  collision (`= 1`), constant-hash 2-query Carter–Wegman distinguisher, prefix-truncation collision
  when prefix-freeness is dropped (`= 1`), and non-prefix-free 2-query PRF distinguisher.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 4.6.1 and 7.1–7.3, Theorems 7.3 and 7.7.
* [M. N. Wegman, J. L. Carter, *New hash functions and their use in authentication and set
  equality*][WegmanCarter1981].
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

namespace UHF

/-! ### Concrete prefix-free PRF → UHF bounds over arbitrary `{Within}` -/

/-- **Concrete single-pair UHF bound from an extendable prefix-free PRF** over arbitrary
`{TargetWithin}` and `{PRFWithin}` ([BonehShoup2023], Theorem 7.3, (7.6)):
`SuccWithin ≤ ε_prf + (2 ^ outLen n)⁻¹`. -/
theorem collisionGame_succWithin_of_prefixFreePRF
    {width outLen : ℕ → ℕ} {valid oracleValid : ℕ → List Bool → Bool}
    (family : List Bool → List Bool → List Bool)
    {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → (ℕ × ℕ → ProbComp (CollisionGuess (List Bool))) → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn oracleValid family B n))
      (fun B n => ProbComp.eval (prfIdealGameOn oracleValid outLen B n))
      PRFWithin ε_prf)
    (mapRes : ℕ → TargetResource → PRFResource)
    (hwithin : ∀ n r guessPair, TargetWithin n r guessPair →
      PRFWithin n (mapRes n r) (prefixFreeCollisionReduction width outLen valid guessPair))
    (hDomain : ∀ {n word block}, valid n word = true → block.length = width n →
      oracleValid n (word ++ block) = true)
    (hExtend : ∀ {n key left right block}, key.length = n →
      valid n left = true → valid n right = true → block.length = width n →
      family key left = family key right →
      family key (left ++ block) = family key (right ++ block)) :
    Game.SuccWithin
      (collisionGame pure (fun _ d => valid d)
        (fun _ d (key : BitString d) => family (List.ofFn key)))
      TargetWithin
      (fun n r => ε_prf n (mapRes n r) + ((2 : ℝ≥0) ^ outLen n)⁻¹) := by
  intro n r guessPair hw
  have hred := succProbability_collisionGame_le_prefixFreeCollisionReduction
    (width := width) (outLen := outLen) (valid := valid) (oracleValid := oracleValid)
    family guessPair n (hDomain (n := n)) (hExtend (n := n))
  refine hred.trans ?_
  exact add_le_add (hPRF n (mapRes n r)
    (prefixFreeCollisionReduction width outLen valid guessPair) (hwithin n r guessPair hw))
    le_rfl

/-- **Concrete multi-query UHF bound from an extendable prefix-free PRF** over arbitrary
`{TargetWithin}` and `{PRFWithin}`: `SuccWithin ≤ ε_prf + (Q n).choose 2 / 2 ^ outLen n`. -/
theorem multiQueryGame_succWithin_of_prefixFreePRF
    {width outLen Q : ℕ → ℕ} {valid oracleValid : ℕ → List Bool → Bool}
    (family : List Bool → List Bool → List Bool) (maxBlocks : ℕ → ℕ)
    {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → (ℕ × ℕ → ProbComp (List (List Bool))) → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn oracleValid family B n))
      (fun B n => ProbComp.eval (prfIdealGameOn oracleValid outLen B n))
      PRFWithin ε_prf)
    (mapRes : ℕ → TargetResource → PRFResource)
    (hwithin : ∀ n r guessBatch, TargetWithin n r guessBatch →
      PRFWithin n (mapRes n r) (prefixFreeBatchReduction width outLen Q valid guessBatch))
    (hBudget : ∀ n r guessBatch, TargetWithin n r guessBatch →
      ∀ guesses ∈ (ProbComp.eval (guessBatch (n, n))).support, guesses.length ≤ Q n)
    (hBlocks : ∀ n word, valid n word = true → word.length / width n ≤ maxBlocks n)
    (hAlphabet : ∀ n, maxBlocks n * Q n < 2 ^ width n)
    (hDomain : ∀ {n word block}, valid n word = true → block.length = width n →
      oracleValid n (word ++ block) = true)
    (hExtend : ∀ {n key left right block}, key.length = n →
      valid n left = true → valid n right = true → block.length = width n →
      family key left = family key right →
      family key (left ++ block) = family key (right ++ block)) :
    Game.SuccWithin
      (multiQueryGame pure (fun _ d => valid d)
        (fun _ d (key : BitString d) => family (List.ofFn key)))
      TargetWithin
      (fun n r => ε_prf n (mapRes n r) + ((Q n).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ outLen n) := by
  intro n r guessBatch hw
  have hred := succProbability_multiQueryGame_le_prefixFreeBatchReduction
    (width := width) (outLen := outLen) (Q := Q) (valid := valid) (oracleValid := oracleValid)
    family guessBatch n (maxBlocks n) (hBudget n r guessBatch hw) (hBlocks n) (hAlphabet n)
    (hDomain (n := n)) (hExtend (n := n))
  refine hred.trans ?_
  exact add_le_add (hPRF n (mapRes n r)
    (prefixFreeBatchReduction width outLen Q valid guessBatch) (hwithin n r guessBatch hw))
    le_rfl

/-! ### Concrete-to-asymptotic recovery (PrefixFreePRF → UHF) -/

/-- Recover asymptotic `PrefixFreePseudorandomFunctionOn` from a concrete
`Game.IndistinguishableWithin` bound along negligible schedules covering `IsPrefixFreeOraclePPT`. -/
theorem prefixFreePseudorandomFunctionOn_of_indistinguishableWithin
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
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
    PrefixFreePseudorandomFunctionOn valid outLen family where
  polyTime := hpoly
  length_eq := hlen
  secure := h.indistinguishable PolyResource hsched hneg

/-- Recover asymptotic `IsComputationalUHF` from concrete prefix-free PRF indistinguishability. -/
theorem isComputationalUHF_of_within
    {width outLen : ℕ → ℕ} {valid oracleValid : ℕ → List Bool → Bool}
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, oracleValid key.length query = true →
      (family key query).length = outLen key.length)
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (h : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn oracleValid family B n))
      (fun B n => ProbComp.eval (prfIdealGameOn oracleValid outLen B n)) Within ε)
    (hsched : ∀ B : OracleDistinguisher, IsPrefixFreeOraclePPT oracleValid outLen B →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) B)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible fun n => ε n (r n))
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (haligned : ∀ n word, valid n word = true → 0 < width n ∧ width n ∣ word.length)
    (hDomain : ∀ {n word block}, valid n word = true → block.length = width n →
      oracleValid n (word ++ block) = true)
    (hExtend : ∀ {n key left right block}, key.length = n →
      valid n left = true → valid n right = true → block.length = width n →
      family key left = family key right →
      family key (left ++ block) = family key (right ++ block))
    (hout : Negligible fun n => ((2 : ℝ≥0) ^ outLen n)⁻¹) :
    IsComputationalUHF encUnary encBits pure (fun _ d => valid d)
      (fun _ d (key : BitString d) => family (List.ofFn key)) :=
  isComputationalUHF_of_extendable_prefixFreePRF
    (prefixFreePseudorandomFunctionOn_of_indistinguishableWithin hpoly hlen PolyResource h
      hsched hneg)
    hwidth hvalid haligned hDomain hExtend hout

/-- Recover asymptotic `IsMultiQueryUHF` from concrete prefix-free PRF indistinguishability. -/
theorem isMultiQueryUHF_of_within
    {width outLen maxBlocks : ℕ → ℕ} {valid oracleValid : ℕ → List Bool → Bool}
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, oracleValid key.length query = true →
      (family key query).length = outLen key.length)
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (h : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn oracleValid family B n))
      (fun B n => ProbComp.eval (prfIdealGameOn oracleValid outLen B n)) Within ε)
    (hsched : ∀ B : OracleDistinguisher, IsPrefixFreeOraclePPT oracleValid outLen B →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) B)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible fun n => ε n (r n))
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (haligned : ∀ n word, valid n word = true → 0 < width n ∧ width n ∣ word.length)
    (hBlocks : ∀ n word, valid n word = true → word.length / width n ≤ maxBlocks n)
    (hMaxBlocks : PolynomiallyBounded maxBlocks)
    (hDomain : ∀ {n word block}, valid n word = true → block.length = width n →
      oracleValid n (word ++ block) = true)
    (hProbe : ∀ᶠ n in Filter.atTop, oracleValid n (List.replicate (width n) false) = true)
    (hExtend : ∀ {n key left right block}, key.length = n →
      valid n left = true → valid n right = true → block.length = width n →
      family key left = family key right →
      family key (left ++ block) = family key (right ++ block))
    (hAlphabet : Negligible fun n => ((2 : ℝ≥0) ^ width n)⁻¹)
    (hout : Negligible fun n => ((2 : ℝ≥0) ^ outLen n)⁻¹) :
    IsMultiQueryUHF encUnary encBits pure (fun _ d => valid d)
      (fun _ d (key : BitString d) => family (List.ofFn key)) :=
  isMultiQueryUHF_of_extendable_prefixFreePRF
    (prefixFreePseudorandomFunctionOn_of_indistinguishableWithin hpoly hlen PolyResource h
      hsched hneg)
    hwidth hvalid haligned hBlocks hMaxBlocks hDomain hProbe hExtend hAlphabet hout

end UHF

namespace PRF

/-! ### Concrete Carter–Wegman and UHF-composed PRF bounds over arbitrary `{Within}` -/

/-- **Concrete multi-query UHF + PRF composition** (`ε_prf + ε_uhf`) over arbitrary
`{TargetWithin}`, `{PRFWithin}`, and `{UHFWithin}` ([BonehShoup2023], Theorem 7.7, (7.20)). -/
theorem hashThenPRFWord_indistinguishableWithin_of_multiQuery
    {keyLen inLen outLen : ℕ → ℕ}
    (valid : ℕ → List Bool → Bool) (H : ℕ → List Bool → List Bool → List Bool)
    (F : List Bool → List Bool → List Bool)
    (hH : ∀ n key msg, key.length = keyLen n → valid n msg = true →
      (H n key msg).length = inLen n)
    (hF : ∀ key query, query.length = inLen key.length → (F key query).length = outLen key.length)
    {TargetResource PRFResource UHFResource : Type*}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {UHFWithin : ℕ → UHFResource → (ℕ × ℕ → ProbComp (List (List Bool))) → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0} {ε_uhf : ℕ → UHFResource → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame inLen F B n))
      (fun B n => ProbComp.eval (prfIdealGame inLen outLen B n))
      PRFWithin ε_prf)
    (hUHF : Game.SuccWithin
      (UHF.multiQueryGame pure (fun k _ => valid k) (hashThenPRFWordHash keyLen inLen H))
      UHFWithin ε_uhf)
    (mapPrf : ℕ → TargetResource → PRFResource)
    (mapUhf : ℕ → TargetResource → UHFResource)
    (hwithinPrf : ∀ n r A, TargetWithin n r A →
      PRFWithin n (mapPrf n r) (hashThenPRFWordReduction keyLen outLen valid H A))
    (hwithinUhf : ∀ n r A, TargetWithin n r A →
      UHFWithin n (mapUhf n r) (fun p => hashThenPRFWordIdealQueries outLen valid A (p.fst, []))) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (hashThenPRFWordRealGame keyLen valid H F A n))
      (fun A n => (ProbComp.eval (hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst)
      TargetWithin
      (fun n r => ε_prf n (mapPrf n r) + ε_uhf n (mapUhf n r)) := by
  intro n r A hw
  refine (advantage_hashThenPRFWord_le_add_multiQuery valid H F hH hF A n).trans ?_
  exact add_le_add (hPRF n (mapPrf n r) _ (hwithinPrf n r A hw))
    (hUHF n (mapUhf n r) _ (hwithinUhf n r A hw))

/-- **Concrete single-pair computational UHF + PRF composition**
(`ε_prf + (q ^ 2 / 2) * ε_uhf`) over arbitrary `{TargetWithin}`, `{PRFWithin}`, and `{UHFWithin}`
([BonehShoup2023], Theorem 7.7, (7.19)). -/
theorem hashThenPRFWord_indistinguishableWithin_of_collision
    {keyLen inLen outLen : ℕ → ℕ}
    (valid : ℕ → List Bool → Bool) (H : ℕ → List Bool → List Bool → List Bool)
    (F : List Bool → List Bool → List Bool)
    (hH : ∀ n key msg, key.length = keyLen n → valid n msg = true →
      (H n key msg).length = inLen n)
    (hF : ∀ key query, query.length = inLen key.length → (F key query).length = outLen key.length)
    {TargetResource PRFResource UHFResource : Type*}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {UHFWithin : ℕ → UHFResource → (ℕ × ℕ → ProbComp (UHF.CollisionGuess (List Bool))) → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0} {ε_uhf : ℕ → UHFResource → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame inLen F B n))
      (fun B n => ProbComp.eval (prfIdealGame inLen outLen B n))
      PRFWithin ε_prf)
    (hUHF : Game.SuccWithin
      (UHF.collisionGame pure (fun k _ => valid k) (hashThenPRFWordHash keyLen inLen H))
      UHFWithin ε_uhf)
    (mapPrf : ℕ → TargetResource → PRFResource)
    (mapUhf : ℕ → TargetResource → UHFResource)
    (q : ℕ → TargetResource → ℕ)
    (hq : ∀ n r A, TargetWithin n r A → (A n []).IsQueryBounded (q n r))
    (hwithinPrf : ∀ n r A, TargetWithin n r A →
      PRFWithin n (mapPrf n r) (hashThenPRFWordReduction keyLen outLen valid H A))
    (hwithinUhf : ∀ n r A, TargetWithin n r A →
      UHFWithin n (mapUhf n r) (fun p => UHF.collisionPairReduction []
        (hashThenPRFWordIdealQueries outLen valid A (p.fst, [])))) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (hashThenPRFWordRealGame keyLen valid H F A n))
      (fun A n => (ProbComp.eval (hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst)
      TargetWithin
      (fun n r => ε_prf n (mapPrf n r) + ((q n r : ℝ≥0) ^ 2 / 2) * ε_uhf n (mapUhf n r)) := by
  intro n r A hw
  refine (advantage_hashThenPRFWord_le_add_collision valid H F hH hF A n (q n r)
    (hq n r A hw)).trans ?_
  refine add_le_add (hPRF n (mapPrf n r) _ (hwithinPrf n r A hw)) ?_
  exact mul_le_mul_of_nonneg_left (hUHF n (mapUhf n r) _ (hwithinUhf n r A hw)) (by positivity)

private def taggedValidHash {K D : Type} (valid : List Bool → Bool) (h : K → List Bool → D)
    (k : K) (m : List Bool) : D ⊕ List Bool :=
  if valid m then .inl (h k m) else .inr m

private theorem isUniversalHash_taggedValidHash {K D : Type} (μ : PMF K)
    (valid : List Bool → Bool) (h : K → List Bool → D) {ε : ℝ≥0∞}
    (hh : ∀ m₁ m₂, m₁ ≠ m₂ → valid m₁ = true → valid m₂ = true →
      μ.toOuterMeasure {k | h k m₁ = h k m₂} ≤ ε) :
    IsUniversalHash μ (taggedValidHash valid h) ε := by
  intro m₁ m₂ hne
  cases hv₁ : valid m₁ <;> cases hv₂ : valid m₂
  · simp [taggedValidHash, hv₁, hv₂, hne]
  · simp [taggedValidHash, hv₁, hv₂]
  · simp [taggedValidHash, hv₁, hv₂]
  · simpa [taggedValidHash, hv₁, hv₂] using hh m₁ m₂ hne hv₁ hv₂

/-- **Concrete Carter–Wegman composition** ([WegmanCarter1981]; [BonehShoup2023], Lemma 7.1 +
Theorem 7.7) for any `ε_uhf`-universal hash `H` on `valid n` words and any concrete PRF bound
`ε_prf`, yielding exact birthday loss `ε_prf + (q.choose 2) * ε_uhf` over arbitrary `{Within}`. -/
theorem hashThenPRFWord_carterWegman_indistinguishableWithin
    {keyLen inLen outLen : ℕ → ℕ}
    (valid : ℕ → List Bool → Bool) (H : ℕ → List Bool → List Bool → List Bool)
    (F : List Bool → List Bool → List Bool)
    (hH : ∀ n key msg, key.length = keyLen n → valid n msg = true →
      (H n key msg).length = inLen n)
    (hF : ∀ key query, query.length = inLen key.length → (F key query).length = outLen key.length)
    (ε_uhf : ℕ → ℝ≥0)
    (hUHF : ∀ n m₁ m₂, m₁ ≠ m₂ → valid n m₁ = true → valid n m₂ = true →
      (PMF.uniformOfFintype (BitString (keyLen n))).toOuterMeasure
        {k | hashThenPRFWordHash keyLen inLen H n n k m₁ =
          hashThenPRFWordHash keyLen inLen H n n k m₂} ≤ (ε_uhf n : ℝ≥0∞))
    {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame inLen F B n))
      (fun B n => ProbComp.eval (prfIdealGame inLen outLen B n))
      PRFWithin ε_prf)
    (mapPrf : ℕ → TargetResource → PRFResource)
    (q : ℕ → TargetResource → ℕ)
    (hq : ∀ n r A, TargetWithin n r A → (A n []).IsQueryBounded (q n r))
    (hwithinPrf : ∀ n r A, TargetWithin n r A →
      PRFWithin n (mapPrf n r) (hashThenPRFWordReduction keyLen outLen valid H A)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (hashThenPRFWordRealGame keyLen valid H F A n))
      (fun A n => (ProbComp.eval (hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst)
      TargetWithin
      (fun n r => ε_prf n (mapPrf n r) + ((q n r).choose 2 : ℝ≥0) * ε_uhf n) := by
  intro n r A hw
  have hcoll_le :
      Game.succProbability (UHF.multiQueryGame pure (fun k _ => valid k)
        (hashThenPRFWordHash keyLen inLen H)
        (fun p => hashThenPRFWordIdealQueries outLen valid A (p.fst, [])) n) ≤
      ((q n r).choose 2 : ℝ≥0) * ε_uhf n := by
    apply ENNReal.coe_le_coe.mp
    rw [ENNReal.coe_mul, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
      ENNReal.coe_natCast]
    let tagH := taggedValidHash (valid n) (hashThenPRFWordHash keyLen inLen H n n)
    have hmono :
        (UHF.multiQueryGame pure (fun k _ => valid k) (hashThenPRFWordHash keyLen inLen H)
          (fun p => hashThenPRFWordIdealQueries outLen valid A (p.fst, [])) n) true ≤
        ProbComp.eval (UHF.multiQueryExperiment tagH
          (hashThenPRFWordIdealQueries outLen valid A (n, []))) true := by
      dsimp only [UHF.multiQueryGame, UHF.multiQueryExperiment, Game.withSetup]
      simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
      refine Probability.PMF.bind_apply_mono_on_support _ true fun ms _ =>
        Probability.PMF.bind_apply_mono_on_support _ true fun k _ => ?_
      by_cases hwin : ∃ m ∈ ms, ∃ m' ∈ ms, m ≠ m' ∧ valid n m = true ∧ valid n m' = true ∧
          hashThenPRFWordHash keyLen inLen H n n k m =
            hashThenPRFWordHash keyLen inLen H n n k m'
      · obtain ⟨m, hm, m', hm', hne, hv, hv', heq⟩ := hwin
        have hex : ∃ m ∈ ms, ∃ m' ∈ ms, m ≠ m' ∧ tagH k m = tagH k m' :=
          ⟨m, hm, m', hm', hne, by simp [tagH, taggedValidHash, hv, hv', heq]⟩
        rw [show decide (∃ m ∈ ms, ∃ m' ∈ ms, m ≠ m' ∧ valid n m = true ∧ valid n m' = true ∧
            hashThenPRFWordHash keyLen inLen H n n k m =
              hashThenPRFWordHash keyLen inLen H n n k m') = true from
            decide_eq_true ⟨m, hm, m', hm', hne, hv, hv', heq⟩,
          show decide (∃ m ∈ ms, ∃ m' ∈ ms, m ≠ m' ∧ tagH k m = tagH k m') = true from
            decide_eq_true hex]
      · simp [hwin]
    exact hmono.trans (UHF.eval_multiQueryExperiment_le
      (isUniversalHash_taggedValidHash (PMF.uniformOfFintype (BitString (keyLen n)))
        (valid n) (hashThenPRFWordHash keyLen inLen H n n) (hUHF n))
      (fun ms hms => length_le_of_mem_support_hashThenPRFWordIdealQueries (hq n r A hw) hms))
  refine (advantage_hashThenPRFWord_le_add_multiQuery valid H F hH hF A n).trans ?_
  exact add_le_add (hPRF n (mapPrf n r) _ (hwithinPrf n r A hw)) hcoll_le

/-- **Concrete UHF + fixed-length prefix-free PRF composition**: replaces
`prfRealGame`/`prfIdealGame` with domain-restricted `prfRealGameOn (fun m q => q.length == inLen m)`
/ `prfIdealGameOn`, whose prefix-free restriction holds automatically on fixed-length inputs
(`isPrefixFreeOn_of_fixedLength`). -/
theorem hashThenPRFWord_indistinguishableWithin_of_prefixFreePRF
    {keyLen inLen outLen : ℕ → ℕ}
    (valid : ℕ → List Bool → Bool) (H : ℕ → List Bool → List Bool → List Bool)
    (F : List Bool → List Bool → List Bool)
    (hH : ∀ n key msg, key.length = keyLen n → valid n msg = true →
      (H n key msg).length = inLen n)
    (hF : ∀ key query, query.length = inLen key.length → (F key query).length = outLen key.length)
    (ε_uhf : ℕ → ℝ≥0)
    (hUHF : ∀ n m₁ m₂, m₁ ≠ m₂ → valid n m₁ = true → valid n m₂ = true →
      (PMF.uniformOfFintype (BitString (keyLen n))).toOuterMeasure
        {k | hashThenPRFWordHash keyLen inLen H n n k m₁ =
          hashThenPRFWordHash keyLen inLen H n n k m₂} ≤ (ε_uhf n : ℝ≥0∞))
    {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn (fun m w => w.length == inLen m) F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn (fun m w => w.length == inLen m) outLen B n))
      PRFWithin ε_prf)
    (mapPrf : ℕ → TargetResource → PRFResource)
    (q : ℕ → TargetResource → ℕ)
    (hq : ∀ n r A, TargetWithin n r A → (A n []).IsQueryBounded (q n r))
    (hwithinPrf : ∀ n r A, TargetWithin n r A →
      PRFWithin n (mapPrf n r) (hashThenPRFWordReduction keyLen outLen valid H A)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (hashThenPRFWordRealGame keyLen valid H F A n))
      (fun A n => (ProbComp.eval (hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst)
      TargetWithin
      (fun n r => ε_prf n (mapPrf n r) + ((q n r).choose 2 : ℝ≥0) * ε_uhf n) := by
  have hfixed : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame inLen F B n))
      (fun B n => ProbComp.eval (prfIdealGame inLen outLen B n))
      PRFWithin ε_prf := by
    intro n r B hw
    dsimp only
    rw [← eval_prfRealGameOn_length_eq, ← eval_prfIdealGameOn_length_eq]
    exact hPRF n r B hw
  exact hashThenPRFWord_carterWegman_indistinguishableWithin valid H F hH hF ε_uhf hUHF
    hfixed mapPrf q hq hwithinPrf

/-- Concrete-to-asymptotic recovery of `hashThenPRFWord` indistinguishability from concrete
Carter–Wegman schedules (`ε_prf` and `(q.choose 2) * ε_uhf` negligible). -/
theorem hashThenPRFWord_of_carterWegman_within
    {keyLen inLen outLen : ℕ → ℕ}
    {valid : ℕ → List Bool → Bool} {H : ℕ → List Bool → List Bool → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hH : ∀ n key msg, key.length = keyLen n → valid n msg = true →
      (H n key msg).length = inLen n)
    (hF : ∀ key query, query.length = inLen key.length → (F key query).length = outLen key.length)
    (ε_uhf : ℕ → ℝ≥0)
    (hUHF : ∀ n m₁ m₂, m₁ ≠ m₂ → valid n m₁ = true → valid n m₂ = true →
      (PMF.uniformOfFintype (BitString (keyLen n))).toOuterMeasure
        {k | hashThenPRFWordHash keyLen inLen H n n k m₁ =
          hashThenPRFWordHash keyLen inLen H n n k m₂} ≤ (ε_uhf n : ℝ≥0∞))
    {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (PolyTarget : (ℕ → TargetResource) → Prop)
    (hPRF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame inLen F B n))
      (fun B n => ProbComp.eval (prfIdealGame inLen outLen B n))
      PRFWithin ε_prf)
    (mapPrf : ℕ → TargetResource → PRFResource)
    (q : ℕ → TargetResource → ℕ)
    (hq : ∀ n r A, TargetWithin n r A → (A n []).IsQueryBounded (q n r))
    (hwithinPrf : ∀ n r A, TargetWithin n r A →
      PRFWithin n (mapPrf n r) (hashThenPRFWordReduction keyLen outLen valid H A))
    (hsched : ∀ A : OracleDistinguisher, IsOraclePPT encBool A →
      ∃ r : ℕ → TargetResource, PolyTarget r ∧ ∀ n, TargetWithin n (r n) A)
    (hneg : ∀ r : ℕ → TargetResource, PolyTarget r →
      Negligible fun n => ε_prf n (mapPrf n (r n)) + ((q n (r n)).choose 2 : ℝ≥0) * ε_uhf n) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (hashThenPRFWordRealGame keyLen valid H F A n))
      (fun A n => (ProbComp.eval (hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst)
      (IsOraclePPT encBool) :=
  (hashThenPRFWord_carterWegman_indistinguishableWithin valid H F hH hF ε_uhf hUHF hPRF
    mapPrf q hq hwithinPrf).indistinguishable PolyTarget hsched hneg

end PRF

namespace UHF

/-! ### Exact `= 1` collision and dropped-prefix-freeness sharpness attacks -/

/-- Constant hash family outputting `inLen n` zero bits on every message (`ε_UHF = 1`). -/
def constHashFamily (inLen : ℕ → ℕ) : ℕ → List Bool → List Bool → List Bool :=
  fun n _ _ => List.replicate (inLen n) false

/-- Deterministic collision guess submitting `(m₀, m₁)`. -/
def constCollisionPair (m₀ m₁ : List Bool) : ℕ × ℕ → ProbComp (CollisionGuess (List Bool)) :=
  fun _ => pure ⟨m₀, m₁⟩

/-- Deterministic multi-query batch submitting `[m₀, m₁]`. -/
def constCollisionBatch (m₀ m₁ : List Bool) : ℕ × ℕ → ProbComp (List (List Bool)) :=
  fun _ => pure [m₀, m₁]

/-- **Exact `= 1` collision attack on a constant hash (`ε_UHF = 1`)** in `UHF.collisionGame`:
any two distinct valid messages `(m₀, m₁)` win with probability `1`. -/
theorem succProbability_collisionGame_constHash_eq_one
    (setup : ℕ → ProbComp ℕ) (valid : ℕ → ℕ → List Bool → Bool) (inLen : ℕ → ℕ)
    {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁) (n : ℕ)
    (hv₀ : ∀ d ∈ (ProbComp.eval (setup n)).support, valid n d m₀ = true)
    (hv₁ : ∀ d ∈ (ProbComp.eval (setup n)).support, valid n d m₁ = true) :
    Game.succProbability (collisionGame setup valid
      (fun _ d (_ : BitString d) msg => BitString.ofList (inLen d) (constHashFamily inLen d [] msg))
      (constCollisionPair m₀ m₁) n) = 1 := by
  have hgame : collisionGame setup valid
      (fun _ d (_ : BitString d) msg => BitString.ofList (inLen d) (constHashFamily inLen d [] msg))
      (constCollisionPair m₀ m₁) n = PMF.pure true := by
    simp only [collisionGame, Game.withSetup, constCollisionPair, constHashFamily,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun d hd => ?_).trans
      (PMF.bind_const _ _)
    simp only [hne, ne_eq, not_false_eq_true, hv₀ d hd, hv₁ d hd, and_self, decide_true]
    exact PMF.bind_const _ (PMF.pure true)
  rw [hgame]
  simp [Game.succProbability]

/-- **Exact `= 1` multi-query collision attack on a constant hash (`ε_UHF = 1`)**. -/
theorem succProbability_multiQueryGame_constHash_eq_one
    (setup : ℕ → ProbComp ℕ) (valid : ℕ → ℕ → List Bool → Bool) (inLen : ℕ → ℕ)
    {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁) (n : ℕ)
    (hv₀ : ∀ d ∈ (ProbComp.eval (setup n)).support, valid n d m₀ = true)
    (hv₁ : ∀ d ∈ (ProbComp.eval (setup n)).support, valid n d m₁ = true) :
    Game.succProbability (multiQueryGame setup valid
      (fun _ d (_ : BitString d) msg => BitString.ofList (inLen d) (constHashFamily inLen d [] msg))
      (constCollisionBatch m₀ m₁) n) = 1 := by
  have hgame : multiQueryGame setup valid
      (fun _ d (_ : BitString d) msg => BitString.ofList (inLen d) (constHashFamily inLen d [] msg))
      (constCollisionBatch m₀ m₁) n = PMF.pure true := by
    simp only [multiQueryGame, Game.withSetup, constCollisionBatch, constHashFamily,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun d hd => ?_).trans
      (PMF.bind_const _ _)
    have hex : ∃ a ∈ [m₀, m₁], ∃ b ∈ [m₀, m₁],
        a ≠ b ∧ valid n d a = true ∧ valid n d b = true :=
      ⟨m₀, by simp, m₁, by simp, hne, hv₀ d hd, hv₁ d hd⟩
    simp only [hex, and_true, decide_true]
    exact PMF.bind_const _ (PMF.pure true)
  rw [hgame]
  simp [Game.succProbability]

/-- Concrete refutation over arbitrary `{Within}` against constant-hash collisions (`ε < 1`). -/
theorem not_constHash_collision_succWithin
    {setup : ℕ → ProbComp ℕ} {valid : ℕ → ℕ → List Bool → Bool} {inLen : ℕ → ℕ}
    {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁) {Resource : Type*}
    {Within : ℕ → Resource → (ℕ × ℕ → ProbComp (CollisionGuess (List Bool))) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hv₀ : ∀ d ∈ (ProbComp.eval (setup n)).support, valid n d m₀ = true)
    (hv₁ : ∀ d ∈ (ProbComp.eval (setup n)).support, valid n d m₁ = true)
    (hw : Within n r (constCollisionPair m₀ m₁)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (collisionGame setup valid (fun _ d (_ : BitString d) msg =>
      BitString.ofList (inLen d) (constHashFamily inLen d [] msg))) Within ε := by
  intro h
  exact absurd ((succProbability_collisionGame_constHash_eq_one setup valid inLen hne n
    hv₀ hv₁).symm.trans_le (h n r _ hw)) (not_le_of_gt hε)

/-- `2`-query distinguisher querying distinct `m₀, m₁` and checking whether the two oracle replies
are equal (`y₀ == y₁`). -/
def twoQueryEqualityDistinguisher (m₀ m₁ : List Bool) : OracleDistinguisher := fun _ _ => do
  let y₀ ← ProbOracleComp.query ((), m₀)
  let y₁ ← ProbOracleComp.query ((), m₁)
  return decide (y₀ = y₁)

/-- `twoQueryEqualityDistinguisher` makes at most `2` queries. -/
theorem isQueryBounded_twoQueryEqualityDistinguisher (m₀ m₁ : List Bool) (n : ℕ) :
    (twoQueryEqualityDistinguisher m₀ m₁ n []).IsQueryBounded 2 :=
  ((ProbOracleComp.IsQueryBounded.query ((), m₀)).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query ((), m₁)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem uniformList_pair_eq_apply_true (k : ℕ) :
    ((BitString.uniformList k).bind fun a =>
      (BitString.uniformList k).map fun b => decide (a = b)) true =
      ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  rw [BitString.uniformList]
  have h1 :
      ((PMF.uniformOfFintype (BitString k)).map List.ofFn).bind (fun a =>
        ((PMF.uniformOfFintype (BitString k)).map List.ofFn).map fun b => decide (a = b)) =
      (PMF.uniformOfFintype (BitString k)).bind fun a =>
        (PMF.uniformOfFintype (BitString k)).bind fun b => PMF.pure (decide (a = b)) := by
    rw [PMF.bind_map]
    refine congrArg ((PMF.uniformOfFintype (BitString k)).bind ·) (funext fun a => ?_)
    dsimp only [Function.comp_def]
    rw [PMF.map_comp]
    simp only [Function.comp_def, List.ofFn_injective.eq_iff]
    rfl
  rw [h1, PMF.bind_apply]
  simp only [PMF.bind_pure_decide_eq_apply_true]
  have hcard : (Fintype.card (BitString k) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ k := by simp [BitString]
  have hx : ∀ x : BitString k,
      (PMF.uniformOfFintype (BitString k)) x = ((2 : ℝ≥0∞) ^ k)⁻¹ := fun x => by
    rw [PMF.uniformOfFintype_apply, hcard]
  calc
    ∑' a : BitString k,
        (PMF.uniformOfFintype (BitString k)) a * (PMF.uniformOfFintype (BitString k)) a
      = ∑' a : BitString k, ((2 : ℝ≥0∞) ^ k)⁻¹ * (PMF.uniformOfFintype (BitString k)) a := by
          refine tsum_congr fun a => ?_
          rw [hx a]
    _ = ((2 : ℝ≥0∞) ^ k)⁻¹ * ∑' a : BitString k, (PMF.uniformOfFintype (BitString k)) a :=
          ENNReal.tsum_mul_left
    _ = ((2 : ℝ≥0∞) ^ k)⁻¹ := by rw [PMF.tsum_coe, mul_one]

/-- **Two-query Carter–Wegman break when the hash is constant (`ε_UHF = 1`)**:
`hashThenPRFWordRealGame` answers both `m₀` and `m₁` identically (probability `1`), while
`hashThenPRFWordIdealRun` answers independently, giving exact advantage `1 - (2 ^ outLen n)⁻¹`. -/
theorem advantage_hashThenPRFWord_constHash_eq (keyLen inLen outLen : ℕ → ℕ)
    (valid : ℕ → List Bool → Bool) (F : List Bool → List Bool → List Bool)
    {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁) (n : ℕ)
    (hv₀ : valid n m₀ = true) (hv₁ : valid n m₁ = true) :
    Game.advantage
      (ProbComp.eval (PRF.hashThenPRFWordRealGame keyLen valid (constHashFamily inLen) F
        (twoQueryEqualityDistinguisher m₀ m₁) n))
      ((ProbComp.eval (PRF.hashThenPRFWordIdealRun outLen valid
        (twoQueryEqualityDistinguisher m₀ m₁) (n, []))).map Prod.fst) =
      1 - ((2 : ℝ≥0) ^ outLen n)⁻¹ := by
  have hreal : ProbComp.eval (PRF.hashThenPRFWordRealGame keyLen valid (constHashFamily inLen) F
      (twoQueryEqualityDistinguisher m₀ m₁) n) = PMF.pure true := by
    simp only [PRF.hashThenPRFWordRealGame, PRF.hashThenPRF, constHashFamily,
      twoQueryEqualityDistinguisher, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
      hv₀, hv₁, ↓reduceIte, decide_true, PMF.pure_bind, PMF.bind_const]
  have hfresh : ∀ (w : List Bool) (cache : List (List Bool × List Bool)),
      valid n w = true → cache.lookup w = none →
      ProbComp.eval (cachedRandomFunctionOracle (valid n) (outLen n) w cache) =
        (BitString.uniformList (outLen n)).map fun v => (v, (w, v) :: cache) :=
    fun w cache hw hl => by
      simp [cachedRandomFunctionOracle, cachedSamplerOracle, hw,
        memoize_of_none _ w cache hl, BitString.eval_sampleList]
  have hstep₀ := hfresh m₀ [] hv₀ rfl
  have hstep₁ : ∀ reply,
      ProbComp.eval (cachedRandomFunctionOracle (valid n) (outLen n) m₁ [(m₀, reply)]) =
        (BitString.uniformList (outLen n)).map fun v => (v, (m₁, v) :: [(m₀, reply)]) :=
    fun reply => hfresh m₁ [(m₀, reply)] hv₁
      (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne.symm])
  have hideal : ((ProbComp.eval (PRF.hashThenPRFWordIdealRun outLen valid
      (twoQueryEqualityDistinguisher m₀ m₁) (n, []))).map Prod.fst) =
      (BitString.uniformList (outLen n)).bind fun a =>
        (BitString.uniformList (outLen n)).map fun b => decide (a = b) := by
    rw [PRF.hashThenPRFWordIdealRun, ProbOracleComp.eval_runState]
    simp only [twoQueryEqualityDistinguisher, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, hstep₀, hstep₁, PMF.bind_map,
      PMF.map_bind, PMF.pure_map, Function.comp_def]
    rfl
  have hprob := uniformList_pair_eq_apply_true (outLen n)
  rw [hreal, hideal, ← NNReal.coe_inj, Game.coe_advantage_pure_true_left,
    hprob, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    NNReal.coe_sub (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))), NNReal.coe_one,
    NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]

/-- Concrete refutation over arbitrary `{Within}` against constant-hash Carter–Wegman
(`ε < 1 - (2 ^ outLen n)⁻¹`). -/
theorem not_hashThenPRFWord_constHash_indistinguishableWithin
    (keyLen inLen outLen : ℕ → ℕ) (valid : ℕ → List Bool → Bool)
    (F : List Bool → List Bool → List Bool) {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁)
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hv₀ : valid n m₀ = true) (hv₁ : valid n m₁ = true)
    (hw : Within n r (twoQueryEqualityDistinguisher m₀ m₁))
    (hε : ε n r < 1 - ((2 : ℝ≥0) ^ outLen n)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (PRF.hashThenPRFWordRealGame keyLen valid (constHashFamily inLen)
        F A m))
      (fun A m => (ProbComp.eval (PRF.hashThenPRFWordIdealRun outLen valid A (m, []))).map Prod.fst)
      Within ε := by
  intro h
  have hle := h n r _ hw
  rw [advantage_hashThenPRFWord_constHash_eq keyLen inLen outLen valid F hne n hv₀ hv₁] at hle
  exact not_lt_of_ge hle hε

/-- Prefix-truncating hash dropping prefix-freeness: takes only the first `width n` bits of any
input message. -/
def prefixTruncHash (width : ℕ → ℕ) : ℕ → List Bool → List Bool → List Bool :=
  fun n _ msg => msg.take (width n)

/-- **Exact `= 1` collision attack when prefix-freeness is dropped** on `prefixTruncHash`: any
proper-prefix pair `(m₀, m₀ ++ t)` (`t ≠ []`, `width d ≤ m₀.length`) collides identically with
probability `1`. -/
theorem succProbability_collisionGame_prefixTrunc_eq_one
    (setup : ℕ → ProbComp ℕ) (valid : ℕ → ℕ → List Bool → Bool) (width : ℕ → ℕ)
    {m₀ t : List Bool} (ht : t ≠ []) (n : ℕ)
    (hwm : ∀ d ∈ (ProbComp.eval (setup n)).support, width d ≤ m₀.length)
    (hv₀ : ∀ d ∈ (ProbComp.eval (setup n)).support, valid n d m₀ = true)
    (hv₁ : ∀ d ∈ (ProbComp.eval (setup n)).support, valid n d (m₀ ++ t) = true) :
    Game.succProbability (collisionGame setup valid
      (fun _ d (_ : BitString d) msg => BitString.ofList (width d) (prefixTruncHash width d [] msg))
      (constCollisionPair m₀ (m₀ ++ t)) n) = 1 := by
  have hne : m₀ ≠ m₀ ++ t := fun h => ht (by simpa using congrArg List.length h)
  have hgame : collisionGame setup valid
      (fun _ d (_ : BitString d) msg => BitString.ofList (width d) (prefixTruncHash width d [] msg))
      (constCollisionPair m₀ (m₀ ++ t)) n = PMF.pure true := by
    simp only [collisionGame, Game.withSetup, constCollisionPair, prefixTruncHash,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun d hd => ?_).trans
      (PMF.bind_const _ _)
    have htake : (m₀ ++ t).take (width d) = m₀.take (width d) :=
      List.take_append_of_le_length (hwm d hd)
    simp only [hne, ne_eq, not_false_eq_true, hv₀ d hd, hv₁ d hd, htake, and_self, decide_true]
    exact PMF.bind_const _ (PMF.pure true)
  rw [hgame]
  simp [Game.succProbability]

/-- Concrete refutation over arbitrary `{Within}` against prefix-truncation collisions
(`ε < 1`). -/
theorem not_prefixTrunc_collision_succWithin
    {setup : ℕ → ProbComp ℕ} {valid : ℕ → ℕ → List Bool → Bool} {width : ℕ → ℕ}
    {m₀ t : List Bool} (ht : t ≠ []) {Resource : Type*}
    {Within : ℕ → Resource → (ℕ × ℕ → ProbComp (CollisionGuess (List Bool))) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hwm : ∀ d ∈ (ProbComp.eval (setup n)).support, width d ≤ m₀.length)
    (hv₀ : ∀ d ∈ (ProbComp.eval (setup n)).support, valid n d m₀ = true)
    (hv₁ : ∀ d ∈ (ProbComp.eval (setup n)).support, valid n d (m₀ ++ t) = true)
    (hw : Within n r (constCollisionPair m₀ (m₀ ++ t))) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (collisionGame setup valid (fun _ d (_ : BitString d) msg =>
      BitString.ofList (width d) (prefixTruncHash width d [] msg))) Within ε := by
  intro h
  exact absurd ((succProbability_collisionGame_prefixTrunc_eq_one setup valid width ht n hwm
    hv₀ hv₁).symm.trans_le (h n r _ hw)) (not_le_of_gt hε)

/-- Prefix-ignoring PRF family evaluating a base family on the first `width key.length` bits:
indistinguishable on prefix-free width-`width` domains, yet insecure once prefix-freeness is
dropped. -/
def prefixIgnoringFamily (width : ℕ → ℕ) (base : List Bool → List Bool → List Bool) :
    List Bool → List Bool → List Bool :=
  fun key msg => base key (msg.take (width key.length))

/-- The two queries `[m₀, m₀ ++ t]` (`t ≠ []`) violate `WordPrefixFree`. -/
theorem prefixPair_not_wordPrefixFree (valid : List Bool → Bool) {m₀ t : List Bool}
    (ht : t ≠ []) (hv₀ : valid m₀ = true) (hv₁ : valid (m₀ ++ t) = true) :
    ¬ WordPrefixFree valid [m₀, m₀ ++ t] := by
  intro hpf
  have hne : m₀ ≠ m₀ ++ t := fun h => ht (by simpa using congrArg List.length h)
  exact hpf m₀ (by simp) hv₀ (m₀ ++ t) (by simp) hv₁ hne (List.prefix_append m₀ t)

/-- **Two-query break when prefix-freeness is dropped** against `prefixIgnoringFamily` on
`prfRealGameOn` vs `prfIdealGameOn`: querying `m₀` (length `≥ width n`) and `m₀ ++ t` (`t ≠ []`)
achieves exact advantage `1 - (2 ^ outLen n)⁻¹`. -/
theorem advantage_prfOn_prefixIgnoring_eq (width outLen : ℕ → ℕ)
    (valid : ℕ → List Bool → Bool) (base : List Bool → List Bool → List Bool)
    {m₀ t : List Bool} (ht : t ≠ []) (n : ℕ) (hwm : width n ≤ m₀.length)
    (hv₀ : valid n m₀ = true) (hv₁ : valid n (m₀ ++ t) = true) :
    Game.advantage
      (ProbComp.eval (prfRealGameOn valid (prefixIgnoringFamily width base)
        (twoQueryEqualityDistinguisher m₀ (m₀ ++ t)) n))
      (ProbComp.eval (prfIdealGameOn valid outLen
        (twoQueryEqualityDistinguisher m₀ (m₀ ++ t)) n)) =
      1 - ((2 : ℝ≥0) ^ outLen n)⁻¹ := by
  have hne : m₀ ≠ m₀ ++ t := fun h => ht (by simpa using congrArg List.length h)
  have htake : (m₀ ++ t).take (width n) = m₀.take (width n) :=
    List.take_append_of_le_length hwm
  have hreal : ProbComp.eval (prfRealGameOn valid (prefixIgnoringFamily width base)
      (twoQueryEqualityDistinguisher m₀ (m₀ ++ t)) n) = PMF.pure true := by
    simp only [prfRealGameOn, prfOracleOn, prefixIgnoringFamily, twoQueryEqualityDistinguisher,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, hv₀, hv₁, ↓reduceIte, PMF.pure_bind]
    refine (PMF.bind_congr_on_support (BitString.uniformList n) _ (fun _ => PMF.pure true)
      fun key hkey => ?_).trans (PMF.bind_const _ _)
    have hklen : key.length = n := BitString.length_of_mem_support_uniformList hkey
    simp only [hklen, htake, decide_true]
  have hfresh : ∀ (w : List Bool) (cache : List (List Bool × List Bool)),
      valid n w = true → cache.lookup w = none →
      ProbComp.eval (cachedRandomFunctionOracle (valid n) (outLen n) w cache) =
        (BitString.uniformList (outLen n)).map fun v => (v, (w, v) :: cache) :=
    fun w cache hw hl => by
      simp [cachedRandomFunctionOracle, cachedSamplerOracle, hw,
        memoize_of_none _ w cache hl, BitString.eval_sampleList]
  have hstep₀ := hfresh m₀ [] hv₀ rfl
  have hstep₁ : ∀ reply,
      ProbComp.eval (cachedRandomFunctionOracle (valid n) (outLen n) (m₀ ++ t) [(m₀, reply)]) =
        (BitString.uniformList (outLen n)).map fun v => (v, (m₀ ++ t, v) :: [(m₀, reply)]) :=
    fun reply => hfresh (m₀ ++ t) [(m₀, reply)] hv₁
      (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne.symm])
  have hideal : ProbComp.eval (prfIdealGameOn valid outLen
      (twoQueryEqualityDistinguisher m₀ (m₀ ++ t)) n) =
      (BitString.uniformList (outLen n)).bind fun a =>
        (BitString.uniformList (outLen n)).map fun b => decide (a = b) := by
    simp only [prfIdealGameOn, twoQueryEqualityDistinguisher, ProbComp.eval_map,
      ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, hstep₀, hstep₁, PMF.bind_map,
      PMF.map_bind, PMF.pure_map, Function.comp_def]
    rfl
  have hprob := uniformList_pair_eq_apply_true (outLen n)
  rw [hreal, hideal, ← NNReal.coe_inj, Game.coe_advantage_pure_true_left,
    hprob, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    NNReal.coe_sub (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))), NNReal.coe_one,
    NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]

/-- Concrete refutation over arbitrary `{Within}` against `prefixIgnoringFamily` when
prefix-freeness is dropped (`ε < 1 - (2 ^ outLen n)⁻¹`). -/
theorem not_prefixIgnoring_prf_indistinguishableWithin
    (width outLen : ℕ → ℕ) (valid : ℕ → List Bool → Bool)
    (base : List Bool → List Bool → List Bool) {m₀ t : List Bool} (ht : t ≠ [])
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (hwm : width n ≤ m₀.length)
    (hv₀ : valid n m₀ = true) (hv₁ : valid n (m₀ ++ t) = true)
    (hw : Within n r (twoQueryEqualityDistinguisher m₀ (m₀ ++ t)))
    (hε : ε n r < 1 - ((2 : ℝ≥0) ^ outLen n)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (prfRealGameOn valid (prefixIgnoringFamily width base) B m))
      (fun B m => ProbComp.eval (prfIdealGameOn valid outLen B m)) Within ε := by
  intro h
  have hle := h n r _ hw
  rw [advantage_prfOn_prefixIgnoring_eq width outLen valid base ht n hwm hv₀ hv₁] at hle
  exact not_lt_of_ge hle hε

end UHF

end Cslib.Crypto
