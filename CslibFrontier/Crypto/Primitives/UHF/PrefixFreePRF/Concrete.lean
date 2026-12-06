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
# Concrete security and sharpness for prefix-free PRFs and universal-hash PRFs

Conditional finite-resource reduction steps (`Game.SuccWithin`, `Game.IndistinguishableWithin`),
concrete-to-asymptotic PRF domain recovery, and sharpness attacks for:
1. Extending a prefix-free PRF into a single-pair or multi-query computational UHF
   (`CslibFrontier/Crypto/Primitives/UHF/PrefixFreePRF.lean`, [BonehShoup2023], Theorems 7.3–7.4).
2. Composing a universal hash function (statistical `ε_uhf`-universal via union bound or
   computational UHF) with a fixed-input PRF
   (`CslibFrontier/Crypto/Computational/PseudorandomFunction/HashThenPRF.lean`, [BonehShoup2023],
   §7.3, Theorem 7.7).

The five `…_of_reduction_within` theorems below are conditional algebraic reduction steps—not
the cited endpoints—taking an explicit reduction-admissibility hypothesis (`hwithin`, `hwithinPrf`,
`hwithinUhf`), with no encoded TM/Word-RAM running-time or `#5285` description-size certificate
(`#4088`, `#5285`, `#5293`). Instantiating `Within` with unbounded-description computational
classes (such as `IsOraclePPT`, `Game.WithinOracleTime`, or `Game.WithinTimeAndQueries`)
collapses computational security under pointwise `Game.IndistinguishableWithin`/`Game.SuccWithin`.
The `not_*` refutations are likewise conditional on witness admission `hw : Within n r …` and `hε`.

## Main definitions

* `Cslib.Crypto.UHF.constHashFamily`, `Cslib.Crypto.UHF.constCollisionPair`,
  `Cslib.Crypto.UHF.prefixTruncHash`: concrete collision hash families and pair witness.
* `Cslib.Crypto.PRF.twoQueryEqualityDistinguisher`, `Cslib.Crypto.PRF.prefixIgnoringFamily`:
  `2`-query equality distinguisher and prefix-truncating PRF family.

## Main results

* `Cslib.Crypto.UHF.collisionGame_prefixFreePRF_succWithin_of_reduction_within`,
  `Cslib.Crypto.UHF.multiQueryGame_prefixFreePRF_succWithin_of_reduction_within`: conditional
  algebraic reduction steps transferring `PrefixFreePRF` bounds to `Game.SuccWithin`.
* `Cslib.Crypto.UHF.prefixFreePseudorandomFunctionOn_of_indistinguishableWithin`: concrete-to-
  asymptotic `PrefixFreePseudorandomFunctionOn` recovery along negligible schedules.
* `Cslib.Crypto.PRF.hashThenPRFWord_multiQuery_indistinguishableWithin_of_reduction_within`,
  `Cslib.Crypto.PRF.hashThenPRFWord_collision_indistinguishableWithin_of_reduction_within`,
  `Cslib.Crypto.PRF.hashThenPRFWord_universalHash_indistinguishableWithin_of_reduction_within`:
  conditional algebraic reduction steps for computational and statistical `HashThenPRF` word
  composition.
* `Cslib.Crypto.UHF.succProbability_collisionGame_constCollisionPair_eq_one`,
  `Cslib.Crypto.UHF.succProbability_multiQueryGame_constCollisionPair_eq_one`,
  `Cslib.Crypto.UHF.succProbability_collisionGame_prefixTruncHash_eq_one`,
  `Cslib.Crypto.UHF.not_collision_succWithin_of_constCollisionPair`,
  `Cslib.Crypto.PRF.advantage_hashThenPRFWord_constHash_eq`,
  `Cslib.Crypto.PRF.not_hashThenPRFWord_constHash_indistinguishableWithin`,
  `Cslib.Crypto.UHF.prefixPair_not_wordPrefixFree`,
  `Cslib.Crypto.PRF.advantage_prfOn_prefixIgnoring_eq`,
  `Cslib.Crypto.PRF.not_prefixIgnoring_prf_indistinguishableWithin`: exact `= 1` collision and
  `1 - (2 ^ outLen n)⁻¹` distinguishing attacks (conditional on witness admission `hw` and `hε`
  for the `not_*` refutations).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Definitions 4.2, 4.4, 4.5, 7.2–7.4, Theorems 7.3 (pp. 258–259), 7.4 (pp. 259–260), and
  Theorem 7.7 (§7.3, pp. 262–265).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

namespace UHF

/-! ### Conditional prefix-free PRF → UHF reduction steps over arbitrary `{Within}` -/

/-- Conditional algebraic reduction step—not the cited endpoint—with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`): wraps
`succProbability_collisionGame_le_prefixFreeCollisionReduction` (a step toward [BonehShoup2023],
v0.6, Theorem 7.3, (7.6), pp. 258–259) given reduction admissibility `hwithin`. Instantiating
`PRFWithin` or `TargetWithin` with unbounded-description computational classes (`IsOraclePPT`,
`Game.WithinOracleTime`, `Game.WithinTimeAndQueries`) collapses computational security under
pointwise `IndistinguishableWithin`/`SuccWithin`. -/
theorem collisionGame_prefixFreePRF_succWithin_of_reduction_within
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

/-- Conditional algebraic reduction step—not the cited endpoint—with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`): wraps
`succProbability_multiQueryGame_le_prefixFreeBatchReduction` (a step toward [BonehShoup2023], v0.6,
Theorem 7.4, (7.9), pp. 259–260) given reduction admissibility `hwithin`. Instantiating
`PRFWithin` or `TargetWithin` with unbounded-description computational classes (`IsOraclePPT`,
`Game.WithinOracleTime`, `Game.WithinTimeAndQueries`) collapses computational security under
pointwise `IndistinguishableWithin`/`SuccWithin`. -/
theorem multiQueryGame_prefixFreePRF_succWithin_of_reduction_within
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

/-! ### Concrete-to-asymptotic domain-restricted PRF recovery -/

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

end UHF

namespace PRF

/-! ### Conditional Hash-then-PRF word reduction steps over arbitrary `{Within}` -/

/-- Conditional algebraic reduction step—not the cited endpoint—with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`): wraps
`advantage_hashThenPRFWord_le_add_multiQuery` (a step toward [BonehShoup2023], v0.6, §7.3,
Theorem 7.7, (7.20), pp. 262–265) given `hwithinPrf` and `hwithinUhf`. Instantiating `Within`
predicates with unbounded-description computational classes (`IsOraclePPT`,
`Game.WithinOracleTime`, `Game.WithinTimeAndQueries`) collapses computational security under
pointwise `IndistinguishableWithin`/`SuccWithin`. -/
theorem hashThenPRFWord_multiQuery_indistinguishableWithin_of_reduction_within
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

/-- Conditional algebraic reduction step—not the cited endpoint—with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`): wraps
`advantage_hashThenPRFWord_le_add_collision` (a step toward [BonehShoup2023], v0.6, §7.3,
Theorem 7.7, (7.19), pp. 262–265) given `hwithinPrf` and `hwithinUhf`. Instantiating `Within`
predicates with unbounded-description computational classes (`IsOraclePPT`,
`Game.WithinOracleTime`, `Game.WithinTimeAndQueries`) collapses computational security under
pointwise `IndistinguishableWithin`/`SuccWithin`. -/
theorem hashThenPRFWord_collision_indistinguishableWithin_of_reduction_within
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

/-- Conditional algebraic reduction step—not the cited endpoint—with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`): combines
`advantage_hashThenPRFWord_le_add_multiQuery` (a step toward [BonehShoup2023], v0.6, §7.3,
Theorem 7.7, pp. 262–265) with the statistical pairwise `ε_uhf`-universal union bound
`UHF.succProbability_multiQueryGame_le_of_isUniversalHash` (`eval_multiQueryExperiment_le`,
[BonehShoup2023] Definition 7.2, `#5790` — distinct from Lemma 7.1's computational reduction),
given reduction admissibility `hwithinPrf`. Instantiating `Within` predicates with
unbounded-description computational classes (`IsOraclePPT`, `Game.WithinOracleTime`,
`Game.WithinTimeAndQueries`) collapses computational security under pointwise
`IndistinguishableWithin`. -/
theorem hashThenPRFWord_universalHash_indistinguishableWithin_of_reduction_within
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
  have hcoll := UHF.succProbability_multiQueryGame_le_of_isUniversalHash
    pure (fun k _ => valid k) (hashThenPRFWordHash keyLen inLen H)
    (fun p => hashThenPRFWordIdealQueries outLen valid A (p.fst, [])) n
    (fun d hd => by
      have : d = n := by simpa using hd
      subst d
      exact hUHF n)
    (fun _ _ ms hms => length_le_of_mem_support_hashThenPRFWordIdealQueries (hq n r A hw) hms)
  refine (advantage_hashThenPRFWord_le_add_multiQuery valid H F hH hF A n).trans ?_
  exact add_le_add (hPRF n (mapPrf n r) _ (hwithinPrf n r A hw)) hcoll

end PRF

namespace UHF

/-! ### Exact `= 1` collision and prefix-truncation sharpness attacks -/

/-- Constant hash family outputting `inLen n` zero bits on every message (`ε_UHF = 1`). -/
@[expose] def constHashFamily (inLen : ℕ → ℕ) : ℕ → List Bool → List Bool → List Bool :=
  fun n _ _ => List.replicate (inLen n) false

/-- Deterministic collision guess submitting `(m₀, m₁)` independently of setup `d`. -/
@[expose] def constCollisionPair {D M : Type} (m₀ m₁ : M) :
    ℕ × D → ProbComp (CollisionGuess M) :=
  fun _ => pure ⟨m₀, m₁⟩

/-- **Exact `= 1` collision attack on any colliding pair `(m₀, m₁)`** in `UHF.collisionGame`:
for any setup-indexed hash `H` where distinct valid `(m₀, m₁)` collide for every key in the
support of `setup n`, `constCollisionPair m₀ m₁` succeeds with probability `1`. -/
theorem succProbability_collisionGame_constCollisionPair_eq_one
    {D M : Type} {K Y : D → Type} [∀ d, Fintype (K d)] [∀ d, Nonempty (K d)]
    [DecidableEq M] [∀ d, DecidableEq (Y d)]
    (setup : ℕ → ProbComp D) (valid : ℕ → D → M → Bool)
    (H : ℕ → (d : D) → K d → M → Y d) {m₀ m₁ : M} (hne : m₀ ≠ m₁) (n : ℕ)
    (hv₀ : ∀ d ∈ (ProbComp.eval (setup n)).support, valid n d m₀ = true)
    (hv₁ : ∀ d ∈ (ProbComp.eval (setup n)).support, valid n d m₁ = true)
    (hcoll : ∀ d ∈ (ProbComp.eval (setup n)).support, ∀ k : K d, H n d k m₀ = H n d k m₁) :
    Game.succProbability (collisionGame setup valid H (constCollisionPair m₀ m₁) n) = 1 := by
  have hgame : collisionGame setup valid H (constCollisionPair m₀ m₁) n = PMF.pure true := by
    simp only [collisionGame, Game.withSetup, constCollisionPair, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun d hd => ?_).trans
      (PMF.bind_const _ _)
    have hinner : ∀ k : K d, PMF.pure (decide (m₀ ≠ m₁ ∧ valid n d m₀ = true ∧
        valid n d m₁ = true ∧ H n d k m₀ = H n d k m₁)) = PMF.pure true := fun k => by
      simp [hne, hv₀ d hd, hv₁ d hd, hcoll d hd k]
    simpa [PMF.bind_const] using PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun k _ => hinner k
  rw [hgame]
  simp [Game.succProbability]

/-- **Exact `= 1` multi-query collision attack on any colliding pair `(m₀, m₁)`** via
`collisionPairToBatch`, reducing to `succProbability_collisionGame_constCollisionPair_eq_one`
through `multiQueryGame_collisionPairToBatch`. -/
theorem succProbability_multiQueryGame_constCollisionPair_eq_one
    {D M : Type} {K Y : D → Type} [∀ d, Fintype (K d)] [∀ d, Nonempty (K d)]
    [DecidableEq M] [∀ d, DecidableEq (Y d)]
    (setup : ℕ → ProbComp D) (valid : ℕ → D → M → Bool)
    (H : ℕ → (d : D) → K d → M → Y d) {m₀ m₁ : M} (hne : m₀ ≠ m₁) (n : ℕ)
    (hv₀ : ∀ d ∈ (ProbComp.eval (setup n)).support, valid n d m₀ = true)
    (hv₁ : ∀ d ∈ (ProbComp.eval (setup n)).support, valid n d m₁ = true)
    (hcoll : ∀ d ∈ (ProbComp.eval (setup n)).support, ∀ k : K d, H n d k m₀ = H n d k m₁) :
    Game.succProbability (multiQueryGame setup valid H
      (fun p => collisionPairToBatch (constCollisionPair m₀ m₁ p)) n) = 1 := by
  rw [multiQueryGame_collisionPairToBatch]
  exact succProbability_collisionGame_constCollisionPair_eq_one setup valid H hne n hv₀ hv₁ hcoll

/-- Concrete refutation over arbitrary `{Within}` against colliding hash pairs (`ε < 1`),
conditional on witness admission `hw : Within n r (constCollisionPair m₀ m₁)` and `hε`. -/
theorem not_collision_succWithin_of_constCollisionPair
    {D M : Type} {K Y : D → Type} [∀ d, Fintype (K d)] [∀ d, Nonempty (K d)]
    [DecidableEq M] [∀ d, DecidableEq (Y d)]
    {setup : ℕ → ProbComp D} {valid : ℕ → D → M → Bool}
    {H : ℕ → (d : D) → K d → M → Y d} {m₀ m₁ : M} (hne : m₀ ≠ m₁) {Resource : Type*}
    {Within : ℕ → Resource → (ℕ × D → ProbComp (CollisionGuess M)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hv₀ : ∀ d ∈ (ProbComp.eval (setup n)).support, valid n d m₀ = true)
    (hv₁ : ∀ d ∈ (ProbComp.eval (setup n)).support, valid n d m₁ = true)
    (hcoll : ∀ d ∈ (ProbComp.eval (setup n)).support, ∀ k : K d, H n d k m₀ = H n d k m₁)
    (hw : Within n r (constCollisionPair m₀ m₁)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (collisionGame setup valid H) Within ε := fun h =>
  not_le_of_gt hε ((succProbability_collisionGame_constCollisionPair_eq_one setup valid H hne n
    hv₀ hv₁ hcoll).symm.trans_le (h n r _ hw))

/-- Deterministic prefix-truncating hash taking only the first `width n` bits of any input
message; any two distinct valid messages sharing a `width n`-bit prefix (including equal-length
and proper-prefix pairs) collide under every key. -/
@[expose] def prefixTruncHash (width : ℕ → ℕ) : ℕ → List Bool → List Bool → List Bool :=
  fun n _ msg => msg.take (width n)

/-- **Exact `= 1` collision attack on `prefixTruncHash`** in the `hashThenPRFWordHash` game:
any two distinct valid messages `(m₀, m₁)` sharing their first `width n` bits collide under every
key. -/
theorem succProbability_collisionGame_prefixTruncHash_eq_one
    (keyLen inLen width : ℕ → ℕ) (valid : ℕ → List Bool → Bool)
    {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁) (n : ℕ)
    (hv₀ : valid n m₀ = true) (hv₁ : valid n m₁ = true)
    (htake : m₀.take (width n) = m₁.take (width n)) :
    Game.succProbability (collisionGame pure (fun k _ => valid k)
      (PRF.hashThenPRFWordHash keyLen inLen (prefixTruncHash width))
      (constCollisionPair m₀ m₁) n) = 1 :=
  succProbability_collisionGame_constCollisionPair_eq_one pure (fun k _ => valid k)
    (PRF.hashThenPRFWordHash keyLen inLen (prefixTruncHash width)) hne n
    (by simpa using hv₀) (by simpa using hv₁) fun d _ k => by
      simp [PRF.hashThenPRFWordHash, prefixTruncHash, htake]

/-- Any proper-prefix pair `[m₀, m₀ ++ t]` (`t ≠ []`) on valid messages violates
`WordPrefixFree`. -/
theorem prefixPair_not_wordPrefixFree (valid : List Bool → Bool) {m₀ t : List Bool}
    (ht : t ≠ []) (hv₀ : valid m₀ = true) (hv₁ : valid (m₀ ++ t) = true) :
    ¬ WordPrefixFree valid [m₀, m₀ ++ t] := by
  intro hpf
  have hne : m₀ ≠ m₀ ++ t := fun h => ht (by simpa using congrArg List.length h)
  exact hpf m₀ (by simp) hv₀ (m₀ ++ t) (by simp) hv₁ hne (List.prefix_append m₀ t)

end UHF

namespace PRF

/-! ### Two-query constant-hash and prefix-truncation PRF attacks -/

/-- `2`-query distinguisher querying distinct `m₀, m₁` and checking whether the two oracle replies
are equal (`y₀ == y₁`). -/
@[expose] def twoQueryEqualityDistinguisher (m₀ m₁ : List Bool) : OracleDistinguisher :=
  fun _ _ => do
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
  rw [h1]
  refine Probability.PMF.bind_apply_of_forall _ fun a => ?_
  rw [Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true a]
  simp [BitString]

private theorem eval_hashThenPRFWordIdealRun_map_fst_eq_prfIdealGameOn
    (outLen : ℕ → ℕ) (valid : ℕ → List Bool → Bool) (A : OracleDistinguisher) (n : ℕ) :
    (ProbComp.eval (hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst =
      ProbComp.eval (prfIdealGameOn valid outLen A n) := by
  rw [hashThenPRFWordIdealRun, prfIdealGameOn, ProbComp.eval_map,
    ProbOracleComp.eval_runState, ProbOracleComp.eval_run_interpret_eq_runWith]

private theorem advantage_pureTrue_prfIdealGameOn_twoQuery_eq
    (real : Game) (outLen : ℕ → ℕ) (valid : ℕ → List Bool → Bool)
    {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁) (n : ℕ) (hreal : real = PMF.pure true)
    (hv₀ : valid n m₀ = true) (hv₁ : valid n m₁ = true) :
    Game.advantage real
      (ProbComp.eval (prfIdealGameOn valid outLen
        (twoQueryEqualityDistinguisher m₀ m₁) n)) =
      1 - ((2 : ℝ≥0) ^ outLen n)⁻¹ := by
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
  have hideal : ProbComp.eval (prfIdealGameOn valid outLen
      (twoQueryEqualityDistinguisher m₀ m₁) n) =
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

/-- **Two-query hash-then-PRF break when the hash is constant (`ε_UHF = 1`)**:
`hashThenPRFWordRealGame` answers both `m₀` and `m₁` identically (probability `1`), while
`hashThenPRFWordIdealRun` answers independently, giving exact advantage `1 - (2 ^ outLen n)⁻¹`. -/
theorem advantage_hashThenPRFWord_constHash_eq (keyLen inLen outLen : ℕ → ℕ)
    (valid : ℕ → List Bool → Bool) (F : List Bool → List Bool → List Bool)
    {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁) (n : ℕ)
    (hv₀ : valid n m₀ = true) (hv₁ : valid n m₁ = true) :
    Game.advantage
      (ProbComp.eval (hashThenPRFWordRealGame keyLen valid (UHF.constHashFamily inLen) F
        (twoQueryEqualityDistinguisher m₀ m₁) n))
      ((ProbComp.eval (hashThenPRFWordIdealRun outLen valid
        (twoQueryEqualityDistinguisher m₀ m₁) (n, []))).map Prod.fst) =
      1 - ((2 : ℝ≥0) ^ outLen n)⁻¹ := by
  have hreal : ProbComp.eval (hashThenPRFWordRealGame keyLen valid (UHF.constHashFamily inLen) F
      (twoQueryEqualityDistinguisher m₀ m₁) n) = PMF.pure true := by
    simp only [hashThenPRFWordRealGame, hashThenPRF, UHF.constHashFamily,
      twoQueryEqualityDistinguisher, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
      hv₀, hv₁, ↓reduceIte, decide_true, PMF.pure_bind, PMF.bind_const]
  rw [eval_hashThenPRFWordIdealRun_map_fst_eq_prfIdealGameOn]
  exact advantage_pureTrue_prfIdealGameOn_twoQuery_eq _ outLen valid hne n hreal hv₀ hv₁

/-- Concrete refutation over arbitrary `{Within}` against constant-hash `hashThenPRFWord`
(`ε < 1 - (2 ^ outLen n)⁻¹`), conditional on witness admission
`hw : Within n r (twoQueryEqualityDistinguisher m₀ m₁)` and `hε`. -/
theorem not_hashThenPRFWord_constHash_indistinguishableWithin
    (keyLen inLen outLen : ℕ → ℕ) (valid : ℕ → List Bool → Bool)
    (F : List Bool → List Bool → List Bool) {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁)
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hv₀ : valid n m₀ = true) (hv₁ : valid n m₁ = true)
    (hw : Within n r (twoQueryEqualityDistinguisher m₀ m₁))
    (hε : ε n r < 1 - ((2 : ℝ≥0) ^ outLen n)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (hashThenPRFWordRealGame keyLen valid
        (UHF.constHashFamily inLen) F A m))
      (fun A m => (ProbComp.eval (hashThenPRFWordIdealRun outLen valid A (m, []))).map Prod.fst)
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r (twoQueryEqualityDistinguisher m₀ m₁) hw <| by
    rwa [advantage_hashThenPRFWord_constHash_eq keyLen inLen outLen valid F hne n hv₀ hv₁]

/-- Prefix-truncating PRF family evaluating `base` on only the first `width key.length` bits of
the query. Even on equal-length words longer than `width`, any two distinct messages sharing their
first `width n` bits receive identical outputs under every key (here only the prefix-truncation
attack is proved, with no positive security claim on arbitrary prefix-free domains). -/
@[expose] def prefixIgnoringFamily (width : ℕ → ℕ) (base : List Bool → List Bool → List Bool) :
    List Bool → List Bool → List Bool :=
  fun key msg => base key (msg.take (width key.length))

/-- **Two-query prefix-truncation break** against `prefixIgnoringFamily` on `prfRealGameOn` vs
`prfIdealGameOn`: querying any two distinct valid words `(m₀, m₁)` with equal `width n`-bit
prefixes (`m₀.take (width n) = m₁.take (width n)`, covering both proper-prefix and equal-length
pairs) achieves exact advantage `1 - (2 ^ outLen n)⁻¹`. -/
theorem advantage_prfOn_prefixIgnoring_eq (width outLen : ℕ → ℕ)
    (valid : ℕ → List Bool → Bool) (base : List Bool → List Bool → List Bool)
    {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁) (n : ℕ)
    (htake : m₀.take (width n) = m₁.take (width n))
    (hv₀ : valid n m₀ = true) (hv₁ : valid n m₁ = true) :
    Game.advantage
      (ProbComp.eval (prfRealGameOn valid (prefixIgnoringFamily width base)
        (twoQueryEqualityDistinguisher m₀ m₁) n))
      (ProbComp.eval (prfIdealGameOn valid outLen
        (twoQueryEqualityDistinguisher m₀ m₁) n)) =
      1 - ((2 : ℝ≥0) ^ outLen n)⁻¹ := by
  have hreal : ProbComp.eval (prfRealGameOn valid (prefixIgnoringFamily width base)
      (twoQueryEqualityDistinguisher m₀ m₁) n) = PMF.pure true := by
    simp only [prfRealGameOn, prfOracleOn, prefixIgnoringFamily, twoQueryEqualityDistinguisher,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, hv₀, hv₁, ↓reduceIte, PMF.pure_bind]
    refine (PMF.bind_congr_on_support (BitString.uniformList n) _ (fun _ => PMF.pure true)
      fun key hkey => ?_).trans (PMF.bind_const _ _)
    have hklen : key.length = n := BitString.length_of_mem_support_uniformList hkey
    simp only [hklen, htake, decide_true]
  exact advantage_pureTrue_prfIdealGameOn_twoQuery_eq _ outLen valid hne n hreal hv₀ hv₁

/-- Concrete refutation over arbitrary `{Within}` against `prefixIgnoringFamily`
(`ε < 1 - (2 ^ outLen n)⁻¹`), conditional on witness admission
`hw : Within n r (twoQueryEqualityDistinguisher m₀ m₁)` and `hε`. -/
theorem not_prefixIgnoring_prf_indistinguishableWithin
    (width outLen : ℕ → ℕ) (valid : ℕ → List Bool → Bool)
    (base : List Bool → List Bool → List Bool) {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁)
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (htake : m₀.take (width n) = m₁.take (width n))
    (hv₀ : valid n m₀ = true) (hv₁ : valid n m₁ = true)
    (hw : Within n r (twoQueryEqualityDistinguisher m₀ m₁))
    (hε : ε n r < 1 - ((2 : ℝ≥0) ^ outLen n)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (prfRealGameOn valid (prefixIgnoringFamily width base) B m))
      (fun B m => ProbComp.eval (prfIdealGameOn valid outLen B m)) Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r (twoQueryEqualityDistinguisher m₀ m₁) hw <| by
    rwa [advantage_prfOn_prefixIgnoring_eq width outLen valid base hne n htake hv₀ hv₁]

end PRF

end Cslib.Crypto
