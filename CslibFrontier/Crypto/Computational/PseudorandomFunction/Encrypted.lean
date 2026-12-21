/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.HashThenPRF
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition
public import CslibFrontier.Crypto.Primitives.UHF.PrefixFreePRF

/-!
# The encrypted PRF construction

An extendable prefix-free PRF acts as a computational universal hash. Evaluating a second,
independently keyed PRF on its digest gives a PRF on bounded whole-block messages. This is
[BonehShoup2023], v0.6, §6.5, printed pp. 231–232, in the strict function-oracle model. Both games
give empty replies to malformed messages. The encrypted function accepts the empty word.
The inner prefix-free PRF game accepts nonempty queries only.

## Main results

* `Cslib.Crypto.PrefixFreePseudorandomFunctionOn.encrypted_indistinguishable`: Theorem 6.5
  for word PRFs with independent uniform keys. It uses the single-pair route of Theorem 7.3.
* `Cslib.Crypto.PRF.advantage_encrypted_le_of_delimiterRoom_or_birthday`: the certified
  pointwise step toward (6.18) when a delimiter is guaranteed or the birthday term is at least one.
* `Cslib.Crypto.PRF.advantage_encrypted_le_of_pairSampling` gives a bound at every
  alphabet size using a two-query inner witness with a quadratic coefficient.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

private theorem multiQueryGame_guardBlockWidth {width ℓ : ℕ → ℕ}
    (PF : List Bool → List Bool → List Bool) (guess : ℕ × ℕ → ProbComp (List (List Bool)))
    (n : ℕ) :
    UHF.multiQueryGame pure (fun _ d => PRF.boundedBlockWordValid width ℓ d)
      (fun _ d (key : BitString d) => PF (List.ofFn key)) guess n =
    UHF.multiQueryGame pure
      (fun _ d => PRF.positiveBlockDomain width (PRF.boundedBlockWordValid width ℓ) d)
      (fun _ d (key : BitString d) => PF (List.ofFn key)) guess n := by
  by_cases hPositive : 0 < width n
  · simp only [UHF.multiQueryGame, ProbComp.eval_pure, Game.withSetup_pure,
      PRF.positiveBlockDomain, hPositive, decide_true, Bool.true_and]
  have hAligned (msg : List Bool) (h : PRF.boundedBlockWordValid width ℓ n msg = true) :
      0 ∣ msg.length :=
    Nat.eq_zero_of_not_pos hPositive ▸ (PRF.boundedBlockWordValid_spec.mp h).1
  rw [UHF.multiQueryGame_eq_pure_false_of_zero_width hAligned]
  symm
  apply UHF.multiQueryGame_eq_pure_false_of_subsingleton_valid
  intro d hd _ _ hu _
  have hd' : d = n := by simpa only [ProbComp.eval_pure, PMF.mem_support_pure_iff] using hd
  subst d
  simp [PRF.positiveBlockDomain, hPositive] at hu

private theorem collisionGame_guardBlockWidth {width ℓ : ℕ → ℕ}
    (PF : List Bool → List Bool → List Bool)
    (guess : ℕ × ℕ → ProbComp (UHF.CollisionGuess (List Bool))) (n : ℕ) :
    UHF.collisionGame pure (fun _ d => PRF.boundedBlockWordValid width ℓ d)
      (fun _ d (key : BitString d) => PF (List.ofFn key)) guess n =
    UHF.collisionGame pure (fun _ d => PRF.positiveBlockDomain width
      (PRF.boundedBlockWordValid width ℓ) d)
      (fun _ d (key : BitString d) => PF (List.ofFn key)) guess n := by
  rw [← UHF.multiQueryGame_collisionPairToBatch, ← UHF.multiQueryGame_collisionPairToBatch]
  exact multiQueryGame_guardBlockWidth PF _ n

/-- Theorem 6.5 of [BonehShoup2023], v0.6, §6.5, printed p. 232, for uniform strict oracle-PPT
word tests. The first PRF is prefix-free secure on nonempty inputs through the one-extra-block
domain and extendable on the smaller domain. Its empty-word digest also has the declared width.
The composition uses independent uniform `n`-bit keys, including when the message is empty.
Its inner reply space has negligible reciprocal cardinality. The block width and cap are
polynomial-time computable from unary `n`. Digest-width computation follows by evaluating the
inner PRF on the empty word. The composed evaluator is certified by
`PRF.computableInPolyTime_hashThenPRFWord`. -/
theorem PrefixFreePseudorandomFunctionOn.encrypted_indistinguishable
    {width ℓ inLen outLen : ℕ → ℕ} {PF F : List Bool → List Bool → List Bool}
    (hPF : PrefixFreePseudorandomFunctionOn
      (PRF.nonemptyBlockWordValid width (fun k => ℓ k + 1)) inLen PF)
    (hEmpty : ∀ key, (PF key []).length = inLen key.length)
    (hF : PseudorandomFunctionOver inLen outLen F)
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hExtend : PRF.IsBlockExtendableOn width (PRF.boundedBlockWordValid width ℓ) PF)
    (hDigestSpace : Negligible (fun n => ((2 : ℝ≥0) ^ inLen n)⁻¹)) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (PRF.hashThenPRFWordRealGame id
        (PRF.boundedBlockWordValid width ℓ) (fun _ => PF) F A n))
      (fun A n => (ProbComp.eval (PRF.hashThenPRFWordIdealRun outLen
        (PRF.boundedBlockWordValid width ℓ) A (n, []))).map Prod.fst) (IsOraclePPT encBool) := by
  let valid := PRF.boundedBlockWordValid width ℓ
  let guarded := PRF.positiveBlockDomain width valid
  have hValid := PRF.computableInPolyTime_boundedBlockWordValid hWidth hℓ
  have hGuarded := PRF.computableInPolyTime_positiveBlockDomain hWidth hValid
  have hGuardUHF := UHF.isComputationalUHF_of_extendable_prefixFreePRF
    (valid := guarded) hPF hWidth hGuarded
    (fun _ _ h => ⟨(PRF.positiveBlockDomain_spec h).1,
      (PRF.boundedBlockWordValid_spec.mp (PRF.positiveBlockDomain_spec h).2).1⟩)
    (fun h hb => PRF.nonemptyBlockWordValid_append (PRF.positiveBlockDomain_spec h).1
      (PRF.positiveBlockDomain_spec h).2 hb)
    (by
      intro key left right block hl hr hb he
      exact hExtend (PRF.positiveBlockDomain_spec hl).2 (PRF.positiveBlockDomain_spec hr).2 hb he)
    hDigestSpace
  have hRaw : UHF.IsComputationalUHF encUnary encBits pure (fun _ d => valid d)
        (fun _ d (key : BitString d) => PF (List.ofFn key)) := by
    simpa only [valid, guarded, UHF.IsComputationalUHF,
      funext₂ (collisionGame_guardBlockWidth (width := width) (ℓ := ℓ) PF)] using hGuardUHF
  have hIn : ComputableInPolyTime inLen encUnary encUnary := by
    refine prfOutLen_polyTime_of_query hPF.polyTime (.const []) fun n => ?_
    simpa only [List.length_replicate] using hEmpty (List.replicate n false)
  have hDigest n key msg (hk : key.length = id n) (hv : valid n msg = true) :
      (PF key msg).length = inLen n := by
    rcases msg with _ | ⟨bit, tail⟩
    · exact (hEmpty key).trans (congrArg inLen hk)
    have hValidInKey : valid key.length (bit :: tail) = true := hk.symm ▸ hv
    have ⟨halign, hlen⟩ := PRF.boundedBlockWordValid_spec.mp hValidInKey
    have hw : PRF.nonemptyBlockWordValid width (fun k => ℓ k + 1)
        key.length (bit :: tail) = true :=
      PRF.nonemptyBlockWordValid_spec.mpr
        ⟨by simp, halign, hlen.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
    exact (hPF.length_eq key (bit :: tail) hw).trans (congrArg inLen hk)
  exact PRF.hashThenPRFWord_indistinguishable (keyLen := id) (valid := valid) (H := fun _ => PF)
    .id' hIn hValid (hPF.polyTime.comp (.snd encUnary (encProd encBits encBits))) hDigest
    ((PRF.isComputationalUHF_hashThenPRFWordHash_iff hDigest).mpr hRaw) hF

/-- A conditional strict oracle-PPT word-model step toward (6.18) of [BonehShoup2023],
v0.6, §6.5, printed p. 232. The bound applies when a delimiter is guaranteed at positive width
and block cap, or when the exact birthday term is at least one. At width or cap zero only the
empty message can be valid. The wrappers use at most the original query cap, with prefix-free
inner queries relative to the domain of nonempty words through one extra block. At positive
width and cap, the case above the alphabet with a birthday term below one remains open in #5801. -/
theorem PRF.advantage_encrypted_le_of_delimiterRoom_or_birthday
    {width ℓ inLen outLen : ℕ → ℕ} {PF F : List Bool → List Bool → List Bool} (n : ℕ)
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hCap : ComputableInPolyTime ℓ encUnary encUnary)
    (hInPPT : ComputableInPolyTime inLen encUnary encUnary)
    (hOutPPT : ComputableInPolyTime outLen encUnary encUnary)
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => PF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hInner : ∀ key msg, key.length = n → PRF.boundedBlockWordValid width ℓ n msg = true →
      (PF key msg).length = inLen n)
    (hOuter : ∀ key msg, key.length = n → msg.length = inLen n → (F key msg).length ≤ outLen n)
    (hExtend : PRF.IsBlockExtendableOn width (PRF.boundedBlockWordValid width ℓ) PF)
    (A : OracleDistinguisher) (hA : IsOraclePPT encBool A) (Q : ℕ)
    (hQ : (A n []).IsQueryBounded Q)
    (hBound : (0 < width n → 0 < ℓ n → Q ≤ 2 ^ width n) ∨
      1 ≤ Q.choose 2 / (2 : ℝ≥0) ^ inLen n) :
    let valid := PRF.boundedBlockWordValid width ℓ
    let extended := PRF.nonemptyBlockWordValid width (fun k => ℓ k + 1)
    let outer := PRF.hashThenPRFWordReduction id outLen valid (fun _ => PF) A
    let inner := UHF.prefixFreeBatchReduction width inLen (fun _ => Q)
      (PRF.positiveBlockDomain width valid)
      (fun p => PRF.hashThenPRFWordIdealQueries outLen valid A (p.1, []))
    IsOraclePPT encBool outer ∧ (outer n []).IsQueryBounded Q ∧
      IsPrefixFreeOraclePPT extended inLen inner ∧ (inner n []).IsQueryBounded Q ∧
      Game.advantage
          (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid (fun _ => PF) F A n))
          ((ProbComp.eval (PRF.hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst) ≤
        Game.advantage (ProbComp.eval (prfRealGame inLen F outer n))
            (ProbComp.eval (prfIdealGame inLen outLen outer n)) +
          (Game.advantage (ProbComp.eval (prfRealGameOn extended PF inner n))
            (ProbComp.eval (prfIdealGameOn extended inLen inner n)) +
            Q.choose 2 / (2 : ℝ≥0) ^ inLen n) := by
  intro valid extended outer inner
  have hValid := PRF.computableInPolyTime_boundedBlockWordValid hWidth hCap
  have hCollect := (PRF.isPPTOn_hashThenPRFWordIdealQueries hOutPPT hValid hA).preprocess
    (input := encProd encUnary encUnary)
    ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.const []))
  refine ⟨PRF.isOraclePPT_hashThenPRFWordReduction .id' hOutPPT hValid
      (hEval.comp (.snd encUnary (encProd encBits encBits))) hA,
    PRF.isQueryBounded_hashThenPRFWordReduction id outLen valid _ hQ,
    UHF.isPrefixFreeOraclePPT_prefixFreeBatchReduction hWidth hInPPT (.const Q)
      (PRF.computableInPolyTime_positiveBlockDomain hWidth hValid)
      (fun _ _ h => (PRF.boundedBlockWordValid_spec.mp (PRF.positiveBlockDomain_spec h).2).1)
      hCollect,
    UHF.isQueryBounded_prefixFreeBatchReduction _ _ _ _ _ _ _, ?_⟩
  rcases hBound.symm with hBirthday | hRoom
  · exact (Game.advantage_le_one _ _).trans ((hBirthday.trans le_add_self).trans le_add_self)
  refine (PRF.advantage_hashThenPRFWord_le_add_multiQuery (keyLen := id)
    valid (fun _ => PF) F n hInner
    (fun key hashKey msg hk hh hv => hOuter key _ hk (hInner hashKey msg hh hv)) A).trans
    (add_le_add le_rfl ?_)
  rw [PRF.multiQueryGame_hashThenPRFWordHash_eq _ n hInner]
  change Game.succProbability (UHF.multiQueryGame pure
    (fun _ d => PRF.boundedBlockWordValid width ℓ d)
    (fun _ d (key : BitString d) => PF (List.ofFn key))
    (fun p => PRF.hashThenPRFWordIdealQueries outLen valid A (p.1, [])) n) ≤ _
  rcases Nat.eq_zero_or_pos (ℓ n * width n) with hzero | hPos
  · rw [UHF.multiQueryGame_eq_pure_false_of_zero_width
      (valid := fun _ d => PRF.boundedBlockWordValid width ℓ d) (n := n)
      (fun _ hw => Nat.zero_dvd.mpr (Nat.le_zero.mp
        (hzero ▸ (PRF.boundedBlockWordValid_spec.mp hw).2)))]
    simp [Game.succProbability]
  have hCap := Nat.pos_of_mul_pos_right hPos
  have hPositive := Nat.pos_of_mul_pos_left hPos
  rw [multiQueryGame_guardBlockWidth PF _ n]
  exact UHF.succProbability_multiQueryGame_le_prefixFreeBatchReduction
    (Q := fun _ => Q) PF _ n
    (fun _ => PRF.length_le_of_mem_support_hashThenPRFWordIdealQueries hQ)
    (hRoom hPositive hCap)
    (fun hw hb => PRF.nonemptyBlockWordValid_append hPositive
      (PRF.positiveBlockDomain_spec hw).2 hb)
    (fun hk hl hr hb he => by
      subst n
      exact hExtend (PRF.positiveBlockDomain_spec hl).2 (PRF.positiveBlockDomain_spec hr).2 hb he)

/-- A concrete pair-sampling bound for the encrypted PRF in the strict word model. It follows
from the hash-then-PRF and single-pair comparisons of [BonehShoup2023], v0.6, §7.3 and
Theorem 7.3. For every query cap the outer wrapper keeps that cap. The prefix-free inner
wrapper uses at most two queries on the domain with one extra block. Its advantage is
multiplied by `Q^2/2`, as in the bounded fair-bit pair sampler. The resulting birthday term
is `Q^2/(2 |Y|)`. The estimate applies at every alphabet size and query cap. -/
theorem PRF.advantage_encrypted_le_of_pairSampling
    {width ℓ inLen outLen : ℕ → ℕ} {PF F : List Bool → List Bool → List Bool} (n : ℕ)
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hCap : ComputableInPolyTime ℓ encUnary encUnary)
    (hInPPT : ComputableInPolyTime inLen encUnary encUnary)
    (hOutPPT : ComputableInPolyTime outLen encUnary encUnary)
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => PF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hInner : ∀ key msg, key.length = n → PRF.boundedBlockWordValid width ℓ n msg = true →
      (PF key msg).length = inLen n)
    (hOuter : ∀ key msg, key.length = n → msg.length = inLen n → (F key msg).length ≤ outLen n)
    (hExtend : PRF.IsBlockExtendableOn width (PRF.boundedBlockWordValid width ℓ) PF)
    (A : OracleDistinguisher) (hA : IsOraclePPT encBool A) (Q : ℕ)
    (hQ : (A n []).IsQueryBounded Q) :
    let valid := PRF.boundedBlockWordValid width ℓ
    let extended := PRF.nonemptyBlockWordValid width (fun k => ℓ k + 1)
    let outer := PRF.hashThenPRFWordReduction id outLen valid (fun _ => PF) A
    let inner := UHF.prefixFreeCollisionReduction width inLen (PRF.positiveBlockDomain width valid)
      (fun p => UHF.collisionPairReduction [] (PRF.hashThenPRFWordIdealQueries
        outLen valid A (p.1, [])))
    IsOraclePPT encBool outer ∧ (outer n []).IsQueryBounded Q ∧
      IsPrefixFreeOraclePPT extended inLen inner ∧ (inner n []).IsQueryBounded 2 ∧
      Game.advantage
          (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid (fun _ => PF) F A n))
          ((ProbComp.eval (PRF.hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst) ≤
        Game.advantage (ProbComp.eval (prfRealGame inLen F outer n))
            (ProbComp.eval (prfIdealGame inLen outLen outer n)) +
          ((Q : ℝ≥0) ^ 2 / 2) *
            (Game.advantage (ProbComp.eval (prfRealGameOn extended PF inner n))
              (ProbComp.eval (prfIdealGameOn extended inLen inner n)) +
              ((2 : ℝ≥0) ^ inLen n)⁻¹) := by
  intro valid extended outer inner
  let guarded := PRF.positiveBlockDomain width valid
  let collect : ℕ × ℕ → ProbComp (List (List Bool)) := fun p =>
    PRF.hashThenPRFWordIdealQueries outLen valid A (p.1, [])
  let guess := fun p => UHF.collisionPairReduction [] (collect p)
  have hValid := PRF.computableInPolyTime_boundedBlockWordValid hWidth hCap
  have hCollect : IsPPTOn (encProd encUnary encUnary) (encList encBits) collect :=
    (PRF.isPPTOn_hashThenPRFWordIdealQueries hOutPPT hValid hA).preprocess
      ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.const []))
  have hGuess : IsPPTOn (encProd encUnary encUnary) (UHF.encCollisionGuess encBits) guess :=
    UHF.isPPTOn_collisionPairReduction hCollect []
  have hAligned k msg (hm : guarded k msg = true) : 0 < width k ∧ width k ∣ msg.length :=
    ⟨(PRF.positiveBlockDomain_spec hm).1,
      (PRF.boundedBlockWordValid_spec.mp (PRF.positiveBlockDomain_spec hm).2).1⟩
  refine ⟨PRF.isOraclePPT_hashThenPRFWordReduction .id' hOutPPT hValid
      (hEval.comp (.snd encUnary (encProd encBits encBits))) hA,
    PRF.isQueryBounded_hashThenPRFWordReduction id outLen valid _ hQ,
    UHF.isPrefixFreeOraclePPT_prefixFreeCollisionReduction hWidth hInPPT
      (PRF.computableInPolyTime_positiveBlockDomain hWidth hValid) hAligned hGuess,
    UHF.isQueryBounded_prefixFreeCollisionReduction _ _ _ _ _ _, ?_⟩
  refine (PRF.advantage_hashThenPRFWord_le_add_collision (keyLen := id)
    valid (fun _ => PF) F n hInner
    (fun key hashKey msg hk hh hv => hOuter key _ hk (hInner hashKey msg hh hv)) A Q hQ).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le))
  rw [← UHF.multiQueryGame_collisionPairToBatch,
    PRF.multiQueryGame_hashThenPRFWordHash_eq _ n hInner,
    UHF.multiQueryGame_collisionPairToBatch]
  change Game.succProbability (UHF.collisionGame pure
    (fun _ d => PRF.boundedBlockWordValid width ℓ d)
    (fun _ d (key : BitString d) => PF (List.ofFn key)) guess n) ≤ _
  rw [collisionGame_guardBlockWidth (width := width) (ℓ := ℓ) PF guess n]
  refine UHF.succProbability_collisionGame_le_prefixFreeCollisionReduction
    (width := width) (outLen := inLen) (valid := guarded) (oracleValid := extended)
    PF guess n ?_ ?_
  · intro msg block hm hb
    exact PRF.nonemptyBlockWordValid_append (hAligned n msg hm).1
      (PRF.positiveBlockDomain_spec hm).2 hb
  · intro key left right block hk hl hr hb he
    subst n
    exact hExtend (PRF.positiveBlockDomain_spec hl).2 (PRF.positiveBlockDomain_spec hr).2 hb he

end Cslib.Crypto
