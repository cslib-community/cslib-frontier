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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# The encrypted PRF construction

An extendable prefix-free PRF acts as a computational universal hash. Evaluating a second,
independently keyed PRF on its digest gives a PRF on bounded whole-block messages. This is
[BonehShoup2023], v0.6, §6.5, printed pp. 230–231, in the strict word-oracle model. Both games
give empty replies to malformed messages. The encrypted function accepts the empty word.
The inner prefix-free PRF game accepts nonempty queries only.

## Main definitions

* `Cslib.Crypto.PRF.IsBlockExtendableOn`: appending a common block preserves digest equality.

## Main results

* `Cslib.Crypto.PrefixFreePseudorandomFunctionOn.encrypted_indistinguishable`: Theorem 6.5
  for word PRFs with independent uniform keys. It uses the single-pair route of Theorem 7.3.
* `Cslib.Crypto.PRF.advantage_encrypted_le_of_freshBlockRoom`: a conditional step toward (6.18)
  under the fresh-block premise of (7.9).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- Block extendability as in Definition 6.4 of [BonehShoup2023], v0.6, §6.5, printed p. 231.
Appending the same whole block to two valid messages that collide preserves their collision.
The validity test describes the smaller domain, before appending the block. -/
@[expose] def PRF.IsBlockExtendableOn (blockWidth : ℕ → ℕ) (valid : ℕ → List Bool → Bool)
    (family : List Bool → List Bool → List Bool) : Prop :=
  ∀ ⦃key left right block⦄, valid key.length left = true → valid key.length right = true →
    block.length = blockWidth key.length → family key left = family key right →
    family key (left ++ block) = family key (right ++ block)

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

/-- Theorem 6.5 of [BonehShoup2023], v0.6, §6.5, printed p. 231, for uniform strict oracle-PPT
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
    (fun {n} _ _ _ _ hk hl hr hb he => by
      subst n
      exact hExtend (PRF.positiveBlockDomain_spec hl).2 (PRF.positiveBlockDomain_spec hr).2 hb he)
    hDigestSpace
  have hPair (guess : ℕ × ℕ → ProbComp (UHF.CollisionGuess (List Bool))) (n : ℕ) :
      UHF.collisionGame pure (fun _ d => valid d)
        (fun _ d (key : BitString d) => PF (List.ofFn key)) guess n =
      UHF.collisionGame pure (fun _ d => guarded d)
        (fun _ d (key : BitString d) => PF (List.ofFn key)) guess n := by
    rw [← UHF.multiQueryGame_collisionPairToBatch, ← UHF.multiQueryGame_collisionPairToBatch]
    exact multiQueryGame_guardBlockWidth PF _ n
  have hRaw : UHF.IsComputationalUHF encUnary encBits pure (fun _ d => valid d)
        (fun _ d (key : BitString d) => PF (List.ofFn key)) := by
    simpa only [UHF.IsComputationalUHF, funext₂ hPair] using hGuardUHF
  have hEval := hPF.polyTime.comp
    ((ComputableInPolyTime.bitsReplicate false).prod (ComputableInPolyTime.const []))
  have hIn : ComputableInPolyTime inLen encUnary encUnary := by
    refine hEval.length_bits_comp.of_enc_eq fun n => ?_
    simpa only [List.length_replicate, Function.comp_def] using
      congrArg encUnary (hEmpty (List.replicate n false)).symm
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

/-- A conditional word-model step toward (6.18) of [BonehShoup2023], v0.6, §6.5, printed p. 231.
At positive width the alphabet must contain a block absent from the ideal query batch.
The inner wrapper appends such a block, and the first PRF's experiments accept nonempty
queries through the enlarged cap. At width zero no distinct valid messages can collide.
The birthday term uses the exact unordered pair count.

For strict oracle-PPT tests and polynomial-time unary schedules, certify the outer wrapper
with `PRF.isOraclePPT_hashThenPRFWordReduction` and the inner wrapper with
`UHF.isPrefixFreeOraclePPT_prefixFreeBatchReduction`. -/
theorem PRF.advantage_encrypted_le_of_freshBlockRoom
    {width ℓ inLen outLen : ℕ → ℕ} {PF F : List Bool → List Bool → List Bool} (n : ℕ)
    (hInner : ∀ key msg, key.length = n → PRF.boundedBlockWordValid width ℓ n msg = true →
      (PF key msg).length = inLen n)
    (hOuter : ∀ key msg, msg.length = inLen key.length → (F key msg).length = outLen key.length)
    (hExtend : PRF.IsBlockExtendableOn width (PRF.boundedBlockWordValid width ℓ) PF)
    (A : OracleDistinguisher) (Q : ℕ) (hQ : (A n []).IsQueryBounded Q)
    (hRoom : 0 < width n → ℓ n * Q < 2 ^ width n) :
    let valid := PRF.boundedBlockWordValid width ℓ
    let extended := PRF.nonemptyBlockWordValid width (fun k => ℓ k + 1)
    let outer := PRF.hashThenPRFWordReduction id outLen valid (fun _ => PF) A
    let inner := UHF.prefixFreeBatchReduction width inLen (fun _ => Q)
      (PRF.positiveBlockDomain width valid)
      (fun p => PRF.hashThenPRFWordIdealQueries outLen valid A (p.1, []))
    Game.advantage
        (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid (fun _ => PF) F A n))
        ((ProbComp.eval (PRF.hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst) ≤
      Game.advantage (ProbComp.eval (prfRealGame inLen F outer n))
          (ProbComp.eval (prfIdealGame inLen outLen outer n)) +
        (Game.advantage (ProbComp.eval (prfRealGameOn extended PF inner n))
          (ProbComp.eval (prfIdealGameOn extended inLen inner n)) +
          Q.choose 2 / (2 : ℝ≥0) ^ inLen n) := by
  intro valid extended outer inner
  refine (PRF.advantage_hashThenPRFWord_le_add_multiQuery (keyLen := id)
    valid (fun _ => PF) F n hInner
    (fun key hashKey msg hk hh hv =>
      hk ▸ (hOuter key _ (hk.symm ▸ hInner hashKey msg hh hv)).le) A).trans
    (add_le_add le_rfl ?_)
  rw [PRF.multiQueryGame_hashThenPRFWordHash_eq _ n hInner]
  change Game.succProbability (UHF.multiQueryGame pure
    (fun _ d => PRF.boundedBlockWordValid width ℓ d)
    (fun _ d (key : BitString d) => PF (List.ofFn key))
    (fun p => PRF.hashThenPRFWordIdealQueries outLen valid A (p.1, [])) n) ≤ _
  rcases Nat.eq_zero_or_pos (width n) with hzero | hPositive
  · rw [UHF.multiQueryGame_eq_pure_false_of_zero_width
      (valid := fun _ d => PRF.boundedBlockWordValid width ℓ d) (n := n)
      (fun _ hw => hzero ▸ (PRF.boundedBlockWordValid_spec.mp hw).1)]
    simp [Game.succProbability]
  rw [multiQueryGame_guardBlockWidth PF _ n]
  exact UHF.succProbability_multiQueryGame_le_prefixFreeBatchReduction
    (Q := fun _ => Q) PF _ n (ℓ n)
    (fun _ => PRF.length_le_of_mem_support_hashThenPRFWordIdealQueries hQ)
    (fun _ hv => PRF.boundedBlockWordValid_blockCount_le (PRF.positiveBlockDomain_spec hv).2)
    (hRoom hPositive)
    (fun hw hb => PRF.nonemptyBlockWordValid_append hPositive
      (PRF.positiveBlockDomain_spec hw).2 hb)
    (fun hk hl hr hb he => by
      subst n
      exact hExtend (PRF.positiveBlockDomain_spec hl).2 (PRF.positiveBlockDomain_spec hr).2 hb he)

end Cslib.Crypto
