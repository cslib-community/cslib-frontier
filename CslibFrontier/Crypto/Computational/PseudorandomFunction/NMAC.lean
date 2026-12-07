/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.HashThenPRF
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Cascade
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Primitives.UHF.Cascade

/-!
# Security of nested MAC as a pseudorandom function

NMAC applies the base PRF under an independent key to a cascade digest embedded in the PRF's
input space. This module uses the zero-padding embedding of [BonehShoup2023], v0.6, §6.5.1.2,
printed p. 234 and Figure 6.5b on p. 233. At level `n` the two keys and replies have `n` bits.
The block width may be larger than `n`. Valid messages have zero to the prescribed number of
whole blocks. Both games answer malformed words with the empty word.

## Main definitions

* `Cslib.Crypto.PRF.nmacDigest`: the zero-padded cascade digest for outer PRF evaluation.

## Main results

* `Cslib.Crypto.PseudorandomFunctionOver.nmac_indistinguishable`: the zero-padding word model
  of Theorem 6.7 against uniform strict oracle-PPT tests.
* `Cslib.Crypto.PRF.advantage_nmac_le`: (6.20) in the alphabet regime of the pointwise cascade
  collision bound, with the exact digest-collision pair count.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- Evaluate the cascade on complete blocks, then append zeros to embed its output in a block.
The number of zeros is the block width at level `n` minus the inner key length. -/
@[expose] def PRF.nmacDigest (width : ℕ → ℕ) (F : List Bool → List Bool → List Bool)
    (n : ℕ) (key msg : List Bool) : List Bool :=
  cascadeFamily width F key msg ++ List.replicate (width n - key.length) false

private theorem length_nmacDigest {width : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hlen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    {n : ℕ} {key : List Bool} (hk : key.length ≤ width n) (msg : List Bool) :
    (PRF.nmacDigest width F n key msg).length = width n := by
  rw [PRF.nmacDigest, List.length_append, length_cascadeFamily hlen, List.length_replicate,
    Nat.add_sub_of_le hk]

private theorem computableInPolyTime_nmacDigest {width : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hlen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (hF : ComputableInPolyTime (fun p => F p.1 p.2) (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun p => PRF.nmacDigest width F p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits := by
  have hparam := ComputableInPolyTime.fst encUnary (encProd encBits encBits)
  have hinput := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
  exact ComputableInPolyTime.bitsAppend
    ((computableInPolyTime_cascadeFamily hWidth hlen hF).comp hinput)
    ((ComputableInPolyTime.bitsReplicate false).comp
      ((hWidth.comp hparam).unary_sub' (ComputableInPolyTime.length_bits.comp hinput.fst')))

private theorem computableInPolyTime_nmacValid {width ℓ : ℕ → ℕ}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    ComputableInPolyTime (fun p => PRF.boundedBlockWordValid width ℓ p.1 p.2)
      (encProd encUnary encBits) encBool := by
  have hn := ComputableInPolyTime.fst encUnary encBits
  have hLength := ComputableInPolyTime.length_bits.comp (.snd encUnary encBits)
  have hBlock := hWidth.comp hn
  exact ((hLength.unary_mod' hBlock).unary_beq (.const 0)).bool_and'
    (hLength.unary_le' ((hℓ.comp hn).unary_mul' hBlock))

private theorem nmacValid_spec {width ℓ : ℕ → ℕ} {n : ℕ} {msg : List Bool}
    (h : PRF.boundedBlockWordValid width ℓ n msg = true) :
    width n ∣ msg.length ∧ msg.length ≤ ℓ n * width n := by
  simpa only [PRF.boundedBlockWordValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Nat.dvd_iff_mod_eq_zero] using h

private theorem multiQueryGame_nmacDigest {width : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hlen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (ℓ : ℕ → ℕ) (guess : ℕ × ℕ → ProbComp (List (List Bool))) (n : ℕ)
    (hFits : n ≤ width n) :
    UHF.multiQueryGame pure (fun k _ => PRF.boundedBlockWordValid width ℓ k)
      (PRF.hashThenPRFWordHash id width (PRF.nmacDigest width F)) guess n =
    UHF.multiQueryGame pure (fun _ d => PRF.boundedBlockWordValid width ℓ d)
      (fun _ d (key : BitString d) => cascadeFamily width F (List.ofFn key)) guess n := by
  simp only [UHF.multiQueryGame, Game.withSetup_pure, ProbComp.eval_bind, ProbComp.eval_pure]
  congr 1
  funext messages
  congr 1
  funext key
  refine congrArg PMF.pure (decide_eq_decide.mpr ?_)
  have hk : (List.ofFn key).length ≤ width n := List.length_ofFn.trans_le hFits
  have hEq (left right : List Bool) :
      PRF.hashThenPRFWordHash id width (PRF.nmacDigest width F) n n key left =
        PRF.hashThenPRFWordHash id width (PRF.nmacDigest width F) n n key right ↔
      cascadeFamily width F (List.ofFn key) left = cascadeFamily width F (List.ofFn key) right := by
    constructor
    · intro h
      have hwords : PRF.nmacDigest width F n (List.ofFn key) left =
          PRF.nmacDigest width F n (List.ofFn key) right := by
        simpa only [PRF.hashThenPRFWordHash, BitString.ofFn_ofList (length_nmacDigest hlen hk left),
          BitString.ofFn_ofList (length_nmacDigest hlen hk right)] using congrArg List.ofFn h
      exact List.append_cancel_right hwords
    · intro h
      simp only [PRF.hashThenPRFWordHash, PRF.nmacDigest, h]
  simp only [hEq]

/-- Theorem 6.7 of [BonehShoup2023], v0.6, §6.5.1.2, printed p. 234, for word NMAC with the
zero-padding embedding. A PRF from `width n` bits to `n` bits with `n`-bit keys yields a PRF on
zero to `ℓ n` whole blocks. The width and block cap are computable in polynomial time in unary.
The real game uses independent uniform keys. The ideal uses a lazy random function on the same
domain. Uniform strict oracle-PPT tests have negligible distinguishing advantage. -/
theorem PseudorandomFunctionOver.nmac_indistinguishable
    {width ℓ : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver width id F)
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hFits : ∀ n, n ≤ width n) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (PRF.hashThenPRFWordRealGame id
        (PRF.boundedBlockWordValid width ℓ) (PRF.nmacDigest width F) F A n))
      (fun A n => (ProbComp.eval (PRF.hashThenPRFWordIdealRun id
        (PRF.boundedBlockWordValid width ℓ) A (n, []))).map Prod.fst) (IsOraclePPT encBool) := by
  intro A hA
  have hValid := computableInPolyTime_nmacValid hWidth hℓ
  have hOuter := hF.secure _ (PRF.isOraclePPT_hashThenPRFWordReduction (keyLen := id) (outLen := id)
    (valid := PRF.boundedBlockWordValid width ℓ) (H := PRF.nmacDigest width F) .id' .id' hValid
    (computableInPolyTime_nmacDigest hWidth hF.length_eq hF.polyTime) hA)
  have hCollect := (PRF.isPPTOn_hashThenPRFWordIdealQueries
    (valid := PRF.boundedBlockWordValid width ℓ) (outLen := id) .id' hValid hA).preprocess
    ((ComputableInPolyTime.fst encUnary encUnary).prod (ComputableInPolyTime.const []))
  have hCascade := hF.isMultiQueryUHF_cascade hWidth hℓ (valid := PRF.boundedBlockWordValid width ℓ)
    hValid (fun _ _ h => (nmacValid_spec h).1) (fun _ _ h => (nmacValid_spec h).2)
    (negligible_inv_two_pow_comp_of_le hFits)
  refine negligible_of_le (hOuter.add (hCascade.negligible_succProbability _ hCollect)) fun n => ?_
  simpa only [Pi.add_apply, multiQueryGame_nmacDigest hF.length_eq ℓ _ n (hFits n)] using
    PRF.advantage_hashThenPRFWord_le_add_multiQuery (keyLen := id)
      (PRF.boundedBlockWordValid width ℓ)
      (PRF.nmacDigest width F) F
      (fun k key msg hk _ => length_nmacDigest hF.length_eq (hk.trans_le (hFits k)) msg)
      hF.length_eq A n

/-- Equation (6.20) of [BonehShoup2023], v0.6, §6.5.1.2, printed p. 234, in the regime where
a block is available outside the batch as in (7.11). The outer wrapper forwards padded digests
under a sampled cascade key. The inner wrapper uses the query collector from the ideal game.
Its strict oracle-PPT certificate and its pointwise query cap are returned with the bound. -/
theorem PRF.advantage_nmac_le
    {width ℓ : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (hEval : ComputableInPolyTime (fun p => F p.1 p.2) (encProd encBits encBits) encBits)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) (n Q : ℕ)
    (hQ : (A n []).IsQueryBounded Q) (hFits : ∀ k, k ≤ width k)
    (hWidth_pos : 0 < width n) (hAlphabet : ℓ n * Q < 2 ^ width n) :
    let valid := PRF.boundedBlockWordValid width ℓ
    let outer := PRF.hashThenPRFWordReduction id id valid (PRF.nmacDigest width F) A
    ∃ inner : OracleDistinguisher, IsOraclePPT encBool inner ∧ (inner n []).IsQueryBounded Q ∧
      Game.advantage
          (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid (PRF.nmacDigest width F) F A n))
          ((ProbComp.eval (PRF.hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst) ≤
        Game.advantage (ProbComp.eval (prfRealGame width F outer n))
            (ProbComp.eval (prfIdealGame width id outer n)) +
          ((Q * (ℓ n + 1) : ℕ) * Game.advantage (ProbComp.eval (prfRealGame width F inner n))
            (ProbComp.eval (prfIdealGame width id inner n)) + Q.choose 2 / (2 : ℝ≥0) ^ n) := by
  intro valid outer
  let guess := fun p : ℕ × ℕ => PRF.hashThenPRFWordIdealQueries id valid A (p.1, [])
  have hValid := computableInPolyTime_nmacValid hWidth hℓ
  have hGuess : IsPPTOn (encProd encUnary encUnary) (encList encBits) guess :=
    (PRF.isPPTOn_hashThenPRFWordIdealQueries (valid := valid)
      (outLen := id) .id' hValid hA).preprocess
      ((ComputableInPolyTime.fst encUnary encUnary).prod (ComputableInPolyTime.const []))
  have hBound := UHF.succProbability_multiQueryGame_cascade_le_pointwise
    (valid := valid) guess n (ℓ n) Q hWidth hValid hLen hEval hGuess hWidth_pos
    (fun _ h => (nmacValid_spec h).1) (fun _ h => (nmacValid_spec h).2) hAlphabet
    (fun _ => PRF.length_le_of_mem_support_hashThenPRFWordIdealQueries hQ)
  obtain ⟨inner, hppt, hQuery, hCollision⟩ := hBound
  refine ⟨inner, hppt, hQuery, ?_⟩
  refine (PRF.advantage_hashThenPRFWord_le_add_multiQuery (keyLen := id) valid
    (PRF.nmacDigest width F) F
    (fun k key msg hk _ => length_nmacDigest hLen (hk.trans_le (hFits k)) msg) hLen A n).trans ?_
  rw [multiQueryGame_nmacDigest hLen ℓ guess n (hFits n)]
  exact add_le_add le_rfl hCollision

end Cslib.Crypto
