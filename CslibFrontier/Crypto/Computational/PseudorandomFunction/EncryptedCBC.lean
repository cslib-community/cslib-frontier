/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.HashThenPRF
public import CslibFrontier.Crypto.Primitives.UHF.CBCMAC

/-!
# Security of encrypted CBC

Encrypted CBC (ECBC) applies a length-preserving PRF to the CBC digest under a second independent
key. In this word model both keys and each block have `n` bits. The messages consist of zero to
`ℓ n` whole blocks. The real game samples two independent uniform keys and the ideal game samples
a lazy random function on the same domain. Both answer malformed queries with the empty word.

## Main results

* `Cslib.Crypto.PseudorandomFunction.ecbc_indistinguishable`: Theorem 6.6 of [BonehShoup2023],
  v0.6, §6.5.1.1, printed pp. 232–234, for uniform strict oracle-PPT tests.
* `Cslib.Crypto.PRF.advantage_ecbc_le`: equation (6.19), with the exact pair count for the
  digest-collision term and explicit reductions to the underlying PRF.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

private theorem multiQueryGame_ecbcDigest {F : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length → (F key query).length = key.length)
    (ℓ : ℕ → ℕ) (guess : ℕ × ℕ → ProbComp (List (List Bool))) (n : ℕ) :
    UHF.multiQueryGame pure (fun k _ => lpBlockValid ℓ k)
      (PRF.hashThenPRFWordHash id id (fun _ => cbcMacFamily F)) guess n =
    UHF.multiQueryGame pure (fun _ d => lpBlockValid ℓ d)
      (fun _ d (key : BitString d) => cbcMacFamily F (List.ofFn key)) guess n := by
  simp only [UHF.multiQueryGame, Game.withSetup_pure, ProbComp.eval_bind, ProbComp.eval_pure]
  congr 1
  funext messages
  congr 1
  funext key
  refine congrArg PMF.pure (decide_eq_decide.mpr ?_)
  have hEq (left right : List Bool) :
      PRF.hashThenPRFWordHash id id (fun _ => cbcMacFamily F) n n key left =
        PRF.hashThenPRFWordHash id id (fun _ => cbcMacFamily F) n n key right ↔
      cbcMacFamily F (List.ofFn key) left = cbcMacFamily F (List.ofFn key) right := by
    constructor
    · intro h
      have hleft : (cbcMacFamily F (List.ofFn key) left).length = n :=
        (length_cbcMacFamily hlen (List.ofFn key) left).trans List.length_ofFn
      have hright : (cbcMacFamily F (List.ofFn key) right).length = n :=
        (length_cbcMacFamily hlen (List.ofFn key) right).trans List.length_ofFn
      change BitString.ofList n (cbcMacFamily F (List.ofFn key) left) =
        BitString.ofList n (cbcMacFamily F (List.ofFn key) right) at h
      simpa only [BitString.ofFn_ofList hleft, BitString.ofFn_ofList hright] using
        congrArg List.ofFn h
    · intro h
      simp only [PRF.hashThenPRFWordHash, h]
  simp only [hEq]

/-- Theorem 6.6 of [BonehShoup2023], v0.6, §6.5.1.1, printed p. 234, in the word model.
With independent uniform `n`-bit keys, ECBC from a length-preserving PRF is indistinguishable
from a lazy random function by uniform strict oracle-PPT tests. The alphabet has size `2^n`.
The block cap is computable in polynomial time in unary. Whole-block words up to the cap
include the empty message, and both games give empty replies to malformed words. Polynomial-time
evaluation follows from `PRF.computableInPolyTime_hashThenPRFWord` applied to the CBC evaluator
and the base PRF. -/
theorem PseudorandomFunction.ecbc_indistinguishable
    {F : List Bool → List Bool → List Bool} (hF : PseudorandomFunction F)
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval
        (PRF.hashThenPRFWordRealGame id (lpBlockValid ℓ) (fun _ => cbcMacFamily F) F A n))
      (fun A n => (ProbComp.eval (PRF.hashThenPRFWordIdealRun id (lpBlockValid ℓ) A (n, []))).map
        Prod.fst)
      (IsOraclePPT encBool) := by
  intro A hA
  have hvalid := computableInPolyTime_lpBlockValid hℓ
  have hDigest := (computableInPolyTime_cbcMacFamily hF.polyTime).comp
    (ComputableInPolyTime.snd encUnary (encProd encBits encBits))
  have hOuter := hF.secure _ (PRF.isOraclePPT_hashThenPRFWordReduction
    (keyLen := id) (outLen := id) (valid := lpBlockValid ℓ) (H := fun _ => cbcMacFamily F)
    ComputableInPolyTime.id' ComputableInPolyTime.id'
    hvalid hDigest hA)
  have hCollect := (PRF.isPPTOn_hashThenPRFWordIdealQueries (valid := lpBlockValid ℓ) (outLen := id)
    ComputableInPolyTime.id' hvalid hA).preprocess
    ((ComputableInPolyTime.fst encUnary encUnary).prod (ComputableInPolyTime.const []))
  have hCBC := (hF.isMultiQueryUHF_cbcMac hℓ).negligible_succProbability _ hCollect
  refine negligible_of_le (hOuter.add hCBC) fun n => ?_
  simpa only [Pi.add_apply, multiQueryGame_ecbcDigest hF.length_eq] using
    PRF.advantage_hashThenPRFWord_le_add_multiQuery (lpBlockValid ℓ)
      (fun _ => cbcMacFamily F) F
      (fun _ key msg hk _ => (length_cbcMacFamily hF.length_eq key msg).trans hk)
      hF.length_eq A n

/-- Equation (6.19) of [BonehShoup2023], v0.6, §6.5.1.1, printed p. 234, for ECBC in the
word model. The advantage is the absolute difference of real and ideal acceptance probabilities.
The outer reduction forwards the CBC digest under a sampled key. The CBC reduction uses the
distinct valid messages from the ideal run, so the second collision term counts unordered pairs
with `(Q n).choose 2`. The textbook replaces this by `Q(n)^2 / 2`. -/
theorem PRF.advantage_ecbc_le
    {F : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length → (F key query).length = key.length)
    (ℓ Q : ℕ → ℕ) (A : OracleDistinguisher) (n : ℕ) (hQ : (A n []).IsQueryBounded (Q n)) :
    let Bouter := PRF.hashThenPRFWordReduction id id (lpBlockValid ℓ) (fun _ => cbcMacFamily F) A
    let Binner := UHF.cbcMacMultiQueryReduction ℓ Q
      (fun p => PRF.hashThenPRFWordIdealQueries id (lpBlockValid ℓ) A (p.1, []))
    Game.advantage
        (ProbComp.eval
          (PRF.hashThenPRFWordRealGame id (lpBlockValid ℓ) (fun _ => cbcMacFamily F) F A n))
        ((ProbComp.eval (PRF.hashThenPRFWordIdealRun id (lpBlockValid ℓ) A (n, []))).map Prod.fst) ≤
      Game.advantage (ProbComp.eval (prfRealGame id F Bouter n))
          (ProbComp.eval (prfIdealGame id id Bouter n)) +
        (Game.advantage (ProbComp.eval (prfRealGame id F Binner n))
            (ProbComp.eval (prfIdealGame id id Binner n)) +
          (Q n : ℝ≥0) ^ 2 * (ℓ n + 1 : ℝ≥0) ^ 2 / (2 * 2 ^ n) +
          (Q n).choose 2 / (2 : ℝ≥0) ^ n) := by
  intro Bouter Binner
  refine (PRF.advantage_hashThenPRFWord_le_add_multiQuery (lpBlockValid ℓ)
    (fun _ => cbcMacFamily F) F
    (fun _ key msg hk _ => (length_cbcMacFamily hlen key msg).trans hk) hlen A n).trans
    (add_le_add le_rfl ?_)
  rw [multiQueryGame_ecbcDigest hlen]
  exact UHF.succProbability_multiQueryGame_cbcMac_le hlen ℓ Q _ (n := n)
    (fun _ => PRF.length_le_of_mem_support_hashThenPRFWordIdealQueries hQ)

end Cslib.Crypto
