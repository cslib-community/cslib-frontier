/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.ChallengeBindingPolyTime.Encoding
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.ChallengeBindingPolyTime.Hide
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.ChallengeBindingPolyTime.Hops
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.ChallengeBindingPolyTime.Preimage
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.ChallengeBindingPolyTime.Prf
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.ChallengeBindingPolyTime.SimExt
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.ChallengeBindingPolyTime.ZK
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible

/-!
# Polynomial-time `IHAT-ChalBind` reduction witnesses for Commit-and-Prove IHAT

This module assembles the concrete word-level bound and asymptotic `Negligible` headline theorem
certifying all five redemption challenge-binding (`IHAT-ChalBind`) reductions in
`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/ChallengeBinding/Hops.lean`:

1. `ihatChalBindZKDist` → `ihatChalBindZKDistWord` (`ZK.lean`),
2. `ihatChalBindHideDist` → `ihatChalBindHideDistWord` (`Hide.lean`,
   reusing `Commitment.slotHidingReductionWord` from `MultiHidingPolyTime.lean`),
3. `ihatChalBindPrfDist` → `ihatChalBindPrfDistWord` (`Prf.lean`,
   reusing `PRF.multiKeyPrfReductionWord` from `MultiKeyLazyPolyTime.lean`),
4. `ihatChalBindSimExtAdv` → `ihatChalBindSimExtAdvWord` (`SimExt.lean`,
   syntactically extractor-independent),
5. `ihatChalBindPreimageAdv` → `ihatChalBindPreimageAdvWord` (`Preimage.lean`,
   uniform-target preimage inverter for `cfg.deriveNf`).

All five reductions are averaged over `ck ← cfg.com.keyGen n` before applying the triangle
inequality, avoiding any Jensen loss and linking each typed per-instance reduction directly to a
uniform strict-PPT or strict-oracle-PPT word-level program via an exact `PMF` law or dyadic-scaled
advantage/success-probability equality.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindWordGame`: word-level `IHAT-ChalBind` game
  at security parameter `n`, sampling `ck ← cfg.com.keyGen n` and running
  `IHAT.chalBindExperiment (commitProveIHAT (cfg.toTyped n ck)) (numKeys n) (A.toTyped n ck ...)`.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.succProbability_ihatChalBindWordGame_le`: concrete
  word-level five-term bound with dyadic slot loss `dyadicSize (Q n)` on the commitment-hiding,
  PRF, and uniform-target preimage terms.
* `Cslib.Crypto.AnonymousToken.MintPresent.negligible_ihatChalBindWordGame_of_assumptions`:
  asymptotic `Negligible` security of `ihatChalBindWordGame` against every uniform strict
  oracle-PPT `WordIhatChalBindAdversary` from secret-opening ZK, commitment computational hiding,
  `PseudorandomFunctionOn`, fresh-statement simulation-extractability of `cfg.redeemSys`, and
  uniform-target preimage hardness of `cfg.deriveNf`.

## References

* [T. Zhang and C. Patton, *VOLE-IHAT*][VOLEIHAT2026], Security / Redemption Challenge Binding
  (`IHAT-ChalBind`).
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026], Commit-and-Prove IHAT construction.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 4.2,
  8.12, and 19.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-- Word-level `IHAT-ChalBind` game at security parameter `n`: sample `ck ← cfg.com.keyGen n` and
run `IHAT.chalBindExperiment` for `commitProveIHAT (cfg.toTyped n ck)` across `numKeys n` honest
Anchors against `A.toTyped n ck (numKeys n)`. -/
@[expose] def ihatChalBindWordGame (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (A : WordIhatChalBindAdversary) (n : ℕ) : ProbComp Bool := do
  let ck ← cfg.com.keyGen n
  IHAT.chalBindExperiment (commitProveIHAT (cfg.toTyped n ck)) (numKeys n)
    (A.toTyped n ck (numKeys n))

/-- Concrete word-level five-term `IHAT-ChalBind` bound at security parameter `n`: bounds the
success probability of `ihatChalBindWordGame` by the sum of the certified word-level ZK,
commitment-hiding, single-key PRF, fresh-statement Sim-Ext, and uniform-target preimage terms, with
exact dyadic factor `dyadicSize (Q n)` on the three multi-slot reductions. -/
theorem succProbability_ihatChalBindWordGame_le (cfg : WordIhatConfig)
    (nfLen numKeys Q : ℕ → ℕ) (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool))
    (replyBound comBound proofBound : ℕ → ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (ext : WordIhatExtractors) (A : WordIhatChalBindAdversary)
    (k : ℕ) (Control : Type) (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    (hreal : ∀ (n : ℕ) (ckWord : List Bool) (Store : Type)
      (oracle : Unit × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle
        (encBool <$> ihatChalBindHideProgWord cfg numKeys dummyMsg comBound A n ckWord) s =
        (BitString.uniformList (c * ((encProd encUnary encBits (n, ckWord)).length + 1) ^ d)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins
              (encProd encUnary encBits (n, ckWord))) s)
    (n : ℕ)
    (hRedComplete : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      (cfg.toTyped n ck).redeemSys.Complete)
    (hQ : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ keys ∈ (ProbComp.eval (OracleComp.replicate (numKeys n) (cfg.sig.keyGen n))).support,
        (A n (encProd encBits (encList encBits) (ck, keys.map Prod.fst))).IsQueryBounded (Q n))
    (hcomZK : ∀ (ck : List Bool) (msg : IhatComMsg (List Bool) (List Bool)) (zkLen : ℕ),
      ∀ r ∈ (ProbComp.eval (cfg.com.openSample n)).support,
        (encProd encNat encBits (zkLen, cfg.com.eval n ck (encIhatComMsg msg) r)).length ≤
          replyBound n (ck.length + (encIhatComMsg msg).length + zkLen))
    (hissZK : ∀ (ck : List Bool) (stmt : IhatIssueStmt (List Bool) (List Bool))
      (nfKey r : List Bool),
      nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support →
      r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      ∀ pf, (pf ∈ (ProbComp.eval (cfg.issueSys.prove n ck (encIhatIssueStmt stmt)
          (encIhatIssueWit ⟨nfKey, r⟩))).support ∨
        pf ∈ (ProbComp.eval (cfg.issueSys.simulate n ck (encIhatIssueStmt stmt))).support) →
        (encSilentOption encIhatZKProof (some (.inl pf))).length ≤
          replyBound n (ck.length + (encIhatIssueStmt stmt).length))
    (hredZK : ∀ (ck : List Bool)
      (stmt : IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool))
      (aux : IhatRedeemAux wordIhatCarriers) (nfKey r : List Bool),
      nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support →
      r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      ∀ pf, (pf ∈ (ProbComp.eval (cfg.redeemSys.prove n ck (encIhatRedeemStmt stmt)
          (encIhatRedeemWit ⟨aux.anchorIdx, nfKey, r, aux.showIndex, aux.sig⟩))).support ∨
        pf ∈ (ProbComp.eval (cfg.redeemSys.simulate n ck (encIhatRedeemStmt stmt))).support) →
        (encSilentOption encIhatZKProof (some (.inr pf))).length ≤
          replyBound n (ck.length + (encIhatRedeemStmt stmt).length +
            (encIhatRedeemAux aux).length))
    (hcomBMono : ∀ L₁ L₂, L₁ ≤ L₂ → comBound n L₁ ≤ comBound n L₂)
    (hcomB : ∀ ck m, ∀ r ∈ (ProbComp.eval (cfg.com.openSample n)).support,
      (cfg.com.eval n ck m r).length ≤ comBound n (ck.length + m.length))
    (hnfKeyGen : ProbComp.eval (cfg.nfKeyGen n) = BitString.uniformList n)
    (hderive : ∀ k ctxRed idx, k.length = n → belowCap (cfg.maxShowsCap n) idx →
      cfg.deriveNf n k ctxRed idx = family k (encIhatDeriveArg ⟨ctxRed, idx⟩))
    (hlen : ∀ key query, key.length = n →
      validIhatDeriveWord cfg.maxShowsCap n query = true →
      (family key query).length = nfLen n)
    (hderiveLen : ∀ k ctxRed showIndex, belowCap (cfg.maxShowsCap n) showIndex →
      (cfg.deriveNf n k ctxRed showIndex).length = nfLen n)
    (hpfB : ∀ ck stmt pf,
      pf ∈ (ProbComp.eval (cfg.redeemSys.simulate n ck stmt)).support →
      pf.length ≤ proofBound n (ck.length + stmt.length)) :
    (Game.succProbability (ProbComp.eval (ihatChalBindWordGame cfg numKeys A n)) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval (ihatSecretOpeningZKWordGame cfg
          (ihatChalBindZKDistWord cfg numKeys replyBound A) false n))
        (ProbComp.eval (ihatSecretOpeningZKWordGame cfg
          (ihatChalBindZKDistWord cfg numKeys replyBound A) true n)) : ℝ) +
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
            (ihatChalBindHideDistWord cfg Q k Control machine c d) false n)
          (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
            (ihatChalBindHideDistWord cfg Q k Control machine c d) true n) : ℝ) +
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (ProbComp.eval (prfRealGameOn (validIhatDeriveWord cfg.maxShowsCap) family
            (ihatChalBindPrfDistWord cfg nfLen numKeys Q dummyMsg family A) n))
          (ProbComp.eval (prfIdealGameOn (validIhatDeriveWord cfg.maxShowsCap) nfLen
            (ihatChalBindPrfDistWord cfg nfLen numKeys Q dummyMsg family A) n)) : ℝ) +
      (Game.succProbability (ProbComp.eval
        (ihatRedeemSimExtWordGame cfg ext.redExtract
          (ihatChalBindSimExtAdvWord cfg nfLen numKeys dummyMsg proofBound A) n)) : ℝ) +
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Experiment.succProbability
          (ihatDeriveTargetPreimageWordGame cfg nfLen
            (ihatChalBindPreimageAdvWord cfg nfLen numKeys Q dummyMsg ext A) n) : ℝ) := by
  let μ := ProbComp.eval (cfg.com.keyGen n)
  let g₀ := ProbComp.eval (ihatChalBindWordGame cfg numKeys A n)
  let gZK0 := ProbComp.eval (ihatSecretOpeningZKWordGame cfg
    (ihatChalBindZKDistWord cfg numKeys replyBound A) false n)
  let gZK1 := ProbComp.eval (ihatSecretOpeningZKWordGame cfg
    (ihatChalBindZKDistWord cfg numKeys replyBound A) true n)
  let keyGen : ℕ → ProbComp (ℕ × List Bool) := fun m => (m, ·) <$> cfg.com.keyGen m
  let gHide0 := ProbComp.eval (Commitment.multiCommitWordGame cfg.com.toCommitmentScheme keyGen
    (wordCommitOf cfg.com) (ihatChalBindHideProgWord cfg numKeys dummyMsg comBound A) false n)
  let gHide1 := ProbComp.eval (Commitment.multiCommitWordGame cfg.com.toCommitmentScheme keyGen
    (wordCommitOf cfg.com) (ihatChalBindHideProgWord cfg numKeys dummyMsg comBound A) true n)
  let gPrf0 := ProbComp.eval (PRF.multiKeyPrfWordGame (validIhatDeriveWord cfg.maxShowsCap) nfLen Q
    family (ihatChalBindPrfProgWord cfg nfLen numKeys Q dummyMsg A) false n)
  let gPrf1 := ProbComp.eval (PRF.multiKeyPrfWordGame (validIhatDeriveWord cfg.maxShowsCap) nfLen Q
    family (ihatChalBindPrfProgWord cfg nfLen numKeys Q dummyMsg A) true n)
  have hQ_fixed : ∀ ck ∈ μ.support,
      ∀ keys ∈ (ProbComp.eval (OracleComp.replicateFin (numKeys n)
        (cfg.toFixedNfTyped nfLen n ck).mint.sig.keyGen)).support,
        (A.toFixedNfTyped nfLen n ck (numKeys n) fun k => (keys k).1).IsQueryBounded (Q n) := by
    intro ck hck keys hkeys
    have hmemList : List.ofFn keys ∈
        (ProbComp.eval (OracleComp.replicate (numKeys n) (cfg.sig.keyGen n))).support := by
      rw [← OracleComp.map_ofFn_replicateFin, ProbComp.eval_map, PMF.mem_support_map_iff]
      exact ⟨keys, hkeys, rfl⟩
    have hqb := hQ ck hck (List.ofFn keys) hmemList
    have hmap : (List.ofFn keys).map Prod.fst = List.ofFn (fun k => (keys k).1) := by
      rw [List.map_ofFn]; rfl
    rw [hmap] at hqb
    exact A.toFixedNfTyped_isQueryBounded nfLen n ck (fun k => (keys k).1) hqb
  have hg0 : g₀ = gZK0 := by
    dsimp only [g₀, gZK0]
    rw [eval_ihatSecretOpeningZKWordGame_ihatChalBindZKDistWord_eq cfg numKeys replyBound A false n
      hcomZK hissZK hredZK]
    simp only [ihatChalBindWordGame, ProbComp.eval_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ck hck => ?_
    exact IhatChalBind.eval_chalBind_eq_zkReal (cfg.toTyped n ck) (hRedComplete ck hck)
      (numKeys n) (A.toTyped n ck (numKeys n))
  have hg1 : gZK1 = gHide0 := by
    dsimp only [gZK1, gHide0]
    rw [eval_ihatSecretOpeningZKWordGame_ihatChalBindZKDistWord_eq cfg numKeys replyBound A true n
      hcomZK hissZK hredZK,
      eval_multiCommitWordGame_ihatChalBindHideProgWord_eq cfg numKeys dummyMsg comBound A false n
        hcomBMono hcomB]
    refine congrArg _ (funext fun ck => ?_)
    exact IhatChalBind.eval_zkSim_eq_multiCommitFalse (cfg.toTyped n ck) (numKeys n) (dummyMsg n)
      (A.toTyped n ck (numKeys n))
  have hg2 : gHide1 = gPrf0 := by
    dsimp only [gHide1, gPrf0]
    rw [eval_multiCommitWordGame_ihatChalBindHideProgWord_true_eq_fixed cfg nfLen numKeys dummyMsg
      comBound A n hcomBMono hcomB (fun k _ => hderiveLen k),
      eval_multiKeyPrfWordGame_ihatChalBindPrfProgWord_eq cfg nfLen numKeys Q dummyMsg family A
        false n hnfKeyGen hderive hlen]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ck hck => ?_
    exact eval_multiCommitTrue_eq_multiKeyPrfReal_on_support (cfg.toFixedNfTyped nfLen n ck)
      (numKeys n) (dummyMsg n) (A.toFixedNfTyped nfLen n ck (numKeys n)) (hQ_fixed ck hck)
  have hHideEq :
      (Game.advantage gHide0 gHide1 : ℝ) =
        ((dyadicSize (Q n) : ℕ) : ℝ) *
          (Game.advantage
            (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
              (ihatChalBindHideDistWord cfg Q k Control machine c d) false n)
            (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
              (ihatChalBindHideDistWord cfg Q k Control machine c d) true n) : ℝ) := by
    have hkeyDist : (fun m => ProbComp.eval (keyGen m)) = cfg.com.keyDist := by
      funext m; simp [keyGen, Unlinkability.WordOpeningCommitment.keyDist, ProbComp.eval_map]
    have hQ_hide : ∀ key ∈ (ProbComp.eval (keyGen n)).support,
        (ihatChalBindHideProgWord cfg numKeys dummyMsg comBound A n
          (cfg.com.toCommitmentScheme.encodeKey key)).IsQueryBounded (Q n) := by
      intro key hkey
      simp only [keyGen, ProbComp.eval_map, PMF.mem_support_map_iff] at hkey
      obtain ⟨ck, hck, rfl⟩ := hkey
      exact isQueryBounded_ihatChalBindHideProgWord cfg numKeys dummyMsg comBound A n (Q n) ck
        (hQ ck hck)
    have hbase := Commitment.advantage_multiCommitWordGame_eq cfg.com.toCommitmentScheme keyGen
      (wordCommitOf cfg.com) (eval_wordCommitOf_eq cfg.com) (fun _ _ => trivial) Q
      (ihatChalBindHideProgWord cfg numKeys dummyMsg comBound A) k Control machine c d hreal n
      hQ_hide
    rw [hkeyDist] at hbase
    exact hbase
  have hPrfEq :
      (Game.advantage gPrf0 gPrf1 : ℝ) =
        ((dyadicSize (Q n) : ℕ) : ℝ) *
          (Game.advantage
            (ProbComp.eval (prfRealGameOn (validIhatDeriveWord cfg.maxShowsCap) family
              (ihatChalBindPrfDistWord cfg nfLen numKeys Q dummyMsg family A) n))
            (ProbComp.eval (prfIdealGameOn (validIhatDeriveWord cfg.maxShowsCap) nfLen
              (ihatChalBindPrfDistWord cfg nfLen numKeys Q dummyMsg family A) n)) : ℝ) :=
    PRF.advantage_multiKeyPrfWordGame_eq (validIhatDeriveWord cfg.maxShowsCap) nfLen Q family
      (ihatChalBindPrfProgWord cfg nfLen numKeys Q dummyMsg A) n hlen
  have hg3 :
      (Game.succProbability gPrf1 : ℝ) ≤
        (Game.succProbability (ProbComp.eval
          (ihatRedeemSimExtWordGame cfg ext.redExtract
            (ihatChalBindSimExtAdvWord cfg nfLen numKeys dummyMsg proofBound A) n)) : ℝ) +
        ((dyadicSize (Q n) : ℕ) : ℝ) *
          (Experiment.succProbability
            (ihatDeriveTargetPreimageWordGame cfg nfLen
              (ihatChalBindPreimageAdvWord cfg nfLen numKeys Q dummyMsg ext A) n) : ℝ) := by
    let fPrf1 (ck : List Bool) :=
      ProbComp.eval (PRF.multiKeyPrfExperiment
        (cfg.toFixedNfTyped nfLen n ck).nfKeyGen (cfg.toFixedNfTyped nfLen n ck).deriveEval
        (ihatChalBindPrfProg (cfg.toFixedNfTyped nfLen n ck) (numKeys n) (dummyMsg n) (Q n)
          (A.toFixedNfTyped nfLen n ck (numKeys n))) true)
    let fSimExt (ck : List Bool) :=
      ProbComp.eval (simExtractFailExperiment (cfg.toFixedNfTyped nfLen n ck).redeemSys
        (ext.toFixedNfRedExtract nfLen n ck)
        (ihatChalBindSimExtAdv (cfg.toFixedNfTyped nfLen n ck) (numKeys n) (dummyMsg n)
          (A.toFixedNfTyped nfLen n ck (numKeys n))))
    let fPre (ck : List Bool) :=
      ProbComp.eval (deriveTargetPreimageExperiment (cfg.toFixedNfTyped nfLen n ck)
        (ihatChalBindPreimageAdv (cfg.toFixedNfTyped nfLen n ck) (numKeys n) (dummyMsg n)
          (Q n) (ext.toFixedNfRedExtract nfLen n ck)
          (A.toFixedNfTyped nfLen n ck (numKeys n))))
    have hgPrf1Eq : gPrf1 = μ.bind fPrf1 :=
      eval_multiKeyPrfWordGame_ihatChalBindPrfProgWord_eq cfg nfLen numKeys Q dummyMsg family A
        true n hnfKeyGen hderive hlen
    have havg : (μ.bind fPrf1) true ≤ (μ.bind fSimExt) true + (Q n : ℝ≥0∞) * (μ.bind fPre) true :=
      by
      simp only [PMF.bind_apply]
      calc ∑' ck, μ ck * fPrf1 ck true
          ≤ ∑' ck, μ ck * (fSimExt ck true + (Q n : ℝ≥0∞) * fPre ck true) := by
            refine tsum_le_tsum fun ck => ?_
            by_cases hck : ck ∈ μ.support
            · exact mul_le_mul_of_nonneg_left
                (g3_succProbability_le_on_support (cfg.toFixedNfTyped nfLen n ck) (numKeys n)
                  (dummyMsg n) (ext.toFixedNfRedExtract nfLen n ck)
                  (A.toFixedNfTyped nfLen n ck (numKeys n)) (hQ_fixed ck hck)) zero_le
            · rw [PMF.mem_support_iff, not_not] at hck
              simp only [hck, zero_mul, le_refl]
        _ = ∑' ck, (μ ck * fSimExt ck true + (Q n : ℝ≥0∞) * (μ ck * fPre ck true)) := by
            refine tsum_congr fun ck => ?_; ring
        _ = (∑' ck, μ ck * fSimExt ck true) + (Q n : ℝ≥0∞) * (∑' ck, μ ck * fPre ck true) := by
            rw [tsum_add, ENNReal.tsum_mul_left]
    have hnn' :
        Game.succProbability (μ.bind fPrf1) ≤
          Game.succProbability (μ.bind fSimExt) +
          (Q n : ℝ≥0) * Game.succProbability (μ.bind fPre) := by
      ennreal_to_nnreal [Game.succProbability] using havg
    have hrealLe :
        (Game.succProbability (μ.bind fPrf1) : ℝ) ≤
          (Game.succProbability (μ.bind fSimExt) : ℝ) +
          ((Q n : ℕ) : ℝ) * (Game.succProbability (μ.bind fPre) : ℝ) := by
      have h := NNReal.coe_le_coe.mpr hnn'
      simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast] using h
    dsimp only [μ, fSimExt, fPre] at hrealLe
    rw [← hgPrf1Eq,
      ← eval_ihatRedeemSimExtWordGame_ihatChalBindSimExtAdvWord_eq cfg nfLen numKeys dummyMsg
        proofBound ext A n hpfB hderiveLen,
      succProbability_ihatDeriveTargetPreimageWordGame_ihatChalBindPreimageAdvWord_eq cfg nfLen
        numKeys Q dummyMsg ext A n hderiveLen] at hrealLe
    exact hrealLe
  have htri1 :
      (Game.advantage g₀ gPrf1 : ℝ) ≤
        (Game.advantage gZK0 gZK1 : ℝ) + (Game.advantage gHide0 gHide1 : ℝ) +
        (Game.advantage gPrf0 gPrf1 : ℝ) := by
    have h1 : Game.advantage g₀ gPrf1 ≤ Game.advantage g₀ gHide0 + Game.advantage gHide0 gPrf1 :=
      Game.advantage_triangle g₀ gHide0 gPrf1
    have h2 : Game.advantage gHide0 gPrf1 ≤
        Game.advantage gHide0 gPrf0 + Game.advantage gPrf0 gPrf1 :=
      Game.advantage_triangle gHide0 gPrf0 gPrf1
    have h12 : Game.advantage g₀ gPrf1 ≤
        Game.advantage g₀ gHide0 + Game.advantage gHide0 gPrf0 + Game.advantage gPrf0 gPrf1 := by
      calc Game.advantage g₀ gPrf1
          ≤ Game.advantage g₀ gHide0 + Game.advantage gHide0 gPrf1 := h1
        _ ≤ Game.advantage g₀ gHide0 +
              (Game.advantage gHide0 gPrf0 + Game.advantage gPrf0 gPrf1) :=
            add_le_add le_rfl h2
        _ = Game.advantage g₀ gHide0 + Game.advantage gHide0 gPrf0 +
              Game.advantage gPrf0 gPrf1 :=
            (add_assoc _ _ _).symm
    have h3 := NNReal.coe_le_coe.mpr h12
    simp only [NNReal.coe_add] at h3
    have heq1 : Game.advantage g₀ gHide0 = Game.advantage gZK0 gZK1 := by rw [hg0, hg1]
    have heq2 : Game.advantage gHide0 gPrf0 = Game.advantage gHide0 gHide1 := by rw [hg2]
    rw [heq1, heq2] at h3
    exact h3
  have hsucc : (Game.succProbability g₀ : ℝ) ≤
      (Game.succProbability gPrf1 : ℝ) + (Game.advantage g₀ gPrf1 : ℝ) := by
    have habs := le_abs_self ((Game.succProbability g₀ : ℝ) - (Game.succProbability gPrf1 : ℝ))
    rw [← Game.coe_advantage] at habs
    linarith
  linarith

/-- Asymptotic word-level `IHAT-ChalBind` security headline: if `cfg` satisfies
1. secret-opening zero-knowledge (`ihatSecretOpeningZKWordGame`),
2. commitment computational hiding (`cfg.com.toCommitmentScheme.ComputationalHiding`,
   `[BonehShoup2023]`, Section 8.12, Definition 8.8),
3. pseudorandomness of `family` on `validIhatDeriveWord cfg.maxShowsCap`
   (`PseudorandomFunctionOn`, `[BonehShoup2023]`, Section 4.2),
4. fresh-statement simulation-extractability of `cfg.redeemSys` with extractor `ext.redExtract`
   (`ihatRedeemSimExtWordGame`), and
5. uniform-target preimage resistance of `cfg.deriveNf` (`ihatDeriveTargetPreimageWordGame`),
then every uniform strict oracle-PPT `WordIhatChalBindAdversary` has negligible winning probability
in `ihatChalBindWordGame cfg numKeys A` for any unary polynomial-time anchor-count schedule
`numKeys`. -/
theorem negligible_ihatChalBindWordGame_of_assumptions (cfg : WordIhatConfig)
    (ext : WordIhatExtractors)
    {nfLen numKeys : ℕ → ℕ} {dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)}
    {family : List Bool → List Bool → List Bool}
    (hnfLen : ComputableInPolyTime nfLen encUnary encUnary)
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hdummy : ComputableInPolyTime dummyMsg encUnary encIhatComMsg)
    (hRedComplete : ∀ n, ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      (cfg.toTyped n ck).redeemSys.Complete)
    (hnfKeyGen : ∀ n, ProbComp.eval (cfg.nfKeyGen n) = BitString.uniformList n)
    (hderive : ∀ n k ctxRed idx, k.length = n → belowCap (cfg.maxShowsCap n) idx →
      cfg.deriveNf n k ctxRed idx = family k (encIhatDeriveArg ⟨ctxRed, idx⟩))
    (hderiveLen : ∀ n k ctxRed showIndex, belowCap (cfg.maxShowsCap n) showIndex →
      (cfg.deriveNf n k ctxRed showIndex).length = nfLen n)
    (hZK : Game.Indistinguishable
      (fun D n => ProbComp.eval (ihatSecretOpeningZKWordGame cfg D false n))
      (fun D n => ProbComp.eval (ihatSecretOpeningZKWordGame cfg D true n))
      (fun D => IsOraclePPT encBool D))
    (hHide : cfg.com.toCommitmentScheme.ComputationalHiding cfg.com.keyDist)
    (hPRF : PseudorandomFunctionOn (validIhatDeriveWord cfg.maxShowsCap) nfLen family)
    (hSimExt : Game.Indistinguishable
      (fun B n => ProbComp.eval (ihatRedeemSimExtWordGame cfg ext.redExtract B n))
      (fun _ _ => PMF.pure false)
      (fun B => IsOraclePPT (encSilentOption (encProd encIhatRedeemStmt encBits)) B))
    (hPreimage : Game.Indistinguishable
      (fun I n => ProbComp.eval (ihatDeriveTargetPreimageWordGame cfg nfLen I n))
      (fun _ _ => PMF.pure false)
      (fun I => IsPPTOn (encProd encUnary encBits) (encSilentOption encIhatDerivePreimage)
        (fun p => I p.1 p.2)))
    (A : WordIhatChalBindAdversary) (hA : IsOraclePPT encIhatChalBindOutput A) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (ihatChalBindWordGame cfg numKeys A n)) := by
  obtain ⟨Q, hQ_poly, hQ⟩ := exists_ihatChalBind_queryBound cfg hnumKeys hA
  obtain ⟨replyBound, hreply_poly, hreply_mono, hcomZK, hissZK, hredZK⟩ :=
    exists_ihatZK_replyBound cfg
  obtain ⟨comBound, hcomB_poly, hcomB_mono, hcomB⟩ := exists_ihatCom_length_bound cfg.com
  obtain ⟨proofBound, hpfB_poly, _, hpfB⟩ := exists_ihatRedeemSimProof_bound cfg
  have hHideProg_ppt : IsOraclePPT encBool
      (ihatChalBindHideProgWord cfg numKeys dummyMsg comBound A) :=
    isOraclePPT_ihatChalBindHideProgWord cfg hnumKeys hdummy hcomB_poly hcomB_mono hA
  obtain ⟨k, Control, hfin, machine, c, d, _, hreal⟩ := hHideProg_ppt.on.exists_savedCoins
  let := hfin
  have hZK_neg := hZK
    (ihatChalBindZKDistWord cfg numKeys replyBound A)
    (isOraclePPT_ihatChalBindZKDistWord cfg hnumKeys hreply_poly hreply_mono hA)
  have hHide_neg := hHide
    (ihatChalBindHideDistWord cfg Q k Control machine c d)
    (isPPT_ihatChalBindHideDistWord cfg hQ_poly k Control machine c d)
  have _ := isOraclePPT_ihatChalBindPrfProgWord cfg hnfLen hnumKeys hQ_poly hdummy hA
  have hPrf_neg := hPRF.secure
    (ihatChalBindPrfDistWord cfg nfLen numKeys Q dummyMsg family A)
    (isOraclePPT_ihatChalBindPrfDistWord cfg hnfLen hnumKeys hQ_poly hdummy hPRF.polyTime hA)
  have hSimExt_neg : Negligible fun n => Game.succProbability (ProbComp.eval
      (ihatRedeemSimExtWordGame cfg ext.redExtract
        (ihatChalBindSimExtAdvWord cfg nfLen numKeys dummyMsg proofBound A) n)) := by
    simpa only [Game.advantage_pure_false] using hSimExt
      (ihatChalBindSimExtAdvWord cfg nfLen numKeys dummyMsg proofBound A)
      (isOraclePPT_ihatChalBindSimExtAdvWord cfg hnfLen hnumKeys hdummy hpfB_poly hA)
  have hPre_neg : Negligible fun n => Experiment.succProbability
      (ihatDeriveTargetPreimageWordGame cfg nfLen
        (ihatChalBindPreimageAdvWord cfg nfLen numKeys Q dummyMsg ext A) n) := by
    simpa only [Game.advantage_pure_false] using hPreimage
      (ihatChalBindPreimageAdvWord cfg nfLen numKeys Q dummyMsg ext A)
      (isPPTOn_ihatChalBindPreimageAdvWord cfg ext hnfLen hnumKeys hQ_poly hdummy hA)
  have hle : ∀ n,
      (Game.succProbability (ProbComp.eval (ihatChalBindWordGame cfg numKeys A n)) : ℝ) ≤
        (Game.advantage
          (ProbComp.eval (ihatSecretOpeningZKWordGame cfg
            (ihatChalBindZKDistWord cfg numKeys replyBound A) false n))
          (ProbComp.eval (ihatSecretOpeningZKWordGame cfg
            (ihatChalBindZKDistWord cfg numKeys replyBound A) true n)) : ℝ) +
        ((dyadicSize (Q n) : ℕ) : ℝ) *
          (Game.advantage
            (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
              (ihatChalBindHideDistWord cfg Q k Control machine c d) false n)
            (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
              (ihatChalBindHideDistWord cfg Q k Control machine c d) true n) : ℝ) +
        ((dyadicSize (Q n) : ℕ) : ℝ) *
          (Game.advantage
            (ProbComp.eval (prfRealGameOn (validIhatDeriveWord cfg.maxShowsCap) family
              (ihatChalBindPrfDistWord cfg nfLen numKeys Q dummyMsg family A) n))
            (ProbComp.eval (prfIdealGameOn (validIhatDeriveWord cfg.maxShowsCap) nfLen
              (ihatChalBindPrfDistWord cfg nfLen numKeys Q dummyMsg family A) n)) : ℝ) +
        (Game.succProbability (ProbComp.eval
          (ihatRedeemSimExtWordGame cfg ext.redExtract
            (ihatChalBindSimExtAdvWord cfg nfLen numKeys dummyMsg proofBound A) n)) : ℝ) +
        ((dyadicSize (Q n) : ℕ) : ℝ) *
          (Experiment.succProbability
            (ihatDeriveTargetPreimageWordGame cfg nfLen
              (ihatChalBindPreimageAdvWord cfg nfLen numKeys Q dummyMsg ext A) n) : ℝ) :=
    fun n => succProbability_ihatChalBindWordGame_le cfg nfLen numKeys Q dummyMsg replyBound
      comBound proofBound family ext A k Control machine c d (fun m w => hreal (m, w)) n
      (hRedComplete n) (hQ n) (hcomZK n) (hissZK n) (hredZK n) (hcomB_mono n) (hcomB n)
      (hnfKeyGen n) (hderive n)
      (fun key query hk hq => by simpa only [hk] using hPRF.length_eq key query (hk ▸ hq))
      (hderiveLen n) (hpfB n)
  negligible using hle

end Cslib.Crypto.AnonymousToken.MintPresent
