/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.FROST.Scheme
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum.Prime

/-!
# Checked clients for the word-level FROST threshold Schnorr scheme

Private test client exercising `CslibFrontier.Crypto.Computational.FROST.Scheme` over the
order-`11` Schnorr subgroup modulo `23` (`(23, 11, 2)`):

* Wire codec round-trips (`encFROSTCommitWord` / `decFROSTCommitWord`, `encFROSTSignReq` /
  `decFROSTSignReq`, `encFROSTShareReply`, `encFROSTCommitMap`).
* Domain-separated random-oracle payload injectivity (`frostBindPayload`, `frostSigPayload`) and
  polynomial-time composition checks (`by polytime`).
* Executable `decide` and ZMod checks on word-level Shamir polynomial evaluation (`evalPolyMod`,
  `frostLagrangeWeight`), quorum checks (`frostQuorumValid`), commitment map lookup
  (`frostLookupCommit`), and corrupted round-1 group-membership validation
  (`frostCorruptCommitsValid`), including rejection of non-subgroup elements.
* Exponent-space verification-share interpolation (`frostInterpVK_mem_range`, `frostInterpVK_eval`),
  simulated transcript share verification (`frostSimCommitPair_encode`, `frostVerifyShareWord`),
  negative invalid-share rejection, and group commitment / aggregate signature verification bridges
  (`frostCommitPair_encode`, `frostBoundCommitWord_encode`, `frostGroupCommitWord_encode`,
  `frostPartialSignWord_encode`, `frostAggregateWord_encode`, `frostVerifyWord_encode_eq`).
* Strict PPT / oracle-PPT certificates (`isPPTOn_frostKeyGen`, `isOraclePPTOn_frostVerifyWord`,
  `isOraclePPTOn_frostSignSession`) instantiated on `schnorrDecodableGroups`, plus a concrete
  non-vacuous `frost_honest_completeness` theorem on `(23, 11, 2)`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.FROSTScheme

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.Protocols.FROST Turing.MultiTapeTM Probability

/-! ### Wire codecs and random-oracle payload separation -/

example :
    decFROSTCommitWord.decode (encFROSTCommitWord ⟨[true, false], [false, true]⟩) =
      ⟨[true, false], [false, true]⟩ :=
  decFROSTCommitWord.decode_enc _

example :
    decFROSTSignReq.decode
        (encFROSTSignReq ⟨[0, 2], [true, false], [(1, ⟨[false, true], [true]⟩)]⟩) =
      ⟨[0, 2], [true, false], [(1, ⟨[false, true], [true]⟩)]⟩ :=
  decFROSTSignReq.decode_enc _

example :
    ComputableInPolyTime (fun p : List Bool × List Bool =>
        (decFROSTSignReq.decode p.1, decFROSTCommitWord.decode p.2))
      (encProd encBits encBits) (encProd encFROSTSignReq encFROSTCommitWord) := by
  have h1 := decFROSTSignReq.computableInPolyTime
  have h2 := decFROSTCommitWord.computableInPolyTime
  polytime

example (d : schnorrGroups.Desc) (pk R msg : List Bool) (i : ℕ)
    (B : List (ℕ × FROSTCommitWord)) :
    schnorrGroups.frostBindPayload d pk i msg B ≠ schnorrGroups.frostSigPayload d R pk msg :=
  schnorrGroups.frostBindPayload_ne_frostSigPayload d d pk pk R i msg msg B

example (d₁ d₂ : schnorrGroups.Desc) (pk₁ pk₂ msg₁ msg₂ : List Bool) (i₁ i₂ : ℕ)
    (B₁ B₂ : List (ℕ × FROSTCommitWord))
    (hb : schnorrGroups.frostBindPayload d₁ pk₁ i₁ msg₁ B₁ =
      schnorrGroups.frostBindPayload d₂ pk₂ i₂ msg₂ B₂) :
    d₁ = d₂ ∧ pk₁ = pk₂ ∧ i₁ = i₂ ∧ msg₁ = msg₂ ∧ B₁ = B₂ :=
  schnorrGroups.frostBindPayload_injective hb

example (d₁ d₂ : schnorrGroups.Desc) (R₁ R₂ pk₁ pk₂ msg₁ msg₂ : List Bool)
    (hs : schnorrGroups.frostSigPayload d₁ R₁ pk₁ msg₁ =
      schnorrGroups.frostSigPayload d₂ R₂ pk₂ msg₂) :
    d₁ = d₂ ∧ R₁ = R₂ ∧ pk₁ = pk₂ ∧ msg₁ = msg₂ :=
  schnorrGroups.frostSigPayload_injective hs

/-! ### Executable checks on Shamir evaluation, quorum validation, and `SchnorrGroup.isElem` -/

private def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

example : evalPolyMod 11 [5, 3] 0 = 5 := by decide
example : evalPolyMod 11 [5, 3] 1 = 8 := by decide
example : evalPolyMod 11 [5, 3] 2 = 0 := by decide
example : evalPolyMod 11 [5, 3] 3 = 3 := by decide

example :
    ((frostLagrangeWeight 11 [0, 2] 0 * evalPolyMod 11 [5, 3] 1 +
      frostLagrangeWeight 11 [0, 2] 2 * evalPolyMod 11 [5, 3] 3 : ℕ) : ZMod 11) = 5 := by
  have : Fact (11 : ℕ).Prime := ⟨by norm_num⟩
  have hnodes : (([0, 2].map (· + 1)).map (Nat.cast : ℕ → ZMod 11)).Nodup :=
    shamirNodes_nodup_zmod (parties := 3) (by decide) (by decide)
      (fun j hj => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega)
  have hdeg : (polyOfCoeffs 11 [5, 3]).degree < ([0, 2].map (· + 1)).length := by
    rw [polyOfCoeffs_cons, polyOfCoeffs_cons]
    compute_degree!
  have heval := eval_eq_sum_lagrangeWeightNat_mul_eval (q := 11) hnodes hdeg 0
  simp only [Nat.cast_zero, evalPolyMod_cast, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, frostLagrangeWeight, Nat.cast_add, Nat.cast_mul,
    Nat.reduceAdd] at heval ⊢
  rw [← heval]
  simp [polyOfCoeffs]

example : (polyOfCoeffs 11 [5, 3]).eval 0 = (5 : ZMod 11) := by
  rw [evalPolyMod_zero_coeff 11 (by simp)]
  rfl

example : frostQuorumValid 3 2 [0, 2] = true := by decide
example : frostQuorumValid 3 2 [0, 1, 2] = true := by decide
example : frostQuorumValid 3 2 [1, 1] = false := by decide
example : frostQuorumValid 3 2 [0, 3] = false := by decide
example : frostQuorumValid 3 2 [0] = false := by decide
example : frostQuorumValid 3 2 [] = false := by decide
example : (frostQuorumValid 3 2 [0, 2] = true) ↔
    ([0, 2].Nodup ∧ (∀ i ∈ [0, 2], i < 3) ∧ 2 ≤ [0, 2].length ∧ [0, 2].length ≤ 3) :=
  frostQuorumValid_iff 3 2 [0, 2]

example : frostLookupCommit [(1, ⟨[true], [false]⟩)] 1 = ⟨[true], [false]⟩ := by decide
example : frostLookupCommit [(1, ⟨[true], [false]⟩)] 0 = ⟨[], []⟩ := by decide

-- Order-11 subgroup mod 23: `2` and `4` lie in the subgroup; `5` (unit order 22) and `[]` fail.
example :
    schnorrGroups.frostCorruptCommitsValid SchnorrGroup.isElem d23 [1] [0, 1]
      [(1, ⟨(2 : ℕ).bits, (4 : ℕ).bits⟩)] = true := by
  decide
example :
    schnorrGroups.frostCorruptCommitsValid SchnorrGroup.isElem d23 [1] [0, 1]
      [(1, ⟨(2 : ℕ).bits, (5 : ℕ).bits⟩)] = false := by
  decide
example :
    schnorrGroups.frostCorruptCommitsValid SchnorrGroup.isElem d23 [1] [0, 1]
      [(1, ⟨[], (2 : ℕ).bits⟩)] = false := by
  decide
example :
    schnorrGroups.frostCorruptCommitsValid SchnorrGroup.isElem d23 [1] [0, 1] [] = false := by
  decide

/-! ### Polynomial / VK interpolation, word-algebraic bridges, and negative share rejection -/

private theorem d23_interp_eval_example :
    let f : Polynomial (ZMod (schnorrGroups.order d23)) := polyOfCoeffs 11 [5, 3]
    schnorrGroups.frostInterpVK d23
        (schnorrGroups.encode d23 (f.eval 0 • schnorrGroups.generator d23)) [1] [0] 0 =
      schnorrGroups.encode d23 (f.eval (1 : ZMod (schnorrGroups.order d23)) •
        schnorrGroups.generator d23) ∧
      schnorrGroups.frostInterpVK d23
        (schnorrGroups.encode d23 (f.eval 0 • schnorrGroups.generator d23)) [1] [0] 0 ∈
        Set.range (schnorrGroups.encode d23) := by
  have hp : (3 : ℕ) < schnorrGroups.order d23 := by decide
  have hf : (polyOfCoeffs 11 [5, 3]).degree < 1 + ([1] : List ℕ).length := by
    rw [polyOfCoeffs_cons, polyOfCoeffs_cons]
    compute_degree!
  refine ⟨?_, schnorrGroups.frostInterpVK_mem_range d23 ⟨_, rfl⟩ [1] [0] 0⟩
  refine (schnorrGroups.frostInterpVK_eval d23 hp (by decide : ([1] : List ℕ).Nodup)
    (fun c hc => by simp only [List.mem_singleton] at hc; omega)
    (polyOfCoeffs 11 [5, 3]) hf [0] rfl (fun k hk => ?_) 0)
  have hk0 : k = 0 := by simpa using hk
  subst hk0
  change ((0 : ℕ) : ZMod 11) = (polyOfCoeffs 11 [5, 3]).eval ((1 + 1 : ℕ) : ZMod 11)
  rw [← evalPolyMod_cast]
  decide

private theorem d23_sim_transcript_verifies (uNonce eNonce lam c : ℕ) :
    let vk := (8 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23
    schnorrGroups.frostVerifyShareWord d23
      (schnorrGroups.frostSimCommitPair d23 (schnorrGroups.encode d23 vk) uNonce eNonce lam c)
      0 lam c (schnorrGroups.encode d23 vk)
      ((uNonce : ZMod (schnorrGroups.order d23)).val.bits) = true := by
  intro vk
  rw [frostSimCommitPair_encode, frostVerifyShareWord_encode_iff]
  simp [verifyShare, simShareTranscript, boundCommit]

private theorem wrong_partial_rejected (F : PrimeOrderGroupFamily) (d : F.Desc)
    (dN eN rho lam share c : ℕ) :
    let vk := (share : ZMod (F.order d)) • F.generator d
    let badZ := partialSign (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c + 1
    F.frostVerifyShareWord d (F.frostCommitPair d dN eN) rho lam c
      (F.encode d vk) badZ.val.bits = false := by
  intro vk badZ
  rw [frostCommitPair_encode, Bool.eq_false_iff]
  intro h
  have hvs := (F.frostVerifyShareWord_encode_iff d
    (commitNonces (F.generator d) (⟨dN, eN⟩ : NoncePair (F.order d))) rho lam c vk badZ).mp h
  have hhon := verifyShare_partialSign (F.generator d)
    (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c
  have heq : badZ • F.generator d =
      partialSign (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c • F.generator d :=
    hvs.trans hhon.symm
  have hbad : badZ = partialSign (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c + 1 := rfl
  rw [hbad, add_smul, one_smul] at heq
  set lhs := partialSign (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c • F.generator d
  have hzero : F.generator d = 0 := calc
    F.generator d = -lhs + (lhs + F.generator d) := (neg_add_cancel_left _ _).symm
    _ = -lhs + lhs := by rw [heq]
    _ = 0 := neg_add_cancel _
  exact (F.generator_ne_zero d) hzero

example (dN eN rho lam share c : ℕ) :
    let vk := (share : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23
    let badZ := partialSign (⟨dN, eN⟩ : NoncePair (schnorrGroups.order d23)) rho lam share c + 1
    schnorrGroups.frostVerifyShareWord d23
      (schnorrGroups.frostCommitPair d23 dN eN) rho lam c
      (schnorrGroups.encode d23 vk) badZ.val.bits = false :=
  wrong_partial_rejected schnorrGroups d23 dN eN rho lam share c

private theorem d23_groupCommit_and_aggregate_encode
    (cp₁ cp₂ : CommitPair (schnorrGroups.Carrier d23)) (rho₁ rho₂ : ℕ)
    (z₁ z₂ : ZMod (schnorrGroups.order d23)) :
    schnorrGroups.frostGroupCommitWord schnorrDecodableGroups.isElem d23
        [(⟨schnorrGroups.encode d23 cp₁.D, schnorrGroups.encode d23 cp₁.E⟩, rho₁),
         (⟨schnorrGroups.encode d23 cp₂.D, schnorrGroups.encode d23 cp₂.E⟩, rho₂)] =
      schnorrGroups.encode d23
        (boundCommit cp₁ (rho₁ : ZMod (schnorrGroups.order d23)) +
          boundCommit cp₂ (rho₂ : ZMod (schnorrGroups.order d23))) ∧
      schnorrGroups.frostAggregateWord d23
        (schnorrGroups.encode d23
          (boundCommit cp₁ (rho₁ : ZMod (schnorrGroups.order d23)) +
            boundCommit cp₂ (rho₂ : ZMod (schnorrGroups.order d23))))
        [z₁.val.bits, z₂.val.bits] =
      encProd encBits encBits
        (schnorrGroups.encode d23
          (boundCommit cp₁ (rho₁ : ZMod (schnorrGroups.order d23)) +
            boundCommit cp₂ (rho₂ : ZMod (schnorrGroups.order d23))),
          schnorrGroups.encScalar d23 (z₁ + z₂)) := by
  refine ⟨?_, ?_⟩
  · have h := schnorrGroups.frostGroupCommitWord_encode schnorrDecodableGroups.isElem_eq_true_iff
      d23 [(cp₁, rho₁), (cp₂, rho₂)]
    simpa [add_zero] using h
  · simpa [frostAggregateWord_encode] using
      schnorrGroups.frostAggregateWord_encode d23
        (boundCommit cp₁ (rho₁ : ZMod (schnorrGroups.order d23)) +
          boundCommit cp₂ (rho₂ : ZMod (schnorrGroups.order d23)))
        [z₁, z₂]

/-! ### Efficiency certificates (`@[fun_prop]`, `IsPPTOn`, `IsOraclePPTOn`) and completeness -/

example :
    IsPPTOn (encProd encUnary (encProd schnorrGroups.encDesc (encProd encUnary encUnary)))
      (encProd encBits (encProd (encList encBits) (encList encNat)))
      (fun p : ℕ × schnorrGroups.Desc × ℕ × ℕ =>
        schnorrGroups.frostKeyGen p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  schnorrGroups.isPPTOn_frostKeyGen

example :
    IsOraclePPTOn
      (encProd schnorrGroups.encDesc (encProd encUnary (encProd encBits (encProd encBits encBits))))
      encBool (fun p : schnorrGroups.Desc × ℕ × List Bool × List Bool × List Bool =>
        schnorrGroups.frostVerifyWord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
  schnorrGroups.isOraclePPTOn_frostVerifyWord

example {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → schnorrGroups.Desc} {parties threshold width : α → ℕ}
    {pk : α → List Bool} {corrupt shares : α → List ℕ} {reqWord : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc schnorrGroups.encDesc)
    (hp : ComputableInPolyTime parties enc encUnary)
    (ht : ComputableInPolyTime threshold enc encUnary)
    (hw : ComputableInPolyTime width enc encUnary)
    (hpk : ComputableInPolyTime pk enc encBits)
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc (encList encNat))
    (hreq : ComputableInPolyTime reqWord enc encBits) :
    IsOraclePPTOn enc encBits (fun a =>
      schnorrGroups.frostSignSession schnorrDecodableGroups.isElem (n a) (d a)
        (parties a) (threshold a) (width a) (pk a) (corrupt a) (shares a) (reqWord a)) :=
  schnorrGroups.isOraclePPTOn_frostSignSession
    schnorrDecodableGroups.computableInPolyTime_isElem schnorrDecodableGroups.isElem_eq_true_iff
    hn hd hp ht hw hpk hcorr hsh hreq

example {α : Type} {enc : α ↪ List Bool}
    {d : α → schnorrGroups.Desc} {parties threshold : α → ℕ}
    {quorum corrupt shares coeffs : α → List ℕ}
    {pk msg : α → List Bool} {cc : α → List (ℕ × FROSTCommitWord)}
    {hn : α → List (ℕ × ℕ × ℕ)} {rhoNats : α → List ℕ} {cNat dN eN : α → ℕ}
    (hd : ComputableInPolyTime d enc schnorrGroups.encDesc)
    (hp : ComputableInPolyTime parties enc encUnary)
    (ht : ComputableInPolyTime threshold enc encUnary)
    (hq : ComputableInPolyTime quorum enc (encList encNat))
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc (encList encNat))
    (hco : ComputableInPolyTime coeffs enc (encList encNat))
    (hpk : ComputableInPolyTime pk enc encBits) (hmsg : ComputableInPolyTime msg enc encBits)
    (hcc : ComputableInPolyTime cc enc encFROSTCommitMap)
    (hhn : ComputableInPolyTime hn enc (encList (encProd encNat (encProd encNat encNat))))
    (hrho : ComputableInPolyTime rhoNats enc (encList encNat))
    (hc : ComputableInPolyTime cNat enc encNat) (hdn : ComputableInPolyTime dN enc encNat)
    (hen : ComputableInPolyTime eN enc encNat) :
    ComputableInPolyTime (fun a => frostQuorumValid (parties a) (threshold a) (quorum a))
      enc encBool ∧
    ComputableInPolyTime (fun a => evalPolyMod (schnorrGroups.order (d a)) (coeffs a) 1)
      enc encNat ∧
    ComputableInPolyTime (fun a => frostLagrangeWeight (schnorrGroups.order (d a)) (quorum a) 0)
      enc encNat ∧
    ComputableInPolyTime (fun a =>
        schnorrGroups.frostInterpVK (d a) (pk a) (corrupt a) (shares a) 0) enc encBits ∧
    ComputableInPolyTime (fun a => schnorrGroups.frostCommitPair (d a) (dN a) (eN a))
      enc encFROSTCommitWord ∧
    ComputableInPolyTime (fun a =>
        schnorrGroups.frostSimCommitPair (d a) (pk a) (dN a) (eN a) 1 (cNat a))
      enc encFROSTCommitWord ∧
    ComputableInPolyTime (fun a =>
        schnorrGroups.frostBindPayload (d a) (pk a) 0 (msg a) (cc a)) enc encBits ∧
    ComputableInPolyTime (fun a =>
        schnorrGroups.frostSessionReplies (d a) (quorum a) (corrupt a) (shares a)
          (schnorrGroups.frostSessionCommitsB (d a) (quorum a) (corrupt a) (cc a) (hn a))
          (hn a) (rhoNats a) (cNat a)) enc (encList encFROSTShareReply) ∧
    ComputableInPolyTime (fun a =>
        schnorrGroups.frostCorruptCommitsValid schnorrDecodableGroups.isElem (d a) (corrupt a)
          (quorum a) (cc a)) enc encBool := by
  have helem := schnorrDecodableGroups.computableInPolyTime_isElem
  refine ⟨by polytime, by polytime, by polytime, by polytime, by polytime, by polytime,
    by polytime, by polytime, by polytime⟩

private theorem d23_honest_completeness (n width : ℕ) {pk : List Bool} {vks : List (List Bool)}
    {shares : List ℕ}
    (hkey : (pk, vks, shares) ∈
      (ProbComp.eval (schnorrGroups.frostKeyGen n d23 3 2)).support)
    (msg : List Bool) {store : List (List Bool × BitString width)}
    {repliesWord : List Bool} {store' : List (List Bool × BitString width)}
    (hsig : (repliesWord, store') ∈
      (ProbOracleComp.runWith (frostLazyROM width)
        (schnorrGroups.frostSignSession schnorrDecodableGroups.isElem n d23 3 2 width
          pk [] shares (encFROSTSignReq ⟨[0, 2], msg, []⟩)) store).support) :
    ∃ (replies : List FROSTShareReply) (R : schnorrGroups.Carrier d23) (c : BitString width),
      repliesWord = encSilentOption (encList encFROSTShareReply) (some replies) ∧
      store'.lookup (schnorrGroups.frostSigPayload d23 (schnorrGroups.encode d23 R) pk msg) =
        some c ∧
      (∀ r ∈ replies, ∃ rho, schnorrGroups.frostVerifyShareWord d23 r.commit rho
        (frostLagrangeWeight (schnorrGroups.order d23) [0, 2] r.party)
        (ofBits (List.take width (List.ofFn c))) (vks.getD r.party []) r.response = true) ∧
      ProbOracleComp.runWith (frostLazyROM width)
          (schnorrGroups.frostVerifyWord d23 width pk msg
            (schnorrGroups.frostAggregateWord d23 (schnorrGroups.encode d23 R)
              (replies.map FROSTShareReply.response))) store' =
        PMF.pure (true, store') :=
  schnorrGroups.frost_honest_completeness schnorrDecodableGroups.isElem_eq_true_iff
    n d23 3 2 width (by decide) (by decide : 3 < schnorrGroups.order d23)
    hkey (by decide : frostQuorumValid 3 2 [0, 2] = true) msg hsig

private theorem d23_honest_completeness_nonvacuous (n width : ℕ) (msg : List Bool)
    (store : List (List Bool × BitString width)) :
    ∃ (pk : List Bool) (vks : List (List Bool)) (shares : List ℕ)
      (replies : List FROSTShareReply) (R : schnorrGroups.Carrier d23) (c : BitString width)
      (store' : List (List Bool × BitString width)),
      (pk, vks, shares) ∈ (ProbComp.eval (schnorrGroups.frostKeyGen n d23 3 2)).support ∧
      store'.lookup (schnorrGroups.frostSigPayload d23 (schnorrGroups.encode d23 R) pk msg) =
        some c ∧
      ProbOracleComp.runWith (frostLazyROM width)
          (schnorrGroups.frostVerifyWord d23 width pk msg
            (schnorrGroups.frostAggregateWord d23 (schnorrGroups.encode d23 R)
              (replies.map FROSTShareReply.response))) store' =
        PMF.pure (true, store') := by
  obtain ⟨⟨pk, vks, shares⟩, hkey⟩ :=
    (ProbComp.eval (schnorrGroups.frostKeyGen n d23 3 2)).support_nonempty
  obtain ⟨⟨repliesWord, store'⟩, hsig⟩ :=
    (ProbOracleComp.runWith (frostLazyROM width)
      (schnorrGroups.frostSignSession schnorrDecodableGroups.isElem n d23 3 2 width
        pk [] shares (encFROSTSignReq ⟨[0, 2], msg, []⟩)) store).support_nonempty
  obtain ⟨replies, R, c, -, hlook, -, hver⟩ := d23_honest_completeness n width hkey msg hsig
  exact ⟨pk, vks, shares, replies, R, c, store', hkey, hlook, hver⟩

end CslibFrontierTests.Crypto.FROSTScheme
