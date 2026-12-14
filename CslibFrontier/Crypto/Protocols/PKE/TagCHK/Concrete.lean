/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.WordSignature.OneTime.Concrete
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.PKE.TagCHK
public import CslibFrontier.Crypto.Protocols.PKE.TagCHK.Word
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete query bounds and 1-query IND-CCA2 separations for the CHK transform

Complements `CslibFrontier.Crypto.Protocols.PKE.TagCHK` and
`CslibFrontier.Crypto.Protocols.PKE.TagCHK.Word` with concrete query-budget bounds and explicit
`1`-query IND-CCA2 breaks demonstrating necessity of both strong one-time signature unforgeability
and injective verification-key tag encoding:

* **Typed `TagPKE` query budgets (`isQueryBounded_cca2ToSelTag_phase1`,
  `isQueryBounded_cca2ToSelTag_phase2`, `isQueryBounded_cca2ToForger`,
  `cca2Advantage_le_of_queryBounded`)**: `cca2ToSelTag` preserves `(q₁, q₂)` Phase 1/Phase 2
  decryption query budgets, while `S.cca2ToForger encodeVK A` unconditionally makes at most `1`
  signing query regardless of how many decryption queries `A` performs.
* **Word-level concrete query-bounded CHK transfer (`word_indcca2_le_of_queryBounded`)**:
  combines `advantage_cca2Game_word_le`, `isQueryBounded_wordCca2ToSelTag_phase1`,
  `isQueryBounded_wordCca2ToSelTag_phase2`, and `isQueryBounded_wordCca2ToForger` so concrete
  `1`-query `OneTimeSUFCMA` bounds plus `(Q₁, Q₂)`-query `SelTagCCA` bounds transfer directly to
  `Encryption.cca2Game`.
* **`1`-query malleable-OTS IND-CCA2 break (`malleableOtsCca2Adv`)**: when `OTS` admits a
  polynomial-time distinct verifiable signature tweak (breaking `OneTimeSUFCMA` via
  `WordSignatureScheme.tweakOneTimeForger`), a `0`/`1`-query strict oracle-PPT adversary recovers
  the challenge bit with advantage `1` (`not_indcca2_word_of_malleableOTS`), separating `EUFCMA`
  from `OneTimeSUFCMA` inside CHK.
* **`1`-query `encodeVK`-collision IND-CCA2 break (`vkCollisionCca2Adv`)**: when an attacker can
  produce an alternative verifying `(vk', sig')` with `vk' ≠ vk` and
  `encodeVK n vk' = encodeVK n vk`, a `0`/`1`-query strict oracle-PPT adversary recovers the
  challenge bit with advantage `1` (`not_indcca2_word_of_vkCollision`).

## Main definitions

* `Cslib.Crypto.Protocols.TagPKE.encWordParamPair`: canonical encoding for `(n, w₁, w₂)`.
* `Cslib.Crypto.Protocols.TagPKE.malleableOtsCca2Adv`: `0`/`1`-query IND-CCA2 adversary exploiting
  one-time signature malleability.
* `Cslib.Crypto.Protocols.TagPKE.vkCollisionCca2Adv`: `0`/`1`-query IND-CCA2 adversary exploiting
  verification-key tag collisions.

## Main results

* `Cslib.Crypto.Protocols.TagPKE.isQueryBounded_cca2ToSelTag_phase1`,
  `Cslib.Crypto.Protocols.TagPKE.isQueryBounded_cca2ToSelTag_phase2`,
  `Cslib.Crypto.Protocols.TagPKE.isQueryBounded_cca2ToForger`,
  `Cslib.Crypto.Protocols.TagPKE.cca2Advantage_le_of_queryBounded`: typed concrete query-budget
  bounds for `TagPKE.cca2ToSelTag` and `TagPKE.cca2ToForger`.
* `Cslib.Crypto.Protocols.TagPKE.word_indcca2_le_of_queryBounded`: concrete `(Q₁, Q₂)`-query
  word-level CHK IND-CCA2 advantage bound (with `1`-query `OTS` assumption).
* `Cslib.Crypto.Protocols.TagPKE.advantage_cca2Game_malleableOtsCca2Adv_eq_one`,
  `Cslib.Crypto.Protocols.TagPKE.not_indcca2_word_of_malleableOTS`: `1`-query IND-CCA2 break from
  one-time signature malleability.
* `Cslib.Crypto.Protocols.TagPKE.advantage_cca2Game_vkCollisionCca2Adv_eq_one`,
  `Cslib.Crypto.Protocols.TagPKE.not_indcca2_word_of_vkCollision`: `1`-query IND-CCA2 break from
  non-injective `encodeVK`.

## References

* [R. Canetti, S. Halevi, J. Katz, *Chosen-Ciphertext Security from Identity-Based
  Encryption*][CanettiHaleviKatz2004], EUROCRYPT 2004, LNCS 3027, Section 3, Theorem 1.
* [E. Kiltz, *Chosen-Ciphertext Security from Tag-Based Encryption*][Kiltz2006], TCC 2006,
  LNCS 3876, Section 4.1, Theorem 4.1.
-/

public section

namespace Cslib.Crypto.Protocols.TagPKE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Typed `TagPKE` query bounds and concrete advantage transfer -/

section Typed

variable {PK SK Tag Ct VK OTSK Sig : Type}

private theorem isQueryBounded_typedSimO [DecidableEq VK]
    {OTS : Signature.Scheme VK OTSK Ct Sig} (encodeVK : VK → Tag) (vk : VK)
    (c : CHKCiphertext VK Ct Sig) :
    ((if c.vk = vk then pure none
      else if OTS.verify c.vk c.ct c.sig then ProbOracleComp.query (encodeVK c.vk, c.ct)
      else pure none :
        ProbOracleComp (fun _ : Tag × Ct => Option Bool) (Option Bool))).IsQueryBounded 1 := by
  split_ifs
  · exact .pure _ 1
  · exact ProbOracleComp.IsQueryBounded.query _
  · exact .pure _ 1

/-- Phase 1 of `TagPKE.cca2ToSelTag` preserves `A.phase1`'s decryption query budget. -/
theorem isQueryBounded_cca2ToSelTag_phase1 [DecidableEq VK]
    {OTS : Signature.Scheme VK OTSK Ct Sig} (encodeVK : VK → Tag)
    (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig))
    {q₁ : ℕ} (st : (VK × OTSK) × Option A.St) (pk : PK)
    (hq : (A.phase1 pk).IsQueryBounded q₁) :
    ((cca2ToSelTag (OTS := OTS) encodeVK A).phase1 st pk).IsQueryBounded q₁ :=
  (ProbOracleComp.IsQueryBounded.simulate (isQueryBounded_typedSimO (OTS := OTS) encodeVK st.1.1)
    hq).bind_zero_right fun _ => .pure _ 0

/-- Phase 2 of `TagPKE.cca2ToSelTag` preserves `A.phase2`'s decryption query budget. -/
theorem isQueryBounded_cca2ToSelTag_phase2 [DecidableEq VK]
    {OTS : Signature.Scheme VK OTSK Ct Sig} (encodeVK : VK → Tag)
    (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig))
    {q₂ : ℕ} (st : (VK × OTSK) × Option A.St) (ct : Ct)
    (hq : ∀ st1 c, (A.phase2 st1 c).IsQueryBounded q₂) :
    ((cca2ToSelTag (OTS := OTS) encodeVK A).phase2 st ct).IsQueryBounded q₂ := by
  rcases st with ⟨⟨vk, skOts⟩, _ | st1⟩
  · exact .pure _ q₂
  · refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
    exact ProbOracleComp.IsQueryBounded.simulate
      (isQueryBounded_typedSimO (OTS := OTS) encodeVK vk) (hq st1 _)

/-- `TagPKE.cca2ToForger` makes at most `1` signing query unconditionally (`0` queries when Phase 1
already latches a forgery, and `1` challenge signing query otherwise). -/
theorem isQueryBounded_cca2ToForger [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) (vk : VK) :
    (S.cca2ToForger (OTS := OTS) encodeVK A vk).IsQueryBounded 1 := by
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun hit1 => ?_
  rcases hit1 with ⟨st1, _ | pair⟩
  · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
    refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
    exact ProbOracleComp.isCostBounded_sample_bind fun hit2 => by
      rcases hit2 with ⟨_, _ | _⟩ <;> exact .pure _ 0
  · exact .pure _ 1

/-- Concrete typed CHK IND-CCA2 bound for `(q₁, q₂)`-bounded `BitCCA2Adversary` instances given a
`(q₁, q₂)`-bounded `SelTagAdversary` error `εSel` and a `1`-query `Signature.Forger` error
`εOts`. -/
theorem cca2Advantage_le_of_queryBounded [DecidableEq Tag] [DecidableEq VK] [DecidableEq Ct]
    [DecidableEq Sig] [Inhabited Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (henc : Function.Injective encodeVK)
    (q₁ q₂ : ℕ) (εSel εOts : ℝ≥0)
    (hSel : ∀ B : SelTagAdversary PK Tag Ct,
      (∀ st pk, (B.phase1 st pk).IsQueryBounded q₁) →
      (∀ st ct, (B.phase2 st ct).IsQueryBounded q₂) →
      S.selTagAdvantage B ≤ εSel)
    (hOts : ∀ F : Signature.Forger VK Ct Sig,
      (∀ vk, (F vk).IsQueryBounded 1) →
      (OTS.oneTimeSufCmaExperiment F).succProbability ≤ εOts)
    (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig))
    (hq₁ : ∀ pk, (A.phase1 pk).IsQueryBounded q₁)
    (hq₂ : ∀ st1 c, (A.phase2 st1 c).IsQueryBounded q₂) :
    S.cca2Advantage (OTS := OTS) encodeVK A ≤ εSel + εOts := by
  refine (S.cca2Advantage_le (OTS := OTS) encodeVK henc A).trans (add_le_add ?_ ?_)
  · exact hSel (cca2ToSelTag (OTS := OTS) encodeVK A)
      (fun st pk => isQueryBounded_cca2ToSelTag_phase1 encodeVK A st pk (hq₁ pk))
      (fun st ct => isQueryBounded_cca2ToSelTag_phase2 encodeVK A st ct hq₂)
  · exact hOts (S.cca2ToForger (OTS := OTS) encodeVK A)
      (isQueryBounded_cca2ToForger S encodeVK A)

end Typed

/-! ### Word-level concrete `(Q₁, Q₂)`-query IND-CCA2 transfer -/

/-- Concrete word-level CHK IND-CCA2 advantage bound for `(Q₁, Q₂)`-query `Encryption.CCA2Adversary`
programs: combines `advantage_cca2Game_word_le` with `isQueryBounded_wordCca2ToSelTag_phase1`,
`isQueryBounded_wordCca2ToSelTag_phase2`, and the unconditional `1`-query bound
`isQueryBounded_wordCca2ToForger`. -/
theorem word_indcca2_le_of_queryBounded {T : WordTagPKE} {OTS : WordSignatureScheme}
    {encodeVK : ℕ → List Bool → List Bool} {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ∀ n, ∀ keys ∈ (ProbComp.eval (OTS.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (OTS.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length)
    (hencodeVK_inj : ∀ n, Function.Injective (encodeVK n))
    (Q₁ Q₂ : ℕ → ℕ) (εSel : ℕ → ℕ → ℕ → ℝ≥0) (εOts : ℕ → ℝ≥0)
    (hSel : ∀ n (B : WordSelTagAdversary),
      (∀ st pk, (B.phase1 n st pk).IsQueryBounded (Q₁ n)) →
      (∀ st ct, (B.phase2 n st ct).IsQueryBounded (Q₂ n)) →
      Game.guessingAdvantage (ProbComp.eval (T.selTagGame B n)) ≤ εSel n (Q₁ n) (Q₂ n))
    (hOts : ∀ n (F : Forger), (∀ vk, (F n vk).IsQueryBounded 1) →
      Game.succProbability (ProbComp.eval (OTS.sufOneTimeGame F n)) ≤ εOts n)
    (A : Encryption.CCA2Adversary) (hQ : A.IsQueryBounded Q₁ Q₂) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
          (wordDecrypt T OTS encodeVK) A false n))
        (ProbComp.eval (Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
          (wordDecrypt T OTS encodeVK) A true n)) ≤
      2 * (εSel n (Q₁ n) (Q₂ n) + εOts n) := by
  refine (advantage_cca2Game_word_le hsigBound hencodeVK_inj A n).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le
  · exact hSel n (wordCca2ToSelTag OTS encodeVK A)
      (fun st pk => isQueryBounded_wordCca2ToSelTag_phase1 OTS encodeVK A (hQ.1 n pk))
      (fun st ct => isQueryBounded_wordCca2ToSelTag_phase2 OTS encodeVK A st ct (hQ.2 n))
  · exact hOts n (wordCca2ToForger T OTS encodeVK sigBound A)
      (fun vk => isQueryBounded_wordCca2ToForger T OTS encodeVK sigBound A n vk)

/-! ### `1`-query IND-CCA2 break from one-time signature malleability -/

/-- Canonical polynomial-time encoding for unary security parameter paired with two bit words
`(n, w₁, w₂)`, used for word-level adversary tweaks `(n, vk, sig)` and `(n, vk, ct)`. -/
abbrev encWordParamPair : (ℕ × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

/-- A `0`/`1`-query bit 1CCA adversary exploiting signature malleability in CHK ciphertexts: chooses
`(false, true)` with `0` Phase-1 queries, then extracts `(vk, ct, sig)` from the challenge word,
queries Phase-2 decryption once on `delimit vk ++ (delimit ct ++ tweak n vk sig)`, and tests
whether the reply decodes to `some true`. -/
@[expose] def malleableOtsCca2Adv
    (tweak : ℕ → List Bool → List Bool → List Bool) : Encryption.CCA2Adversary where
  choose _ _ := pure { msg₀ := false, msg₁ := true, state := [] }
  guess n _ cWord := do
    let r₁ := dropDelimited cWord
    let vk := undelimit cWord
    let ct := undelimit r₁
    let sig := dropDelimited r₁
    let reply ← List.take 2 <$>
      ProbOracleComp.query ((), delimit vk ++ (delimit ct ++ tweak n vk sig))
    return (reply == encSilentOption encBool (some true))

/-- `malleableOtsCca2Adv` makes `0` Phase-1 queries and `1` Phase-2 query. -/
theorem isQueryBounded_malleableOtsCca2Adv
    (tweak : ℕ → List Bool → List Bool → List Bool) :
    (malleableOtsCca2Adv tweak).IsQueryBounded (fun _ => 0) (fun _ => 1) := by
  refine ⟨fun _ _ => .pure _ 0, fun _ _ _ => ?_⟩
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query _)).bind fun _ => .pure _ 0

/-- `malleableOtsCca2Adv` is uniformly strict oracle PPT whenever `tweak` is polynomial-time
computable. -/
theorem isPPT_malleableOtsCca2Adv
    {tweak : ℕ → List Bool → List Bool → List Bool}
    (htweak : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => tweak p.1 p.2.1 p.2.2)
      encWordParamPair encBits) :
    (malleableOtsCca2Adv tweak).IsPPT where
  choose := by realize_ppt [malleableOtsCca2Adv]
  guess := by
    have := ComputableInPolyTime.delimit
    have := ComputableInPolyTime.undelimit
    have := ComputableInPolyTime.dropDelimited
    realize_ppt [malleableOtsCca2Adv]

private theorem eval_guess_oneQuery_eq_pure (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (n : ℕ) (k kOts : List Bool × List Bool)
    (ct sig qVk qSig : List Bool) (bit : Bool)
    (hqne : (delimit qVk ++ (delimit ct ++ qSig) ==
      delimit kOts.1 ++ (delimit ct ++ sig)) = false)
    (hv : OTS.verify qVk ct qSig = true)
    (hdec : T.decrypt n k.2 k.1 (encodeVK n qVk) ct = some bit) :
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (Encryption.cca2Phase2Oracle encBool (wordDecrypt T OTS encodeVK) n (delimit k.2 ++ k.1)
          (delimit kOts.1 ++ (delimit ct ++ sig))))
      (do
        let reply ← List.take 2 <$>
          ProbOracleComp.query ((), delimit qVk ++ (delimit ct ++ qSig))
        return (reply == encSilentOption encBool (some true)))).run ())).bind
      (fun a => PMF.pure a.1) = PMF.pure bit := by
  have hlen : (encSilentOption encBool (some bit)).length ≤ 2 := by cases bit <;> simp [encBool]
  simp only [ProbOracleComp.query, OracleComp.interpret_bind, OracleComp.interpret_map,
    OracleComp.interpret_query, OracleComp.interpret_pure, OracleComp.sumHandler, StateT.run_bind,
    StateT.run_map, StateT.run_pure]
  dsimp only [Encryption.cca2Phase2Oracle, StateT.run]
  simp only [hqne, Bool.false_eq_true, ↓reduceIte, wordDecrypt, undelimit_delimit_append,
    dropDelimited_delimit_append, beq_self_eq_true, hv, Bool.and_self, hdec, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, Function.comp_def, PMF.bind_map, PMF.pure_bind,
    List.take_of_length_le hlen]
  cases bit <;> simp [encBool]

private theorem eval_cca2Game_malleableOtsCca2Adv (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) (n : ℕ)
    (hT : T.Correct)
    (htweak : ∀ keys ∈ (ProbComp.eval (T.keyGen n)).support,
      ∀ kOts ∈ (ProbComp.eval (OTS.keyGen n)).support,
      ∀ bit : Bool, ∀ ct ∈ (ProbComp.eval (T.encrypt n keys.1 (encodeVK n kOts.1) bit)).support,
      ∀ sig ∈ (ProbComp.eval (OTS.sign kOts.2 ct)).support,
        tweak n kOts.1 sig ≠ sig ∧
          OTS.verify kOts.1 ct (tweak n kOts.1 sig) = true)
    (bit : Bool) :
    ProbComp.eval (Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
      (wordDecrypt T OTS encodeVK) (malleableOtsCca2Adv tweak) bit n) = PMF.pure bit := by
  simp only [Encryption.cca2Game, Encryption.cca2GameOn, wordKeyGen, wordEncrypt,
    malleableOtsCca2Adv, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  rw [PMF.mem_support_bind_iff] at hkeys
  obtain ⟨k, hk, hkeq⟩ := hkeys
  rw [PMF.mem_support_pure_iff] at hkeq
  subst hkeq
  simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, ↓reduceIte]
  refine PMF.bind_eq_pure_of_forall_mem_support fun kOts hkOts => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun sig hsig => ?_
  have hct' : ct ∈ (ProbComp.eval (T.encrypt n k.1 (encodeVK n kOts.1) bit)).support := by
    cases bit <;> exact hct
  obtain ⟨hne, hv⟩ := htweak k hk kOts hkOts bit ct hct' sig hsig
  have hdec : T.decrypt n k.2 k.1 (encodeVK n kOts.1) ct = some bit :=
    hT n k hk (encodeVK n kOts.1) bit ct hct'
  have hqne :
      (delimit kOts.1 ++ (delimit ct ++ tweak n kOts.1 sig) ==
        delimit kOts.1 ++ (delimit ct ++ sig)) = false :=
    beq_false_of_ne fun h => hne (List.append_cancel_left (List.append_cancel_left h))
  simpa only [undelimit_delimit_append, dropDelimited_delimit_append] using
    eval_guess_oneQuery_eq_pure T OTS encodeVK n k kOts ct sig kOts.1 (tweak n kOts.1 sig) bit
      hqne hv hdec

/-- Under correct `T` and malleable `OTS` at `n`, `malleableOtsCca2Adv` achieves word-level CHK
IND-CCA2 advantage `1` with `0` Phase-1 queries and `1` Phase-2 query. -/
theorem advantage_cca2Game_malleableOtsCca2Adv_eq_one (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) (n : ℕ)
    (hT : T.Correct)
    (htweak : ∀ keys ∈ (ProbComp.eval (T.keyGen n)).support,
      ∀ kOts ∈ (ProbComp.eval (OTS.keyGen n)).support,
      ∀ bit : Bool, ∀ ct ∈ (ProbComp.eval (T.encrypt n keys.1 (encodeVK n kOts.1) bit)).support,
      ∀ sig ∈ (ProbComp.eval (OTS.sign kOts.2 ct)).support,
        tweak n kOts.1 sig ≠ sig ∧
          OTS.verify kOts.1 ct (tweak n kOts.1 sig) = true) :
    Game.advantage
        (ProbComp.eval (Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
          (wordDecrypt T OTS encodeVK) (malleableOtsCca2Adv tweak) false n))
        (ProbComp.eval (Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
          (wordDecrypt T OTS encodeVK) (malleableOtsCca2Adv tweak) true n)) = 1 := by
  rw [eval_cca2Game_malleableOtsCca2Adv T OTS encodeVK tweak n hT htweak false,
    eval_cca2Game_malleableOtsCca2Adv T OTS encodeVK tweak n hT htweak true]
  simp [Game.advantage, Game.succProbability]

/-- Word-level CHK cannot satisfy `Encryption.INDCCA2` when `OTS` admits a polynomial-time
computable verifiable signature tweak frequently across `n`. -/
theorem not_indcca2_word_of_malleableOTS (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool)
    {tweak : ℕ → List Bool → List Bool → List Bool}
    (hT : T.Correct)
    (htweakPoly : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => tweak p.1 p.2.1 p.2.2)
      encWordParamPair encBits)
    (htweak : ∃ᶠ n in Filter.atTop,
      ∀ keys ∈ (ProbComp.eval (T.keyGen n)).support,
      ∀ kOts ∈ (ProbComp.eval (OTS.keyGen n)).support,
      ∀ bit : Bool, ∀ ct ∈ (ProbComp.eval (T.encrypt n keys.1 (encodeVK n kOts.1) bit)).support,
      ∀ sig ∈ (ProbComp.eval (OTS.sign kOts.2 ct)).support,
        tweak n kOts.1 sig ≠ sig ∧
          OTS.verify kOts.1 ct (tweak n kOts.1 sig) = true) :
    ¬ Encryption.INDCCA2 (wordKeyGen T) (wordEncrypt T OTS encodeVK)
      (wordDecrypt T OTS encodeVK) := by
  intro hcca
  refine not_negligible_of_frequently_ge (c := 1) one_ne_zero ?_
    (hcca (malleableOtsCca2Adv tweak) (isPPT_malleableOtsCca2Adv htweakPoly))
  exact htweak.mono fun n hn =>
    (advantage_cca2Game_malleableOtsCca2Adv_eq_one T OTS encodeVK tweak n hT hn).ge

/-! ### `1`-query IND-CCA2 break from non-injective `encodeVK` -/

/-- A `0`/`1`-query bit 1CCA adversary exploiting non-injective `encodeVK`: chooses `(false, true)`
with `0` Phase-1 queries, computes `(vk', sig') := alt n vk ct` colliding on `encodeVK n vk' =
encodeVK n vk` with `vk' ≠ vk` and accepting `OTS.verify vk' ct sig' = true`, and queries
Phase-2 decryption once on `delimit vk' ++ (delimit ct ++ sig')`. -/
@[expose] def vkCollisionCca2Adv
    (alt : ℕ → List Bool → List Bool → List Bool × List Bool) :
    Encryption.CCA2Adversary where
  choose _ _ := pure { msg₀ := false, msg₁ := true, state := [] }
  guess n _ cWord := do
    let r₁ := dropDelimited cWord
    let vk := undelimit cWord
    let ct := undelimit r₁
    let p := alt n vk ct
    let reply ← List.take 2 <$>
      ProbOracleComp.query ((), delimit p.1 ++ (delimit ct ++ p.2))
    return (reply == encSilentOption encBool (some true))

/-- `vkCollisionCca2Adv` makes `0` Phase-1 queries and `1` Phase-2 query. -/
theorem isQueryBounded_vkCollisionCca2Adv
    (alt : ℕ → List Bool → List Bool → List Bool × List Bool) :
    (vkCollisionCca2Adv alt).IsQueryBounded (fun _ => 0) (fun _ => 1) := by
  refine ⟨fun _ _ => .pure _ 0, fun _ _ _ => ?_⟩
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query _)).bind fun _ => .pure _ 0

/-- `vkCollisionCca2Adv` is uniformly strict oracle PPT whenever `alt` is polynomial-time
computable. -/
theorem isPPT_vkCollisionCca2Adv
    {alt : ℕ → List Bool → List Bool → List Bool × List Bool}
    (halt : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => alt p.1 p.2.1 p.2.2)
      encWordParamPair (encProd encBits encBits)) :
    (vkCollisionCca2Adv alt).IsPPT where
  choose := by realize_ppt [vkCollisionCca2Adv]
  guess := by
    have := ComputableInPolyTime.delimit
    have := ComputableInPolyTime.undelimit
    have := ComputableInPolyTime.dropDelimited
    realize_ppt [vkCollisionCca2Adv]

private theorem eval_cca2Game_vkCollisionCca2Adv (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool)
    (alt : ℕ → List Bool → List Bool → List Bool × List Bool) (n : ℕ)
    (hT : T.Correct)
    (halt : ∀ keys ∈ (ProbComp.eval (T.keyGen n)).support,
      ∀ kOts ∈ (ProbComp.eval (OTS.keyGen n)).support,
      ∀ bit : Bool, ∀ ct ∈ (ProbComp.eval (T.encrypt n keys.1 (encodeVK n kOts.1) bit)).support,
        (alt n kOts.1 ct).1 ≠ kOts.1 ∧
          encodeVK n (alt n kOts.1 ct).1 = encodeVK n kOts.1 ∧
          OTS.verify (alt n kOts.1 ct).1 ct (alt n kOts.1 ct).2 = true)
    (bit : Bool) :
    ProbComp.eval (Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
      (wordDecrypt T OTS encodeVK) (vkCollisionCca2Adv alt) bit n) = PMF.pure bit := by
  simp only [Encryption.cca2Game, Encryption.cca2GameOn, wordKeyGen, wordEncrypt,
    vkCollisionCca2Adv, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  rw [PMF.mem_support_bind_iff] at hkeys
  obtain ⟨k, hk, hkeq⟩ := hkeys
  rw [PMF.mem_support_pure_iff] at hkeq
  subst hkeq
  simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, ↓reduceIte]
  refine PMF.bind_eq_pure_of_forall_mem_support fun kOts hkOts => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun sig _ => ?_
  have hct' : ct ∈ (ProbComp.eval (T.encrypt n k.1 (encodeVK n kOts.1) bit)).support := by
    cases bit <;> exact hct
  obtain ⟨hne, henc, hv⟩ := halt k hk kOts hkOts bit ct hct'
  have hdec : T.decrypt n k.2 k.1 (encodeVK n (alt n kOts.1 ct).1) ct = some bit := by
    rw [henc]
    exact hT n k hk (encodeVK n kOts.1) bit ct hct'
  have hqne :
      (delimit (alt n kOts.1 ct).1 ++ (delimit ct ++ (alt n kOts.1 ct).2) ==
        delimit kOts.1 ++ (delimit ct ++ sig)) = false :=
    beq_false_of_ne fun h => hne (by
      have := congrArg undelimit h
      simpa [undelimit_delimit_append] using this)
  simpa only [undelimit_delimit_append, dropDelimited_delimit_append] using
    eval_guess_oneQuery_eq_pure T OTS encodeVK n k kOts ct sig
      (alt n kOts.1 ct).1 (alt n kOts.1 ct).2 bit hqne hv hdec

/-- Under correct `T` and an efficiently computable colliding tag `(vk', sig')` at `n`,
`vkCollisionCca2Adv` achieves word-level CHK IND-CCA2 advantage `1` in `1` decryption query. -/
theorem advantage_cca2Game_vkCollisionCca2Adv_eq_one (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool)
    (alt : ℕ → List Bool → List Bool → List Bool × List Bool) (n : ℕ)
    (hT : T.Correct)
    (halt : ∀ keys ∈ (ProbComp.eval (T.keyGen n)).support,
      ∀ kOts ∈ (ProbComp.eval (OTS.keyGen n)).support,
      ∀ bit : Bool, ∀ ct ∈ (ProbComp.eval (T.encrypt n keys.1 (encodeVK n kOts.1) bit)).support,
        (alt n kOts.1 ct).1 ≠ kOts.1 ∧
          encodeVK n (alt n kOts.1 ct).1 = encodeVK n kOts.1 ∧
          OTS.verify (alt n kOts.1 ct).1 ct (alt n kOts.1 ct).2 = true) :
    Game.advantage
        (ProbComp.eval (Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
          (wordDecrypt T OTS encodeVK) (vkCollisionCca2Adv alt) false n))
        (ProbComp.eval (Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
          (wordDecrypt T OTS encodeVK) (vkCollisionCca2Adv alt) true n)) = 1 := by
  rw [eval_cca2Game_vkCollisionCca2Adv T OTS encodeVK alt n hT halt false,
    eval_cca2Game_vkCollisionCca2Adv T OTS encodeVK alt n hT halt true]
  simp [Game.advantage, Game.succProbability]

/-- Word-level CHK cannot satisfy `Encryption.INDCCA2` when an attacker can efficiently produce a
verifying alternative `(vk', sig')` colliding with `encodeVK n vk` frequently across `n`. -/
theorem not_indcca2_word_of_vkCollision (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool)
    {alt : ℕ → List Bool → List Bool → List Bool × List Bool}
    (hT : T.Correct)
    (haltPoly : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => alt p.1 p.2.1 p.2.2)
      encWordParamPair (encProd encBits encBits))
    (halt : ∃ᶠ n in Filter.atTop,
      ∀ keys ∈ (ProbComp.eval (T.keyGen n)).support,
      ∀ kOts ∈ (ProbComp.eval (OTS.keyGen n)).support,
      ∀ bit : Bool, ∀ ct ∈ (ProbComp.eval (T.encrypt n keys.1 (encodeVK n kOts.1) bit)).support,
        (alt n kOts.1 ct).1 ≠ kOts.1 ∧
          encodeVK n (alt n kOts.1 ct).1 = encodeVK n kOts.1 ∧
          OTS.verify (alt n kOts.1 ct).1 ct (alt n kOts.1 ct).2 = true) :
    ¬ Encryption.INDCCA2 (wordKeyGen T) (wordEncrypt T OTS encodeVK)
      (wordDecrypt T OTS encodeVK) := by
  intro hcca
  refine not_negligible_of_frequently_ge (c := 1) one_ne_zero ?_
    (hcca (vkCollisionCca2Adv alt) (isPPT_vkCollisionCca2Adv haltPoly))
  exact halt.mono fun n hn =>
    (advantage_cca2Game_vkCollisionCca2Adv_eq_one T OTS encodeVK alt n hT hn).ge

end Cslib.Crypto.Protocols.TagPKE
