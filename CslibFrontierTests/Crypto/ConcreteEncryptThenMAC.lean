/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.RandomOracle
import CslibFrontier.Languages.Probabilistic.Sum.Lift
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete Boundary and Information-Theoretic Tests for Encrypt-then-MAC

Exercises `CslibFrontier/Crypto/Computational/Encryption/EncryptThenMAC/Concrete.lean` as a
`module` client without exported declarations:

* **Information-theoretic one-time Encrypt-then-MAC (`oneTime_etm_it_security_128`):**
  Constructs a uniform one-time pad cipher `otpCipher` and one-time MAC `secretKeyTagMAC`, and
  instantiates `oneTimeINDCPAQueries_encryptThenMAC` (`= 0`) and
  `oneTimeINTCTXTQueries_encryptThenMAC` (`≤ 1 / 2 ^ 128` for `0`-query forgers, discharging
  `tagBound` internally).
* **Resource-parametric reduction step (`etm_intctxtWithin_custom_reduction_check`):** Exercises
  `intctxtWithin_encryptThenMAC_of_reduction_le` across a custom resource family `(Within, mapRes)`
  at `n = 128`.
* **Positive-encryption / zero-decryption query boundary (`etm_cca_posEnc_zeroDec_boundary`):**
  Witnesses a concrete `1`-encryption-query, `0`-decryption-query adversary `oneEncZeroDecAdv`
  satisfying `SymmetricCipher.IsDecryptionQueryBounded (oneEncZeroDecAdv n []) 0` while violating
  `(oneEncZeroDecAdv n []).IsQueryBounded 0`, eliminating the decryption term in
  `advantage_ccaGame_encryptThenMAC_le`.
* **1-query XOR-PRF transfer and non-empty `aux` (`prfCipher_oneQuery_xor_and_cpaToPrf_aux`):**
  Proves `1`-query information-theoretic PRF indistinguishability for `xorFamily`, applies
  `indcpaWithin_prfCipher_of_reduction_le` at `n = 128, q = 1` (`≤ 2 / 2 ^ 128`), and checks
  `isQueryBounded_cpaToPrfDistinguisher` on non-empty auxiliary input `[true, false]`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteEncryptThenMAC

open Cslib Cslib.Crypto Cslib.Probability ProbOracleComp Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Shared Zero-Query Interpreter Invariance and IT Primitives -/

private theorem eval_interpret_zero_independent {ι σ₁ σ₂ α : Type}
    (o₁ : ι × List Bool → StateT σ₁ ProbComp (List Bool))
    (o₂ : ι × List Bool → StateT σ₂ ProbComp (List Bool))
    (c : WordOracleComp ι α) {r : ℕ} (hr : r = 0) (hc : c.IsQueryBounded r)
    (s₁ : σ₁) (s₂ : σ₂) :
    PMF.map Prod.fst ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) o₁) c).run s₁).eval =
    PMF.map Prod.fst ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) o₂) c).run s₂).eval := by
  induction hc generalizing s₁ s₂ with
  | pure _ _ => simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure,
      PMF.pure_map]
  | liftBind q cont m hm ih =>
    cases q with
    | inl k =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        ProbComp.eval_bind, PMF.map_bind, OracleComp.sumHandler, StateT.run_lift,
        ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      exact congrArg (PMF.bind _) (funext fun b =>
        ih b (by simp only [Sum.elim_inl, add_zero] at hr; exact hr) s₁ s₂)
    | inr _ =>
      simp only [Sum.elim_inr] at hr
      omega

private theorem eval_interpret_zero_independent_state {ι σ α : Type}
    (o₁ o₂ : ι × List Bool → StateT σ ProbComp (List Bool)) (c : WordOracleComp ι α)
    {r : ℕ} (hr : r = 0) (hc : c.IsQueryBounded r) (s : σ) :
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) o₁) c).run s).eval =
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) o₂) c).run s).eval := by
  induction hc generalizing s with
  | pure _ _ => rfl
  | liftBind q cont m hm ih =>
    cases q with
    | inl k =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        ProbComp.eval_bind, OracleComp.sumHandler, StateT.run_lift, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind]
      exact congrArg (PMF.bind _) (funext fun b =>
        ih b (by simp only [Sum.elim_inl, add_zero] at hr; exact hr) s)
    | inr _ =>
      simp only [Sum.elim_inr] at hr
      omega

private noncomputable def otpCipher : SymmetricCipher where
  keyGen n := BitString.sampleList n
  encrypt _ k msg := pure (List.zipWith Bool.xor k msg)
  decrypt _ k ct := some (List.zipWith Bool.xor k ct)
  keyGen_ppt := ComputableInPolyTime.sampleList (ComputableInPolyTime.id' (encIn := encUnary))
  encrypt_ppt :=
    (ComputableInPolyTime.bitsZipWithInput Bool.xor (by fun_prop) (by fun_prop)).isPPTOn
  decrypt_polyTime :=
    (ComputableInPolyTime.optionSome encBits).comp
      (ComputableInPolyTime.bitsZipWithInput Bool.xor (by fun_prop) (by fun_prop))
  decrypt_encrypt n k hk msg hmsg ct hct := by
    change k ∈ (ProbComp.eval (BitString.sampleList n)).support at hk
    rw [BitString.eval_sampleList] at hk
    have hkLen : k.length = n := BitString.length_of_mem_support_uniformList hk
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    simp [BitString.zipWith_xor_self_left k msg (hkLen.trans hmsg.symm)]

private theorem otpCipher_keyGen (n : ℕ) : otpCipher.keyGen n = BitString.sampleList n := rfl

private theorem otpCipher_encrypt (n : ℕ) (k msg : List Bool) :
    otpCipher.encrypt n k msg = pure (List.zipWith Bool.xor k msg) := rfl

private theorem otpCipher_ctLen (n : ℕ) : otpCipher.CiphertextLength n n := by
  intro k hk msg hmsg ct hct
  change k ∈ (ProbComp.eval (BitString.sampleList n)).support at hk
  rw [BitString.eval_sampleList] at hk
  have hkLen : k.length = n := BitString.length_of_mem_support_uniformList hk
  change ct ∈ (ProbComp.eval (pure (List.zipWith Bool.xor k msg))).support at hct
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  simp [hkLen, hmsg]

private noncomputable def secretKeyTagMAC : MACScheme where
  keyGen n := BitString.sampleList n
  sign sk _ := pure sk
  verify sk _ tag := tag == sk
  keyGen_ppt := ComputableInPolyTime.sampleList (ComputableInPolyTime.id' (encIn := encUnary))
  sign_ppt := (ComputableInPolyTime.fst encBits encBits).isPPTOn
  verify_polyTime := ComputableInPolyTime.beq (encB := encBits) (by fun_prop) (by fun_prop)
  verify_sign _ _ _ _ _ _ htag := by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    simp [htag]

private theorem secretKeyTagMAC_keyGen (n : ℕ) :
    secretKeyTagMAC.keyGen n = BitString.sampleList n := rfl

private theorem secretKeyTagMAC_msgLen (n : ℕ) : secretKeyTagMAC.msgLen n = n := rfl

private theorem secretKeyTagMAC_verify (sk msg tag : List Bool) :
    secretKeyTagMAC.verify sk msg tag = (tag == sk) := rfl

private theorem otpCipher_cpaOneTime_run_true {α : Type} (n : ℕ) (k : List Bool) (bit : Bool)
    (c : WordOracleComp Unit α) {q : ℕ} (hc : c.IsQueryBounded q) :
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (otpCipher.oneTimeCPAEncryptionOracle n k bit)) c).run true).eval =
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (fun _ _ => pure ([], true))) c).run true).eval := by
  induction hc with
  | pure _ _ => rfl
  | liftBind q cont m hm ih =>
    cases q with
    | inl r =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        ProbComp.eval_bind, OracleComp.sumHandler, StateT.run_lift, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind]
      exact congrArg (PMF.bind _) (funext fun x => ih x)
    | inr req =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        ProbComp.eval_bind, OracleComp.sumHandler]
      simp only [StateT.run, SymmetricCipher.oneTimeCPAEncryptionOracle, Bool.not_true,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
      exact ih []

private theorem otpCipher_cpaOneTime_interpret_eq (n : ℕ) {α : Type} {q : ℕ}
    (c : WordOracleComp Unit α) (hc : c.IsQueryBounded q) :
    (BitString.uniformList n).bind (fun k => ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (otpCipher.oneTimeCPAEncryptionOracle n k false)) c).run false).eval) =
    (BitString.uniformList n).bind (fun k => ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (otpCipher.oneTimeCPAEncryptionOracle n k true)) c).run false).eval) := by
  let dummyTrue : Unit × List Bool → StateT Bool ProbComp (List Bool) := fun _ _ => pure ([], true)
  induction hc with
  | pure _ _ => rfl
  | liftBind q cont m hm ih =>
    cases q with
    | inl r =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        ProbComp.eval_bind, OracleComp.sumHandler, StateT.run_lift, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind]
      rw [PMF.bind_comm, PMF.bind_comm (BitString.uniformList n)]
      exact congrArg (PMF.bind _) (funext fun x => ih x)
    | inr req =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        ProbComp.eval_bind, OracleComp.sumHandler]
      simp only [StateT.run, SymmetricCipher.oneTimeCPAEncryptionOracle, Bool.not_false,
        Bool.true_and]
      by_cases hvalid : ((undelimit req.2).length == n) && ((dropDelimited req.2).length == n)
      · simp only [hvalid, ↓reduceIte, otpCipher_encrypt, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.pure_bind]
        have hd (bit : Bool) (msg : List Bool) (hmsg : msg.length = n) :
            (BitString.uniformList n).bind (fun k => (OracleComp.interpret
              (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                (otpCipher.oneTimeCPAEncryptionOracle n k bit))
              (cont (List.zipWith Bool.xor k msg)) true).eval) =
            (BitString.uniformList n).bind (fun ct => ((OracleComp.interpret
              (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) dummyTrue)
              (cont ct)).run true).eval) := by
          trans ((BitString.uniformList n).map (fun k => List.zipWith Bool.xor k msg)).bind
              (fun ct => ((OracleComp.interpret
                (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) dummyTrue)
                (cont ct)).run true).eval)
          · rw [PMF.bind_map]
            refine congrArg (PMF.bind _) (funext fun k => ?_)
            simpa only [StateT.run, Function.comp_def] using
              otpCipher_cpaOneTime_run_true n k bit (cont _) (hm _)
          · rw [← hmsg, BitString.uniformList_map_zipWith_xor]
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at hvalid ⊢
        rw [hd false (undelimit req.2) hvalid.1, hd true (dropDelimited req.2) hvalid.2]
      · simp only [hvalid, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
        simpa only [StateT.run] using ih []

private theorem otpCipher_cpaOneTime_advantage_eq_zero (adv : OracleDistinguisher) (n q : ℕ)
    (hq : (adv n []).IsQueryBounded q) :
    Game.advantage (ProbComp.eval (otpCipher.cpaOneTimeGame adv false n))
      (ProbComp.eval (otpCipher.cpaOneTimeGame adv true n)) = 0 := by
  have heq : ProbComp.eval (otpCipher.cpaOneTimeGame adv false n) =
      ProbComp.eval (otpCipher.cpaOneTimeGame adv true n) := by
    simp only [SymmetricCipher.cpaOneTimeGame, otpCipher_keyGen, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList]
    rw [← PMF.bind_bind, ← PMF.bind_bind]
    exact congrArg (fun p => p.bind fun a => PMF.pure a.1)
      (otpCipher_cpaOneTime_interpret_eq n (adv n []) hq)
  rw [heq]
  exact Game.advantage_self _

private theorem bind_uniformList_beq_le {α : Type} (n : ℕ) (dist : PMF α)
    (cond : α → Bool) (tag : α → List Bool) :
    Game.succProbability (dist.bind fun x => (BitString.uniformList n).bind fun sk =>
      PMF.pure (cond x && (tag x == sk))) ≤ (1 : ℝ≥0) / 2 ^ n := by
  have hle : (dist.bind fun x => (BitString.uniformList n).bind fun sk =>
      PMF.pure (cond x && (tag x == sk))) true ≤ (1 : ℝ≥0∞) / 2 ^ n := by
    refine PMF.bind_apply_le_on_support _ fun x _ => ?_
    simp only [PMF.bind_apply, PMF.pure_apply]
    calc _ ≤ ∑' sk : List Bool, if sk = tag x then (BitString.uniformList n) sk else 0 := by
          refine _root_.tsum_le_tsum fun sk => ?_
          split_ifs with h1 h2
          · exact (mul_one _).le
          · exact absurd (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h1.symm).2).symm h2
          · simp
          · simp
      _ = (BitString.uniformList n) (tag x) := tsum_ite_eq (tag x) (BitString.uniformList n)
      _ ≤ (1 : ℝ≥0∞) / 2 ^ n := BitString.uniformList_apply_le n (tag x)
  rw [Game.succProbability]
  refine (ENNReal.toNNReal_mono
    (ENNReal.div_ne_top ENNReal.one_ne_top (pow_ne_zero n (by norm_num : (2 : ℝ≥0∞) ≠ 0)))
    hle).trans_eq ?_
  simp [ENNReal.toNNReal_ofNat]

private theorem secretKeyTagMAC_oracle_zero_le {n : ℕ} {f : Forger}
    (hQ : (f n []).IsQueryBounded 0)
    (o : List Bool → Unit × List Bool →
      StateT (List (List Bool × List Bool)) ProbComp (List Bool)) :
    Game.succProbability ((secretKeyTagMAC.keyGen n).eval.bind fun sk =>
      ((OracleComp.interpret (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (o sk)) (f n [])).run []).eval.bind fun out =>
          PMF.pure ((out.1.1.length == secretKeyTagMAC.msgLen n) && !out.2.contains out.1 &&
            secretKeyTagMAC.verify sk out.1.1 out.1.2)) ≤ (1 : ℝ≥0) / 2 ^ n := by
  let dummyO : Unit × List Bool → StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
    fun _ s => pure ([], s)
  let dist := ((OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) dummyO)
    (f n [])).run []).eval
  have hswap : ((secretKeyTagMAC.keyGen n).eval.bind fun sk =>
      ((OracleComp.interpret (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (o sk)) (f n [])).run []).eval.bind fun out =>
          PMF.pure ((out.1.1.length == secretKeyTagMAC.msgLen n) && !out.2.contains out.1 &&
            secretKeyTagMAC.verify sk out.1.1 out.1.2)) =
      dist.bind fun out =>
        (BitString.uniformList n).bind fun sk =>
          PMF.pure ((out.1.1.length == n && !out.2.contains out.1) && (out.1.2 == sk)) := by
    have h1 : ((secretKeyTagMAC.keyGen n).eval.bind fun sk =>
        ((OracleComp.interpret (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (o sk)) (f n [])).run []).eval.bind fun out =>
            PMF.pure ((out.1.1.length == secretKeyTagMAC.msgLen n) && !out.2.contains out.1 &&
              secretKeyTagMAC.verify sk out.1.1 out.1.2)) =
        ((secretKeyTagMAC.keyGen n).eval.bind fun sk =>
          dist.bind fun out =>
            PMF.pure ((out.1.1.length == secretKeyTagMAC.msgLen n) && !out.2.contains out.1 &&
              secretKeyTagMAC.verify sk out.1.1 out.1.2)) := by
      refine congrArg (PMF.bind _) (funext fun sk => ?_)
      rw [eval_interpret_zero_independent_state (o sk) dummyO (f n []) rfl hQ []]
    refine h1.trans ?_
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind dist) (funext fun out => ?_)
    simp only [secretKeyTagMAC_keyGen, secretKeyTagMAC_msgLen, secretKeyTagMAC_verify,
      BitString.eval_sampleList, Bool.and_assoc]
  rw [hswap]
  exact bind_uniformList_beq_le n dist (fun out => out.1.1.length == n && !out.2.contains out.1)
    fun out => out.1.2

private theorem secretKeyTagMAC_sufOneTime_zero {n : ℕ} {f : Forger}
    (hQ : (f n []).IsQueryBounded 0) :
    Game.succProbability (secretKeyTagMAC.sufOneTimeGame f n).eval ≤ (1 : ℝ≥0) / 2 ^ n := by
  have hev : (secretKeyTagMAC.sufOneTimeGame f n).eval =
      ((secretKeyTagMAC.keyGen n).eval.bind fun sk =>
        ((OracleComp.interpret (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (secretKeyTagMAC.oneTimeSigningPairOracle n sk)) (f n [])).run []).eval.bind fun out =>
            PMF.pure ((out.1.1.length == secretKeyTagMAC.msgLen n) && !out.2.contains out.1 &&
              secretKeyTagMAC.verify sk out.1.1 out.1.2)) := by
    simp only [MACScheme.sufOneTimeGame, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [hev]
  exact secretKeyTagMAC_oracle_zero_le hQ (secretKeyTagMAC.oneTimeSigningPairOracle n)

private theorem secretKeyTagMAC_tagBound (n : ℕ) :
    ∀ km ∈ (ProbComp.eval (secretKeyTagMAC.keyGen n)).support,
      ∀ c, c.length = secretKeyTagMAC.msgLen n →
      ∀ tag ∈ (ProbComp.eval (secretKeyTagMAC.sign km c)).support, tag.length ≤ n := by
  intro km hkm _ _ tag htag
  change km ∈ (ProbComp.eval (BitString.sampleList n)).support at hkm
  rw [BitString.eval_sampleList] at hkm
  change tag ∈ (ProbComp.eval (pure km)).support at htag
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
  subst htag
  exact (BitString.length_of_mem_support_uniformList hkm).le

private theorem secretKeyTagMAC_sufCma_zero {n : ℕ} {f : Forger}
    (hQ : (f n []).IsQueryBounded 0) :
    Game.succProbability (secretKeyTagMAC.sufCmaGame f n).eval ≤ (1 : ℝ≥0) / 2 ^ n := by
  have hev : (secretKeyTagMAC.sufCmaGame f n).eval =
      ((secretKeyTagMAC.keyGen n).eval.bind fun sk =>
        ((OracleComp.interpret (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (secretKeyTagMAC.signingPairOracle n sk)) (f n [])).run []).eval.bind fun out =>
            PMF.pure ((out.1.1.length == secretKeyTagMAC.msgLen n) && !out.2.contains out.1 &&
              secretKeyTagMAC.verify sk out.1.1 out.1.2)) := by
    simp only [MACScheme.sufCmaGame, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [hev]
  exact secretKeyTagMAC_oracle_zero_le hQ (secretKeyTagMAC.signingPairOracle n)

/-! ### 1. Information-Theoretic One-Time EtM & Custom Reduction Step -/

/-- Non-vacuous information-theoretic one-time Encrypt-then-MAC bounds at `n = 128`:
`encryptThenMAC otpCipher secretKeyTagMAC` achieves exact `0` one-time CPA advantage across all
query-bounded adversaries via `oneTimeINDCPAQueries_encryptThenMAC`, and `≤ 1 / 2 ^ 128` one-time
CI success probability for `0`-query forgers via `oneTimeINTCTXTQueries_encryptThenMAC`. -/
private theorem oneTime_etm_it_security_128 :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval
        ((encryptThenMAC otpCipher secretKeyTagMAC otpCipher_ctLen).cpaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval
        ((encryptThenMAC otpCipher secretKeyTagMAC otpCipher_ctLen).cpaOneTimeGame adv true n))
      Game.WithinQueries (fun _ _ => 0) ∧
    (∀ adv : CIAdversary, (adv 128 []).IsQueryBounded 0 →
      Game.succProbability (ProbComp.eval
        ((encryptThenMAC otpCipher secretKeyTagMAC otpCipher_ctLen).ciOneTimeGame adv 128)) ≤
        (1 : ℝ≥0) / 2 ^ 128) := by
  have hcpa : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (otpCipher.cpaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval (otpCipher.cpaOneTimeGame adv true n))
      Game.WithinQueries (fun _ _ => 0) :=
    fun n q adv hq => le_of_eq (otpCipher_cpaOneTime_advantage_eq_zero adv n q hq)
  have hmac : Game.SuccWithin (fun adv n => ProbComp.eval (secretKeyTagMAC.sufOneTimeGame adv n))
      Game.WithinQueries (fun n q => if q = 0 then (1 : ℝ≥0) / 2 ^ n else 1) := by
    intro n q f hf
    by_cases hq0 : q = 0
    · subst hq0
      simpa using secretKeyTagMAC_sufOneTime_zero hf
    · simp only [hq0, ↓reduceIte]
      exact Game.succProbability_le_one _
  refine ⟨oneTimeINDCPAQueries_encryptThenMAC otpCipher secretKeyTagMAC otpCipher_ctLen hcpa,
    fun adv hq => ?_⟩
  simpa using oneTimeINTCTXTQueries_encryptThenMAC otpCipher secretKeyTagMAC otpCipher_ctLen hmac
    128 0 adv hq

/-- Exercises `intctxtWithin_encryptThenMAC_of_reduction_le` across a custom resource family
tracking exact `0`-query admissibility on `secretKeyTagMAC` at `n = 128`. -/
private theorem etm_intctxtWithin_custom_reduction_check (adv : CIAdversary)
    (hq : (adv 128 []).IsQueryBounded 0) :
    Game.succProbability (ProbComp.eval
      ((encryptThenMAC otpCipher secretKeyTagMAC otpCipher_ctLen).ciGame adv 128)) ≤
      (1 : ℝ≥0) / 2 ^ 128 := by
  have hmac : Game.SuccWithin (fun f n => ProbComp.eval (secretKeyTagMAC.sufCmaGame f n))
      (fun n b f => b = 0 → (f n []).IsQueryBounded 0)
      (fun n b => if b = 0 then (1 : ℝ≥0) / 2 ^ n else 1) := by
    intro n b f hf
    by_cases hb : b = 0
    · subst hb
      simpa using secretKeyTagMAC_sufCma_zero (hf rfl)
    · simp [hb, Game.succProbability_le_one]
  have hci := intctxtWithin_encryptThenMAC_of_reduction_le otpCipher secretKeyTagMAC
    otpCipher_ctLen (fun n => n) secretKeyTagMAC_tagBound
    (WithinCI := fun n q f => (f n []).IsQueryBounded q) hmac (fun _ q => q)
    fun n q f hq hb => by
      subst hb
      exact isQueryBounded_etmToMACForger otpCipher secretKeyTagMAC (fun n => n) f n [] hq
  simpa using hci 128 0 adv hq

/-! ### 2. Decryption-Query Boundary (`advantage_ccaGame_encryptThenMAC_le`) -/

private noncomputable def oneEncZeroDecAdv : CCAAdversary := fun n _ => do
  let ct ← ProbOracleComp.query (false, encProd encBits encBits
    (List.replicate n false, List.replicate n true))
  return ct.headD false

private theorem etm_cca_posEnc_zeroDec_boundary (n : ℕ) :
    SymmetricCipher.IsDecryptionQueryBounded (oneEncZeroDecAdv n []) 0 ∧
    ¬ (oneEncZeroDecAdv n []).IsQueryBounded 0 ∧
    Game.advantage (ProbComp.eval
        ((encryptThenMAC otpCipher secretKeyTagMAC otpCipher_ctLen).ccaGame oneEncZeroDecAdv false
          n))
      (ProbComp.eval
        ((encryptThenMAC otpCipher secretKeyTagMAC otpCipher_ctLen).ccaGame oneEncZeroDecAdv true
          n)) ≤
      Game.advantage
        (ProbComp.eval
          (otpCipher.cpaGame (etmToCPAAdversary secretKeyTagMAC
            (SymmetricCipher.ccaToCPAAdversary (fun m => 2 * (m + 1) + m) oneEncZeroDecAdv))
            false n))
        (ProbComp.eval
          (otpCipher.cpaGame (etmToCPAAdversary secretKeyTagMAC
            (SymmetricCipher.ccaToCPAAdversary (fun m => 2 * (m + 1) + m) oneEncZeroDecAdv))
            true n)) := by
  have hdec : SymmetricCipher.IsDecryptionQueryBounded (oneEncZeroDecAdv n []) 0 := by
    unfold oneEncZeroDecAdv ProbOracleComp.query
    refine OracleComp.IsCostBounded.bind (n := 0) (m := 0) ?_ fun _ =>
      OracleComp.IsCostBounded.pure _ 0
    simpa using OracleComp.IsCostBounded.query
      (spec := probOracleSpec (fun _ : Bool × List Bool => List Bool))
      (cost := Sum.elim (fun _ => 0) (fun req : Bool × List Bool => if req.1 then 1 else 0))
      (Sum.inr (false, encProd encBits encBits (List.replicate n false, List.replicate n true)))
  have hnot0 : ¬ (oneEncZeroDecAdv n []).IsQueryBounded 0 := by
    intro h0
    unfold oneEncZeroDecAdv ProbOracleComp.IsQueryBounded at h0
    obtain ⟨hle, -⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h0
    simp only [Sum.elim_inr] at hle
    exact Nat.not_succ_le_zero 0 hle
  have hct : (encryptThenMAC otpCipher secretKeyTagMAC otpCipher_ctLen).CiphertextLengthLE n
      (2 * (n + 1) + n) := by
    intro k hk msg hmsg ct hct'
    change k ∈ (ProbComp.eval (do
      let ke ← otpCipher.keyGen n
      let km ← secretKeyTagMAC.keyGen n
      pure (encProd encBits encBits (ke, km)))).support at hk
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at hk
    rcases hk with ⟨ke, hke, km, hkm, rfl⟩
    simp only [encryptThenMAC, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff,
      undelimit_encProd_encBits, dropDelimited_encProd_encBits] at hct'
    rcases hct' with ⟨c, hc, tag, htag', rfl⟩
    have hcLen : c.length = n := otpCipher_ctLen n ke hke msg hmsg c hc
    have htagLen : tag.length ≤ n := secretKeyTagMAC_tagBound n km hkm c hcLen tag htag'
    rw [length_encProd, encBits_apply, encBits_apply, hcLen]
    dsimp only
    omega
  have hbd := advantage_ccaGame_encryptThenMAC_le otpCipher secretKeyTagMAC otpCipher_ctLen
    (fun m => 2 * (m + 1) + m) (fun m => m) oneEncZeroDecAdv n 0 hct
    (secretKeyTagMAC_tagBound n) hdec
  exact ⟨hdec, hnot0, by simpa only [Nat.cast_zero, mul_zero, zero_mul, add_zero] using hbd⟩

/-! ### 3. 1-Query XOR-PRF `indcpaWithin_prfCipher_of_reduction_le` and Non-Empty `aux` -/

private def xorFamily (k x : List Bool) : List Bool := List.zipWith Bool.xor k x

private theorem xorFamily_polyTime :
    ComputableInPolyTime (fun pair : List Bool × List Bool => xorFamily pair.1 pair.2)
      (encProd encBits encBits) encBits :=
  ComputableInPolyTime.bitsZipWithInput Bool.xor (by fun_prop) (by fun_prop)

private theorem xorFamily_length (key query : List Bool) (h : query.length = key.length) :
    (xorFamily key query).length = key.length := by
  simp [xorFamily, h]

private noncomputable def xorRealOracle (n : ℕ) (key : List Bool) :
    Unit × List Bool → StateT Unit ProbComp (List Bool) :=
  fun req s => (·, s) <$> pure (prfOracle xorFamily n key req.2)

private noncomputable def xorIdealOracle (n : ℕ) :
    Unit × List Bool → StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun req => cachedRandomFunctionOracle (·.length == n) n req.2

private theorem xorIdealOracle_empty_bind_eq {α : Type} (n : ℕ) (req : Unit × List Bool)
    (cont : List Bool → WordOracleComp Unit α)
    (hcont0 : ∀ y, ProbOracleComp.IsQueryBounded (cont y) 0) (hlen : req.2.length = n) :
    (BitString.uniformList n).bind (fun key =>
      ((xorRealOracle n key req ()).eval.bind fun x =>
        PMF.map Prod.fst ((OracleComp.interpret
          (OracleComp.sumHandler (fun r => StateT.lift (ProbComp.unifFin r))
            (xorRealOracle n key))
          (cont x.1)).run x.2).eval)) =
    (xorIdealOracle n req []).eval.bind fun x =>
      PMF.map Prod.fst ((OracleComp.interpret
        (OracleComp.sumHandler (fun r => StateT.lift (ProbComp.unifFin r)) (xorIdealOracle n))
        (cont x.1)).run x.2).eval := by
  have hcongr :
      (BitString.uniformList n).bind (fun key =>
        ((xorRealOracle n key req ()).eval.bind fun x =>
          PMF.map Prod.fst ((OracleComp.interpret
            (OracleComp.sumHandler (fun r => StateT.lift (ProbComp.unifFin r))
              (xorRealOracle n key))
            (cont x.1)).run x.2).eval)) =
      (BitString.uniformList n).bind (fun r =>
        PMF.map Prod.fst ((OracleComp.interpret
          (OracleComp.sumHandler (fun r => StateT.lift (ProbComp.unifFin r)) (xorIdealOracle n))
          (cont r)).run [(req.2, r)]).eval) := by
    trans ((BitString.uniformList n).map (fun key => List.zipWith Bool.xor key req.2)).bind
        (fun r => PMF.map Prod.fst ((OracleComp.interpret
          (OracleComp.sumHandler (fun r => StateT.lift (ProbComp.unifFin r)) (xorIdealOracle n))
          (cont r)).run [(req.2, r)]).eval)
    · rw [PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun key => ?_)
      simp only [xorRealOracle, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
        prfOracle, ite_eq_left hlen, xorFamily]
      exact eval_interpret_zero_independent (xorRealOracle n key) (xorIdealOracle n) _ rfl
        (hcont0 _) () [(req.2, _)]
    · rw [← hlen, BitString.uniformList_map_zipWith_xor]
  rw [hcongr]
  have hbeq : (req.2.length == n) = true := beq_iff_eq.mpr hlen
  simp only [xorIdealOracle, cachedRandomFunctionOracle, eval_cachedSamplerOracle,
    cachedDistOracle, hbeq, ↓reduceIte, memoize, List.lookup_nil, BitString.eval_sampleList,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]

private theorem prfReal_xorFamily_interpret_eq_ideal {α : Type} {q : ℕ} (n : ℕ)
    (c : WordOracleComp Unit α) (hc : c.IsQueryBounded q) (hq1 : q ≤ 1) :
    (BitString.uniformList n).bind (fun key =>
      PMF.map Prod.fst ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (xorRealOracle n key)) c).run ()).eval) =
    PMF.map Prod.fst ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) (xorIdealOracle n))
      c).run []).eval := by
  induction hc with
  | pure a _ =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure,
      PMF.pure_map, PMF.bind_const]
  | liftBind q' cont m hm ih =>
    cases q' with
    | inl k =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        ProbComp.eval_bind, PMF.map_bind, OracleComp.sumHandler, StateT.run_lift,
        ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind _) (funext fun x => ih x (by
        simp only [Sum.elim_inl, add_zero] at hq1; exact hq1))
    | inr req =>
      have hm0 : m = 0 := by simp only [Sum.elim_inr] at hq1; omega
      have hcont0 : ∀ y, ProbOracleComp.IsQueryBounded (cont y) 0 := fun y => by
        simpa only [ProbOracleComp.IsQueryBounded, hm0] using hm y
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        ProbComp.eval_bind, PMF.map_bind, OracleComp.sumHandler]
      by_cases hlen : req.2.length = n
      · exact xorIdealOracle_empty_bind_eq n req cont hcont0 hlen
      · have hinv : (BitString.uniformList n).bind (fun key =>
              ((xorRealOracle n key req ()).eval.bind fun x =>
                PMF.map Prod.fst ((OracleComp.interpret
                  (OracleComp.sumHandler (fun r => StateT.lift (ProbComp.unifFin r))
                    (xorRealOracle n key)) (cont x.1)).run x.2).eval)) =
            PMF.map Prod.fst ((OracleComp.interpret
              (OracleComp.sumHandler (fun r => StateT.lift (ProbComp.unifFin r))
                (xorIdealOracle n)) (cont [])).run []).eval := by
          trans (BitString.uniformList n).bind fun _ =>
              PMF.map Prod.fst ((OracleComp.interpret
                (OracleComp.sumHandler (fun r => StateT.lift (ProbComp.unifFin r))
                  (xorIdealOracle n)) (cont [])).run []).eval
          · refine congrArg (PMF.bind _) (funext fun key => ?_)
            simp only [xorRealOracle, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map,
              PMF.pure_bind, prfOracle, ite_eq_right hlen]
            exact eval_interpret_zero_independent (xorRealOracle n key) (xorIdealOracle n)
              (cont []) rfl (hcont0 []) () []
          · exact (BitString.uniformList n).bind_const _
        have hbeq : (req.2.length == n) = false := beq_false_of_ne hlen
        simpa only [StateT.run, xorIdealOracle, cachedRandomFunctionOracle, cachedSamplerOracle,
          hbeq, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind] using hinv

private theorem prfReal_xorFamily_oneQuery_eq_ideal (adv : OracleDistinguisher) (n : ℕ)
    (hq : (adv n []).IsQueryBounded 1) :
    Game.advantage (ProbComp.eval (prfRealGame id xorFamily adv n))
      (ProbComp.eval (prfIdealGame id id adv n)) = 0 := by
  rw [prfIdealGame_eq_cached]
  have heq : ProbComp.eval (prfRealGame id xorFamily adv n) =
      ProbComp.eval (Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) (xorIdealOracle n))
        (adv n [])).run []) := by
    simp only [prfRealGame, ProbOracleComp.run, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_map]
    trans (BitString.uniformList n).bind (fun key =>
        PMF.map Prod.fst ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (xorRealOracle n key)) (adv n [])).run ()).eval)
    · refine congrArg (PMF.bind _) (funext fun key => ?_)
      have hro := Cslib.OracleComp.run_interpret_sumHandler_readOnly
        (m := ProbComp) (ι₁ := ℕ) (ι₂ := Unit × List Bool)
        (fun m => ProbComp.unifFin m)
        (fun req (_ : Unit) => pure (prfOracle xorFamily n key req.2)) (adv n []) ()
      have hro_eval := congrArg (fun p => PMF.map Prod.fst p.eval) hro.symm
      rw [ProbComp.eval_map, PMF.map_comp,
        show (Prod.fst ∘ fun a : Bool => (a, ())) = id from rfl, PMF.map_id] at hro_eval
      exact hro_eval
    · exact prfReal_xorFamily_interpret_eq_ideal n (adv n []) hq le_rfl
  rw [heq]
  exact Game.advantage_self _

private theorem prfCipher_oneQuery_xor_and_cpaToPrf_aux :
    (∀ adv : OracleDistinguisher, (adv 128 []).IsQueryBounded 1 →
      Game.advantage
        (ProbComp.eval ((prfCipher xorFamily xorFamily_polyTime xorFamily_length).cpaGame adv
          false 128))
        (ProbComp.eval ((prfCipher xorFamily xorFamily_polyTime xorFamily_length).cpaGame adv
          true 128)) ≤
        2 * (1 : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ 128) ∧
    (∀ bit : Bool,
      (cpaToPrfDistinguisher
        (fun n _ => do
          let y ← ProbOracleComp.query ((), encProd encBits encBits
            (List.replicate n false, List.replicate n true))
          return y.headD false)
        bit 128 [true, false]).IsQueryBounded 1) := by
  refine ⟨?_, ?_⟩
  · have hprf : Game.IndistinguishableWithin
        (fun adv n => ProbComp.eval (prfRealGame id xorFamily adv n))
        (fun adv n => ProbComp.eval (prfIdealGame id id adv n))
        (fun n q adv => q ≤ 1 ∧ (adv n []).IsQueryBounded q) (fun _ _ => 0) := by
      intro n q adv ⟨hq1, hqb⟩
      exact le_of_eq (prfReal_xorFamily_oneQuery_eq_ideal adv n
        (OracleComp.IsCostBounded.mono hqb hq1))
    have hcpa := indcpaWithin_prfCipher_of_reduction_le xorFamily_polyTime xorFamily_length
      (WithinPRF := fun n q adv => q ≤ 1 ∧ (adv n []).IsQueryBounded q)
      (WithinCPA := fun n q adv => q ≤ 1 ∧ (adv n []).IsQueryBounded q)
      hprf (fun _ q => q) (fun _ _ _ ⟨_, hqb⟩ => hqb) (fun _ q => q)
      fun _ _ _ _ ⟨hq1, hqb⟩ => ⟨hq1, isQueryBounded_cpaToPrfDistinguisher hqb []⟩
    intro adv hq
    simpa using hcpa 128 1 adv ⟨le_rfl, hq⟩
  · intro bit
    refine isQueryBounded_cpaToPrfDistinguisher ?_ [true, false]
    exact OracleComp.IsCostBounded.liftBind _ _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0

end CslibFrontierTests.Crypto.ConcreteEncryptThenMAC
