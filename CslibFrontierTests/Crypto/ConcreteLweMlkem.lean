/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.LWE.Regev.Concrete
import CslibFrontier.Crypto.Computational.LWE.DualRegev.Concrete
import CslibFrontier.Crypto.Computational.SIS.MLKEM.Concrete

/-!
# Concrete tests for Regev, Dual-Regev, and ML-KEM

Exercises the concrete explicit-halting-time, query-budget, and caller-parameterized conditional
reduction endpoints of `Cslib.Crypto.Regev`, `Cslib.Crypto.DualRegev`, and `Cslib.Crypto.MLKEM`:

* concrete encoded-length checks for `mlkem512` (`mlweSampleLen`, `kpkePkLen`, `ctLength`) and
  `DualRegev.length_lweExtractPublicKey` / `length_lweExtractChallenge`;
* explicit adversary-uniform halting-time and query-budget certificates for Regev IND-CPA, Regev
  constant-`q` LoR-CPA, Dual-Regev IND-CPA, and ML-KEM K-PKE (Module-LWE and PRF reductions);
* unconditional concrete `IndistinguishableWithin` transfers over `Subsingleton` moduli (`ZMod 1`)
  exercising `indCPAWithin_of_reduction_within`, `lorIndCPAWithin_of_reduction_within`,
  `indCPAWithin_kpkeIdealCoins_of_reduction_within`, and `indCPAWithin_kpkePRF_of_reduction_within`;
* non-vacuous concrete `< 1` advantage refutations (`Game.IndistinguishableWithin.not_of_lt`) via
  deterministic zero-noise instances across Dual-Regev, Regev, and `n = 256` ML-KEM K-PKE, with
  explicit acceptance and rejection witnesses on each admissibility predicate.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteLweMlkem

open Cslib Cslib.Crypto Cslib.Probability Encryption Turing.MultiTapeTM
open scoped NNReal

/-! ### Parameter lengths and adversary-uniform halting-time / query certificates -/

private theorem mlkem512_and_dualRegev_lengths
    (M : Matrix (Fin MLKEM.mlkem512.k) (Fin MLKEM.mlkem512.k)
      (Fin MLKEM.mlkem512.n → ZMod MLKEM.mlkem512.q))
    (t : Fin MLKEM.mlkem512.k → Fin MLKEM.mlkem512.n → ZMod MLKEM.mlkem512.q)
    (m word : List Bool) :
    (ModuleLWE.encodeSample (M, t)).length ≤
        MLKEM.mlweSampleLen MLKEM.mlkem512.k MLKEM.mlkem512.k
          MLKEM.mlkem512.n MLKEM.mlkem512.q ∧
      (MLKEM.encodePublicKey (P := MLKEM.mlkem512) (M, t)).length ≤
        MLKEM.kpkePkLen MLKEM.mlkem512 ∧
      (MLKEM.encodeCiphertext (P := MLKEM.mlkem512)
        (MLKEM.encrypt MLKEM.mlkem512 (M, t) (fun i => m.getD i false)
          (0, 0, 0))).length ≤ MLKEM.ctLength MLKEM.mlkem512 ∧
      (DualRegev.lweExtractPublicKey 4 6 8 word).length = (6 + 1) * 4 * 8 ∧
      (DualRegev.lweExtractChallenge 6 4 8 word true).length = (6 + 1) * 8 := by
  have : NeZero MLKEM.mlkem512.q := ⟨by decide⟩
  exact ⟨MLKEM.length_encodeSample_le M t, MLKEM.length_encodePublicKey_le (M, t),
    MLKEM.length_encodeCiphertext_le _, DualRegev.length_lweExtractPublicKey 4 6 8 word,
    DualRegev.length_lweExtractChallenge 6 4 8 word true⟩

private theorem regev_time_certificates_concrete :
    (∃ C D : ℕ,
      ComputesInTimeOn (encKeyedInput encBool) encBits
        (fun ⟨κ, pk, _⟩ => C * (κ + pk.length + 2) ^ D)
        (fun ⟨κ, pk, msg⟩ => Regev.encryptSerialized (κ + 2) (2 * κ + 4) 8 pk msg)) ∧
    (∃ C D : ℕ, ∀ (A : Encryption.Adversary) (TC : ℕ → ℕ → ℕ) (TG : ℕ → ℕ),
      ComputesInTime (encChoiceOut encBool) TC A.choose →
      ComputesInTimeOn encGuessInput encBool
        (fun p => TG (encGuessInput p).length) (fun ⟨κ, st, ct⟩ => A.guess κ st ct) →
      ComputesInTime encBool
        (fun κ wordLen =>
          let M := mono2D TC κ wordLen
          C * (κ + wordLen + M + 1) ^ D +
            8 * mono2D (fun _ => TG) 0 (2 * κ + 2 * M + (κ + 2 + 1) * 8 + 4))
        (Regev.lweDistinguisher (fun κ => κ + 2) (fun κ => 2 * κ + 4) (fun _ => 8) A)) ∧
    (∃ C D : ℕ, ∀ (q : ℕ) (A : Encryption.LoRAdversary)
      (TS : ℕ → ℕ → ℕ) (TQ TG stGrow : ℕ → ℕ),
      ComputesInTime encBits TS A.start →
      ComputesInTimeOn encLoRStageInput (encChoiceOut encBool)
        (fun p => TQ (encLoRStageInput p).length) (fun ⟨κ, st, tr⟩ => A.query κ st tr) →
      ComputesInTimeOn encLoRStageInput encBool
        (fun p => TG (encLoRStageInput p).length) (fun ⟨κ, st, ct⟩ => A.guess κ st ct) →
      (∀ κ st tr ch, ch ∈ (ProbComp.eval (A.query κ st tr)).support →
        (ChoiceOut.state ch).length ≤ st.length + stGrow κ) →
      ComputesInTime encBool
        (fun κ pkLen =>
          let S := mono2D TS κ pkLen
          let stage := 2 * κ + 2 * (S + q * stGrow κ) + q * (2 * ((κ + 2 + 1) * 8) + 1) + 4
          let Q := mono2D (fun _ => TQ) 0 stage
          let G := mono2D (fun _ => TG) 0 stage
          let B := κ + pkLen + S + q * stGrow κ + q * (2 * ((κ + 2 + 1) * 8) + 1) + Q + 1
          2 ^ (q + 1) * (C * B ^ D + 4 * Q) + 2 * G)
        (Regev.lorLweDistinguisher (fun κ => κ + 2) (fun κ => 2 * κ + 4) (fun _ => 8)
          (fun _ => q) A)) := by
  have hn : ComputableInPolyTime (fun κ : ℕ => κ + 2) encUnary encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun κ : ℕ => 2 * κ + 4) encUnary encUnary := by fun_prop
  have hw : ComputableInPolyTime (fun _ : ℕ => 8) encUnary encUnary := by fun_prop
  obtain ⟨C1, D1, h1⟩ := Regev.exists_computesInTimeOn_encryptSerialized hn hm hw
  obtain ⟨C2, D2, h2⟩ := Regev.exists_computesInTime_lweDistinguisher hn hm hw
  obtain ⟨C3, D3, h3⟩ := Regev.exists_computesInTime_lorLweDistinguisherConst hn hm hw
  exact ⟨⟨C1, D1, h1⟩, ⟨C2, D2, fun A TC TG hTC hTG => h2 A TC TG hTC hTG⟩,
    ⟨C3, D3, fun q A TS TQ TG stGrow hS hQ hG hSt => h3 q A TS TQ TG stGrow hS hQ hG hSt⟩⟩

private theorem dualRegev_time_certificates_concrete :
    ∃ C D : ℕ, ∀ (A : Encryption.Adversary) (TC : ℕ → ℕ → ℕ) (TG : ℕ → ℕ),
      ComputesInTime (encChoiceOut encBool) TC A.choose →
      ComputesInTimeOn encGuessInput encBool
        (fun p => TG (encGuessInput p).length) (fun ⟨κ, st, ct⟩ => A.guess κ st ct) →
      ComputesInTime encBool
        (fun κ wordLen =>
          let M := mono2D TC κ ((2 * κ + 4 + 1) * (κ + 2) * 8)
          C * (κ + wordLen + M + 1) ^ D +
            8 * mono2D (fun _ => TG) 0 (2 * κ + 2 * M + (2 * κ + 4 + 1) * 8 + 4))
        (DualRegev.lweDistinguisher (fun κ => κ + 2) (fun κ => 2 * κ + 4)
          (fun _ => 8) A) := by
  have hn : ComputableInPolyTime (fun κ : ℕ => κ + 2) encUnary encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun κ : ℕ => 2 * κ + 4) encUnary encUnary := by fun_prop
  have hw : ComputableInPolyTime (fun _ : ℕ => 8) encUnary encUnary := by fun_prop
  exact DualRegev.exists_computesInTime_lweDistinguisher hn hm hw

private theorem mlkem512_time_and_query_certificates :
    let P := fun _ : ℕ => MLKEM.mlkem512
    let F : List Bool → List Bool → List Bool := fun k x => k ++ x
    (∀ A b κ, (MLKEM.keyPRFReduction P F A b κ []).IsQueryBounded 4) ∧
    (∀ A b κ, (MLKEM.encPRFReduction P A b κ []).IsQueryBounded 5) ∧
    (∃ C D : ℕ, ∀ (b : Bool) (A : Encryption.WordAdversary) (TC : ℕ → ℕ → ℕ) (TG : ℕ → ℕ),
      ComputesInTime (encChoiceOut encBits) TC A.choose →
      ComputesInTimeOn encGuessInput encBool
        (fun p => TG (encGuessInput p).length) (fun ⟨κ, st, ct⟩ => A.guess κ st ct) →
      ComputesInTime encBool
        (fun κ wordLen =>
          let M := mono2D TC κ (MLKEM.kpkePkLen (P κ))
          C * (κ + wordLen + M + 1) ^ D +
            8 * mono2D (fun _ => TG) 0 (2 * κ + 2 * M + MLKEM.ctLength (P κ) + 4))
        (MLKEM.concreteKeyReduction P A b)) ∧
    (∃ C D : ℕ, ∀ (b : Bool) (A : Encryption.WordAdversary) (TC : ℕ → ℕ → ℕ) (TG : ℕ → ℕ),
      ComputesInTime (encChoiceOut encBits) TC A.choose →
      ComputesInTimeOn encGuessInput encBool
        (fun p => TG (encGuessInput p).length) (fun ⟨κ, st, ct⟩ => A.guess κ st ct) →
      ComputesInTime encBool
        (fun κ wordLen =>
          let M := mono2D TC κ (MLKEM.kpkePkLen (P κ))
          C * (κ + wordLen + M + 1) ^ D +
            8 * mono2D (fun _ => TG) 0 (2 * κ + 2 * M + MLKEM.ctLength (P κ) + 4))
        (MLKEM.concreteCiphertextReduction P A b)) ∧
    (∃ C D : ℕ, ∀ (b : Bool) (A : Encryption.WordAdversary) (TC : ℕ → ℕ → ℕ) (TG : ℕ → ℕ),
      ComputesInTime (encChoiceOut encBits) TC A.choose →
      ComputesInTimeOn encGuessInput encBool
        (fun p => TG (encGuessInput p).length) (fun ⟨κ, st, ct⟩ => A.guess κ st ct) →
      ComputesOracleInTime encBool
        (fun κ wordLen =>
          let M := mono2D TC κ (MLKEM.kpkePkLen (P κ))
          C * (κ + wordLen + MLKEM.kpkePkLen (P κ) + M + 1) ^ D +
            8 * mono2D (fun _ => TG) 0 (2 * κ + 2 * M + MLKEM.ctLength (P κ) + 4))
        (MLKEM.keyPRFReduction P F A b)) ∧
    (∃ C D : ℕ, ∀ (b : Bool) (A : Encryption.WordAdversary) (TC : ℕ → ℕ → ℕ) (TG : ℕ → ℕ),
      ComputesInTime (encChoiceOut encBits) TC A.choose →
      ComputesInTimeOn encGuessInput encBool
        (fun p => TG (encGuessInput p).length) (fun ⟨κ, st, ct⟩ => A.guess κ st ct) →
      ComputesOracleInTime encBool
        (fun κ wordLen =>
          let M := mono2D TC κ (MLKEM.kpkePkLen (P κ))
          C * (κ + wordLen + MLKEM.kpkePkLen (P κ) + M + 1) ^ D +
            8 * mono2D (fun _ => TG) 0 (2 * κ + 2 * M + MLKEM.ctLength (P κ) + 4))
        (MLKEM.encPRFReduction P A b)) := by
  have hq : ∀ κ : ℕ, NeZero ((fun _ : ℕ => MLKEM.mlkem512) κ).q :=
    fun _ => ⟨Nat.succ_ne_zero 3328⟩
  have hP : ComputableInPolyTime (fun _ : ℕ => MLKEM.mlkem512) encUnary MLKEM.encParams := by
    fun_prop
  have hF : ComputableInPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2)
      (encProd encBits encBits) encBits :=
    ComputableInPolyTime.bitsAppend (by fun_prop) (by fun_prop)
  refine ⟨fun A b κ => ?_, fun A b κ => ?_,
    MLKEM.exists_computesInTime_concreteKeyReduction hP,
    MLKEM.exists_computesInTime_concreteCiphertextReduction hP,
    @MLKEM.exists_computesOracleInTime_keyPRFReduction _ hq _ hP hF,
    @MLKEM.exists_computesOracleInTime_encPRFReduction _ hq hP⟩
  · simpa [MLKEM.mlkem512] using MLKEM.isQueryBounded_keyPRFReduction (P := fun _ => MLKEM.mlkem512)
      (fun k x => k ++ x) A b κ
  · simpa [MLKEM.mlkem512] using MLKEM.isQueryBounded_encPRFReduction
      (P := fun _ => MLKEM.mlkem512) A b κ

/-! ### Unconditional concrete `..._of_reduction_within` transfers over `Subsingleton` domains -/

private theorem pmf_eq_one_of_subsingleton {α : Type*}
    (hsub : ∀ a b : α, a = b) (p : PMF α) (x : α) : p x = 1 := by
  have hs := p.tsum_coe
  rw [tsum_eq_single x (fun y hy => absurd (hsub y x) hy)] at hs
  exact hs

private theorem pmf_eq_of_subsingleton {α : Type*}
    (hsub : ∀ a b : α, a = b) (p q : PMF α) : p = q := by
  ext x
  rw [pmf_eq_one_of_subsingleton hsub p x, pmf_eq_one_of_subsingleton hsub q x]

private theorem lweEnsemble_subsingleton_indistinguishable
    (n m η : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (LWE.realEnsemble n m (fun _ => 0)
          (fun k => LWE.noiseLaw 0 (η k)) κ) (W κ))
      (fun (W : Distinguisher) κ =>
        distinguishingGame (LWE.uniformEnsemble n m (fun _ => 0) κ) (W κ))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro κ _ W _
  have hreal : LWE.realEnsemble n m (fun _ => 0) (fun k => LWE.noiseLaw 0 (η k)) κ =
      LWE.uniformEnsemble n m (fun _ => 0) κ := by
    have hinst : Subsingleton (ZMod (2 ^ 0)) := Nat.pow_zero 2 ▸ inferInstance
    have hsub : ∀ e₀ e₁ : Matrix (Fin (m κ)) (Fin (n κ + 1)) (ZMod (2 ^ 0)), e₀ = e₁ :=
      fun e₀ e₁ => funext fun i => funext fun j => @Subsingleton.elim _ hinst (e₀ i j) (e₁ i j)
    simp only [LWE.realEnsemble, LWE.uniformEnsemble]
    congr 1
    exact pmf_eq_of_subsingleton hsub _ _
  simp [hreal]

private theorem regev_subsingleton_indCPA_and_lorCPA_concrete :
    Game.IndistinguishableWithin
      (fun (A : Encryption.Adversary) κ =>
        ProbComp.eval (Encryption.game (fun _ => LWE.keyGenSerialized 2 4 0 1)
          (fun _ => Regev.encryptSerialized 2 4 0) A false κ))
      (fun (A : Encryption.Adversary) κ =>
        ProbComp.eval (Encryption.game (fun _ => LWE.keyGenSerialized 2 4 0 1)
          (fun _ => Regev.encryptSerialized 2 4 0) A true κ))
      (fun _ (_ : Unit) _ => True) (fun _ _ => Regev.hidingError 2 4 0) ∧
    Game.IndistinguishableWithin
      (fun (A : Encryption.LoRAdversary) κ =>
        ProbComp.eval (Regev.lorGameSerialized (fun _ => 2) (fun _ => 4) (fun _ => 0)
          (fun _ => 1) (fun _ => 3) A false κ))
      (fun (A : Encryption.LoRAdversary) κ =>
        ProbComp.eval (Regev.lorGameSerialized (fun _ => 2) (fun _ => 4) (fun _ => 0)
          (fun _ => 1) (fun _ => 3) A true κ))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 3 * Regev.hidingError 2 4 0) := by
  have hlwe := lweEnsemble_subsingleton_indistinguishable (fun _ => 2) (fun _ => 4) (fun _ => 1)
  have hInd := Regev.indCPAWithin_of_reduction_within
    (n := fun _ => 2) (m := fun _ => 4) (w := fun _ => 0) (η := fun _ => 1)
    (WithinA := fun _ (_ : Unit) _ => True) (fun _ r => r) (fun _ _ _ _ => trivial) hlwe
  have hLor := Regev.lorIndCPAWithin_of_reduction_within
    (n := fun _ => 2) (m := fun _ => 4) (w := fun _ => 0) (η := fun _ => 1)
    (Q := fun _ => 3) (WithinA := fun _ (_ : Unit) _ => True)
    (fun _ r => r) (fun _ _ _ _ => trivial) hlwe
  have he1 : (fun (_ : ℕ) (_ : Unit) => 2 * (0 : ℝ≥0) + Regev.hidingError 2 4 0) =
      fun _ _ => Regev.hidingError 2 4 0 := funext fun _ => funext fun _ => by simp
  have he2 : (fun (_ : ℕ) (_ : Unit) => 2 * (0 : ℝ≥0) + ((3 : ℕ) : ℝ≥0) * Regev.hidingError 2 4 0) =
      fun _ _ => 3 * Regev.hidingError 2 4 0 := funext fun _ => funext fun _ => by simp
  rw [he1] at hInd
  rw [he2] at hLor
  exact ⟨hInd, hLor⟩

private theorem dualRegev_subsingleton_indCPA_concrete :
    Game.IndistinguishableWithin
      (fun (A : Encryption.Adversary) κ =>
        ProbComp.eval (Encryption.game (fun _ => DualRegev.keyGenSerialized 2 4 0)
          (fun _ => DualRegev.encryptSerialized 2 4 0 1) A false κ))
      (fun (A : Encryption.Adversary) κ =>
        ProbComp.eval (Encryption.game (fun _ => DualRegev.keyGenSerialized 2 4 0)
          (fun _ => DualRegev.encryptSerialized 2 4 0 1) A true κ))
      (fun _ (_ : Unit) _ => True) (fun _ _ => DualRegev.hidingError 2 4 0) := by
  have hlwe :=
    lweEnsemble_subsingleton_indistinguishable (fun _ => 2) (fun _ => 4 + 1) (fun _ => 1)
  have hInd := DualRegev.indCPAWithin_of_reduction_within
    (n := fun _ => 2) (m := fun _ => 4) (w := fun _ => 0) (η := fun _ => 1)
    (WithinA := fun _ (_ : Unit) _ => True) (fun _ r => r) (fun _ _ _ _ => trivial) hlwe
  have he : (fun (_ : ℕ) (_ : Unit) => 2 * (0 : ℝ≥0) + DualRegev.hidingError 2 4 0) =
      fun _ _ => DualRegev.hidingError 2 4 0 := funext fun _ => funext fun _ => by simp
  rw [he] at hInd
  exact hInd

private theorem mlwe_subsingleton_indistinguishable
    (m d n : ℕ → ℕ)
    (l₁ : ∀ κ, PMF (Fin (d κ) → Fin (n κ) → ZMod 1))
    (l₂ : ∀ κ, PMF (Fin (m κ) → Fin (n κ) → ZMod 1)) :
    Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble m d n (fun _ => 1) l₁ l₂ κ) (W κ))
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble m d n (fun _ => 1) κ) (W κ))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro κ _ W _
  have hens : ModuleLWE.realEnsemble m d n (fun _ => 1) l₁ l₂ κ =
      ModuleLWE.uniformEnsemble m d n (fun _ => 1) κ := by
    have hsub : ∀ p q : Matrix (Fin (m κ)) (Fin (d κ)) (Fin (n κ) → ZMod 1) ×
        (Fin (m κ) → Fin (n κ) → ZMod 1), p = q := fun p q => Subsingleton.elim p q
    simp only [ModuleLWE.realEnsemble, ModuleLWE.uniformEnsemble]
    congr 1
    exact pmf_eq_of_subsingleton hsub _ _
  simp [hens]

private def mlkemSubsingletonParams : MLKEM.Params :=
  { n := 4, q := 1, k := 2, η₁ := 0, η₂ := 0, du := 1, dv := 1 }

private theorem mlkem_subsingleton_prf_eq (inLen : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (prfRealGame inLen (fun _ _ => []) D κ))
      (fun D κ => ProbComp.eval (prfIdealGame inLen (fun _ => 0) D κ))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro κ _ D _
  have hr : ∀ key query, prfOracle (fun _ _ => []) (inLen κ) key query = [] := fun _ _ => by
    simp [prfOracle]
  have hi : ∀ (table : BitString (inLen κ) → BitString 0) query,
      randomFunctionOracle (inLen κ) table query = [] := fun table query => by
    simp [randomFunctionOracle]
  have hreal : ProbComp.eval (prfRealGame inLen (fun _ _ => []) D κ) =
      ProbComp.eval ((D κ []).run fun _ => pure []) := by
    simp only [prfRealGame, ProbComp.eval_bind]
    have hfun : (fun (key : List Bool) =>
        ProbComp.eval ((D κ []).run fun request =>
          pure (prfOracle (fun _ _ => []) (inLen κ) key request.2))) =
        fun _ => ProbComp.eval ((D κ []).run fun _ => pure []) := by
      funext key; simp only [hr]
    rw [hfun, PMF.bind_const]
  have hideal : ProbComp.eval (prfIdealGame inLen (fun _ => 0) D κ) =
      ProbComp.eval ((D κ []).run fun _ => pure []) := by
    simp only [prfIdealGame, ProbComp.eval_bind]
    have hfun : (fun (table : BitString (inLen κ) → BitString 0) =>
        ProbComp.eval ((D κ []).run fun request =>
          pure (randomFunctionOracle (inLen κ) table request.2))) =
        fun _ => ProbComp.eval ((D κ []).run fun _ => pure []) := by
      funext table; simp only [hi]
    rw [hfun, PMF.bind_const]
  dsimp only
  rw [hreal, hideal]
  simp

private theorem mlkem_subsingleton_ideal_and_prf_concrete :
    let P := fun _ : ℕ => mlkemSubsingletonParams
    let F : List Bool → List Bool → List Bool := fun _ _ => []
    Game.IndistinguishableWithin
      (fun (A : Encryption.WordAdversary) κ =>
        ProbComp.eval (Encryption.gameOn (MLKEM.kpke P).IsMessagePair
          (MLKEM.kpke P).keyGen (MLKEM.kpke P).encrypt A false κ))
      (fun (A : Encryption.WordAdversary) κ =>
        ProbComp.eval (Encryption.gameOn (MLKEM.kpke P).IsMessagePair
          (MLKEM.kpke P).keyGen (MLKEM.kpke P).encrypt A true κ))
      (fun _ (_ : Unit) _ => True)
      (fun κ _ => (16 : ℝ≥0) / 2 ^ κ + (16 : ℝ≥0) / 2 ^ κ) ∧
    Game.IndistinguishableWithin
      (fun (A : Encryption.WordAdversary) κ =>
        ProbComp.eval (Encryption.gameOn (MLKEM.kpkePRF P F).IsMessagePair
          (MLKEM.kpkePRF P F).keyGen (MLKEM.kpkePRF P F).encrypt A false κ))
      (fun (A : Encryption.WordAdversary) κ =>
        ProbComp.eval (Encryption.gameOn (MLKEM.kpkePRF P F).IsMessagePair
          (MLKEM.kpkePRF P F).keyGen (MLKEM.kpkePRF P F).encrypt A true κ))
      (fun _ (_ : Unit) _ => True)
      (fun κ _ => (16 : ℝ≥0) / 2 ^ κ + (16 : ℝ≥0) / 2 ^ κ) := by
  let P := fun _ : ℕ => mlkemSubsingletonParams
  have hq : ∀ κ, NeZero (P κ).q := fun _ => ⟨Nat.succ_ne_zero 0⟩
  have hkey := mlwe_subsingleton_indistinguishable (fun k => (P k).k) (fun k => (P k).k)
    (fun k => (P k).n)
    (fun k => @MLKEM.cbdLaw (P k).k (P k).n (P k).q (P k).η₁ (hq k))
    (fun k => @MLKEM.cbdLaw (P k).k (P k).n (P k).q (P k).η₁ (hq k))
  have hct := mlwe_subsingleton_indistinguishable (fun k => (P k).k + 1) (fun k => (P k).k)
    (fun k => (P k).n)
    (fun k => @MLKEM.cbdLaw (P k).k (P k).n (P k).q (P k).η₁ (hq k))
    (fun k => @MLKEM.cbdLaw ((P k).k + 1) (P k).n (P k).q (P k).η₂ (hq k))
  have hIdeal := @MLKEM.indCPAWithin_kpkeIdealCoins_of_reduction_within Unit Unit Unit P hq
    (fun _ (_ : Unit) _ => True) (fun _ (_ : Unit) _ => True) (fun _ (_ : Unit) _ => True)
    (fun _ r => r) (fun _ r => r) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) hkey hct
  have hprfLen : (fun k => MLKEM.prfLen (P k)) = fun _ => 0 :=
    funext fun _ => by simp [P, mlkemSubsingletonParams, MLKEM.prfLen]
  have hPRF : Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (prfRealGame (fun k => MLKEM.nonceLen (P k)) (fun _ _ => []) D κ))
      (fun D κ => ProbComp.eval
        (prfIdealGame (fun k => MLKEM.nonceLen (P k)) (fun k => MLKEM.prfLen (P k)) D κ))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
    rw [hprfLen]
    exact mlkem_subsingleton_prf_eq (fun k => MLKEM.nonceLen (P k))
  have hKPKEPRF := @MLKEM.indCPAWithin_kpkePRF_of_reduction_within Unit Unit Unit Unit P hq
    (fun _ _ => []) (fun _ (_ : Unit) _ => True) (fun _ (_ : Unit) _ => True)
    (fun _ (_ : Unit) _ => True) (fun _ (_ : Unit) _ => True)
    (fun _ r => r) (fun _ r => r) (fun _ r => r) (fun _ r => r)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    hPRF hkey hct
  have he1 : (fun κ (_ : Unit) =>
      ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ + (2 * 0 + 2 * 0) +
        ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ) =
      fun κ _ => (16 : ℝ≥0) / 2 ^ κ + (16 : ℝ≥0) / 2 ^ κ :=
    funext fun κ => funext fun _ => by norm_num [P, mlkemSubsingletonParams]
  have he2 : (fun κ (_ : Unit) =>
      2 * (0 : ℝ≥0) + 2 * 0 + (((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ + (2 * 0 + 2 * 0) +
        ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ)) =
      fun κ _ => (16 : ℝ≥0) / 2 ^ κ + (16 : ℝ≥0) / 2 ^ κ :=
    funext fun κ => funext fun _ => by norm_num [P, mlkemSubsingletonParams]
  rw [he1] at hIdeal
  rw [he2] at hKPKEPRF
  exact ⟨hIdeal, hKPKEPRF⟩

/-! ### Non-vacuous concrete `< 1` refutations (zero `False` premises) -/

private noncomputable def dualRegevBitAdv : Encryption.Adversary where
  choose _ _ := pure ((false, true), [])
  guess _ _ ct := pure (ct.getD 1 false)

private def WithinBitChallenge (_κ _r : ℕ) (A : Encryption.Adversary) : Prop :=
  (∀ κ (pk : List Bool), ∀ ch ∈ (ProbComp.eval (A.choose κ pk)).support,
    ChoiceOut.msg₀ ch ≠ ChoiceOut.msg₁ ch) ∧
  (∀ κ (st : List Bool) (ct : Bool), ct ∈ [false, true] →
    ProbComp.eval (A.guess κ st [false, ct]) = PMF.pure ct)

private theorem dualRegev_zeroNoise_not_indCPA_lt_one (ε : ℕ → ℕ → ℝ≥0) (hε : ε 0 0 < 1) :
    WithinBitChallenge 0 0 dualRegevBitAdv ∧
    ¬ WithinBitChallenge 0 0
      { choose := fun _ _ => pure ((false, false), []), guess := fun _ _ _ => pure false } ∧
    ¬ Game.IndistinguishableWithin
      (fun (A : Encryption.Adversary) κ =>
        ProbComp.eval (Encryption.game (fun _ => DualRegev.keyGenSerialized 0 0 2)
          (fun _ => DualRegev.encryptSerialized 0 0 2 0) A false κ))
      (fun A κ =>
        ProbComp.eval (Encryption.game (fun _ => DualRegev.keyGenSerialized 0 0 2)
          (fun _ => DualRegev.encryptSerialized 0 0 2 0) A true κ))
      WithinBitChallenge ε := by
  have hadm : WithinBitChallenge 0 0 dualRegevBitAdv := by
    refine ⟨fun _ _ ch hc => ?_, fun _ _ _ _ => by simp [dualRegevBitAdv]⟩
    simp only [dualRegevBitAdv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
    subst hc
    decide
  have hrej : ¬ WithinBitChallenge 0 0
      { choose := fun _ _ => pure ((false, false), []), guess := fun _ _ _ => pure false } := by
    intro h
    exact (h.1 0 [] ((false, false), []) (by simp)) rfl
  have henc (pk : List Bool) (μ : Bool) :
      ProbComp.eval (DualRegev.encryptSerialized 0 0 2 0 pk μ) = PMF.pure [false, μ] := by
    have heq : DualRegev.encryptSerialized 0 0 2 0 pk μ =
        pure (DualRegev.encryptWithCoinsSerialized 0 0 2 pk μ
          { secret := [], error := [], scalarError := 0 }) := by
      simp [DualRegev.encryptSerialized, DualRegev.sampleEncCoinsSerialized]
    have hb0 : BitString.lowBits 2 0 = [false, false] := by decide
    have hb2 : BitString.lowBits 2 2 = [false, true] := by decide
    rw [heq, ProbComp.eval_pure]
    cases μ <;> simp [DualRegev.encryptWithCoinsSerialized, DualRegev.encryptEntry,
      List.range_succ, hb0, hb2]
  have hgame (μ : Bool) :
      ProbComp.eval (Encryption.game (fun _ => DualRegev.keyGenSerialized 0 0 2)
        (fun _ => DualRegev.encryptSerialized 0 0 2 0) dualRegevBitAdv μ 0) = PMF.pure μ := by
    rw [Encryption.eval_game]
    simp only [dualRegevBitAdv, ProbComp.eval_pure]
    have h1 : ∀ pk,
        ProbComp.eval (DualRegev.encryptSerialized 0 0 2 0 pk μ) = PMF.pure [false, μ] :=
      fun pk => henc pk μ
    cases μ <;> simp [h1]
  refine ⟨hadm, hrej, Game.IndistinguishableWithin.not_of_lt 0 0 dualRegevBitAdv hadm ?_⟩
  rw [hgame false, hgame true]
  simpa [Game.advantage, Game.succProbability] using hε

private noncomputable def regevZeroBitCt (b : Bool) : List Bool :=
  @Regev.serializeCiphertext 0 2 (Pi.single (M := fun _ => ZMod (2 ^ 2)) 0 (LWE.encodeBit 2 b))

private noncomputable def regevZeroBitAdv : Encryption.Adversary where
  choose _ _ := pure ((false, true), [])
  guess _ _ ct := pure (ct == regevZeroBitCt true)

private def WithinRegevZeroBit (_κ _r : ℕ) (A : Encryption.Adversary) : Prop :=
  (∀ κ (pk : List Bool), ∀ ch ∈ (ProbComp.eval (A.choose κ pk)).support,
    ChoiceOut.msg₀ ch ≠ ChoiceOut.msg₁ ch) ∧
  (∀ κ (st : List Bool), ProbComp.eval (A.guess κ st (regevZeroBitCt true)) = PMF.pure true)

private theorem regev_zeroNoise_not_indCPA_lt_one (ε : ℕ → ℕ → ℝ≥0) (hε : ε 0 0 < 1) :
    WithinRegevZeroBit 0 0 regevZeroBitAdv ∧
    ¬ WithinRegevZeroBit 0 0
      { choose := fun _ _ => pure ((false, false), []), guess := fun _ _ _ => pure false } ∧
    ¬ Game.IndistinguishableWithin
      (fun (A : Encryption.Adversary) κ =>
        ProbComp.eval (Encryption.game (fun _ => LWE.keyGenSerialized 0 0 2 0)
          (fun _ => Regev.encryptSerialized 0 0 2) A false κ))
      (fun A κ =>
        ProbComp.eval (Encryption.game (fun _ => LWE.keyGenSerialized 0 0 2 0)
          (fun _ => Regev.encryptSerialized 0 0 2) A true κ))
      WithinRegevZeroBit ε := by
  have hadm : WithinRegevZeroBit 0 0 regevZeroBitAdv := by
    refine ⟨fun _ _ ch hc => ?_, fun _ _ => by simp [regevZeroBitAdv]⟩
    simp only [regevZeroBitAdv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
    subst hc
    decide
  have hrej : ¬ WithinRegevZeroBit 0 0
      { choose := fun _ _ => pure ((false, false), []), guess := fun _ _ _ => pure false } := by
    intro h
    exact (h.1 0 [] ((false, false), []) (by simp)) rfl
  have henc (A : Regev.PublicKey 0 0 2) (μ : Bool) :
      ProbComp.eval (Regev.encryptSerialized 0 0 2 (Cslib.Matrix.toBinary A) μ) =
        PMF.pure (regevZeroBitCt μ) := by
    rw [Regev.eval_encryptSerialized_toBinary, Regev.eval_encrypt]
    have hu : (PMF.uniformOfFintype (Fin 0 → Bool)) = PMF.pure default :=
      pmf_eq_of_subsingleton (fun a b => Subsingleton.elim a b) _ _
    have hcw : Regev.encryptWithCoins A μ default =
        Pi.single (M := fun _ => ZMod (2 ^ 2)) 0 (LWE.encodeBit 2 μ) := by
      funext j
      simp [Regev.encryptWithCoins]
    rw [hu]
    simp only [PMF.map, PMF.pure_bind, Function.comp_def, hcw]
    rfl
  have hne : regevZeroBitCt false ≠ regevZeroBitCt true := by
    intro h
    have hd := congrArg (Regev.decryptSerialized 0 2 []) h
    have h0 : Regev.decryptSerialized 0 2 [] (regevZeroBitCt false) = false := by decide
    have h1 : Regev.decryptSerialized 0 2 [] (regevZeroBitCt true) = true := by decide
    rw [h0, h1] at hd
    exact Bool.false_ne_true hd
  have hgame (μ : Bool) :
      ProbComp.eval (Encryption.game (fun _ => LWE.keyGenSerialized 0 0 2 0)
        (fun _ => Regev.encryptSerialized 0 0 2) regevZeroBitAdv μ 0) = PMF.pure μ := by
    rw [Encryption.eval_game]
    rw [LWE.eval_keyGenSerialized_publicWord (fun _ => 0) (fun _ => 0) (fun _ => 2) (fun _ => 0) 0]
    have hp : LWE.publicMatrixLaw 0 0 (LWE.noiseLaw 2 0) = PMF.pure (0 : Regev.PublicKey 0 0 2) :=
      pmf_eq_of_subsingleton (fun a b => Subsingleton.elim a b) _ _
    simp only [LWE.realEnsemble, hp, PMF.map, PMF.pure_bind, Function.comp_def]
    simp only [regevZeroBitAdv, ProbComp.eval_pure]
    cases μ <;> simp [henc 0, beq_false_of_ne hne]
  refine ⟨hadm, hrej, Game.IndistinguishableWithin.not_of_lt 0 0 regevZeroBitAdv hadm ?_⟩
  rw [hgame false, hgame true]
  simpa [Game.advantage, Game.succProbability] using hε

private def mlkemDetParams : MLKEM.Params :=
  { n := 256, q := 3329, k := 1, η₁ := 0, η₂ := 0, du := 10, dv := 4 }

private noncomputable def mlkemDetCiphertext (b : Bool) : List Bool :=
  MLKEM.encodeCiphertext (P := mlkemDetParams)
    (MLKEM.compressCiphertext mlkemDetParams
      (0, MLKEM.messagePoly mlkemDetParams (fun _ => b)))

private noncomputable def headWordAdv : Encryption.WordAdversary where
  choose _ _ := pure ((List.replicate 256 false, List.replicate 256 true), [])
  guess _ _ ct := pure (ct == mlkemDetCiphertext true)

private def WithinDistinctMlkemWords (_κ _r : ℕ) (A : Encryption.WordAdversary) : Prop :=
  (∀ κ (pk : List Bool), ∀ ch ∈ (ProbComp.eval (A.choose κ pk)).support,
    ChoiceOut.msg₀ ch ≠ ChoiceOut.msg₁ ch ∧
      (ChoiceOut.msg₀ ch).length = 256 ∧
      (ChoiceOut.msg₁ ch).length = 256) ∧
  (∀ κ (st : List Bool), ProbComp.eval (A.guess κ st (mlkemDetCiphertext true)) = PMF.pure true)

private theorem mlkemDet_ciphertext_ne : mlkemDetCiphertext false ≠ mlkemDetCiphertext true := by
  have : NeZero mlkemDetParams.q := ⟨by decide⟩
  intro h
  have hc2 := (Prod.mk.inj (MLKEM.encCiphertextResidues.injective h)).2
  have hv := congrArg (·[0]?) hc2
  have hdiff :
      (MLKEM.compressPoly 3329 4 (MLKEM.messagePoly
        { n := 256, q := 3329, k := 1, η₁ := 0, η₂ := 0, du := 10, dv := 4 }
        fun _ => false) 0).val ≠
      (MLKEM.compressPoly 3329 4 (MLKEM.messagePoly
        { n := 256, q := 3329, k := 1, η₁ := 0, η₂ := 0, du := 10, dv := 4 }
        fun _ => true) 0).val := by
    decide
  simp only [MLKEM.compressCiphertext, polyResidues, List.getElem?_ofFn, mlkemDetParams] at hv
  by_cases h0 : 0 < 256
  · simp only [h0, ↓reduceDIte, Option.some.injEq] at hv
    exact hdiff hv
  · exact absurd (Nat.zero_lt_succ 255) h0

private theorem mlkemDet_eval_encrypt (pk : MLKEM.PublicKey mlkemDetParams) (b : Bool) :
    ProbComp.eval ((MLKEM.kpke fun _ => mlkemDetParams).encrypt 0
      (MLKEM.encodePublicKey (P := mlkemDetParams) pk) (List.replicate 256 b)) =
      PMF.pure (mlkemDetCiphertext b) := by
  have : NeZero mlkemDetParams.q := ⟨by decide⟩
  change ProbComp.eval (BitString.sampleList (MLKEM.coinLength mlkemDetParams) >>= fun coins =>
    pure (MLKEM.encDetWord mlkemDetParams
      (MLKEM.encodePublicKey (P := mlkemDetParams) pk) (List.replicate 256 b) coins)) = _
  rw [MLKEM.eval_encDetWord_sampleList]
  have hpoly : ProbComp.eval (MLKEM.samplePolyCBD mlkemDetParams.n mlkemDetParams.q 0) =
      PMF.pure 0 := by
    simp only [MLKEM.samplePolyCBD, ProbComp.sampleCenteredBinomial_zero,
      OracleComp.replicateFin_eq_pi, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_pi_pure, PMF.pure_bind]
    rfl
  have hvec : ProbComp.eval (MLKEM.sampleVecCBD mlkemDetParams.k mlkemDetParams.n
      mlkemDetParams.q 0) = PMF.pure 0 := by
    rw [MLKEM.sampleVecCBD, OracleComp.replicateFin_eq_pi]
    change ProbComp.eval (OracleComp.pi (fun _ : Fin 1 =>
      MLKEM.samplePolyCBD mlkemDetParams.n mlkemDetParams.q 0)) = PMF.pure 0
    rw [OracleComp.pi_succ, ProbComp.eval_bind, hpoly, PMF.pure_bind,
      OracleComp.pi_zero, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
    exact congrArg PMF.pure (funext fun i => by rw [Fin.eq_zero i]; rfl)
  have hcoins : ProbComp.eval (MLKEM.sampleCoins mlkemDetParams) = PMF.pure (0, 0, 0) := by
    change ProbComp.eval (do
      let r ← MLKEM.sampleVecCBD mlkemDetParams.k mlkemDetParams.n mlkemDetParams.q 0
      let e₁ ← MLKEM.sampleVecCBD mlkemDetParams.k mlkemDetParams.n mlkemDetParams.q 0
      let e₂ ← MLKEM.samplePolyCBD mlkemDetParams.n mlkemDetParams.q 0
      return (r, e₁, e₂)) = PMF.pure (0, 0, 0)
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, hvec, hpoly, PMF.pure_bind]
  rw [hcoins]
  simp only [PMF.map, PMF.pure_bind, Function.comp_def, mlkemDetCiphertext, MLKEM.encrypt,
    MLKEM.compressCiphertext, MLKEM.encryptRaw, innerPoly_zero_right, zero_add]
  have hsis : moduleSISMap pk.1.transpose
      (0 : Fin mlkemDetParams.k → Fin mlkemDetParams.n → ZMod mlkemDetParams.q) = 0 := by
    simp
  have hmsg : (fun i : Fin mlkemDetParams.n => (List.replicate 256 b).getD i.val false) =
      fun _ => b := funext fun i => by
    have hi : i.val < 256 := i.isLt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hi, ↓reduceIte,
      Option.getD_some]
  simp only [hsis, zero_add, hmsg]

private theorem mlkemDet_headWordAdv_not_indCPA_lt_one (ε : ℕ → ℕ → ℝ≥0) (hε : ε 0 0 < 1) :
    WithinDistinctMlkemWords 0 0 headWordAdv ∧
    ¬ WithinDistinctMlkemWords 0 0
      { choose := fun _ _ => pure ((List.replicate 256 false, List.replicate 256 false), []),
        guess := fun _ _ _ => pure false } ∧
    ¬ Game.IndistinguishableWithin
      (fun (A : Encryption.WordAdversary) κ =>
        ProbComp.eval (Encryption.gameOn (MLKEM.kpke fun _ => mlkemDetParams).IsMessagePair
          (MLKEM.kpke fun _ => mlkemDetParams).keyGen
          (MLKEM.kpke fun _ => mlkemDetParams).encrypt A false κ))
      (fun A κ =>
        ProbComp.eval (Encryption.gameOn (MLKEM.kpke fun _ => mlkemDetParams).IsMessagePair
          (MLKEM.kpke fun _ => mlkemDetParams).keyGen
          (MLKEM.kpke fun _ => mlkemDetParams).encrypt A true κ))
      WithinDistinctMlkemWords ε := by
  have hadm : WithinDistinctMlkemWords 0 0 headWordAdv := by
    refine ⟨fun _ _ ch hc => ?_, fun _ _ => ?_⟩
    · simp only [headWordAdv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
      subst hc
      refine ⟨?_, List.length_replicate, List.length_replicate⟩
      intro h
      have h0 := congrArg (·[0]?) h
      have hlt : (0 : ℕ) < 256 := Nat.zero_lt_succ 255
      rw [List.getElem?_replicate, List.getElem?_replicate] at h0
      simp only [hlt, ↓reduceIte] at h0
      cases h0
    · simp only [headWordAdv, ProbComp.eval_pure, beq_self_eq_true]
  have hrej : ¬ WithinDistinctMlkemWords 0 0
      { choose := fun _ _ => pure ((List.replicate 256 false, List.replicate 256 false), []),
        guess := fun _ _ _ => pure false } := by
    intro h
    exact (h.1 0 [] ((List.replicate 256 false, List.replicate 256 false), [])
      (by simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff])).1 rfl
  have : NeZero mlkemDetParams.q := ⟨by decide⟩
  have hgame (b : Bool) :
      ProbComp.eval (Encryption.gameOn (MLKEM.kpke fun _ => mlkemDetParams).IsMessagePair
        (MLKEM.kpke fun _ => mlkemDetParams).keyGen
        (MLKEM.kpke fun _ => mlkemDetParams).encrypt headWordAdv b 0) = PMF.pure b := by
    rw [Encryption.eval_gameOn]
    have hvalid (pk : List Bool) : Protocols.FujisakiOkamoto.WordPKE.IsMessagePair
        (MLKEM.kpke fun _ => mlkemDetParams) 0 pk (List.replicate 256 false)
        (List.replicate 256 true) = true := by
      simp only [Protocols.FujisakiOkamoto.WordPKE.IsMessagePair, MLKEM.kpke, mlkemDetParams,
        List.length_replicate, beq_self_eq_true, Bool.and_self]
    have hne : (mlkemDetCiphertext false == mlkemDetCiphertext true) = false :=
      beq_false_of_ne mlkemDet_ciphertext_ne
    have hkg : (MLKEM.kpke fun _ => mlkemDetParams).keyGen 0 =
        MLKEM.keyGenWord mlkemDetParams 0 := rfl
    rw [hkg, MLKEM.eval_keyGenWord]
    simp only [headWordAdv, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, hvalid, ↓reduceIte]
    cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ChoiceOut.msg₀, ChoiceOut.msg₁,
        mlkemDet_eval_encrypt, PMF.pure_bind, hne, beq_self_eq_true, PMF.bind_const]
  refine ⟨hadm, hrej, Game.IndistinguishableWithin.not_of_lt 0 0 headWordAdv hadm ?_⟩
  rw [hgame false, hgame true]
  simpa [Game.advantage, Game.succProbability] using hε

end CslibFrontierTests.Crypto.ConcreteLweMlkem
