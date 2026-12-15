/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.Encryption.Authenticated
import CslibFrontier.Crypto.Computational.Encryption.Authenticated.Concrete

/-!
# Tests for Authenticated Encryption and Chosen-Ciphertext Security

Provides concrete instantiations of `SymmetricCipher`, verifies oracle behavior on concrete inputs,
proves that `echoCipher` fails both `INDCPA` (via `not_indcpa_of_ciphertext_length_eq`,
Boneh–Shoup Example 5.1 / Exercise 5.10(a)) and `CiphertextIntegrity` (via an explicit zero-query
oracle-PPT adversary), and exercises the composed runtime certificates (`IsPPT`, `IsOraclePPT`) and
quantitative security bounds for Boneh–Shoup Theorem 9.1 (`AE ⇒ CCA`, displays (9.1)–(9.4)) on
`echoCipher`, including the decryption-query budgets `Qd = 0` and `Qd = 1`, the latter for an
adversary that makes one decryption query and so does not fit the budget `0`.

The one-time notions fail for `echoCipher` too: one encryption query of `(0ⁿ, 1ⁿ)` reveals the
challenge bit, so it is neither `OneTimeINDCPA` nor `OneTimeINDCCA`, and a zero-query adversary
breaks `OneTimeCiphertextIntegrity`. The one-time CPA game refuses the second query of the
two-query attack `detCPAAdversary`, which therefore has no advantage there.
-/

namespace CslibFrontierTests.Crypto.AuthenticatedEncryption

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Concrete unauthenticated identity cipher on `n`-bit messages. Used to witness that the
`SymmetricCipher` fields are satisfiable and to verify that both
`not_indcpa_of_ciphertext_length_eq` and `CiphertextIntegrity` reject deterministic unauthenticated
ciphers. -/
noncomputable def echoCipher : SymmetricCipher where
  keyGen _ := pure []
  encrypt _ _ msg := pure msg
  decrypt _ _ ct := some ct
  keyGen_ppt := by ppt
  encrypt_ppt := by ppt
  decrypt_polyTime := by polytime
  decrypt_encrypt := by
    intro _ _ _ msg _ ct hct
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    rfl

/-- Runtime bounds cover off-domain messages without changing the sampler's security parameter. -/
example : ∃ cap : ℕ → ℕ → ℕ,
    ComputableInPolyTime (fun p : ℕ × ℕ => cap p.1 p.2)
      (encProd encUnary encUnary) encUnary ∧
    ∀ n ℓ, ℓ ≤ cap n ℓ := by
  obtain ⟨cap, hcap, hbound⟩ := echoCipher.exists_ciphertext_length_bound
  refine ⟨cap, hcap, fun n ℓ => ?_⟩
  have h := hbound n ℓ [] (by simp [echoCipher, ProbComp.eval_pure])
    (List.replicate ℓ false) List.length_replicate (List.replicate ℓ false)
    (by simp [echoCipher, ProbComp.eval_pure])
  simpa only [List.length_replicate] using h

/-- The diagonal corollary bounds `n`-bit ciphertexts at security parameter `n`. -/
example : ∃ cap : ℕ → ℕ,
    ComputableInPolyTime cap encUnary encUnary ∧ ∀ n, n ≤ cap n := by
  obtain ⟨cap, hcap, hbound⟩ := echoCipher.exists_ciphertext_length_bound_of_length_eq
  refine ⟨cap, hcap, fun n => ?_⟩
  have h := hbound n [] (by simp [echoCipher, ProbComp.eval_pure])
    (List.replicate n false) List.length_replicate (List.replicate n false)
    (by simp [echoCipher, ProbComp.eval_pure])
  simpa only [List.length_replicate] using h

/-- Dropping the message-length argument would be false even for the native echo cipher. -/
example (n : ℕ) : ¬ ∃ cap : ℕ, ∀ msg : List Bool,
    ∀ ct ∈ (ProbComp.eval (echoCipher.encrypt n [] msg)).support, ct.length ≤ cap := by
  rintro ⟨cap, hcap⟩
  have h := hcap (List.replicate (cap + 1) false) (List.replicate (cap + 1) false)
    (by simp [echoCipher, ProbComp.eval_pure])
  simp only [List.length_replicate] at h
  omega

theorem echoCipher_ctLen : ∀ n, echoCipher.CiphertextLength n n := by
  intro n _ _ msg hmsg c hc
  change c ∈ (ProbComp.eval (pure msg)).support at hc
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
  subst hc
  exact hmsg

/-- `echoCipher` has zero ciphertext expansion (`c.length = n`), so by Boneh–Shoup Example 5.1 and
Exercise 5.10(a) (`SymmetricCipher.not_indcpa_of_ciphertext_length_eq`), it cannot satisfy
`INDCPA`. -/
theorem not_indcpa_echoCipher : ¬ echoCipher.INDCPA :=
  echoCipher.not_indcpa_of_ciphertext_length_eq echoCipher_ctLen

-- Wrong-length query to `ciEncryptionOracle` returns `[]` without modifying the queried list.
example :
    echoCipher.ciEncryptionOracle 2 [] ((), [true]) [] = pure ([], []) := by
  rfl

-- Valid `n`-bit query to `ciEncryptionOracle` records the produced ciphertext.
example :
    echoCipher.ciEncryptionOracle 2 [] ((), [true, false]) [] =
      pure ([true, false], [[true, false]]) := by
  rfl

-- In `ccaOracle`, querying decryption on a previously returned challenge ciphertext is rejected.
example :
    echoCipher.ccaOracle 2 [] false (true, [true, false]) [[true, false]] =
      pure ([], [[true, false]]) := by
  rfl

-- In `ccaOracle`, querying decryption on a fresh ciphertext returns
-- `encSilentOption encBits (some msg)`.
example :
    echoCipher.ccaOracle 2 [] false (true, [true, false]) [] =
      pure (encSilentOption encBits (some [true, false]), []) := by
  rfl

/-- `echoCipher` does not satisfy `CiphertextIntegrity`: a zero-query oracle-PPT adversary that
outputs `0^n` wins `ciGame` with probability `1` for every `n`. -/
theorem not_ciphertextIntegrity_echoCipher :
    ¬ echoCipher.CiphertextIntegrity := by
  intro hci
  let adversary : CIAdversary := fun n _ =>
    ProbOracleComp.sample (pure (List.replicate n false))
  have hadvBody : IsPPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => (pure (List.replicate p.1 false) : ProbComp (List Bool))) := by
    have hrep : ComputableInPolyTime
        (fun p : ℕ × List Bool => List.replicate p.1 false)
        (encProd encUnary encBits) encBits := by polytime
    exact hrep.isPPTOn
  have hadv : IsOraclePPT encBits adversary :=
    hadvBody.isOraclePPTOn.isOraclePPT
  have hneg := hci.negligible adversary hadv
  have heval (n : ℕ) :
      Game.succProbability (ProbComp.eval (echoCipher.ciGame adversary n)) = 1 := by
    simp [SymmetricCipher.ciGame, echoCipher, adversary, Game.succProbability]
  simp only [heval] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- Consequently, `echoCipher` is not an `AuthenticatedEncryption` scheme. -/
theorem not_authenticatedEncryption_echoCipher :
    ¬ echoCipher.AuthenticatedEncryption :=
  fun hae => not_ciphertextIntegrity_echoCipher hae.2

/-! ### Concrete Reduction Certificates and Quantitative Bounds on `echoCipher` -/

/-- Zero-query CCA adversary that always outputs `false`. -/
def zeroCCAAdversary : CCAAdversary :=
  fun _ _ => ProbOracleComp.sample (pure false)

theorem isOraclePPT_zeroCCAAdversary : IsOraclePPT encBool zeroCCAAdversary := by
  have hbody : IsPPTOn (encProd encUnary encBits) encBool
      (fun _ : ℕ × List Bool => (pure false : ProbComp Bool)) :=
    (ComputableInPolyTime.const false).isPPTOn
  exact hbody.isOraclePPTOn.isOraclePPT

theorem isQueryBounded_zeroCCAAdversary (n : ℕ) :
    (zeroCCAAdversary n []).IsQueryBounded 0 :=
  ProbOracleComp.IsQueryBounded.sample (pure false)

theorem isDecryptionQueryBounded_zeroCCAAdversary (n : ℕ) :
    SymmetricCipher.IsDecryptionQueryBounded (zeroCCAAdversary n []) 0 :=
  SymmetricCipher.isDecryptionQueryBounded_of_isQueryBounded (isQueryBounded_zeroCCAAdversary n)

theorem echoCipher_ctLenLE (n : ℕ) : echoCipher.CiphertextLengthLE n (id n) :=
  fun k hk msg hmsg ct hct => (echoCipher_ctLen n k hk msg hmsg ct hct).le

-- Composed closed-game `IsPPT` and Theorem 9.1 reduction `IsOraclePPT` certificates on
-- `echoCipher` with `ctBound = id` and `Q = 0`.
example (bit : Bool) :
    IsPPT encBool
      (fun n _ =>
        echoCipher.cpaGame (SymmetricCipher.ccaToCPAAdversary id zeroCCAAdversary) bit n) ∧
    IsPPT encBool
      (fun n _ =>
        echoCipher.ciGame
          (SymmetricCipher.ccaToCIAdversary id (fun _ => 0) bit zeroCCAAdversary) n) ∧
    IsPPT encBool
      (fun n _ =>
        echoCipher.ciGame
          (SymmetricCipher.ccaToCIHiddenBitAdversary id (fun _ => 0) zeroCCAAdversary) n) :=
  ⟨echoCipher.isPPT_cpaGame
    (SymmetricCipher.isOraclePPT_ccaToCPAAdversary ComputableInPolyTime.id'
      isOraclePPT_zeroCCAAdversary)
    bit,
   echoCipher.isPPT_ciGame
    (SymmetricCipher.isOraclePPT_ccaToCIAdversary ComputableInPolyTime.id'
      (ComputableInPolyTime.const 0) bit isOraclePPT_zeroCCAAdversary),
   echoCipher.isPPT_ciGame
    (SymmetricCipher.isOraclePPT_ccaToCIHiddenBitAdversary ComputableInPolyTime.id'
      (ComputableInPolyTime.const 0) isOraclePPT_zeroCCAAdversary)⟩

-- Quantitative Theorem 9.1 bounds instantiated on `echoCipher` and `zeroCCAAdversary`, with
-- `dyadicSize 0 = 2` evaluated and `echoCipher_ctLen` discharging the ciphertext-length premise.
example (n : ℕ) :
    (Game.advantage (ProbComp.eval (echoCipher.ccaGame zeroCCAAdversary false n))
        (ProbComp.eval (echoCipher.ccaGame zeroCCAAdversary true n)) : ℝ) ≤
      2 *
        (Game.succProbability
          (ProbComp.eval
            (echoCipher.ciGame
              (SymmetricCipher.ccaToCIAdversary id (fun _ => 0) false zeroCCAAdversary) n)) :
            ℝ) +
      (Game.advantage
        (ProbComp.eval
          (echoCipher.cpaGame (SymmetricCipher.ccaToCPAAdversary id zeroCCAAdversary) false n))
        (ProbComp.eval
          (echoCipher.cpaGame (SymmetricCipher.ccaToCPAAdversary id zeroCCAAdversary) true n)) :
          ℝ) +
      2 *
        (Game.succProbability
          (ProbComp.eval
            (echoCipher.ciGame
              (SymmetricCipher.ccaToCIAdversary id (fun _ => 0) true zeroCCAAdversary) n)) :
            ℝ) := by
  have hct (k : List Bool) (hk : k ∈ (ProbComp.eval (echoCipher.keyGen n)).support)
      (msg : List Bool) (hmsg : msg.length = n)
      (ct : List Bool) (hct : ct ∈ (ProbComp.eval (echoCipher.encrypt n k msg)).support) :
      ct.length ≤ id n :=
    (echoCipher_ctLen n k hk msg hmsg ct hct).le
  have h0 : dyadicSize 0 = 2 := by decide
  have hd : (dyadicSize 0 : ℝ) = 2 := by exact_mod_cast h0
  simpa [hd] using
    echoCipher.advantage_ccaGame_le id (fun _ => 0) zeroCCAAdversary n
      (isDecryptionQueryBounded_zeroCCAAdversary n) hct

example (n : ℕ) :
    (Game.advantage (ProbComp.eval (echoCipher.ccaGame zeroCCAAdversary false n))
        (ProbComp.eval (echoCipher.ccaGame zeroCCAAdversary true n)) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval
          (echoCipher.cpaGame (SymmetricCipher.ccaToCPAAdversary id zeroCCAAdversary) false n))
        (ProbComp.eval
          (echoCipher.cpaGame (SymmetricCipher.ccaToCPAAdversary id zeroCCAAdversary) true n)) :
          ℝ) +
      4 *
        (Game.succProbability
          (ProbComp.eval
            (echoCipher.ciGame
              (SymmetricCipher.ccaToCIHiddenBitAdversary id (fun _ => 0) zeroCCAAdversary) n)) :
            ℝ) := by
  have hd : 2 * (dyadicSize 0 : ℝ) = 4 := by
    have h0 : dyadicSize 0 = 2 := by decide
    rw [h0]
    norm_num
  simpa [hd] using
    echoCipher.advantage_ccaGame_le_two_mul id (fun _ => 0) zeroCCAAdversary n
      (isDecryptionQueryBounded_zeroCCAAdversary n) (echoCipher_ctLenLE n)

-- Boneh–Shoup (9.1), printed p. 363: the CCA advantage is twice the guessing advantage of the
-- bit-guessing game `Experiment.guessBit`, in which (9.4) is stated.
example (E : SymmetricCipher) (adversary : CCAAdversary) (n : ℕ) :
    Game.advantage (ProbComp.eval (E.ccaGame adversary false n))
        (ProbComp.eval (E.ccaGame adversary true n)) =
      2 * Game.guessingAdvantage
        (ProbComp.eval (Experiment.guessBit fun b => E.ccaGame adversary b n)) :=
  Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit fun b => E.ccaGame adversary b n

-- Bound (9.4) with factor `dyadicSize (Qd n - 1)`, instantiated at `Qd = 0`, where that factor is
-- `dyadicSize 0 = 2`.
example (n : ℕ) :
    (Game.guessingAdvantage (ProbComp.eval
        (Experiment.guessBit fun b => echoCipher.ccaGame zeroCCAAdversary b n)) : ℝ) ≤
      (Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit fun b =>
        echoCipher.cpaGame (SymmetricCipher.ccaToCPAAdversary id zeroCCAAdversary) b n)) : ℝ) +
      2 *
        (Game.succProbability
          (ProbComp.eval
            (echoCipher.ciGame
              (SymmetricCipher.ccaToCIHiddenBitAdversary id (fun _ => 0) zeroCCAAdversary) n)) :
            ℝ) := by
  have hd : (dyadicSize (0 - 1) : ℝ) = 2 := by
    have h0 : dyadicSize (0 - 1) = 2 := by decide
    exact_mod_cast h0
  simpa only [hd] using
    echoCipher.guessingAdvantage_guessBit_ccaGame_le id (fun _ => 0) zeroCCAAdversary n
      (isDecryptionQueryBounded_zeroCCAAdversary n) (echoCipher_ctLenLE n)

-- The factor-`2 * Qd` form of (9.4) at `Qd = 0`: the CI term vanishes, although the dyadic factor
-- above is `2`, so an adversary without decryption queries keeps exactly its CPA guessing advantage
-- as an upper bound.
example (n : ℕ) :
    (Game.guessingAdvantage (ProbComp.eval
        (Experiment.guessBit fun b => echoCipher.ccaGame zeroCCAAdversary b n)) : ℝ) ≤
      Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit fun b =>
        echoCipher.cpaGame (SymmetricCipher.ccaToCPAAdversary id zeroCCAAdversary) b n)) := by
  simpa using
    echoCipher.guessingAdvantage_guessBit_ccaGame_le_two_mul id (fun _ => 0) zeroCCAAdversary n
      (isDecryptionQueryBounded_zeroCCAAdversary n) (echoCipher_ctLenLE n)

-- The deviation from the book's factor `Qd`: at `Qd = 3` the index range `dyadicSize (Qd - 1)` is
-- `4`, above `Qd` and within `2 * Qd`.
example : dyadicSize (3 - 1) = 4 ∧ 3 < dyadicSize (3 - 1) ∧ dyadicSize (3 - 1) ≤ 2 * 3 := by
  decide

/-- One decryption query on the empty ciphertext, then a constant guess. -/
def decOnceCCAAdversary : CCAAdversary :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (true, ([] : List Bool))
    return false

theorem isDecryptionQueryBounded_decOnceCCAAdversary (n : ℕ) :
    SymmetricCipher.IsDecryptionQueryBounded (decOnceCCAAdversary n []) 1 := by
  unfold decOnceCCAAdversary
  exact OracleComp.IsCostBounded.bind (n := 1) (m := 0)
    (OracleComp.IsCostBounded.query _) fun _ => OracleComp.IsCostBounded.pure _ 0

-- The decryption budget can fail: one decryption query does not fit in the budget `0`.
example (n : ℕ) : ¬ SymmetricCipher.IsDecryptionQueryBounded (decOnceCCAAdversary n []) 0 := by
  intro h
  have h' := (OracleComp.IsCostBounded.liftBind_iff
    (q := (Sum.inr (true, ([] : List Bool)) : ℕ ⊕ (Bool × List Bool)))).mp h
  simp at h'

-- Bound (9.4) with factor `2 * Qd` at `Qd = 1`, for an adversary that spends its one decryption
-- query.
example (n : ℕ) :
    (Game.guessingAdvantage (ProbComp.eval
        (Experiment.guessBit fun b => echoCipher.ccaGame decOnceCCAAdversary b n)) : ℝ) ≤
      (Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit fun b =>
        echoCipher.cpaGame (SymmetricCipher.ccaToCPAAdversary id decOnceCCAAdversary) b n)) : ℝ) +
      2 *
        (Game.succProbability
          (ProbComp.eval
            (echoCipher.ciGame
              (SymmetricCipher.ccaToCIHiddenBitAdversary id (fun _ => 1) decOnceCCAAdversary) n)) :
            ℝ) := by
  simpa only [Nat.cast_one, mul_one] using
    echoCipher.guessingAdvantage_guessBit_ccaGame_le_two_mul id (fun _ => 1) decOnceCCAAdversary n
      (isDecryptionQueryBounded_decOnceCCAAdversary n) (echoCipher_ctLenLE n)

/-! ### One-Time Oracles, Games, and 1AE ⇒ 1CCA Bounds on `echoCipher` -/

-- First valid query to `oneTimeCPAEncryptionOracle` transitions `alreadyQueried` to `true`, and a
-- second valid query returns `[]`.
example :
    echoCipher.oneTimeCPAEncryptionOracle 2 [] false
      ((), encProd encBits encBits ([true, false], [false, true])) false =
      pure ([true, false], true) ∧
    echoCipher.oneTimeCPAEncryptionOracle 2 [] false
      ((), encProd encBits encBits ([true, false], [false, true])) true =
      pure ([], true) := by
  exact ⟨rfl, rfl⟩

-- First valid query to `oneTimeCIEncryptionOracle` records `[ct]`, and a second valid query returns
-- `[]` without modifying the queried list.
example :
    echoCipher.oneTimeCIEncryptionOracle 2 [] ((), [true, false]) [] =
      pure ([true, false], [[true, false]]) ∧
    echoCipher.oneTimeCIEncryptionOracle 2 [] ((), [false, true]) [[true, false]] =
      pure ([], [[true, false]]) := by
  exact ⟨rfl, rfl⟩

-- In `oneTimeCCAOracle`, the first encryption query succeeds, a second encryption query is
-- rejected, and decryption of the challenge ciphertext is rejected while fresh ciphertexts decrypt.
example :
    echoCipher.oneTimeCCAOracle 2 [] false
      (false, encProd encBits encBits ([true, false], [false, true])) [] =
      pure ([true, false], [[true, false]]) ∧
    echoCipher.oneTimeCCAOracle 2 [] false
      (false, encProd encBits encBits ([false, true], [true, false])) [[true, false]] =
      pure ([], [[true, false]]) ∧
    echoCipher.oneTimeCCAOracle 2 [] false (true, [true, false]) [[true, false]] =
      pure ([], [[true, false]]) ∧
    echoCipher.oneTimeCCAOracle 2 [] false (true, [false, true]) [[true, false]] =
      pure (encSilentOption encBits (some [false, true]), [[true, false]]) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `echoCipher` also fails `OneTimeCiphertextIntegrity` and `OneTimeAuthenticatedEncryption`. -/
theorem not_oneTimeCiphertextIntegrity_echoCipher :
    ¬ echoCipher.OneTimeCiphertextIntegrity := by
  intro hci
  let adversary : CIAdversary := fun n _ =>
    ProbOracleComp.sample (pure (List.replicate n false))
  have hadvBody : IsPPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => (pure (List.replicate p.1 false) : ProbComp (List Bool))) := by
    have hrep : ComputableInPolyTime
        (fun p : ℕ × List Bool => List.replicate p.1 false)
        (encProd encUnary encBits) encBits := by polytime
    exact hrep.isPPTOn
  have hadv : IsOraclePPT encBits adversary :=
    hadvBody.isOraclePPTOn.isOraclePPT
  have hneg := hci.negligible adversary hadv
  have heval (n : ℕ) :
      Game.succProbability (ProbComp.eval (echoCipher.ciOneTimeGame adversary n)) = 1 := by
    simp [SymmetricCipher.ciOneTimeGame, echoCipher, adversary, Game.succProbability]
  simp only [heval] at hneg
  exact not_negligible_const one_ne_zero hneg

theorem not_oneTimeAuthenticatedEncryption_echoCipher :
    ¬ echoCipher.OneTimeAuthenticatedEncryption :=
  fun hae => not_oneTimeCiphertextIntegrity_echoCipher hae.2

/-- Ask for one encryption of the pair `(0ⁿ, 1ⁿ)` and output the first bit of the answer. -/
def firstBitCPAAdversary : OracleDistinguisher :=
  fun n _ => do
    let c ← List.take n <$> ProbOracleComp.query
      ((), encProd encBits encBits (List.replicate n false, List.replicate n true))
    return c.headD false

theorem isOraclePPT_firstBitCPAAdversary : IsOraclePPT encBool firstBitCPAAdversary := by
  have hq : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        encProd encBits encBits (List.replicate p.1 false, List.replicate p.1 true))
      (encProd encUnary encBits) encBits := by
    polytime
  have hlim : ComputableInPolyTime
      (fun p : ℕ × List Bool => p.1) (encProd encUnary encBits) encUnary := by
    fun_prop
  have hout : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => p.2.headD false)
      (encProd (encProd encUnary encBits) encBits) encBool := by
    polytime
  unfold firstBitCPAAdversary
  exact ((IsOraclePPTOn.query_take () hq hlim).bind_with hout.isOraclePPTOn).isOraclePPT

/-- In the one-time game at a positive parameter, the single query is answered by the chosen
plaintext itself, so the adversary outputs the challenge bit. -/
theorem eval_cpaOneTimeGame_firstBitCPAAdversary (bit : Bool) (n : ℕ) :
    ProbComp.eval (echoCipher.cpaOneTimeGame firstBitCPAAdversary bit (n + 1)) = PMF.pure bit := by
  simp only [SymmetricCipher.cpaOneTimeGame, firstBitCPAAdversary, OracleComp.interpret_bind,
    OracleComp.interpret_map, OracleComp.interpret_pure, ProbOracleComp.interpret_query,
    StateT.run_bind, StateT.run_map, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure]
  unfold SymmetricCipher.oneTimeCPAEncryptionOracle
  dsimp only [StateT.run]
  simp only [undelimit_encProd_encBits, dropDelimited_encProd_encBits]
  cases bit <;> simp [echoCipher, List.replicate_succ]

/-- **`echoCipher` is not one-time IND-CPA**: one query has advantage `1` at every positive
parameter. -/
theorem not_oneTimeINDCPA_echoCipher : ¬ echoCipher.OneTimeINDCPA := by
  intro h
  have hneg := h firstBitCPAAdversary isOraclePPT_firstBitCPAAdversary
  have hcomp := hneg.shift 1
  have hconst : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := hcomp.congr fun n => by
    simp [eval_cpaOneTimeGame_firstBitCPAAdversary, Game.advantage, Game.succProbability]
  exact not_negligible_const one_ne_zero hconst

/-- The one-time game refuses the second query of the two-query attack `detCPAAdversary`, whose
answer is then `[]`: the adversary outputs `false` under both challenge bits, so the attack that
breaks multi-query `INDCPA` has no advantage here. -/
theorem eval_cpaOneTimeGame_detCPAAdversary (bit : Bool) (n : ℕ) :
    ProbComp.eval (echoCipher.cpaOneTimeGame (SymmetricCipher.detCPAAdversary id) bit (n + 1)) =
      PMF.pure false := by
  simp only [SymmetricCipher.cpaOneTimeGame, SymmetricCipher.detCPAAdversary, id_eq,
    OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_pure,
    ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_map, StateT.run_pure,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
  unfold SymmetricCipher.oneTimeCPAEncryptionOracle
  dsimp only [StateT.run]
  simp only [undelimit_encProd_encBits, dropDelimited_encProd_encBits]
  cases bit <;> simp [echoCipher, List.replicate_succ]

/-- The one-query attack sent through the encryption channel `(false, ·)` of the one-time CCA
oracle. -/
def firstBitCCAAdversary : CCAAdversary :=
  fun n _ => do
    let c ← List.take n <$> ProbOracleComp.query
      (false, encProd encBits encBits (List.replicate n false, List.replicate n true))
    return c.headD false

theorem isOraclePPT_firstBitCCAAdversary : IsOraclePPT encBool firstBitCCAAdversary := by
  have hq : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        encProd encBits encBits (List.replicate p.1 false, List.replicate p.1 true))
      (encProd encUnary encBits) encBits := by
    polytime
  have hlim : ComputableInPolyTime
      (fun p : ℕ × List Bool => p.1) (encProd encUnary encBits) encUnary := by
    fun_prop
  have hout : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => p.2.headD false)
      (encProd (encProd encUnary encBits) encBits) encBool := by
    polytime
  unfold firstBitCCAAdversary
  exact ((IsOraclePPTOn.query_take false hq hlim).bind_with hout.isOraclePPTOn).isOraclePPT

theorem eval_ccaOneTimeGame_firstBitCCAAdversary (bit : Bool) (n : ℕ) :
    ProbComp.eval (echoCipher.ccaOneTimeGame firstBitCCAAdversary bit (n + 1)) = PMF.pure bit := by
  simp only [SymmetricCipher.ccaOneTimeGame, firstBitCCAAdversary, OracleComp.interpret_bind,
    OracleComp.interpret_map, OracleComp.interpret_pure, ProbOracleComp.interpret_query,
    StateT.run_bind, StateT.run_map, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure]
  unfold SymmetricCipher.oneTimeCCAOracle
  dsimp only [StateT.run]
  simp only [undelimit_encProd_encBits, dropDelimited_encProd_encBits]
  cases bit <;> simp [echoCipher, List.replicate_succ]

/-- **`echoCipher` is not one-time IND-CCA**: the same single encryption query has advantage `1`
at every positive parameter. -/
theorem not_oneTimeINDCCA_echoCipher : ¬ echoCipher.OneTimeINDCCA := by
  intro h
  have hneg := h firstBitCCAAdversary isOraclePPT_firstBitCCAAdversary
  have hcomp := hneg.shift 1
  have hconst : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := hcomp.congr fun n => by
    simp [eval_ccaOneTimeGame_firstBitCCAAdversary, Game.advantage, Game.succProbability]
  exact not_negligible_const one_ne_zero hconst

-- Composed closed-game `IsPPT` certificates for one-time games and encryption-query preservation
-- certificates for the Theorem 9.1 reductions.
example (bit : Bool) (n : ℕ) :
    IsPPT encBool (fun n _ => echoCipher.cpaOneTimeGame
      (SymmetricCipher.ccaToCPAAdversary id zeroCCAAdversary) bit n) ∧
    IsPPT encBool (fun n _ => echoCipher.ciOneTimeGame
      (SymmetricCipher.ccaToCIAdversary id (fun _ => 0) bit zeroCCAAdversary) n) ∧
    IsPPT encBool (fun n _ => echoCipher.ccaOneTimeGame zeroCCAAdversary bit n) ∧
    (SymmetricCipher.ccaToCPAAdversary id zeroCCAAdversary n []).IsQueryBounded 0 ∧
    (SymmetricCipher.ccaToCIAdversary id (fun _ => 0) bit zeroCCAAdversary n []).IsQueryBounded 0 ∧
    (SymmetricCipher.ccaToCIHiddenBitAdversary id (fun _ => 0) zeroCCAAdversary n []).IsQueryBounded
      0 :=
  ⟨echoCipher.isPPT_cpaOneTimeGame
    (SymmetricCipher.isOraclePPT_ccaToCPAAdversary ComputableInPolyTime.id'
      isOraclePPT_zeroCCAAdversary)
    bit,
   echoCipher.isPPT_ciOneTimeGame
    (SymmetricCipher.isOraclePPT_ccaToCIAdversary ComputableInPolyTime.id'
      (ComputableInPolyTime.const 0) bit isOraclePPT_zeroCCAAdversary),
   echoCipher.isPPT_ccaOneTimeGame isOraclePPT_zeroCCAAdversary bit,
   SymmetricCipher.isQueryBounded_ccaToCPAAdversary id zeroCCAAdversary n []
    (isQueryBounded_zeroCCAAdversary n),
   SymmetricCipher.isQueryBounded_ccaToCIAdversary id (fun _ => 0) bit zeroCCAAdversary n []
    (isQueryBounded_zeroCCAAdversary n),
   SymmetricCipher.isQueryBounded_ccaToCIHiddenBitAdversary id (fun _ => 0) zeroCCAAdversary n []
    (isQueryBounded_zeroCCAAdversary n)⟩

-- Quantitative 1AE ⇒ 1CCA Theorem 9.1 bounds instantiated on `echoCipher` and `zeroCCAAdversary`.
example (n : ℕ) :
    (Game.advantage (ProbComp.eval (echoCipher.ccaOneTimeGame zeroCCAAdversary false n))
        (ProbComp.eval (echoCipher.ccaOneTimeGame zeroCCAAdversary true n)) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval
          (echoCipher.cpaOneTimeGame
            (SymmetricCipher.ccaToCPAAdversary id zeroCCAAdversary) false n))
        (ProbComp.eval
          (echoCipher.cpaOneTimeGame
            (SymmetricCipher.ccaToCPAAdversary id zeroCCAAdversary) true n)) :
          ℝ) +
      4 *
        (Game.succProbability
          (ProbComp.eval
            (echoCipher.ciOneTimeGame
              (SymmetricCipher.ccaToCIHiddenBitAdversary id (fun _ => 0) zeroCCAAdversary) n)) :
            ℝ) := by
  have hd : 2 * (dyadicSize 0 : ℝ) = 4 := by
    have h0 : dyadicSize 0 = 2 := by decide
    rw [h0]
    norm_num
  simpa [hd] using
    echoCipher.advantage_ccaOneTimeGame_le_two_mul id (fun _ => 0) zeroCCAAdversary n
      (isDecryptionQueryBounded_zeroCCAAdversary n) (echoCipher_ctLenLE n)

-- Boneh–Shoup (9.2), printed p. 363: the one-time CCA advantage is twice the guessing advantage of
-- the one-time bit-guessing game.
example (E : SymmetricCipher) (adversary : CCAAdversary) (n : ℕ) :
    Game.advantage (ProbComp.eval (E.ccaOneTimeGame adversary false n))
        (ProbComp.eval (E.ccaOneTimeGame adversary true n)) =
      2 * Game.guessingAdvantage
        (ProbComp.eval (Experiment.guessBit fun b => E.ccaOneTimeGame adversary b n)) :=
  Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit fun b => E.ccaOneTimeGame adversary b n

-- One-time bound (9.4) with factor `dyadicSize (Qd n - 1)` at `Qd = 0`.
example (n : ℕ) :
    (Game.guessingAdvantage (ProbComp.eval
        (Experiment.guessBit fun b => echoCipher.ccaOneTimeGame zeroCCAAdversary b n)) : ℝ) ≤
      (Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit fun b =>
        echoCipher.cpaOneTimeGame (SymmetricCipher.ccaToCPAAdversary id zeroCCAAdversary) b n)) :
        ℝ) +
      2 *
        (Game.succProbability
          (ProbComp.eval
            (echoCipher.ciOneTimeGame
              (SymmetricCipher.ccaToCIHiddenBitAdversary id (fun _ => 0) zeroCCAAdversary) n)) :
            ℝ) := by
  have hd : (dyadicSize (0 - 1) : ℝ) = 2 := by
    have h0 : dyadicSize (0 - 1) = 2 := by decide
    exact_mod_cast h0
  simpa only [hd] using
    echoCipher.guessingAdvantage_guessBit_ccaOneTimeGame_le id (fun _ => 0) zeroCCAAdversary n
      (isDecryptionQueryBounded_zeroCCAAdversary n) (echoCipher_ctLenLE n)

-- Encryption queries cost nothing in the decryption budget: the one-query attack
-- `firstBitCCAAdversary` is decryption-query bounded by `0`.
example (n : ℕ) : SymmetricCipher.IsDecryptionQueryBounded (firstBitCCAAdversary n []) 0 := by
  unfold firstBitCCAAdversary
  refine OracleComp.IsCostBounded.bind (n := 0) (m := 0) ?_ fun _ =>
    OracleComp.IsCostBounded.pure _ 0
  simp only [OracleComp.isCostBounded_map_iff]
  exact OracleComp.IsCostBounded.query _

-- Concrete finite AE ⇒ CCA and 1AE ⇒ 1CCA bounds, `Qd = 0` reductions, `< 1` regime criteria,
-- and asymptotic recovery from `AEWithinQueries` / `Game.WithinQueries`.
example (n : ℕ) :
    ProbComp.eval (echoCipher.ccaGame zeroCCAAdversary false n) =
      ProbComp.eval (echoCipher.cpaGame (SymmetricCipher.ccaToCPAAdversary id zeroCCAAdversary)
        false n) ∧
    ProbComp.eval (echoCipher.ccaOneTimeGame zeroCCAAdversary false n) =
      ProbComp.eval (echoCipher.cpaOneTimeGame
        (SymmetricCipher.ccaToCPAAdversary id zeroCCAAdversary) false n) ∧
    (Game.guessingAdvantage (ProbComp.eval
        (Experiment.guessBit fun b => echoCipher.ccaOneTimeGame zeroCCAAdversary b n)) : ℝ) ≤
      (Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit fun b =>
        echoCipher.cpaOneTimeGame (SymmetricCipher.ccaToCPAAdversary id zeroCCAAdversary) b n)) :
        ℝ) ∧
    (Game.advantage (ProbComp.eval (echoCipher.ccaGame zeroCCAAdversary false n))
        (ProbComp.eval (echoCipher.ccaGame zeroCCAAdversary true n)) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval
          (echoCipher.cpaGame (SymmetricCipher.ccaToCPAAdversary id zeroCCAAdversary) false n))
        (ProbComp.eval
          (echoCipher.cpaGame (SymmetricCipher.ccaToCPAAdversary id zeroCCAAdversary) true n)) :
        ℝ) ∧
    (Game.advantage (ProbComp.eval (echoCipher.ccaOneTimeGame zeroCCAAdversary false n))
        (ProbComp.eval (echoCipher.ccaOneTimeGame zeroCCAAdversary true n)) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval (echoCipher.cpaOneTimeGame
          (SymmetricCipher.ccaToCPAAdversary id zeroCCAAdversary) false n))
        (ProbComp.eval (echoCipher.cpaOneTimeGame
          (SymmetricCipher.ccaToCPAAdversary id zeroCCAAdversary) true n)) : ℝ) := by
  have hq0 := isDecryptionQueryBounded_zeroCCAAdversary n
  have hct := echoCipher_ctLenLE n
  refine ⟨eval_ccaGame_of_isDecryptionQueryBounded_zero echoCipher id zeroCCAAdversary false n hq0
      hct,
    eval_ccaOneTimeGame_of_isDecryptionQueryBounded_zero echoCipher id zeroCCAAdversary false n hq0
      hct, ?_, ?_, ?_⟩
  · simpa using guessingAdvantage_guessBit_ccaOneTimeGame_le_two_mul echoCipher id (fun _ => 0)
      zeroCCAAdversary n hq0 hct
  · have hsum := advantage_ccaGame_le_sum_cpa_ci echoCipher id (fun _ => 0)
      zeroCCAAdversary n hq0 hct
    have h4 := advantage_ccaGame_le_four_mul echoCipher id (fun _ => 0) zeroCCAAdversary n hq0 hct
    simpa only [Finset.range_zero, Finset.sum_empty, add_zero] using hsum.trans (by
      simpa only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero, mul_zero,
        zero_mul] using le_rfl.trans (le_of_eq (by
        have _ := h4
        ring)))
  · simpa using advantage_ccaOneTimeGame_le_four_mul echoCipher id (fun _ => 0)
      zeroCCAAdversary n hq0 hct

example (E : SymmetricCipher) {εCPA εCI : ℕ → ℕ → ℝ≥0}
    (hCPA : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaGame adv true n)) Game.WithinQueries εCPA)
    (hCI : Game.SuccWithin (fun adv n => ProbComp.eval (E.ciGame adv n)) Game.WithinQueries εCI)
    (hnegCPA : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible fun n => εCPA n (Q n))
    (hnegCI : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q →
      Negligible fun n => (Q n : ℝ≥0) * εCI n (Q n))
    {adv : CCAAdversary} {n q : ℕ} (hq : Game.WithinQueries n q adv) :
    AEWithinQueries n (q + 1, q + 1) adv ∧
    Game.IndistinguishableWithin
      (fun a m => ProbComp.eval (E.ccaGame a false m))
      (fun a m => ProbComp.eval (E.ccaGame a true m))
      AEWithinQueries (fun m r => εCPA m r.1 + 2 * (r.2 : ℝ≥0) * εCI m r.1) ∧
    Game.IndistinguishableWithin
      (fun a m => ProbComp.eval (E.ccaGame a false m))
      (fun a m => ProbComp.eval (E.ccaGame a true m))
      Game.WithinQueries (fun m k => εCPA m k + 2 * (k : ℝ≥0) * εCI m k) ∧
    ((1 / 8 : ℝ≥0) + 2 * ((3 : ℕ) : ℝ≥0) * (1 / 32 : ℝ≥0) < 1) ∧
    ((1 / 8 : ℝ≥0) + 4 * ((3 : ℕ) : ℝ≥0) * (1 / 64 : ℝ≥0) < 1) ∧
    E.INDCCA :=
  ⟨aeWithinQueries_mono (Nat.le_succ _) (Nat.le_succ _) (aeWithinQueries_of_withinQueries hq),
   cca_indistinguishableWithin_queries_of_ae E hCPA hCI,
   cca_withinQueries_of_ae E hCPA hCI,
   ae_cca_bound_lt_one_of (εCPA := 1 / 8) (εCI := 1 / 32) (qd := 3)
     (by norm_num) (lt_tsub_iff_right.mpr (by norm_num)),
   oneTimeAE_cca_bound_lt_one_of (ε1CPA := 1 / 8) (ε1CI := 1 / 64) (qd := 3)
     (by norm_num) (lt_tsub_iff_right.mpr (by norm_num)),
   indcca_of_ae_withinQueries E hCPA hCI hnegCPA hnegCI⟩

example (E : SymmetricCipher) {ε1CPAGuess ε1CPA ε1CI : ℕ → ℕ → ℝ≥0}
    (h1CPAGuess : ∀ n q adv, Game.WithinQueries n q adv →
      Game.guessingAdvantage
        (ProbComp.eval (Experiment.guessBit fun b => E.cpaOneTimeGame adv b n)) ≤
        ε1CPAGuess n q)
    (h1CPA : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv true n)) Game.WithinQueries ε1CPA)
    (h1CI : Game.SuccWithin
      (fun adv n => ProbComp.eval (E.ciOneTimeGame adv n)) Game.WithinQueries ε1CI)
    (hnegCPA : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible fun n => ε1CPA n (Q n))
    (hnegCI : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q →
      Negligible fun n => (Q n : ℝ≥0) * ε1CI n (Q n))
    {n : ℕ} {r : ℕ × ℕ} {adv : CCAAdversary} (hadv : AEWithinQueries n r adv) :
    Game.guessingAdvantage
        (ProbComp.eval (Experiment.guessBit fun b => E.ccaOneTimeGame adv b n)) ≤
      ε1CPAGuess n r.1 +
        (if r.2 = 0 then 0 else (dyadicSize (r.2 - 1) : ℝ≥0) * ε1CI n r.1) ∧
    Game.IndistinguishableWithin
      (fun a m => ProbComp.eval (E.ccaOneTimeGame a false m))
      (fun a m => ProbComp.eval (E.ccaOneTimeGame a true m))
      AEWithinQueries
      (fun m s => ε1CPA m s.1 +
        (if s.2 = 0 then 0 else 2 * (dyadicSize (s.2 - 1) : ℝ≥0) * ε1CI m s.1)) ∧
    Game.IndistinguishableWithin
      (fun a m => ProbComp.eval (E.ccaOneTimeGame a false m))
      (fun a m => ProbComp.eval (E.ccaOneTimeGame a true m))
      AEWithinQueries (fun m s => ε1CPA m s.1 + 4 * (s.2 : ℝ≥0) * ε1CI m s.1) ∧
    E.OneTimeINDCCA :=
  ⟨ccaOneTime_guessingAdvantage_le_of_queries E h1CPAGuess h1CI hadv,
   ccaOneTime_indistinguishableWithin_queries_of_oneTimeAE E h1CPA h1CI,
   ccaOneTime_indistinguishableWithin_four_mul_queries_of_oneTimeAE E h1CPA h1CI,
   oneTimeINDCCA_of_oneTimeAE_withinQueries E h1CPA h1CI hnegCPA hnegCI⟩

-- Non-vacuous `1AE ⇒ 1CCA` witness (`otpLinearHashCipher id`), `< 1` regime (`n = 4, qd = 3`),
-- multi-query `INDCPA` failure, and exact `(1, 3)` linear-`Qd` sharpness attack (`tagGuessCCAAdv`).
example (adv1 : OracleDistinguisher) (adv2 : CIAdversary) (adv3 : CCAAdversary)
    (hadv3 : AEWithinQueries 4 (1, 3) adv3) :
    Game.advantage
        (ProbComp.eval
          ((otpLinearHashCipher id ComputableInPolyTime.id').cpaOneTimeGame adv1 false 4))
        (ProbComp.eval
          ((otpLinearHashCipher id ComputableInPolyTime.id').cpaOneTimeGame adv1 true 4)) = 0 ∧
    Game.succProbability
        (ProbComp.eval ((otpLinearHashCipher id ComputableInPolyTime.id').ciOneTimeGame adv2 4)) ≤
      ((2 : ℝ≥0) ^ 4)⁻¹ ∧
    (Game.advantage
        (ProbComp.eval
          ((otpLinearHashCipher id ComputableInPolyTime.id').ccaOneTimeGame adv3 false 4))
        (ProbComp.eval
          ((otpLinearHashCipher id ComputableInPolyTime.id').ccaOneTimeGame adv3 true 4)) < 1) ∧
    (otpLinearHashCipher id ComputableInPolyTime.id').OneTimeAuthenticatedEncryption ∧
    (otpLinearHashCipher id ComputableInPolyTime.id').OneTimeINDCCA ∧
    ¬ (otpLinearHashCipher id ComputableInPolyTime.id').INDCPA ∧
    AEWithinQueries 1 (1, 3) (tagGuessCCAAdv (fun _ => 2) (fun _ => 3)) ∧
    Game.advantage
        (ProbComp.eval ((otpLinearHashCipher (fun _ => 2) (by fun_prop)).ccaOneTimeGame
          (tagGuessCCAAdv (fun _ => 2) (fun _ => 3)) false 1))
        (ProbComp.eval ((otpLinearHashCipher (fun _ => 2) (by fun_prop)).ccaOneTimeGame
          (tagGuessCCAAdv (fun _ => 2) (fun _ => 3)) true 1)) = 3 / 4 := by
  refine ⟨otpLinearHashCipher_oneTimeCPA_zero id ComputableInPolyTime.id' adv1 4,
    otpLinearHashCipher_oneTimeCI_le id ComputableInPolyTime.id' adv2 4, ?_,
    oneTimeAuthenticatedEncryption_otpLinearHashCipher, oneTimeINDCCA_otpLinearHashCipher,
    not_indcpa_otpLinearHashCipher id ComputableInPolyTime.id',
    aeWithinQueries_tagGuessCCAAdv (fun _ => 2) (fun _ => 3) 1, ?_⟩
  · exact (otpLinearHashCipher_ccaOneTime_indistinguishableWithin_queries id
      ComputableInPolyTime.id' 4 (1, 3) adv3 hadv3).trans_lt (by norm_num)
  · exact (advantage_ccaOneTimeGame_otpLinearHashCipher_tagGuess (fun _ => 2) (fun _ => 3)
      (by fun_prop) (by norm_num : 1 ≤ 1) (by norm_num : 3 ≤ 2 ^ 2)).trans (by norm_num)

-- Malleability (`otpCipher` separates `OneTimeINDCPA` from `OneTimeINDCCA`) and
-- missing-integrity (`constForgeExtension` preserves CCA yet fails `1CI` at `0` queries).
example (E : SymmetricCipher) (adv1 : OracleDistinguisher) {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hcca : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.ccaGame adv false n))
      (fun adv n => ProbComp.eval (E.ccaGame adv true n)) AEWithinQueries ε)
    {adv2 : CCAAdversary} {n : ℕ} {r : ℕ × ℕ} (hadv2 : AEWithinQueries n r adv2)
    (h1lt : ε 1 (1, 1) < 1) {εCI : ℕ → ℕ → ℝ≥0} (hltCI : εCI 1 0 < 1) :
    Game.advantage (ProbComp.eval (otpCipher.cpaOneTimeGame adv1 false 2))
        (ProbComp.eval (otpCipher.cpaOneTimeGame adv1 true 2)) = 0 ∧
    otpCipher.OneTimeINDCPA ∧
    AEWithinQueries 2 (1, 1)
      (SymmetricCipher.maulCCAAdversary (fun _ ct => ct.map Bool.not) false id) ∧
    Game.advantage
        (ProbComp.eval (otpCipher.ccaOneTimeGame
          (SymmetricCipher.maulCCAAdversary (fun _ ct => ct.map Bool.not) false id) false 2))
        (ProbComp.eval (otpCipher.ccaOneTimeGame
          (SymmetricCipher.maulCCAAdversary (fun _ ct => ct.map Bool.not) false id) true 2)) = 1 ∧
    Game.advantage
        (ProbComp.eval (otpCipher.ccaOneTimeGame
          (SymmetricCipher.maulCCAAdversary (fun _ ct => ct.map Bool.not) false id) false 1))
        (ProbComp.eval (otpCipher.ccaOneTimeGame
          (SymmetricCipher.maulCCAAdversary (fun _ ct => ct.map Bool.not) false id) true 1)) = 1 ∧
    ¬ otpCipher.OneTimeINDCCA ∧
    ¬ Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval (otpCipher.ccaOneTimeGame adv false m))
      (fun adv m => ProbComp.eval (otpCipher.ccaOneTimeGame adv true m))
      AEWithinQueries ε ∧
    AEWithinQueries n r (SymmetricCipher.simConstForgeCCA false id (fun _ _ => 0) adv2) ∧
    Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval ((SymmetricCipher.constForgeExtension E).ccaGame adv false m))
      (fun adv m => ProbComp.eval ((SymmetricCipher.constForgeExtension E).ccaGame adv true m))
      AEWithinQueries ε ∧
    ¬ Game.SuccWithin
      (fun adv m => ProbComp.eval ((SymmetricCipher.constForgeExtension E).ciOneTimeGame adv m))
      Game.WithinQueries εCI := by
  have hotpCt : otpCipher.CiphertextLengthLE 1 (id 1) := fun k hk msg hmsg ct hct => by
    simp only [otpCipher, ProbComp.eval_pure, BitString.eval_sampleList,
      PMF.mem_support_pure_iff] at hk hct
    subst hct
    simp [BitString.length_of_mem_support_uniformList hk, hmsg]
  have hotpMaul : ∀ bit, ∀ k ∈ (ProbComp.eval (otpCipher.keyGen 1)).support,
      ∀ ct ∈ (ProbComp.eval (otpCipher.encrypt 1 k (List.replicate 1 bit))).support,
        (fun _ ct => ct.map Bool.not) 1 ct ≠ ct ∧
          otpCipher.decrypt 1 k ((fun _ ct => ct.map Bool.not) 1 ct) =
            some (List.replicate 1 (cond false bit !bit)) := by
    intro bit k hk ct hct
    simp only [otpCipher, ProbComp.eval_pure, BitString.eval_sampleList,
      PMF.mem_support_pure_iff] at hk hct
    subst hct
    have hkL := BitString.length_of_mem_support_uniformList hk
    have hcL : (List.zipWith xor k (List.replicate 1 bit)).length = 1 := by simp [hkL]
    refine ⟨fun hEq => ?_, ?_⟩
    · have h0 := congrArg List.head? hEq
      rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 <
          (List.zipWith xor k (List.replicate 1 bit)).length)) with ⟨b, bs, hcons⟩
      rw [hcons] at h0
      cases b <;> simp at h0
    · simp only [otpCipher, List.length_map, hcL, beq_self_eq_true, ↓reduceIte, Bool.cond_false]
      congr 1
      refine List.ext_getElem (by simp [hkL]) fun i hi1 hi2 => ?_
      simp [List.getElem_zipWith]
  refine ⟨otpCipher_oneTimeCPA_zero adv1 2, otpCipher_oneTimeINDCPA,
    aeWithinQueries_maulCCAAdversary _ false id 2,
    advantage_ccaOneTimeGame_otpCipher_bitFlip_eq_one (by norm_num : 1 ≤ 2),
    advantage_ccaOneTimeGame_maulCCAAdversary_eq_one otpCipher false id (by norm_num : 1 ≤ 1)
      hotpCt hotpMaul,
    not_oneTimeINDCCA_otpCipher,
    not_ccaOneTime_indistinguishableWithin_of_maul otpCipher (maul := fun _ ct => ct.map Bool.not)
      false id (by norm_num : 1 ≤ 1) hotpCt hotpMaul h1lt,
    aeWithinQueries_simConstForgeCCA false id (fun _ _ => 0) hadv2,
    constForgeExtension_cca_indistinguishableWithin_queries E hcca,
    not_ciOneTime_succWithin_constForgeExtension E hltCI⟩

end CslibFrontierTests.Crypto.AuthenticatedEncryption
