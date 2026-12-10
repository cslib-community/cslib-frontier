/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Encryption.HalfBlockPRP.CCA
import CslibFrontier.Crypto.Computational.LubyRackoff
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Crypto.Computational.Encryption.Bitwise
import CslibFrontier.Crypto.Computational.Encryption.LoRCPA.FromSingle
import CslibFrontier.Crypto.Computational.GoldwasserMicali
import CslibFrontier.Crypto.Computational.LWE.Regev.Security
import CslibFrontier.Crypto.Computational.Paillier.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Crypto.Computational.Encryption.CCA
import CslibFrontier.Crypto.Computational.Encryption.CCA.Multi
import CslibFrontier.Crypto.Computational.Encryption.Hybrid
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Word
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.WordBridge

/-!
# Half-Block PRP CCA, LoR-CPA From Single-Message, and DEM/CCA Nonvacuity Tests

Consolidated counterexamples, reductions, and non-vacuity witnesses for symmetric CCA/CPA
and DEM/CCA security definitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Merged.HalfBlockPRPCCA

/-
# Module client tests for IND-CCA security of half-block strong-PRP encryption

Exercises the public surface of `CslibFrontier.Crypto.Computational.Encryption.HalfBlockPRP.CCA`
as an ordinary `module` client (with plain `import`s and no `import all`), covering:

* **`Q = 0` boundary on `idCipher`:** a zero-query `CCAAdversary` gives zero query budget on
  `ccaToStrongPRPAdversary`, exact game coincidence
  `eval_strongPRPRealGame_ccaToStrongPRPAdversary`, and a zero additive birthday/switching loss in
  `BlockCipher.advantage_ccaGame_halfBlockCipher_le`.
* **`Q = 2` boundary and non-vacuity of `F.StrongPRP` on `idCipher`:**
  1. Replaying a returned challenge ciphertext directly to the decryption oracle (`(true, ct)`) is
     answered locally with `[]` in both experiments, giving advantage `0`.
  2. Flipping the first bit of the returned `2 * (n + 1)`-bit challenge ciphertext modifies only the
     `n + 1`-bit nonce prefix while producing a fresh ciphertext `ct' ≠ ct`, so a `2`-query
     `IsOraclePPT encBool` CCA adversary recovers the challenge bit with probability `1` against
     `idCipher.halfBlockCipher` (`¬ (idCipher.halfBlockCipher _).INDCCA`), and instantiating
     `BlockCipher.advantage_ccaGame_halfBlockCipher_le` at `Q = 2` (`(2 : ℕ).choose 2 = 1`) forces
     the strong-PRP advantages of `ccaToStrongPRPAdversary false/true` against `idCipher` to sum to
     at least `1 - (2 ^ (n + 1))⁻¹ - 2 * ((2 ^ (n + 1))⁻¹) ^ 2`.
* **Reduction efficiency (`isOraclePPT_ccaToStrongPRPAdversary`):** checked on concrete zero-query
  and adaptive two-query `CCAAdversary` witnesses.
* **Missing plaintext integrity (`not_encForge_halfBlockCipher`) and Boneh–Shoup Exercise 9.12(a) /
  Theorem 9.1 remark (`StrongPRP.indcca_halfBlockCipher`, `exists_indcca_not_integrity`):**
  checked both over an arbitrary strong PRP and over the four-round Feistel strong PRP built from
  any `PseudorandomFunction`.
-/

namespace CslibFrontierTests.Crypto.HalfBlockPRPCCA

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Toy identity block cipher on `2 * n`-bit blocks with `n`-bit keys: a permutation for every key,
but not a strong PRP. -/
private def idCipher : BlockCipher where
  keyLen := id
  blockLen n := 2 * n
  keyLen_polyTime := ComputableInPolyTime.id'
  blockLen_polyTime := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
    ComputableInPolyTime.id'
  encrypt _ _ block := block
  decrypt _ _ block := block
  encrypt_polyTime := by polytime
  decrypt_polyTime := by polytime
  length_encrypt _ _ _ _ hblock := hblock
  length_decrypt _ _ _ _ hblock := hblock
  decrypt_encrypt _ _ _ _ _ := rfl
  encrypt_decrypt _ _ _ _ _ := rfl

private theorem blockLen_idCipher (n : ℕ) : idCipher.blockLen n = 2 * n := rfl

private noncomputable abbrev idHalfBlock : SymmetricCipher :=
  idCipher.halfBlockCipher blockLen_idCipher

/- ### 1. `Q = 0` boundary on `idCipher` -/

/-- Zero-query CCA adversary returning `false`. -/
private def zeroCCAAdversary : CCAAdversary :=
  fun _ _ => pure false

theorem isOraclePPT_zeroCCAAdversary : IsOraclePPT encBool zeroCCAAdversary := by
  have h : IsOraclePPTOn (encProd encUnary encBits) encBool
      (fun p : ℕ × List Bool => zeroCCAAdversary p.1 p.2) := by
    ppt [zeroCCAAdversary]
  exact h.isOraclePPT

example (bit : Bool) :
    IsOraclePPT encBool (ccaToStrongPRPAdversary bit zeroCCAAdversary) :=
  isOraclePPT_ccaToStrongPRPAdversary isOraclePPT_zeroCCAAdversary bit

example (bit : Bool) (n : ℕ) :
    (ccaToStrongPRPAdversary bit zeroCCAAdversary n []).IsQueryBounded 0 :=
  isQueryBounded_ccaToStrongPRPAdversary bit zeroCCAAdversary n [] (.pure false 0)

example (bit : Bool) (n : ℕ) :
    ProbComp.eval (idCipher.strongPRPRealGame (ccaToStrongPRPAdversary bit zeroCCAAdversary) n) =
      PMF.pure false := by
  rw [eval_strongPRPRealGame_ccaToStrongPRPAdversary idCipher blockLen_idCipher]
  have h : ProbComp.eval (idHalfBlock.ccaGame zeroCCAAdversary bit n) =
      (BitString.uniformList n).map (fun _ => false) := by
    simp [SymmetricCipher.ccaGame, zeroCCAAdversary, idCipher, BlockCipher.halfBlockCipher]
  exact h.trans (PMF.map_const _ false)

-- At `Q = 0`, `0.choose 2 = 0`, so the ideal birthday/switching error term in
-- `advantage_ccaGame_halfBlockCipher_le` vanishes identically.
theorem advantage_ccaGame_idHalfBlock_zeroCCAAdversary_le (n : ℕ) :
    (Game.advantage
        (ProbComp.eval (idHalfBlock.ccaGame zeroCCAAdversary false n))
        (ProbComp.eval (idHalfBlock.ccaGame zeroCCAAdversary true n)) : ℝ) ≤
      Game.advantage
        (ProbComp.eval (idCipher.strongPRPRealGame
          (ccaToStrongPRPAdversary false zeroCCAAdversary) n))
        (ProbComp.eval (strongPRPIdealGame idCipher.blockLen
          (ccaToStrongPRPAdversary false zeroCCAAdversary) n)) +
      Game.advantage
        (ProbComp.eval (idCipher.strongPRPRealGame
          (ccaToStrongPRPAdversary true zeroCCAAdversary) n))
        (ProbComp.eval (strongPRPIdealGame idCipher.blockLen
          (ccaToStrongPRPAdversary true zeroCCAAdversary) n)) := by
  simpa using
    idCipher.advantage_ccaGame_halfBlockCipher_le blockLen_idCipher zeroCCAAdversary n 0
      (.pure false 0)

/- ### 2. `Q = 2` boundary: challenge replay vs. nonce-bit malleability on `idCipher` -/

/-- Two-query CCA adversary that encrypts `(0^n, 1^n)` to obtain `ct` and immediately replays the
same `ct` to the decryption oracle, testing whether the reply is non-empty (`ct != []` rejected as
`[]`). -/
private def replayChallengeCCAAdversary : CCAAdversary :=
  fun n _ => do
    let ct ← List.take (2 * n) <$> ProbOracleComp.query
      (false, encProd encBits encBits (List.replicate n false, List.replicate n true))
    let dec ← List.take (n + 1) <$> ProbOracleComp.query (true, ct)
    return !dec.isEmpty

theorem isQueryBounded_replayChallengeCCAAdversary (n : ℕ) :
    (replayChallengeCCAAdversary n []).IsQueryBounded 2 := by
  unfold replayChallengeCCAAdversary
  refine OracleComp.IsCostBounded.bind (n := 1) (m := 1) ?_ fun ct =>
    OracleComp.IsCostBounded.bind (n := 1) (m := 0) ?_ fun _ => .pure _ 0
  · simp only [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _
  · simp only [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _

-- Replaying the returned challenge ciphertext to the decryption oracle answers `[]` in both
-- experiments, so the adversary always outputs `false` and gets advantage `0`.
theorem eval_ccaGame_idHalfBlock_replayChallengeCCAAdversary (bit : Bool) (n : ℕ) :
    ProbComp.eval (idHalfBlock.ccaGame replayChallengeCCAAdversary bit n) = PMF.pure false := by
  simp only [SymmetricCipher.ccaGame, replayChallengeCCAAdversary,
    OracleComp.interpret_bind, OracleComp.interpret_pure, OracleComp.interpret_map,
    ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_pure, StateT.run_map,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def]
  dsimp only [SymmetricCipher.ccaOracle, idHalfBlock, idCipher, BlockCipher.halfBlockCipher,
    StateT.run]
  simp only [encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
    List.length_replicate, beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun k _ => ?_).trans
    (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun r hr => ?_).trans
    (PMF.bind_const _ _)
  rw [BitString.eval_sampleList] at hr
  have hrLen := BitString.length_of_mem_support_uniformList hr
  have hmbLen : (if bit then List.replicate n true else List.replicate n false).length = n := by
    cases bit <;> simp
  have htake : List.take (2 * n)
      (r ++ if bit then List.replicate n true else List.replicate n false) =
      r ++ if bit then List.replicate n true else List.replicate n false :=
    List.take_of_length_le (by rw [List.length_append, hrLen, hmbLen, Nat.two_mul])
  simp [htake]

/-- Two-query CCA adversary that queries `(0^n, 1^n)`, flips the first bit of the returned
ciphertext (a nonce bit when `n ≥ 1`, producing a fresh ciphertext `ct' ≠ ct` that bypasses the
challenge-replay guard while preserving the `n`-bit message suffix under `idCipher`), decrypts
`ct'`, and checks whether the decrypted plaintext is `some (1^n)`. -/
private def flipNonceCCAAdversary : CCAAdversary :=
  fun n _ => do
    let ct ← List.take (2 * n) <$> ProbOracleComp.query
      (false, encProd encBits encBits (List.replicate n false, List.replicate n true))
    let dec ← List.take (n + 1) <$> ProbOracleComp.query (true, (!ct.headD false) :: ct.tail)
    return dec == encSilentOption encBits (some (List.replicate n true))

theorem isQueryBounded_flipNonceCCAAdversary (n : ℕ) :
    (flipNonceCCAAdversary n []).IsQueryBounded 2 := by
  unfold flipNonceCCAAdversary
  refine OracleComp.IsCostBounded.bind (n := 1) (m := 1) ?_ fun ct =>
    OracleComp.IsCostBounded.bind (n := 1) (m := 0) ?_ fun _ => .pure _ 0
  · simp only [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _
  · simp only [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _

theorem isOraclePPT_flipNonceCCAAdversary : IsOraclePPT encBool flipNonceCCAAdversary := by
  have h : IsOraclePPTOn (encProd encUnary encBits) encBool
      (fun p : ℕ × List Bool => flipNonceCCAAdversary p.1 p.2) := by
    ppt [flipNonceCCAAdversary]
  exact h.isOraclePPT

theorem isOraclePPT_ccaToStrongPRPAdversary_flipNonce (bit : Bool) :
    IsOraclePPT encBool (ccaToStrongPRPAdversary bit flipNonceCCAAdversary) :=
  isOraclePPT_ccaToStrongPRPAdversary isOraclePPT_flipNonceCCAAdversary bit

-- At security parameter `n + 1`, `flipNonceCCAAdversary` recovers `bit` with certainty against
-- `idCipher.halfBlockCipher`.
theorem eval_ccaGame_idHalfBlock_flipNonceCCAAdversary (bit : Bool) (n : ℕ) :
    ProbComp.eval (idHalfBlock.ccaGame flipNonceCCAAdversary bit (n + 1)) = PMF.pure bit := by
  simp only [SymmetricCipher.ccaGame, flipNonceCCAAdversary,
    OracleComp.interpret_bind, OracleComp.interpret_pure, OracleComp.interpret_map,
    ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_pure, StateT.run_map,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def]
  dsimp only [SymmetricCipher.ccaOracle, idHalfBlock, idCipher, BlockCipher.halfBlockCipher,
    StateT.run]
  simp only [encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
    List.length_replicate, beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure bit) fun k _ => ?_).trans
    (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure bit) fun r hr => ?_).trans
    (PMF.bind_const _ _)
  rw [BitString.eval_sampleList] at hr
  have hrLen := BitString.length_of_mem_support_uniformList hr
  obtain ⟨r₀, rTail, rfl⟩ : ∃ b tl, r = b :: tl := by
    cases r with
    | nil => simp at hrLen
    | cons b tl => exact ⟨b, tl, rfl⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hrLen
  have hmbLen :
      (if bit then List.replicate (n + 1) true else List.replicate (n + 1) false).length =
        n + 1 := by
    cases bit <;> simp
  have htake : List.take (2 * (n + 1))
      (r₀ :: (rTail ++
        if bit then List.replicate (n + 1) true else List.replicate (n + 1) false)) =
      r₀ :: (rTail ++
        if bit then List.replicate (n + 1) true else List.replicate (n + 1) false) :=
    List.take_of_length_le (by
      rw [List.length_cons, List.length_append, hrLen, hmbLen, Nat.two_mul]
      omega)
  have hne :
      ((!r₀) :: (rTail ++
        if bit then List.replicate (n + 1) true else List.replicate (n + 1) false)) ≠
      (r₀ :: (rTail ++
        if bit then List.replicate (n + 1) true else List.replicate (n + 1) false)) := by
    intro h
    have := List.cons.inj h |>.1
    cases r₀ <;> simp at this
  have hlen' :
      ((!r₀) :: (rTail ++
        if bit then List.replicate (n + 1) true else List.replicate (n + 1) false)).length =
      2 * (n + 1) := by
    rw [List.length_cons, List.length_append, hrLen, hmbLen, Nat.two_mul]
    omega
  have hdrop :
      List.drop (n + 1) ((!r₀) :: (rTail ++
        if bit then List.replicate (n + 1) true else List.replicate (n + 1) false)) =
      (if bit then List.replicate (n + 1) true else List.replicate (n + 1) false) := by
    change List.drop (n + 1) (((!r₀) :: rTail) ++ _) = _
    exact List.drop_left' (by simp [hrLen])
  simp only [List.cons_append, htake, List.headD_cons, List.tail_cons, List.contains_cons,
    List.contains_nil, Bool.or_false, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte,
    hlen', beq_self_eq_true, ProbComp.eval_pure, hdrop, encSilentOption_some, encBits_apply]
  have htakeDec :
      List.take (n + 1 + 1)
        (true :: if bit then List.replicate (n + 1) true else List.replicate (n + 1) false) =
      (true :: if bit then List.replicate (n + 1) true else List.replicate (n + 1) false) :=
    List.take_of_length_le (by rw [List.length_cons, hmbLen])
  rw [PMF.pure_bind, htakeDec]
  cases bit <;> simp

-- Consequently `idCipher.halfBlockCipher` is NOT `INDCCA`, witnessing that `F.StrongPRP` cannot be
-- omitted in `BlockCipher.StrongPRP.indcca_halfBlockCipher`.
theorem not_indcca_idHalfBlock : ¬ idHalfBlock.INDCCA := by
  intro hcca
  have ht : Filter.Tendsto (fun n : ℕ => Game.advantage
      (ProbComp.eval (idHalfBlock.ccaGame flipNonceCCAAdversary false (n + 1)))
      (ProbComp.eval (idHalfBlock.ccaGame flipNonceCCAAdversary true (n + 1))))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using
      ((hcca flipNonceCCAAdversary isOraclePPT_flipNonceCCAAdversary) 0).comp
        (Filter.tendsto_add_atTop_nat 1)
  have h1 : (fun n : ℕ => Game.advantage
      (ProbComp.eval (idHalfBlock.ccaGame flipNonceCCAAdversary false (n + 1)))
      (ProbComp.eval (idHalfBlock.ccaGame flipNonceCCAAdversary true (n + 1)))) =
      fun _ => (1 : ℝ≥0) := by
    ext n
    rw [eval_ccaGame_idHalfBlock_flipNonceCCAAdversary false n,
      eval_ccaGame_idHalfBlock_flipNonceCCAAdversary true n]
    simp [Game.advantage, Game.succProbability]
  rw [h1] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

-- Concrete `Q = 2` check on `advantage_ccaGame_halfBlockCipher_le`: since `(2 : ℕ).choose 2 = 1`
-- and `flipNonceCCAAdversary` achieves CCA advantage `1` at `n + 1`, the two strong-PRP advantages
-- of `ccaToStrongPRPAdversary false/true flipNonceCCAAdversary` against `idCipher` must make up at
-- least `1 - ((2 ^ (n + 1))⁻¹ + 2 * ((2 ^ (n + 1))⁻¹) ^ 2)`.
theorem one_sub_le_sum_strongPRPAdvantage_flipNonce (n : ℕ) :
    1 - (((2 : ℝ) ^ (n + 1))⁻¹ + 2 * (((2 : ℝ) ^ (n + 1))⁻¹) ^ 2) ≤
      Game.advantage
        (ProbComp.eval (idCipher.strongPRPRealGame
          (ccaToStrongPRPAdversary false flipNonceCCAAdversary) (n + 1)))
        (ProbComp.eval (strongPRPIdealGame idCipher.blockLen
          (ccaToStrongPRPAdversary false flipNonceCCAAdversary) (n + 1))) +
      Game.advantage
        (ProbComp.eval (idCipher.strongPRPRealGame
          (ccaToStrongPRPAdversary true flipNonceCCAAdversary) (n + 1)))
        (ProbComp.eval (strongPRPIdealGame idCipher.blockLen
          (ccaToStrongPRPAdversary true flipNonceCCAAdversary) (n + 1))) := by
  have hle := idCipher.advantage_ccaGame_halfBlockCipher_le blockLen_idCipher
    flipNonceCCAAdversary (n + 1) 2 (isQueryBounded_flipNonceCCAAdversary (n + 1))
  rw [eval_ccaGame_idHalfBlock_flipNonceCCAAdversary false n,
    eval_ccaGame_idHalfBlock_flipNonceCCAAdversary true n] at hle
  have hone : (Game.advantage (PMF.pure false) (PMF.pure true) : ℝ) = 1 := by
    simp [Game.advantage, Game.succProbability]
  have hchoose : ((2 : ℕ).choose 2 : ℝ) = 1 := by norm_num
  rw [hone, hchoose, one_mul, mul_one] at hle
  linarith

/- ### 3. Missing plaintext integrity and asymptotic security endpoints -/

example (n : ℕ) :
    ProbComp.eval (idHalfBlock.encForgeGame idCipher.allOnesForger n) = PMF.pure true :=
  idCipher.eval_encForgeGame_halfBlockCipher_allOnesForger blockLen_idCipher n

example : ¬ idHalfBlock.EncForge :=
  idCipher.not_encForge_halfBlockCipher blockLen_idCipher

example {F : BlockCipher} (hF : F.StrongPRP) (hblock : ∀ n, F.blockLen n = 2 * n) :
    (F.halfBlockCipher hblock).INDCCA ∧ ¬ (F.halfBlockCipher hblock).EncForge :=
  ⟨hF.indcca_halfBlockCipher hblock, F.not_encForge_halfBlockCipher hblock⟩

example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    ∃ E : SymmetricCipher, E.INDCCA ∧ ¬ E.CiphertextIntegrity ∧ ¬ E.EncForge :=
  hprf.exists_indcca_not_integrity

example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    let F := lubyRackoff4Cipher family hprf.polyTime hprf.length_eq
    (F.halfBlockCipher (fun _ => rfl)).INDCCA ∧
      ¬ (F.halfBlockCipher (fun _ => rfl)).CiphertextIntegrity ∧
      ¬ (F.halfBlockCipher (fun _ => rfl)).EncForge :=
  ⟨hprf.strongPRP_lubyRackoff4Cipher.indcca_halfBlockCipher (fun _ => rfl),
    BlockCipher.not_ciphertextIntegrity_halfBlockCipher _ (fun _ => rfl),
    BlockCipher.not_encForge_halfBlockCipher _ (fun _ => rfl)⟩

end CslibFrontierTests.Crypto.HalfBlockPRPCCA

end CslibFrontierTests.Crypto.Merged.HalfBlockPRPCCA

section

namespace LoRCPAFromSingleTests

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Encryption Turing.MultiTapeTM

private def constKeyGen (_ : ℕ) : ProbComp (List Bool × List Bool) := pure ([], [])
private def constBitEncrypt (_ : ℕ) (_ : List Bool) (_ : Bool) : ProbComp (List Bool) :=
  pure [false]
private def constWordEncrypt (_ : ℕ) (_ _ : List Bool) : ProbComp (List Bool) := pure [false]

private noncomputable def constWordAdv : WordLoRAdversary where
  start _ _ := pure []
  query _ st tr := pure (([(tr.headD []).headD false], [false]), st)
  guess _ _ tr := pure (tr.length == 3)

private lemma isPPT_constWordAdv : LoRAdversaryOf.IsPPT encBits constWordAdv where
  start := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  query := by
    apply ComputableInPolyTime.isPPTOn
    have htr : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) => x.2.2.headD [])
        encLoRStageInput encBits :=
      (ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits) []).comp
        (by fun_prop)
    have hbit : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) => (x.2.2.headD []).headD false)
        encLoRStageInput encBool :=
      (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp htr
    have hmsg0 : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) => [(x.2.2.headD []).headD false])
        encLoRStageInput encBits :=
      (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits) fun b => [b]).comp hbit
    exact (hmsg0.prod (ComputableInPolyTime.const [false])).prod (by fun_prop)
  guess := by
    apply ComputableInPolyTime.isPPTOn
    polytime
  state_growth := ⟨fun n => n, by fun_prop, fun _ _ _ r hr => by
    simp only [constWordAdv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
    subst hr; simp [ChoiceOut.state]⟩
  msg_length_le := ⟨4, 0, fun _ _ _ r hr => by
    simp only [constWordAdv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    simp [ChoiceOut.msgs, encProd_apply, encBits_apply]⟩

/-- Hybrid endpoint identities match left (`bit = false`) at `0` and right (`bit = true`) at
`split ≥ Q n`. -/
theorem constHybridEndpoints (n : ℕ) :
    ProbComp.eval (lorHybridGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        constKeyGen constWordEncrypt (fun _ => 3) constWordAdv 0 n) =
      ProbComp.eval (lorGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        constKeyGen constWordEncrypt (fun _ => 3) constWordAdv false n) ∧
    ProbComp.eval (lorHybridGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        constKeyGen constWordEncrypt (fun _ => 3) constWordAdv 3 n) =
      ProbComp.eval (lorGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        constKeyGen constWordEncrypt (fun _ => 3) constWordAdv true n) :=
  ⟨eval_lorHybridGameOn_zero _ _ _ _ _ n,
   eval_lorHybridGameOn_of_le _ _ _ _ _ (Nat.le_refl 3)⟩

private def leakBitEncrypt (_ : ℕ) (_ : List Bool) (m : Bool) : ProbComp (List Bool) := pure [m]

/-- Asks `(false, true)` twice and outputs `true` iff both replies are `[true]`. -/
private noncomputable def bothAdv : LoRAdversary where
  start _ _ := pure []
  query _ _ _ := pure ((false, true), [])
  guess _ _ tr := pure (tr == [[true], [true]])

private theorem advantage_bothAdv (n : ℕ) :
    Game.advantage
      (ProbComp.eval (lorGame constKeyGen leakBitEncrypt (fun _ => 2) bothAdv false n))
      (ProbComp.eval (lorGame constKeyGen leakBitEncrypt (fun _ => 2) bothAdv true n)) = 1 := by
  simp [lorGameOn, lorDistinguisherOn, lorRunOn, lorStepOn, OracleComp.iterate_succ,
    OracleComp.iterate_zero, constKeyGen, leakBitEncrypt, bothAdv, Game.advantage,
    Game.succProbability]

/-- `advantage_lorGameOn_eq` where neither side vanishes: against the bit-leaking scheme with
`Q n = 2`, the certified `lorToSingle` has advantage exactly `1 / dyadicSize 2 = 1 / 4`. -/
theorem leak_exact_eq (n : ℕ) :
    Game.advantage
      (ProbComp.eval (game constKeyGen leakBitEncrypt
        (lorToSingle (fun _ _ _ _ => true) leakBitEncrypt (fun _ => 2) bothAdv) false n))
      (ProbComp.eval (game constKeyGen leakBitEncrypt
        (lorToSingle (fun _ _ _ _ => true) leakBitEncrypt (fun _ => 2) bothAdv) true n)) =
      1 / 4 := by
  have h := advantage_lorGameOn_eq (fun _ _ _ _ => true) constKeyGen leakBitEncrypt (fun _ => 2)
    bothAdv n
  have h4 : dyadicSize 2 = 4 := by decide
  rw [advantage_bothAdv, h4] at h
  rw [eq_div_iff (by norm_num), mul_comm]
  exact_mod_cast h.symm

/-- `advantage_lorGameOn_eq_uniform` on the same instance: the uniform mixture of `lorToSingleAt`
over `Fin 2`, the book's `B`, has advantage `1 / 2`, the printed `1 = Q · (1 / 2)`. -/
theorem leak_exact_eq_uniform (n : ℕ) :
    Game.advantage
      ((PMF.uniformOfFintype (Fin 2)).bind fun i =>
        ProbComp.eval (game constKeyGen leakBitEncrypt
          (lorToSingleAt (fun _ _ _ _ => true) leakBitEncrypt (fun _ => 2) bothAdv i.val) false n))
      ((PMF.uniformOfFintype (Fin 2)).bind fun i =>
        ProbComp.eval (game constKeyGen leakBitEncrypt
          (lorToSingleAt (fun _ _ _ _ => true) leakBitEncrypt (fun _ => 2) bothAdv i.val) true n)) =
      1 / 2 := by
  have h := advantage_lorGameOn_eq_uniform (fun _ _ _ _ => true) constKeyGen leakBitEncrypt
    (fun _ => 2) bothAdv n
  rw [advantage_bothAdv] at h
  rw [eq_div_iff (by norm_num), mul_comm]
  exact_mod_cast h.symm

/-- `isPPT_lorToSingleAt` and `isPPT_lorToSingle` certify PPT on `constWordAdv` with `Q n = 3`. -/
theorem isPPT_const_lorToSingle :
    (lorToSingleAt (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        constWordEncrypt (fun _ => 3) constWordAdv 1).IsPPT encBits ∧
      (lorToSingle (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        constWordEncrypt (fun _ => 3) constWordAdv).IsPPT encBits := by
  have hvalid : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool =>
      p.2.2.1.length == p.2.2.2.length) (encChallengePairInput encBits) encBool :=
    by polytime
  have henc : IsPPTOn (encKeyedInput encBits) encBits (fun _ => pure [false]) :=
    (ComputableInPolyTime.const ([false] : List Bool)).isPPTOn
  have hQ : ComputableInPolyTime (fun _ : ℕ => 3) encUnary encUnary :=
    ComputableInPolyTime.const 3
  exact ⟨isPPT_lorToSingleAt hvalid henc hQ isPPT_constWordAdv 1,
    isPPT_lorToSingle hvalid henc hQ isPPT_constWordAdv⟩

/-- Positive asymptotic client: constant bit-word encryption satisfies `WordLoRINDCPA` and
unrestricted `LoRINDCPAOf`. -/
theorem const_wordLoRINDCPA :
    WordLoRINDCPA constKeyGen constWordEncrypt (fun _ => 3) ∧
      LoRINDCPAOf encBits constKeyGen constWordEncrypt (fun _ => 3) := by
  have hssW : WordINDCPA constKeyGen constWordEncrypt := fun adv _ =>
    negligible_of_le negligible_zero fun n => by
      have hconst (b : Bool) : ProbComp.eval (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
          constKeyGen constWordEncrypt adv b n) = ProbComp.eval (do
          let keys ← constKeyGen n
          let c ← adv.choose n keys.1
          if c.1.1.length == c.1.2.length then adv.guess n c.2 [false]
          else pure false) := by
        simp [gameOn, constWordEncrypt]
      simp [Game.advantage, hconst false, hconst true]
  have hssU : INDCPAOf encBits constKeyGen constWordEncrypt := fun adv _ =>
    negligible_of_le negligible_zero fun n => by
      have hconst (b : Bool) : ProbComp.eval (gameOn (fun _ _ _ _ => true)
          constKeyGen constWordEncrypt adv b n) = ProbComp.eval (do
          let keys ← constKeyGen n
          let c ← adv.choose n keys.1
          adv.guess n c.2 [false]) := by
        simp [gameOn, constWordEncrypt]
      simp [Game.advantage, hconst false, hconst true]
  have henc : IsPPTOn (encKeyedInput encBits) encBits (fun _ => pure [false]) :=
    (ComputableInPolyTime.const ([false] : List Bool)).isPPTOn
  exact ⟨hssW.wordLoRINDCPA henc (ComputableInPolyTime.const 3),
    hssU.lorINDCPAOf henc (ComputableInPolyTime.const 3)⟩

/-- Positive asymptotic client: constant single-bit encryption satisfies `LoRINDCPA`. -/
theorem const_lorINDCPA : LoRINDCPA constKeyGen constBitEncrypt (fun _ => 3) := by
  have hss : INDCPA constKeyGen constBitEncrypt := fun adv _ =>
    negligible_of_le negligible_zero fun n => by
      have hconst (b : Bool) : ProbComp.eval (gameOn (fun _ _ _ _ => true)
          constKeyGen constBitEncrypt adv b n) = ProbComp.eval (do
          let keys ← constKeyGen n
          let c ← adv.choose n keys.1
          adv.guess n c.2 [false]) := by
        simp [gameOn, constBitEncrypt]
      simp [Game.advantage, hconst false, hconst true]
  exact hss.lorINDCPA
    ((ComputableInPolyTime.const ([false] : List Bool)).isPPTOn)
    (ComputableInPolyTime.const 3)

/-- Nonvacuity: plaintext-leaking bit-word encryption fails `WordLoRINDCPA` via a 1-query adversary
distinguishing `[false]` from `[true]`. -/
theorem leak_not_wordLoRINDCPA :
    ¬ WordLoRINDCPA constKeyGen (fun _ _ m => pure m) (fun _ => 1) := by
  let adv : WordLoRAdversary :=
    { start := fun _ _ => pure []
      query := fun _ _ _ => pure (([false], [true]), [])
      guess := fun _ _ tr => pure (tr == [[true]]) }
  have hadv : LoRAdversaryOf.IsPPT encBits adv :=
    { start := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
      query := (ComputableInPolyTime.const
        ((([false], [true]), []) : ChoiceOut (List Bool))).isPPTOn
      guess := by
        apply ComputableInPolyTime.isPPTOn
        polytime
      state_growth := ⟨fun n => n, by fun_prop, fun _ _ _ r hr => by
        simp only [adv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
        subst hr; simp [ChoiceOut.state]⟩
      msg_length_le := ⟨4, 0, fun _ _ _ r hr => by
        simp only [adv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
        subst hr
        simp [ChoiceOut.msgs, encProd_apply, encBits_apply]⟩ }
  intro hsec
  have hneg := hsec adv hadv
  have hadv1 : ∀ n, Game.advantage
      (ProbComp.eval (lorGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        constKeyGen (fun _ _ m => pure m) (fun _ => 1) adv false n))
      (ProbComp.eval (lorGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        constKeyGen (fun _ _ m => pure m) (fun _ => 1) adv true n)) = 1 := fun n => by
    simp [lorGameOn, lorDistinguisherOn, lorRunOn, lorStepOn, OracleComp.iterate_succ,
      OracleComp.iterate_zero, constKeyGen, adv, Game.advantage, Game.succProbability]
  have hzero : Filter.Tendsto (fun _ : ℕ => (1 : NNReal)) Filter.atTop (nhds 0) := by
    have h := hneg 0
    simp only [hadv1, pow_zero, one_mul] at h
    exact h
  exact one_ne_zero (tendsto_const_nhds_iff.mp hzero)

/-- Boundary witness: an adaptive adversary that doubles the latest transcript ciphertext
`c ++ c` as its next challenge pair satisfies uniform strict-PPT `start`, `query`, `guess` and
zero `state_growth`, yet is rejected by `LoRAdversaryOf.IsPPT.msg_length_le`, blocking adaptive
exponential transcript blowup. -/
private def doublingWordAdv : WordLoRAdversary where
  start _ _ := pure []
  query _ st tr :=
    let m := tr.headD [false] ++ tr.headD [false]
    pure ((m, m), st)
  guess _ _ _ := pure false

theorem doublingWordAdv_stages_and_not_isPPT :
    Probability.IsPPT encBits doublingWordAdv.start ∧
    IsPPTOn encLoRStageInput (encChoiceOut encBits)
      (fun ⟨n, state, transcript⟩ => doublingWordAdv.query n state transcript) ∧
    IsPPTOn encLoRStageInput encBool
      (fun ⟨n, state, transcript⟩ => doublingWordAdv.guess n state transcript) ∧
    (∃ bound : ℕ → ℕ, Cslib.PolynomiallyBounded bound ∧
      ∀ n state transcript choice,
        choice ∈ (ProbComp.eval (doublingWordAdv.query n state transcript)).support →
        (ChoiceOut.state choice).length ≤ state.length + bound n) ∧
    ¬ LoRAdversaryOf.IsPPT encBits doublingWordAdv := by
  refine ⟨(ComputableInPolyTime.const ([] : List Bool)).isPPTOn, ?_,
    (ComputableInPolyTime.const false).isPPTOn, ⟨fun _ => 0, by fun_prop, ?_⟩, ?_⟩
  · apply ComputableInPolyTime.isPPTOn
    have htr : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) => x.2.2.headD [false])
        encLoRStageInput encBits :=
      (ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits) [false]).comp
        (by fun_prop)
    have hdbl : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) =>
          x.2.2.headD [false] ++ x.2.2.headD [false])
        encLoRStageInput encBits :=
      ComputableInPolyTime.bitsAppend htr htr
    exact (hdbl.prod hdbl).prod (by fun_prop)
  · intro _ st tr choice hchoice
    simp only [doublingWordAdv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hchoice
    subst hchoice
    simp [ChoiceOut.state]
  · intro hadv
    obtain ⟨cm, dm, hmsg⟩ := hadv.msg_length_le
    let c : List Bool := List.replicate (cm * 2 ^ dm + 1) false
    have hmem : ((c ++ c, c ++ c), ([] : List Bool)) ∈
        (ProbComp.eval (doublingWordAdv.query 0 [] [c])).support := by
      simp [doublingWordAdv]
    have hle := hmsg 0 [] [c] ((c ++ c, c ++ c), []) hmem
    simp only [ChoiceOut.msgs, encProd_apply, encBits_apply, List.length_append, length_delimit,
      List.length_nil, List.length_replicate, zero_add, c] at hle
    omega

open Turing.MultiTapeTM.ComputableInPolyTime in
/-- Real-scheme client: `INDCPA.lorINDCPA` turns Regev `INDCPA` under `DecisionLWE` into
`Regev.LoRINDCPA`. -/
theorem regev_lorINDCPA_of_decisionLWE {n m w η Q : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hmargin : ∀ᶠ security in Filter.atTop,
      (n security + 1) * w security + 2 * security ≤ m security)
    (hLWE : DecisionLWE n m w (fun k => LWE.noiseLaw (w k) (η k))) :
    Regev.LoRINDCPA n m w η Q := by
  have henc : IsPPTOn (encKeyedInput encBool) encBits
      (fun ⟨security, pk, msg⟩ =>
        Regev.encryptSerialized (n security) (m security) (w security) pk msg) :=
    Regev.isPPTOn_encryptSerialized (hn.comp (by fun_prop)) (hm.comp (by fun_prop))
      (hw.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  exact (Regev.indCPA_of_decisionLWE hn hm hw hmargin hLWE).lorINDCPA henc hQ

open Turing.MultiTapeTM.ComputableInPolyTime in
/-- Real-scheme bit-word client: `WordINDCPA.wordLoRINDCPA` instantiates directly on
`Encryption.bitwiseEncrypt` of Regev under `DecisionLWE` (a genuinely zero-error correct bit-word
scheme over all of `List Bool`, which was previously excluded by `hctLen`). -/
theorem regev_bitwise_wordLoRINDCPA_of_decisionLWE {n m w η Q : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hmargin : ∀ᶠ security in Filter.atTop,
      (n security + 1) * w security + 2 * security ≤ m security)
    (hLWE : DecisionLWE n m w (fun k => LWE.noiseLaw (w k) (η k))) :
    WordLoRINDCPA
      (fun k => LWE.keyGenSerialized (n k) (m k) (w k) (η k))
      (bitwiseEncrypt (fun k => Regev.encryptSerialized (n k) (m k) (w k))) Q := by
  have hkeyGen : IsPPTOn encUnary (encProd encBits encBits)
      (fun k => LWE.keyGenSerialized (n k) (m k) (w k) (η k)) :=
    LWE.isPPTOn_keyGenSerialized hn hm hw hη
  have hencBit : IsPPTOn (encKeyedInput encBool) encBits
      (fun ⟨security, pk, msg⟩ =>
        Regev.encryptSerialized (n security) (m security) (w security) pk msg) :=
    Regev.isPPTOn_encryptSerialized (hn.comp (by fun_prop)) (hm.comp (by fun_prop))
      (hw.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  have hwordSS : WordINDCPA
      (fun k => LWE.keyGenSerialized (n k) (m k) (w k) (η k))
      (bitwiseEncrypt (fun k => Regev.encryptSerialized (n k) (m k) (w k))) :=
    (Regev.indCPA_of_decisionLWE hn hm hw hmargin hLWE).wordINDCPA_bitwiseEncrypt hkeyGen hencBit
  exact hwordSS.wordLoRINDCPA (isPPTOn_bitwiseEncrypt hencBit) hQ

/-- Real-scheme clients on Goldwasser–Micali (whose ciphertext length depends on `pk.length`, so
both `encrypt` and `encryptWord` previously violated `hctLen`): `INDCPA.lorINDCPA` and
`WordINDCPA.wordLoRINDCPA` apply directly under `QuadraticResiduosityHard`. -/
theorem goldwasserMicali_lorINDCPA_of_qr {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound Q : ℕ → ℕ}
    (hbound : PolynomiallyBounded sizeBound)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    LoRINDCPA (GoldwasserMicali.blumKeyGen gen) GoldwasserMicali.encrypt Q ∧
      WordLoRINDCPA (GoldwasserMicali.blumKeyGen gen) GoldwasserMicali.encryptWord Q :=
  ⟨(GoldwasserMicali.indcpa_blumGoldwasserMicali hblum hsize hQR).lorINDCPA
      GoldwasserMicali.isPPTOn_encrypt hQ,
   (GoldwasserMicali.wordINDCPA_blumGoldwasserMicali hbound hblum hsize hupper hQR).wordLoRINDCPA
      GoldwasserMicali.isPPTOn_encryptWord hQ⟩

/-- Real-scheme client on Paillier (whose ciphertext length also depends on `pk.length`, previously
violating `hctLen`): `INDCPAOn.lorINDCPAOn` applies directly under `DCR`. -/
theorem paillier_lorINDCPAOn_of_dcr {gen : ℕ → ProbComp BalancedModulus.Desc} {Q : ℕ → ℕ}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    LoRINDCPAOn Paillier.validMessages encNat (Paillier.keyGen gen) Paillier.encrypt Q := by
  have hvalid : ComputableInPolyTime
      (fun ⟨n, k, m₀, m₁⟩ => Paillier.validMessages n k m₀ m₁)
      (encChallengePairInput encNat) encBool := by
    let E := encChallengePairInput encNat
    have hk : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ × ℕ => ofBits p.2.1) E encNat :=
      ComputableInPolyTime.bitsToNat.comp (by dsimp only [E, encChallengePairInput]; fun_prop)
    have hm0 : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ × ℕ => p.2.2.1) E encNat := by
      dsimp only [E, encChallengePairInput]; fun_prop
    have hm1 : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ × ℕ => p.2.2.2) E encNat := by
      dsimp only [E, encChallengePairInput]; fun_prop
    simpa only [Paillier.validMessages] using
      ComputableInPolyTime.decide_and
        (ComputableInPolyTime.binary_lt' hm0 hk)
        (ComputableInPolyTime.binary_lt' hm1 hk)
  exact (Paillier.DCR.indcpaOn_paillier hsize hDCR).lorINDCPAOn hvalid Paillier.isPPTOn_encrypt hQ

end LoRCPAFromSingleTests

end

namespace CslibFrontierTests.Crypto.Merged.EncryptionDEMAndCCANonvacuity

/-
# Non-vacuity witnesses for DEM, CCA2, and word-level Fujisaki–Okamoto IND-CPA assumptions

Ordinary `module` test suite providing refutation (and positive where applicable) non-vacuity
witnesses for the assumptions listed below:

1. **`Encryption.DEMOneTimeKeyINDCPAOn`, `DEMOneTimeKeyINDCPAOf`, `DEMOneTimeINDCPAOn`,
   `DEMOneTimeINDCPAOf`** (`Encryption/Hybrid.lean`):
   * Positive checks on `otpKeyWordEncrypt` and `otpWordEncrypt`
     (`demOneTimeKeyINDCPA_otpKeyWordEncrypt`, `demOneTimeINDCPA_otpWordEncrypt`, and equal-length
     instances).
   * Uniform negative refutations on the plaintext-echoing DEM `idDEM _ _ m := pure m` across all
     four DEM predicates via a single shared advantage calculation (`advantage_demKeyGameOn_idDEM`).
2. **`Encryption.WordINDCCA2`, `INDCCA2MultiOn`, `WordINDCCA2Multi`**
   (`Encryption/CCA.lean`, `Encryption/CCA/Multi.lean`):
   * Refutations on the complete (`idWordDecrypt` inverts `leakWordEncrypt`) plaintext-leaking
     scheme `constKeyGen` / `leakWordEncrypt` / `idWordDecrypt` via `INDCCA2On.indcpaOn` and
     `INDCCA2MultiOn.indcca2On` (complementing existing positive instances in
     `CslibFrontierTests.Crypto.CCA`).
3. **`Protocols.FujisakiOkamoto.WordPKE.INDCPA`** (`Protocols/KEM/FujisakiOkamoto/Word.lean`):
   * Refutes `trivialWordPKE.INDCPA` for an efficient, ciphertext-fitting, `0`-correct word PKE,
     showing `WordPKE.INDCPA` genuinely fails even when all other FO hypotheses hold.
-/

namespace CslibFrontierTests.Crypto.EncryptionDEMAndCCANonvacuity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Encryption Turing.MultiTapeTM
open Cslib.Crypto.Protocols.FujisakiOkamoto
open scoped NNReal

private theorem succProbability_pure_true : Game.succProbability (PMF.pure true) = 1 := by
  simp [Game.succProbability]

/- ### 1. One-time DEM IND-CPA assumptions -/

/-- A fixed equal-length bit adversary choosing `([false], [true])` and reading the head bit. -/
private def wordBitAdversary : WordAdversary where
  choose _ _ := pure (([false], [true]), [])
  guess _ _ ct := pure (ct.headD false)

private theorem wordBitAdversary_isPPT : wordBitAdversary.IsPPT where
  choose := (ComputableInPolyTime.const (([false], [true]), ([] : List Bool))).isPPTOn
  guess := by
    change IsPPTOn (encProd encUnary (encProd encBits encBits)) encBool
      (fun p : ℕ × List Bool × List Bool => pure (p.2.2.headD false))
    have hct : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2)
        (encProd encUnary (encProd encBits encBits)) encBits := by fun_prop
    exact ((ComputableInPolyTime.headD false).comp hct).isPPTOn

/-- Plaintext-leaking DEM: ignores the symmetric key and returns the message verbatim. -/
private def idDEM (_ : ℕ) (_ : List Bool) (msg : List Bool) : ProbComp (List Bool) :=
  pure msg

/-- On any admissibility predicate accepting `([false], [true])` under empty key, `wordBitAdversary`
has exact distinguishing advantage `1` against `idDEM`. -/
private theorem advantage_demKeyGameOn_idDEM (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyLen : ℕ → ℕ) (n : ℕ) (hvalid : valid n [] [false] [true] = true) :
    Game.advantage
      (ProbComp.eval (demKeyGameOn valid keyLen idDEM wordBitAdversary false n))
      (ProbComp.eval (demKeyGameOn valid keyLen idDEM wordBitAdversary true n)) = 1 := by
  have hfalse :
      ProbComp.eval (demKeyGameOn valid keyLen idDEM wordBitAdversary false n) =
        PMF.pure false := by
    simp [demKeyGameOn, idDEM, wordBitAdversary, ChoiceOut.msg₀, ChoiceOut.msg₁, hvalid,
      PMF.map, Function.comp_def, PMF.bind_const]
  have htrue :
      ProbComp.eval (demKeyGameOn valid keyLen idDEM wordBitAdversary true n) = PMF.pure true := by
    simp [demKeyGameOn, idDEM, wordBitAdversary, ChoiceOut.msg₀, ChoiceOut.msg₁, hvalid,
      PMF.map, Function.comp_def, PMF.bind_const]
  rw [hfalse, htrue, Game.advantage_comm, Game.advantage_pure_false, succProbability_pure_true]

/-- Helper turning advantage `1` on a DEM game into negation of `DEMOneTimeKeyINDCPAOn`. -/
theorem not_demOneTimeKeyINDCPAOn_idDEM
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (keyLen : ℕ → ℕ) (hvalid : ∀ n, valid n [] [false] [true] = true) :
    ¬ DEMOneTimeKeyINDCPAOn valid encBits keyLen idDEM := by
  intro hsec
  have hneg := hsec wordBitAdversary wordBitAdversary_isPPT
  simp only [advantage_demKeyGameOn_idDEM valid keyLen _ (hvalid _)] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- Unrestricted key-scheduled DEM security fails on `idDEM`. -/
theorem not_demOneTimeKeyINDCPAOf_idDEM (keyLen : ℕ → ℕ) :
    ¬ DEMOneTimeKeyINDCPAOf encBits keyLen idDEM :=
  not_demOneTimeKeyINDCPAOn_idDEM keyLen fun _ => rfl

/-- Normalized (`n`-bit key) admissible DEM security fails on `idDEM` whenever `([false], [true])`
is admissible (for example equal-length pairs). -/
theorem not_demOneTimeINDCPAOn_idDEM
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ∀ n, valid n [] [false] [true] = true) :
    ¬ DEMOneTimeINDCPAOn valid encBits idDEM :=
  not_demOneTimeKeyINDCPAOn_idDEM (fun n => n) hvalid

/-- Equal-length normalized word DEM security (`DEMOneTimeWordINDCPA`) fails on `idDEM`. -/
theorem not_demOneTimeWordINDCPA_idDEM :
    ¬ DEMOneTimeWordINDCPA idDEM :=
  not_demOneTimeINDCPAOn_idDEM fun _ => rfl

/-- Unrestricted normalized (`n`-bit key) DEM security fails on `idDEM`. -/
theorem not_demOneTimeINDCPAOf_idDEM :
    ¬ DEMOneTimeINDCPAOf encBits idDEM :=
  not_demOneTimeINDCPAOn_idDEM fun _ => rfl

/-- Positive non-vacuity check: `otpKeyWordEncrypt` satisfies both `DEMOneTimeKeyINDCPAOf` and
equal-length `DEMOneTimeKeyINDCPAOn`, and `otpWordEncrypt` satisfies `DEMOneTimeINDCPAOf` and
`DEMOneTimeWordINDCPA` (`DEMOneTimeINDCPAOn`). -/
example (keyLen : ℕ → ℕ) :
    DEMOneTimeKeyINDCPAOf encBits keyLen (otpKeyWordEncrypt keyLen) ∧
    DEMOneTimeKeyWordINDCPA keyLen (otpKeyWordEncrypt keyLen) ∧
    DEMOneTimeINDCPAOf encBits otpWordEncrypt ∧
    DEMOneTimeWordINDCPA otpWordEncrypt :=
  ⟨demOneTimeKeyINDCPA_otpKeyWordEncrypt keyLen,
   demOneTimeKeyWordINDCPA_otpKeyWordEncrypt keyLen,
   demOneTimeINDCPA_otpWordEncrypt,
   demOneTimeWordINDCPA_otpWordEncrypt⟩

/- ### 2. Word-level 1CCA and multi-challenge CCA2 assumptions -/

private def constKeyGen (_ : ℕ) : ProbComp (List Bool × List Bool) :=
  pure ([], [])

private def leakWordEncrypt (_ : ℕ) (_ : List Bool) (msg : List Bool) : ProbComp (List Bool) :=
  pure msg

private def idWordDecrypt (_ : ℕ) (_ : List Bool) (ct : List Bool) : Option (List Bool) :=
  some ct

/-- Whenever `valid n [] [false] [true] = true` for all `n`, `leakWordEncrypt` fails `INDCPAOn`. -/
private theorem not_indcpaOn_leak {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ∀ n, valid n [] [false] [true] = true) :
    ¬ INDCPAOn valid encBits constKeyGen leakWordEncrypt := by
  intro hsec
  have hneg := hsec wordBitAdversary wordBitAdversary_isPPT
  have hfalse (n : ℕ) :
      ProbComp.eval (gameOn valid constKeyGen leakWordEncrypt wordBitAdversary false n) =
        PMF.pure false := by
    simp [gameOn, constKeyGen, leakWordEncrypt, wordBitAdversary, ChoiceOut.msg₀, ChoiceOut.msg₁]
  have htrue (n : ℕ) :
      ProbComp.eval (gameOn valid constKeyGen leakWordEncrypt wordBitAdversary true n) =
        PMF.pure true := by
    simp [gameOn, constKeyGen, leakWordEncrypt, wordBitAdversary, ChoiceOut.msg₀, ChoiceOut.msg₁,
      hvalid n]
  simp only [hfalse, htrue] at hneg
  rw [Game.advantage_comm, Game.advantage_pure_false, succProbability_pure_true] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- Whenever `valid n [] [false] [true] = true` for all `n`, `leakWordEncrypt` fails `INDCCA2On`
for any decryption oracle. -/
theorem not_indcca2On_leak {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ∀ n, valid n [] [false] [true] = true)
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool)) :
    ¬ INDCCA2On valid encBits encBits constKeyGen leakWordEncrypt decrypt :=
  fun hCCA => not_indcpaOn_leak hvalid hCCA.indcpaOn

/-- Plaintext-leaking encryption with full decryption fails `WordINDCCA2`. -/
theorem not_wordINDCCA2_leak :
    ¬ WordINDCCA2 constKeyGen leakWordEncrypt idWordDecrypt :=
  not_indcca2On_leak (fun _ => rfl) idWordDecrypt

/-- Whenever `valid n [] [false] [true] = true` for all `n`, `leakWordEncrypt` fails
`INDCCA2MultiOn` for any decryption oracle. -/
theorem not_indcca2MultiOn_leak {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ∀ n, valid n [] [false] [true] = true)
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool)) :
    ¬ INDCCA2MultiOn valid encBits encBits constKeyGen leakWordEncrypt decrypt :=
  fun hMulti => not_indcca2On_leak hvalid decrypt hMulti.indcca2On

/-- Plaintext-leaking encryption with full decryption fails `WordINDCCA2Multi`. -/
theorem not_wordINDCCA2Multi_leak :
    ¬ WordINDCCA2Multi constKeyGen leakWordEncrypt idWordDecrypt :=
  not_indcca2MultiOn_leak (fun _ => rfl) idWordDecrypt

/- ### 3. Fujisaki–Okamoto `WordPKE.INDCPA` -/

/-- Efficient, ciphertext-fitting, `0`-correct word PKE whose encryption leaks the message. -/
private def trivialWordPKE : WordPKE where
  msgLen n := n
  coinLen _ := 0
  ctLen n := n
  keyGen _ := pure ([], [])
  encDet _ _ m _ := m
  dec _ _ c := some c

theorem trivialWordPKE_isEfficient : trivialWordPKE.IsEfficient where
  msgLen := by simp only [trivialWordPKE]; fun_prop
  coinLen := by simp only [trivialWordPKE]; fun_prop
  ctLen := by simp only [trivialWordPKE]; fun_prop
  keyGen := (ComputableInPolyTime.const (([], []) : List Bool × List Bool)).isPPTOn
  encDet := by simp only [trivialWordPKE]; fun_prop
  dec := by simp only [trivialWordPKE]; fun_prop

theorem trivialWordPKE_ciphertextFits : trivialWordPKE.CiphertextFits := by
  intro n _ _ _ m _ hm _
  simp only [trivialWordPKE] at hm ⊢
  omega

/-- `trivialWordPKE` is perfectly (`0`-)correct at every parameter. -/
theorem trivialWordPKE_deltaCorrect : trivialWordPKE.DeltaCorrect fun _ => 0 := fun n =>
  (trivialWordPKE.finitePKE n).deltaCorrect_zero_of_perfect fun pk sk _ m r _ => by
    change BitString n at m
    simp [WordPKE.finitePKE, WordPKE.toCiphertext, trivialWordPKE]

/-- Message-length-respecting CPA adversary choosing `(0^n, 1^n)` and reading the head bit. -/
private def trivialWordPKEAdversary : WordAdversary where
  choose n _ := pure ((List.replicate n false, List.replicate n true), [])
  guess _ _ ct := pure (ct.headD false)

private theorem trivialWordPKEAdversary_isPPT : trivialWordPKEAdversary.IsPPT where
  choose := by
    change IsPPTOn (encProd encUnary encBits) (encProd (encProd encBits encBits) encBits)
      (fun p : ℕ × List Bool => pure ((List.replicate p.1 false, List.replicate p.1 true), []))
    have hn : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
        (encProd encUnary encBits) encUnary := by fun_prop
    have hf := (ComputableInPolyTime.bitsReplicate false).comp hn
    have ht := (ComputableInPolyTime.bitsReplicate true).comp hn
    exact ((hf.prod ht).prod (ComputableInPolyTime.const [])).isPPTOn
  guess := wordBitAdversary_isPPT.guess

/-- The efficient, ciphertext-fitting word PKE `trivialWordPKE` fails `WordPKE.INDCPA`. -/
theorem not_wordPKE_indcpa_trivial : ¬ trivialWordPKE.INDCPA := by
  intro hsec
  have hneg := (hsec trivialWordPKEAdversary trivialWordPKEAdversary_isPPT).shift 1
  have hfalse (n : ℕ) :
      ProbComp.eval (Encryption.gameOn trivialWordPKE.IsMessagePair trivialWordPKE.keyGen
        trivialWordPKE.encrypt trivialWordPKEAdversary false (n + 1)) = PMF.pure false := by
    have hhd : (List.replicate (n + 1) false).head?.getD false = false := by
      rw [List.replicate_succ]; rfl
    simp [Encryption.gameOn, WordPKE.encrypt, WordPKE.IsMessagePair, trivialWordPKE,
      trivialWordPKEAdversary, ChoiceOut.msg₀, ChoiceOut.msg₁, hhd]
  have htrue (n : ℕ) :
      ProbComp.eval (Encryption.gameOn trivialWordPKE.IsMessagePair trivialWordPKE.keyGen
        trivialWordPKE.encrypt trivialWordPKEAdversary true (n + 1)) = PMF.pure true := by
    have hhd : (List.replicate (n + 1) true).head?.getD false = true := by
      rw [List.replicate_succ]; rfl
    simp [Encryption.gameOn, WordPKE.encrypt, WordPKE.IsMessagePair, trivialWordPKE,
      trivialWordPKEAdversary, ChoiceOut.msg₀, ChoiceOut.msg₁, hhd]
  simp only [hfalse, htrue] at hneg
  rw [Game.advantage_comm, Game.advantage_pure_false, succProbability_pure_true] at hneg
  exact not_negligible_const one_ne_zero hneg

end CslibFrontierTests.Crypto.EncryptionDEMAndCCANonvacuity

end CslibFrontierTests.Crypto.Merged.EncryptionDEMAndCCANonvacuity
