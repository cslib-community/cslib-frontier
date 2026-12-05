/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.HQC.Concrete
public import CslibFrontier.Crypto.Protocols.FRI.Concrete
public import CslibFrontierTests.Crypto.FRIJohnson
public import CslibFrontierTests.Crypto.HQCINDCPA
import Mathlib.Tactic.NormNum.Prime

/-!
# Checked Concrete `(t, q, ε)` Security Tests for FRI, BCS-FRI, Batched FRI, DEEP-ALI, and HQC

Exercises every concrete `Game.SuccWithin`, `Game.IndistinguishableWithin`, asymptotic recovery,
HQC v5.1 parameter-schedule, and non-vacuity separation interface in:

* `CslibFrontier.Crypto.Protocols.FRI.Concrete` (unique decoding over `ZMod 257`, beyond-unique
  Johnson regime over Goldilocks `2 ^ 64 - 2 ^ 32 + 1`, `friBCSROMErrorNN`, `BCSWithinCost`,
  `BCSWithinProverVerifierCost`, batched FRI, `n`-indexed families, and the `ZMod 3` non-vacuity
  lower-bound witness `1 / 2` for arbitrary `ε < 1 / 2`).
* `CslibFrontier.Crypto.Computational.HQC.Concrete` (canonical `encPKEPublicKey` /
  `encPKECiphertext` lengths, finite-control + halting-step `TwoStageBudget` /
  `TwoStage.WithinTimeUpTo` schedules covering `P.n`/`P.codeLen`, `TwoStage.IsPPT.withinTimeUpTo`,
  parity-resolved reduction step lemma `indCpa_indistinguishableWithin_of_parity_of_reduction_le`,
  native quantum DQCSD `.mono`/`.of_within` combinators, HQC-128/192/256 2-DQCSD-P parameter
  schedules, and zero-noise IND-CPA `< 1 / 2` non-vacuity refutation).
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteFriHqc

open Cslib Cslib.Code Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.Crypto.Protocols.FRI
open Cslib.Crypto.HQC Cslib.Probability Cslib.Quantum Turing.MultiTapeTM
open CslibFrontierTests.Crypto.FRIJohnson CslibFrontierTests.HQCINDCPA
open scoped BigOperators ENNReal NNReal

/-! ### 1. FRI, BCS-FRI, and Batched FRI concrete `Game.SuccWithin` tests -/

section FRIConcreteTests

/-- Primality instance for `ZMod 257`. -/
scoped instance instFactPrime257 : Fact (Nat.Prime 257) := ⟨by norm_num⟩

/-- Toy unique-decoding parameters over `ZMod 257` (`d = 3, m = 2, kFinal = 1, q = 6`). -/
@[expose] def params257 : FRIParams (ZMod 257) where
  d := 3
  m := 2
  kFinal := 1
  q := 6
  g := 1
  ω := 4
  hm := by decide
  hkPos := by decide
  hkLe := by decide
  hg := by decide
  h2 := by decide
  hω := isPrimitiveRoot_two_pow_of_neg_one (by decide) (by decide) (by decide)

/-- Monomial far word outside radius `2` of `params257`. -/
@[expose] def farWord257 : OracleTable params257.d (ZMod 257) :=
  fun idx => (params257.eval 0 idx) ^ params257.dim 0

theorem farWord257_not_mem : farWord257 ∉ params257.proximityLang 2 :=
  monomial_far_not_mem_proximityLang params257 (by decide)

/-- Unique-decoding `friCommitGame_succWithin_of_unique` gives `< 1 / 40` on `params257` (`e = 2`).
-/
theorem fri257_commit_succWithin_lt :
    ∃ ε : ℝ≥0, ε < 1 / 40 ∧
      Game.SuccWithin (fun P _ => friCommitGame params257 (2 ^ params257.d - 2 - 1)
          farWord257 P)
        (fun _ (_ : Unit) _ => True) (fun _ _ => ε) := by
  refine ⟨((2 ^ params257.d - 2 ^ (params257.d - params257.m) : ℕ) : ℝ≥0) /
      Fintype.card (ZMod 257), ?_,
    friCommitGame_succWithin_of_unique params257 (e := 2) (by decide) farWord257_not_mem _⟩
  rw [ZMod.card]
  norm_num [params257]

/-- Unique-decoding `friIOP_interactiveGame_succWithin_of_unique` gives `< 1 / 11` on `params257`.
-/
theorem fri257_interactive_succWithin_lt :
    ∃ ε : ℝ≥0, ε < 1 / 11 ∧
      Game.SuccWithin (fun P _ => iopInteractiveGame (friIOP params257) farWord257 P)
        (fun _ (_ : Unit) _ => True) (fun _ _ => ε) := by
  refine ⟨((2 ^ params257.d - 2 ^ (params257.d - params257.m) : ℕ) : ℝ≥0) /
      Fintype.card (ZMod 257) +
      (((2 ^ params257.d - 2 - 1 : ℕ) : ℝ≥0) / 2 ^ params257.d) ^ params257.q, ?_,
    friIOP_interactiveGame_succWithin_of_unique params257 (e := 2) (by decide) farWord257_not_mem _⟩
  rw [ZMod.card]
  norm_num [params257]

/-- Compiled BCS-ROM `friBCS_romSoundness_succWithin_of_unique` on `params257` with
`(t_FS, Q_MT)` budget. -/
theorem fri257_bcs_rom_succWithin_lt :
    Game.SuccWithin
      (fun (P : OracleComp (BCSROMSpec (OracleTable params257.d (ZMod 257))
            (FRIChal (ZMod 257) params257.d params257.q))
          (OracleTable params257.d (ZMod 257) × BCSProof (params257.m + 1) (ZMod 257))) σ =>
        bcsSoundnessGame (friIOP params257) (fun x : ZMod 257 => List.replicate x.val true)
          (params257.proximityLang 2) P σ)
      (BCSWithinCost (friIOP params257) (fun x : ZMod 257 => List.replicate x.val true)
        (params257.proximityLang 2))
      (fun σ r => friBCSROMErrorNN (params257.m + 1)
        ((friRBRError params257 2 (2 ^ (params257.d - 1))).toNNReal)
        (Fintype.card (FRIChal (ZMod 257) params257.d params257.q)) r.1 r.2 σ) :=
  friBCS_romSoundness_succWithin_of_unique params257 (e := 2) (by decide)
    (decSym := fun l => (l.length : ZMod 257))
    fun x => by dsimp only; rw [List.length_replicate, ZMod.natCast_zmod_val]

theorem goldilocks_8_pow_32 : ((8 : ZMod goldilocksP) ^ (2 ^ 5)) = -1 := by
  have h1 : (8 : ZMod goldilocksP) ^ (2 ^ 5) = ((2 ^ 96 : ℕ) : ZMod goldilocksP) := by
    push_cast; ring
  have h2 : ((2 ^ 96 + 1 : ℕ) : ZMod goldilocksP) = 0 := by
    rw [show (2 ^ 96 + 1 : ℕ) = (2 ^ 32 + 1) * goldilocksP by norm_num [goldilocksP],
      Nat.cast_mul, ZMod.natCast_self, mul_zero]
  rw [h1, eq_neg_iff_add_eq_zero]
  exact_mod_cast h2

/-- Concrete Goldilocks FRI parameters (`d = 6, m = 3, kFinal = 2, q = 14`), strictly beyond the
unique-decoding radius at `e = 26` (`2 * 26 + 16 = 68 > 64`). -/
@[expose] def paramsGoldilocks : FRIParams (ZMod goldilocksP) where
  d := 6
  m := 3
  kFinal := 2
  q := 14
  g := 1
  ω := 8
  hm := by decide
  hkPos := by decide
  hkLe := by decide
  hg := by decide
  h2 := by decide
  hω := isPrimitiveRoot_two_pow_of_neg_one (by decide) (by decide) goldilocks_8_pow_32

/-- Monomial far word outside radius `26` of `paramsGoldilocks`. -/
@[expose] def farWordGoldilocks : OracleTable paramsGoldilocks.d (ZMod goldilocksP) :=
  fun idx => (paramsGoldilocks.eval 0 idx) ^ paramsGoldilocks.dim 0

theorem farWordGoldilocks_not_mem :
    farWordGoldilocks ∉ paramsGoldilocks.proximityLang 26 :=
  monomial_far_not_mem_proximityLang paramsGoldilocks (by decide)

private theorem goldilocks_e26_johnson :
    (26 : ℝ) / (2 ^ paramsGoldilocks.d : ℝ) ≤
      1 - Real.sqrt ((paramsGoldilocks.dim 0 : ℝ) / (2 ^ paramsGoldilocks.d : ℝ)) -
        Real.sqrt ((paramsGoldilocks.dim 0 : ℝ) / (2 ^ paramsGoldilocks.d : ℝ)) /
          (2 * (10 : ℝ)) := by
  have hsqrt :
      Real.sqrt ((paramsGoldilocks.dim 0 : ℝ) / (2 ^ paramsGoldilocks.d : ℝ)) = 1 / 2 := by
    have hrat :
        ((paramsGoldilocks.dim 0 : ℝ) / (2 ^ paramsGoldilocks.d : ℝ)) = (1 / 2 : ℝ) ^ 2 := by
      norm_num [paramsGoldilocks, FRIParams.dim]
    rw [hrat, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num [paramsGoldilocks]

/-- Johnson-regime `friIOP_interactiveGame_succWithin_of_johnson` over Goldilocks (`e = 26`,
`mJ = 10`) gives concrete `Game.SuccWithin` bound `< 1 / 140`. -/
theorem friGoldilocks_interactive_succWithin_lt :
    ∃ ε : ℝ≥0, ε < 1 / 140 ∧
      Game.SuccWithin (fun P _ => iopInteractiveGame (friIOP paramsGoldilocks)
          farWordGoldilocks P)
        (fun _ (_ : Unit) _ => True) (fun _ _ => ε) := by
  refine ⟨Real.toNNReal (friJohnsonCommitError paramsGoldilocks 10) +
      (((2 ^ paramsGoldilocks.d - 26 - 1 : ℕ) : ℝ≥0) / 2 ^ paramsGoldilocks.d) ^
        paramsGoldilocks.q, ?_,
    friIOP_interactiveGame_succWithin_of_johnson paramsGoldilocks (e := 26) (mJ := 10)
      (by decide) goldilocks_e26_johnson farWordGoldilocks_not_mem _⟩
  have h1 : Real.toNNReal (friJohnsonCommitError paramsGoldilocks 10) ≤
      (1 : ℝ≥0) / 10 ^ 4 := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
    refine max_le ?_ (by norm_num)
    simp only [friJohnsonCommitError, ZMod.card, paramsGoldilocks, FRIParams.dim, goldilocksP]
    norm_num
  have h2 : (((2 ^ paramsGoldilocks.d - 26 - 1 : ℕ) : ℝ≥0) / 2 ^ paramsGoldilocks.d) ^
      paramsGoldilocks.q < (1 : ℝ≥0) / 150 := by
    norm_num [paramsGoldilocks]
  exact (add_lt_add_of_le_of_lt h1 h2).trans (by norm_num)

/-- Batched Johnson-regime `friBatchCommitGame_succWithin_of_johnson` instantiates cleanly on
Goldilocks for any batch statement outside `batchProximityLang`. -/
theorem friBatchGoldilocks_commit_succWithin (t : ℕ)
    (stmt : FRIBatchStmt (ZMod goldilocksP) paramsGoldilocks.d t)
    (hfar : stmt ∉ paramsGoldilocks.batchProximityLang t 26) :
    Game.SuccWithin
      (fun P _ => friBatchCommitGame paramsGoldilocks t
        (2 ^ paramsGoldilocks.d - 26 - 1) stmt P)
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => Real.toNNReal (friBatchJohnsonCommitError paramsGoldilocks 10)) :=
  friBatchCommitGame_succWithin_of_johnson paramsGoldilocks t (e := 26) (mJ := 10)
    (by decide) goldilocks_e26_johnson hfar _

/-- Non-vacuity sanity check: `oneRoundFarWord` is genuinely outside radius `0`, and `friIOP`
cannot satisfy `Game.SuccWithin` `< 1 / 4` (since constant prover `0` achieves `1 / 2`). -/
theorem fri_nonvacuity_boundary_check :
    oneRoundFarWord ∉ oneRoundCheatParams.proximityLang 0 ∧
      ¬ Game.SuccWithin
        (fun (P : InteractiveIOPProver 1 (ZMod 3) (FRIChal (ZMod 3) 1 1)) (_ : ℕ) =>
          iopInteractiveGame (friIOP oneRoundCheatParams) oneRoundFarWord P)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 1 / 4) :=
  ⟨oneRoundFarWord_not_mem, not_friIOP_interactiveGame_succWithin_lt_half (by norm_num)⟩

end FRIConcreteTests

/-! ### 2. HQC-PKE IND-CPA & DQCSD concrete `Game.IndistinguishableWithin` tests -/

section HQCConcreteTests

local instance : NeZero leakyHQCParams.n := ⟨by decide⟩

/-- HQC-128/192/256 2-DQCSD-P parameter word lengths (`2 * n` from [HQC2026], Tables 8 & 17) are
positive and match `(35338, 71702, 115274)`. -/
theorem hqc_v5_parameter_lengths_check :
    twoWordLength hqc128DQCSDParams 0 = 35338 ∧
      twoWordLength hqc192DQCSDParams 0 = 71702 ∧
      twoWordLength hqc256DQCSDParams 0 = 115274 ∧
      0 < twoWordLength hqc128DQCSDParams 0 ∧
      0 < twoWordLength hqc192DQCSDParams 0 ∧
      0 < twoWordLength hqc256DQCSDParams 0 :=
  ⟨rfl, rfl, rfl, twoWordLength_pos _ _, twoWordLength_pos _ _, twoWordLength_pos _ _⟩

/-- Every encoded `toyParams` public key and ciphertext has strictly positive non-zero length
(`≥ toyParams.n = 2` and `≥ toyParams.codeLen = 1`). -/
theorem hqc_toy_encoding_lengths_pos (pk : PKEPublicKey toyParams)
    (ct : PKECiphertext toyParams) :
    2 ≤ (encPKEPublicKey toyParams pk).length ∧
      1 ≤ (encPKECiphertext toyParams ct).length :=
  ⟨length_encPKEPublicKey_ge toyParams pk, length_encPKECiphertext_ge toyParams ct⟩

/-- Concrete `NativeQuantumTwoDQCSDPWithin` monotonicity and resource-budget refinement on
`hqc128DQCSDParams`. -/
theorem hqc128_dqcsd_combinator_check {publicParity : ℕ → Bool}
    {ε : ℕ → OracleCircuit.Resources → ℝ≥0}
    (h : NativeQuantumTwoDQCSDPWithin hqc128DQCSDParams publicParity ε) :
    NativeQuantumTwoDQCSDPWithin hqc128DQCSDParams publicParity
      (fun n r => ε n ⟨r.qubits + 1, r.gates + 1, r.queries, r.descriptionBits⟩ + 0) :=
  (h.of_within (fun _ r => ⟨r.qubits + 1, r.gates + 1, r.queries, r.descriptionBits⟩)
    (fun _ _ => Nat.le_succ _) (fun _ _ => Nat.le_succ _)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)).mono fun _ _ => le_add_of_nonneg_right zero_le

/-- Every encoded public key and `(st, ct)` input with `st.length ≤ n` fits inside the `P`-dependent
schedules `3 * P.n + 1` and `2 * n + 2 * P.n + P.codeLen + 2` (never vacuous for any `P`). -/
theorem hqc_encoding_lengths_cover (P : PKEParams) (pk : PKEPublicKey P)
    (ct : PKECiphertext P) (st : List Bool) (n : ℕ) (hst : st.length ≤ n) :
    (encPKEPublicKey P pk).length ≤ 3 * P.n + 1 ∧
      (encProd encBits (encPKECiphertext P) (st, ct)).length ≤
        2 * n + 2 * P.n + P.codeLen + 2 := by
  refine ⟨le_of_eq (length_encPKEPublicKey_eq P pk), ?_⟩
  simp only [encProd_apply, List.length_append, length_delimit, encBits,
    Function.Embedding.coe_refl, id_eq, length_encPKECiphertext_eq]
  omega

/-- Concrete `TwoStage.WithinTimeUpTo` witness and
`indCpa_indistinguishableWithin_of_parity_of_reduction_le` instantiation.

- **Instantiated:** arbitrary `P : PKEParams` (`hweight`), `TwoStageBudget`-bounded schedules with
  `P`-dependent input-length caps `L₁ _ = 3 * P.n + 1` and `L₂ n = 2 * n + 2 * P.n + P.codeLen + 2`
  (covering every public key and ciphertext with `st.length ≤ n` by `hqc_encoding_lengths_cover`),
  and the identity budget map `r ↦ r`.
- **Assumed:** the parity-resolved reduction bounds `h₂` and `h₃` over `twoDQCSDDistinguisher` and
  `threeDQCSDDistinguisher` (circuit/resource certificates bridging those reductions to standalone
  DQCSD hardness remain separate obligations). -/
theorem hqc_indcpa_concrete_check (P : PKEParams) [NeZero P.n]
    (hweight : P.omegaE = P.omegaR)
    (encode : PKEMessage P → Codeword P)
    (h₂ : ∀ b₁ : Bool, Game.IndistinguishableWithin
      (fun (A : ℕ → TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
          (PKECiphertext P) Bool (List Bool)) n =>
        (realSyndromeLaw P.n P.omega P.omega_le_n b₁).bind
          (twoDQCSDDistinguisher P encode (A n)))
      (fun A n => (uniformSyndromeLaw P.n P.omega b₁).bind
        (twoDQCSDDistinguisher P encode (A n)))
      (TwoStage.WithinTimeUpTo (encPKEPublicKey P)
        (encMessagePair (encBitString P.k)) (encPKECiphertext P)
        encBool encBits (fun _ => 3 * P.n + 1)
        (fun n => 2 * n + 2 * P.n + P.codeLen + 2))
      (fun _ r => ((r.time₁ + r.time₂ : ℕ) : ℝ≥0) / 1000))
    (h₃ : ∀ b₁ : Bool, Game.IndistinguishableWithin
      (fun (A : ℕ → TwoStage (PKEPublicKey P) (MessagePair (PKEMessage P))
          (PKECiphertext P) Bool (List Bool)) n =>
        (realTruncatedSyndromeLaw P.n P.codeLen P.omegaR
          (Nat.sub_le _ _) P.omegaR_le_n b₁ (syndromeParity P.omega b₁)).bind
          (threeDQCSDDistinguisher P encode (A n)))
      (fun A n => (uniformTruncatedSyndromeLaw P.n P.codeLen P.omegaR
          b₁ (syndromeParity P.omega b₁)).bind
        (threeDQCSDDistinguisher P encode (A n)))
      (TwoStage.WithinTimeUpTo (encPKEPublicKey P)
        (encMessagePair (encBitString P.k)) (encPKECiphertext P)
        encBool encBits (fun _ => 3 * P.n + 1)
        (fun n => 2 * n + 2 * P.n + P.codeLen + 2))
      (fun _ r => ((r.time₁ + r.time₂ : ℕ) : ℝ≥0) / 1000)) :
    Game.IndistinguishableWithin
      (hqcIndCpaGame (fun _ => P) (fun _ => encode) (fun n A => A n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (TwoStage.WithinTimeUpTo (encPKEPublicKey P)
        (encMessagePair (encBitString P.k)) (encPKECiphertext P)
        encBool encBits (fun _ => 3 * P.n + 1)
        (fun n => 2 * n + 2 * P.n + P.codeLen + 2))
      (fun _ r =>
        ((1 : ℝ≥0) / 2 * (((r.time₁ + r.time₂ : ℕ) : ℝ≥0) / 1000) +
          (1 : ℝ≥0) / 2 * (((r.time₁ + r.time₂ : ℕ) : ℝ≥0) / 1000)) +
        ((1 : ℝ≥0) / 2 * (((r.time₁ + r.time₂ : ℕ) : ℝ≥0) / 1000) +
          (1 : ℝ≥0) / 2 * (((r.time₁ + r.time₂ : ℕ) : ℝ≥0) / 1000))) :=
  indCpa_indistinguishableWithin_of_parity_of_reduction_le (fun _ => P) (fun _ => encode)
    (fun n A => A n) (fun _ => hweight) (fun _ _ r => r) (fun _ _ r => r)
    (WithinEnv := TwoStage.WithinTimeUpTo (encPKEPublicKey P)
      (encMessagePair (encBitString P.k)) (encPKECiphertext P)
      encBool encBits (fun _ => 3 * P.n + 1)
      (fun n => 2 * n + 2 * P.n + P.codeLen + 2))
    (Within₂ := fun _ => TwoStage.WithinTimeUpTo (encPKEPublicKey P)
      (encMessagePair (encBitString P.k)) (encPKECiphertext P)
      encBool encBits (fun _ => 3 * P.n + 1)
      (fun n => 2 * n + 2 * P.n + P.codeLen + 2))
    (Within₃ := fun _ => TwoStage.WithinTimeUpTo (encPKEPublicKey P)
      (encMessagePair (encBitString P.k)) (encPKECiphertext P)
      encBool encBits (fun _ => 3 * P.n + 1)
      (fun n => 2 * n + 2 * P.n + P.codeLen + 2))
    (ε₂ := fun _ _ r => ((r.time₁ + r.time₂ : ℕ) : ℝ≥0) / 1000)
    (ε₃ := fun _ _ r => ((r.time₁ + r.time₂ : ℕ) : ℝ≥0) / 1000)
    h₂ h₃ (fun _ _ _ _ hw => hw) (fun _ _ _ _ hw => hw)

/-- Every `TwoStage.IsPPT` adversary family over `toyParams` admits uniform constant
finite-control bounds `(tapes₁, states₁, tapes₂, states₂)` and polynomial runtime schedules
`(r₁, r₂)` satisfying `TwoStage.WithinTimeUpTo` for the full covering schedules
`L₁ _ = 3 * toyParams.n + 1` and `L₂ n = 2 * n + 2 * toyParams.n + toyParams.codeLen + 2`. -/
theorem hqc_toy_isPPT_schedule_check
    {A : ℕ → TwoStage (PKEPublicKey toyParams) (MessagePair (PKEMessage toyParams))
      (PKECiphertext toyParams) Bool (List Bool)}
    (hA : TwoStage.IsPPT (encPKEPublicKey toyParams)
      (encMessagePair (encBitString toyParams.k)) (encPKECiphertext toyParams)
      encBool encBits A) :
    ∃ (tapes₁ states₁ tapes₂ states₂ : ℕ) (r₁ r₂ : ℕ → ℕ),
      PolynomiallyBounded r₁ ∧ PolynomiallyBounded r₂ ∧
      ∀ n, TwoStage.WithinTimeUpTo (encPKEPublicKey toyParams)
        (encMessagePair (encBitString toyParams.k)) (encPKECiphertext toyParams)
        encBool encBits (fun _ => 3 * toyParams.n + 1)
        (fun n => 2 * n + 2 * toyParams.n + toyParams.codeLen + 2) n
        ⟨r₁ n, r₂ n, tapes₁, states₁, tapes₂, states₂⟩ A :=
  TwoStage.IsPPT.withinTimeUpTo hA (fun _ => 3 * toyParams.n + 1)
    (fun n => 2 * n + 2 * toyParams.n + toyParams.codeLen + 2)
    (PolynomiallyBounded.const (3 * toyParams.n + 1))
    (((PolynomiallyBounded.const 2).mul .id).add
      (.const (2 * toyParams.n + toyParams.codeLen + 2)))

/-- Non-vacuity boundary witness for HQC-PKE IND-CPA: zero-noise `leakyHQCParams` admits an
exact `1 / 2` distinguishing attack. -/
theorem hqc_nonvacuity_boundary_check :
    ¬ Game.IndistinguishableWithin
      (hqcIndCpaGame (fun _ => leakyHQCParams) (fun _ => leakyHQCEncode) (fun _ A => A))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 1 / 4) :=
  not_hqcIndCpa_indistinguishableWithin_lt_half (by norm_num)

end HQCConcreteTests

end CslibFrontierTests.Crypto.ConcreteFriHqc
