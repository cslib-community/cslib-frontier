/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Gates
public import CslibFrontier.Init

import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Unbounded-Depth Bootstrapped TFHE Gate IND-CPA^D Simulation Step

Instantiates the `IND-CPA^D` framework
(`CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD`) with bootstrapped TFHE Boolean
gates (`CslibFrontier.Crypto.Computational.RLWE.TFHE.Gates`) over `R_q = Negacyclic (ZMod q) d`
(background: [ChillottiGamaGeorgievaIzabachene2016], [LiMicciancio2021]) and proves exact
(`δ = 0`) simulation equivalence between real decryption and plaintext-only ideal decryption for
arbitrary adaptive adversaries of unbounded gate depth and unbounded query count:

1. **Gate operations and depth-independent invariant** (`GateOp`, `evalGatePlain`, `evalGateCt`,
   `encryptsBool_evalGateCt`): supports `.const b` (noiseless trivial ciphertext), `.not` (mask
   and body negation without `pbs`), and `.bin g` (`BootBinGate.and`, `.or`, `.xor` via a single
   `pbs` call resetting noise to `pbsNoiseBound`). Under `8 ∣ q`, a valid evaluation key, and
   `bootGateMarginOK d q B s` with `pbsNoiseBound ... ≤ B`, every gate preserves
   `EncryptsBool q s B`.
2. **Generic exact-PBS engine and `IND-CPA^D` simulation step** (`BoolPBSEngine`,
   `BoolPBSEngine.toScheme`, `BoolPBSEngine.idealDec`,
   `BoolPBSEngine.dec_enc_eq`, `BoolPBSEngine.indCPADRealGame_eq_indCPAGame`,
   `BoolPBSEngine.indCPADAdvantage_eq_indCPAAdvantage`,
   `BoolPBSEngine.indCPADGuessAdvantage_eq_sim`, `tfheGateScheme`, `tfheGateIdealDec`,
   `tfheGateScheme_dec_enc_eq`, `indCPADRealGame_tfheGateScheme_eq_sim`,
   `indCPADAdvantage_tfheGateScheme_eq_sim`, `indCPADAdvantage_tfheGateScheme_eq_passive`,
   `indCPADGuessAdvantage_tfheGateScheme_eq_sim`): because exact sign-bit decoding `decodeBoolMod`
   recovers the encrypted bit deterministically without noise flooding whenever bounded-support
   fresh and key errors preserve `EncryptsBoolMod` at `B_eff < q / 8`, the real `IND-CPA^D` game
   law coincides identically with the plaintext-only simulated game law (and with the passive
   `IND-CPA` game of `toPassiveAdversary`) for every adaptive adversary `A`, with no gate-depth
   bound and no `DecQueryBounded` limit. `tfheGateScheme` specializes `BoolPBSEngine` at
   `secretCast := binarySecret q`.
3. **Overflow boundary** (`decodeBoolMod_fails_of_overflow`,
   `BoolPBSEngine.indCPADAdvantage_overflow_eq_one`, `tfheGate_decode_fails_of_overflow`): at the
   exact margin boundary `e = q / 8` (violating `B < q / 8`), `decodeBoolMod` and `decodeBool`
   output `true ≠ false`, separating real and simulated `IND-CPA^D` games with advantage `1`.

## Scope

This module proves the concrete `IND-CPA^D` to `IND-CPA` simulation step (reducing real-decryption
advantage to `indCPADSimAdvantage` and passive `indCPAAdvantage` with `0` statistical loss under
bounded-support fresh and evaluation-key errors), not an end-to-end computational `IND-CPA^D`
security theorem. Wrong-arity `Eval` input lists default to `false` in `evalGatePlain` and to the
noiseless trivial encryption `⟨0, (boolPhase q false : ZMod q)⟩` in `evalGateCt`, keeping
`M = Bool` and `Ct = LWECiphertext n q` without auxiliary metadata tags. Unbounded or sub-Gaussian
error tails, `IsOraclePPT` efficiency for `toPassiveAdversary`, and reducing `indCPADSimAdvantage`
or `indCPAAdvantage` to `LweCircularSecure` and multi-query `DecisionModuleLWEWith` are outside
scope. No new hardness assumption is introduced.

This module complements:
* `CslibFrontier/Crypto/Computational/RLWE/CKKSAndTFHE/INDCPAD.lean` (general `IND-CPA^D` game,
  finite-`q_D` smudging simulation bounds, and fresh-encryption CKKS noise flooding);
* `CslibFrontier/Crypto/Computational/RLWE/CKKSAndTFHE/LiMicciancio.lean` (approximate CKKS
  key-recovery attacks contrasting with exact TFHE gate bootstrapping);
* `CslibFrontier/Crypto/Computational/RLWE/TFHE/Gates.lean` (deterministic De Morgan circuit
  evaluation and `BootBinGate.apply` without an adaptive `IND-CPA^D` game);
* `CslibFrontier/Crypto/Computational/RLWE/TFHE/CircuitFailure.lean` (probabilistic single-circuit
  and single-gate decoding failure games under sub-Gaussian tails).
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.GateOp`, `Cslib.Crypto.RLWE.TFHE.evalGatePlain`,
  `Cslib.Crypto.RLWE.TFHE.evalGateCt`: Boolean-gate operation selector, plaintext semantics, and
  homomorphic TFHE evaluator covering constants, negation, and bootstrapped `and`/`or`/`xor`.
* `Cslib.Crypto.RLWE.TFHE.BoolPBSEngine`, `Cslib.Crypto.RLWE.TFHE.BoolPBSEngine.toScheme`,
  `Cslib.Crypto.RLWE.TFHE.BoolPBSEngine.idealDec`: generic exact-PBS Boolean-gate engine over
  `secretCast : SK → Fin n → ZMod q`, its induced `ApproxHEScheme`, and deterministic ideal
  decryption simulator.
* `Cslib.Crypto.RLWE.TFHE.tfheGateScheme`, `Cslib.Crypto.RLWE.TFHE.tfheGateIdealDec`:
  bootstrapped TFHE Boolean-gate `ApproxHEScheme` and its deterministic plaintext-only ideal
  decryption simulator.

## Main results

* `Cslib.Crypto.RLWE.TFHE.encryptsBool_evalGateCt`: depth-independent `EncryptsBool` preservation
  for every `GateOp` under `8 ∣ q`, `ValidEvalKey`, and `bootGateMarginOK`.
* `Cslib.Crypto.RLWE.TFHE.BoolPBSEngine.dec_enc_eq`,
  `Cslib.Crypto.RLWE.TFHE.BoolPBSEngine.indCPADRealGame_eq_indCPAGame`,
  `Cslib.Crypto.RLWE.TFHE.BoolPBSEngine.indCPADAdvantage_eq_indCPAAdvantage`,
  `Cslib.Crypto.RLWE.TFHE.BoolPBSEngine.indCPADGuessAdvantage_eq_sim`: generic exact (`δ = 0`)
  unbounded-depth `IND-CPA^D` simulation-step equalities for any `BoolPBSEngine`.
* `Cslib.Crypto.RLWE.TFHE.tfheGateScheme_dec_enc_eq`: paired fresh-encryption exact decryption
  correctness for `tfheGateScheme`.
* `Cslib.Crypto.RLWE.TFHE.indCPADRealGame_tfheGateScheme_eq_sim`,
  `Cslib.Crypto.RLWE.TFHE.indCPADAdvantage_tfheGateScheme_eq_sim`,
  `Cslib.Crypto.RLWE.TFHE.indCPADAdvantage_tfheGateScheme_eq_passive`,
  `Cslib.Crypto.RLWE.TFHE.indCPADGuessAdvantage_tfheGateScheme_eq_sim`: exact (`δ = 0`)
  unbounded-depth, unbounded-query `IND-CPA^D` simulation-step equalities matching real decryption
  to plaintext-only ideal decryption and passive `IND-CPA`.
* `Cslib.Crypto.RLWE.TFHE.decodeBoolMod_fails_of_overflow`,
  `Cslib.Crypto.RLWE.TFHE.BoolPBSEngine.indCPADAdvantage_overflow_eq_one`,
  `Cslib.Crypto.RLWE.TFHE.tfheGate_decode_fails_of_overflow`: exact `e = q / 8` margin-violation
  decoding failure and 1-query overflow separation lemmas.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology -- ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], Advances in Cryptology -- EUROCRYPT 2021, LNCS, Springer, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Probability
open scoped NNReal

/-! ### 1. Gate Operations and Depth-Independent Invariant -/

/-- Supported homomorphic gate operations for `tfheGateScheme`: constants, negation (no `pbs`),
and bootstrapped binary gates (`and`, `or`, `xor`). -/
inductive GateOp where
  /-- Constant Boolean gate (noiseless trivial ciphertext). -/
  | const (b : Bool)
  /-- Homomorphic logical negation (mask and body negation, no `pbs`). -/
  | not
  /-- Bootstrapped binary gate (`BootBinGate.and`, `.or`, or `.xor`). -/
  | bin (g : BootBinGate)
  deriving DecidableEq

/-- Plaintext Boolean semantics of `GateOp` on a list of input bits. Wrong-arity input lists
default to `false`, matching the noiseless trivial fallback of `evalGateCt`. -/
@[expose] def evalGatePlain : GateOp → List Bool → Bool
  | .const b, [] => b
  | .not, [b] => !b
  | .bin g, [b₁, b₂] => g.eval b₁ b₂
  | _, _ => false

/-- Homomorphic TFHE gate evaluation on a list of LWE ciphertexts under evaluation key `ek`:
`.const b` produces a noiseless trivial ciphertext, `.not` negates mask and body without calling
`pbs`, `.bin g` applies `g.apply` (single `pbs` call resetting noise to `pbsNoiseBound`), and
wrong-arity input lists return the noiseless trivial encryption of `false`. -/
@[expose] def evalGateCt {d n q ℓ ℓ_ks : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (ek : TFHEEvalKey d n q ℓ ℓ_ks) : GateOp → List (LWECiphertext n q) → LWECiphertext n q
  | .const b, [] => ⟨0, (boolPhase q b : ZMod q)⟩
  | .not, [ct] => ⟨-ct.mask, -ct.body⟩
  | .bin g, [ct₁, ct₂] => g.apply b_g b_ks ek ct₁ ct₂
  | _, _ => ⟨0, (boolPhase q false : ZMod q)⟩

/-! ### 2. Generic Exact-PBS Boolean-Gate `IND-CPA^D` Engine -/

/-- Exact margin-violation decoding failure for `decodeBoolMod`: for `2 ≤ q`, a ciphertext of
`false` with boundary noise `e = q / 8` decodes to `true ≠ false`. -/
theorem decodeBoolMod_fails_of_overflow {q n : ℕ} (hq : 2 ≤ q) (sq : Fin n → ZMod q)
    (ct : LWECiphertext n q)
    (hph : ct.phase sq = ((boolPhase q false + (q / 8 : ℕ) : ℤ) : ZMod q)) :
    decodeBoolMod q sq ct = true := by
  have hzero : boolPhase q false + (q / 8 : ℕ) = 0 := by simp [boolPhase]
  rw [hzero, Int.cast_zero] at hph
  have : NeZero q := ⟨by omega⟩
  simp only [decodeBoolMod, hph, ZMod.val_zero, decide_eq_true_eq]
  omega

/-- Generic Boolean-gate programmable-bootstrapping engine over secret keys cast to `ZMod q` LWE
secrets via `secretCast : SK → Fin n → ZMod q`, bundling the PBS evaluator, key-generation law, and
fresh-input noise law. -/
structure BoolPBSEngine (d n q : ℕ) [NeZero d] [NeZero q] (PK SK : Type) where
  /-- LWE secret vector in `Fin n → ZMod q` extracted from a secret key `sk`. -/
  secretCast : SK → Fin n → ZMod q
  /-- Programmable bootstrapping procedure on `ZMod (2 * d) → ZMod q` LUTs. -/
  pbs : PK → (ZMod (2 * d) → ZMod q) → LWECiphertext n q → LWECiphertext n q
  /-- Key-generation distribution over `(pk, sk)` pairs. -/
  keyGen : PMF (KeyPair PK SK)
  /-- Fresh-encryption integer noise distribution. -/
  eInLaw : PMF ℤ

/-- `ApproxHEScheme` induced by `BoolPBSEngine` with fresh `lweCtLaw` encryptions at `±(q / 8)`
and deterministic sign-bit decryption `decodeBoolMod`. -/
@[expose] noncomputable def BoolPBSEngine.toScheme {d n q : ℕ} [NeZero d] [NeZero q] {PK SK : Type}
    (E : BoolPBSEngine d n q PK SK) :
    ApproxHEScheme Bool (LWECiphertext n q) PK SK GateOp Bool where
  keyGen := E.keyGen
  enc _ sk b :=
    lweCtLaw (PMF.pure (E.secretCast sk)) (E.eInLaw.map Int.cast) (boolPhase q b : ZMod q)
  evalPlain := evalGatePlain
  evalCt pk op cts :=
    match op, cts with
    | .const b, [] => ⟨0, (boolPhase q b : ZMod q)⟩
    | .not, [ct] => ⟨-ct.mask, -ct.body⟩
    | .bin g, [ct₁, ct₂] => E.pbs pk (signLUT d q) (g.affineInput ct₁ ct₂)
    | _, _ => ⟨0, (boolPhase q false : ZMod q)⟩
  dec sk ct := PMF.pure (decodeBoolMod q (E.secretCast sk) ct)

/-- Plaintext-only deterministic ideal decryption simulator for `BoolPBSEngine.toScheme`. -/
@[expose] noncomputable def BoolPBSEngine.idealDec {d n q : ℕ} [NeZero d] [NeZero q] {PK SK : Type}
    (_ : BoolPBSEngine d n q PK SK) : PK → Bool → PMF Bool :=
  fun _ b => PMF.pure b

private theorem encryptsBoolMod_of_mem_support_enc {d n q B_in : ℕ} [NeZero d] [NeZero q]
    {PK SK : Type} (E : BoolPBSEngine d n q PK SK) (hin : ∀ e ∈ E.eInLaw.support, |e| ≤ (B_in : ℤ))
    {pk : PK} {sk : SK} {b : Bool} {ct : LWECiphertext n q}
    (hct : ct ∈ (E.toScheme.enc pk sk b).support) :
    EncryptsBoolMod q (E.secretCast sk) B_in ct b := by
  dsimp only [BoolPBSEngine.toScheme, lweCtLaw] at hct
  supp_cases hct with ⟨a, _, ⟨e, he, rfl⟩, rfl⟩
  exact ⟨e, by rw [phase_shiftLWECt, phase_lweEncrypt, Int.cast_add, add_comm], hin e he⟩

/-- Fresh-encryption exact decryption correctness for `BoolPBSEngine.toScheme`. -/
theorem BoolPBSEngine.dec_enc_eq {d n q B_in : ℕ} [NeZero d] [NeZero q] {PK SK : Type}
    (E : BoolPBSEngine d n q PK SK) (hin : ∀ e ∈ E.eInLaw.support, |e| ≤ (B_in : ℤ))
    (hB : B_in < q / 8) (pk : PK) (sk : SK) (b : Bool) {ct : LWECiphertext n q}
    (hct : ct ∈ (E.toScheme.enc pk sk b).support) :
    E.toScheme.dec sk ct = E.idealDec pk b :=
  congrArg PMF.pure (decodeBoolMod_of_encryptsBoolMod hB
    (encryptsBoolMod_of_mem_support_enc E hin hct))

private theorem BoolPBSEngine.encryptsBool_evalCt {d n q B : ℕ} [NeZero d] [NeZero q] {PK SK : Type}
    (E : BoolPBSEngine d n q PK SK) {pk : PK} {sk : SK}
    (hpbs : ∀ (g : BootBinGate) (ct₁ ct₂ : LWECiphertext n q) (b₁ b₂ : Bool),
      EncryptsBoolMod q (E.secretCast sk) B ct₁ b₁ → EncryptsBoolMod q (E.secretCast sk) B ct₂ b₂ →
      EncryptsBoolMod q (E.secretCast sk) B (E.pbs pk (signLUT d q) (g.affineInput ct₁ ct₂))
        (g.eval b₁ b₂))
    (op : GateOp) {cts : List (LWECiphertext n q)} {ms : List Bool}
    (hargs : List.Forall₂ (EncryptsBoolMod q (E.secretCast sk) B) cts ms) :
    EncryptsBoolMod q (E.secretCast sk) B (E.toScheme.evalCt pk op cts) (evalGatePlain op ms) := by
  have htriv (b : Bool) : EncryptsBoolMod q (E.secretCast sk) B ⟨0, (boolPhase q b : ZMod q)⟩ b :=
    ⟨0, by simp [LWECiphertext.phase], by simp⟩
  cases op with
  | const b =>
    cases hargs with | nil => exact htriv b | cons _ _ => exact htriv false
  | not =>
    cases hargs with
    | nil => exact htriv false
    | cons h₁ ht =>
      cases ht with
      | nil =>
        obtain ⟨e, hph, he⟩ := h₁
        rename_i ct₁ m₁
        refine ⟨-e, ?_, by simpa [abs_neg] using he⟩
        have hb : boolPhase q (!m₁) = -boolPhase q m₁ := by cases m₁ <;> simp [boolPhase]
        dsimp only [BoolPBSEngine.toScheme, evalGatePlain]
        rw [LWECiphertext.phase, neg_dotProduct,
          show -ct₁.body - -(ct₁.mask ⬝ᵥ E.secretCast sk) =
            -(ct₁.body - ct₁.mask ⬝ᵥ E.secretCast sk) by ring,
          ← LWECiphertext.phase, hph, hb]
        push_cast
        ring
      | cons _ _ => exact htriv false
  | bin g =>
    cases hargs with
    | nil => exact htriv false
    | cons h₁ ht₁ =>
      cases ht₁ with
      | nil => exact htriv false
      | cons h₂ ht₂ =>
        cases ht₂ with
        | nil => exact hpbs g _ _ _ _ h₁ h₂
        | cons _ _ => exact htriv false

private theorem marginOK_of_bootGateMarginOK {d q B n : ℕ} {s : Fin n → Bool}
    (hmargin : bootGateMarginOK d q B s) (g : BootBinGate) :
    g.marginOK d q B (BitString.weight s) := by
  unfold bootGateMarginOK at hmargin
  cases g with
  | and | or => exact hmargin
  | xor =>
    unfold BootBinGate.marginOK at hmargin ⊢
    exact (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left q two_pos)) _).trans_lt hmargin

/-- Depth-independent gate invariant: under `8 ∣ q`, a valid evaluation key `ek`,
`pbsNoiseBound ... ≤ B`, and `bootGateMarginOK d q B s`, `evalGateCt` maps any list of ciphertexts
satisfying `EncryptsBool q s B` for `ms` to a ciphertext satisfying `EncryptsBool q s B` for
`evalGatePlain op ms`. -/
theorem encryptsBool_evalGateCt {d n q ℓ ℓ_ks B : ℕ} [NeZero d]
    {b_g b_ks B_rgsw B_lweks : ℕ} {S : Negacyclic (ZMod q) d} {s : Fin n → Bool}
    {ek : TFHEEvalKey d n q ℓ ℓ_ks}
    (hq8 : 8 ∣ q) (hek : ValidEvalKey b_g b_ks B_rgsw B_lweks S s ek)
    (hB : pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks ≤ B)
    (hmargin : bootGateMarginOK d q B s)
    (op : GateOp) {cts : List (LWECiphertext n q)} {ms : List Bool}
    (hargs : List.Forall₂ (EncryptsBool q s B) cts ms) :
    EncryptsBool q s B (evalGateCt b_g b_ks ek op cts) (evalGatePlain op ms) := by
  by_cases hq0 : q = 0
  · subst hq0
    exact absurd hmargin (by
      unfold bootGateMarginOK BootBinGate.marginOK
      simp)
  · have : NeZero q := ⟨hq0⟩
    let E : BoolPBSEngine d n q (TFHEEvalKey d n q ℓ ℓ_ks) (Fin n → Bool) :=
      { secretCast := binarySecret q
        pbs := fun ek f ct => pbs b_g b_ks ek.bk ek.ksk f ct
        keyGen := PMF.pure ⟨ek, s⟩
        eInLaw := PMF.pure 0 }
    exact E.encryptsBool_evalCt (fun g ct₁ ct₂ b₁ b₂ h₁ h₂ =>
      let ⟨e, hph, he⟩ := g.encryptsBool_apply hq8 hek
        (marginOK_of_bootGateMarginOK hmargin g) h₁ h₂
      ⟨e, hph, he.trans (Nat.cast_le.mpr hB)⟩) op hargs

section BoolPBSEngineINDCPAD
variable {d n q B_in B_eff : ℕ} [NeZero d] [NeZero q] {PK SK : Type}
  (E : BoolPBSEngine d n q PK SK)
  (hin : ∀ e ∈ E.eInLaw.support, |e| ≤ (B_in : ℤ)) (hBin : B_in ≤ B_eff) (hB : B_eff < q / 8)
  (hpbs : ∀ kp ∈ E.keyGen.support, ∀ (g : BootBinGate) (ct₁ ct₂ : LWECiphertext n q)
    (b₁ b₂ : Bool), EncryptsBoolMod q (E.secretCast kp.sk) B_eff ct₁ b₁ →
    EncryptsBoolMod q (E.secretCast kp.sk) B_eff ct₂ b₂ →
    EncryptsBoolMod q (E.secretCast kp.sk) B_eff (E.pbs kp.pk (signLUT d q) (g.affineInput ct₁ ct₂))
      (g.eval b₁ b₂))
include hin hBin hB hpbs

private theorem BoolPBSEngine.indCPADRealGame_eq_sim (b : Bool)
    (A : INDCPADAdversary Bool (LWECiphertext n q) PK GateOp Bool) :
    indCPADRealGame E.toScheme b A = indCPADSimGame E.toScheme E.idealDec b A := by
  refine PMF.bind_congr_on_support E.keyGen _ _ fun kp hkp =>
    ProbOracleComp.runWith_map_fst_of_invariant (indCPADOracle E.toScheme kp.pk kp.sk b)
      (indCPADSimOracle E.toScheme E.idealDec kp.pk kp.sk b) id
      (fun st => ∀ e ∈ st.entries,
        EncryptsBoolMod q (E.secretCast kp.sk) B_eff e.ct (if b then e.msg1 else e.msg0))
      ?_ ?_ (A kp.pk) ⟨[]⟩ (fun _ h => by simp at h)
  · intro qry st hst a st' hmem
    cases qry with
    | enc m₀ m₁ =>
      supp_cases hmem [indCPADOracle] with ⟨ct, hct, rfl, rfl⟩
      exact fun e he => (List.mem_append.mp he).elim (hst e) fun he' =>
        let ⟨err, hph, herr⟩ := encryptsBoolMod_of_mem_support_enc E hin hct
        List.mem_singleton.mp he' ▸ ⟨err, hph, herr.trans (Nat.cast_le.mpr hBin)⟩
    | eval op idxs =>
      dsimp only [indCPADOracle] at hmem
      rcases hmap : idxs.mapM (fun i => st.entries[i]?) with _ | es <;> rw [hmap] at hmem
      · exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2 ▸ hst
      · supp_cases hmem with ⟨rfl, rfl⟩
        refine fun e he => (List.mem_append.mp he).elim (hst e) fun he' => ?_
        rcases List.mem_singleton.mp he' with rfl
        rw [show (if b then E.toScheme.evalPlain op (es.map INDCPADEntry.msg1)
            else E.toScheme.evalPlain op (es.map INDCPADEntry.msg0)) =
            evalGatePlain op (es.map fun x => if b then x.msg1 else x.msg0) by cases b <;> rfl]
        refine E.encryptsBool_evalCt (hpbs kp hkp) op ?_
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        exact fun x hx =>
          let ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp hx
          let ⟨hlen, hrel⟩ := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp hmap)
          hxk ▸ hst _ (List.mem_of_getElem? (hrel k (hlen ▸ hk) hk))
    | dec idx =>
      dsimp only [indCPADOracle] at hmem
      rcases hget : st.entries[idx]? with _ | e <;> rw [hget] at hmem
      · exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2 ▸ hst
      · dsimp only at hmem
        split_ifs at hmem
        · supp_cases hmem with ⟨_, _, _, rfl⟩
          exact hst
        · exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2 ▸ hst
  · intro qry st hst
    rw [show (fun x : _ × _ => (x.1, id x.2)) = id from rfl, PMF.map_id]
    cases qry with
    | enc _ _ | eval _ _ => rfl
    | dec idx =>
      simp only [indCPADOracle, indCPADSimOracle, id_eq]
      rcases hget : st.entries[idx]? with _ | e
      · rfl
      · dsimp only
        split_ifs with heq
        · exact congrArg (·.map fun y => (some y, st)) (congrArg PMF.pure
            (decodeBoolMod_of_encryptsBoolMod hB
              (by simpa only [← heq, ite_self] using hst e (List.mem_of_getElem? hget))))
        · rfl

private theorem BoolPBSEngine.indCPADAdvantage_eq_sim
    (A : INDCPADAdversary Bool (LWECiphertext n q) PK GateOp Bool) :
    indCPADAdvantage E.toScheme A = indCPADSimAdvantage E.toScheme E.idealDec A := by
  unfold indCPADAdvantage indCPADSimAdvantage
  rw [E.indCPADRealGame_eq_sim hin hBin hB hpbs false A,
    E.indCPADRealGame_eq_sim hin hBin hB hpbs true A]

/-- Exact single-world `IND-CPA^D` game equality with passive `IND-CPA` via `toPassiveAdversary`. -/
theorem BoolPBSEngine.indCPADRealGame_eq_indCPAGame (b : Bool)
    (A : INDCPADAdversary Bool (LWECiphertext n q) PK GateOp Bool) :
    indCPADRealGame E.toScheme b A =
      indCPAGame E.toScheme b (toPassiveAdversary evalGatePlain (fun _ m => pure m) A) := by
  rw [E.indCPADRealGame_eq_sim hin hBin hB hpbs b A]
  have hsim : E.idealDec = fun _ m => ProbComp.eval (pure m) := by
    funext _ m
    simp [BoolPBSEngine.idealDec, ProbComp.eval_pure]
  rw [hsim, indCPADSimGame_eq_indCPAGame_toPassiveAdversary]
  rfl

/-- Exact two-world `IND-CPA^D`-to-passive-`IND-CPA` advantage equality. -/
theorem BoolPBSEngine.indCPADAdvantage_eq_indCPAAdvantage
    (A : INDCPADAdversary Bool (LWECiphertext n q) PK GateOp Bool) :
    indCPADAdvantage E.toScheme A =
      indCPAAdvantage E.toScheme (toPassiveAdversary evalGatePlain (fun _ m => pure m) A) := by
  unfold indCPADAdvantage indCPAAdvantage
  rw [E.indCPADRealGame_eq_indCPAGame hin hBin hB hpbs false A,
    E.indCPADRealGame_eq_indCPAGame hin hBin hB hpbs true A]

/-- Exact random-bit `IND-CPA^D` guessing-advantage equality with `indCPADSimGuessGame`. -/
theorem BoolPBSEngine.indCPADGuessAdvantage_eq_sim
    (A : INDCPADAdversary Bool (LWECiphertext n q) PK GateOp Bool) :
    Game.guessingAdvantage (indCPADGuessGame E.toScheme A) =
      Game.guessingAdvantage (indCPADSimGuessGame E.toScheme E.idealDec A) := by
  refine congrArg Game.guessingAdvantage ?_
  unfold indCPADGuessGame indCPADSimGuessGame
  refine congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun b => ?_)
  exact congrArg (fun g => g.bind fun guess => PMF.pure (decide (guess = b)))
    (E.indCPADRealGame_eq_sim hin hBin hB hpbs b A)

end BoolPBSEngineINDCPAD

/-- Exact 1-query overflow separation: when `eInLaw = PMF.pure (q / 8)` and `2 ≤ q`, querying
`Enc(false, false)` then `Dec(0)` separates real and simulated `IND-CPA^D` games with advantage
`1`. -/
theorem BoolPBSEngine.indCPADAdvantage_overflow_eq_one {d n q : ℕ} [NeZero d] [NeZero q]
    {PK SK : Type} (E : BoolPBSEngine d n q PK SK) (hq : 2 ≤ q)
    (he : E.eInLaw = PMF.pure (q / 8 : ℕ)) :
    let A : INDCPADAdversary Bool (LWECiphertext n q) PK GateOp Bool := fun _ => do
      let _ ← ProbOracleComp.query (INDCPADQuery.enc false false)
      let out ← ProbOracleComp.query (INDCPADQuery.dec 0)
      pure (out.getD false)
    indCPADRealGame E.toScheme false A = PMF.pure true ∧
    indCPADSimGame E.toScheme E.idealDec false A = PMF.pure false ∧
    Game.advantage (indCPADRealGame E.toScheme false A)
      (indCPADSimGame E.toScheme E.idealDec false A) = 1 := by
  intro A
  have hreal : indCPADRealGame E.toScheme false A = PMF.pure true := by
    unfold indCPADRealGame
    refine (PMF.bind_congr_on_support E.keyGen _ (fun _ => PMF.pure true) fun kp _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [A, runWith_norm, indCPADOracle, pmf_norm, BoolPBSEngine.toScheme, lweCtLaw, he]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    have hfail := decodeBoolMod_fails_of_overflow hq (E.secretCast kp.sk)
      (shiftLWECt (boolPhase q false : ZMod q)
        (lweEncrypt (E.secretCast kp.sk) a (((q / 8 : ℕ) : ℤ) : ZMod q)))
      (by rw [phase_shiftLWECt, phase_lweEncrypt, Int.cast_add, add_comm])
    simpa only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.getElem?_cons_zero, pmf_norm,
      Option.getD_some] using congrArg PMF.pure hfail
  have hsim : indCPADSimGame E.toScheme E.idealDec false A = PMF.pure false := by
    simp [indCPADSimGame, A, runWith_norm, indCPADSimOracle, BoolPBSEngine.idealDec,
      pmf_norm, PMF.bind_const]
  exact ⟨hreal, hsim, by
    rw [hreal, hsim]
    simp [Game.advantage, Game.succProbability]⟩

/-! ### 3. Bootstrapped TFHE Boolean-Gate Scheme and IND-CPA^D Simulation Step -/

/-- Bootstrapped TFHE Boolean-gate `ApproxHEScheme` supporting unbounded-depth `const`, `not`,
`and`, `or`, and `xor` evaluation (`evalGateCt`) and exact deterministic sign-bit decryption
`decodeBool` without noise flooding. Public keys are `TFHEEvalKey d n q ℓ ℓ_ks` sampled from
`tfheEvalKeyLaw`, secret keys are binary vectors `Fin n → Bool`, and fresh encryptions use
`lweCtLaw` centered at `±(q / 8)`. -/
@[expose] noncomputable def tfheGateScheme {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks : ℕ) (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (eInLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) :
    ApproxHEScheme Bool (LWECiphertext n q) (TFHEEvalKey d n q ℓ ℓ_ks) (Fin n → Bool)
      GateOp Bool where
  keyGen := do
    let s_in ← sInLaw
    let S ← sRLWELaw
    let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
    pure ⟨ek, s_in⟩
  enc _ s_in b :=
    lweCtLaw (PMF.pure (binarySecret q s_in)) (eInLaw.map Int.cast) (boolPhase q b : ZMod q)
  evalPlain := evalGatePlain
  evalCt ek := evalGateCt b_g b_ks ek
  dec s_in ct := PMF.pure (decodeBool q s_in ct)

/-- Plaintext-only ideal decryption simulator for `tfheGateScheme`: returns the exact plaintext
bit `b` deterministically, independent of `ek` and any secret key or ciphertext. -/
@[expose] noncomputable def tfheGateIdealDec {d n q ℓ ℓ_ks : ℕ} :
    TFHEEvalKey d n q ℓ ℓ_ks → Bool → PMF Bool :=
  fun _ b => PMF.pure b

private noncomputable def tfheGateEngine {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks : ℕ) (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (eInLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) :
    BoolPBSEngine d n q (TFHEEvalKey d n q ℓ ℓ_ks) (Fin n → Bool) where
  secretCast := binarySecret q
  pbs ek f ct := pbs b_g b_ks ek.bk ek.ksk f ct
  keyGen := (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw).keyGen
  eInLaw := eInLaw

/-- Fresh-encryption decryption correctness for `tfheGateScheme`: when `eInLaw` has support
bounded by `B_in < q / 8`, every supported fresh encryption of `b` decrypts deterministically to
`tfheGateIdealDec ek b` (`PMF.pure b`). -/
theorem tfheGateScheme_dec_enc_eq {d q ℓ ℓ_ks n B_in : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks : ℕ) (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (eInLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hin : ∀ e ∈ eInLaw.support, |e| ≤ (B_in : ℤ)) (hB : B_in < q / 8)
    (ek : TFHEEvalKey d n q ℓ ℓ_ks) (s_in : Fin n → Bool) (b : Bool)
    {ct : LWECiphertext n q}
    (hct : ct ∈ ((tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw).enc
      ek s_in b).support) :
    (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw).dec s_in ct =
      tfheGateIdealDec ek b :=
  (tfheGateEngine b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw).dec_enc_eq
    hin hB ek s_in b hct

private theorem tfheGateEngine_pbs_step {d q ℓ ℓ_ks n B_in B_rgsw B_lweks : ℕ}
    [NeZero d] [NeZero q] (b_g b_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (eInLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq8 : 8 ∣ q) (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hbk : ∀ err ∈ bkErrLaw.support, ∀ k j i,
      |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw)
    (hksk : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (hmargin : ∀ s ∈ sInLaw.support,
      bootGateMarginOK d q (max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) s) :
    let E := tfheGateEngine b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
    let B_eff := max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)
    B_eff < q / 8 ∧
    ∀ kp ∈ E.keyGen.support, ∀ (g : BootBinGate) (ct₁ ct₂ : LWECiphertext n q) (b₁ b₂ : Bool),
      EncryptsBoolMod q (E.secretCast kp.sk) B_eff ct₁ b₁ →
      EncryptsBoolMod q (E.secretCast kp.sk) B_eff ct₂ b₂ →
      EncryptsBoolMod q (E.secretCast kp.sk) B_eff
        (E.pbs kp.pk (signLUT d q) (g.affineInput ct₁ ct₂)) (g.eval b₁ b₂) := by
  intro E B_eff
  have hB : B_eff < q / 8 := by
    obtain ⟨s₀, hs₀⟩ := sInLaw.support_nonempty
    have hm := hmargin s₀ hs₀
    have h16 : 16 * B_eff < q := Nat.lt_of_mul_lt_mul_left (a := d) (by
      dsimp only [B_eff]
      unfold bootGateMarginOK BootBinGate.marginOK at hm
      rw [← mul_assoc, mul_comm d 16]
      omega)
    omega
  refine ⟨hB, fun kp hkp g ct₁ ct₂ b₁ b₂ h₁ h₂ => ?_⟩
  simp only [E, tfheGateEngine, tfheGateScheme, tfheEvalKeyLaw, bkLaw, rgswVecLaw, lweKskLaw,
    supp_norm] at hkp
  rcases hkp with ⟨s_in, hs_in, S, _, _, ⟨_, ⟨a₀, a₁, err_bk, herr_bk, rfl⟩,
    _, ⟨a_ks, err_ks, herr_ks, rfl⟩, rfl⟩, rfl⟩
  let ek : TFHEEvalKey d n q ℓ ℓ_ks :=
    ⟨fun i => rgswEncrypt b_g S (if s_in i then 1 else 0) (a₀ i) (a₁ i) (err_bk.1 i) (err_bk.2 i),
      ⟨fun j r => lweEncrypt (binarySecret q s_in) (a_ks j r)
        (2 ^ (r.val * b_ks) * S.coeffs j + (err_ks j r : ZMod q))⟩⟩
  obtain ⟨e, hph, he⟩ := g.encryptsBool_apply hq8 (ek := ek) (S := S)
    { hq_g := hq_g
      hq_ks := hq_ks
      hbk := ⟨err_bk.1, err_bk.2,
        fun i => isRGSW_rgswEncrypt b_g S (if s_in i then 1 else 0) (a₀ i) (a₁ i) _ _,
        fun k j i => (hbk err_bk herr_bk k j i).1,
        fun k j i => (hbk err_bk herr_bk k j i).2⟩
      hksk := ⟨err_ks, fun j r => phase_lweEncrypt _ _ _, hksk err_ks herr_ks⟩ }
    (marginOK_of_bootGateMarginOK (hmargin s_in hs_in) g) h₁ h₂
  exact ⟨e, hph, he.trans (Nat.cast_le.mpr (le_max_right _ _))⟩

/-- Unbounded-depth, unbounded-query `IND-CPA^D` simulation step for `tfheGateScheme`: under
`8 ∣ q`, gadget coverage, bounded-support fresh and evaluation-key errors, and `bootGateMarginOK`
at `max B_in (pbsNoiseBound ...)` across `sInLaw.support`, the real `IND-CPA^D` game law equals
the plaintext-only simulated game law `indCPADSimGame ... tfheGateIdealDec` for every adaptive
adversary `A` (with no gate-depth bound and no `DecQueryBounded` limit). -/
theorem indCPADRealGame_tfheGateScheme_eq_sim {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (eInLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq8 : 8 ∣ q) (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hin : ∀ e ∈ eInLaw.support, |e| ≤ (B_in : ℤ))
    (hbk : ∀ err ∈ bkErrLaw.support, ∀ k j i,
      |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw)
    (hksk : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (hmargin : ∀ s ∈ sInLaw.support,
      bootGateMarginOK d q (max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) s)
    (b : Bool)
    (A : INDCPADAdversary Bool (LWECiphertext n q) (TFHEEvalKey d n q ℓ ℓ_ks) GateOp Bool) :
    indCPADRealGame (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw) b A =
      indCPADSimGame (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw)
        tfheGateIdealDec b A :=
  let hv := tfheGateEngine_pbs_step b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
    hq8 hq_g hq_ks hbk hksk hmargin
  (tfheGateEngine b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw).indCPADRealGame_eq_sim
    hin (le_max_left _ _) hv.1 hv.2 b A

/-- Two-world `IND-CPA^D` advantage equality step for `tfheGateScheme`: under the hypotheses of
`indCPADRealGame_tfheGateScheme_eq_sim`, every adaptive adversary `A` (unbounded gate depth and
unbounded queries) has `indCPADAdvantage` identically equal to `indCPADSimAdvantage`. -/
theorem indCPADAdvantage_tfheGateScheme_eq_sim {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (eInLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq8 : 8 ∣ q) (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hin : ∀ e ∈ eInLaw.support, |e| ≤ (B_in : ℤ))
    (hbk : ∀ err ∈ bkErrLaw.support, ∀ k j i,
      |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw)
    (hksk : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (hmargin : ∀ s ∈ sInLaw.support,
      bootGateMarginOK d q (max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) s)
    (A : INDCPADAdversary Bool (LWECiphertext n q) (TFHEEvalKey d n q ℓ ℓ_ks) GateOp Bool) :
    indCPADAdvantage (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw) A =
      indCPADSimAdvantage (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw)
        tfheGateIdealDec A :=
  let hv := tfheGateEngine_pbs_step b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
    hq8 hq_g hq_ks hbk hksk hmargin
  (tfheGateEngine b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw).indCPADAdvantage_eq_sim
    hin (le_max_left _ _) hv.1 hv.2 A

/-- Two-world `IND-CPA^D`-to-passive-`IND-CPA` advantage equality step for `tfheGateScheme`: under
the hypotheses of `indCPADRealGame_tfheGateScheme_eq_sim`, every adaptive adversary `A` has
`indCPADAdvantage` identically equal to the passive `indCPAAdvantage` of
`toPassiveAdversary evalGatePlain (fun _ b => pure b) A` (no `IsOraclePPT` witness is claimed). -/
theorem indCPADAdvantage_tfheGateScheme_eq_passive {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (eInLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq8 : 8 ∣ q) (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hin : ∀ e ∈ eInLaw.support, |e| ≤ (B_in : ℤ))
    (hbk : ∀ err ∈ bkErrLaw.support, ∀ k j i,
      |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw)
    (hksk : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (hmargin : ∀ s ∈ sInLaw.support,
      bootGateMarginOK d q (max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) s)
    (A : INDCPADAdversary Bool (LWECiphertext n q) (TFHEEvalKey d n q ℓ ℓ_ks) GateOp Bool) :
    indCPADAdvantage (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw) A =
      indCPAAdvantage (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw)
        (toPassiveAdversary evalGatePlain (fun _ b => pure b) A) :=
  let hv := tfheGateEngine_pbs_step b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
    hq8 hq_g hq_ks hbk hksk hmargin
  (tfheGateEngine b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw
    kskErrLaw).indCPADAdvantage_eq_indCPAAdvantage hin (le_max_left _ _) hv.1 hv.2 A

/-- Single-world guessing-advantage equality step for `tfheGateScheme`: under the hypotheses of
`indCPADRealGame_tfheGateScheme_eq_sim`, every adaptive adversary `A` has random-bit `IND-CPA^D`
guessing advantage identically equal to its simulated-decryption guessing advantage. -/
theorem indCPADGuessAdvantage_tfheGateScheme_eq_sim {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (eInLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq8 : 8 ∣ q) (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hin : ∀ e ∈ eInLaw.support, |e| ≤ (B_in : ℤ))
    (hbk : ∀ err ∈ bkErrLaw.support, ∀ k j i,
      |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw)
    (hksk : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (hmargin : ∀ s ∈ sInLaw.support,
      bootGateMarginOK d q (max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) s)
    (A : INDCPADAdversary Bool (LWECiphertext n q) (TFHEEvalKey d n q ℓ ℓ_ks) GateOp Bool) :
    Game.guessingAdvantage
        (indCPADGuessGame (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw) A) =
      Game.guessingAdvantage
        (indCPADSimGuessGame (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw)
          tfheGateIdealDec A) :=
  let hv := tfheGateEngine_pbs_step b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
    hq8 hq_g hq_ks hbk hksk hmargin
  (tfheGateEngine b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw
    kskErrLaw).indCPADGuessAdvantage_eq_sim hin (le_max_left _ _) hv.1 hv.2 A

/-- Exact margin-violation decoding failure: for any modulus `2 ≤ q`, a ciphertext encoding
`false` with boundary noise `e = q / 8` decodes via `decodeBool` to `true ≠ false`, showing the
`B < q / 8` noise-margin premise cannot be dropped. -/
theorem tfheGate_decode_fails_of_overflow {q n : ℕ} (hq : 2 ≤ q) (s : Fin n → Bool)
    (ct : LWECiphertext n q)
    (hph : ct.phase (binarySecret q s) = ((boolPhase q false + (q / 8 : ℕ) : ℤ) : ZMod q)) :
    decodeBool q s ct = true :=
  decodeBoolMod_fails_of_overflow hq (binarySecret q s) ct hph

/-! ### 4. Inline Witnesses -/

private noncomputable def witGateScheme (eInLaw : PMF ℤ) :
    ApproxHEScheme Bool (LWECiphertext 2 65536) (TFHEEvalKey 8 2 65536 16 16) (Fin 2 → Bool)
      GateOp Bool :=
  tfheGateScheme 1 1 (PMF.uniformOfFintype (Fin 2 → Bool))
    (PMF.pure (Negacyclic.ofCoeffs fun _ => (1 : ZMod 65536))) eInLaw
    (PMF.pure (fun _ _ => Negacyclic.ofCoeffs fun _ => (1 : ℤ),
      fun _ _ => Negacyclic.ofCoeffs fun _ => (1 : ℤ)))
    (PMF.pure (fun _ _ => (1 : ℤ)))

private def witXorDecAdv {d n q ℓ ℓ_ks : ℕ} :
    INDCPADAdversary Bool (LWECiphertext n q) (TFHEEvalKey d n q ℓ ℓ_ks) GateOp Bool :=
  fun _ => do
    let _ ← ProbOracleComp.query (INDCPADQuery.enc true true)
    let _ ← ProbOracleComp.query (INDCPADQuery.enc false false)
    let _ ← ProbOracleComp.query (INDCPADQuery.eval (.bin .xor) [0, 1])
    let out ← ProbOracleComp.query (INDCPADQuery.dec 2)
    pure (out.getD false)

private def witOverflowDecAdv {d n q ℓ ℓ_ks : ℕ} :
    INDCPADAdversary Bool (LWECiphertext n q) (TFHEEvalKey d n q ℓ ℓ_ks) GateOp Bool :=
  fun _ => do
    let _ ← ProbOracleComp.query (INDCPADQuery.enc false false)
    let out ← ProbOracleComp.query (INDCPADQuery.dec 0)
    pure (out.getD false)

-- Witness 1 & 2 (non-vacuous concrete parameters `d = 8, n = 2, q = 2 ^ 16, b_g = b_ks = 1`,
-- `ℓ = ℓ_ks = 16`, uniform `Fin 2 → Bool` secret, nonzero `±1` fresh noise, nonzero key errors):
-- instantiates `indCPADRealGame_tfheGateScheme_eq_sim`, `indCPADAdvantage_tfheGateScheme_eq_sim`,
-- `indCPADAdvantage_tfheGateScheme_eq_passive`, and `indCPADGuessAdvantage_tfheGateScheme_eq_sim`
-- on `witXorDecAdv` (querying `Enc(true, true)`, `Enc(false, false)`, `Eval(.bin .xor, [0, 1])`,
-- `Dec(2)`), confirming real game output `PMF.pure true` (`xor true false = true`).
private example :
    let eLaw : PMF ℤ := (PMF.uniformOfFintype Bool).map fun x => if x then 1 else -1
    let S := witGateScheme eLaw
    indCPADRealGame S false witXorDecAdv = PMF.pure true ∧
    indCPADAdvantage S witXorDecAdv = indCPADSimAdvantage S tfheGateIdealDec witXorDecAdv ∧
    indCPADAdvantage S witXorDecAdv =
      indCPAAdvantage S (toPassiveAdversary evalGatePlain (fun _ b => pure b) witXorDecAdv) ∧
    Game.guessingAdvantage (indCPADGuessGame S witXorDecAdv) =
      Game.guessingAdvantage (indCPADSimGuessGame S tfheGateIdealDec witXorDecAdv) := by
  intro eLaw S
  have hin : ∀ e ∈ eLaw.support, |e| ≤ ((1 : ℕ) : ℤ) := fun e he => by
    supp_cases he [eLaw] with ⟨x, rfl⟩
    cases x <;> decide
  have hbk : ∀ err ∈ (PMF.pure (fun (_ : Fin 2) (_ : Fin 16) =>
      Negacyclic.ofCoeffs fun _ : Fin 8 => (1 : ℤ),
      fun (_ : Fin 2) (_ : Fin 16) => Negacyclic.ofCoeffs fun _ : Fin 8 => (1 : ℤ))).support,
      ∀ k j i, |(err.1 k j).coeffs i| ≤ 1 ∧ |(err.2 k j).coeffs i| ≤ 1 := by
    intro err herr k j i
    supp_cases herr with rfl
    simp
  have hksk : ∀ err ∈ (PMF.pure (fun (_ : Fin 8) (_ : Fin 16) => (1 : ℤ))).support,
      ∀ j r, |err j r| ≤ ((1 : ℕ) : ℤ) := by
    intro err herr j r
    supp_cases herr with rfl
    simp
  have hmargin : ∀ s ∈ (PMF.uniformOfFintype (Fin 2 → Bool)).support,
      bootGateMarginOK 8 65536 (max 1 (pbsNoiseBound 2 8 1 16 1 1 16 1)) s := by
    intro s _
    have hwt : BitString.weight s ≤ 2 := BitString.weight_le_length s
    have hnum : BootBinGate.and.marginOK 8 65536 (max 1 (pbsNoiseBound 2 8 1 16 1 1 16 1)) 2 := by
      unfold BootBinGate.marginOK pbsNoiseBound
      decide
    unfold BootBinGate.marginOK at hnum
    unfold bootGateMarginOK BootBinGate.marginOK
    omega
  have hreal : indCPADRealGame S false witXorDecAdv =
      indCPADSimGame S tfheGateIdealDec false witXorDecAdv :=
    indCPADRealGame_tfheGateScheme_eq_sim 1 1 1 1 1 _ _ eLaw _ _
      (by decide) (by decide) (by decide) hin hbk hksk hmargin false witXorDecAdv
  have hsim : indCPADSimGame S tfheGateIdealDec false witXorDecAdv = PMF.pure true := by
    simp [indCPADSimGame, witXorDecAdv, runWith_norm, indCPADSimOracle, tfheGateIdealDec,
      pmf_norm, S, witGateScheme, tfheGateScheme, evalGatePlain, BootBinGate.eval, PMF.bind_const]
  exact ⟨hreal.trans hsim,
    indCPADAdvantage_tfheGateScheme_eq_sim 1 1 1 1 1 _ _ eLaw _ _
      (by decide) (by decide) (by decide) hin hbk hksk hmargin witXorDecAdv,
    indCPADAdvantage_tfheGateScheme_eq_passive 1 1 1 1 1 _ _ eLaw _ _
      (by decide) (by decide) (by decide) hin hbk hksk hmargin witXorDecAdv,
    indCPADGuessAdvantage_tfheGateScheme_eq_sim 1 1 1 1 1 _ _ eLaw _ _
      (by decide) (by decide) (by decide) hin hbk hksk hmargin witXorDecAdv⟩

-- Witness 3 (boundary separation witness): at noise `e = q / 8 = 8192`, `witOverflowDecAdv`
-- (querying `Enc(false, false)` then `Dec(0)`) separates `indCPADRealGame` (`PMF.pure true`)
-- from `indCPADSimGame` (`PMF.pure false`) with exact advantage `1`.
private example :
    let S := witGateScheme (PMF.pure ((65536 / 8 : ℕ) : ℤ))
    indCPADRealGame S false witOverflowDecAdv = PMF.pure true ∧
    indCPADSimGame S tfheGateIdealDec false witOverflowDecAdv = PMF.pure false ∧
    Game.advantage (indCPADRealGame S false witOverflowDecAdv)
      (indCPADSimGame S tfheGateIdealDec false witOverflowDecAdv) = 1 := by
  intro S
  have hreal : indCPADRealGame S false witOverflowDecAdv = PMF.pure true := by
    unfold indCPADRealGame
    refine (PMF.bind_congr_on_support S.keyGen _ (fun _ => PMF.pure true) fun kp _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [witOverflowDecAdv, runWith_norm, indCPADOracle, pmf_norm, S, witGateScheme,
      tfheGateScheme, lweCtLaw]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    have hfail := tfheGate_decode_fails_of_overflow (q := 65536) (by decide) kp.sk
      (shiftLWECt (boolPhase 65536 false : ZMod 65536)
        (lweEncrypt (binarySecret 65536 kp.sk) a (((65536 / 8 : ℕ) : ℤ) : ZMod 65536)))
      (by rw [phase_shiftLWECt, phase_lweEncrypt, Int.cast_add, add_comm])
    simpa only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.getElem?_cons_zero, pmf_norm,
      Option.getD_some] using congrArg PMF.pure hfail
  have hsim : indCPADSimGame S tfheGateIdealDec false witOverflowDecAdv = PMF.pure false := by
    simp [indCPADSimGame, witOverflowDecAdv, runWith_norm, indCPADSimOracle, tfheGateIdealDec,
      pmf_norm, PMF.bind_const]
  refine ⟨hreal, hsim, ?_⟩
  rw [hreal, hsim]
  simp [Game.advantage, Game.succProbability]

end Cslib.Crypto.RLWE.TFHE
