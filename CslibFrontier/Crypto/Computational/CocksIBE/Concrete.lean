/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CocksIBE.Security
public import CslibFrontier.Crypto.Computational.Encryption.Bitwise.Concrete
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete `(t, ε)` QR bounds, decryption error, finite-control transfer, and breaks for Cocks PKE

Packages the probabilistic single-identity Cocks encryption scheme and quadratic-residuosity
reduction of `CslibFrontier.Crypto.Computational.CocksIBE.Security` into concrete `(t, ε)` bounds,
finite-control transfers, asymptotic recovery, and concrete factoring/fixed-modulus breaks:

* **Concrete `< 1` regimes, decryption-error games, and bitwise `(t, ε)` QR reduction**:
  `cks_bitError_lt_one`, `cks_indcpaSlack_lt_one`, and `cks_wordSlack_lt_one` verify non-vacuous
  `< 1` regimes for both single-bit (`9 / 2 ^ n`, `15 / 2 ^ n`) and bounded-word (`dyadicSize L *
  (15 / 2 ^ n)`) bounds; `cksDecryptErrorGame` and `cksWordDecryptErrorGame` lift the decryption
  failure inequalities of `CocksIBE.Security` into `Game.SuccWithin`; and
  `advantage_wordGameOn_le_qr` lifts `advantage_game_le_qr` across bounded-length words via
  `Encryption.advantage_bitwiseEncrypt_eq`.
* **Finite-control concrete QR-to-IND-CPA transfer and runtime certificates**:
  `CksQRWrapperOverhead`, `WithinCocksQRControl`, `exists_withinControlProfile_qrDistinguisher`,
  `exists_computesInTimeOn_qrDistinguisher`, `indcpaControlWithin_cocksPKE`,
  `indcpa_cocksPKE_of_controlWithin`, and `wordINDCPA_cocksPKE_of_controlWithin` track explicit
  reduction-independent finite-control overheads for `qrDistinguisher`, transfer concrete QR bounds
  to concrete IND-CPA bounds, and recover uniform strict-PPT `Encryption.INDCPA` and
  `Encryption.WordINDCPA`.
* **Explicit `0`-query factoring and fixed-modulus breaks**: `factoringAdversary` (and its
  fixed-modulus specialization `fixedModulusAdversary`) runs Blum-root extraction `extractKey` and
  `decrypt` in polynomial time (`isPPT_factoringAdversary`), achieving single-bit and lifted
  multi-bit advantage at least `1 - 18 / 2 ^ n` (`advantage_factoringAdversary_ge`), forcing QR
  advantage at least `(1 - 33 / 2 ^ n) / 2` (`qr_advantage_ge_of_factoringOracle`), and refuting
  concrete `Game.IndistinguishableWithin`, `Encryption.INDCPA`, and `QuadraticResiduosityHard`
  (`not_indcpaWithin_of_factoringOracle`, `not_wordIndcpaWithin_of_factoringOracle`,
  `not_indcpa_of_factoringOracle`, `not_quadraticResiduosityHard_of_factoringOracle`).

## Scope

* Single-identity public-key Cocks encryption (`keyGen`, `encrypt`, `encryptWord`) only, matching
  `CslibFrontier.Crypto.Computational.CocksIBE.Security`; multi-identity IBE security with
  identity hashing and extraction queries is outside this module's scope.

## Main definitions

* `Cslib.Crypto.CocksIBE.cksDecryptErrorGame`,
  `Cslib.Crypto.CocksIBE.cksWordDecryptErrorGame`: concrete single-bit and multi-bit adaptive
  decryption-error games for `keyGen`.
* `Cslib.Crypto.CocksIBE.WithinCocksQRControl`, `Cslib.Crypto.CocksIBE.CksQRWrapperOverhead`:
  finite-control `ControlProfile` predicate on QR distinguishers and fixed two-stage wrapper
  overheads for `qrDistinguisher`.
* `Cslib.Crypto.CocksIBE.factoringAdversary`,
  `Cslib.Crypto.CocksIBE.fixedModulusAdversary`: uniform strict-PPT key-extraction adversaries.

## Main results

* `Cslib.Crypto.CocksIBE.cks_bitError_lt_one`, `Cslib.Crypto.CocksIBE.cks_indcpaSlack_lt_one`,
  `Cslib.Crypto.CocksIBE.cks_wordSlack_lt_one`: explicit `< 1` slack regime criteria.
* `Cslib.Crypto.CocksIBE.succWithin_cksDecryptErrorGame`,
  `Cslib.Crypto.CocksIBE.succWithin_cksWordDecryptErrorGame`: concrete `9 / 2 ^ n` and
  `maxLen n * (9 / 2 ^ n)` decryption-error bounds.
* `Cslib.Crypto.CocksIBE.advantage_wordGameOn_le_qr`: concrete bounded-word QR advantage bound.
* `Cslib.Crypto.CocksIBE.exists_withinControlProfile_qrDistinguisher`,
  `Cslib.Crypto.CocksIBE.exists_computesInTimeOn_qrDistinguisher`,
  `Cslib.Crypto.CocksIBE.indcpaControlWithin_cocksPKE`,
  `Cslib.Crypto.CocksIBE.indcpa_cocksPKE_of_controlWithin`,
  `Cslib.Crypto.CocksIBE.wordINDCPA_cocksPKE_of_controlWithin`: finite-control reduction transfer,
  runtime certificate, and asymptotic security recovery.
* `Cslib.Crypto.CocksIBE.advantage_factoringAdversary_ge`,
  `Cslib.Crypto.CocksIBE.not_indcpaWithin_of_factoringOracle`,
  `Cslib.Crypto.CocksIBE.not_wordIndcpaWithin_of_factoringOracle`,
  `Cslib.Crypto.CocksIBE.qr_advantage_ge_of_factoringOracle`,
  `Cslib.Crypto.CocksIBE.not_indcpa_of_factoringOracle`,
  `Cslib.Crypto.CocksIBE.not_quadraticResiduosityHard_of_factoringOracle`: concrete and
  asymptotic factoring / fixed-modulus breaks.

## References

* [C. Cocks, *An Identity Based Encryption Scheme Based on Quadratic Residues*, IMA 2001] (not yet
  in `references.bib`).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 3.11.
-/

public section

namespace Cslib.Crypto.CocksIBE

open Cslib Cslib.Probability Probability.ControlTime Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal

/-! ### Concrete `< 1` regimes, decryption-error games, and bounded-word QR bound -/

/-- Concrete `< 1` regime criterion for single-bit Cocks decryption error `9 / 2 ^ n`. -/
theorem cks_bitError_lt_one {n : ℕ} (hn : 4 ≤ n) : (9 : ℝ≥0) / 2 ^ n < 1 := by
  rw [div_lt_one (by positivity)]
  have hpow : 16 ≤ 2 ^ n := (by norm_num : 16 = 2 ^ 4) ▸ Nat.pow_le_pow_right (by norm_num) hn
  exact_mod_cast (by omega : 9 < 2 ^ n)

/-- Concrete `< 1` regime criterion for the single-bit IND-CPA QR reduction slack `15 / 2 ^ n`. -/
theorem cks_indcpaSlack_lt_one {n : ℕ} (hn : 4 ≤ n) : (15 : ℝ≥0) / 2 ^ n < 1 := by
  rw [div_lt_one (by positivity)]
  have hpow : 16 ≤ 2 ^ n := (by norm_num : 16 = 2 ^ 4) ▸ Nat.pow_le_pow_right (by norm_num) hn
  exact_mod_cast (by omega : 15 < 2 ^ n)

/-- Concrete `< 1` regime criterion for the bounded-word IND-CPA QR reduction slack. -/
theorem cks_wordSlack_lt_one {L n : ℕ} (h : dyadicSize L * 15 < 2 ^ n) :
    (dyadicSize L : ℝ≥0) * ((15 : ℝ≥0) / 2 ^ n) < 1 := by
  rw [mul_div_assoc', div_lt_one (by positivity)]
  exact_mod_cast h

/-- Concrete single-bit adaptive decryption-error game for `keyGen gen`:
choose `m ← chooseMsg n pk`, encrypt `m`, and succeed iff `decrypt sk ct ≠ m`. -/
@[expose] noncomputable def cksDecryptErrorGame (gen : ℕ → ProbComp ModulusDesc)
    (chooseMsg : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let keys ← keyGen gen n
    let m ← chooseMsg n keys.1
    let ct ← encrypt n keys.1 m
    return decrypt keys.2 ct != m

/-- Concrete multi-bit adaptive decryption-error game for `keyGen gen`: choose
`bits ← chooseWord n pk`, encrypt via `encryptWord`, and succeed iff `decryptWord sk ct ≠ bits`. -/
@[expose] noncomputable def cksWordDecryptErrorGame (gen : ℕ → ProbComp ModulusDesc)
    (chooseWord : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) : Game :=
  ProbComp.eval do
    let keys ← keyGen gen n
    let bits ← chooseWord n keys.1
    let ct ← encryptWord n keys.1 bits
    return decide (decryptWord keys.2 ct ≠ bits)

/-- Concrete single-bit decryption-error bound (`9 / 2 ^ n`) for `keyGen gen` whenever `gen n`
outputs `n`-bit moduli, holding uniformly over any resource predicate `Within`. -/
theorem succWithin_cksDecryptErrorGame {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → List Bool → ProbComp Bool) → Prop) :
    Game.SuccWithin (cksDecryptErrorGame gen) Within (fun n _ => (9 : ℝ≥0) / 2 ^ n) := by
  intro n _ chooseMsg _
  have hbind :
      ((ProbComp.eval (keyGen gen n)).bind fun keys =>
        (ProbComp.eval (chooseMsg n keys.1)).bind fun m =>
          (ProbComp.eval (encrypt n keys.1 m)).bind fun ct =>
            PMF.pure (decrypt keys.2 ct != m)).toOuterMeasure {true} ≤
        ((9 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [PMF.toOuterMeasure_apply_singleton]
    refine Probability.PMF.bind_apply_le_on_support _ fun keys hkeys =>
      Probability.PMF.bind_apply_le_on_support _ fun m _ => ?_
    have hpre : (fun ct => decrypt keys.2 ct != m) ⁻¹' {true} = {ct | decrypt keys.2 ct ≠ m} := by
      ext ct
      simp [bne_iff_ne]
    rw [← PMF.toOuterMeasure_apply_singleton,
      show ((ProbComp.eval (encrypt n keys.1 m)).bind fun ct =>
          PMF.pure (decrypt keys.2 ct != m)) =
        (ProbComp.eval (encrypt n keys.1 m)).map
          (fun ct => decrypt keys.2 ct != m) from PMF.bind_pure_comp _ _,
      _root_.PMF.toOuterMeasure_map_apply, hpre]
    exact toOuterMeasure_decrypt_encrypt_keyGen_ne_le (hsize n) hkeys m
  ennreal_to_nnreal [cksDecryptErrorGame, Game.succProbability,
    ← PMF.toOuterMeasure_apply_singleton, ProbComp.eval_bind, ProbComp.eval_pure] using hbind

/-- Concrete multi-bit decryption-error bound (`maxLen n * (9 / 2 ^ n)`) for `keyGen gen` when
`gen n` outputs `n`-bit moduli and admissible `chooseWord` runs return words of length at most
`maxLen n`. -/
theorem succWithin_cksWordDecryptErrorGame {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {Resource : Type*} (maxLen : ℕ → ℕ)
    (Within : ℕ → Resource → (ℕ → List Bool → ProbComp (List Bool)) → Prop)
    (hlen : ∀ n r chooseWord, Within n r chooseWord →
      ∀ keys ∈ (ProbComp.eval (keyGen gen n)).support,
        ∀ bits ∈ (ProbComp.eval (chooseWord n keys.1)).support, bits.length ≤ maxLen n) :
    Game.SuccWithin (cksWordDecryptErrorGame gen) Within
      (fun n _ => (maxLen n : ℝ≥0) * ((9 : ℝ≥0) / 2 ^ n)) := by
  intro n r chooseWord hw
  have hbind :
      ((ProbComp.eval (keyGen gen n)).bind fun keys =>
        (ProbComp.eval (chooseWord n keys.1)).bind fun bits =>
          (ProbComp.eval (encryptWord n keys.1 bits)).bind fun ct =>
            PMF.pure (decide (decryptWord keys.2 ct ≠ bits))).toOuterMeasure {true} ≤
        (((maxLen n : ℝ≥0) * ((9 : ℝ≥0) / 2 ^ n) : ℝ≥0) : ℝ≥0∞) := by
    rw [PMF.toOuterMeasure_apply_singleton]
    refine Probability.PMF.bind_apply_le_on_support _ fun keys hkeys =>
      Probability.PMF.bind_apply_le_on_support _ fun bits hbits => ?_
    have hlenBits := hlen n r chooseWord hw keys hkeys bits hbits
    have hmul : (bits.length : ℝ≥0∞) * ((9 / 2 ^ n : ℝ≥0) : ℝ≥0∞) ≤
        (((maxLen n : ℝ≥0) * ((9 : ℝ≥0) / 2 ^ n) : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_mul, ENNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlenBits) (by positivity)
    have hword :=
      (toOuterMeasure_decryptWord_encryptWord_keyGen_ne_le (hsize n) hkeys bits).trans hmul
    have hpre : (fun ct => decide (decryptWord keys.2 ct ≠ bits)) ⁻¹' {true} =
        {ct | decryptWord keys.2 ct ≠ bits} := by
      ext ct
      simp
    rw [← PMF.toOuterMeasure_apply_singleton,
      show ((ProbComp.eval (encryptWord n keys.1 bits)).bind fun ct =>
          PMF.pure (decide (decryptWord keys.2 ct ≠ bits))) =
        (ProbComp.eval (encryptWord n keys.1 bits)).map
          (fun ct => decide (decryptWord keys.2 ct ≠ bits)) from PMF.bind_pure_comp _ _,
      _root_.PMF.toOuterMeasure_map_apply, hpre]
    exact hword
  ennreal_to_nnreal [cksWordDecryptErrorGame, Game.succProbability,
    ← PMF.toOuterMeasure_apply_singleton, ProbComp.eval_bind, ProbComp.eval_pure] using hbind

/-- **Concrete bounded-word QR reduction bound**: whenever `gen n` outputs `n`-bit Blum moduli and
`valid` caps challenge word pairs at `maxLen n` equal-length bits on supported keys, the bitwise
IND-CPA advantage of `adversary` is at most `dyadicSize (maxLen n)` times `2 * QR_adv + 15 / 2 ^ n`
for `qrDistinguisher (Encryption.bitwiseToSingle valid encrypt maxLen adversary)`. -/
theorem advantage_wordGameOn_le_qr {gen : ℕ → ProbComp ModulusDesc}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {maxLen : ℕ → ℕ} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hlen : ∀ keys ∈ (ProbComp.eval (keyGen gen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length = m₁.length ∧ m₀.length ≤ maxLen n)
    (adversary : Encryption.WordAdversary) :
    Encryption.advantage (Encryption.gameOn valid (keyGen gen) encryptWord adversary) n ≤
      (dyadicSize (maxLen n) : ℝ≥0) *
        (2 * Game.advantage
          (qrRealGame (fun k => ProbComp.eval (gen k))
            (qrDistinguisher (Encryption.bitwiseToSingle valid encrypt maxLen adversary)) n)
          (qrIdealGame (fun k => ProbComp.eval (gen k))
            (qrDistinguisher (Encryption.bitwiseToSingle valid encrypt maxLen adversary)) n) +
          15 / 2 ^ n) := by
  change Encryption.advantage
      (Encryption.gameOn valid (keyGen gen) (Encryption.bitwiseEncrypt encrypt) adversary) n ≤ _
  rw [Encryption.advantage_bitwiseEncrypt_eq valid (keyGen gen) encrypt maxLen adversary n hlen]
  exact mul_le_mul_of_nonneg_left
    (advantage_game_le_qr hblum hsize (Encryption.bitwiseToSingle valid encrypt maxLen adversary))
    (by positivity)

/-! ### Finite-control concrete QR-to-IND-CPA transfers and runtime certificates -/

/-- Finite-control `ControlProfile` predicate on QR distinguishers over `encQRInput`. -/
abbrev WithinCocksQRControl (n : ℕ) (B : ControlProfile)
    (distinguisher : ℕ → ℕ × ℕ → ProbComp Bool) : Prop :=
  WithinControlProfile encQRInput encBool n B fun x => distinguisher x.1 x.2

/-- Fixed finite-control wrapper overheads for `qrDistinguisher`, separating the outer
`ProbComp.uniform Bool` branch coin flip from the internal two-stage `Adversary` wrapper. -/
structure CksQRWrapperOverhead where
  /-- Additional work tapes used by the two-stage wrapper. -/
  kStage : ℕ
  /-- Additional control states used by the two-stage wrapper. -/
  sStage : ℕ
  /-- Polynomial glue coefficient for the two-stage wrapper. -/
  cStage : ℕ
  /-- Polynomial glue degree for the two-stage wrapper. -/
  dStage : ℕ
  /-- Additional work tapes used by the leading `usePos` coin sampler. -/
  kSample : ℕ
  /-- Additional control states used by the leading `usePos` coin sampler. -/
  sSample : ℕ
  /-- Polynomial glue coefficient for the leading `usePos` coin sampler. -/
  cSample : ℕ
  /-- Polynomial glue degree for the leading `usePos` coin sampler. -/
  dSample : ℕ

/-- Combined `ControlProfile` achieved by `qrDistinguisher adversary` on input stage profile `B`. -/
@[expose] def CksQRWrapperOverhead.controlProfile (ov : CksQRWrapperOverhead)
    (B : StageControlProfile) : ControlProfile :=
  samplePrepareControlProfile ov.kSample ov.sSample ov.cSample ov.dSample
    (twoStageWrapperControlProfile ov.kStage ov.sStage ov.cStage ov.dStage B)

/-- Polynomial closure of `ov.controlProfile B` whenever `B.choose.profile` and `B.guess.profile`
are polynomially bounded. -/
theorem CksQRWrapperOverhead.polynomiallyBounded_profile (ov : CksQRWrapperOverhead)
    {B : StageControlProfile} (hc : PolynomiallyBounded B.choose.profile)
    (hg : PolynomiallyBounded B.guess.profile) :
    PolynomiallyBounded (ov.controlProfile B).profile :=
  polynomiallyBounded_samplePrepareSteps
    (polynomiallyBounded_twoStageWrapperSteps hc hg)

section ConcreteTiming

private def cksPrepChoose : (ℕ × ℕ × ℕ) × Bool → ℕ × List Bool
  | ⟨⟨n, N, y⟩, usePos⟩ => (n, publicKey N (if usePos then y else (N - y % N) % N))

private noncomputable def cksGlue :
    ((ℕ × ℕ × ℕ) × Bool) × ChoiceOut Bool → ProbComp (Bool × List Bool)
  | ⟨⟨⟨n, N, y⟩, usePos⟩, choice⟩ => do
    let bit ← ProbComp.uniform Bool
    let m := if bit then choice.msg₁ else choice.msg₀
    let negY := (N - y % N) % N
    let t₁ ← sampleJacobiSign m n N
    let t₂ ← sampleJacobiSign false n N
    let cY := encryptBitNat N y (unitOrOne N t₁)
    let cNegY := encryptBitNat N negY (unitOrOne N t₂)
    return (bit, encProd encNat encNat (if usePos then (cY, cNegY) else (cNegY, cY)))

private def cksPrepGuess :
    (((ℕ × ℕ × ℕ) × Bool) × ChoiceOut Bool) × (Bool × List Bool) → ℕ × List Bool × List Bool
  | ⟨⟨⟨⟨n, _, _⟩, _⟩, choice⟩, ⟨_, ct⟩⟩ => (n, choice.state, ct)

end ConcreteTiming

private def cksPostXor :
    ((((ℕ × ℕ × ℕ) × Bool) × ChoiceOut Bool) × (Bool × List Bool)) × Bool → Bool
  | ⟨⟨_, ⟨bit, _⟩⟩, guess⟩ => guess ^^ bit

private noncomputable def qrDistinguisherSigned (adversary : Encryption.Adversary) :
    (ℕ × ℕ × ℕ) × Bool → ProbComp Bool
  | ⟨⟨n, N, y⟩, usePos⟩ => do
    let negY := (N - y % N) % N
    let a := if usePos then y else negY
    let choice ← adversary.choose n (publicKey N a)
    let bit ← ProbComp.uniform Bool
    let m := if bit then choice.msg₁ else choice.msg₀
    let negY' := (N - y % N) % N
    let t₁ ← sampleJacobiSign m n N
    let t₂ ← sampleJacobiSign false n N
    let cY := encryptBitNat N y (unitOrOne N t₁)
    let cNegY := encryptBitNat N negY' (unitOrOne N t₂)
    let ct := encProd encNat encNat (if usePos then (cY, cNegY) else (cNegY, cY))
    let guess ← adversary.guess n choice.state ct
    return guess ^^ bit

attribute [local fun_prop] computableInPolyTime_encryptBitNat
  computableInPolyTime_unitOrOne isPPTOn_sampleJacobiSign

private theorem cksGlue_isPPT :
    IsPPTOn (encProd (encProd encQRInput encBool) (encChoiceOut encBool)) (encProd encBool encBits)
      cksGlue := by
  realize_ppt [cksGlue]

/-- Explicit finite-control overhead certificate for `qrDistinguisher adversary`: fixed wrapper
overheads `ov : CksQRWrapperOverhead` independent of `adversary` and `n` lift any
`WithinStageControl` adversary to `WithinCocksQRControl`. -/
theorem exists_withinControlProfile_qrDistinguisher :
    ∃ ov : CksQRWrapperOverhead,
      ∀ (n : ℕ) (adversary : Encryption.Adversary) (B : StageControlProfile),
        WithinStageControl encBool n B adversary →
        WithinCocksQRControl n (ov.controlProfile B) (qrDistinguisher adversary) := by
  obtain ⟨k₁, s₁, c₁, d₁, -, -, hwrap⟩ := exists_twoStageWrapper_controlTime
    (encX := encProd encQRInput encBool) (encΓ := encProd encBool encBits) (encOut := encBool)
    (encMsg := encBool) (prepChoose := cksPrepChoose) (glue := cksGlue)
    (prepGuess := cksPrepGuess) (post := cksPostXor)
    (by realize_ppt [cksPrepChoose, publicKey]) cksGlue_isPPT
    (by realize_ppt [cksPrepGuess]) (by realize_ppt [cksPostXor])
  obtain ⟨k₂, s₂, c₂, d₂, -, -, hsamp⟩ := exists_withinControlProfile_samplePrepare
    (input := encQRInput) (middle := encBool) (target := encProd encQRInput encBool)
    (output := encBool) (samp := fun _ => ProbComp.uniform Bool) (prep := id)
    (by realize_ppt) (ComputableInPolyTime.of_eq fun _ => rfl)
  refine ⟨⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂⟩, fun n adversary B hB => ?_⟩
  have h1 := hsamp n (twoStageWrapperControlProfile k₁ s₁ c₁ d₁ B)
    (qrDistinguisherSigned adversary) ((hwrap n adversary B hB).congr fun x => by
      rcases x with ⟨⟨k, N, y⟩, usePos⟩
      simp only [qrDistinguisherSigned, cksPrepChoose, cksGlue, cksPrepGuess, cksPostXor,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind])
  exact h1.congr fun x => by
    rcases x with ⟨k, N, y⟩
    rw [eval_qrDistinguisher]
    simp only [qrDistinguisherSigned, id_eq, ProbComp.eval_bind]

/-- Explicit polynomial `ComputesInTimeOn` runtime certificate for `qrDistinguisher adversary`. -/
theorem exists_computesInTimeOn_qrDistinguisher {adversary : Encryption.Adversary}
    (hA : adversary.IsPPT) :
    ∃ c d : ℕ, ComputesInTimeOn encQRInput encBool
      (fun x => c * ((encQRInput x).length + 1) ^ d)
      (fun x => qrDistinguisher adversary x.1 x.2) := by
  obtain ⟨T, hT, hc⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp (isPPTOn_qrDistinguisher hA)
  obtain ⟨c, d, hle⟩ := hT.exists_le
  exact ⟨c, d, hc.mono fun x => hle _⟩

/-- **Finite-control concrete IND-CPA transfer for Cocks encryption**: transfers any concrete
`WithinCocksQRControl` QR bound `hQR` to a concrete `WithinStageControl` IND-CPA bound with
factor-`2` QR loss and `15 / 2 ^ n` statistical slack. -/
theorem indcpaControlWithin_cocksPKE {gen : ℕ → ProbComp ModulusDesc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinCocksQRControl ε) :
    ∃ ov : CksQRWrapperOverhead, Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (Encryption.game (keyGen gen) encrypt adversary false n))
      (fun adversary n => ProbComp.eval (Encryption.game (keyGen gen) encrypt adversary true n))
      (WithinStageControl encBool)
      fun n B => 2 * ε n (ov.controlProfile B) + 15 / 2 ^ n := by
  obtain ⟨ov, htime⟩ := exists_withinControlProfile_qrDistinguisher
  refine ⟨ov, fun n B adversary hA => (advantage_game_le_qr (hblum n) (hsize n) adversary).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hQR n _ _ (htime n adversary B hA)) zero_le)
    le_rfl

/-- Recover asymptotic `Encryption.INDCPA (keyGen gen) encrypt` directly from concrete
`WithinCocksQRControl` bounds that are negligible along every polynomially bounded profile. -/
theorem indcpa_cocksPKE_of_controlWithin {gen : ℕ → ProbComp ModulusDesc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinCocksQRControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    Encryption.INDCPA (keyGen gen) encrypt := by
  obtain ⟨ov, hconc⟩ := indcpaControlWithin_cocksPKE hblum hsize hQR
  intro adversary hA
  obtain ⟨B, hc, hg, hw⟩ := hA.exists_withinStageControl
  have hqrNeg := hneg (ov.controlProfile B) (ov.polynomiallyBounded_profile hc hg)
  negligible using fun n => hconc n B adversary (hw n)

/-- Recover asymptotic `Encryption.WordINDCPA (keyGen gen) encryptWord` directly from concrete
`WithinCocksQRControl` bounds when supported prime bit lengths are bounded by `sizeBound`. -/
theorem wordINDCPA_cocksPKE_of_controlWithin {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinCocksQRControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    Encryption.WordINDCPA (keyGen gen) encryptWord := by
  have hQRHard : QuadraticResiduosityHard fun n => ProbComp.eval (gen n) := by
    intro D hD
    obtain ⟨B, hBpoly, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
    exact negligible_of_le (hneg B hBpoly) fun n => hQR n B D (hw n)
  exact wordINDCPA_cocksPKE hbound hblum hsize hupper hQRHard

/-! ### Factoring and fixed-modulus breaks for single-bit and multi-bit Cocks encryption -/

/-- A `0`-query single-bit chosen-plaintext adversary parameterized by a prime-factor extractor
`factorN : ℕ → ℕ × ℕ`: submits `(false, true)`, saves `pk`, and decrypts `ct` with
`extractKey (encProd encNat encNat (factorN N)) a`. -/
@[expose] def factoringAdversary (factorN : ℕ → ℕ × ℕ) : Encryption.Adversary where
  choose _ pk := pure { msg₀ := false, msg₁ := true, state := pk }
  guess _ pk ct :=
    let N := ofBits (undelimit pk)
    let a := ofBits (dropDelimited pk)
    pure (decrypt (extractKey (encProd encNat encNat (factorN N)) a) ct)

/-- Fixed-modulus specialization of `factoringAdversary` against `d : ModulusDesc`. -/
abbrev fixedModulusAdversary (d : ModulusDesc) : Encryption.Adversary :=
  factoringAdversary fun _ => (d.p, d.q)

/-- `factoringAdversary factorN` is uniform strict PPT whenever `factorN` is computable in
polynomial time. -/
theorem isPPT_factoringAdversary {factorN : ℕ → ℕ × ℕ}
    (hfac : ComputableInPolyTime factorN encNat (encProd encNat encNat)) :
    (factoringAdversary factorN).IsPPT where
  choose := by realize_ppt [factoringAdversary]
  guess := by
    have _ := computableInPolyTime_extractKey
    have _ := computableInPolyTime_decrypt
    realize_ppt [factoringAdversary]

/-- `fixedModulusAdversary d` is always uniform strict PPT. -/
theorem isPPT_fixedModulusAdversary (d : ModulusDesc) :
    (fixedModulusAdversary d).IsPPT :=
  isPPT_factoringAdversary (ComputableInPolyTime.const (d.p, d.q))

private theorem decrypt_extractKey_encrypt_keyGen_ne_le {gen : ℕ → ProbComp ModulusDesc}
    {factorN : ℕ → ℕ × ℕ} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hfac : ∀ d ∈ (ProbComp.eval (gen n)).support, factorN (d.p * d.q) = (d.p, d.q))
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support)
    (bit : Bool) :
    ((ProbComp.eval (encrypt n keys.1 bit)).bind fun ct =>
        let N := ofBits (undelimit keys.1)
        let a := ofBits (dropDelimited keys.1)
        PMF.pure (decrypt (extractKey (encProd encNat encNat (factorN N)) a) ct)).toOuterMeasure
        {b | b ≠ bit} ≤ ((9 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨d, hd, usePos, rUnit, aUnit, haEq, -, rfl⟩ := exists_keyGen_support hkeys
  have haMem : aUnit ∈ jacobiPosSet d.p d.q := by
    have hsq : rUnit ^ 2 ∈ quadResidueSet d.p d.q :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rUnit, pow_two rUnit⟩⟩
    rw [haEq]
    cases usePos
    · have hnr := neg_mem_positiveNonresidues_of_mem_quadResidueSet d.p d.q (hblum d hd) hsq
      exact (jacobiPosSet_eq_disjoint_union d.p d.q).1 ▸ Finset.mem_union_right _ hnr
    · exact (jacobiPosSet_eq_disjoint_union d.p d.q).1 ▸ Finset.mem_union_left _ hsq
  have hN : ofBits (undelimit (publicKey (d.p * d.q) aUnit.val.val)) = d.p * d.q := by
    simp only [publicKey, undelimit_encProd, ofBits_encNat]
  have ha : ofBits (dropDelimited (publicKey (d.p * d.q) aUnit.val.val)) = aUnit.val.val := by
    simp only [publicKey, dropDelimited_encProd, ofBits_encNat]
  dsimp only
  rw [hN, hfac d hd, ha]
  have hpre :
      (fun ct => decrypt (extractKey (encProd encNat encNat (d.p, d.q)) aUnit.val.val) ct) ⁻¹'
        {b | b ≠ bit} =
      {ct | decrypt (extractKey (encProd encNat encNat (d.p, d.q)) aUnit.val.val) ct ≠ bit} := by
    ext ct
    simp
  have hmap := PMF.bind_pure_comp
    (fun ct => decrypt (extractKey (encProd encNat encNat (d.p, d.q)) aUnit.val.val) ct)
    (ProbComp.eval (encrypt n (publicKey (d.p * d.q) aUnit.val.val) bit))
  change ((ProbComp.eval (encrypt n (publicKey (d.p * d.q) aUnit.val.val) bit)).bind
      (PMF.pure ∘ fun ct =>
        decrypt (extractKey (encProd encNat encNat (d.p, d.q)) aUnit.val.val) ct)).toOuterMeasure
      {b | b ≠ bit} ≤ _
  rw [hmap, _root_.PMF.toOuterMeasure_map_apply, hpre]
  exact toOuterMeasure_decrypt_extractKey_encrypt_ne_le d (hblum d hd) n (hsize d hd) haMem bit

/-- Concrete single-bit advantage lower bound (`1 - 18 / 2 ^ n`) for `factoringAdversary factorN`
against `keyGen gen` whenever `gen n` outputs `n`-bit Blum moduli inverted by `factorN`. -/
theorem advantage_factoringAdversary_ge {gen : ℕ → ProbComp ModulusDesc}
    {factorN : ℕ → ℕ × ℕ} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hfac : ∀ d ∈ (ProbComp.eval (gen n)).support, factorN (d.p * d.q) = (d.p, d.q)) :
    (1 : ℝ≥0) - (18 : ℝ≥0) / 2 ^ n ≤
      Encryption.advantage
        (Encryption.game (keyGen gen) encrypt (factoringAdversary factorN)) n := by
  let g (b : Bool) :=
    ProbComp.eval (Encryption.game (keyGen gen) encrypt (factoringAdversary factorN) b n)
  let adv :=
    Encryption.advantage (Encryption.game (keyGen gen) encrypt (factoringAdversary factorN)) n
  have herr (bit : Bool) : (g bit) (!bit) ≤ ((9 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    simp only [g, Encryption.game, Encryption.gameOn, factoringAdversary, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, ↓reduceIte]
    have hcases : (if bit = true then true else false) = bit := by cases bit <;> rfl
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton]
    refine Probability.PMF.bind_apply_le_on_support _ fun keys hkeys => ?_
    rw [← PMF.toOuterMeasure_apply_singleton,
      show ({!bit} : Set Bool) = {b | b ≠ bit} from by ext b; cases b <;> cases bit <;> simp,
      hcases]
    exact decrypt_extractKey_encrypt_keyGen_ne_le hblum hsize hfac hkeys bit
  have hp0 : Game.succProbability (g false) ≤ (9 : ℝ≥0) / 2 ^ n := by
    ennreal_to_nnreal [Game.succProbability] using herr false
  have hp1f : ((g true) false).toNNReal ≤ (9 : ℝ≥0) / 2 ^ n := by
    ennreal_to_nnreal using herr true
  have hsum : Game.succProbability (g true) + ((g true) false).toNNReal = 1 := by
    have htot := (g true).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at htot
    have hcoe := congrArg ENNReal.toNNReal htot
    rwa [ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      ENNReal.toNNReal_one] at hcoe
  have hgap : Game.succProbability (g true) ≤ Game.succProbability (g false) + adv := by
    rw [← NNReal.coe_le_coe, NNReal.coe_add]
    change _ ≤ _ + (Encryption.advantage
      (Encryption.game (keyGen gen) encrypt (factoringAdversary factorN)) n : ℝ)
    rw [Encryption.advantage, Game.coe_advantage]
    linarith [le_abs_self ((Game.succProbability (g true) : ℝ) - Game.succProbability (g false)),
      abs_sub_comm (Game.succProbability (g false) : ℝ) (Game.succProbability (g true) : ℝ)]
  refine tsub_le_iff_right.mpr ?_
  calc (1 : ℝ≥0)
      = Game.succProbability (g true) + ((g true) false).toNNReal := hsum.symm
    _ ≤ (Game.succProbability (g false) + adv) + (9 : ℝ≥0) / 2 ^ n := add_le_add hgap hp1f
    _ ≤ ((9 : ℝ≥0) / 2 ^ n + adv) + (9 : ℝ≥0) / 2 ^ n :=
        add_le_add (add_le_add hp0 le_rfl) le_rfl
    _ = adv + (18 : ℝ≥0) / 2 ^ n := by ring

/-- Any concrete resource predicate `Within` admitting `factoringAdversary factorN` at `(n, r)`
cannot satisfy single-bit `Game.IndistinguishableWithin` below `1 - 18 / 2 ^ n`. -/
theorem not_indcpaWithin_of_factoringOracle {gen : ℕ → ProbComp ModulusDesc}
    {factorN : ℕ → ℕ × ℕ} {Resource : Type*}
    {Within : ℕ → Resource → Encryption.Adversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hW : Within n r (factoringAdversary factorN))
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hfac : ∀ d ∈ (ProbComp.eval (gen n)).support, factorN (d.p * d.q) = (d.p, d.q))
    (hε : ε n r < 1 - (18 : ℝ≥0) / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (Encryption.game (keyGen gen) encrypt A false k))
      (fun A k => ProbComp.eval (Encryption.game (keyGen gen) encrypt A true k))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r (factoringAdversary factorN) hW
    (hε.trans_le (advantage_factoringAdversary_ge hblum hsize hfac))

/-- Any concrete resource predicate `Within` on `Encryption.WordAdversary` admitting
`Encryption.singleToWordAdversary (factoringAdversary factorN)` at `(n, r)` cannot satisfy
bounded-word `Game.IndistinguishableWithin` below `1 - 18 / 2 ^ n` when `valid` accepts
`1`-bit challenge pairs. -/
theorem not_wordIndcpaWithin_of_factoringOracle {gen : ℕ → ProbComp ModulusDesc}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {factorN : ℕ → ℕ × ℕ}
    {Resource : Type*} {Within : ℕ → Resource → Encryption.WordAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hW : Within n r (Encryption.singleToWordAdversary (factoringAdversary factorN)))
    (h1 : ∀ keys ∈ (ProbComp.eval (keyGen gen n)).support, ∀ b₀ b₁ : Bool,
      valid n keys.1 [b₀] [b₁] = true)
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hfac : ∀ d ∈ (ProbComp.eval (gen n)).support, factorN (d.p * d.q) = (d.p, d.q))
    (hε : ε n r < 1 - (18 : ℝ≥0) / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (Encryption.gameOn valid (keyGen gen) encryptWord A false k))
      (fun A k => ProbComp.eval (Encryption.gameOn valid (keyGen gen) encryptWord A true k))
      Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n r
    (Encryption.singleToWordAdversary (factoringAdversary factorN)) hW ?_
  have heq (bit : Bool) :
      ProbComp.eval (Encryption.gameOn valid (keyGen gen) encryptWord
        (Encryption.singleToWordAdversary (factoringAdversary factorN)) bit n) =
      ProbComp.eval (Encryption.game (keyGen gen) encrypt (factoringAdversary factorN) bit n) :=
    Encryption.eval_gameOn_singleToWordAdversary valid (keyGen gen) encrypt
      (factoringAdversary factorN) bit n h1
  refine hε.trans_le ?_
  simpa only [Game.advantage, heq] using advantage_factoringAdversary_ge hblum hsize hfac

/-- Quantitative QR advantage lower bound (`(1 - 33 / 2 ^ n) / 2`) forced on
`qrDistinguisher (factoringAdversary factorN)` via `advantage_game_le_qr`. -/
theorem qr_advantage_ge_of_factoringOracle {gen : ℕ → ProbComp ModulusDesc}
    {factorN : ℕ → ℕ × ℕ} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hfac : ∀ d ∈ (ProbComp.eval (gen n)).support, factorN (d.p * d.q) = (d.p, d.q)) :
    ((1 : ℝ≥0) - (33 : ℝ≥0) / 2 ^ n) / 2 ≤
      Game.advantage
        (qrRealGame (fun k => ProbComp.eval (gen k))
          (qrDistinguisher (factoringAdversary factorN)) n)
        (qrIdealGame (fun k => ProbComp.eval (gen k))
          (qrDistinguisher (factoringAdversary factorN)) n) := by
  have h1 := advantage_factoringAdversary_ge hblum hsize hfac
  have h2 := advantage_game_le_qr hblum hsize (factoringAdversary factorN)
  have hle : (1 : ℝ≥0) ≤
      2 * Game.advantage
        (qrRealGame (fun k => ProbComp.eval (gen k))
          (qrDistinguisher (factoringAdversary factorN)) n)
        (qrIdealGame (fun k => ProbComp.eval (gen k))
          (qrDistinguisher (factoringAdversary factorN)) n) +
        (33 : ℝ≥0) / 2 ^ n := by
    calc (1 : ℝ≥0)
        ≤ Encryption.advantage
            (Encryption.game (keyGen gen) encrypt (factoringAdversary factorN)) n +
            (18 : ℝ≥0) / 2 ^ n := tsub_le_iff_right.mp h1
      _ ≤ (2 * Game.advantage
            (qrRealGame (fun k => ProbComp.eval (gen k))
              (qrDistinguisher (factoringAdversary factorN)) n)
            (qrIdealGame (fun k => ProbComp.eval (gen k))
              (qrDistinguisher (factoringAdversary factorN)) n) +
            15 / 2 ^ n) + (18 : ℝ≥0) / 2 ^ n := add_le_add h2 le_rfl
      _ = _ := by ring
  rw [div_le_iff₀ (by norm_num), tsub_le_iff_right]
  simpa only [mul_comm _ (2 : ℝ≥0)] using hle

/-- Any polynomial-time factoring oracle on `(gen n).support` refutes `Encryption.INDCPA` for
`(keyGen gen, encrypt)`. -/
theorem not_indcpa_of_factoringOracle {gen : ℕ → ProbComp ModulusDesc}
    {factorN : ℕ → ℕ × ℕ}
    (hfacPoly : ComputableInPolyTime factorN encNat (encProd encNat encNat))
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hfac : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, factorN (d.p * d.q) = (d.p, d.q)) :
    ¬ Encryption.INDCPA (keyGen gen) encrypt := by
  intro hIND
  have hneg := hIND (factoringAdversary factorN) (isPPT_factoringAdversary hfacPoly)
  have h18 : Negligible fun n : ℕ => (18 : ℝ≥0) / 2 ^ n := negligible_const_div_two_pow 18
  refine not_negligible_const (c := 1) one_ne_zero ?_
  refine negligible_of_le (hneg.add h18) fun n => ?_
  exact tsub_le_iff_right.mp (advantage_factoringAdversary_ge (hblum n) (hsize n) (hfac n))

/-- Any polynomial-time factoring oracle on `(gen n).support` refutes `QuadraticResiduosityHard`
for `gen`. -/
theorem not_quadraticResiduosityHard_of_factoringOracle {gen : ℕ → ProbComp ModulusDesc}
    {factorN : ℕ → ℕ × ℕ}
    (hfacPoly : ComputableInPolyTime factorN encNat (encProd encNat encNat))
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hfac : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, factorN (d.p * d.q) = (d.p, d.q)) :
    ¬ QuadraticResiduosityHard fun n => ProbComp.eval (gen n) := by
  intro hQR
  exact not_indcpa_of_factoringOracle hfacPoly hblum hsize hfac
    (indcpa_cocksPKE hblum hsize hQR)

end Cslib.Crypto.CocksIBE
