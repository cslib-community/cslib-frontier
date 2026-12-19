/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.KEMDEM
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Protocols.KEM.MLKEM
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Hybrid KEM combiners: byte framing, typed IND-CCA, binding, and attacks

This module provides the typed core of hybrid KEM combiners (QSF / `draft-irtf-cfrg-hybrid-kems`
and X-Wing / `draft-connolly-cfrg-xwing-kem`, Section 5.1) for `Cslib.Crypto.KEM` and downstream
hybrid protocol integrations (tracking issue `#18078`):

* **Domain records and byte framing**: `HybridPublicKey`, `HybridSecretKey`, `HybridCiphertext`,
  `QSFInput`, `XWingInput`, `BindKCTClaim`, `MalBindKClaim`, `KeyRecoveryChallenge`; the exact
  6-byte X-Wing label `xWingLabel = [0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c]` (`\.//^\`); fixed-width
  X-Wing byte encoding `encodeXWingBytes` (134 bytes for standard 32-byte fields); and prefix-free
  4-byte `i2osp`-framed variable-length QSF byte encoding `encodeQSFBytes`, each proved injective.
* **Typed KEM security games**: single-challenge IND-CCA (`ccaDecapsOracle`, `ccaExperiment`,
  `ccaAdvantage`, with explicit challenge-ciphertext rejection and zero-query specialization
  `eval_ccaExperiment_sample` to `KEM.cpaExperiment`), CCA key-recovery
  (`ccaKeyRecoveryExperiment`, `ccaKeyRecoveryAdvantage`), and ciphertext-key binding
  (`bindKCTExperiment`, `malBindKExperiment`, `bindKCTAdvantage`, `malBindKAdvantage`).
* **Typed QSF / X-Wing / `MLKEMTransform` combiners**: `qsfHybridKEM`, `xWingHybridKEM`,
  `mlkemTransformKEM`, exact correctness (`qsfHybridKEM_correct`, `xWingHybridKEM_correct`,
  `qsfHybridKEM_kemdem_correct`, `mlkemTransformKEM_correct`, `xWingMLKEM_correct`), and
  deterministic, byte-level, and probabilistic `MAL-BIND-K` / `BIND-K-CT` collision reductions.
* **Checked negative attack witnesses**: dropping ciphertexts (`naiveHybridKEM`) against any
  malleable classical component (`addMalleableTag`) yields exact CCA key-recovery advantage `= 1`
  (`brokenCombiner_cca_attack_advantage_one`) and exact real-or-random IND-CCA advantage
  `1 - |K|⁻¹` (`brokenCombiner_indcca_advantage_eq`, `≥ 1 / 2` for `2 ≤ |K|`).

See `CslibFrontier.Crypto.Protocols.KEM.HybridCombiner` for the word-level `WordKEM` combiners,
certified `MAL-BIND-K` from `CollisionResistant`, and best-of-both-worlds uniform strict oracle-PPT
IND-CCA security theorems.

## References

* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 7.1.2.
* [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017], Section 2.2.
* [NIST, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*][NISTFIPS203], Section 6.
* C. Cremers, A. Dax, N. Medinger, *Keeping Up with the KEMs* (USENIX Security 2024);
  M. Barbosa, D. Connolly, J. D. Duarte, A. Kaiser, P. Schwabe, K. Varner, B. Westerbaan,
  `draft-connolly-cfrg-xwing-kem` (Section 5.1); D. Connolly, S. Fluhrer, M. Ounsworth,
  `draft-irtf-cfrg-hybrid-kems` (QSF combiner).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Probability
open scoped NNReal

/-! ### Section 1: Domain Records and Byte-Level QSF / X-Wing Framing -/

/-- A hybrid KEM public key pairing the post-quantum and classical public keys. -/
structure HybridPublicKey (PK₁ PK₂ : Type) where
  /-- Post-quantum component public key. -/
  pq : PK₁
  /-- Classical (traditional) component public key. -/
  trad : PK₂
  deriving DecidableEq, Repr

/-- A hybrid KEM secret key retaining both component secret keys and both public keys. -/
structure HybridSecretKey (SK₁ SK₂ PK₁ PK₂ : Type) where
  /-- Post-quantum component secret key. -/
  skPQ : SK₁
  /-- Classical component secret key. -/
  skTrad : SK₂
  /-- Post-quantum public key bound into the combiner. -/
  pkPQ : PK₁
  /-- Classical public key bound into the combiner. -/
  pkTrad : PK₂
  deriving DecidableEq, Repr

/-- A hybrid KEM ciphertext pairing the post-quantum and classical ciphertexts. -/
@[ext] structure HybridCiphertext (CT₁ CT₂ : Type) where
  /-- Post-quantum component ciphertext. -/
  pq : CT₁
  /-- Classical component ciphertext. -/
  trad : CT₂
  deriving DecidableEq, Repr

/-- Full input record to a generic QSF (`draft-irtf-cfrg-hybrid-kems`) hybrid KEM combiner. -/
structure QSFInput (SS₁ SS₂ CT₁ CT₂ PK₁ PK₂ L : Type) where
  /-- Post-quantum shared secret. -/
  ssPQ : SS₁
  /-- Classical shared secret. -/
  ssTrad : SS₂
  /-- Post-quantum ciphertext. -/
  ctPQ : CT₁
  /-- Classical ciphertext. -/
  ctTrad : CT₂
  /-- Post-quantum public key. -/
  pkPQ : PK₁
  /-- Classical public key. -/
  pkTrad : PK₂
  /-- Domain-separation label. -/
  label : L
  deriving DecidableEq, Repr

/-- Input record to the X-Wing combiner (`draft-connolly-cfrg-xwing-kem`, Section 5.1). -/
structure XWingInput (SS₁ SS₂ CT₂ PK₂ : Type) where
  /-- Post-quantum (ML-KEM) shared secret `ss_M`. -/
  ssPQ : SS₁
  /-- Classical (X25519) shared secret `ss_X`. -/
  ssTrad : SS₂
  /-- Classical (X25519) ciphertext `ct_X`. -/
  ctTrad : CT₂
  /-- Classical (X25519) public key `pk_X`. -/
  pkTrad : PK₂
  deriving DecidableEq, Repr

/-- Honest-key ciphertext-key binding claim (`BIND-K-CT`): two candidate ciphertexts. -/
structure BindKCTClaim (CT : Type) where
  /-- First ciphertext candidate. -/
  ct₁ : CT
  /-- Second ciphertext candidate. -/
  ct₂ : CT
  deriving DecidableEq, Repr

/-- Malicious-key ciphertext-key binding claim (`MAL-BIND-K`): two adversarial `(sk, ct)` pairs. -/
structure MalBindKClaim (SK CT : Type) where
  /-- First adversarial secret key. -/
  sk₁ : SK
  /-- First ciphertext candidate. -/
  ct₁ : CT
  /-- Second adversarial secret key. -/
  sk₂ : SK
  /-- Second ciphertext candidate. -/
  ct₂ : CT
  deriving DecidableEq, Repr

/-- Challenge input `(pk, ct)` to a KEM CCA key-recovery (`OW-CCA`) adversary. -/
structure KeyRecoveryChallenge (PK CT : Type) where
  /-- Public key of the KEM instance. -/
  pk : PK
  /-- Challenge ciphertext whose encapsulated key the adversary tries to recover. -/
  ct : CT
  deriving DecidableEq, Repr

/-- Exact 6-byte X-Wing domain-separation label `\.//^\` (`0x5c 0x2e 0x2f 0x2f 0x5e 0x5c`) from
`draft-connolly-cfrg-xwing-kem`, Section 5.1. -/
def xWingLabel : List Byte := [0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c]

/-- `xWingLabel` has exact length `6` bytes. -/
@[simp, scoped grind =] theorem length_xWingLabel : xWingLabel.length = 6 := rfl

/-- Big-endian bit serialization of `xWingLabel` (`48` bits). -/
def xWingLabelBits : List Bool := bytesToBitsBE xWingLabel

/-- `xWingLabelBits` has exact length `48` bits. -/
@[simp, scoped grind =] theorem length_xWingLabelBits : xWingLabelBits.length = 48 := by
  simp only [xWingLabelBits, length_bytesToBitsBE, length_xWingLabel]

/-- Fixed-width X-Wing combiner input encoding `ss_M ‖ ss_X ‖ ct_X ‖ pk_X ‖ XWingLabel`
(`draft-connolly-cfrg-xwing-kem`, Section 5.1). -/
def encodeXWingBytes (inp : XWingInput (List Byte) (List Byte) (List Byte) (List Byte)) :
    List Byte :=
  inp.ssPQ ++ inp.ssTrad ++ inp.ctTrad ++ inp.pkTrad ++ xWingLabel

/-- Length of `encodeXWingBytes` is the sum of the four field byte lengths plus `6`. -/
@[simp, scoped grind =] theorem length_encodeXWingBytes
    (inp : XWingInput (List Byte) (List Byte) (List Byte) (List Byte)) :
    (encodeXWingBytes inp).length =
      inp.ssPQ.length + inp.ssTrad.length + inp.ctTrad.length + inp.pkTrad.length + 6 := by
  simp only [encodeXWingBytes, List.length_append, length_xWingLabel]

/-- Standard X-Wing-768 combiner inputs (four 32-byte fields + 6-byte label) have length `134`. -/
theorem length_encodeXWingBytes_standard
    (inp : XWingInput (List Byte) (List Byte) (List Byte) (List Byte))
    (h1 : inp.ssPQ.length = 32) (h2 : inp.ssTrad.length = 32)
    (h3 : inp.ctTrad.length = 32) (h4 : inp.pkTrad.length = 32) :
    (encodeXWingBytes inp).length = 134 := by
  simp only [length_encodeXWingBytes, h1, h2, h3, h4]

/-- `encodeXWingBytes` is injective on inputs with fixed component byte lengths. -/
theorem encodeXWingBytes_injective
    {inp₁ inp₂ : XWingInput (List Byte) (List Byte) (List Byte) (List Byte)}
    (h1 : inp₁.ssPQ.length = inp₂.ssPQ.length) (h2 : inp₁.ssTrad.length = inp₂.ssTrad.length)
    (h3 : inp₁.ctTrad.length = inp₂.ctTrad.length) (h4 : inp₁.pkTrad.length = inp₂.pkTrad.length)
    (heq : encodeXWingBytes inp₁ = encodeXWingBytes inp₂) : inp₁ = inp₂ := by
  cases inp₁ with
  | mk s1 t1 c1 p1 =>
    cases inp₂ with
    | mk s2 t2 c2 p2 =>
      dsimp only at h1 h2 h3 h4
      simp only [encodeXWingBytes, List.append_cancel_right_eq] at heq
      have hl12 : (s1 ++ t1).length = (s2 ++ t2).length := by
        simp only [List.length_append, h1, h2]
      have hl123 : (s1 ++ t1 ++ c1).length = (s2 ++ t2 ++ c2).length := by
        simp only [List.length_append, h1, h2, h3]
      obtain ⟨h123, hpk⟩ := List.append_inj heq hl123
      obtain ⟨h12, hct⟩ := List.append_inj h123 hl12
      obtain ⟨hss1, hss2⟩ := List.append_inj h12 h1
      subst hss1 hss2 hct hpk
      rfl

private theorem i2osp4_append_injective {xs ys fx fy rest₁ rest₂ : List Byte}
    (hx : (i2osp 4 xs.length).map (· ++ xs) = some fx)
    (hy : (i2osp 4 ys.length).map (· ++ ys) = some fy)
    (heq : fx ++ rest₁ = fy ++ rest₂) : xs = ys ∧ rest₁ = rest₂ := by
  obtain ⟨lx, hlx, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨ly, hly, rfl⟩ := Option.map_eq_some_iff.mp hy
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨hl, htail⟩ := List.append_inj heq ((i2osp_length hlx).trans (i2osp_length hly).symm)
  exact List.append_inj htail (i2osp_injective hlx (hl ▸ hly))

/-- Variable-length prefix-free QSF byte framing (`draft-irtf-cfrg-hybrid-kems`) using 4-byte
`i2osp` length prefixes on the six leading fields followed by the domain-separation label. -/
def encodeQSFBytes
    (inp : QSFInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)
      (List Byte)) : Option (List Byte) :=
  ((i2osp 4 inp.ssPQ.length).map (· ++ inp.ssPQ)).bind fun f1 =>
  ((i2osp 4 inp.ssTrad.length).map (· ++ inp.ssTrad)).bind fun f2 =>
  ((i2osp 4 inp.ctPQ.length).map (· ++ inp.ctPQ)).bind fun f3 =>
  ((i2osp 4 inp.ctTrad.length).map (· ++ inp.ctTrad)).bind fun f4 =>
  ((i2osp 4 inp.pkPQ.length).map (· ++ inp.pkPQ)).bind fun f5 =>
  ((i2osp 4 inp.pkTrad.length).map (· ++ inp.pkTrad)).map fun f6 =>
    f1 ++ f2 ++ f3 ++ f4 ++ f5 ++ f6 ++ inp.label

/-- `encodeQSFBytes` is unconditionally injective on variable-length byte inputs below `2^32` bytes.
-/
theorem encodeQSFBytes_injective
    {inp₁ inp₂ : QSFInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)
      (List Byte)} {out : List Byte}
    (h₁ : encodeQSFBytes inp₁ = some out) (h₂ : encodeQSFBytes inp₂ = some out) : inp₁ = inp₂ := by
  cases inp₁ with
  | mk s1 t1 c1 d1 p1 q1 l1 =>
    cases inp₂ with
    | mk s2 t2 c2 d2 p2 q2 l2 =>
      simp only [encodeQSFBytes, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨a1, ⟨la1, hla1, rfl⟩, a2, ⟨la2, hla2, rfl⟩, a3, ⟨la3, hla3, rfl⟩,
        a4, ⟨la4, hla4, rfl⟩, a5, ⟨la5, hla5, rfl⟩, a6, ⟨la6, hla6, rfl⟩, hEq1⟩ := h₁
      obtain ⟨b1, ⟨lb1, hlb1, rfl⟩, b2, ⟨lb2, hlb2, rfl⟩, b3, ⟨lb3, hlb3, rfl⟩,
        b4, ⟨lb4, hlb4, rfl⟩, b5, ⟨lb5, hlb5, rfl⟩, b6, ⟨lb6, hlb6, rfl⟩, hEq2⟩ := h₂
      have hcat : (la1 ++ s1) ++ ((la2 ++ t1) ++ ((la3 ++ c1) ++
          ((la4 ++ d1) ++ ((la5 ++ p1) ++ ((la6 ++ q1) ++ l1))))) =
          (lb1 ++ s2) ++ ((lb2 ++ t2) ++ ((lb3 ++ c2) ++
          ((lb4 ++ d2) ++ ((lb5 ++ p2) ++ ((lb6 ++ q2) ++ l2))))) := by
        simpa only [List.append_assoc] using hEq1.trans hEq2.symm
      obtain ⟨rfl, hcat1⟩ := i2osp4_append_injective
        (Option.map_eq_some_iff.mpr ⟨la1, hla1, rfl⟩)
        (Option.map_eq_some_iff.mpr ⟨lb1, hlb1, rfl⟩) hcat
      obtain ⟨rfl, hcat2⟩ := i2osp4_append_injective
        (Option.map_eq_some_iff.mpr ⟨la2, hla2, rfl⟩)
        (Option.map_eq_some_iff.mpr ⟨lb2, hlb2, rfl⟩) hcat1
      obtain ⟨rfl, hcat3⟩ := i2osp4_append_injective
        (Option.map_eq_some_iff.mpr ⟨la3, hla3, rfl⟩)
        (Option.map_eq_some_iff.mpr ⟨lb3, hlb3, rfl⟩) hcat2
      obtain ⟨rfl, hcat4⟩ := i2osp4_append_injective
        (Option.map_eq_some_iff.mpr ⟨la4, hla4, rfl⟩)
        (Option.map_eq_some_iff.mpr ⟨lb4, hlb4, rfl⟩) hcat3
      obtain ⟨rfl, hcat5⟩ := i2osp4_append_injective
        (Option.map_eq_some_iff.mpr ⟨la5, hla5, rfl⟩)
        (Option.map_eq_some_iff.mpr ⟨lb5, hlb5, rfl⟩) hcat4
      obtain ⟨rfl, rfl⟩ := i2osp4_append_injective
        (Option.map_eq_some_iff.mpr ⟨la6, hla6, rfl⟩)
        (Option.map_eq_some_iff.mpr ⟨lb6, hlb6, rfl⟩) hcat5
      rfl

/-! ### Section 2: Typed `KEM` IND-CCA, Key-Recovery, and Binding (`BIND-K-CT` / `MAL-BIND-K`) -/

section TypedGames

variable {PK SK CT K : Type}

/-- Adaptive post-challenge IND-CCA adversary against a typed `KEM PK SK CT K`. -/
abbrev CCAAdversary (PK CT K : Type) : Type :=
  KEM.Challenge PK CT K → ProbOracleComp (fun _ : CT => Option K) Bool

/-- Punctured decapsulation oracle for the typed IND-CCA experiment: explicitly rejects `ctStar`
with `none` and answers all other ciphertexts with `E.decaps sk c`. -/
def ccaDecapsOracle [DecidableEq CT] (E : KEM PK SK CT K) (sk : SK) (ctStar : CT) (c : CT) :
    ProbComp (Option K) :=
  if c = ctStar then pure none else pure (E.decaps sk c)

/-- Querying the challenge ciphertext itself is explicitly rejected with `none`. -/
@[simp, scoped grind =] theorem ccaDecapsOracle_self [DecidableEq CT] (E : KEM PK SK CT K)
    (sk : SK) (ctStar : CT) : ccaDecapsOracle E sk ctStar ctStar = pure none := by
  simp only [ccaDecapsOracle, ↓reduceIte]

/-- Querying any ciphertext distinct from `ctStar` invokes `E.decaps sk`. -/
@[simp, scoped grind =] theorem ccaDecapsOracle_of_ne [DecidableEq CT] (E : KEM PK SK CT K)
    (sk : SK) {ctStar c : CT} (hne : c ≠ ctStar) :
    ccaDecapsOracle E sk ctStar c = pure (E.decaps sk c) := by
  simp only [ccaDecapsOracle, ite_eq_right hne]

/-- Canonical post-challenge single-challenge IND-CCA experiment for a typed `KEM PK SK CT K`
([CramerShoup2003], Section 7.1.2; no pre-challenge decapsulation phase, matching `CCAAdversary`):
`b = false` supplies the encapsulated key, `b = true` supplies an independent draw from `sampleKey`,
and decapsulation queries equal to `ctStar` are rejected with `none`. -/
def ccaExperiment [DecidableEq CT] (E : KEM PK SK CT K) (sampleKey : ProbComp K)
    (A : CCAAdversary PK CT K) (b : Bool) : Experiment := do
  let keys ← E.keyGen
  let encapsulated ← E.encaps keys.1
  let key ← if b then sampleKey else pure encapsulated.2
  (A ⟨keys.1, encapsulated.1, key⟩).run (ccaDecapsOracle E keys.2 encapsulated.1)

/-- The `ℝ≥0`-valued IND-CCA distinguishing advantage of `A` against `E`. -/
noncomputable abbrev ccaAdvantage [DecidableEq CT] (E : KEM PK SK CT K) (sampleKey : ProbComp K)
    (A : CCAAdversary PK CT K) : ℝ≥0 :=
  Experiment.advantage (ccaExperiment E sampleKey A false) (ccaExperiment E sampleKey A true)

/-- A zero-query IND-CCA adversary recovers the canonical `KEM.cpaExperiment`. -/
theorem eval_ccaExperiment_sample [DecidableEq CT] (E : KEM PK SK CT K) (sampleKey : ProbComp K)
    (D : KEM.Challenge PK CT K → ProbComp Bool) (b : Bool) :
    ProbComp.eval (ccaExperiment E sampleKey (fun ch => ProbOracleComp.sample (D ch)) b) =
      ProbComp.eval (E.cpaExperiment sampleKey D b) := by
  simp only [ccaExperiment, KEM.cpaExperiment, ProbOracleComp.run_sample]

/-- Adaptive CCA key-recovery (`OW-CCA`) adversary against a typed `KEM`. -/
abbrev CCAKeyRecoveryAdversary (PK CT K : Type) : Type :=
  KeyRecoveryChallenge PK CT → ProbOracleComp (fun _ : CT => Option K) K

/-- Single-challenge CCA key-recovery (`OW-CCA`) experiment for `E`. -/
def ccaKeyRecoveryExperiment [DecidableEq CT] [DecidableEq K] (E : KEM PK SK CT K)
    (A : CCAKeyRecoveryAdversary PK CT K) : Experiment := do
  let keys ← E.keyGen
  let encapsulated ← E.encaps keys.1
  let guess ← (A ⟨keys.1, encapsulated.1⟩).run (ccaDecapsOracle E keys.2 encapsulated.1)
  return decide (guess = encapsulated.2)

/-- The `ℝ≥0`-valued CCA key-recovery advantage (success probability) of `A` against `E`. -/
noncomputable abbrev ccaKeyRecoveryAdvantage [DecidableEq CT] [DecidableEq K] (E : KEM PK SK CT K)
    (A : CCAKeyRecoveryAdversary PK CT K) : ℝ≥0 :=
  Experiment.succProbability (ccaKeyRecoveryExperiment E A)

/-- Test whether `claim` breaks honest-key `BIND-K-CT` under secret key `sk`. -/
def isBindKCTCollision [DecidableEq CT] [DecidableEq K] (E : KEM PK SK CT K) (sk : SK)
    (claim : BindKCTClaim CT) : Bool :=
  decide (claim.ct₁ ≠ claim.ct₂) &&
    match E.decaps sk claim.ct₁, E.decaps sk claim.ct₂ with
    | some k₁, some k₂ => decide (k₁ = k₂)
    | _, _ => false

/-- Characterization of `isBindKCTCollision = true`. -/
@[simp, scoped grind =] theorem isBindKCTCollision_eq_true_iff [DecidableEq CT] [DecidableEq K]
    {E : KEM PK SK CT K} {sk : SK} {claim : BindKCTClaim CT} :
    isBindKCTCollision E sk claim = true ↔
      claim.ct₁ ≠ claim.ct₂ ∧ ∃ k, E.decaps sk claim.ct₁ = some k ∧ E.decaps sk claim.ct₂ = some k
    := by
  simp only [isBindKCTCollision, Bool.and_eq_true, decide_eq_true_eq]
  cases E.decaps sk claim.ct₁ <;> cases E.decaps sk claim.ct₂ <;> grind

/-- Test whether `claim` breaks malicious-key `MAL-BIND-K`. -/
def isMalBindKCollision [DecidableEq CT] [DecidableEq K] (E : KEM PK SK CT K)
    (claim : MalBindKClaim SK CT) : Bool :=
  decide (claim.ct₁ ≠ claim.ct₂) &&
    match E.decaps claim.sk₁ claim.ct₁, E.decaps claim.sk₂ claim.ct₂ with
    | some k₁, some k₂ => decide (k₁ = k₂)
    | _, _ => false

/-- Characterization of `isMalBindKCollision = true`. -/
@[simp, scoped grind =] theorem isMalBindKCollision_eq_true_iff [DecidableEq CT] [DecidableEq K]
    {E : KEM PK SK CT K} {claim : MalBindKClaim SK CT} :
    isMalBindKCollision E claim = true ↔
      claim.ct₁ ≠ claim.ct₂ ∧
        ∃ k, E.decaps claim.sk₁ claim.ct₁ = some k ∧ E.decaps claim.sk₂ claim.ct₂ = some k := by
  simp only [isMalBindKCollision, Bool.and_eq_true, decide_eq_true_eq]
  cases E.decaps claim.sk₁ claim.ct₁ <;> cases E.decaps claim.sk₂ claim.ct₂ <;> grind

/-- Honest-key `BIND-K-CT` experiment for `E`. -/
def bindKCTExperiment [DecidableEq CT] [DecidableEq K] (E : KEM PK SK CT K)
    (A : PK → ProbComp (BindKCTClaim CT)) : Experiment := do
  let keys ← E.keyGen
  let claim ← A keys.1
  return isBindKCTCollision E keys.2 claim

/-- Malicious-key `MAL-BIND-K` experiment for `E`. -/
def malBindKExperiment [DecidableEq CT] [DecidableEq K] (E : KEM PK SK CT K)
    (A : ProbComp (MalBindKClaim SK CT)) : Experiment := do
  let claim ← A
  return isMalBindKCollision E claim

/-- The `ℝ≥0`-valued `BIND-K-CT` advantage (success probability) of `A` against `E`. -/
noncomputable abbrev bindKCTAdvantage [DecidableEq CT] [DecidableEq K] (E : KEM PK SK CT K)
    (A : PK → ProbComp (BindKCTClaim CT)) : ℝ≥0 :=
  Experiment.succProbability (bindKCTExperiment E A)

/-- The `ℝ≥0`-valued `MAL-BIND-K` advantage (success probability) of `A` against `E`. -/
noncomputable abbrev malBindKAdvantage [DecidableEq CT] [DecidableEq K] (E : KEM PK SK CT K)
    (A : ProbComp (MalBindKClaim SK CT)) : ℝ≥0 :=
  Experiment.succProbability (malBindKExperiment E A)

end TypedGames

/-! ### Section 3: Typed QSF, X-Wing, `MLKEMTransform` Bridge, Correctness, and Binding -/

section TypedCombiners

variable {PK₁ SK₁ CT₁ K₁ PK₂ SK₂ CT₂ K₂ L K : Type}

/-- Generic QSF (`draft-irtf-cfrg-hybrid-kems`) hybrid KEM combining `kemPQ` and `kemTrad` through
`combine : QSFInput K₁ K₂ CT₁ CT₂ PK₁ PK₂ L → K` with label `label`. -/
def qsfHybridKEM (kemPQ : KEM PK₁ SK₁ CT₁ K₁) (kemTrad : KEM PK₂ SK₂ CT₂ K₂)
    (combine : QSFInput K₁ K₂ CT₁ CT₂ PK₁ PK₂ L → K) (label : L) :
    KEM (HybridPublicKey PK₁ PK₂) (HybridSecretKey SK₁ SK₂ PK₁ PK₂)
      (HybridCiphertext CT₁ CT₂) K where
  keyGen := do
    let pq ← kemPQ.keyGen
    let trad ← kemTrad.keyGen
    return (⟨pq.1, trad.1⟩, ⟨pq.2, trad.2, pq.1, trad.1⟩)
  encaps pk := do
    let encPQ ← kemPQ.encaps pk.pq
    let encTrad ← kemTrad.encaps pk.trad
    return (⟨encPQ.1, encTrad.1⟩,
      combine ⟨encPQ.2, encTrad.2, encPQ.1, encTrad.1, pk.pq, pk.trad, label⟩)
  decaps sk ct :=
    match kemPQ.decaps sk.skPQ ct.pq, kemTrad.decaps sk.skTrad ct.trad with
    | some ssPQ, some ssTrad =>
      some (combine ⟨ssPQ, ssTrad, ct.pq, ct.trad, sk.pkPQ, sk.pkTrad, label⟩)
    | _, _ => none

private theorem qsfHybridKEM_decaps_eq_some_iff {kemPQ : KEM PK₁ SK₁ CT₁ K₁}
    {kemTrad : KEM PK₂ SK₂ CT₂ K₂} {combine : QSFInput K₁ K₂ CT₁ CT₂ PK₁ PK₂ L → K} {label : L}
    {sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂} {ct : HybridCiphertext CT₁ CT₂} {k : K} :
    (qsfHybridKEM kemPQ kemTrad combine label).decaps sk ct = some k ↔
      ∃ ssPQ ssTrad, kemPQ.decaps sk.skPQ ct.pq = some ssPQ ∧
        kemTrad.decaps sk.skTrad ct.trad = some ssTrad ∧
        combine ⟨ssPQ, ssTrad, ct.pq, ct.trad, sk.pkPQ, sk.pkTrad, label⟩ = k := by
  simp only [qsfHybridKEM]
  cases kemPQ.decaps sk.skPQ ct.pq <;> cases kemTrad.decaps sk.skTrad ct.trad <;> grind

/-- X-Wing hybrid KEM combiner (`draft-connolly-cfrg-xwing-kem`, Section 5.1) as the specialization
of `qsfHybridKEM` dropping `ctPQ` and `pkPQ` with domain label `xWingLabel`. -/
def xWingHybridKEM (kemPQ : KEM PK₁ SK₁ CT₁ K₁) (kemTrad : KEM PK₂ SK₂ CT₂ K₂)
    (combine : XWingInput K₁ K₂ CT₂ PK₂ → K) :
    KEM (HybridPublicKey PK₁ PK₂) (HybridSecretKey SK₁ SK₂ PK₁ PK₂)
      (HybridCiphertext CT₁ CT₂) K :=
  qsfHybridKEM kemPQ kemTrad (fun inp => combine ⟨inp.ssPQ, inp.ssTrad, inp.ctTrad, inp.pkTrad⟩)
    xWingLabel

/-- **Exact correctness of `qsfHybridKEM`**: follows from correctness of both components. -/
theorem qsfHybridKEM_correct {kemPQ : KEM PK₁ SK₁ CT₁ K₁} {kemTrad : KEM PK₂ SK₂ CT₂ K₂}
    (combine : QSFInput K₁ K₂ CT₁ CT₂ PK₁ PK₂ L → K) (label : L)
    (hPQ : kemPQ.Correct) (hTrad : kemTrad.Correct) :
    (qsfHybridKEM kemPQ kemTrad combine label).Correct := by
  intro keys hkeys ck hck
  supp_cases hkeys [qsfHybridKEM] with ⟨kpq, hkpq, ktrad, hktrad, rfl⟩
  supp_cases hck [qsfHybridKEM] with ⟨epq, hepq, etrad, hetrad, rfl⟩
  simp only [qsfHybridKEM, hPQ kpq hkpq epq hepq, hTrad ktrad hktrad etrad hetrad]

/-- **Exact correctness of `xWingHybridKEM`**. -/
theorem xWingHybridKEM_correct {kemPQ : KEM PK₁ SK₁ CT₁ K₁} {kemTrad : KEM PK₂ SK₂ CT₂ K₂}
    (combine : XWingInput K₁ K₂ CT₂ PK₂ → K) (hPQ : kemPQ.Correct) (hTrad : kemTrad.Correct) :
    (xWingHybridKEM kemPQ kemTrad combine).Correct :=
  qsfHybridKEM_correct _ _ hPQ hTrad

/-- **KEM–DEM composition hook**: composing a correct QSF hybrid KEM with any correct DEM cipher
via `Cslib.Crypto.KEM.hybrid` yields a correct hybrid PKE scheme. -/
theorem qsfHybridKEM_kemdem_correct {M C : Type} {kemPQ : KEM PK₁ SK₁ CT₁ K₁}
    {kemTrad : KEM PK₂ SK₂ CT₂ K₂} {D : Cipher K M C}
    (combine : QSFInput K₁ K₂ CT₁ CT₂ PK₁ PK₂ L → K) (label : L)
    (hPQ : kemPQ.Correct) (hTrad : kemTrad.Correct) (hD : D.Correct) :
    ((qsfHybridKEM kemPQ kemTrad combine label).hybrid D).Correct :=
  KEM.hybrid_correct (qsfHybridKEM_correct combine label hPQ hTrad) hD

/-- View the FIPS 203 `MLKEMTransform` implicit-rejection wrapper (`MLKEM.lean`) as a `KEM`. -/
def mlkemTransformKEM {PK SK M R CT Hk Z K : Type} [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M)
    (sampleSeed : ProbComp Z) (G : M × Hk → K × R) (H : PK → Hk) (J : Z × CT → K) :
    KEM PK (MLKEMTransform.DecapsKey PK SK Hk Z) CT K where
  keyGen := MLKEMTransform.keyGenWith pke sampleSeed H
  encaps := MLKEMTransform.encapsWith pke sampleMsg G H
  decaps dk c := some (MLKEMTransform.decapsWith pke G J dk c)

/-- **Correctness of `mlkemTransformKEM`** when the underlying explicit-coin PKE decrypts every
supported derived encryption. -/
theorem mlkemTransformKEM_correct {PK SK M R CT Hk Z K : Type} [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M)
    (sampleSeed : ProbComp Z) (G : M × Hk → K × R) (H : PK → Hk) (J : Z × CT → K)
    (hpke : ∀ keys ∈ (ProbComp.eval pke.keyGen).support,
      ∀ m ∈ (ProbComp.eval sampleMsg).support,
        pke.dec keys.2 (pke.encDet keys.1 m (G (m, H keys.1)).2) = some m) :
    (mlkemTransformKEM pke sampleMsg sampleSeed G H J).Correct := by
  intro keys hkeys ck hck
  obtain ⟨hpk, hhash, hpkeKey⟩ := MLKEMTransform.mem_support_keyGenWith pke sampleSeed H hkeys
  supp_cases hck [mlkemTransformKEM, MLKEMTransform.encapsWith] with ⟨m, hm, rfl⟩
  simp only [mlkemTransformKEM, Option.some.injEq]
  have hdec : pke.dec keys.2.sk (pke.encDet keys.2.pk m (G (m, keys.2.pkHash)).2) = some m := by
    rw [hpk, hhash]
    exact hpke (keys.1, keys.2.sk) hpkeKey m hm
  simpa only [hpk, hhash] using MLKEMTransform.decapsWith_encT pke G J keys.2 m hdec

/-- **Concrete `MLKEMTransform` × classical X-Wing correctness hook**. -/
theorem xWingMLKEM_correct {PK SK M R CT Hk Z K₁ PK₂ SK₂ CT₂ K₂ K : Type} [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M)
    (sampleSeed : ProbComp Z) (G : M × Hk → K₁ × R) (H : PK → Hk) (J : Z × CT → K₁)
    (kemTrad : KEM PK₂ SK₂ CT₂ K₂) (combine : XWingInput K₁ K₂ CT₂ PK₂ → K)
    (hpke : ∀ keys ∈ (ProbComp.eval pke.keyGen).support,
      ∀ m ∈ (ProbComp.eval sampleMsg).support,
        pke.dec keys.2 (pke.encDet keys.1 m (G (m, H keys.1)).2) = some m)
    (hTrad : kemTrad.Correct) :
    (xWingHybridKEM (mlkemTransformKEM pke sampleMsg sampleSeed G H J) kemTrad combine).Correct :=
  xWingHybridKEM_correct combine
    (mlkemTransformKEM_correct pke sampleMsg sampleSeed G H J hpke) hTrad

/-- **QSF `MAL-BIND-K` reduces unconditionally to combiner collisions** (zero assumptions on either
component KEM). -/
theorem qsfHybridKEM_malBindK_implies_combiner_collision
    [DecidableEq CT₁] [DecidableEq CT₂] [DecidableEq K]
    (kemPQ : KEM PK₁ SK₁ CT₁ K₁) (kemTrad : KEM PK₂ SK₂ CT₂ K₂)
    (combine : QSFInput K₁ K₂ CT₁ CT₂ PK₁ PK₂ L → K) (label : L)
    {claim : MalBindKClaim (HybridSecretKey SK₁ SK₂ PK₁ PK₂) (HybridCiphertext CT₁ CT₂)}
    (hwin : isMalBindKCollision (qsfHybridKEM kemPQ kemTrad combine label) claim = true) :
    ∃ x₁ x₂ : QSFInput K₁ K₂ CT₁ CT₂ PK₁ PK₂ L, x₁ ≠ x₂ ∧ combine x₁ = combine x₂ := by
  obtain ⟨hne, k, hd1, hd2⟩ := isMalBindKCollision_eq_true_iff.mp hwin
  obtain ⟨s1, t1, _, _, hc1⟩ := qsfHybridKEM_decaps_eq_some_iff.mp hd1
  obtain ⟨s2, t2, _, _, hc2⟩ := qsfHybridKEM_decaps_eq_some_iff.mp hd2
  refine ⟨⟨s1, t1, claim.ct₁.pq, claim.ct₁.trad, claim.sk₁.pkPQ, claim.sk₁.pkTrad, label⟩,
    ⟨s2, t2, claim.ct₂.pq, claim.ct₂.trad, claim.sk₂.pkPQ, claim.sk₂.pkTrad, label⟩,
    ?_, hc1.trans hc2.symm⟩
  intro heq
  exact hne (HybridCiphertext.ext (congrArg QSFInput.ctPQ heq) (congrArg QSFInput.ctTrad heq))

/-- **Variable-length byte QSF `MAL-BIND-K` collision reduction**: composing `H` with
`encodeQSFBytes` turns every `MAL-BIND-K` break whose two decapsulated inputs fit within the
4-byte `i2osp` length framing into a byte collision for `H`. -/
theorem qsfBytes_malBindK_implies_hash_collision {SK₁ SK₂ K : Type} [DecidableEq K]
    (kemPQ : KEM (List Byte) SK₁ (List Byte) (List Byte))
    (kemTrad : KEM (List Byte) SK₂ (List Byte) (List Byte))
    (H : List Byte → K) (label : List Byte)
    {claim : MalBindKClaim (HybridSecretKey SK₁ SK₂ (List Byte) (List Byte))
      (HybridCiphertext (List Byte) (List Byte))}
    (hFit₁ : ∀ s t, kemPQ.decaps claim.sk₁.skPQ claim.ct₁.pq = some s →
      kemTrad.decaps claim.sk₁.skTrad claim.ct₁.trad = some t →
      (encodeQSFBytes ⟨s, t, claim.ct₁.pq, claim.ct₁.trad, claim.sk₁.pkPQ, claim.sk₁.pkTrad,
        label⟩).isSome)
    (hFit₂ : ∀ s t, kemPQ.decaps claim.sk₂.skPQ claim.ct₂.pq = some s →
      kemTrad.decaps claim.sk₂.skTrad claim.ct₂.trad = some t →
      (encodeQSFBytes ⟨s, t, claim.ct₂.pq, claim.ct₂.trad, claim.sk₂.pkPQ, claim.sk₂.pkTrad,
        label⟩).isSome)
    (hwin : isMalBindKCollision (qsfHybridKEM kemPQ kemTrad
      (fun inp => H ((encodeQSFBytes inp).getD [])) label) claim = true) :
    ∃ b₁ b₂ : List Byte, b₁ ≠ b₂ ∧ H b₁ = H b₂ := by
  obtain ⟨hne, k, hd1, hd2⟩ := isMalBindKCollision_eq_true_iff.mp hwin
  obtain ⟨s1, t1, hp1, ht1, hc1⟩ := qsfHybridKEM_decaps_eq_some_iff.mp hd1
  obtain ⟨s2, t2, hp2, ht2, hc2⟩ := qsfHybridKEM_decaps_eq_some_iff.mp hd2
  obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.mp (hFit₁ s1 t1 hp1 ht1)
  obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.mp (hFit₂ s2 t2 hp2 ht2)
  refine ⟨b1, b2, fun hEq => ?_,
    by simpa only [hb1, hb2, Option.getD_some] using hc1.trans hc2.symm⟩
  have hinp := encodeQSFBytes_injective hb1 (hEq ▸ hb2)
  exact hne (HybridCiphertext.ext (congrArg QSFInput.ctPQ hinp) (congrArg QSFInput.ctTrad hinp))

/-- **Unconditional `MAL-BIND-K` for QSF with an injective combiner**: `malBindKAdvantage = 0`. -/
theorem qsfHybridKEM_malBindK_eq_zero_of_injective
    [DecidableEq CT₁] [DecidableEq CT₂] [DecidableEq K]
    (kemPQ : KEM PK₁ SK₁ CT₁ K₁) (kemTrad : KEM PK₂ SK₂ CT₂ K₂)
    (combine : QSFInput K₁ K₂ CT₁ CT₂ PK₁ PK₂ L → K) (label : L)
    (hinj : Function.Injective combine)
    (A : ProbComp (MalBindKClaim (HybridSecretKey SK₁ SK₂ PK₁ PK₂) (HybridCiphertext CT₁ CT₂))) :
    malBindKAdvantage (qsfHybridKEM kemPQ kemTrad combine label) A = 0 := by
  have hfalse (claim) : isMalBindKCollision (qsfHybridKEM kemPQ kemTrad combine label) claim =
      false := by
    by_contra hne
    obtain ⟨_, _, hneq, hcol⟩ := qsfHybridKEM_malBindK_implies_combiner_collision
      kemPQ kemTrad combine label (Bool.eq_true_of_not_eq_false hne)
    exact hneq (hinj hcol)
  have hprog : ProbComp.eval (malBindKExperiment (qsfHybridKEM kemPQ kemTrad combine label) A) =
      PMF.pure false := by
    simp only [malBindKExperiment, hfalse, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  simp only [malBindKAdvantage, Experiment.succProbability, hprog, Game.succProbability,
    PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]

/-- **X-Wing `BIND-K-CT` reduces to combiner collisions OR `kemPQ` `BIND-K-CT`**. -/
theorem xWingHybridKEM_bindKCT_implies_collision_or_pqBindKCT
    [DecidableEq CT₁] [DecidableEq CT₂] [DecidableEq K₁] [DecidableEq K]
    (kemPQ : KEM PK₁ SK₁ CT₁ K₁) (kemTrad : KEM PK₂ SK₂ CT₂ K₂)
    (combine : XWingInput K₁ K₂ CT₂ PK₂ → K)
    {sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂} {claim : BindKCTClaim (HybridCiphertext CT₁ CT₂)}
    (hwin : isBindKCTCollision (xWingHybridKEM kemPQ kemTrad combine) sk claim = true) :
    (∃ x₁ x₂ : XWingInput K₁ K₂ CT₂ PK₂, x₁ ≠ x₂ ∧ combine x₁ = combine x₂) ∨
      isBindKCTCollision kemPQ sk.skPQ ⟨claim.ct₁.pq, claim.ct₂.pq⟩ = true := by
  obtain ⟨hne, k, hd1, hd2⟩ := isBindKCTCollision_eq_true_iff.mp hwin
  obtain ⟨s1, t1, hp1, _, hc1⟩ := qsfHybridKEM_decaps_eq_some_iff.mp hd1
  obtain ⟨s2, t2, hp2, _, hc2⟩ := qsfHybridKEM_decaps_eq_some_iff.mp hd2
  have hcol : combine ⟨s1, t1, claim.ct₁.trad, sk.pkTrad⟩ =
      combine ⟨s2, t2, claim.ct₂.trad, sk.pkTrad⟩ := hc1.trans hc2.symm
  by_cases hctT : claim.ct₁.trad = claim.ct₂.trad
  · have hctPQ : claim.ct₁.pq ≠ claim.ct₂.pq := fun hEq => hne (HybridCiphertext.ext hEq hctT)
    by_cases hssPQ : s1 = s2
    · exact Or.inr (isBindKCTCollision_eq_true_iff.mpr ⟨hctPQ, s1, hp1, hssPQ ▸ hp2⟩)
    · exact Or.inl ⟨_, _, fun hEq => hssPQ (congrArg XWingInput.ssPQ hEq), hcol⟩
  · exact Or.inl ⟨_, _, fun hEq => hctT (congrArg XWingInput.ctTrad hEq), hcol⟩

/-- **Byte-level X-Wing `BIND-K-CT` reduction**: for fixed-width byte components combined with
`H ∘ encodeXWingBytes`, every `BIND-K-CT` break yields either a byte collision in `H` or a
`BIND-K-CT` break on `kemPQ`. -/
theorem xWingBytes_bindKCT_implies_collision_or_pqBindKCT {PK₁ SK₁ CT₁ SK₂ K : Type}
    [DecidableEq CT₁] [DecidableEq K]
    (kemPQ : KEM PK₁ SK₁ CT₁ (List Byte))
    (kemTrad : KEM (List Byte) SK₂ (List Byte) (List Byte))
    (H : List Byte → K) {sk : HybridSecretKey SK₁ SK₂ PK₁ (List Byte)}
    {claim : BindKCTClaim (HybridCiphertext CT₁ (List Byte))}
    (hLenP : ∀ c k, kemPQ.decaps sk.skPQ c = some k → k.length = 32)
    (hLenT : ∀ c k, kemTrad.decaps sk.skTrad c = some k → k.length = 32)
    (hctT : claim.ct₁.trad.length = claim.ct₂.trad.length)
    (hwin : isBindKCTCollision (xWingHybridKEM kemPQ kemTrad (H ∘ encodeXWingBytes)) sk claim =
      true) :
    (∃ b₁ b₂ : List Byte, b₁ ≠ b₂ ∧ H b₁ = H b₂) ∨
      isBindKCTCollision kemPQ sk.skPQ ⟨claim.ct₁.pq, claim.ct₂.pq⟩ = true := by
  obtain ⟨hne, k, hd1, hd2⟩ := isBindKCTCollision_eq_true_iff.mp hwin
  obtain ⟨s1, t1, hp1, ht1, hc1⟩ := qsfHybridKEM_decaps_eq_some_iff.mp hd1
  obtain ⟨s2, t2, hp2, ht2, hc2⟩ := qsfHybridKEM_decaps_eq_some_iff.mp hd2
  by_cases hctEq : claim.ct₁.trad = claim.ct₂.trad ∧ s1 = s2
  · exact Or.inr (isBindKCTCollision_eq_true_iff.mpr
      ⟨fun hEq => hne (HybridCiphertext.ext hEq hctEq.1), s1, hp1, hctEq.2 ▸ hp2⟩)
  · refine Or.inl ⟨encodeXWingBytes ⟨s1, t1, claim.ct₁.trad, sk.pkTrad⟩,
      encodeXWingBytes ⟨s2, t2, claim.ct₂.trad, sk.pkTrad⟩, fun hEq => ?_, hc1.trans hc2.symm⟩
    have hinp := encodeXWingBytes_injective
      ((hLenP _ s1 hp1).trans (hLenP _ s2 hp2).symm)
      ((hLenT _ t1 ht1).trans (hLenT _ t2 ht2).symm) hctT
      (rfl : sk.pkTrad.length = sk.pkTrad.length) hEq
    exact hctEq ⟨congrArg XWingInput.ctTrad hinp, congrArg XWingInput.ssPQ hinp⟩

/-- **Unconditional `BIND-K-CT` for X-Wing** when `combine` is injective and `kemPQ.decaps` is
ciphertext-injective on every supported secret key: `bindKCTAdvantage = 0`. -/
theorem xWingHybridKEM_bindKCT_eq_zero_of_injective
    [DecidableEq CT₁] [DecidableEq CT₂] [DecidableEq K]
    (kemPQ : KEM PK₁ SK₁ CT₁ K₁) (kemTrad : KEM PK₂ SK₂ CT₂ K₂)
    (combine : XWingInput K₁ K₂ CT₂ PK₂ → K) (hinj : Function.Injective combine)
    (hPQBind : ∀ keys ∈ (ProbComp.eval kemPQ.keyGen).support,
      ∀ c₁ c₂ k, kemPQ.decaps keys.2 c₁ = some k → kemPQ.decaps keys.2 c₂ = some k → c₁ = c₂)
    (A : HybridPublicKey PK₁ PK₂ → ProbComp (BindKCTClaim (HybridCiphertext CT₁ CT₂))) :
    bindKCTAdvantage (xWingHybridKEM kemPQ kemTrad combine) A = 0 := by
  classical
  have hzero (keys)
      (hkeys : keys ∈ (ProbComp.eval (xWingHybridKEM kemPQ kemTrad combine).keyGen).support)
      (claim) : isBindKCTCollision (xWingHybridKEM kemPQ kemTrad combine) keys.2 claim = false := by
    supp_cases hkeys [xWingHybridKEM, qsfHybridKEM] with ⟨kpq, hkpq, -, -, rfl⟩
    by_contra hne
    rcases xWingHybridKEM_bindKCT_implies_collision_or_pqBindKCT kemPQ kemTrad combine
        (Bool.eq_true_of_not_eq_false hne) with ⟨_, _, hneq, hcol⟩ | hbind
    · exact hneq (hinj hcol)
    · obtain ⟨hneq, _, h1, h2⟩ := isBindKCTCollision_eq_true_iff.mp hbind
      exact hneq (hPQBind kpq hkpq _ _ _ h1 h2)
  have hprog : ProbComp.eval (bindKCTExperiment (xWingHybridKEM kemPQ kemTrad combine) A) =
      PMF.pure false := by
    simp only [bindKCTExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
    rw [← PMF.bind_const (ProbComp.eval (xWingHybridKEM kemPQ kemTrad combine).keyGen)
      (PMF.pure false)]
    exact PMF.bind_congr_on_support _ _ _ fun keys hkeys => by
      simp only [hzero keys hkeys, PMF.bind_const]
  simp only [bindKCTAdvantage, Experiment.succProbability, hprog, Game.succProbability,
    PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]

end TypedCombiners

/-! ### Section 4: Checked Typed Negative Attack Witness (Dropping Ciphertext Binding) -/

/-- A ciphertext with a redundant malleability tag bit ignored by decapsulation. -/
structure MalleableTagCT (CT : Type) where
  /-- Underlying ciphertext. -/
  core : CT
  /-- Redundant tag bit ignored by decapsulation. -/
  tag : Bool
  deriving DecidableEq, Repr

/-- Wrap any typed KEM with a redundant ciphertext tag bit ignored during decapsulation. -/
def addMalleableTag {PK SK CT K : Type} (E : KEM PK SK CT K) :
    KEM PK SK (MalleableTagCT CT) K where
  keyGen := E.keyGen
  encaps pk := (fun ck => (⟨ck.1, false⟩, ck.2)) <$> E.encaps pk
  decaps sk ct := E.decaps sk ct.core

/-- Naive (broken) hybrid KEM combiner dropping all ciphertexts and public keys. -/
def naiveHybridKEM {PK₁ SK₁ CT₁ K₁ PK₂ SK₂ CT₂ K₂ K : Type}
    (kemPQ : KEM PK₁ SK₁ CT₁ K₁) (kemTrad : KEM PK₂ SK₂ CT₂ K₂) (combine : K₁ → K₂ → K) :
    KEM (HybridPublicKey PK₁ PK₂) (HybridSecretKey SK₁ SK₂ PK₁ PK₂)
      (HybridCiphertext CT₁ CT₂) K :=
  qsfHybridKEM kemPQ kemTrad (fun inp => combine inp.ssPQ inp.ssTrad) ()

/-- Explicit 1-query CCA key-recovery attacker against `naiveHybridKEM` with malleable `kemTrad`. -/
def brokenCombinerKeyRecoveryAttack {PK₁ CT₁ PK₂ CT₂ K : Type} [Inhabited K] :
    CCAKeyRecoveryAdversary (HybridPublicKey PK₁ PK₂)
      (HybridCiphertext CT₁ (MalleableTagCT CT₂)) K :=
  fun chal => do
    let reply ← ProbOracleComp.query ⟨chal.ct.pq, ⟨chal.ct.trad.core, !chal.ct.trad.tag⟩⟩
    return reply.getD default

/-- Explicit 1-query IND-CCA distinguisher against `naiveHybridKEM` with malleable `kemTrad`. -/
def brokenCombinerIndCCAAttack {PK₁ CT₁ PK₂ CT₂ K : Type} [DecidableEq K] :
    CCAAdversary (HybridPublicKey PK₁ PK₂) (HybridCiphertext CT₁ (MalleableTagCT CT₂)) K :=
  fun chal => do
    let reply ← ProbOracleComp.query ⟨chal.ct.pq, ⟨chal.ct.trad.core, !chal.ct.trad.tag⟩⟩
    return match reply with | some kReal => decide (kReal = chal.key) | none => false

/-- A two-stage `Bool` distribution outputs `true` with probability `c` when every supported
second stage does. -/
protected theorem pmf_bind_apply_true_of_const {α : Type} (μ : PMF α) (f : α → PMF Bool)
    (c : ENNReal) (hf : ∀ a ∈ μ.support, f a true = c) : (μ.bind f) true = c :=
  le_antisymm (PMF.bind_apply_le_on_support μ fun a ha => (hf a ha).le)
    (PMF.le_bind_apply_on_support μ fun a ha => (hf a ha).ge)

/-- A two-stage distribution equals `PMF.pure b` when every supported second stage equals
`PMF.pure b`. -/
protected theorem pmf_bind_eq_pure_of_const {α β : Type} (μ : PMF α) (f : α → PMF β) (b : β)
    (hf : ∀ a ∈ μ.support, f a = PMF.pure b) : μ.bind f = PMF.pure b := by
  rw [← PMF.bind_const μ (PMF.pure b)]
  exact PMF.bind_congr_on_support μ f (fun _ => PMF.pure b) hf

/-- For `2 ≤ c` in `ℝ≥0`, `1 / 2 ≤ 1 - c⁻¹`. -/
protected theorem half_le_one_sub_inv {c : ℝ≥0} (hc : 2 ≤ c) : (1 / 2 : ℝ≥0) ≤ 1 - c⁻¹ := by
  rw [← NNReal.coe_le_coe]
  have hcR : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hinv : (c : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hcR
  have hle : c⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_inv, NNReal.coe_one]
    linarith
  rw [NNReal.coe_sub hle]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, NNReal.coe_inv]
  linarith

/-- **Checked negative attack witness (`OW-CCA` advantage = 1)**: for every correct `kemPQ`,
every correct `kemTrad`, and every ciphertext-dropping combiner `combine`, the 1-query attacker
`brokenCombinerKeyRecoveryAttack` achieves exact CCA key-recovery advantage `= 1`. -/
theorem brokenCombiner_cca_attack_advantage_one
    {PK₁ SK₁ CT₁ K₁ PK₂ SK₂ CT₂ K₂ K : Type}
    [DecidableEq CT₁] [DecidableEq CT₂] [DecidableEq K] [Inhabited K]
    (kemPQ : KEM PK₁ SK₁ CT₁ K₁) (kemTrad : KEM PK₂ SK₂ CT₂ K₂) (combine : K₁ → K₂ → K)
    (hPQ : kemPQ.Correct) (hTrad : kemTrad.Correct) :
    ccaKeyRecoveryAdvantage (naiveHybridKEM kemPQ (addMalleableTag kemTrad) combine)
      brokenCombinerKeyRecoveryAttack = 1 := by
  have hEval : ProbComp.eval (ccaKeyRecoveryExperiment
      (naiveHybridKEM kemPQ (addMalleableTag kemTrad) combine)
      brokenCombinerKeyRecoveryAttack) = PMF.pure true := by
    simp only [ccaKeyRecoveryExperiment, naiveHybridKEM, qsfHybridKEM, addMalleableTag,
      brokenCombinerKeyRecoveryAttack, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, pmf_norm]
    refine HybridCombiner.pmf_bind_eq_pure_of_const _ _ _ fun kpq hkpq =>
      HybridCombiner.pmf_bind_eq_pure_of_const _ _ _ fun ktrad hktrad =>
      HybridCombiner.pmf_bind_eq_pure_of_const _ _ _ fun epq hepq =>
      HybridCombiner.pmf_bind_eq_pure_of_const _ _ _ fun etrad hetrad => ?_
    have hne : (⟨epq.1, ⟨etrad.1, true⟩⟩ : HybridCiphertext CT₁ (MalleableTagCT CT₂)) ≠
        ⟨epq.1, ⟨etrad.1, false⟩⟩ :=
      fun h => Bool.noConfusion (congrArg (fun c => c.trad.tag) h)
    simp only [Bool.not_false, ccaDecapsOracle_of_ne _ _ hne, ProbComp.eval_pure, PMF.pure_bind,
      hPQ kpq hkpq epq hepq, hTrad ktrad hktrad etrad hetrad, Option.getD_some, decide_true]
  simp only [ccaKeyRecoveryAdvantage, Experiment.succProbability, hEval, Game.succProbability,
    PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- **Checked real-or-random IND-CCA attack witness**: `brokenCombinerIndCCAAttack` achieves exact
IND-CCA advantage `1 - (Fintype.card K)⁻¹` over `$ᵗ K`. -/
theorem brokenCombiner_indcca_advantage_eq
    {PK₁ SK₁ CT₁ K₁ PK₂ SK₂ CT₂ K₂ K : Type}
    [DecidableEq CT₁] [DecidableEq CT₂] [DecidableEq K] [Fintype K] [Nonempty K]
    (kemPQ : KEM PK₁ SK₁ CT₁ K₁) (kemTrad : KEM PK₂ SK₂ CT₂ K₂) (combine : K₁ → K₂ → K)
    (hPQ : kemPQ.Correct) (hTrad : kemTrad.Correct) :
    ccaAdvantage (naiveHybridKEM kemPQ (addMalleableTag kemTrad) combine) ($ᵗ K)
      brokenCombinerIndCCAAttack = 1 - (Fintype.card K : ℝ≥0)⁻¹ := by
  have hReal : ProbComp.eval (ccaExperiment
      (naiveHybridKEM kemPQ (addMalleableTag kemTrad) combine) ($ᵗ K)
      brokenCombinerIndCCAAttack false) = PMF.pure true := by
    simp only [ccaExperiment, naiveHybridKEM, qsfHybridKEM, addMalleableTag,
      brokenCombinerIndCCAAttack, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, pmf_norm]
    refine HybridCombiner.pmf_bind_eq_pure_of_const _ _ _ fun kpq hkpq =>
      HybridCombiner.pmf_bind_eq_pure_of_const _ _ _ fun ktrad hktrad =>
      HybridCombiner.pmf_bind_eq_pure_of_const _ _ _ fun epq hepq =>
      HybridCombiner.pmf_bind_eq_pure_of_const _ _ _ fun etrad hetrad => ?_
    have hne : (⟨epq.1, ⟨etrad.1, true⟩⟩ : HybridCiphertext CT₁ (MalleableTagCT CT₂)) ≠
        ⟨epq.1, ⟨etrad.1, false⟩⟩ :=
      fun h => Bool.noConfusion (congrArg (fun c => c.trad.tag) h)
    simp only [Bool.not_false, ccaDecapsOracle_of_ne _ _ hne, ProbComp.eval_pure, PMF.pure_bind,
      hPQ kpq hkpq epq hepq, hTrad ktrad hktrad etrad hetrad, decide_true]
  have hRandTrue : ProbComp.eval (ccaExperiment
      (naiveHybridKEM kemPQ (addMalleableTag kemTrad) combine) ($ᵗ K)
      brokenCombinerIndCCAAttack true) true = (Fintype.card K : ENNReal)⁻¹ := by
    simp only [ccaExperiment, naiveHybridKEM, qsfHybridKEM, addMalleableTag,
      brokenCombinerIndCCAAttack, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, ProbComp.eval_uniform, pmf_norm]
    refine HybridCombiner.pmf_bind_apply_true_of_const _ _ _ fun kpq hkpq =>
      HybridCombiner.pmf_bind_apply_true_of_const _ _ _ fun ktrad hktrad =>
      HybridCombiner.pmf_bind_apply_true_of_const _ _ _ fun epq hepq =>
      HybridCombiner.pmf_bind_apply_true_of_const _ _ _ fun etrad hetrad => ?_
    have hne : (⟨epq.1, ⟨etrad.1, true⟩⟩ : HybridCiphertext CT₁ (MalleableTagCT CT₂)) ≠
        ⟨epq.1, ⟨etrad.1, false⟩⟩ :=
      fun h => Bool.noConfusion (congrArg (fun c => c.trad.tag) h)
    simp only [Bool.not_false, ccaDecapsOracle_of_ne _ _ hne, ProbComp.eval_pure, PMF.pure_bind,
      hPQ kpq hkpq epq hepq, hTrad ktrad hktrad etrad hetrad]
    rw [PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, decide_eq_true_eq, eq_comm (a := true),
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [ccaAdvantage, Experiment.advantage, hReal, Game.advantage_pure_true_left,
    Game.failProbability_eq, Game.succProbability, hRandTrue]
  simp only [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- For `2 ≤ Fintype.card K`, `brokenCombinerIndCCAAttack` achieves IND-CCA advantage `≥ 1 / 2`. -/
theorem brokenCombiner_indcca_advantage_ge_half
    {PK₁ SK₁ CT₁ K₁ PK₂ SK₂ CT₂ K₂ K : Type}
    [DecidableEq CT₁] [DecidableEq CT₂] [DecidableEq K] [Fintype K] [Nonempty K]
    (hcard : 2 ≤ Fintype.card K)
    (kemPQ : KEM PK₁ SK₁ CT₁ K₁) (kemTrad : KEM PK₂ SK₂ CT₂ K₂) (combine : K₁ → K₂ → K)
    (hPQ : kemPQ.Correct) (hTrad : kemTrad.Correct) :
    (1 / 2 : ℝ≥0) ≤ ccaAdvantage (naiveHybridKEM kemPQ (addMalleableTag kemTrad) combine) ($ᵗ K)
      brokenCombinerIndCCAAttack := by
  rw [brokenCombiner_indcca_advantage_eq kemPQ kemTrad combine hPQ hTrad]
  exact HybridCombiner.half_le_one_sub_inv (by exact_mod_cast hcard)

/-! ### Section 5: Typed Non-Vacuity and Boundary Witnesses -/

section TypedNonVacuity

private example :
    xWingLabel = [0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c] ∧
    xWingLabel.length = 6 ∧
    (encodeXWingBytes ⟨List.replicate 32 0x01, List.replicate 32 0x02,
      List.replicate 32 0x03, List.replicate 32 0x04⟩).length = 134 :=
  ⟨rfl, length_xWingLabel, length_encodeXWingBytes_standard _ List.length_replicate
    List.length_replicate List.length_replicate List.length_replicate⟩

private noncomputable def unitBitKEM : KEM Unit Unit Bool Bool where
  keyGen := pure ((), ())
  encaps _ := do
    let k ← $ᵗ Bool
    return (k, k)
  decaps _ ct := some ct

private theorem unitBitKEM_correct : unitBitKEM.Correct := by
  intro keys _ ck hck
  supp_cases hck [unitBitKEM] with ⟨k, -, rfl⟩
  rfl

private example :
    (qsfHybridKEM unitBitKEM unitBitKEM id ()).Correct ∧
    (xWingHybridKEM unitBitKEM unitBitKEM id).Correct ∧
    ccaDecapsOracle (qsfHybridKEM unitBitKEM unitBitKEM id ()) ⟨(), (), (), ()⟩
      ⟨false, true⟩ ⟨false, true⟩ = pure none :=
  ⟨qsfHybridKEM_correct id () unitBitKEM_correct unitBitKEM_correct,
   xWingHybridKEM_correct id unitBitKEM_correct unitBitKEM_correct,
   ccaDecapsOracle_self _ _ _⟩

private example
    (A : ProbComp (MalBindKClaim (HybridSecretKey Unit Unit Unit Unit)
      (HybridCiphertext (MalleableTagCT Bool) Bool))) :
    malBindKAdvantage (qsfHybridKEM (addMalleableTag unitBitKEM) unitBitKEM id ()) A = 0 :=
  qsfHybridKEM_malBindK_eq_zero_of_injective (addMalleableTag unitBitKEM) unitBitKEM id ()
    Function.injective_id A

private example :
    Pr[bindKCTExperiment (xWingHybridKEM (addMalleableTag unitBitKEM) unitBitKEM id)
      (fun _ => pure ⟨⟨⟨false, false⟩, false⟩, ⟨⟨false, true⟩, false⟩⟩)] = 1 := by
  have hprog : ProbComp.eval (bindKCTExperiment
      (xWingHybridKEM (addMalleableTag unitBitKEM) unitBitKEM id)
      (fun _ => pure ⟨⟨⟨false, false⟩, false⟩, ⟨⟨false, true⟩, false⟩⟩)) = PMF.pure true := by
    simp only [bindKCTExperiment, xWingHybridKEM, qsfHybridKEM, addMalleableTag, unitBitKEM,
      isBindKCTCollision, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    congr 1
  simp only [hprog, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]

private example :
    ccaKeyRecoveryAdvantage
      (naiveHybridKEM unitBitKEM (addMalleableTag unitBitKEM) (fun a b => a ^^ b))
      brokenCombinerKeyRecoveryAttack = 1 ∧
    ccaAdvantage
      (naiveHybridKEM unitBitKEM (addMalleableTag unitBitKEM) (fun a b => a ^^ b))
      ($ᵗ Bool) brokenCombinerIndCCAAttack = 1 / 2 := by
  refine ⟨brokenCombiner_cca_attack_advantage_one unitBitKEM unitBitKEM _
    unitBitKEM_correct unitBitKEM_correct, ?_⟩
  rw [brokenCombiner_indcca_advantage_eq unitBitKEM unitBitKEM _
    unitBitKEM_correct unitBitKEM_correct, Fintype.card_bool]
  apply NNReal.eq
  rw [NNReal.coe_sub (by norm_num)]
  norm_num

private def constByte32KEM : KEM (List Byte) Unit (List Byte) (List Byte) where
  keyGen := pure (List.replicate 32 0x00, ())
  encaps _ := pure (List.replicate 32 0x01, List.replicate 32 0x02)
  decaps _ ct := if ct.length = 32 then some (List.replicate 32 0x01) else none

private example :
    (∃ b₁ b₂ : List Byte, b₁ ≠ b₂ ∧ (fun _ : List Byte => (0 : Byte)) b₁ = 0) ∧
    ((∃ b₁ b₂ : List Byte, b₁ ≠ b₂ ∧ (fun _ : List Byte => (0 : Byte)) b₁ = 0) ∨
      isBindKCTCollision constByte32KEM ()
        ⟨List.replicate 32 0x01, List.replicate 32 0x02⟩ = true) := by
  let sk : HybridSecretKey Unit Unit (List Byte) (List Byte) :=
    ⟨(), (), List.replicate 32 0x00, List.replicate 32 0x00⟩
  let ct1 : HybridCiphertext (List Byte) (List Byte) :=
    ⟨List.replicate 32 0x01, List.replicate 32 0x01⟩
  let ct2 : HybridCiphertext (List Byte) (List Byte) :=
    ⟨List.replicate 32 0x02, List.replicate 32 0x01⟩
  have hctNe : ct1 ≠ ct2 := fun h => by
    have hhd := congrArg (fun c => c.pq.head?) h
    simp only [ct1, ct2, List.head?_replicate, OfNat.ofNat_ne_zero, ↓reduceIte,
      Option.some.injEq] at hhd
    exact absurd hhd (by decide)
  have hLen (c k : List Byte) (h : constByte32KEM.decaps () c = some k) : k.length = 32 := by
    simp only [constByte32KEM] at h
    split_ifs at h
    exact (Option.some.inj h).symm ▸ List.length_replicate
  obtain ⟨b32, hb32⟩ :=
    Option.isSome_iff_exists.mp (i2osp_isSome_iff.mpr (by decide : 32 < 256 ^ 4))
  have hFit : ∀ ct : HybridCiphertext (List Byte) (List Byte),
      ct.pq.length = 32 → ct.trad.length = 32 →
      ∀ s t, constByte32KEM.decaps () ct.pq = some s → constByte32KEM.decaps () ct.trad = some t →
      (encodeQSFBytes ⟨s, t, ct.pq, ct.trad, sk.pkPQ, sk.pkTrad, xWingLabel⟩).isSome := by
    intro ct hp ht s t hs ht'
    simp only [encodeQSFBytes, hLen _ _ hs, hLen _ _ ht', hp, ht, sk, List.length_replicate,
      hb32, Option.map_some, Option.bind_some, Option.isSome_some]
  have hQSF := qsfBytes_malBindK_implies_hash_collision constByte32KEM constByte32KEM
    (fun _ : List Byte => (0 : Byte)) xWingLabel (claim := ⟨sk, ct1, sk, ct2⟩)
    (hFit ct1 List.length_replicate List.length_replicate)
    (hFit ct2 List.length_replicate List.length_replicate)
    (isMalBindKCollision_eq_true_iff.mpr ⟨hctNe, 0,
      by simp only [qsfHybridKEM, constByte32KEM, ct1, List.length_replicate, ↓reduceIte],
      by simp only [qsfHybridKEM, constByte32KEM, ct2, List.length_replicate, ↓reduceIte]⟩)
  have hXW := xWingBytes_bindKCT_implies_collision_or_pqBindKCT constByte32KEM constByte32KEM
    (fun _ : List Byte => (0 : Byte)) (sk := sk) (claim := ⟨ct1, ct2⟩) hLen hLen rfl
    (isBindKCTCollision_eq_true_iff.mpr ⟨hctNe, 0,
      by simp only [xWingHybridKEM, qsfHybridKEM, constByte32KEM, ct1, List.length_replicate,
        ↓reduceIte, Function.comp_apply],
      by simp only [xWingHybridKEM, qsfHybridKEM, constByte32KEM, ct2, List.length_replicate,
        ↓reduceIte, Function.comp_apply]⟩)
  exact ⟨hQSF, hXW⟩

end TypedNonVacuity

end Cslib.Crypto.Protocols.KEM.HybridCombiner
