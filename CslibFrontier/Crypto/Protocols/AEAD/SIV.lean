/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased
public import CslibFrontier.Crypto.Primitives.PRF.Finite
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop

/-!
# Synthetic-IV (SIV) Misuse-Resistant and Committing Authenticated Encryption

This module provides a reusable Layer-A formalization of Synthetic-IV (SIV) misuse-resistant
authenticated encryption (MRAE, [RogawayShrimpton2006] Sections 3–5) and key/context commitment
(`CMT-1`, `CMT-2`, `CMT-4`, and the Hash-then-Encrypt transform, [BellareHoang2022] Sections 3 & 5)
directly over `Cslib.Crypto.NonceCipher`, as used by the C2SP `ChaCha20-Poly1305-SIV` specification
([C2SPChaCha20Poly1305SIV]). Strict oracle-PPT efficiency certificates for the explicit reductions
live in the companion module `CslibFrontier.Crypto.Protocols.AEAD.SIV.Efficiency`.

## Structure of the development

1. **Generic SIV constructions (`sivCipher`, `singleKeySIVCipher`)**:
   * `sivCipher s2v enc dec : NonceCipher (K₁ × K₂) M D (T × C') N` computes `t = s2v k₁ ⟨n, d, m⟩`,
     encrypts `c' = enc k₂ t m`, and on decryption computes `m = dec k₂ t c'` and accepts `some m`
     iff `s2v k₁ ⟨n, d, m⟩ = t`.
   * `singleKeySIVCipher s2v enc dec : NonceCipher K M D (T × C') N` is the single-key variant
     where `enc` and `dec` may also read the nonce `n` (matching per-nonce subkey derivation in
     `ChaCha20-Poly1305-SIV`).
   * Correctness holds whenever `dec` left-inverts `enc` (`correct_sivCipher`,
     `correct_singleKeySIVCipher`), and when `enc` also right-inverts `dec` (as for stream-cipher
     XOR), decryption succeeds with `some m` iff encryption of `m` yields the ciphertext
     (`decrypt_sivCipher_eq_some_iff_encrypt`).

2. **Misuse-resistant IND-CPA (`mraeCPAExperiment`, `mraeCPAAdvantage`, `ivCPAExperiment`)**:
   * `mraeCPAExperiment` allows arbitrary nonce reuse across adaptive left-or-right queries
     `⟨pair, d, n⟩`, blocking only duplicate `(n, d, pair.msg₀)` on the left or duplicate
     `(n, d, pair.msg₁)` on the right so deterministic encryption is not trivially distinguished.
   * For `sivCipher`, replacing `s2v k₁` by a uniform random function yields exact distributional
     equality with the random-IV CPA game `ivCPAExperiment` for `enc`
     (`eval_idealExperiment_sivCPAToPRF`), giving the concrete reduction
     `mraeCPAAdvantage_sivCipher_le` with exact query bounds (`isQueryBounded_sivCPAToPRF`,
     `isQueryBounded_sivCPAToIV`).

3. **Single-forgery misuse-resistant ciphertext integrity (`mraeIntCtxtExperiment`,
   `mraeIntCtxtAdvantage`)**:
   * Models single-forgery MRAE INT-CTXT (one forgery output after arbitrary adaptive encryption
     queries, rather than a `q_V`-decryption-oracle game). Under arbitrary nonce reuse (including
     repeated `(n, d, m)` queries), whenever `enc k₂ t` right-inverts `dec k₂ t` on supported keys,
     every fresh valid forgery `(n*, d*, (t*, c'*))` either forces a fresh `s2v` evaluation
     (winning with probability `1 / |T|` under a random function) or mismatches a previously
     queried tag, yielding `mraeIntCtxtAdvantage ≤ PRF.advantage (sivIntCtxtToPRF A) + |T|⁻¹`
     (`mraeIntCtxtAdvantage_sivCipher_le`) with query bound `Q + 1`
     (`isQueryBounded_sivIntCtxtToPRF`).

4. **Key and context commitment (`IsCMT1Break`, `IsCMT2Break`, `IsCMT4Break`, `hteCipher`)**:
   * For deterministic `NonceCipher`, `CMT-4` coincides with distinct `(key, nonce, ad)` openings
     (`isCMT4Break_iff_ne_claim`).
   * Single-key SIV whose `s2v` factors through `H ∘ encode` with injective `encode` extracts an
     explicit collision in `H` from every `IsCMT4Break` (`singleKeySIVCipher_cmt4_extract`) and
     transfers `cmt4Experiment` success probability to collision finding
     (`succProbability_cmt4Experiment_le_collision`).
   * Two-stage SIV `s2v k ⟨n, d, m⟩ = H_tag (H_sub k n, inner k n d m)` extracts an explicit
     collision in `H_sub` or `H_tag` from every `IsCMT2Break` / `IsCMT1Break`
     (`singleKeySIVCipher_twoStage_cmt2_extract`, `singleKeySIVCipher_twoStage_cmt1_extract`,
     `succProbability_cmt1Experiment_le_twoStage_collision`).
   * The Hash-then-Encrypt wrapper `hteCipher` lifts any `CMT-1` cipher plus collision-resistant
     context hash `hCtx` to `CMT-4` (`hteCipher_cmt4_extract`,
     `succProbability_cmt4Experiment_hteCipher_le`).

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.SIV.SIVInput`: `(nonce, ad, msg)` triple authenticated by `s2v`.
* `Cslib.Crypto.Protocols.AEAD.SIV.MRAEQuery`: left-or-right MRAE-CPA query `(pair, ad, nonce)`.
* `Cslib.Crypto.Protocols.AEAD.SIV.MRAECPAState`: state tracking validity and seen left/right
  inputs.
* `Cslib.Crypto.Protocols.AEAD.SIV.MRAEEncQuery`, `Cslib.Crypto.Protocols.AEAD.SIV.MRAEForgery`,
  `Cslib.Crypto.Protocols.AEAD.SIV.MRAERecord`: query, forgery, and log records for MRAE INT-CTXT.
* `Cslib.Crypto.Protocols.AEAD.SIV.CMTClaim`, `Cslib.Crypto.Protocols.AEAD.SIV.CMTBreak`:
  commitment opening claims and colliding opening pairs.
* `Cslib.Crypto.Protocols.AEAD.SIV.sivCipher`,
  `Cslib.Crypto.Protocols.AEAD.SIV.singleKeySIVCipher`: generic key-split and single-key SIV
  `NonceCipher` constructions.
* `Cslib.Crypto.Protocols.AEAD.SIV.mraeCPAExperiment`,
  `Cslib.Crypto.Protocols.AEAD.SIV.mraeCPAAdvantage`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ivCPAExperiment`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ivCPAAdvantage`: misuse-resistant CPA and random-IV CPA games.
* `Cslib.Crypto.Protocols.AEAD.SIV.mraeIntCtxtExperiment`,
  `Cslib.Crypto.Protocols.AEAD.SIV.mraeIntCtxtAdvantage`: misuse-resistant INT-CTXT experiment.
* `Cslib.Crypto.Protocols.AEAD.SIV.sivCPAToPRF`, `Cslib.Crypto.Protocols.AEAD.SIV.sivCPAToIV`,
  `Cslib.Crypto.Protocols.AEAD.SIV.sivIntCtxtToPRF`: explicit concrete security reductions.
* `Cslib.Crypto.Protocols.AEAD.SIV.IsCMT1Break`, `Cslib.Crypto.Protocols.AEAD.SIV.IsCMT2Break`,
  `Cslib.Crypto.Protocols.AEAD.SIV.IsCMT4Break`, `Cslib.Crypto.Protocols.AEAD.SIV.IsCollision`,
  `Cslib.Crypto.Protocols.AEAD.SIV.cmt1Experiment`,
  `Cslib.Crypto.Protocols.AEAD.SIV.cmt4Experiment`,
  `Cslib.Crypto.Protocols.AEAD.SIV.cmt4ExtractCollision`,
  `Cslib.Crypto.Protocols.AEAD.SIV.hteToCMT1Break`,
  `Cslib.Crypto.Protocols.AEAD.SIV.hteCipher`: committing-AEAD predicates, experiments, collision
  extractor, and Hash-then-Encrypt transform.

## Main results

* `Cslib.Crypto.Protocols.AEAD.SIV.correct_sivCipher`,
  `Cslib.Crypto.Protocols.AEAD.SIV.correct_singleKeySIVCipher`,
  `Cslib.Crypto.Protocols.AEAD.SIV.decrypt_sivCipher_eq_some_iff_encrypt`,
  `Cslib.Crypto.Protocols.AEAD.SIV.decrypt_singleKeySIVCipher_eq_some_iff_encrypt`: SIV
  correctness and exact decrypt-iff-encrypt characterizations.
* `Cslib.Crypto.Protocols.AEAD.SIV.isQueryBounded_sivCPAToPRF`,
  `Cslib.Crypto.Protocols.AEAD.SIV.isQueryBounded_sivCPAToIV`,
  `Cslib.Crypto.Protocols.AEAD.SIV.isQueryBounded_sivIntCtxtToPRF`: exact query bounds for the
  three reductions.
* `Cslib.Crypto.Protocols.AEAD.SIV.mraeCPAAdvantage_sivCipher_le`: concrete MRAE-CPA reduction.
* `Cslib.Crypto.Protocols.AEAD.SIV.mraeIntCtxtAdvantage_sivCipher_le`: concrete single-forgery MRAE
  INT-CTXT reduction.
* `Cslib.Crypto.Protocols.AEAD.SIV.isCMT4Break_iff_ne_claim`,
  `Cslib.Crypto.Protocols.AEAD.SIV.sivCipher_cmt4_extract`,
  `Cslib.Crypto.Protocols.AEAD.SIV.singleKeySIVCipher_cmt4_extract`,
  `Cslib.Crypto.Protocols.AEAD.SIV.singleKeySIVCipher_twoStage_cmt2_extract`,
  `Cslib.Crypto.Protocols.AEAD.SIV.singleKeySIVCipher_twoStage_cmt1_extract`,
  `Cslib.Crypto.Protocols.AEAD.SIV.succProbability_cmt1Experiment_le_twoStage_collision`,
  `Cslib.Crypto.Protocols.AEAD.SIV.succProbability_cmt4Experiment_le_collision`,
  `Cslib.Crypto.Protocols.AEAD.SIV.correct_hteCipher`,
  `Cslib.Crypto.Protocols.AEAD.SIV.hteCipher_cmt4_extract`,
  `Cslib.Crypto.Protocols.AEAD.SIV.succProbability_cmt4Experiment_hteCipher_le`: committing-AEAD
  collision extractions and Hash-then-Encrypt `CMT-1` to `CMT-4` lifting.

## References

* [P. Rogaway and T. Shrimpton, *A Provable-Security Treatment of the Key-Wrap Problem*,
  EUROCRYPT 2006][RogawayShrimpton2006], Sections 3–5 (DAE/MRAE definitions and SIV composition,
  Theorems 2–3; full version ePrint 2006/221).
* [M. Bellare and V. T. Hoang, *Efficient Schemes for Committing Authenticated Encryption*,
  EUROCRYPT 2022][BellareHoang2022], Sections 3 & 5 (`CMT-1`/`CMT-4` definitions and the
  Hash-then-Encrypt `HtE` transform; full version ePrint 2022/268).
* [S. Lucas, *ChaCha20-Poly1305-SIV*, C2SP v0.0.1][C2SPChaCha20Poly1305SIV]: motivates generic
  SIV misuse resistance, two-stage key commitment (`CMT-1` / `CMT-2`), and Hash-then-Encrypt.
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.SIV

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Domain structures -/

/-- A `(nonce, ad, msg)` input triple authenticated by a synthetic-IV function `s2v`. -/
structure SIVInput (N D M : Type) where
  /-- Nonce input. -/
  nonce : N
  /-- Associated data input. -/
  ad : D
  /-- Plaintext message input. -/
  msg : M
  deriving DecidableEq

/-- Equivalence between `SIVInput N D M` and nested products, used for `Fintype`. -/
@[expose] def sivInputEquiv {N D M : Type} : SIVInput N D M ≃ N × D × M where
  toFun inp := (inp.nonce, inp.ad, inp.msg)
  invFun
    | (n, d, m) => ⟨n, d, m⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {N D M : Type} [Fintype N] [Fintype D] [Fintype M] : Fintype (SIVInput N D M) :=
  Fintype.ofEquiv (N × D × M) sivInputEquiv.symm

/-- A left-or-right chosen-plaintext query in the MRAE-CPA experiment. -/
structure MRAEQuery (M D N : Type) where
  /-- Left-or-right challenge message pair. -/
  pair : MessagePair M
  /-- Associated data. -/
  ad : D
  /-- Nonce (may repeat across queries). -/
  nonce : N

/-- State of the MRAE-CPA challenger: admissibility flag and lists of previously queried
`(nonce, ad, msg)` triples on the left and right sides. -/
structure MRAECPAState (N D M : Type) where
  /-- `true` while all queries so far have been admissible and non-repeating on both sides. -/
  ok : Bool
  /-- `(nonce, ad, msg₀)` triples queried so far. -/
  seenLeft : List (SIVInput N D M)
  /-- `(nonce, ad, msg₁)` triples queried so far. -/
  seenRight : List (SIVInput N D M)
  deriving DecidableEq

/-- An encryption query in the MRAE ciphertext-integrity experiment. -/
structure MRAEEncQuery (M D N : Type) where
  /-- Plaintext message to encrypt. -/
  msg : M
  /-- Associated data. -/
  ad : D
  /-- Nonce (may repeat arbitrarily). -/
  nonce : N
  deriving DecidableEq

/-- A forgery attempt output by an MRAE ciphertext-integrity adversary. -/
structure MRAEForgery (D C N : Type) where
  /-- Candidate ciphertext. -/
  ciphertext : C
  /-- Associated data. -/
  ad : D
  /-- Nonce. -/
  nonce : N
  deriving DecidableEq

/-- A recorded encryption transcript entry `(nonce, ad, ciphertext)` in MRAE INT-CTXT. -/
structure MRAERecord (N D C : Type) where
  /-- Nonce used in the encryption query. -/
  nonce : N
  /-- Associated data used in the encryption query. -/
  ad : D
  /-- Resulting ciphertext. -/
  ciphertext : C
  deriving DecidableEq

/-- A `(key, nonce, ad)` opening context in committing-AEAD games. -/
@[ext] structure CMTClaim (K N D : Type) where
  /-- Secret key. -/
  key : K
  /-- Nonce. -/
  nonce : N
  /-- Associated data. -/
  ad : D
  deriving DecidableEq

/-- A candidate commitment break: two opening contexts and a shared ciphertext. -/
structure CMTBreak (K N D C : Type) where
  /-- First opening context. -/
  left : CMTClaim K N D
  /-- Second opening context. -/
  right : CMTClaim K N D
  /-- Shared ciphertext claimed to decrypt under both contexts. -/
  ciphertext : C
  deriving DecidableEq

/-! ### Section 1: Generic Synthetic-IV (`SIV`) constructions -/

section Construction

variable {K K₁ K₂ M D T C' N : Type}

/-- Generic key-split Synthetic-IV (`SIV`) authenticated encryption built directly on
`Cslib.Crypto.NonceCipher`. Given a tag/synthetic-IV function `s2v : K₁ → SIVInput N D M → T` and
an IV-based encryption/decryption pair `(enc, dec)` under independent key `k₂ : K₂`:
* `encrypt (k₁, k₂) m d n` computes `t := s2v k₁ ⟨n, d, m⟩` and outputs `(t, enc k₂ t m)`;
* `decrypt (k₁, k₂) (t, c') d n` computes `m := dec k₂ t c'` and returns `some m` iff
  `s2v k₁ ⟨n, d, m⟩ = t`. -/
@[expose] def sivCipher [DecidableEq T]
    (s2v : K₁ → SIVInput N D M → T) (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M) :
    NonceCipher (K₁ × K₂) M D (T × C') N where
  encrypt k m d n :=
    let t := s2v k.1 ⟨n, d, m⟩
    (t, enc k.2 t m)
  decrypt k c d n :=
    let m := dec k.2 c.1 c.2
    if s2v k.1 ⟨n, d, m⟩ = c.1 then some m else none

/-- Single-key Synthetic-IV (`SIV`) cipher where `enc` and `dec` may also depend on the nonce `n`
(supporting per-nonce subkey derivation such as `ChaCha20-Poly1305-SIV`). -/
@[expose] def singleKeySIVCipher [DecidableEq T]
    (s2v : K → SIVInput N D M → T) (enc : K → N → T → M → C') (dec : K → N → T → C' → M) :
    NonceCipher K M D (T × C') N where
  encrypt k m d n :=
    let t := s2v k ⟨n, d, m⟩
    (t, enc k n t m)
  decrypt k c d n :=
    let m := dec k n c.1 c.2
    if s2v k ⟨n, d, m⟩ = c.1 then some m else none

/-- `sivCipher` decryption succeeds with `some m` iff `dec k₂ t c' = m` and `s2v` reproduces `t`. -/
@[simp, scoped grind =]
theorem decrypt_sivCipher_eq_some_iff [DecidableEq T]
    (s2v : K₁ → SIVInput N D M → T) (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M)
    (k : K₁ × K₂) (c : T × C') (d : D) (n : N) (m : M) :
    (sivCipher s2v enc dec).decrypt k c d n = some m ↔
      dec k.2 c.1 c.2 = m ∧ s2v k.1 ⟨n, d, m⟩ = c.1 := by
  simp only [sivCipher]
  split_ifs with h
  · constructor
    · intro hm
      have hm' := Option.some.inj hm
      exact ⟨hm', hm' ▸ h⟩
    · rintro ⟨rfl, _⟩
      rfl
  · constructor
    · intro hm
      cases hm
    · rintro ⟨rfl, hm⟩
      exact (h hm).elim

/-- `singleKeySIVCipher` decryption succeeds with `some m` iff `dec k n t c' = m` and `s2v`
reproduces `t`. -/
@[simp, scoped grind =]
theorem decrypt_singleKeySIVCipher_eq_some_iff [DecidableEq T]
    (s2v : K → SIVInput N D M → T) (enc : K → N → T → M → C') (dec : K → N → T → C' → M)
    (k : K) (c : T × C') (d : D) (n : N) (m : M) :
    (singleKeySIVCipher s2v enc dec).decrypt k c d n = some m ↔
      dec k n c.1 c.2 = m ∧ s2v k ⟨n, d, m⟩ = c.1 := by
  simp only [singleKeySIVCipher]
  split_ifs with h
  · constructor
    · intro hm
      have hm' := Option.some.inj hm
      exact ⟨hm', hm' ▸ h⟩
    · rintro ⟨rfl, _⟩
      rfl
  · constructor
    · intro hm
      cases hm
    · rintro ⟨rfl, hm⟩
      exact (h hm).elim

/-- **Correctness of `sivCipher`**: decryption inverts encryption whenever `dec` left-inverts
`enc`. -/
theorem correct_sivCipher [DecidableEq T]
    (s2v : K₁ → SIVInput N D M → T) (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M)
    (hinv : ∀ k₂ t m, dec k₂ t (enc k₂ t m) = m) :
    (sivCipher s2v enc dec).Correct := by
  intro k m d n
  simp [sivCipher, hinv]

/-- **Correctness of `singleKeySIVCipher`**: decryption inverts encryption whenever `dec`
left-inverts `enc`. -/
theorem correct_singleKeySIVCipher [DecidableEq T]
    (s2v : K → SIVInput N D M → T) (enc : K → N → T → M → C') (dec : K → N → T → C' → M)
    (hinv : ∀ k n t m, dec k n t (enc k n t m) = m) :
    (singleKeySIVCipher s2v enc dec).Correct := by
  intro k m d n
  simp [singleKeySIVCipher, hinv]

/-- When `enc k₂ t` and `dec k₂ t` are mutual inverses, `sivCipher.decrypt` accepts `c` as `some m`
iff `sivCipher.encrypt` maps `m` to `c`. -/
theorem decrypt_sivCipher_eq_some_iff_encrypt [DecidableEq T]
    (s2v : K₁ → SIVInput N D M → T) (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M)
    (hinv : ∀ k₂ t m, dec k₂ t (enc k₂ t m) = m)
    (hright : ∀ k₂ t c', enc k₂ t (dec k₂ t c') = c')
    (k : K₁ × K₂) (c : T × C') (d : D) (n : N) (m : M) :
    (sivCipher s2v enc dec).decrypt k c d n = some m ↔
      (sivCipher s2v enc dec).encrypt k m d n = c := by
  rw [decrypt_sivCipher_eq_some_iff]
  rcases c with ⟨t, c'⟩
  constructor
  · rintro ⟨rfl, ht⟩
    simp [sivCipher, ht, hright]
  · intro h
    simp only [sivCipher, Prod.mk.injEq] at h
    exact ⟨by rw [← h.2, ← h.1, hinv], h.1⟩

/-- When `enc k n t` and `dec k n t` are mutual inverses, `singleKeySIVCipher.decrypt` accepts `c`
as `some m` iff `singleKeySIVCipher.encrypt` maps `m` to `c`. -/
theorem decrypt_singleKeySIVCipher_eq_some_iff_encrypt [DecidableEq T]
    (s2v : K → SIVInput N D M → T) (enc : K → N → T → M → C') (dec : K → N → T → C' → M)
    (hinv : ∀ k n t m, dec k n t (enc k n t m) = m)
    (hright : ∀ k n t c', enc k n t (dec k n t c') = c')
    (k : K) (c : T × C') (d : D) (n : N) (m : M) :
    (singleKeySIVCipher s2v enc dec).decrypt k c d n = some m ↔
      (singleKeySIVCipher s2v enc dec).encrypt k m d n = c := by
  rw [decrypt_singleKeySIVCipher_eq_some_iff]
  rcases c with ⟨t, c'⟩
  constructor
  · rintro ⟨rfl, ht⟩
    simp [singleKeySIVCipher, ht, hright]
  · intro h
    simp only [singleKeySIVCipher, Prod.mk.injEq] at h
    exact ⟨by rw [← h.2, ← h.1, hinv], h.1⟩

/-- Sample an independent key pair `(k₁, k₂)` from `sampleK₁` and `sampleK₂`. -/
@[expose] def pairKeyGen (sampleK₁ : ProbComp K₁) (sampleK₂ : ProbComp K₂) :
    ProbComp (K₁ × K₂) := do
  let k₁ ← sampleK₁
  let k₂ ← sampleK₂
  pure (k₁, k₂)

end Construction

/-! ### Shared stateful PRF-handler evaluation helper -/

private theorem eval_interpret_prf_handler {Q R Q' R' S α : Type}
    (handler : Q → StateT S (ProbOracleComp (fun _ : Q' => R')) R)
    (f : Q' → R') (oracle : Q → StateT S PMF R)
    (hstep : ∀ q st,
      (ProbOracleComp.runWith (fun x (u : Unit) => (PMF.pure (f x)).map (·, u))
        ((handler q).run st) ()).map (fun x => (x.1.1, x.1.2)) = oracle q st)
    (A : ProbOracleComp (fun _ : Q => R) α) (init : S) :
    OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (f x))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          handler) A).run init) =
      ProbOracleComp.runWith oracle A init := by
  have hmem :
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (f x))
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            handler) A).run init) =
      (ProbOracleComp.runWith (fun x (u : Unit) => (PMF.pure (f x)).map (·, u))
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            handler) A).run init) ()).map Prod.fst := by
    rw [ProbOracleComp.runWith_memoryless, PMF.map_comp]
    simp only [OracleComp.evalWith_eq_interpret, Function.comp_def]
    exact (PMF.map_id _).symm
  have hrun := ProbOracleComp.runWith_run_interpret handler
    (fun x (u : Unit) => (PMF.pure (f x)).map (·, u)) A init ()
  have hsim := ProbOracleComp.runWith_map_state
    (fun q (st : S × Unit) =>
      (ProbOracleComp.runWith (fun x (u : Unit) => (PMF.pure (f x)).map (·, u))
        ((handler q).run st.1) st.2).map fun ⟨⟨a, s'⟩, u⟩ => (a, s', u))
    oracle Prod.fst
    (fun q ⟨st, ⟨⟩⟩ => by
      simpa only [PMF.map_comp, Function.comp_def] using hstep q st)
    A (init, ())
  rw [hmem, hrun, PMF.map_comp]
  simpa only [Function.comp_def] using hsim

/-! ### Section 2: Misuse-resistant IND-CPA (MRAE-CPA) and IV-CPA -/

section MRAECPA

variable {K K₁ K₂ M D C C' T N : Type}

/-- An adaptive adversary against the MRAE-CPA experiment. -/
abbrev MRAECPAAdversary (M D C N : Type) :=
  ProbOracleComp (fun _ : MRAEQuery M D N => Option C) Bool

/-- An adaptive adversary against the random-IV CPA experiment. -/
abbrev IVCPAAdversary (M C' T : Type) :=
  ProbOracleComp (fun _ : MessagePair M => Option (T × C')) Bool

/-- Admissibility check for one MRAE-CPA query `q` in state `st`: both messages satisfy `valid`,
the nonce satisfies `validNonce`, and neither `(nonce, ad, msg₀)` nor `(nonce, ad, msg₁)` has been
queried previously on its respective side. Arbitrary nonce reuse is permitted. -/
@[expose] def mraeCPAAdmissible [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (valid : M → M → Bool) (validNonce : N → Bool)
    (q : MRAEQuery M D N) (st : MRAECPAState N D M) : Bool :=
  st.ok && valid q.pair.msg₀ q.pair.msg₁ && validNonce q.nonce &&
    decide (⟨q.nonce, q.ad, q.pair.msg₀⟩ ∉ st.seenLeft) &&
    decide (⟨q.nonce, q.ad, q.pair.msg₁⟩ ∉ st.seenRight)

/-- Advance `MRAECPAState` after an admissible query `q`. -/
@[expose] def mraeCPAStateStep (q : MRAEQuery M D N) (st : MRAECPAState N D M) :
    MRAECPAState N D M :=
  ⟨true, ⟨q.nonce, q.ad, q.pair.msg₀⟩ :: st.seenLeft,
    ⟨q.nonce, q.ad, q.pair.msg₁⟩ :: st.seenRight⟩

/-- Stateful left-or-right MRAE-CPA challenger oracle on `NonceCipher`. Allows arbitrary nonce
reuse and rejects only inadmissible pairs/nonces or repeated `(nonce, ad, msg₀)` /
`(nonce, ad, msg₁)` queries on either side (totalized via `ok := false` independently of `b`). -/
@[expose] def mraeCPAOracle [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (E : NonceCipher K M D C N) (valid : M → M → Bool) (validNonce : N → Bool)
    (k : K) (b : Bool) (q : MRAEQuery M D N) :
    StateT (MRAECPAState N D M) ProbComp (Option C) :=
  fun st =>
    if mraeCPAAdmissible valid validNonce q st then
      pure (some (E.encrypt k (q.pair.select b) q.ad q.nonce), mraeCPAStateStep q st)
    else
      pure (none, ⟨false, st.seenLeft, st.seenRight⟩)

/-- Misuse-resistant left-or-right IND-CPA experiment for a `NonceCipher`. -/
@[expose] def mraeCPAExperiment [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (valid : M → M → Bool) (validNonce : N → Bool)
    (A : MRAECPAAdversary M D C N) (b : Bool) : ProbComp Bool := do
  let k ← sampleKey
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (mraeCPAOracle E valid validNonce k b)) A).run ⟨true, [], []⟩
  return (st.ok && guess)

/-- Distinguishing advantage of `A` in `mraeCPAExperiment`. -/
noncomputable abbrev mraeCPAAdvantage [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (valid : M → M → Bool) (validNonce : N → Bool)
    (A : MRAECPAAdversary M D C N) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval (mraeCPAExperiment E sampleKey valid validNonce A false))
    (ProbComp.eval (mraeCPAExperiment E sampleKey valid validNonce A true))

/-- Random-IV left-or-right CPA oracle for an IV-based encryption function `enc : K₂ → T → M → C'`:
on each admissible message pair, draws a fresh uniform `t ← T` and returns
`some (t, enc k₂ t (pair.select b))`. -/
@[expose] noncomputable def ivCPAOracle [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (valid : M → M → Bool) (k₂ : K₂) (b : Bool)
    (pair : MessagePair M) : StateT Bool ProbComp (Option (T × C')) :=
  fun ok =>
    if ok && valid pair.msg₀ pair.msg₁ then do
      let t ← ProbComp.uniform T
      pure (some (t, enc k₂ t (pair.select b)), true)
    else
      pure (none, false)

/-- Random-IV left-or-right CPA experiment for `enc : K₂ → T → M → C'`. -/
@[expose] noncomputable def ivCPAExperiment [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (sampleK₂ : ProbComp K₂) (valid : M → M → Bool)
    (A : IVCPAAdversary M C' T) (b : Bool) : ProbComp Bool := do
  let k₂ ← sampleK₂
  let (guess, ok) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (ivCPAOracle enc valid k₂ b)) A).run true
  return (ok && guess)

/-- Distinguishing advantage of `A` in `ivCPAExperiment`. -/
noncomputable abbrev ivCPAAdvantage [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (sampleK₂ : ProbComp K₂) (valid : M → M → Bool)
    (A : IVCPAAdversary M C' T) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval (ivCPAExperiment enc sampleK₂ valid A false))
    (ProbComp.eval (ivCPAExperiment enc sampleK₂ valid A true))

/-- Handler for `sivCPAToPRF`: simulates `mraeCPAOracle` using an external PRF oracle for `s2v`
and a locally sampled encryption key `k₂`. -/
@[expose] def sivCPAToPRFHandler [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (enc : K₂ → T → M → C') (valid : M → M → Bool) (validNonce : N → Bool)
    (k₂ : K₂) (b : Bool) (q : MRAEQuery M D N) :
    StateT (MRAECPAState N D M) (ProbOracleComp (fun _ : SIVInput N D M => T))
      (Option (T × C')) :=
  fun st =>
    if mraeCPAAdmissible valid validNonce q st then do
      let m := q.pair.select b
      let t ← ProbOracleComp.query ⟨q.nonce, q.ad, m⟩
      pure (some (t, enc k₂ t m), mraeCPAStateStep q st)
    else
      pure (none, ⟨false, st.seenLeft, st.seenRight⟩)

/-- Explicit PRF reduction from MRAE-CPA of `sivCipher` to PRF security of `s2v` at challenge bit
`b`. -/
@[expose] def sivCPAToPRF [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (enc : K₂ → T → M → C') (sampleK₂ : ProbComp K₂)
    (valid : M → M → Bool) (validNonce : N → Bool) (b : Bool)
    (A : MRAECPAAdversary M D (T × C') N) :
    ProbOracleComp (fun _ : SIVInput N D M => T) Bool := do
  let k₂ ← ProbOracleComp.sample sampleK₂
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (sivCPAToPRFHandler enc valid validNonce k₂ b)) A).run ⟨true, [], []⟩
  return (st.ok && guess)

/-- Handler for `sivCPAToIV`: enforces MRAE-CPA admissibility and non-repetition on `(n, d, m)`
locally and forwards each admissible message pair to the random-IV CPA oracle. -/
@[expose] def sivCPAToIVHandler [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (valid : M → M → Bool) (validNonce : N → Bool) (q : MRAEQuery M D N) :
    StateT (MRAECPAState N D M) (ProbOracleComp (fun _ : MessagePair M => Option (T × C')))
      (Option (T × C')) :=
  fun st =>
    if mraeCPAAdmissible valid validNonce q st then do
      let reply ← ProbOracleComp.query q.pair
      pure (reply, mraeCPAStateStep q st)
    else
      pure (none, ⟨false, st.seenLeft, st.seenRight⟩)

/-- Explicit IV-CPA reduction from MRAE-CPA of `sivCipher` (with idealized `s2v`) to random-IV CPA
security of `enc`. -/
@[expose] def sivCPAToIV [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (valid : M → M → Bool) (validNonce : N → Bool)
    (A : MRAECPAAdversary M D (T × C') N) :
    ProbOracleComp (fun _ : MessagePair M => Option (T × C')) Bool := do
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (sivCPAToIVHandler valid validNonce)) A).run ⟨true, [], []⟩
  return (st.ok && guess)

/-- `sivCPAToPRF` issues at most one PRF query per MRAE-CPA query of `A`. -/
theorem isQueryBounded_sivCPAToPRF [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (enc : K₂ → T → M → C') (sampleK₂ : ProbComp K₂)
    (valid : M → M → Bool) (validNonce : N → Bool) (b : Bool)
    {A : MRAECPAAdversary M D (T × C') N} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (sivCPAToPRF enc sampleK₂ valid validNonce b A).IsQueryBounded Q := by
  refine ProbOracleComp.isCostBounded_sample_bind fun k₂ => ?_
  refine (ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) (fun q st => ?_)
    hQ (MRAECPAState.mk true [] [])).bind_pure
  dsimp only [StateT.run, sivCPAToPRFHandler]
  split_ifs
  · exact ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0
  · exact .pure _ 1

/-- `sivCPAToIV` issues at most one IV-CPA query per MRAE-CPA query of `A`. -/
theorem isQueryBounded_sivCPAToIV [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (valid : M → M → Bool) (validNonce : N → Bool)
    {A : MRAECPAAdversary M D (T × C') N} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (sivCPAToIV valid validNonce A).IsQueryBounded Q := by
  refine (ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) (fun q st => ?_)
    hQ (MRAECPAState.mk true [] [])).bind_pure
  dsimp only [StateT.run, sivCPAToIVHandler]
  split_ifs
  · exact ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0
  · exact .pure _ 1

private theorem eval_mraeCPAExperiment [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (valid : M → M → Bool) (validNonce : N → Bool)
    (A : MRAECPAAdversary M D C N) (b : Bool) :
    ProbComp.eval (mraeCPAExperiment E sampleKey valid validNonce A b) =
      (ProbComp.eval sampleKey).bind fun k =>
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval (mraeCPAOracle E valid validNonce k b q st))
          A ⟨true, [], []⟩).map fun (guess, st) => st.ok && guess := by
  simp only [mraeCPAExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind (ProbComp.eval sampleKey)) (funext fun k => ?_)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map]
  rfl

/-- In `PRF.realExperiment s2v`, `sivCPAToPRF` reproduces `mraeCPAExperiment` for `sivCipher`
identically. -/
theorem eval_realExperiment_sivCPAToPRF
    [Fintype K₁] [Nonempty K₁] [DecidableEq N] [DecidableEq D] [DecidableEq M] [DecidableEq T]
    (s2v : K₁ → SIVInput N D M → T) (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M)
    (sampleK₂ : ProbComp K₂) (valid : M → M → Bool) (validNonce : N → Bool) (b : Bool)
    (A : MRAECPAAdversary M D (T × C') N) :
    ProbComp.eval (PRF.realExperiment s2v (sivCPAToPRF enc sampleK₂ valid validNonce b A)) =
      ProbComp.eval (mraeCPAExperiment (sivCipher s2v enc dec)
        (pairKeyGen (ProbComp.uniform K₁) sampleK₂) valid validNonce A b) := by
  rw [PRF.eval_realExperiment, eval_mraeCPAExperiment]
  simp only [sivCPAToPRF, pairKeyGen, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, interp_norm]
  refine congrArg (PMF.bind (PMF.uniformOfFintype K₁)) (funext fun k₁ => ?_)
  refine congrArg (PMF.bind (ProbComp.eval sampleK₂)) (funext fun k₂ => ?_)
  rw [eval_interpret_prf_handler _ _
    (fun q st => ProbComp.eval
      (mraeCPAOracle (sivCipher s2v enc dec) valid validNonce (k₁, k₂) b q st))
    (fun q st => by
      dsimp only [StateT.run, sivCPAToPRFHandler, mraeCPAOracle, sivCipher]
      split_ifs <;> simp [runWith_norm, pmf_norm])]
  rfl

private def cpaCacheInv {N D M T : Type} (b : Bool)
    (st : MRAECPAState N D M × List (SIVInput N D M × T)) : Prop :=
  ∀ x ∈ st.2.map Prod.fst, x ∈ if b then st.1.seenRight else st.1.seenLeft

private noncomputable def cpaIdealOracle
    [DecidableEq N] [DecidableEq D] [DecidableEq M] [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (valid : M → M → Bool) (validNonce : N → Bool)
    (k₂ : K₂) (b : Bool) (q : MRAEQuery M D N) :
    StateT (MRAECPAState N D M × List (SIVInput N D M × T)) PMF (Option (T × C')) :=
  fun st =>
    (ProbOracleComp.runWith
      (memoize fun _ : SIVInput N D M => PMF.uniformOfFintype T)
      ((sivCPAToPRFHandler enc valid validNonce k₂ b q).run st.1) st.2).map
      fun ⟨⟨a, s'⟩, c'⟩ => (a, s', c')

private noncomputable def cpaIVOracle
    [DecidableEq N] [DecidableEq D] [DecidableEq M] [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (valid : M → M → Bool) (validNonce : N → Bool)
    (k₂ : K₂) (b : Bool) (q : MRAEQuery M D N) :
    StateT (MRAECPAState N D M × Bool) PMF (Option (T × C')) :=
  fun st =>
    (ProbOracleComp.runWith
      (fun p ok => ProbComp.eval (ivCPAOracle enc valid k₂ b p ok))
      ((sivCPAToIVHandler valid validNonce q).run st.1) st.2).map
      fun ⟨⟨a, s'⟩, ok'⟩ => (a, s', ok')

private theorem sivCPAToPRF_ideal_step
    [DecidableEq N] [DecidableEq D] [DecidableEq M] [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (valid : M → M → Bool) (validNonce : N → Bool)
    (k₂ : K₂) (b : Bool) (q : MRAEQuery M D N)
    (st : MRAECPAState N D M × List (SIVInput N D M × T))
    (hinv : cpaCacheInv b st) :
    (cpaIdealOracle enc valid validNonce k₂ b q st).map (fun (a, s') => (a, (s'.1, true))) =
      cpaIVOracle enc valid validNonce k₂ b q (st.1, true) := by
  dsimp only [cpaIdealOracle, cpaIVOracle, StateT.run, sivCPAToPRFHandler, sivCPAToIVHandler]
  by_cases hadm : mraeCPAAdmissible valid validNonce q st.1 = true
  · simp only [hadm, ↓reduceIte]
    have hv : valid q.pair.msg₀ q.pair.msg₁ = true := by
      simp only [mraeCPAAdmissible, Bool.and_eq_true] at hadm
      exact hadm.1.1.1.2
    have hfresh : ⟨q.nonce, q.ad, q.pair.select b⟩ ∉
        (if b then st.1.seenRight else st.1.seenLeft) := by
      simp only [mraeCPAAdmissible, Bool.and_eq_true, decide_eq_true_eq] at hadm
      cases b <;> [exact hadm.1.2; exact hadm.2]
    have hnone : st.2.lookup ⟨q.nonce, q.ad, q.pair.select b⟩ = none := by
      rw [List.lookup_eq_none_iff]
      intro e he
      exact bne_iff_ne.mpr fun hkey =>
        hfresh (hinv _ (List.mem_map.mpr ⟨e, he, hkey.symm⟩))
    simp only [runWith_norm, pmf_norm, memoize_of_none _ _ _ hnone, ivCPAOracle,
      Bool.true_and, hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  · simp only [hadm, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]

private theorem sivCPAToPRF_ideal_preserve
    [DecidableEq N] [DecidableEq D] [DecidableEq M] [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (valid : M → M → Bool) (validNonce : N → Bool)
    (k₂ : K₂) (b : Bool) (q : MRAEQuery M D N)
    (st : MRAECPAState N D M × List (SIVInput N D M × T)) (hinv : cpaCacheInv b st)
    (a : Option (T × C')) (st' : MRAECPAState N D M × List (SIVInput N D M × T))
    (hmem : (a, st') ∈ (cpaIdealOracle enc valid validNonce k₂ b q st).support) :
    cpaCacheInv b st' := by
  dsimp only [cpaIdealOracle, StateT.run, sivCPAToPRFHandler] at hmem
  by_cases hadm : mraeCPAAdmissible valid validNonce q st.1 = true
  · simp only [hadm, ↓reduceIte, runWith_norm, pmf_norm] at hmem
    cases hlk : st.2.lookup ⟨q.nonce, q.ad, q.pair.select b⟩ with
    | some t =>
      simp only [memoize_of_some _ _ _ _ hlk, pmf_norm, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩
      intro x hx
      cases b <;> exact List.mem_cons_of_mem _ (hinv x hx)
    | none =>
      simp only [memoize_of_none _ _ _ hlk, pmf_norm, PMF.mem_support_bind_iff,
        PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨t, _, _, rfl⟩
      intro x hx
      simp only [List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · cases b <;> exact List.mem_cons_self
      · cases b <;> exact List.mem_cons_of_mem _ (hinv x hx)
  · simp only [hadm, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm,
      PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    exact hinv

/-- **Exact ideal-PRF to random-IV equivalence**: in `PRF.idealExperiment`, every admissible
MRAE-CPA query evaluates the random function at a fresh `(nonce, ad, msg)` triple, so
`sivCPAToPRF` has the exact same output distribution as `ivCPAExperiment` on `sivCPAToIV`. -/
theorem eval_idealExperiment_sivCPAToPRF
    [Fintype N] [DecidableEq N] [Fintype D] [DecidableEq D] [Fintype M] [DecidableEq M]
    [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (sampleK₂ : ProbComp K₂)
    (valid : M → M → Bool) (validNonce : N → Bool) (b : Bool)
    (A : MRAECPAAdversary M D (T × C') N) :
    ProbComp.eval (PRF.idealExperiment (sivCPAToPRF enc sampleK₂ valid validNonce b A)) =
      ProbComp.eval (ivCPAExperiment enc sampleK₂ valid (sivCPAToIV valid validNonce A) b) := by
  rw [PRF.eval_idealExperiment_eq_runWith_memoize]
  simp only [sivCPAToPRF, ivCPAExperiment, sivCPAToIV, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
  refine congrArg (PMF.bind (ProbComp.eval sampleK₂)) (funext fun k₂ => ?_)
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret]
  have hsim := ProbOracleComp.runWith_map_state_of_invariant
    (cpaIdealOracle enc valid validNonce k₂ b)
    (cpaIVOracle enc valid validNonce k₂ b)
    (fun st => (st.1, true)) (cpaCacheInv b)
    (sivCPAToPRF_ideal_preserve enc valid validNonce k₂ b)
    (sivCPAToPRF_ideal_step enc valid validNonce k₂ b)
    A (⟨true, [], []⟩, []) (fun _ hx => by simp at hx)
  have hpost := congrArg (PMF.map fun x : Bool × MRAECPAState N D M × Bool =>
    x.2.2 && (x.2.1.ok && x.1)) hsim
  simp only [PMF.map, runWith_norm, pmf_norm, Bool.true_and, Function.comp_def] at hpost ⊢
  exact hpost

/-- **Concrete MRAE-CPA security of `sivCipher`** (Rogaway–Shrimpton SIV paradigm): under arbitrary
nonce reuse (blocking only repeated `(nonce, ad, msg)` triples on either side), the MRAE-CPA
advantage of `sivCipher` is bounded by twice the PRF advantage of `s2v` plus the random-IV CPA
advantage of `enc`. -/
theorem mraeCPAAdvantage_sivCipher_le
    [Fintype K₁] [Nonempty K₁] [Fintype N] [DecidableEq N]
    [Fintype D] [DecidableEq D] [Fintype M] [DecidableEq M]
    [Fintype T] [Nonempty T] [DecidableEq T]
    (s2v : K₁ → SIVInput N D M → T) (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M)
    (sampleK₂ : ProbComp K₂) (valid : M → M → Bool) (validNonce : N → Bool)
    (A : MRAECPAAdversary M D (T × C') N) :
    mraeCPAAdvantage (sivCipher s2v enc dec) (pairKeyGen (ProbComp.uniform K₁) sampleK₂)
      valid validNonce A ≤
      PRF.advantage s2v (sivCPAToPRF enc sampleK₂ valid validNonce false A) +
      ivCPAAdvantage enc sampleK₂ valid (sivCPAToIV valid validNonce A) +
      PRF.advantage s2v (sivCPAToPRF enc sampleK₂ valid validNonce true A) := by
  let B₀ := sivCPAToPRF enc sampleK₂ valid validNonce false A
  let B₁ := sivCPAToPRF enc sampleK₂ valid validNonce true A
  have h0 := eval_realExperiment_sivCPAToPRF s2v enc dec sampleK₂ valid validNonce false A
  have h1 := eval_realExperiment_sivCPAToPRF s2v enc dec sampleK₂ valid validNonce true A
  have hi0 := eval_idealExperiment_sivCPAToPRF enc sampleK₂ valid validNonce false A
  have hi1 := eval_idealExperiment_sivCPAToPRF enc sampleK₂ valid validNonce true A
  rw [mraeCPAAdvantage, ← h0, ← h1, ivCPAAdvantage, ← hi0, ← hi1]
  game_trans [ProbComp.eval (PRF.idealExperiment B₀), ProbComp.eval (PRF.idealExperiment B₁)]
    using [le_rfl, le_rfl, (Game.advantage_comm _ _).le]

end MRAECPA

/-! ### Section 3: Misuse-resistant ciphertext integrity (MRAE INT-CTXT) -/

section MRAEIntCtxt

variable {K K₁ K₂ M D C C' T N : Type}

/-- An adaptive forger in the MRAE ciphertext-integrity experiment. -/
abbrev MRAEIntCtxtAdversary (M D C N : Type) :=
  ProbOracleComp (fun _ : MRAEEncQuery M D N => Option C) (MRAEForgery D C N)

/-- Misuse-allowing encryption oracle for MRAE INT-CTXT: encrypts every query with valid message
and nonce (allowing arbitrary nonce and message reuse) and logs `⟨nonce, ad, c⟩`. -/
@[expose] def mraeIntCtxtOracle
    (E : NonceCipher K M D C N) (validMsg : M → Bool) (validNonce : N → Bool)
    (k : K) (q : MRAEEncQuery M D N) :
    StateT (List (MRAERecord N D C)) ProbComp (Option C) :=
  fun log =>
    if validMsg q.msg && validNonce q.nonce then
      let c := E.encrypt k q.msg q.ad q.nonce
      pure (some c, ⟨q.nonce, q.ad, c⟩ :: log)
    else
      pure (none, log)

/-- Single-forgery misuse-resistant ciphertext-integrity experiment: sample `k ← sampleKey`, run
`A` against `mraeIntCtxtOracle` (arbitrary adaptive encryption queries with nonce reuse, no
decryption oracle), and accept iff the returned single forgery has a valid nonce, was not produced
by any encryption query, and decrypts successfully. This formalizes single-forgery MRAE INT-CTXT,
as distinguished from multi-verification-query (`q_V`-decryption-oracle) MRAE INT-CTXT. -/
@[expose] def mraeIntCtxtExperiment [DecidableEq N] [DecidableEq D] [DecidableEq C]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (A : MRAEIntCtxtAdversary M D C N) : ProbComp Bool := do
  let k ← sampleKey
  let (f, log) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (mraeIntCtxtOracle E validMsg validNonce k)) A).run []
  return (validNonce f.nonce && decide (⟨f.nonce, f.ad, f.ciphertext⟩ ∉ log) &&
    (E.decrypt k f.ciphertext f.ad f.nonce).isSome)

/-- Forgery success probability of `A` in `mraeIntCtxtExperiment`. -/
noncomputable abbrev mraeIntCtxtAdvantage [DecidableEq N] [DecidableEq D] [DecidableEq C]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (A : MRAEIntCtxtAdversary M D C N) : ℝ≥0 :=
  Game.succProbability (ProbComp.eval (mraeIntCtxtExperiment E sampleKey validMsg validNonce A))

/-- Handler for `sivIntCtxtToPRF`: answers each valid encryption query using the external PRF
oracle for `s2v` and locally sampled `k₂`, recording `⟨nonce, ad, (t, enc k₂ t msg)⟩`. -/
@[expose] def sivIntCtxtToPRFHandler
    (enc : K₂ → T → M → C') (validMsg : M → Bool) (validNonce : N → Bool)
    (k₂ : K₂) (q : MRAEEncQuery M D N) :
    StateT (List (MRAERecord N D (T × C'))) (ProbOracleComp (fun _ : SIVInput N D M => T))
      (Option (T × C')) :=
  fun log =>
    if validMsg q.msg && validNonce q.nonce then do
      let t ← ProbOracleComp.query ⟨q.nonce, q.ad, q.msg⟩
      let c := (t, enc k₂ t q.msg)
      pure (some c, ⟨q.nonce, q.ad, c⟩ :: log)
    else
      pure (none, log)

/-- Explicit PRF reduction from MRAE INT-CTXT of `sivCipher` to PRF security of `s2v`. Makes at
most `Q + 1` PRF queries when `A` makes at most `Q` encryption queries. -/
@[expose] def sivIntCtxtToPRF
    [DecidableEq N] [DecidableEq D] [DecidableEq T] [DecidableEq C']
    (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M) (sampleK₂ : ProbComp K₂)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (A : MRAEIntCtxtAdversary M D (T × C') N) :
    ProbOracleComp (fun _ : SIVInput N D M => T) Bool := do
  let k₂ ← ProbOracleComp.sample sampleK₂
  let (f, log) ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (sivIntCtxtToPRFHandler enc validMsg validNonce k₂)) A).run []
  if validNonce f.nonce && decide (⟨f.nonce, f.ad, f.ciphertext⟩ ∉ log) then do
    let m := dec k₂ f.ciphertext.1 f.ciphertext.2
    let tCheck ← ProbOracleComp.query ⟨f.nonce, f.ad, m⟩
    return decide (tCheck = f.ciphertext.1)
  else
    return false

/-- `sivIntCtxtToPRF` makes at most `Q + 1` PRF queries when `A` makes at most `Q` encryption
queries. -/
theorem isQueryBounded_sivIntCtxtToPRF
    [DecidableEq N] [DecidableEq D] [DecidableEq T] [DecidableEq C']
    (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M) (sampleK₂ : ProbComp K₂)
    (validMsg : M → Bool) (validNonce : N → Bool)
    {A : MRAEIntCtxtAdversary M D (T × C') N} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (sivIntCtxtToPRF enc dec sampleK₂ validMsg validNonce A).IsQueryBounded (Q + 1) := by
  refine ProbOracleComp.isCostBounded_sample_bind fun k₂ => ?_
  refine OracleComp.IsCostBounded.bind (n := Q) (m := 1) ?_ fun ⟨f, log⟩ => ?_
  · refine ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) (fun q log => ?_) hQ []
    dsimp only [StateT.run, sivIntCtxtToPRFHandler]
    split_ifs
    · exact ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0
    · exact .pure _ 1
  · dsimp only
    split_ifs
    · exact ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0
    · exact .pure _ 1

private theorem eval_mraeIntCtxtExperiment [DecidableEq N] [DecidableEq D] [DecidableEq C]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (A : MRAEIntCtxtAdversary M D C N) :
    ProbComp.eval (mraeIntCtxtExperiment E sampleKey validMsg validNonce A) =
      (ProbComp.eval sampleKey).bind fun k =>
        (ProbOracleComp.runWith
          (fun q log => ProbComp.eval (mraeIntCtxtOracle E validMsg validNonce k q log))
          A []).map fun (f, log) =>
            validNonce f.nonce && decide (⟨f.nonce, f.ad, f.ciphertext⟩ ∉ log) &&
              (E.decrypt k f.ciphertext f.ad f.nonce).isSome := by
  simp only [mraeIntCtxtExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind (ProbComp.eval sampleKey)) (funext fun k => ?_)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map]
  rfl

/-- In `PRF.realExperiment s2v`, `sivIntCtxtToPRF` reproduces `mraeIntCtxtExperiment` for
`sivCipher` identically. -/
theorem eval_realExperiment_sivIntCtxtToPRF
    [Fintype K₁] [Nonempty K₁] [DecidableEq N] [DecidableEq D] [DecidableEq T] [DecidableEq C']
    (s2v : K₁ → SIVInput N D M → T) (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M)
    (sampleK₂ : ProbComp K₂) (validMsg : M → Bool) (validNonce : N → Bool)
    (A : MRAEIntCtxtAdversary M D (T × C') N) :
    ProbComp.eval (PRF.realExperiment s2v (sivIntCtxtToPRF enc dec sampleK₂ validMsg validNonce A))
      = ProbComp.eval (mraeIntCtxtExperiment (sivCipher s2v enc dec)
        (pairKeyGen (ProbComp.uniform K₁) sampleK₂) validMsg validNonce A) := by
  rw [PRF.eval_realExperiment, eval_mraeIntCtxtExperiment]
  simp only [sivIntCtxtToPRF, pairKeyGen, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, interp_norm]
  refine congrArg (PMF.bind (PMF.uniformOfFintype K₁)) (funext fun k₁ => ?_)
  refine congrArg (PMF.bind (ProbComp.eval sampleK₂)) (funext fun k₂ => ?_)
  rw [eval_interpret_prf_handler _ _
    (fun q log => ProbComp.eval
      (mraeIntCtxtOracle (sivCipher s2v enc dec) validMsg validNonce (k₁, k₂) q log))
    (fun q log => by
      dsimp only [StateT.run, sivIntCtxtToPRFHandler, mraeIntCtxtOracle, sivCipher]
      split_ifs <;> simp [runWith_norm, pmf_norm]), PMF.map]
  refine congrArg (PMF.bind _) (funext fun ⟨f, log⟩ => ?_)
  by_cases hcond : (validNonce f.nonce && decide (⟨f.nonce, f.ad, f.ciphertext⟩ ∉ log)) = true
  · simp only [hcond, ↓reduceIte, Bool.true_and, interp_norm, pmf_norm, sivCipher]
    split_ifs with heq <;> simp [heq]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.false_and, interp_norm, pmf_norm]

private def intCtxtCacheInv [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (enc : K₂ → T → M → C') (k₂ : K₂)
    (st : List (MRAERecord N D (T × C')) × List (SIVInput N D M × T)) : Prop :=
  ∀ inp t, st.2.lookup inp = some t → ⟨inp.nonce, inp.ad, (t, enc k₂ t inp.msg)⟩ ∈ st.1

private noncomputable def intCtxtIdealOracle
    [DecidableEq N] [DecidableEq D] [DecidableEq M] [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (validMsg : M → Bool) (validNonce : N → Bool) (k₂ : K₂)
    (q : MRAEEncQuery M D N) :
    StateT (List (MRAERecord N D (T × C')) × List (SIVInput N D M × T)) PMF (Option (T × C')) :=
  fun st =>
    (ProbOracleComp.runWith
      (memoize fun _ : SIVInput N D M => PMF.uniformOfFintype T)
      ((sivIntCtxtToPRFHandler enc validMsg validNonce k₂ q).run st.1) st.2).map
      fun ⟨⟨a, l'⟩, c'⟩ => (a, l', c')

private theorem intCtxtCacheInv_preserve
    [DecidableEq N] [DecidableEq D] [DecidableEq M] [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (validMsg : M → Bool) (validNonce : N → Bool) (k₂ : K₂)
    (q : MRAEEncQuery M D N)
    (st : List (MRAERecord N D (T × C')) × List (SIVInput N D M × T))
    (hinv : intCtxtCacheInv enc k₂ st)
    (a : Option (T × C')) (st' : List (MRAERecord N D (T × C')) × List (SIVInput N D M × T))
    (hmem : (a, st') ∈ (intCtxtIdealOracle enc validMsg validNonce k₂ q st).support) :
    intCtxtCacheInv enc k₂ st' := by
  dsimp only [intCtxtIdealOracle, StateT.run, sivIntCtxtToPRFHandler] at hmem
  by_cases hv : (validMsg q.msg && validNonce q.nonce) = true
  · simp only [hv, ↓reduceIte, runWith_norm, pmf_norm] at hmem
    cases hlk : st.2.lookup ⟨q.nonce, q.ad, q.msg⟩ with
    | some t =>
      simp only [memoize_of_some _ _ _ _ hlk, pmf_norm, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩
      intro inp t' h'
      exact List.mem_cons_of_mem _ (hinv inp t' h')
    | none =>
      simp only [memoize_of_none _ _ _ hlk, pmf_norm, PMF.mem_support_bind_iff,
        PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨t, _, _, rfl⟩
      intro inp t' h'
      by_cases hinp : inp = ⟨q.nonce, q.ad, q.msg⟩
      · subst hinp
        simp only [List.lookup_cons_self, Option.some.injEq] at h'
        subst h'
        exact List.mem_cons_self
      · have hbe : (inp == ⟨q.nonce, q.ad, q.msg⟩) = false := beq_false_of_ne hinp
        simp only [List.lookup_cons, hbe] at h'
        exact List.mem_cons_of_mem _ (hinv inp t' h')
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm,
      PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    exact hinv

private theorem intCtxtIdealFinish_true_le
    [DecidableEq N] [DecidableEq D] [DecidableEq M] [Fintype T] [Nonempty T]
    [DecidableEq T] [DecidableEq C']
    (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M) (validNonce : N → Bool) (k₂ : K₂)
    (hright : ∀ t c', enc k₂ t (dec k₂ t c') = c')
    (f : MRAEForgery D (T × C') N)
    (log : List (MRAERecord N D (T × C'))) (cache : List (SIVInput N D M × T))
    (hinv : intCtxtCacheInv enc k₂ (log, cache)) :
    ((ProbOracleComp.runWith (memoize fun _ : SIVInput N D M => PMF.uniformOfFintype T)
        (if validNonce f.nonce && decide (⟨f.nonce, f.ad, f.ciphertext⟩ ∉ log) then do
          let tCheck ← ProbOracleComp.query ⟨f.nonce, f.ad, dec k₂ f.ciphertext.1 f.ciphertext.2⟩
          return decide (tCheck = f.ciphertext.1)
        else return false)
        cache).map Prod.fst) true ≤ (Fintype.card T : ℝ≥0∞)⁻¹ := by
  by_cases hcond : (validNonce f.nonce && decide (⟨f.nonce, f.ad, f.ciphertext⟩ ∉ log)) = true
  · simp only [hcond, ↓reduceIte, runWith_norm, pmf_norm]
    cases hlk : cache.lookup ⟨f.nonce, f.ad, dec k₂ f.ciphertext.1 f.ciphertext.2⟩ with
    | some t' =>
      simp only [memoize_of_some _ _ _ _ hlk, pmf_norm]
      have hne : t' ≠ f.ciphertext.1 := by
        intro heq
        have hrec := hinv _ t' hlk
        rw [heq, hright f.ciphertext.1 f.ciphertext.2] at hrec
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.2 hrec
      simp [hne]
    | none =>
      simp only [memoize_of_none _ _ _ hlk, pmf_norm]
      simpa only [eq_comm] using
        (Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true f.ciphertext.1).le
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm, PMF.pure_apply,
      reduceCtorEq, zero_le]

/-- Against a truly random `s2v`, `sivIntCtxtToPRF` outputs `true` with probability at most `|T|⁻¹`
whenever `enc k₂ t` right-inverts `dec k₂ t` on supported keys `k₂`. -/
theorem eval_idealExperiment_sivIntCtxtToPRF_true_le
    [Fintype N] [DecidableEq N] [Fintype D] [DecidableEq D] [Fintype M] [DecidableEq M]
    [Fintype T] [Nonempty T] [DecidableEq T] [DecidableEq C']
    (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M) (sampleK₂ : ProbComp K₂)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (hright : ∀ k₂ ∈ (ProbComp.eval sampleK₂).support, ∀ t c', enc k₂ t (dec k₂ t c') = c')
    (A : MRAEIntCtxtAdversary M D (T × C') N) :
    ProbComp.eval (PRF.idealExperiment (sivIntCtxtToPRF enc dec sampleK₂ validMsg validNonce A))
      true ≤ (Fintype.card T : ℝ≥0∞)⁻¹ := by
  rw [PRF.eval_idealExperiment_eq_runWith_memoize]
  simp only [sivIntCtxtToPRF, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_run_interpret, PMF.map_bind, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_apply]
  refine (Cslib.Probability.PMF.tsum_mul_mono_support (ProbComp.eval sampleK₂) fun k₂ hk₂ =>
    ?_).trans_eq (by rw [ENNReal.tsum_mul_right, (ProbComp.eval sampleK₂).tsum_coe, one_mul])
  rw [PMF.bind_apply]
  refine (Cslib.Probability.PMF.tsum_mul_mono_support _ fun ⟨f, log, cache⟩ hmem => ?_).trans_eq
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  have hinv : intCtxtCacheInv enc k₂ (log, cache) :=
    ProbOracleComp.runWith_invariant
      (intCtxtIdealOracle enc validMsg validNonce k₂)
      (intCtxtCacheInv enc k₂) (intCtxtCacheInv_preserve enc validMsg validNonce k₂)
      A ([], []) (fun _ _ h => by simp at h) f (log, cache) hmem
  exact intCtxtIdealFinish_true_le enc dec validNonce k₂ (hright k₂ hk₂) f log cache hinv

/-- **Concrete single-forgery MRAE ciphertext integrity of `sivCipher`** ([RogawayShrimpton2006]
Sections 3–5, SIV paradigm): in the single-forgery game under arbitrary nonce reuse (no decryption
oracle), whenever `enc k₂ t` right-inverts `dec k₂ t` on supported keys `k₂`, the forgery
probability of `sivCipher` is bounded by the PRF advantage of `s2v` plus `|T|⁻¹`. -/
theorem mraeIntCtxtAdvantage_sivCipher_le
    [Fintype K₁] [Nonempty K₁] [Fintype N] [DecidableEq N]
    [Fintype D] [DecidableEq D] [Fintype M] [DecidableEq M]
    [Fintype T] [Nonempty T] [DecidableEq T] [DecidableEq C']
    (s2v : K₁ → SIVInput N D M → T) (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M)
    (sampleK₂ : ProbComp K₂) (validMsg : M → Bool) (validNonce : N → Bool)
    (hright : ∀ k₂ ∈ (ProbComp.eval sampleK₂).support, ∀ t c', enc k₂ t (dec k₂ t c') = c')
    (A : MRAEIntCtxtAdversary M D (T × C') N) :
    mraeIntCtxtAdvantage (sivCipher s2v enc dec) (pairKeyGen (ProbComp.uniform K₁) sampleK₂)
      validMsg validNonce A ≤
      PRF.advantage s2v (sivIntCtxtToPRF enc dec sampleK₂ validMsg validNonce A) +
      (Fintype.card T : ℝ≥0)⁻¹ := by
  let B := sivIntCtxtToPRF enc dec sampleK₂ validMsg validNonce A
  have hreal := eval_realExperiment_sivIntCtxtToPRF s2v enc dec sampleK₂ validMsg validNonce A
  have hideal : Game.succProbability (ProbComp.eval (PRF.idealExperiment B)) ≤
      (Fintype.card T : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability] using
      eval_idealExperiment_sivIntCtxtToPRF_true_le enc dec sampleK₂ validMsg validNonce hright A
  calc mraeIntCtxtAdvantage (sivCipher s2v enc dec) (pairKeyGen (ProbComp.uniform K₁) sampleK₂)
        validMsg validNonce A
      = Game.advantage (ProbComp.eval (PRF.realExperiment s2v B)) (PMF.pure false) := by
        rw [mraeIntCtxtAdvantage, ← hreal, Game.advantage_pure_false]
    _ ≤ PRF.advantage s2v B +
        Game.advantage (ProbComp.eval (PRF.idealExperiment B)) (PMF.pure false) :=
        Game.advantage_triangle _ _ _
    _ ≤ PRF.advantage s2v B + (Fintype.card T : ℝ≥0)⁻¹ := by
        rw [Game.advantage_pure_false]
        exact add_le_add le_rfl hideal

end MRAEIntCtxt

/-! ### Section 4: Bellare–Hoang key & context commitment (`CMT-1`, `CMT-2`, `CMT-4`, `HtE`) -/

section Commitment

variable {K K' K₁ K₂ M D C C' T N X Y Z : Type}

/-- A collision `(x₁, x₂)` for a deterministic map `H : X → Y`. -/
@[expose] def IsCollision (H : X → Y) (x₁ x₂ : X) : Prop :=
  x₁ ≠ x₂ ∧ H x₁ = H x₂

instance [DecidableEq X] [DecidableEq Y] (H : X → Y) (x₁ x₂ : X) :
    Decidable (IsCollision H x₁ x₂) :=
  inferInstanceAs (Decidable (x₁ ≠ x₂ ∧ H x₁ = H x₂))

/-- `CMT-1` (key commitment) break on `NonceCipher`: a ciphertext decrypting under two distinct
keys. -/
@[expose] def IsCMT1Break (E : NonceCipher K M D C N) (b : CMTBreak K N D C) : Prop :=
  (E.decrypt b.left.key b.ciphertext b.left.ad b.left.nonce).isSome ∧
    (E.decrypt b.right.key b.ciphertext b.right.ad b.right.nonce).isSome ∧
    b.left.key ≠ b.right.key

/-- `CMT-2` (key-and-nonce commitment) break on `NonceCipher`: a ciphertext decrypting under two
distinct `(key, nonce)` pairs. -/
@[expose] def IsCMT2Break (E : NonceCipher K M D C N) (b : CMTBreak K N D C) : Prop :=
  (E.decrypt b.left.key b.ciphertext b.left.ad b.left.nonce).isSome ∧
    (E.decrypt b.right.key b.ciphertext b.right.ad b.right.nonce).isSome ∧
    (b.left.key, b.left.nonce) ≠ (b.right.key, b.right.nonce)

/-- `CMT-4` (full `(key, nonce, ad, msg)` commitment) break on `NonceCipher`: a ciphertext
decrypting to two distinct `(key, nonce, ad, msg)` tuples. -/
@[expose] def IsCMT4Break (E : NonceCipher K M D C N) (b : CMTBreak K N D C) : Prop :=
  ∃ m₁ m₂, E.decrypt b.left.key b.ciphertext b.left.ad b.left.nonce = some m₁ ∧
    E.decrypt b.right.key b.ciphertext b.right.ad b.right.nonce = some m₂ ∧
    (b.left, m₁) ≠ (b.right, m₂)

/-- For deterministic `NonceCipher`, `CMT-4` coincides with distinct `(key, nonce, ad)` opening
claims (`CMT-3`). -/
theorem isCMT4Break_iff_ne_claim (E : NonceCipher K M D C N) (b : CMTBreak K N D C) :
    IsCMT4Break E b ↔
      (E.decrypt b.left.key b.ciphertext b.left.ad b.left.nonce).isSome ∧
        (E.decrypt b.right.key b.ciphertext b.right.ad b.right.nonce).isSome ∧
        b.left ≠ b.right := by
  constructor
  · rintro ⟨m₁, m₂, h₁, h₂, hne⟩
    refine ⟨by simp [h₁], by simp [h₂], fun heq => hne ?_⟩
    rw [← heq, h₁] at h₂
    exact Prod.ext heq (Option.some.inj h₂)
  · rintro ⟨h₁, h₂, hne⟩
    obtain ⟨m₁, hm₁⟩ := Option.isSome_iff_exists.mp h₁
    obtain ⟨m₂, hm₂⟩ := Option.isSome_iff_exists.mp h₂
    exact ⟨m₁, m₂, hm₁, hm₂, fun h => hne (Prod.mk.inj h).1⟩

/-- Every `CMT-1` break is a `CMT-2` break. -/
theorem IsCMT1Break.toCMT2Break {E : NonceCipher K M D C N} {b : CMTBreak K N D C}
    (h : IsCMT1Break E b) : IsCMT2Break E b :=
  ⟨h.1, h.2.1, fun heq => h.2.2 (Prod.mk.inj heq).1⟩

/-- Every `CMT-2` break is a `CMT-4` break. -/
theorem IsCMT2Break.toCMT4Break {E : NonceCipher K M D C N} {b : CMTBreak K N D C}
    (h : IsCMT2Break E b) : IsCMT4Break E b :=
  (isCMT4Break_iff_ne_claim E b).mpr ⟨h.1, h.2.1, fun heq => h.2.2 (by rw [heq])⟩

/-- In a correct `NonceCipher`, two distinct `(key, nonce, ad, msg)` tuples encrypting to the same
ciphertext witness a `CMT-4` break. -/
theorem isCMT4Break_of_encrypt {E : NonceCipher K M D C N} (hE : E.Correct)
    {k₁ k₂ : K} {n₁ n₂ : N} {d₁ d₂ : D} {m₁ m₂ : M}
    (hct : E.encrypt k₁ m₁ d₁ n₁ = E.encrypt k₂ m₂ d₂ n₂)
    (hne : (CMTClaim.mk k₁ n₁ d₁, m₁) ≠ (CMTClaim.mk k₂ n₂ d₂, m₂)) :
    IsCMT4Break E ⟨⟨k₁, n₁, d₁⟩, ⟨k₂, n₂, d₂⟩, E.encrypt k₁ m₁ d₁ n₁⟩ :=
  ⟨m₁, m₂, hE k₁ m₁ d₁ n₁, hct ▸ hE k₂ m₂ d₂ n₂, hne⟩

/-- **Explicit `CMT-4` collision extraction for key-split `sivCipher`**: when `s2v` factors as
`H ∘ encode` with injective `encode`, any valid dual opening of `sivCipher` whose `(k₁, n, d, m)`
tuples differ yields an explicit collision in `H`.

Note that `s2v` ignores the independent encryption subkey `k₂`, so on empty plaintext (or any input
where `enc k₂ t m = enc k₂' t m`), two distinct encryption subkeys `k₂ ≠ k₂'` produce the identical
ciphertext `(t, c')` without colliding in `H`; accordingly `hne` requires `(k₁, n, d, m)` to
differ rather than the full key pair `((k₁, k₂), n, d, m)`. -/
theorem sivCipher_cmt4_extract [DecidableEq T]
    (H : X → T) (encode : K₁ → SIVInput N D M → X)
    (hinj : ∀ k₁ k₁' i₁ i₁', encode k₁ i₁ = encode k₁' i₁' → k₁ = k₁' ∧ i₁ = i₁')
    (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M)
    {b : CMTBreak (K₁ × K₂) N D (T × C')} {m₁ m₂ : M}
    (h₁ : (sivCipher (fun k₁ inp => H (encode k₁ inp)) enc dec).decrypt
      b.left.key b.ciphertext b.left.ad b.left.nonce = some m₁)
    (h₂ : (sivCipher (fun k₁ inp => H (encode k₁ inp)) enc dec).decrypt
      b.right.key b.ciphertext b.right.ad b.right.nonce = some m₂)
    (hne : (b.left.key.1, SIVInput.mk b.left.nonce b.left.ad m₁) ≠
      (b.right.key.1, SIVInput.mk b.right.nonce b.right.ad m₂)) :
    IsCollision H
      (encode b.left.key.1 ⟨b.left.nonce, b.left.ad, m₁⟩)
      (encode b.right.key.1 ⟨b.right.nonce, b.right.ad, m₂⟩) := by
  rw [decrypt_sivCipher_eq_some_iff] at h₁ h₂
  refine ⟨fun heq => hne ?_, h₁.2.trans h₂.2.symm⟩
  obtain ⟨hk, hi⟩ := hinj _ _ _ _ heq
  exact Prod.ext hk hi

/-- **Explicit `CMT-4` collision extraction for `singleKeySIVCipher`**: when `s2v` factors as
`H ∘ encode` with injective `encode`, every `IsCMT4Break` explicitly extracts a collision in `H`. -/
theorem singleKeySIVCipher_cmt4_extract [DecidableEq T]
    (H : X → T) (encode : K → SIVInput N D M → X)
    (hinj : ∀ k k' i i', encode k i = encode k' i' → k = k' ∧ i = i')
    (enc : K → N → T → M → C') (dec : K → N → T → C' → M)
    {b : CMTBreak K N D (T × C')}
    (h : IsCMT4Break (singleKeySIVCipher (fun k inp => H (encode k inp)) enc dec) b) :
    IsCollision H
      (encode b.left.key
        ⟨b.left.nonce, b.left.ad, dec b.left.key b.left.nonce b.ciphertext.1 b.ciphertext.2⟩)
      (encode b.right.key
        ⟨b.right.nonce, b.right.ad,
          dec b.right.key b.right.nonce b.ciphertext.1 b.ciphertext.2⟩) := by
  rcases h with ⟨m₁, m₂, h₁, h₂, hne⟩
  rw [decrypt_singleKeySIVCipher_eq_some_iff] at h₁ h₂
  rcases h₁ with ⟨rfl, ht₁⟩
  rcases h₂ with ⟨rfl, ht₂⟩
  refine ⟨fun heq => hne ?_, ht₁.trans ht₂.symm⟩
  obtain ⟨hk, hi⟩ := hinj _ _ _ _ heq
  simp only [SIVInput.mk.injEq] at hi
  rcases hi with ⟨hn, hd, hm⟩
  exact Prod.ext (CMTClaim.ext hk hn hd) hm

/-- **Two-stage `CMT-2` collision extraction for `singleKeySIVCipher`**: when `s2v` derives a
per-`(key, nonce)` subkey via `hSub : K × N → Y` and commits to `(subkey, inner k n d m)` via
`hTag : Y × Z → T`, every `CMT-2` break explicitly yields either a collision in `hSub` or a
collision in `hTag`. -/
theorem singleKeySIVCipher_twoStage_cmt2_extract [DecidableEq T]
    (hSub : K × N → Y) (inner : K → SIVInput N D M → Z) (hTag : Y × Z → T)
    (enc : K → N → T → M → C') (dec : K → N → T → C' → M)
    {b : CMTBreak K N D (T × C')}
    (h : IsCMT2Break
      (singleKeySIVCipher (fun k inp => hTag (hSub (k, inp.nonce), inner k inp)) enc dec) b) :
    IsCollision hSub (b.left.key, b.left.nonce) (b.right.key, b.right.nonce) ∨
      IsCollision hTag
        (hSub (b.left.key, b.left.nonce),
          inner b.left.key ⟨b.left.nonce, b.left.ad,
            dec b.left.key b.left.nonce b.ciphertext.1 b.ciphertext.2⟩)
        (hSub (b.right.key, b.right.nonce),
          inner b.right.key ⟨b.right.nonce, b.right.ad,
            dec b.right.key b.right.nonce b.ciphertext.1 b.ciphertext.2⟩) := by
  rcases h with ⟨h₁, h₂, hne⟩
  obtain ⟨m₁, hm₁⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨m₂, hm₂⟩ := Option.isSome_iff_exists.mp h₂
  rw [decrypt_singleKeySIVCipher_eq_some_iff] at hm₁ hm₂
  rcases hm₁ with ⟨rfl, ht₁⟩
  rcases hm₂ with ⟨rfl, ht₂⟩
  by_cases hsubEq : hSub (b.left.key, b.left.nonce) = hSub (b.right.key, b.right.nonce)
  · exact Or.inl ⟨hne, hsubEq⟩
  · exact Or.inr ⟨fun heq => hsubEq (Prod.mk.inj heq).1, ht₁.trans ht₂.symm⟩

/-- **Two-stage `CMT-1` collision extraction for `singleKeySIVCipher`**: specialization of
`singleKeySIVCipher_twoStage_cmt2_extract` to key-commitment breaks. -/
theorem singleKeySIVCipher_twoStage_cmt1_extract [DecidableEq T]
    (hSub : K × N → Y) (inner : K → SIVInput N D M → Z) (hTag : Y × Z → T)
    (enc : K → N → T → M → C') (dec : K → N → T → C' → M)
    {b : CMTBreak K N D (T × C')}
    (h : IsCMT1Break
      (singleKeySIVCipher (fun k inp => hTag (hSub (k, inp.nonce), inner k inp)) enc dec) b) :
    IsCollision hSub (b.left.key, b.left.nonce) (b.right.key, b.right.nonce) ∨
      IsCollision hTag
        (hSub (b.left.key, b.left.nonce),
          inner b.left.key ⟨b.left.nonce, b.left.ad,
            dec b.left.key b.left.nonce b.ciphertext.1 b.ciphertext.2⟩)
        (hSub (b.right.key, b.right.nonce),
          inner b.right.key ⟨b.right.nonce, b.right.ad,
            dec b.right.key b.right.nonce b.ciphertext.1 b.ciphertext.2⟩) :=
  singleKeySIVCipher_twoStage_cmt2_extract hSub inner hTag enc dec h.toCMT2Break

/-- Probabilistic `CMT-1` game on a `NonceCipher`. -/
@[expose] def cmt1Experiment [DecidableEq K]
    (E : NonceCipher K M D C N) (A : ProbComp (CMTBreak K N D C)) : ProbComp Bool := do
  let b ← A
  return ((E.decrypt b.left.key b.ciphertext b.left.ad b.left.nonce).isSome &&
    (E.decrypt b.right.key b.ciphertext b.right.ad b.right.nonce).isSome &&
    decide (b.left.key ≠ b.right.key))

/-- Probabilistic `CMT-4` game on a `NonceCipher`. -/
@[expose] def cmt4Experiment [DecidableEq K] [DecidableEq N] [DecidableEq D]
    (E : NonceCipher K M D C N) (A : ProbComp (CMTBreak K N D C)) : ProbComp Bool := do
  let b ← A
  return ((E.decrypt b.left.key b.ciphertext b.left.ad b.left.nonce).isSome &&
    (E.decrypt b.right.key b.ciphertext b.right.ad b.right.nonce).isSome &&
    decide (b.left ≠ b.right))

/-- **Probabilistic `CMT-1` two-stage collision reduction** ([BellareHoang2022] Section 3): any
adversary's `CMT-1` success probability against two-stage `singleKeySIVCipher` is bounded in `ℝ≥0`
by the sum of its extracted collision probabilities in `hSub` and `hTag`. -/
theorem succProbability_cmt1Experiment_le_twoStage_collision
    [DecidableEq K] [DecidableEq N] [DecidableEq T] [DecidableEq Y] [DecidableEq Z]
    (hSub : K × N → Y) (inner : K → SIVInput N D M → Z) (hTag : Y × Z → T)
    (enc : K → N → T → M → C') (dec : K → N → T → C' → M)
    (A : ProbComp (CMTBreak K N D (T × C'))) :
    Game.succProbability
        (ProbComp.eval (cmt1Experiment
          (singleKeySIVCipher (fun k inp => hTag (hSub (k, inp.nonce), inner k inp)) enc dec)
          A)) ≤
      Game.succProbability
        (ProbComp.eval ((fun b => decide (IsCollision hSub (b.left.key, b.left.nonce)
          (b.right.key, b.right.nonce))) <$> A)) +
      Game.succProbability
        (ProbComp.eval ((fun b => decide (IsCollision hTag
          (hSub (b.left.key, b.left.nonce),
            inner b.left.key ⟨b.left.nonce, b.left.ad,
              dec b.left.key b.left.nonce b.ciphertext.1 b.ciphertext.2⟩)
          (hSub (b.right.key, b.right.nonce),
            inner b.right.key ⟨b.right.nonce, b.right.ad,
              dec b.right.key b.right.nonce b.ciphertext.1 b.ciphertext.2⟩))) <$> A)) := by
  suffices h :
      ProbComp.eval (cmt1Experiment
          (singleKeySIVCipher (fun k inp => hTag (hSub (k, inp.nonce), inner k inp)) enc dec)
          A) true ≤
        ProbComp.eval ((fun b => decide (IsCollision hSub (b.left.key, b.left.nonce)
          (b.right.key, b.right.nonce))) <$> A) true +
        ProbComp.eval ((fun b => decide (IsCollision hTag
          (hSub (b.left.key, b.left.nonce),
            inner b.left.key ⟨b.left.nonce, b.left.ad,
              dec b.left.key b.left.nonce b.ciphertext.1 b.ciphertext.2⟩)
          (hSub (b.right.key, b.right.nonce),
            inner b.right.key ⟨b.right.nonce, b.right.ad,
              dec b.right.key b.right.nonce b.ciphertext.1 b.ciphertext.2⟩))) <$> A) true by
    ennreal_to_nnreal [Game.succProbability] using h
  simp only [cmt1Experiment, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
  rw [PMF.map, PMF.map, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun b => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hw :
      (((singleKeySIVCipher (fun k inp => hTag (hSub (k, inp.nonce), inner k inp)) enc dec).decrypt
          b.left.key b.ciphertext b.left.ad b.left.nonce).isSome &&
        ((singleKeySIVCipher (fun k inp => hTag (hSub (k, inp.nonce), inner k inp)) enc dec).decrypt
          b.right.key b.ciphertext b.right.ad b.right.nonce).isSome &&
        decide (b.left.key ≠ b.right.key)) = true
  · have h1 : IsCMT1Break
        (singleKeySIVCipher (fun k inp => hTag (hSub (k, inp.nonce), inner k inp)) enc dec) b := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      exact ⟨hw.1.1, hw.1.2, hw.2⟩
    rcases singleKeySIVCipher_twoStage_cmt1_extract hSub inner hTag enc dec h1 with hcol | hcol
    · simp only [Function.comp_apply, PMF.pure_apply, hw, hcol, decide_true, ↓reduceIte]
      exact le_self_add
    · simp only [Function.comp_apply, PMF.pure_apply, hw, hcol, decide_true, ↓reduceIte]
      exact le_add_self
  · simp only [PMF.pure_apply, Bool.eq_false_iff.mpr hw, reduceCtorEq, ↓reduceIte, zero_le]

/-- Deterministic collision extractor from a `CMTBreak` on `singleKeySIVCipher` to an `X × X` pair
for the committing map `H`. -/
@[expose] def cmt4ExtractCollision (encode : K → SIVInput N D M → X)
    (dec : K → N → T → C' → M) (b : CMTBreak K N D (T × C')) : X × X :=
  (encode b.left.key ⟨b.left.nonce, b.left.ad,
      dec b.left.key b.left.nonce b.ciphertext.1 b.ciphertext.2⟩,
   encode b.right.key ⟨b.right.nonce, b.right.ad,
      dec b.right.key b.right.nonce b.ciphertext.1 b.ciphertext.2⟩)

/-- **Probabilistic `CMT-4` collision reduction** ([BellareHoang2022] Section 3): any adversary's
`CMT-4` success probability against `singleKeySIVCipher` is bounded in `ℝ≥0` by its collision
probability in `H` via `cmt4ExtractCollision`. -/
theorem succProbability_cmt4Experiment_le_collision
    [DecidableEq K] [DecidableEq N] [DecidableEq D] [DecidableEq T] [DecidableEq X]
    (H : X → T) (encode : K → SIVInput N D M → X)
    (hinj : ∀ k k' i i', encode k i = encode k' i' → k = k' ∧ i = i')
    (enc : K → N → T → M → C') (dec : K → N → T → C' → M)
    (A : ProbComp (CMTBreak K N D (T × C'))) :
    Game.succProbability
        (ProbComp.eval
          (cmt4Experiment (singleKeySIVCipher (fun k inp => H (encode k inp)) enc dec) A)) ≤
      Game.succProbability
        (ProbComp.eval ((fun p => decide (IsCollision H p.1 p.2)) <$>
          (cmt4ExtractCollision encode dec <$> A))) := by
  suffices h :
      ProbComp.eval
          (cmt4Experiment (singleKeySIVCipher (fun k inp => H (encode k inp)) enc dec) A) true ≤
        ProbComp.eval ((fun p => decide (IsCollision H p.1 p.2)) <$>
          (cmt4ExtractCollision encode dec <$> A)) true by
    ennreal_to_nnreal [Game.succProbability] using h
  simp only [cmt4Experiment, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.map_comp, Function.comp_def]
  rw [PMF.map, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun b => mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hw :
      (((singleKeySIVCipher (fun k inp => H (encode k inp)) enc dec).decrypt
          b.left.key b.ciphertext b.left.ad b.left.nonce).isSome &&
        ((singleKeySIVCipher (fun k inp => H (encode k inp)) enc dec).decrypt
          b.right.key b.ciphertext b.right.ad b.right.nonce).isSome &&
        decide (b.left ≠ b.right)) = true
  · have h4 : IsCMT4Break (singleKeySIVCipher (fun k inp => H (encode k inp)) enc dec) b := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      exact (isCMT4Break_iff_ne_claim _ b).mpr ⟨hw.1.1, hw.1.2, hw.2⟩
    have hcol := singleKeySIVCipher_cmt4_extract H encode hinj enc dec h4
    simp only [Function.comp_apply, PMF.pure_apply, hw, ↓reduceIte, cmt4ExtractCollision, hcol,
      decide_true, le_rfl]
  · simp only [PMF.pure_apply, Bool.eq_false_iff.mpr hw, reduceCtorEq, ↓reduceIte, zero_le]

/-- Map a `CMTBreak` on `hteCipher E hCtx` to the corresponding candidate `CMT-1` break on `E`. -/
@[expose] def hteToCMT1Break (hCtx : K → N → D → K') (b : CMTBreak K N D C) :
    CMTBreak K' N Unit C :=
  ⟨⟨hCtx b.left.key b.left.nonce b.left.ad, b.left.nonce, ()⟩,
   ⟨hCtx b.right.key b.right.nonce b.right.ad, b.right.nonce, ()⟩,
   b.ciphertext⟩

/-- Bellare–Hoang Hash-then-Encrypt (`HtE`) transform ([BellareHoang2022] Section 5): hashes
`(key, nonce, ad)` to a fresh key `hCtx key nonce ad` and runs the underlying empty-AD cipher `E`
under that derived key. -/
@[expose] def hteCipher (E : NonceCipher K' M Unit C N) (hCtx : K → N → D → K') :
    NonceCipher K M D C N where
  encrypt k m d n := E.encrypt (hCtx k n d) m () n
  decrypt k c d n := E.decrypt (hCtx k n d) c () n

/-- `hteCipher` preserves decryption correctness. -/
theorem correct_hteCipher {E : NonceCipher K' M Unit C N} (hE : E.Correct)
    (hCtx : K → N → D → K') : (hteCipher E hCtx).Correct :=
  fun k m d n => hE (hCtx k n d) m () n

/-- **Bellare–Hoang Hash-then-Encrypt `CMT-1` to `CMT-4` lift** ([BellareHoang2022] Section 5):
any `CMT-4` break against `hteCipher E hCtx` explicitly yields either a collision in the context
hash `hCtx` (viewed on `CMTClaim K N D`) or a `CMT-1` break against `E`. -/
theorem hteCipher_cmt4_extract (E : NonceCipher K' M Unit C N) (hCtx : K → N → D → K')
    {b : CMTBreak K N D C} (h : IsCMT4Break (hteCipher E hCtx) b) :
    IsCollision (fun c : CMTClaim K N D => hCtx c.key c.nonce c.ad) b.left b.right ∨
      IsCMT1Break E (hteToCMT1Break hCtx b) := by
  rw [isCMT4Break_iff_ne_claim] at h
  rcases h with ⟨h₁, h₂, hne⟩
  by_cases hcol : hCtx b.left.key b.left.nonce b.left.ad =
      hCtx b.right.key b.right.nonce b.right.ad
  · exact Or.inl ⟨hne, hcol⟩
  · exact Or.inr ⟨h₁, h₂, hcol⟩

/-- **Probabilistic `HtE` `CMT-1` to `CMT-4` reduction** ([BellareHoang2022] Section 5): the `CMT-4`
success probability against `hteCipher E hCtx` is bounded in `ℝ≥0` by the `hCtx` collision
probability plus the `CMT-1` success probability against `E` via `hteToCMT1Break`. -/
theorem succProbability_cmt4Experiment_hteCipher_le
    [DecidableEq K] [DecidableEq K'] [DecidableEq N] [DecidableEq D]
    (E : NonceCipher K' M Unit C N) (hCtx : K → N → D → K')
    (A : ProbComp (CMTBreak K N D C)) :
    Game.succProbability (ProbComp.eval (cmt4Experiment (hteCipher E hCtx) A)) ≤
      Game.succProbability
        (ProbComp.eval ((fun b => decide (IsCollision
          (fun c : CMTClaim K N D => hCtx c.key c.nonce c.ad) b.left b.right)) <$> A)) +
      Game.succProbability
        (ProbComp.eval (cmt1Experiment E (hteToCMT1Break hCtx <$> A))) := by
  suffices h :
      ProbComp.eval (cmt4Experiment (hteCipher E hCtx) A) true ≤
        ProbComp.eval ((fun b => decide (IsCollision
          (fun c : CMTClaim K N D => hCtx c.key c.nonce c.ad) b.left b.right)) <$> A) true +
        ProbComp.eval (cmt1Experiment E (hteToCMT1Break hCtx <$> A)) true by
    ennreal_to_nnreal [Game.succProbability] using h
  simp only [cmt4Experiment, cmt1Experiment, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.bind_map]
  rw [PMF.map, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun b => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hw :
      (((hteCipher E hCtx).decrypt b.left.key b.ciphertext b.left.ad b.left.nonce).isSome &&
        ((hteCipher E hCtx).decrypt b.right.key b.ciphertext b.right.ad b.right.nonce).isSome &&
        decide (b.left ≠ b.right)) = true
  · have h4 : IsCMT4Break (hteCipher E hCtx) b := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      exact (isCMT4Break_iff_ne_claim _ b).mpr ⟨hw.1.1, hw.1.2, hw.2⟩
    rcases hteCipher_cmt4_extract E hCtx h4 with hcol | h1
    · simp only [Function.comp_apply, PMF.pure_apply, hw, ↓reduceIte, hcol, decide_true]
      exact le_self_add
    · simp only [Function.comp_apply, PMF.pure_apply, hw, ↓reduceIte, h1.1, h1.2.1,
        decide_eq_true h1.2.2, Bool.and_self]
      exact le_add_self
  · simp only [PMF.pure_apply, Bool.eq_false_iff.mpr hw, reduceCtorEq, ↓reduceIte, zero_le]

end Commitment

/-! ### Non-vacuity and boundary witnesses -/

/-- Boundary witness showing that `hright` (`enc k₂ t (dec k₂ t c') = c'`) in
`mraeIntCtxtAdvantage_sivCipher_le` cannot be dropped: when `dec` ignores a padding bit of `c'`, a
single encryption query lets a forger flip that bit and win `mraeIntCtxtExperiment` with
probability `1` even when `s2v` is constant or ideal. -/
private example :
    let enc : Unit → Bool → Unit → Bool := fun _ _ _ => false
    let dec : Unit → Bool → Bool → Unit := fun _ _ _ => ()
    let s2v : Unit → SIVInput Unit Unit Unit → Bool := fun _ _ => true
    let E := sivCipher s2v enc dec
    E.encrypt ((), ()) () () () = (true, false) ∧
    E.decrypt ((), ()) (true, true) () () = some () ∧
    (true, true) ≠ E.encrypt ((), ()) () () () := by
  decide

/-- Non-vacuity witness for `sivCipher` correctness and `IsCMT1Break` / `IsCMT4Break`
distinguishability on a 1-bit toy cipher. -/
private example :
    let s2v : Bool → SIVInput Bool Bool Bool → Bool :=
      fun k inp => k ^^ inp.nonce ^^ inp.ad ^^ inp.msg
    let enc : Bool → Bool → Bool → Bool := fun k t m => k ^^ t ^^ m
    let E := sivCipher s2v enc enc
    E.decrypt (true, false) (E.encrypt (true, false) true false true) false true = some true ∧
    E.decrypt (false, false) (E.encrypt (true, false) true false true) true true = some true := by
  decide

/-- Concrete non-vacuity witness for `mraeIntCtxtAdvantage_sivCipher_le` on a 1-bit XOR SIV cipher
(`|T|⁻¹ = 1 / 2 < 1`): a zero-query forger has forgery probability strictly less than `1`. -/
private example :
    let s2v : (SIVInput Bool Bool Bool → Bool) → SIVInput Bool Bool Bool → Bool :=
      fun f inp => f inp
    let enc : Bool → Bool → Bool → Bool := fun k t m => k ^^ t ^^ m
    let A : MRAEIntCtxtAdversary Bool Bool (Bool × Bool) Bool :=
      (pure ⟨(false, false), false, false⟩ :
        ProbOracleComp (fun _ : MRAEEncQuery Bool Bool Bool => Option (Bool × Bool)) _)
    mraeIntCtxtAdvantage (sivCipher s2v enc enc)
        (pairKeyGen (ProbComp.uniform (SIVInput Bool Bool Bool → Bool)) (ProbComp.uniform Bool))
        (fun _ => true) (fun _ => true) A ≤
      (Fintype.card Bool : ℝ≥0)⁻¹ ∧
      ((Fintype.card Bool : ℝ≥0)⁻¹ : ℝ≥0) < 1 := by
  intro s2v enc A
  have hbound := mraeIntCtxtAdvantage_sivCipher_le s2v enc enc (ProbComp.uniform Bool)
    (fun _ => true) (fun _ => true)
    (fun k _ t c' => by cases k <;> cases t <;> cases c' <;> rfl) A
  have hprf : PRF.advantage s2v
      (sivIntCtxtToPRF enc enc (ProbComp.uniform Bool) (fun _ => true) (fun _ => true) A) = 0 :=
    Game.advantage_self _
  rw [hprf, zero_add] at hbound
  exact ⟨hbound, by norm_num⟩

/-- Concrete nonce-reuse admissibility witness for `mraeCPAExperiment`: two queries sharing the
**same nonce `false`** with distinct left/right messages are accepted (`mraeCPAAdmissible = true`
and `ok = true`), whereas repeating an already-queried `(nonce, ad, msg_b)` triple is rejected. -/
private example :
    let q₁ : MRAEQuery Bool Bool Bool := ⟨⟨false, true⟩, false, false⟩
    let q₂ : MRAEQuery Bool Bool Bool := ⟨⟨true, false⟩, false, false⟩
    let st₀ : MRAECPAState Bool Bool Bool := ⟨true, [], []⟩
    let st₁ := mraeCPAStateStep q₁ st₀
    let st₂ := mraeCPAStateStep q₂ st₁
    mraeCPAAdmissible (fun _ _ => true) (fun _ => true) q₁ st₀ = true ∧
    mraeCPAAdmissible (fun _ _ => true) (fun _ => true) q₂ st₁ = true ∧
    st₂.ok = true ∧
    mraeCPAAdmissible (fun _ _ => true) (fun _ => true) q₁ st₂ = false := by
  decide

/-- Concrete non-vacuity witness for `mraeCPAAdvantage_sivCipher_le` under nonce reuse on a 1-bit
XOR SIV cipher: a two-query adversary reusing nonce `false` across distinct messages has concrete
MRAE-CPA advantage bounded by `0 < 1` via `mraeCPAAdvantage_sivCipher_le`. -/
private example :
    let s2v : (SIVInput Bool Bool Bool → Bool) → SIVInput Bool Bool Bool → Bool :=
      fun f inp => f inp
    let enc : Bool → Bool → Bool → Bool := fun k t m => k ^^ t ^^ m
    let A : ProbOracleComp (fun _ : MRAEQuery Bool Bool Bool => Option (Bool × Bool)) Bool := do
      let r₁ ← ProbOracleComp.query
        (spec := fun _ : MRAEQuery Bool Bool Bool => Option (Bool × Bool))
        ⟨⟨false, true⟩, false, false⟩
      let r₂ ← ProbOracleComp.query
        (spec := fun _ : MRAEQuery Bool Bool Bool => Option (Bool × Bool))
        ⟨⟨true, false⟩, false, false⟩
      pure (r₁.isSome && r₂.isSome)
    mraeCPAAdvantage (sivCipher s2v enc enc)
        (pairKeyGen (ProbComp.uniform (SIVInput Bool Bool Bool → Bool)) (ProbComp.uniform Bool))
        (fun _ _ => true) (fun _ => true) A = 0 ∧
      ((0 : ℝ≥0) < 1) := by
  intro s2v enc A
  have hbound := mraeCPAAdvantage_sivCipher_le s2v enc enc (ProbComp.uniform Bool)
    (fun _ _ => true) (fun _ => true) A
  have hprf0 : PRF.advantage s2v
      (sivCPAToPRF enc (ProbComp.uniform Bool) (fun _ _ => true) (fun _ => true) false A) = 0 :=
    Game.advantage_self _
  have hprf1 : PRF.advantage s2v
      (sivCPAToPRF enc (ProbComp.uniform Bool) (fun _ _ => true) (fun _ => true) true A) = 0 :=
    Game.advantage_self _
  have hiv : ivCPAAdvantage enc (ProbComp.uniform Bool) (fun _ _ => true)
      (sivCPAToIV (fun _ _ => true) (fun _ => true) A) = 0 := by
    rw [ivCPAAdvantage]
    suffices h : ProbComp.eval (ivCPAExperiment enc (ProbComp.uniform Bool) (fun _ _ => true)
        (sivCPAToIV (fun _ _ => true) (fun _ => true) A) false) =
      ProbComp.eval (ivCPAExperiment enc (ProbComp.uniform Bool) (fun _ _ => true)
        (sivCPAToIV (fun _ _ => true) (fun _ => true) A) true) by
      rw [h, Game.advantage_self]
    have hmap : ∀ {α β : Type} (f : α → β) (x : StateT Bool ProbComp α) (s : Bool),
        (f <$> x) s = (fun p => (f p.1, p.2)) <$> x s :=
      fun f x s => StateT.run_map f x s
    simp only [ivCPAExperiment, sivCPAToIV, A, interp_norm, StateT.run_bind]
    simp [sivCPAToIVHandler, ivCPAOracle, mraeCPAAdmissible, mraeCPAStateStep, interp_norm,
      StateT.run, hmap, ProbComp.eval_uniform, PMF.bind_const]
  rw [hprf0, hprf1, hiv, zero_add, add_zero] at hbound
  exact ⟨le_antisymm hbound zero_le, zero_lt_one⟩

end Cslib.Crypto.Protocols.AEAD.SIV
