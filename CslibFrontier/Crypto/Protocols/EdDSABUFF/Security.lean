/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
public import CslibFrontier.Crypto.Protocols.EdDSABUFF.Taxonomy
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.UniqueResponses
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Birthday
import CslibFrontier.Languages.Probabilistic.UntilBad.ChooseTwo
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealizePPT

/-!
# EdDSA EUF-CMA, SUF-CMA, and BUFF (MBS, CEO, DEO, NR) Security Reductions

This module formalizes the computational and random-oracle security properties of RFC 8032-style
public-key-binding EdDSA signatures (hashing `(R, pk, msg)` rather than plain Schnorr's `(msg, R)`):

1. **Certified Uniform Strict-PPT EUF-CMA under `PrimeOrderGroupFamily.DiscreteLog`**:
   `eddsaNativeROMScheme` defines the native word-level EdDSA scheme over any
   `PrimeOrderGroupFamily` with challenge hash `encEdDSAHashQuery (R, pk, msg)`.
   An explicit polynomial-time injective query remapping `eddsaToSchnorrQuery` lifts any native
   word forger `A` (with unary reply cap `cap`) to a certified strict oracle-PPT Schnorr forger
   `eddsaToSchnorrForger cap A` (`isOraclePPT_eddsaToSchnorrForger`), yielding exact game equality
   with `PrimeOrderGroupFamily.schnorrNativeROMScheme` (`wordEufCmaGame_eddsaNativeROMScheme_eq`)
   and full uniform strict-PPT `ROMSignature.EUFCMA` (`eufCma_eddsaNativeROMScheme`) under
   `F.DiscreteLog`.
2. **Canonical Typed EdDSA Scheme and Response Uniqueness**:
   For canonical typed EdDSA `eddsaTypedROMScheme` over any prime-order group `G` (including
   `Ed25519Subgroup`), `eddsaTypedROMScheme_correct` proves completeness and
   `sufCma_implies_mr_fresh` proves that canonical response uniqueness (`schnorr_uniqueResponses`)
   upgrades fresh-pair `(m, (R, S))` forgeries to fresh `(m, R)` commitments. The certified uniform
   strict-PPT `ROMSignature.SUFCMA` reduction under `F.DiscreteLog` is proved in the companion
   module `CslibFrontier.Crypto.Protocols.EdDSABUFF.Strong`.
3. **BUFF Security (`MBS`, `CEO`, `DEO`, `NR`) in the Random-Oracle Model**:
   Over any prime-order group `G` with nonzero-key check `pk ≠ 0` and public-key-binding hash
   `H(R, pk, m)`, every pair of distinct hash queries with nonzero public keys produces matching
   challenge terms `c₁ • pk₁ = c₂ • pk₂` with probability at most `N.choose 2 / |C|`. This yields
   unconditional ROM bounds for:
   * **MBS** (Message-Bound Signatures, even under maliciously chosen nonzero `pk`):
     `eddsa_mbs_rom_le` (`≤ (Q + 2).choose 2 / |C|`);
   * **CEO** (Conservative Exclusive Ownership, even under maliciously chosen nonzero `pk₁ ≠ pk₂`):
     `eddsa_ceo_rom_le` (`≤ (Q + 2).choose 2 / |C|`);
   * **DEO** (Destructive Exclusive Ownership, even under maliciously chosen nonzero keys):
     `eddsa_deo_rom_le` (`≤ (Q + 2).choose 2 / |C|`);
   * **NR** (Non-Resignability for `δ`-min-entropy hidden messages):
     `eddsa_nr_rom_le` (`≤ Q * δ + 1 / |C|`).
4. **Defensive Counterexample (Missing `pk` in Challenge Hash Breaks DEO)**:
   `plainSchnorr_deo_break` proves that omitting `pk` from the challenge hash (`H(R, m)`) lets an
   adversary deterministically construct `pk₂ = (c₂⁻¹ * c₁) • pk₁ ≠ pk₁` verifying the exact same
   signature `(R, S)` on a distinct message `m₂ ≠ m₁`.

## Main definitions

* `Cslib.Crypto.Protocols.EdDSABUFF.EdDSAHashQuery`,
  `Cslib.Crypto.Protocols.EdDSABUFF.encEdDSAHashQuery`: RFC 8032-order `(R, pk, msg)` hash input.
* `Cslib.Crypto.Protocols.EdDSABUFF.eddsaToSchnorrQuery`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eddsaToSchnorrForger`: polynomial-time injective query map and
  explicit EUF-CMA reduction to `PrimeOrderGroupFamily.schnorrNativeROMScheme`.
* `Cslib.Crypto.Protocols.EdDSABUFF.eddsaNativeROMScheme`: native word-level EdDSA ROM scheme over
  a `PrimeOrderGroupFamily`.
* `Cslib.Crypto.Protocols.EdDSABUFF.eddsaTypedROMScheme`: canonical prime-order typed EdDSA ROM
  scheme (instantiated at `ed25519SubgroupROMScheme`).
* `Cslib.Crypto.Protocols.EdDSABUFF.eddsaBuffCollisionGame`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eddsaMBSGame`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eddsaCEOGame`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eddsaDEOGame`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eddsaNRGame`: canonical ROM BUFF security games.

## Main results

* `Cslib.Crypto.Protocols.EdDSABUFF.isOraclePPT_eddsaToSchnorrForger`,
  `Cslib.Crypto.Protocols.EdDSABUFF.wordEufCmaGame_eddsaNativeROMScheme_eq`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eufCma_eddsaNativeROMScheme`: certified uniform strict-PPT
  EUF-CMA security of `eddsaNativeROMScheme` under `PrimeOrderGroupFamily.DiscreteLog`.
* `Cslib.Crypto.Protocols.EdDSABUFF.eddsaTypedROMScheme_correct`,
  `Cslib.Crypto.Protocols.EdDSABUFF.sufCma_implies_mr_fresh`: completeness and `UniqueResponses`
  upgrade from fresh `(m, (R, S))` pairs to fresh `(m, R)` commitments.
* `Cslib.Crypto.Protocols.EdDSABUFF.eddsa_mbs_rom_le`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eddsa_ceo_rom_le`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eddsa_deo_rom_le`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eddsa_nr_rom_le`: ROM BUFF bounds for MBS, CEO, DEO, and NR.
* `Cslib.Crypto.Protocols.EdDSABUFF.plainSchnorr_deo_break`: defensive counterexample showing DEO
  fails deterministically when `pk` is omitted from the challenge hash.

## References

* [S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032,
  January 2017][JosefssonLiusvaara2017], Sections 5.1.6–5.1.7.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.2 and 19.6.1, Exercises 19.14, 19.15, and 19.17(a).
* C. Cremers, S. Drijvers, L. Garratt, M. Fischlin, and B. Warinschi, *BUFFing Signature Schemes
  Beyond Unforgeability and the Case of Post-Quantum Signatures*, IEEE S&P 2021 (locator not
  verified).
* J. Brendel, C. Cremers, D. Jackson, and M. Zhao, *The Provable Security of Ed25519: Theory and
  Practice*, IEEE S&P 2021 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.EdDSABUFF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.Protocols.SigmaProtocol Cslib.Probability Cslib.Encoding
open _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Certified Uniform Strict-PPT EUF-CMA Reduction to Schnorr (`DiscreteLog`) -/

/-- Domain-separated EdDSA challenge-hash query in RFC 8032 order `(R, pk, msg)`. -/
structure EdDSAHashQuery where
  /-- Encoded commitment `R`. -/
  commitment : List Bool
  /-- Encoded public key `pk`. -/
  publicKey : List Bool
  /-- Signed message `msg`. -/
  message : List Bool
  deriving DecidableEq

/-- Encoding of `EdDSAHashQuery`: framed `commitment`, framed `publicKey`, then `message`. -/
enc_structure encEdDSAHashQuery : EdDSAHashQuery where
  commitment : encBits, publicKey : encBits, message : encBits

/-- Escape a bit list into a word with `true` at every even index (never a valid `encProd`). -/
@[expose] def escapeEven (w : List Bool) : List Bool :=
  (delimit w).take (2 * w.length)

private theorem escapeEven_eq_flatMap (w : List Bool) :
    escapeEven w = w.flatMap (fun b => [true, b]) := by
  have hlen : (w.flatMap (fun b => [true, b])).length = 2 * w.length := by
    induction w with
    | nil => rfl
    | cons b bs ih => simp [List.flatMap_cons]; omega
  rw [escapeEven, delimit, ← hlen, List.take_left]

private theorem escapeEven_injective : Function.Injective escapeEven := by
  intro w₁ w₂ h
  rw [escapeEven_eq_flatMap, escapeEven_eq_flatMap] at h
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons b bs => simp [List.flatMap_cons] at h
  | cons b₁ bs₁ ih =>
    cases w₂ with
    | nil => simp [List.flatMap_cons] at h
    | cons b₂ bs₂ =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨-, rfl, hrest⟩ := h
      exact congrArg (b₁ :: ·) (ih hrest)

private theorem escapeEven_ne_delimit_append (w u v : List Bool) :
    escapeEven w ≠ delimit u ++ v := by
  rw [escapeEven_eq_flatMap]
  intro h
  induction u generalizing w with
  | nil =>
    cases w with
    | nil => simp [delimit] at h
    | cons b bs => simp [delimit, List.flatMap_cons] at h
  | cons a as ih =>
    cases w with
    | nil => simp [delimit] at h
    | cons b bs =>
      simp only [List.flatMap_cons, delimit_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      exact ih bs h.2.2

/-- Polynomial-time check whether a word has a valid leading `delimit` frame. -/
@[expose] def isDelimitedWord (w : List Bool) : Bool :=
  let pair := (Decoder.bits.pair Decoder.bits).decode w
  encProd encBits encBits pair == w

private theorem isDelimitedWord_eq_true_iff (w : List Bool) :
    isDelimitedWord w = true ↔
      w = encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode w) := by
  simp only [isDelimitedWord, beq_iff_eq]
  exact eq_comm

private theorem isDelimitedWord_encProd (u v : List Bool) :
    isDelimitedWord (encProd encBits encBits (u, v)) = true := by
  simp [isDelimitedWord, Decoder.pair, Decoder.bits, encProd, undelimit_delimit_append,
    dropDelimited_delimit_append]

/-- Polynomial-time injective query remapping sending EdDSA challenge queries `(R, pk, msg)` for a
fixed public key `pk` to Schnorr challenge queries `(msg, R)`, and all other words injectively into
`escapeEven`. -/
@[expose] def eddsaToSchnorrQuery (pk q : List Bool) : List Bool :=
  if isDelimitedWord q then
    let outer := (Decoder.bits.pair Decoder.bits).decode q
    if isDelimitedWord outer.2 then
      let inner := (Decoder.bits.pair Decoder.bits).decode outer.2
      if inner.1 == pk then encProd encBits encBits (inner.2, outer.1)
      else escapeEven q
    else escapeEven q
  else escapeEven q

/-- On every RFC 8032 EdDSA hash point `(R, pk, msg)`, `eddsaToSchnorrQuery pk` produces the exact
Schnorr hash point `encProd encBits encBits (msg, R)`. -/
@[scoped grind =] theorem eddsaToSchnorrQuery_encEdDSAHashQuery (R pk msg : List Bool) :
    eddsaToSchnorrQuery pk (encEdDSAHashQuery ⟨R, pk, msg⟩) =
      encProd encBits encBits (msg, R) := by
  have henc : encEdDSAHashQuery ⟨R, pk, msg⟩ =
      encProd encBits encBits (R, encProd encBits encBits (pk, msg)) := by
    rw [encEdDSAHashQuery_apply]; rfl
  have hdec1 : (Decoder.bits.pair Decoder.bits).decode
      (encProd encBits encBits (R, encProd encBits encBits (pk, msg))) =
      (R, encProd encBits encBits (pk, msg)) := by
    simp [Decoder.pair, Decoder.bits, encProd, undelimit_delimit_append,
      dropDelimited_delimit_append]
  have hdec2 : (Decoder.bits.pair Decoder.bits).decode (encProd encBits encBits (pk, msg)) =
      (pk, msg) := by
    simp [Decoder.pair, Decoder.bits, encProd, undelimit_delimit_append,
      dropDelimited_delimit_append]
  rw [henc, eddsaToSchnorrQuery, isDelimitedWord_encProd]
  simp only [↓reduceIte, hdec1, isDelimitedWord_encProd, hdec2, beq_self_eq_true]

/-- For every fixed `pk`, `eddsaToSchnorrQuery pk` is injective on all bit words. -/
theorem eddsaToSchnorrQuery_injective (pk : List Bool) :
    Function.Injective (eddsaToSchnorrQuery pk) := by
  intro q₁ q₂ h
  have hcase : ∀ q,
      (∃ R msg, q = encEdDSAHashQuery ⟨R, pk, msg⟩ ∧
        eddsaToSchnorrQuery pk q = encProd encBits encBits (msg, R)) ∨
      eddsaToSchnorrQuery pk q = escapeEven q := by
    intro q
    unfold eddsaToSchnorrQuery
    by_cases h1 : isDelimitedWord q = true
    · simp only [h1, ↓reduceIte]
      set outer := (Decoder.bits.pair Decoder.bits).decode q
      by_cases h2 : isDelimitedWord outer.2 = true
      · simp only [h2, ↓reduceIte]
        set inner := (Decoder.bits.pair Decoder.bits).decode outer.2
        by_cases h3 : (inner.1 == pk) = true
        · simp only [h3, ↓reduceIte]
          left
          have hpk : inner.1 = pk := beq_iff_eq.mp h3
          have hq1 : q = encProd encBits encBits (outer.1, outer.2) :=
            (isDelimitedWord_eq_true_iff q).mp h1
          have hq2 : outer.2 = encProd encBits encBits (inner.1, inner.2) :=
            (isDelimitedWord_eq_true_iff outer.2).mp h2
          refine ⟨outer.1, inner.2, ?_, rfl⟩
          rw [encEdDSAHashQuery_apply, hq1, hq2, hpk]; rfl
        · exact Or.inr (by simp [h3])
      · exact Or.inr (by simp [h2])
    · exact Or.inr (by simp [h1])
  rcases hcase q₁ with ⟨R₁, m₁, rfl, h1⟩ | h1 <;>
    rcases hcase q₂ with ⟨R₂, m₂, rfl, h2⟩ | h2
  · rw [h1, h2] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((encProd encBits encBits).injective h)
    rfl
  · rw [h1, h2] at h
    exact absurd h.symm (escapeEven_ne_delimit_append q₂ m₁ R₁)
  · rw [h1, h2] at h
    exact absurd h (escapeEven_ne_delimit_append q₁ m₂ R₂)
  · rw [h1, h2] at h
    exact escapeEven_injective h

private theorem computableInPolyTime_isDelimitedWord :
    ComputableInPolyTime isDelimitedWord encBits encBool := by
  have hre : ComputableInPolyTime
      (fun w => encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode w))
      encBits encBits :=
    (Decoder.bits.pair Decoder.bits).computableInPolyTime.encoding_comp
  realize_ppt [isDelimitedWord]

/-- `eddsaToSchnorrQuery` is computable in plain polynomial time. -/
theorem computableInPolyTime_eddsaToSchnorrQuery :
    ComputableInPolyTime (fun p : List Bool × List Bool => eddsaToSchnorrQuery p.1 p.2)
      (encProd encBits encBits) encBits := by
  have hdel := computableInPolyTime_isDelimitedWord
  have hdec := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have henc : ComputableInPolyTime (fun p : List Bool × List Bool => encProd encBits encBits p)
      (encProd encBits encBits) encBits :=
    (by fun_prop : ComputableInPolyTime (id : List Bool × List Bool → _)
      (encProd encBits encBits) (encProd encBits encBits)).encoding_comp
  realize_ppt [eddsaToSchnorrQuery, escapeEven]

/-- Native word-level EdDSA signature scheme in the random-oracle model over a
`PrimeOrderGroupFamily`, using the actual key generator `schnorrSigKeyGen` and nonce sampler
`sampleExp` with RFC 8032-order public-key-binding challenge hashing `encEdDSAHashQuery (R, pk, m)`.
-/
noncomputable def eddsaNativeROMScheme (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ) :
    Scheme (List Bool) (List Bool × List Bool) (List Bool) (List Bool) (List Bool) (BitString m)
    where
  keyGen := (ProbComp.eval (F.schnorrSigKeyGen n d)).map fun keys => (keys.1, keys)
  SignCoins := ZMod (F.order d)
  signCoins _ _ := (ProbComp.eval (F.sampleExp n d)).map Nat.cast
  sign keys msg r :=
    let R := F.schnorrCommitBits (d, F.encScalar d r)
    (fun c => encProd encBits encBits
      (F.schnorrSignCoins (d, keys.2, msg, F.encScalar d r, List.ofFn c))) <$>
      OracleComp.query (encEdDSAHashQuery ⟨R, keys.1, msg⟩)
  verify pk msg sig :=
    let tz := (Decoder.bits.pair Decoder.bits).decode sig
    (fun c => F.schnorrSigVerifyBits (d, pk, msg, tz, List.ofFn c)) <$>
      OracleComp.query (encEdDSAHashQuery ⟨tz.1, pk, msg⟩)

/-- Explicit uniform strict oracle-PPT reduction turning any native EdDSA word forger into a
native Schnorr word forger by forwarding signing calls unchanged and remapping hash queries via
`eddsaToSchnorrQuery pk`, with unary reply-length cap `cap n`. -/
@[expose] def eddsaToSchnorrForger (cap : ℕ → ℕ)
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)) :
    ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool) :=
  fun n pk =>
    ProbOracleComp.simulate
      (fun req : Bool × List Bool =>
        if req.1 then
          List.take (cap n) <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
              (true, eddsaToSchnorrQuery pk req.2)
        else
          List.take (cap n) <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, req.2))
      (forger n pk)

/-- Uniform strict oracle-PPT certificate for `eddsaToSchnorrForger`. -/
theorem isOraclePPT_eddsaToSchnorrForger {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    {forger : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    IsOraclePPT (encProd encBits encBits) (eddsaToSchnorrForger cap forger) := by
  have hq := computableInPolyTime_eddsaToSchnorrQuery
  have hsim := hforger.isOraclePPTOn_simulate
    (input := encProd encUnary encBits) (operationEncoding := encBool)
    (prepare := id) (by fun_prop)
    (handler := fun (caller : ℕ × List Bool) (req : Bool × List Bool) =>
      if req.1 then
        List.take (cap caller.1) <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
            (true, eddsaToSchnorrQuery caller.2 req.2)
      else
        List.take (cap caller.1) <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, req.2))
    (by
      refine IsOraclePPTOn.ite (by realize_ppt) ?_ ?_
      · exact IsOraclePPTOn.query_take true (by realize_ppt) (by realize_ppt)
      · exact IsOraclePPTOn.query_take false (by realize_ppt) (by realize_ppt))
  exact hsim.isOraclePPT

/-- Pushing a memoized ROM oracle cache through an injective query map commutes with sampling. -/
theorem oracle_map_cache {α β Digest : Type} [DecidableEq α] [DecidableEq β]
    [Fintype Digest] [Nonempty Digest] (φ : α ↪ β) (a : α) (cache : List (α × Digest)) :
    (ROMSignature.oracle Digest a cache).map (Prod.map id (List.map (Prod.map φ id))) =
      ROMSignature.oracle Digest (φ a) (cache.map (Prod.map φ id)) := by
  have h := Cslib.memoize_map φ id (fun _ => PMF.uniformOfFintype Digest)
    (fun _ => PMF.uniformOfFintype Digest) (fun _ => by simp [PMF.monad_map_eq_map, PMF.map_id])
    a cache
  simpa only [ROMSignature.oracle, PMF.monad_map_eq_map, Prod.map_def, id_eq] using h

private lemma eddsaNative_step_comm (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ)
    (cap : ℕ) (hm : m ≤ cap) {pk sk : List Bool}
    (hsigCap : ∀ msg (r : ZMod (F.order d)) (c : BitString m),
      (encProd encBits encBits
        (F.schnorrSignCoins (d, sk, msg, F.encScalar d r, List.ofFn c))).length ≤ cap)
    (req : Bool × List Bool)
    (st : List (List Bool × BitString m) × List (List Bool)) :
    let φ : List Bool ↪ List Bool := ⟨eddsaToSchnorrQuery pk, eddsaToSchnorrQuery_injective pk⟩
    let mapSt : List (List Bool × BitString m) × List (List Bool) →
        List (List Bool × BitString m) × List (List Bool) :=
      Prod.map (List.map (Prod.map φ id)) id
    ((OracleComp.interpret (ROMSignature.handler (eddsaNativeROMScheme F n d m) (pk, sk))
        (wordQuery (encBitString m) req.1 req.2)).run st).map (Prod.map id mapSt) =
      ProbOracleComp.runWith
        (fun r => OracleComp.interpret (ROMSignature.handler (F.schnorrNativeROMScheme n d m) sk)
          (wordQuery (encBitString m) r.1 r.2))
        (if req.1 then List.take cap <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, φ req.2)
         else List.take cap <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, req.2))
        (mapSt st) := by
  intro φ mapSt
  rcases req with ⟨op, word⟩
  rcases st with ⟨cache, signed⟩
  cases op with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, wordQuery, OracleComp.interpret_query, ROMSignature.handler,
      eddsaNativeROMScheme, PrimeOrderGroupFamily.schnorrNativeROMScheme,
      PrimeOrderGroupFamily.schnorrEncodedROMScheme, OracleComp.interpret_map, StateT.run_map,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.monad_map_eq_map,
      PMF.map_bind, PMF.bind_map, mapSt, Function.comp_def, Prod.map_apply, id_eq]
    dsimp only [StateT.run]
    simp only [PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    have hcomm := oracle_map_cache φ
      (encEdDSAHashQuery ⟨F.schnorrCommitBits (d, F.encScalar d (r : ZMod (F.order d))), pk, word⟩)
      cache
    have hq : φ (encEdDSAHashQuery
          ⟨F.schnorrCommitBits (d, F.encScalar d (r : ZMod (F.order d))), pk, word⟩) =
        encProd encBits encBits
          (word, F.schnorrCommitBits (d, F.encScalar d (r : ZMod (F.order d)))) :=
      eddsaToSchnorrQuery_encEdDSAHashQuery _ _ _
    rw [hq] at hcomm
    rw [← hcomm, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ⟨c, cache'⟩ => ?_)
    simp only [Function.comp_def, Prod.map_apply, id_eq,
      List.take_of_length_le (hsigCap word (r : ZMod (F.order d)) c)]
  | true =>
    simp only [↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, wordQuery,
      OracleComp.interpret_map, OracleComp.interpret_query, ROMSignature.handler,
      mapSt, Prod.map_apply, id_eq]
    simp only [Functor.map, StateT.map, StateT.run, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq]
    rw [← oracle_map_cache φ word cache, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ⟨c, cache'⟩ => ?_)
    have hclen : (encBitString m c).length ≤ cap := by
      simpa only [encBitString, Function.Embedding.coeFn_mk, List.length_ofFn] using hm
    simp only [Function.comp_def, Prod.map_apply, id_eq, List.take_of_length_le hclen]

/-- Exact game equality between `wordEufCmaGame` of `eddsaNativeROMScheme` on `forger` and
`wordEufCmaGame` of `schnorrNativeROMScheme` on `eddsaToSchnorrForger cap forger`, whenever `cap n`
bounds the digest width `m` and every supported signing reply length. -/
theorem wordEufCmaGame_eddsaNativeROMScheme_eq (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (m : ℕ) (cap : ℕ → ℕ) (hm : m ≤ cap n)
    (hsigCap : ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support,
      ∀ msg (r : ZMod (F.order d)) (c : BitString m),
        (encProd encBits encBits
          (F.schnorrSignCoins (d, keys.2, msg, F.encScalar d r, List.ofFn c))).length ≤ cap n)
    (forger : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) :
    wordEufCmaGame (encBitString m) (eddsaNativeROMScheme F n d m) forger =
      wordEufCmaGame (encBitString m) (F.schnorrNativeROMScheme n d m)
        (fun pk => eddsaToSchnorrForger cap (fun _ => forger) n pk) := by
  rw [wordEufCmaGame_eq_handler_bind, wordEufCmaGame_eq_handler_bind]
  change ((ProbComp.eval (F.schnorrSigKeyGen n d)).map fun keys => (keys.1, keys)).bind _ =
    (ProbComp.eval (F.schnorrSigKeyGen n d)).bind _
  rw [PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  let φ : List Bool ↪ List Bool := ⟨eddsaToSchnorrQuery pk, eddsaToSchnorrQuery_injective pk⟩
  let mapSt : List (List Bool × BitString m) × List (List Bool) →
      List (List Bool × BitString m) × List (List Bool) :=
    Prod.map (List.map (Prod.map φ id)) id
  dsimp only [Function.comp_def]
  rw [run_interpret_routeWordProgram, run_interpret_routeWordProgram]
  simp only [eddsaToSchnorrForger, ProbOracleComp.runWith_simulate_eta]
  have hrun := ProbOracleComp.runWith_map_state
    (fun r => OracleComp.interpret
      (ROMSignature.handler (eddsaNativeROMScheme F n d m) (pk, sk))
      (wordQuery (encBitString m) r.1 r.2))
    (fun req st => ProbOracleComp.runWith
      (fun r => OracleComp.interpret
        (ROMSignature.handler (F.schnorrNativeROMScheme n d m) sk)
        (wordQuery (encBitString m) r.1 r.2))
      (if req.1 then List.take (cap n) <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
            (true, eddsaToSchnorrQuery pk req.2)
       else List.take (cap n) <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, req.2)) st)
    mapSt (eddsaNative_step_comm F n d m (cap n) hm (hsigCap (pk, sk) hkeys)) (forger pk) ([], [])
  change (ProbOracleComp.runWith _ (forger pk) ([], [])).bind _ =
    (ProbOracleComp.runWith _ (forger pk) (mapSt ([], []))).bind _
  rw [← hrun, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨msg, sig⟩, cache, signed⟩ => ?_)
  simp only [Function.comp_def, Prod.map_apply, id_eq, mapSt, eddsaNativeROMScheme,
    PrimeOrderGroupFamily.schnorrNativeROMScheme, PrimeOrderGroupFamily.schnorrEncodedROMScheme,
    OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map, PMF.monad_map_eq_map,
    PMF.monad_bind_eq_bind, PMF.bind_map]
  dsimp only [StateT.run]
  have hver := oracle_map_cache φ
    (encEdDSAHashQuery ⟨((Decoder.bits.pair Decoder.bits).decode sig).1, pk, msg⟩) cache
  have hq : φ (encEdDSAHashQuery ⟨((Decoder.bits.pair Decoder.bits).decode sig).1, pk, msg⟩) =
      encProd encBits encBits (msg, ((Decoder.bits.pair Decoder.bits).decode sig).1) :=
    eddsaToSchnorrQuery_encEdDSAHashQuery _ _ _
  rw [hq] at hver
  rw [← hver, PMF.bind_map]
  rfl

private lemma length_bits_mono {a b : ℕ} (hab : a ≤ b) : a.bits.length ≤ b.bits.length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size hab

/-- Every polynomial-length group description schedule admits a polynomial reply-length cap
dominating both `width n`-bit challenges and encoded native Schnorr/EdDSA signatures. -/
theorem exists_poly_replyCap {F : PrimeOrderGroupFamily} {description : ℕ → F.Desc}
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ (c e : ℕ), ∀ n,
      ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n (description n))).support,
      ∀ msg (r : ZMod (F.order (description n))) (cBit : BitString (width n)),
        (encProd encBits encBits
          (F.schnorrSignCoins (description n, keys.2, msg, F.encScalar (description n) r,
            List.ofFn cBit))).length ≤ width n + c * (n + 1) ^ e := by
  obtain ⟨genC, genD, hgenLen⟩ := F.isPPTOn_schnorrSigKeyGen.length_le
  obtain ⟨ordC, ordD, hordLen⟩ := F.computableInPolyTime_order.isPPTOn.length_le
  obtain ⟨sigC, sigD, hsigLen⟩ := F.computableInPolyTime_schnorrSignCoins.isPPTOn.length_le
  obtain ⟨wC, wD, hwLen⟩ := hwidth.isPPTOn.length_le
  have hpoly : PolynomiallyBounded fun n =>
      sigC * (2 * (F.encDesc (description n)).length + 2 +
        (2 * (genC * (2 * n + 2 + (F.encDesc (description n)).length + 1) ^ genD) + 2 +
          (2 + (2 * (ordC * ((F.encDesc (description n)).length + 1) ^ ordD) + 2 +
            wC * (n + 1) ^ wD))) + 1) ^ sigD := by
    have hskB : PolynomiallyBounded fun n =>
        genC * (2 * n + 2 + (F.encDesc (description n)).length + 1) ^ genD := by
      fun_prop
    have hrB : PolynomiallyBounded fun n =>
        ordC * ((F.encDesc (description n)).length + 1) ^ ordD := by
      fun_prop
    have hwB : PolynomiallyBounded fun n => wC * (n + 1) ^ wD := by fun_prop
    have hinner : PolynomiallyBounded fun n =>
        2 * (F.encDesc (description n)).length + 2 +
          (2 * (genC * (2 * n + 2 + (F.encDesc (description n)).length + 1) ^ genD) + 2 +
            (2 + (2 * (ordC * ((F.encDesc (description n)).length + 1) ^ ordD) + 2 +
              wC * (n + 1) ^ wD))) + 1 := by
      fun_prop
    exact (PolynomiallyBounded.const sigC).mul (hinner.pow sigD)
  obtain ⟨c, e, hce⟩ := polynomiallyBounded_iff_le.mp hpoly
  refine ⟨c, e, fun n keys hkeys msg r cBit => ?_⟩
  have hignore :
      F.schnorrSignCoins (description n, keys.2, msg, F.encScalar (description n) r,
        List.ofFn cBit) =
      F.schnorrSignCoins (description n, keys.2, [], F.encScalar (description n) r,
        List.ofFn cBit) := rfl
  rw [hignore]
  have hlenOut := hsigLen (description n, keys.2, [], F.encScalar (description n) r, List.ofFn cBit)
    (F.schnorrSignCoins (description n, keys.2, [], F.encScalar (description n) r, List.ofFn cBit))
    (by simp)
  have hsk : keys.2.length ≤
      genC * (2 * n + 2 + (F.encDesc (description n)).length + 1) ^ genD := by
    have h1 := length_le_encProd_right encBits encBits keys
    have h2 := hgenLen (n, description n) keys hkeys
    have h2' : ((encProd encBits encBits) keys).length ≤
        genC * (2 * n + 2 + (F.encDesc (description n)).length + 1) ^ genD := by
      refine h2.trans ?_
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      gcongr
      omega
    exact h1.trans h2'
  have hr : (F.encScalar (description n) r).length ≤
      ordC * ((F.encDesc (description n)).length + 1) ^ ordD := by
    have : NeZero (F.order (description n)) := ⟨(F.prime_order (description n)).ne_zero⟩
    have hbits : r.val.bits.length ≤ (F.order (description n)).bits.length :=
      length_bits_mono (ZMod.val_lt r).le
    exact hbits.trans (hordLen (description n) (F.order (description n)) (by simp))
  have hw : width n ≤ wC * (n + 1) ^ wD := by
    have := hwLen n (width n) (by simp)
    simpa only [encUnary_apply, List.length_replicate] using this
  have harg :
      (encProd F.encDesc (encProd encBits (encProd encBits (encProd encBits encBits)))
        (description n, keys.2, [], F.encScalar (description n) r, List.ofFn cBit)).length ≤
      2 * (F.encDesc (description n)).length + 2 +
        (2 * (genC * (2 * n + 2 + (F.encDesc (description n)).length + 1) ^ genD) + 2 +
          (2 + (2 * (ordC * ((F.encDesc (description n)).length + 1) ^ ordD) + 2 +
            wC * (n + 1) ^ wD))) := by
    simp only [length_encProd, coe_encBits, id_eq, List.length_nil, List.length_ofFn]
    omega
  have hbound :
      (encProd encBits encBits (F.schnorrSignCoins (description n, keys.2, [],
        F.encScalar (description n) r, List.ofFn cBit))).length ≤ c * (n + 1) ^ e :=
    (hlenOut.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right harg 1) _))).trans
      (hce n)
  exact hbound.trans (Nat.le_add_left _ _)

/-- **Certified Uniform Strict-PPT EUF-CMA Security of EdDSA under `DiscreteLog`**:
under the same group-family and challenge-width assumptions as
`PrimeOrderGroupFamily.DiscreteLog.eufCma_schnorrNativeROMScheme`, `eddsaNativeROMScheme`
(with RFC 8032 public-key-binding `H(R ∥ pk ∥ msg)`) is EUF-CMA secure in the random-oracle model
against every uniform strict oracle-PPT word forger via the explicit certified reduction
`eddsaToSchnorrForger`. -/
theorem eufCma_eddsaNativeROMScheme {F : PrimeOrderGroupFamily} {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => eddsaNativeROMScheme F n (description n) (width n)) := by
  obtain ⟨c, e, hcapBound⟩ := exists_poly_replyCap hdescription hwidth
  let cap : ℕ → ℕ := fun n => width n + c * (n + 1) ^ e
  have hcap : ComputableInPolyTime cap encUnary encUnary := by
    dsimp only [cap]; realize_ppt
  have hschnorr := PrimeOrderGroupFamily.DiscreteLog.eufCma_schnorrNativeROMScheme
    hDL hdescription hwidth hwq hchallenge
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  have hred := hschnorr.negligible (eddsaToSchnorrForger cap program)
    (isOraclePPT_eddsaToSchnorrForger hcap hprogram)
  refine hred.congr fun n => ?_
  rw [wordEufCmaGame_eddsaNativeROMScheme_eq F n (description n) (width n) cap
    (Nat.le_add_right _ _) (hcapBound n)]
  rfl

/-! ### 2. Canonical Typed EdDSA Scheme and SUF-CMA via `UniqueResponses` + `ForkingReduction` -/

/-- Any `(v, cache')` in the support of `memoize dist key cache` records `key ↦ v` and preserves
all previously cached lookups. -/
theorem mem_support_memoize_lookup {Key Val : Type} [DecidableEq Key]
    {dist : Key → PMF Val} {key : Key} {cache cache' : List (Key × Val)} {v : Val}
    (h : (v, cache') ∈ (memoize dist key cache).support) :
    cache'.lookup key = some v ∧
      ∀ k u, cache.lookup k = some u → cache'.lookup k = some u := by
  cases hlk : cache.lookup key with
  | some w =>
    rw [memoize_of_some _ _ _ _ hlk, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨hlk, fun _ _ hu => hu⟩
  | none =>
    simp only [memoize_of_none _ _ _ hlk, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
    obtain ⟨w, -, hEq⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    refine ⟨by simp, fun k u hu => ?_⟩
    have hne : k ≠ key := fun hk => by subst hk; exact Option.some_ne_none u (hu.symm.trans hlk)
    simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, hu]

section TypedEdDSA

variable {q : ℕ} [Fact q.Prime] {G C M : Type} [AddCommGroup G] [Module (ZMod q) G]
  [DecidableEq G] [DecidableEq M] [Fintype C] [Nonempty C]

/-- Canonical prime-order typed EdDSA signature scheme in the random-oracle model:
keys lie in the prime-order group `G` (`pk = sk • g`), responses are canonical scalars
`S : ZMod q` (enforcing `S < q`), and the random oracle hashes `(R, pk, m)` in RFC 8032 order. -/
noncomputable def eddsaTypedROMScheme (ι : C ↪ ZMod q) (g : G) :
    Scheme G (ZMod q × G) M (G × ZMod q) (G × G × M) C where
  keyGen := (schnorrKeyGen (q := q) g).map fun key => (key.2, key)
  SignCoins := G × (schnorr ι g).State
  signCoins sk _ := (schnorr ι g).commit sk.1 sk.2
  sign sk m coins :=
    (fun c => (coins.1, (schnorr ι g).respond sk.1 sk.2 coins.2 c)) <$>
      OracleComp.query (spec := fun _ : G × G × M => C) (coins.1, sk.2, m)
  verify pk m σ :=
    (fun c => (schnorr ι g).verify pk σ.1 c σ.2) <$>
      OracleComp.query (spec := fun _ : G × G × M => C) (σ.1, pk, m)

/-- Completeness of `eddsaTypedROMScheme`: every honest signature verifies. -/
theorem eddsaTypedROMScheme_correct (ι : C ↪ ZMod q) (g : G) :
    (eddsaTypedROMScheme (M := M) ι g).Correct := by
  intro _ hkeys m coins hcoins _ _ hsigned _ hverified
  simp only [eddsaTypedROMScheme, PMF.mem_support_map_iff] at hkeys
  obtain ⟨⟨sk, pk⟩, hsk, hEq⟩ := hkeys
  have hpk : pk = sk • g := (mem_support_schnorrKeyGen hsk).symm
  cases hEq
  simp only [eddsaTypedROMScheme, OracleComp.interpret_map, OracleComp.interpret_query,
    StateT.run_map, PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hsigned hverified
  obtain ⟨⟨c, cache₁⟩, hr, hsigEq⟩ := hsigned
  obtain ⟨r', hr', hverEq⟩ := hverified
  cases hsigEq
  cases hverEq
  have hlk :=
    (mem_support_memoize_lookup (by simpa only [ROMSignature.oracle, StateT.run] using hr)).1
  have hr'Eq : r' = (c, cache₁) := by
    change r' ∈ (ROMSignature.oracle C (coins.1, pk, m) cache₁).support at hr'
    rw [ROMSignature.oracle, memoize_of_some _ _ _ _ hlk, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hr'
    exact hr'
  subst hr'Eq
  exact schnorr_complete.accepts_of_mem_support_commit hpk.symm hcoins c

/-- Instantiation of `eddsaTypedROMScheme` on the prime-order subgroup `Ed25519Subgroup` of
`Ed25519` (`q = ell25519`, base point `Ed25519.basePoint`). -/
noncomputable abbrev ed25519SubgroupROMScheme {C M : Type}
    (ι : C ↪ ZMod Ed25519.ell25519) :
    Scheme Ed25519.Ed25519Subgroup (ZMod Ed25519.ell25519 × Ed25519.Ed25519Subgroup) M
      (Ed25519.Ed25519Subgroup × ZMod Ed25519.ell25519)
      (Ed25519.Ed25519Subgroup × Ed25519.Ed25519Subgroup × M) C :=
  eddsaTypedROMScheme ι ⟨Ed25519.basePoint, AddSubgroup.mem_zmultiples Ed25519.basePoint⟩

omit [Fintype C] [Nonempty C] in
/-- **Response-Uniqueness Upgrade (`SUF-CMA → (m, R)`-freshness)**: for canonical prime-order
EdDSA (`g ≠ 0`), any accepting forgery `(m, (R, S))` that is fresh as a message-signature pair
against a cache-consistent signing log must have a fresh `(m, R)` commitment pair. -/
theorem sufCma_implies_mr_fresh (ι : C ↪ ZMod q) {g : G} (hg : g ≠ 0) {pk : G}
    {pairs : List (M × (G × ZMod q))} {cache : List ((G × G × M) × C)}
    (hinv : ∀ m' R' S', (m', (R', S')) ∈ pairs → ∃ c, cache.lookup (R', pk, m') = some c ∧
      (schnorr ι g).Accepts pk R' c S')
    {m : M} {R : G} {S : ZMod q} {c : C}
    (hc : cache.lookup (R, pk, m) = some c ∨ cache.lookup (R, pk, m) = none)
    (hacc : (schnorr ι g).verify pk R c S = true)
    (hfresh : !pairs.contains (m, (R, S)) = true) :
    !(pairs.map fun entry => let (m', (R', _)) := entry; (m', R')).contains (m, R) = true := by
  simp only [Bool.not_eq_true', Bool.eq_false_iff, List.contains_eq_mem,
    decide_eq_true_eq] at hfresh ⊢
  intro hmap
  obtain ⟨⟨m', R', S'⟩, hmem, hEq⟩ := List.mem_map.mp (of_decide_eq_true hmap)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  obtain ⟨c', hc', hacc'⟩ := hinv m' R' S' hmem
  rcases hc with hsome | hnone
  · have hceq : c' = c := Option.some.inj (hc'.symm.trans hsome)
    subst hceq
    have huniq := schnorr_uniqueResponses (ι := ι) (smul_left_injective (ZMod q) hg) pk _ _ S S'
      hacc hacc'
    subst huniq
    exact hfresh (decide_eq_true hmem)
  · exact absurd (hc'.symm.trans hnone) (Option.some_ne_none c')

end TypedEdDSA

/-! ### 3. BUFF Security (`MBS`, `CEO`, `DEO`, `NR`) and Missing-PK-Binding Counterexample -/

section BUFF

variable {q : ℕ} [Fact q.Prime] {G C M : Type} [AddCommGroup G] [Module (ZMod q) G]
  [DecidableEq G] [DecidableEq M] [Fintype C] [Nonempty C]

/-- Bad cache event underlying EdDSA BUFF security (`MBS`, `CEO`, `DEO`): two distinct random-oracle
queries `(R₁, pk₁, m₁) ≠ (R₂, pk₂, m₂)` with nonzero public keys `pk₁ ≠ 0` and `pk₂ ≠ 0` yield
equal challenge terms `ι c₁ • pk₁ = ι c₂ • pk₂`. -/
private def EdDSABuffBad (ι : C ↪ ZMod q) (cache : List ((G × G × M) × C)) : Prop :=
  ∃ e₁ ∈ cache, ∃ e₂ ∈ cache,
    e₁.1 ≠ e₂.1 ∧ e₁.1.2.1 ≠ 0 ∧ e₂.1.2.1 ≠ 0 ∧ ι e₁.2 • e₁.1.2.1 = ι e₂.2 • e₂.1.2.1

omit [DecidableEq G] [Fintype C] [Nonempty C] in
/-- For a nonzero element `pk` of a prime-order `ZMod q`-module, `c ↦ ι c • pk` is injective. -/
private lemma smul_embedding_injective (ι : C ↪ ZMod q) {pk : G} (hpk : pk ≠ 0) :
    Function.Injective fun c : C => ι c • pk := fun _ _ h =>
  ι.injective (smul_left_injective (ZMod q) hpk h)

/-- Single-step bad-event probability for `EdDSABuffBad`: from a good cache, one query to
`memoize (fun _ => PMF.uniformOfFintype C)` triggers `EdDSABuffBad` with probability at most
`cache.length / |C|`. -/
private theorem step_eddsaBuffBad_le (ι : C ↪ ZMod q) (key : G × G × M)
    (cache : List ((G × G × M) × C)) (hgood : ¬EdDSABuffBad ι cache) :
    (memoize (fun _ => PMF.uniformOfFintype C) key cache).toOuterMeasure
      {x | EdDSABuffBad ι x.2} ≤ cache.length * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  cases hlk : cache.lookup key with
  | some c =>
    simp [memoize_of_some _ _ _ _ hlk, PMF.monad_pure_eq_pure, hgood]
  | none =>
    have hmap : (PMF.uniformOfFintype C >>= fun c => pure (c, (key, c) :: cache)) =
        (PMF.uniformOfFintype C).map fun c => (c, (key, c) :: cache) := PMF.bind_pure_comp _ _
    rw [memoize_of_none _ _ _ hlk, hmap, PMF.toOuterMeasure_map_apply]
    by_cases hpk : key.2.1 = 0
    · have hempty : (fun c => (c, (key, c) :: cache)) ⁻¹' {x | EdDSABuffBad ι x.2} = ∅ := by
        ext c
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨e₁, he₁, e₂, he₂, hne, h1, h2, heq⟩
        rcases List.mem_cons.mp he₁ with rfl | he₁' <;>
          rcases List.mem_cons.mp he₂ with rfl | he₂'
        · exact hne rfl
        · exact h1 hpk
        · exact h2 hpk
        · exact hgood ⟨e₁, he₁', e₂, he₂', hne, h1, h2, heq⟩
      simp [hempty]
    · have hsub : (fun c => (c, (key, c) :: cache)) ⁻¹' {x | EdDSABuffBad ι x.2} ⊆
          {c : C | ι c • key.2.1 ∈ cache.map fun e => ι e.2 • e.1.2.1} := by
        intro c ⟨e₁, he₁, e₂, he₂, hne, h1, h2, heq⟩
        simp only [Set.mem_ofPred_eq, List.mem_map]
        rcases List.mem_cons.mp he₁ with rfl | he₁' <;>
          rcases List.mem_cons.mp he₂ with rfl | he₂'
        · exact absurd rfl hne
        · exact ⟨e₂, he₂', heq.symm⟩
        · exact ⟨e₁, he₁', heq⟩
        · exact absurd ⟨e₁, he₁', e₂, he₂', hne, h1, h2, heq⟩ hgood
      refine (MeasureTheory.measure_mono hsub).trans ?_
      have hpoint (y : G) :
          (PMF.uniformOfFintype C).toOuterMeasure {c : C | ι c • key.2.1 = y} ≤
            (Fintype.card C : ℝ≥0∞)⁻¹ := by
        classical
        have hcard : (Finset.univ.filter fun c : C => ι c • key.2.1 = y).card ≤ 1 :=
          Finset.card_le_one.mpr fun a ha b hb =>
            smul_embedding_injective ι hpk
              ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        rw [Probability.PMF.toOuterMeasure_uniformOfFintype]
        calc ((Finset.univ.filter fun c : C => c ∈ {c : C | ι c • key.2.1 = y}).card : ℝ≥0∞) *
              (Fintype.card C : ℝ≥0∞)⁻¹
            ≤ 1 * (Fintype.card C : ℝ≥0∞)⁻¹ := by
              gcongr
              exact_mod_cast hcard
          _ = (Fintype.card C : ℝ≥0∞)⁻¹ := one_mul _
      simpa only [List.length_map] using
        Probability.PMF.toOuterMeasure_mem_list_le (PMF.uniformOfFintype C)
          (fun c : C => ι c • key.2.1) hpoint (cache.map fun e => ι e.2 • e.1.2.1)

private lemma mem_of_lookup_eq_some {Key Val : Type} [DecidableEq Key] :
    ∀ {l : List (Key × Val)} {k : Key} {v : Val}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp at h
  | (k', v') :: tl, k, v, h => by
    by_cases hk : k = k'
    · subst hk
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

/-- General `q`-query triangular union bound for `EdDSABuffBad`: any adaptive randomized program
making at most `Q` random-oracle queries starting from an empty cache triggers `EdDSABuffBad` with
probability at most `Q.choose 2 / |C|`. -/
private theorem toOuterMeasure_eddsaBuffBad_le (ι : C ↪ ZMod q) {α : Type}
    {prog : ProbOracleComp (fun _ : G × G × M => C) α} {Q : ℕ}
    (hQ : prog.IsQueryBounded Q) :
    (ProbOracleComp.runWith (memoize (fun _ => PMF.uniformOfFintype C)) prog []).toOuterMeasure
      {x | EdDSABuffBad ι x.2} ≤ (Q.choose 2 : ℝ≥0∞) / Fintype.card C := by
  have h := ProbOracleComp.toOuterMeasure_bad_choose_two_le
    (handler := memoize (fun _ : G × G × M => PMF.uniformOfFintype C))
    (bad := EdDSABuffBad ι) List.length (Fintype.card C : ℝ≥0∞)⁻¹
    (step_eddsaBuffBad_le ι)
    (fun key c _ _ hx _ => RandomOracle.length_le_of_mem_support_memoize _ key c hx)
    hQ (by rintro ⟨e, he, _⟩; exact List.not_mem_nil he)
  simpa only [List.length_nil, mul_zero, zero_add, div_eq_mul_inv] using h

/-- Unified BUFF collision experiment (covering malicious-key MBS, CEO, and DEO simultaneously):
the adversary `A` queries the random oracle `H : G × G × M → C` and outputs
`(pk₁, pk₂, m₁, m₂, (R, S))`, winning if `pk₁ ≠ 0`, `pk₂ ≠ 0`, `(pk₁, m₁) ≠ (pk₂, m₂)`, and
`(R, S)` verifies under both `(pk₁, m₁)` and `(pk₂, m₂)`. -/
noncomputable def eddsaBuffCollisionGame (ι : C ↪ ZMod q) (g : G)
    (A : ProbOracleComp (fun _ : G × G × M => C) (G × G × M × M × (G × ZMod q))) : Game :=
  (ProbOracleComp.runWith (ROMSignature.oracle C) (do
    let (pk₁, pk₂, m₁, m₂, (R, S)) ← A
    let c₁ ← ProbOracleComp.query (R, pk₁, m₁)
    let c₂ ← ProbOracleComp.query (R, pk₂, m₂)
    return decide (pk₁ ≠ 0 ∧ pk₂ ≠ 0 ∧ (pk₁, m₁) ≠ (pk₂, m₂)) &&
      (schnorr ι g).verify pk₁ R c₁ S && (schnorr ι g).verify pk₂ R c₂ S) []).map Prod.fst

/-- **Unified BUFF ROM Bound (covers malicious-key MBS, CEO, and DEO):** any `Qro`-query randomized
adversary wins `eddsaBuffCollisionGame` with probability at most `(Qro + 2).choose 2 / |C|`. -/
theorem eddsa_buffCollision_rom_le (ι : C ↪ ZMod q) (g : G)
    {A : ProbOracleComp (fun _ : G × G × M => C) (G × G × M × M × (G × ZMod q))} {Qro : ℕ}
    (hQ : A.IsQueryBounded Qro) :
    (Game.succProbability (eddsaBuffCollisionGame ι g A) : ℝ) ≤
      ((Qro + 2).choose 2 : ℝ) / Fintype.card C := by
  let prog : ProbOracleComp (fun _ : G × G × M => C) Bool := do
    let (pk₁, pk₂, m₁, m₂, (R, S)) ← A
    let c₁ ← ProbOracleComp.query (R, pk₁, m₁)
    let c₂ ← ProbOracleComp.query (R, pk₂, m₂)
    return decide (pk₁ ≠ 0 ∧ pk₂ ≠ 0 ∧ (pk₁, m₁) ≠ (pk₂, m₂)) &&
      (schnorr ι g).verify pk₁ R c₁ S && (schnorr ι g).verify pk₂ R c₂ S
  have hprogQ : prog.IsQueryBounded (Qro + 2) := by
    refine hQ.bind fun ⟨pk₁, pk₂, m₁, m₂, R, S⟩ => ?_
    change OracleComp.IsCostBounded _ _ (1 + (1 + 0))
    exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
  have hbad := toOuterMeasure_eddsaBuffBad_le ι hprogQ
  have hwin_le :
      (eddsaBuffCollisionGame ι g A) true ≤
        (ProbOracleComp.runWith (ROMSignature.oracle C) prog []).toOuterMeasure
          {x | EdDSABuffBad ι x.2} := by
    change ((ProbOracleComp.runWith (ROMSignature.oracle C) prog []).map Prod.fst) true ≤ _
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun ⟨b, cache⟩ => ?_
    by_cases hmem : (b, cache) ∈ (ProbOracleComp.runWith (ROMSignature.oracle C) prog []).support
    · by_cases hb : (b, cache) ∈ Prod.fst ⁻¹' {true}
      · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hb
        subst hb
        have hbadMem : EdDSABuffBad ι cache := by
          simp only [prog, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
          obtain ⟨⟨⟨pk₁, pk₂, m₁, m₂, R, S⟩, cache₀⟩, -,
            ⟨c₁, cache₁⟩, hc₁, ⟨c₂, cache₂⟩, hc₂, hEq⟩ := hmem
          obtain ⟨hres, rfl⟩ := Prod.mk.inj hEq
          have hlk1 := mem_support_memoize_lookup hc₁
          have hlk2 := mem_support_memoize_lookup hc₂
          have hmem1 : ((R, pk₁, m₁), c₁) ∈ cache := mem_of_lookup_eq_some (hlk2.2 _ _ hlk1.1)
          have hmem2 : ((R, pk₂, m₂), c₂) ∈ cache := mem_of_lookup_eq_some hlk2.1
          have hres' : (pk₁ ≠ 0 ∧ pk₂ ≠ 0 ∧ (pk₁, m₁) ≠ (pk₂, m₂)) ∧
              (schnorr ι g).verify pk₁ R c₁ S = true ∧
              (schnorr ι g).verify pk₂ R c₂ S = true := by
            simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hres.symm
          obtain ⟨⟨hpk1, hpk2, hdiff⟩, hacc1, hacc2⟩ := hres'
          have h1 := schnorr_accepts_iff.mp hacc1
          have h2 := schnorr_accepts_iff.mp hacc2
          have hqne : (R, pk₁, m₁) ≠ (R, pk₂, m₂) := fun h => hdiff (Prod.mk.inj h).2
          exact ⟨((R, pk₁, m₁), c₁), hmem1, ((R, pk₂, m₂), c₂), hmem2, hqne, hpk1, hpk2,
            add_left_cancel (h1.symm.trans h2)⟩
        simp [Set.indicator, hbadMem]
      · simp [Set.indicator, hb]
    · have hz : (ProbOracleComp.runWith (ROMSignature.oracle C) prog []) (b, cache) = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr hmem
      simp [Set.indicator, hz]
  have hle : (eddsaBuffCollisionGame ι g A) true ≤
      ((Qro + 2).choose 2 : ℝ≥0∞) / Fintype.card C := hwin_le.trans hbad
  rw [Game.coe_succProbability]
  have hreal := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _)
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))).mpr hle
  ennreal_to_real at hreal
  exact hreal

/-- **MBS (Message-Bound Signatures) game**: adversary chooses a nonzero `pk`, distinct messages
`m₁ ≠ m₂`, and a single signature `(R, S)` verifying under both `(pk, m₁)` and `(pk, m₂)`. -/
noncomputable def eddsaMBSGame (ι : C ↪ ZMod q) (g : G)
    (A : ProbOracleComp (fun _ : G × G × M => C) (G × M × M × (G × ZMod q))) : Game :=
  eddsaBuffCollisionGame ι g
    (A.map fun (pk, m₁, m₂, σ) => (pk, pk, m₁, m₂, σ))

/-- **CEO (Conservative Exclusive Ownership) game**: adversary chooses distinct nonzero keys
`pk₁ ≠ pk₂`, a message `m`, and a signature `(R, S)` verifying under both `(pk₁, m)` and `(pk₂, m)`.
-/
noncomputable def eddsaCEOGame (ι : C ↪ ZMod q) (g : G)
    (A : ProbOracleComp (fun _ : G × G × M => C) (G × G × M × (G × ZMod q))) : Game :=
  eddsaBuffCollisionGame ι g
    (A.map fun (pk₁, pk₂, m, σ) => (pk₁, pk₂, m, m, σ))

/-- **DEO (Destructive Exclusive Ownership) game**: adversary chooses distinct nonzero keys
`pk₁ ≠ pk₂`, distinct messages `m₁ ≠ m₂`, and a single signature `(R, S)` verifying under both
`(pk₁, m₁)` and `(pk₂, m₂)`. -/
noncomputable def eddsaDEOGame (ι : C ↪ ZMod q) (g : G)
    (A : ProbOracleComp (fun _ : G × G × M => C) (G × G × M × M × (G × ZMod q))) : Game :=
  eddsaBuffCollisionGame ι g A

/-- **EdDSA MBS ROM Bound**: any `Qro`-query adversary breaks Message-Bound Signatures (even for a
maliciously chosen nonzero `pk`) with probability at most `(Qro + 2).choose 2 / |C|`. -/
theorem eddsa_mbs_rom_le (ι : C ↪ ZMod q) (g : G)
    {A : ProbOracleComp (fun _ : G × G × M => C) (G × M × M × (G × ZMod q))} {Qro : ℕ}
    (hQ : A.IsQueryBounded Qro) :
    (Game.succProbability (eddsaMBSGame ι g A) : ℝ) ≤
      ((Qro + 2).choose 2 : ℝ) / Fintype.card C :=
  eddsa_buffCollision_rom_le ι g ((OracleComp.isCostBounded_map_iff _ _ _).mpr hQ)

/-- **EdDSA CEO ROM Bound**: any `Qro`-query adversary breaks Conservative Exclusive Ownership
(even for maliciously chosen nonzero keys `pk₁ ≠ pk₂`) with probability at most
`(Qro + 2).choose 2 / |C|`. -/
theorem eddsa_ceo_rom_le (ι : C ↪ ZMod q) (g : G)
    {A : ProbOracleComp (fun _ : G × G × M => C) (G × G × M × (G × ZMod q))} {Qro : ℕ}
    (hQ : A.IsQueryBounded Qro) :
    (Game.succProbability (eddsaCEOGame ι g A) : ℝ) ≤
      ((Qro + 2).choose 2 : ℝ) / Fintype.card C :=
  eddsa_buffCollision_rom_le ι g ((OracleComp.isCostBounded_map_iff _ _ _).mpr hQ)

/-- **EdDSA DEO ROM Bound**: any `Qro`-query adversary breaks Destructive Exclusive Ownership (even
for maliciously chosen nonzero keys) with probability at most `(Qro + 2).choose 2 / |C|`. -/
theorem eddsa_deo_rom_le (ι : C ↪ ZMod q) (g : G)
    {A : ProbOracleComp (fun _ : G × G × M => C) (G × G × M × M × (G × ZMod q))} {Qro : ℕ}
    (hQ : A.IsQueryBounded Qro) :
    (Game.succProbability (eddsaDEOGame ι g A) : ℝ) ≤
      ((Qro + 2).choose 2 : ℝ) / Fintype.card C :=
  eddsa_buffCollision_rom_le ι g hQ

/-- **NR (Non-Resignability) ROM game** for a hidden message `m ← μ`: given no direct access to `m`,
a `Qro`-query ROM adversary outputs `(pk₂, (R', S'))` with `pk₂ ≠ 0` and wins if `(R', S')` verifies
on the hidden message `m` under `pk₂`. -/
noncomputable def eddsaNRGame (ι : C ↪ ZMod q) (g : G) (μ : PMF M)
    (A : ProbOracleComp (fun _ : G × G × M => C) (G × (G × ZMod q))) : Game :=
  μ.bind fun m =>
    (ProbOracleComp.runWith (ROMSignature.oracle C) (do
      let (pk₂, (R', S')) ← A
      let c' ← ProbOracleComp.query (R', pk₂, m)
      return decide (pk₂ ≠ 0) && (schnorr ι g).verify pk₂ R' c' S') []).map Prod.fst

private lemma eddsa_nr_single_msg_le (ι : C ↪ ZMod q) (g : G)
    (A : ProbOracleComp (fun _ : G × G × M => C) (G × (G × ZMod q))) (m : M) :
    ((ProbOracleComp.runWith (ROMSignature.oracle C) (do
      let (pk₂, (R', S')) ← A
      let c' ← ProbOracleComp.query (R', pk₂, m)
      return decide (pk₂ ≠ 0) && (schnorr ι g).verify pk₂ R' c' S') []).map Prod.fst) true ≤
    (ProbOracleComp.runWith (ROMSignature.oracle C) A []).toOuterMeasure
      {x | ∃ e ∈ x.2, e.1.2.2 = m} + (Fintype.card C : ℝ≥0∞)⁻¹ := by
  rw [ProbOracleComp.runWith_bind, PMF.map_bind]
  have hsplit : ∀ x : (G × (G × ZMod q)) × List ((G × G × M) × C),
      (((ProbOracleComp.runWith (ROMSignature.oracle C) (do
        let c' ← ProbOracleComp.query (x.1.2.1, x.1.1, m)
        return decide (x.1.1 ≠ 0) && (schnorr ι g).verify x.1.1 x.1.2.1 c' x.1.2.2) x.2).map
          Prod.fst) true) ≤
      (if ∃ e ∈ x.2, e.1.2.2 = m then 1 else (Fintype.card C : ℝ≥0∞)⁻¹) := by
    rintro ⟨⟨pk₂, R', S'⟩, cache⟩
    split_ifs with hhit
    · exact PMF.coe_le_one _ _
    · have hnone : cache.lookup (R', pk₂, m) = none := by
        rw [List.lookup_eq_none_iff]
        intro e he
        simp only [bne_iff_ne, ne_eq]
        intro heq
        exact hhit ⟨e, he, (congrArg (fun p => p.2.2) heq).symm⟩
      have hrun_eq :
          (ProbOracleComp.runWith (ROMSignature.oracle C) (do
            let c' ← ProbOracleComp.query (R', pk₂, m)
            return decide (pk₂ ≠ 0) && (schnorr ι g).verify pk₂ R' c' S') cache).map Prod.fst =
          (PMF.uniformOfFintype C).map fun c' =>
            decide (pk₂ ≠ 0) && (schnorr ι g).verify pk₂ R' c' S' := by
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure, ROMSignature.oracle, memoize_of_none _ _ _ hnone,
          PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
          PMF.map_bind, PMF.pure_map]
        exact PMF.bind_pure_comp _ _
      rw [hrun_eq]
      by_cases hpk : pk₂ = 0
      · simp [hpk]
      · classical
        rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
          Probability.PMF.toOuterMeasure_uniformOfFintype]
        have hcard : (Finset.univ.filter fun c : C =>
            c ∈ (fun c => decide (pk₂ ≠ 0) && (schnorr ι g).verify pk₂ R' c S') ⁻¹'
              {true}).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
            Set.mem_singleton_iff, Bool.and_eq_true, decide_eq_true_eq] at hc₁ hc₂
          have h1 := schnorr_accepts_iff.mp hc₁.2
          have h2 := schnorr_accepts_iff.mp hc₂.2
          exact smul_embedding_injective ι hpk (add_left_cancel (h1.symm.trans h2))
        calc ((Finset.univ.filter _).card : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹
            ≤ 1 * (Fintype.card C : ℝ≥0∞)⁻¹ := by gcongr; exact_mod_cast hcard
          _ = (Fintype.card C : ℝ≥0∞)⁻¹ := one_mul _
  calc ((ProbOracleComp.runWith (ROMSignature.oracle C) A []).bind fun x =>
        ((ProbOracleComp.runWith (ROMSignature.oracle C) (do
          let c' ← ProbOracleComp.query (x.1.2.1, x.1.1, m)
          return decide (x.1.1 ≠ 0) && (schnorr ι g).verify x.1.1 x.1.2.1 c' x.1.2.2) x.2).map
            Prod.fst)) true
      ≤ ∑' x, (ProbOracleComp.runWith (ROMSignature.oracle C) A []) x *
          (if ∃ e ∈ x.2, e.1.2.2 = m then 1 else (Fintype.card C : ℝ≥0∞)⁻¹) := by
        rw [PMF.bind_apply]
        refine tsum_le_tsum fun x => ?_
        gcongr
        exact hsplit x
    _ ≤ ∑' x, (ProbOracleComp.runWith (ROMSignature.oracle C) A []) x *
          ((if ∃ e ∈ x.2, e.1.2.2 = m then 1 else 0) + (Fintype.card C : ℝ≥0∞)⁻¹) := by
        refine tsum_le_tsum fun x => ?_
        gcongr
        split_ifs <;> simp
    _ = (ProbOracleComp.runWith (ROMSignature.oracle C) A []).toOuterMeasure
          {x | ∃ e ∈ x.2, e.1.2.2 = m} + (Fintype.card C : ℝ≥0∞)⁻¹ := by
        simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        congr 1
        rw [PMF.toOuterMeasure_apply]
        refine tsum_congr fun x => ?_
        by_cases hx : ∃ e ∈ x.2, e.1.2.2 = m <;> simp [Set.indicator, hx]

omit [AddCommGroup G] in
private lemma length_le_of_mem_support_runWith_oracle {α : Type}
    {prog : ProbOracleComp (fun _ : G × G × M => C) α} {Q : ℕ}
    (hQ : prog.IsQueryBounded Q) {cache : List ((G × G × M) × C)}
    {x : α × List ((G × G × M) × C)}
    (hx : x ∈ (ProbOracleComp.runWith (ROMSignature.oracle C) prog cache).support) :
    x.2.length ≤ cache.length + Q := by
  rw [ProbOracleComp.runWith_eq_run_interpret] at hx
  induction hQ generalizing cache with
  | pure a n =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hx
    rcases hx with rfl
    exact Nat.le_add_right _ _
  | liftBind q cont bound hcont ih =>
    rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hx
    obtain ⟨⟨r, cache₁⟩, hr, hcontMem⟩ := hx
    cases q with
    | inl m =>
      simp only [OracleComp.sumHandler, StateT.lift, StateT.run, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      obtain ⟨u, -, hEq⟩ := hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have h2 := ih _ hcontMem
      simp only [Sum.elim_inl, add_zero] at h2 ⊢
      exact h2
    | inr key =>
      have h1 : cache₁.length ≤ cache.length + 1 :=
        RandomOracle.length_le_of_mem_support_memoize _ key cache
          (by simpa only [OracleComp.sumHandler, ROMSignature.oracle, StateT.run] using hr)
      have h2 := ih r hcontMem
      simp only [Sum.elim_inr] at h2 ⊢
      omega

private lemma eddsa_nr_avg_le (ι : C ↪ ZMod q) (g : G) (μ : PMF M) {δ : ℝ≥0}
    (hμ : ∀ m, μ m ≤ (δ : ℝ≥0∞))
    {A : ProbOracleComp (fun _ : G × G × M => C) (G × (G × ZMod q))} {Qro : ℕ}
    (hQ : A.IsQueryBounded Qro) :
    (eddsaNRGame ι g μ A) true ≤
      (Qro : ℝ≥0∞) * (δ : ℝ≥0∞) + (Fintype.card C : ℝ≥0∞)⁻¹ := by
  rw [eddsaNRGame, PMF.bind_apply]
  calc ∑' m, μ m * ((ProbOracleComp.runWith (ROMSignature.oracle C) _ []).map Prod.fst) true
      ≤ ∑' m, μ m * ((ProbOracleComp.runWith (ROMSignature.oracle C) A []).toOuterMeasure
          {x | ∃ e ∈ x.2, e.1.2.2 = m} + (Fintype.card C : ℝ≥0∞)⁻¹) := by
        refine tsum_le_tsum fun m => ?_
        gcongr
        exact eddsa_nr_single_msg_le ι g A m
    _ = (∑' m, μ m * (ProbOracleComp.runWith (ROMSignature.oracle C) A []).toOuterMeasure
          {x | ∃ e ∈ x.2, e.1.2.2 = m}) + (Fintype.card C : ℝ≥0∞)⁻¹ := by
        simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ (Qro : ℝ≥0∞) * (δ : ℝ≥0∞) + (Fintype.card C : ℝ≥0∞)⁻¹ := by
        gcongr
        simp_rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        have hlen : ∀ x ∈ (ProbOracleComp.runWith (ROMSignature.oracle C) A []).support,
            x.2.length ≤ Qro := fun x hx => by
          simpa using length_le_of_mem_support_runWith_oracle hQ hx
        calc ∑' x, ∑' m, μ m *
              ({y : (G × (G × ZMod q)) × List ((G × G × M) × C) |
                ∃ e ∈ y.2, e.1.2.2 = m}.indicator
                  (ProbOracleComp.runWith (ROMSignature.oracle C) A []) x)
            ≤ ∑' x, (ProbOracleComp.runWith (ROMSignature.oracle C) A []) x *
                ((Qro : ℝ≥0∞) * (δ : ℝ≥0∞)) := by
              refine tsum_le_tsum fun x => ?_
              by_cases hx : x ∈ (ProbOracleComp.runWith (ROMSignature.oracle C) A []).support
              · have hsum_m :
                    (∑' m, μ m * ({y : (G × (G × ZMod q)) × List ((G × G × M) × C) |
                        ∃ e ∈ y.2, e.1.2.2 = m}.indicator
                          (ProbOracleComp.runWith (ROMSignature.oracle C) A []) x)) ≤
                    (ProbOracleComp.runWith (ROMSignature.oracle C) A []) x *
                      (μ.toOuterMeasure {m | m ∈ x.2.map fun e => e.1.2.2}) := by
                  rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
                  refine tsum_le_tsum fun m => ?_
                  by_cases hm : ∃ e ∈ x.2, e.1.2.2 = m
                  · have hm' : m ∈ x.2.map fun e => e.1.2.2 := List.mem_map.mpr hm
                    simp [Set.indicator, hm, hm', mul_comm]
                  · have hm' : m ∉ x.2.map fun e => e.1.2.2 := fun h => hm (List.mem_map.mp h)
                    simp [Set.indicator, hm, hm']
                refine hsum_m.trans ?_
                gcongr
                have hlist := Probability.PMF.toOuterMeasure_mem_list_le μ id
                  (fun y => by
                    rw [← Probability.PMF.map_apply_eq_toOuterMeasure, PMF.map_id]
                    exact hμ y)
                  (x.2.map fun e => e.1.2.2)
                rw [List.length_map] at hlist
                exact hlist.trans (by gcongr; exact_mod_cast hlen x hx)
              · have hz : (ProbOracleComp.runWith (ROMSignature.oracle C) A []) x = 0 :=
                  (PMF.apply_eq_zero_iff _ _).mpr hx
                simp [Set.indicator, hz]
          _ = (Qro : ℝ≥0∞) * (δ : ℝ≥0∞) := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **EdDSA Non-Resignability ROM Bound**: for any message law `μ` with min-entropy bound
`∀ m, μ m ≤ δ` and any `Qro`-query ROM adversary `A`, the adversary produces a valid signature
`(R', S')` on the hidden message `m` under any chosen nonzero key `pk₂ ≠ 0` with probability at most
`Qro * δ + 1 / |C|`. -/
theorem eddsa_nr_rom_le (ι : C ↪ ZMod q) (g : G) (μ : PMF M) {δ : ℝ≥0}
    (hμ : ∀ m, (μ m).toNNReal ≤ δ)
    {A : ProbOracleComp (fun _ : G × G × M => C) (G × (G × ZMod q))} {Qro : ℕ}
    (hQ : A.IsQueryBounded Qro) :
    (Game.succProbability (eddsaNRGame ι g μ A) : ℝ) ≤
      (Qro : ℝ) * (δ : ℝ) + 1 / Fintype.card C := by
  have hμ' : ∀ m, μ m ≤ (δ : ℝ≥0∞) := fun m => by
    rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top μ m)]
    exact_mod_cast hμ m
  have havg := eddsa_nr_avg_le ι g μ hμ' hQ
  rw [Game.coe_succProbability]
  have htop : (Qro : ℝ≥0∞) * (δ : ℝ≥0∞) + (Fintype.card C : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top,
      ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)⟩
  have hreal := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) htop).mpr havg
  ennreal_to_real at hreal
  simpa only [one_div] using hreal

omit [DecidableEq G] in
/-- **Defensive Counterexample (Omitting `pk` from the Challenge Hash Breaks DEO):**
in plain Schnorr (hashing `H(R, m)` without `pk`), given ANY valid signature `(R, S)` under a
nonzero public key `pk₁ ≠ 0` on message `m₁` with challenge `c₁ = H(R, m₁)`, and ANY distinct
message `m₂ ≠ m₁` whose challenge `c₂ = H(R, m₂)` satisfies `c₂ ≠ 0` and `c₁ ≠ c₂`, the
explicit key `pk₂ := (c₂⁻¹ * c₁) • pk₁` satisfies `pk₂ ≠ pk₁` and verifies the **exact same
signature** `(R, S)` on `m₂` (`S • g = R + c₂ • pk₂`). -/
theorem plainSchnorr_deo_break {g pk₁ R : G} {S c₁ c₂ : ZMod q}
    (hpk₁ : pk₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hver₁ : S • g = R + c₁ • pk₁) :
    let pk₂ : G := (c₂⁻¹ * c₁) • pk₁
    pk₂ ≠ pk₁ ∧ S • g = R + c₂ • pk₂ := by
  intro pk₂
  constructor
  · intro heq
    have hcoeff : (c₂⁻¹ * c₁ : ZMod q) = 1 :=
      smul_left_injective (ZMod q) hpk₁ (by simpa only [one_smul] using heq)
    have hmul : c₁ = c₂ := by
      calc c₁ = c₂ * (c₂⁻¹ * c₁) := by rw [mul_inv_cancel_left₀ hc₂]
        _ = c₂ * 1 := by rw [hcoeff]
        _ = c₂ := mul_one c₂
    exact hne hmul
  · simp only [pk₂, smul_smul, mul_inv_cancel_left₀ hc₂, hver₁]

end BUFF

private lemma pmf_uniform_unit_eq : PMF.uniformOfFintype Unit = PMF.pure () := by
  ext u
  cases u
  simp [PMF.uniformOfFintype_apply]

private lemma eddsaBuffCollisionGame_unit_succProbability
    {pk₁ pk₂ : ZMod 3} {m₁ m₂ : Bool} (h1 : pk₁ ≠ 0) (h2 : pk₂ ≠ 0)
    (hne : (pk₁, m₁) ≠ (pk₂, m₂)) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ι₀ : Unit ↪ ZMod 3 := ⟨fun () => 0, fun _ _ _ => rfl⟩
    Game.succProbability (eddsaBuffCollisionGame ι₀ (1 : ZMod 3)
      (pure (pk₁, pk₂, m₁, m₂, ((0 : ZMod 3), (0 : ZMod 3))))) = 1 := by
  intro _ ι₀
  have hmem : ∀ (q : ZMod 3 × ZMod 3 × Bool) (cache : List ((ZMod 3 × ZMod 3 × Bool) × Unit)),
      memoize (fun _ => PMF.uniformOfFintype Unit) q cache =
        match cache.lookup q with
        | some () => PMF.pure ((), cache)
        | none => PMF.pure ((), (q, ()) :: cache) := by
    intro q cache
    cases hlk : cache.lookup q with
    | some u =>
      cases u
      simp [memoize_of_some _ _ _ _ hlk, PMF.monad_pure_eq_pure]
    | none =>
      simp [memoize_of_none _ _ _ hlk, pmf_uniform_unit_eq, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure]
  have hver : ∀ pk : ZMod 3, (schnorr ι₀ (1 : ZMod 3)).verify pk 0 () 0 = true := fun pk =>
    schnorr_accepts_iff.mpr (by
      simp only [smul_eq_mul, mul_one, zero_add, zero_eq_mul]
      left
      rfl)
  have hgame : eddsaBuffCollisionGame ι₀ (1 : ZMod 3)
      (pure (pk₁, pk₂, m₁, m₂, ((0 : ZMod 3), (0 : ZMod 3)))) = PMF.pure true := by
    unfold eddsaBuffCollisionGame ROMSignature.oracle
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_query, PMF.pure_bind, hmem, List.lookup_nil,
      PMF.map_bind, PMF.pure_map]
    split <;> simp [h1, h2, hne, hver]
  rw [hgame]
  apply NNReal.coe_injective
  simp [Game.coe_succProbability]

-- Checked negative witnesses: with a 1-element challenge space `C = Unit` (`ι₀ () = 0`), every
-- BUFF game (`eddsaBuffCollisionGame`, `eddsaMBSGame`, `eddsaCEOGame`, `eddsaDEOGame`,
-- `eddsaNRGame`) is won with probability `1`.
private example :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ι₀ : Unit ↪ ZMod 3 := ⟨fun () => 0, fun _ _ _ => rfl⟩
    Game.succProbability (eddsaBuffCollisionGame ι₀ (1 : ZMod 3)
      (pure ((1 : ZMod 3), (2 : ZMod 3), false, true, ((0 : ZMod 3), (0 : ZMod 3))))) = 1 :=
  eddsaBuffCollisionGame_unit_succProbability (by decide) (by decide) (by decide)

private example :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ι₀ : Unit ↪ ZMod 3 := ⟨fun () => 0, fun _ _ _ => rfl⟩
    Game.succProbability (eddsaMBSGame ι₀ (1 : ZMod 3)
      (pure ((1 : ZMod 3), false, true, ((0 : ZMod 3), (0 : ZMod 3))))) = 1 :=
  eddsaBuffCollisionGame_unit_succProbability (by decide) (by decide) (by decide)

private example :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ι₀ : Unit ↪ ZMod 3 := ⟨fun () => 0, fun _ _ _ => rfl⟩
    Game.succProbability (eddsaCEOGame ι₀ (1 : ZMod 3)
      (pure ((1 : ZMod 3), (2 : ZMod 3), false, ((0 : ZMod 3), (0 : ZMod 3))))) = 1 :=
  eddsaBuffCollisionGame_unit_succProbability (by decide) (by decide) (by decide)

private example :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ι₀ : Unit ↪ ZMod 3 := ⟨fun () => 0, fun _ _ _ => rfl⟩
    Game.succProbability (eddsaDEOGame ι₀ (1 : ZMod 3)
      (pure ((1 : ZMod 3), (2 : ZMod 3), false, true, ((0 : ZMod 3), (0 : ZMod 3))))) = 1 :=
  eddsaBuffCollisionGame_unit_succProbability (by decide) (by decide) (by decide)

private example :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ι₀ : Unit ↪ ZMod 3 := ⟨fun () => 0, fun _ _ _ => rfl⟩
    Game.succProbability (eddsaNRGame ι₀ (1 : ZMod 3) (PMF.pure false)
      (pure ((1 : ZMod 3), ((0 : ZMod 3), (0 : ZMod 3))))) = 1 := by
  intro _ ι₀
  have hver : (schnorr ι₀ (1 : ZMod 3)).verify (1 : ZMod 3) 0 () 0 = true :=
    schnorr_accepts_iff.mpr (by simp [ι₀]; rfl)
  have hgame : eddsaNRGame ι₀ (1 : ZMod 3) (PMF.pure false)
      (pure ((1 : ZMod 3), ((0 : ZMod 3), (0 : ZMod 3)))) = PMF.pure true := by
    unfold eddsaNRGame ROMSignature.oracle
    simp [ProbOracleComp.runWith_query, memoize_of_none _ _ [] rfl, pmf_uniform_unit_eq,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, hver]
  rw [hgame]
  apply NNReal.coe_injective
  simp [Game.coe_succProbability]

end Cslib.Crypto.Protocols.EdDSABUFF
