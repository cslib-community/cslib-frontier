/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Extended-Nonce AEAD via Subkey Derivation

This module formalizes generic subkey-derivation nonce extension over `Cslib.Crypto.NonceCipher`
(used by `c2sp.org/XAES-256-GCM` [C2SPXAES256GCM] and similar nonce-extending AEAD modes), together
with nonce-based ciphertext integrity (`INT-CTXT`, [BonehShoup2023], Section 9.5, Attack Game 9.3
and Definition 9.8, printed p. 379).

Given a subkey derivation function `kdf : K → N₁ → K'` and an underlying nonce-based cipher
`E : NonceCipher K' M D C N₂`, `extendNonceCipher kdf E` extends the nonce space to `N₁ × N₂` by
deriving a per-prefix subkey `k' = kdf k n₁` and running `E` with `(k', n₂)`:
* `encrypt k m d (n₁, n₂) = E.encrypt (kdf k n₁) m d n₂`,
* `decrypt k c d (n₁, n₂) = E.decrypt (kdf k n₁) c d n₂`.

## Security model and scope

1. **Nonce-based ciphertext integrity (`NonceCipher.intCtxtOracle`, `NonceCipher.intCtxtExperiment`,
   `NonceCipher.intCtxtAdvantage`)**: totalizes [BonehShoup2023], Section 9.5, Attack Game 9.3
   (printed p. 379) on `NonceCipher K M D C N` without requiring `[Inhabited C]`. The challenger
   tracks `(ok, seen, log)` in `NonceCipher.IntCtxtState`, rejects invalid or nonce-repeating
   encryption queries by latching `ok := false` and returning `none`, and accepts a candidate
   forgery `some ⟨c*, d*, n*⟩` iff `ok = true`, `validNonce n* = true`, `⟨c*, d*, n*⟩ ∉ log`
   (reusing an encryption query's nonce with a modified ciphertext or associated data is permitted
   and counts as a valid forgery), and `(E.decrypt k c* d* n*).isSome`.
2. **Adaptive distinct-prefix budgets (`PrefixBudgeted`)**: a pathwise inductive predicate bounding
   the number `q₁` of distinct prefixes `n₁` touched along every execution path (automatically
   implied both by total query budgets `IsQueryBounded q₁` and by restricting prefixes to any
   `Finset N₁` of cardinality at most `q₁`, such as `q₁ = 1` for single-prefix adversaries making
   arbitrarily many queries).
3. **IND-CPA and INT-CTXT reductions (`cpaAdvantage_extendNonceCipher_le`,
   `intCtxtAdvantage_extendNonceCipher_le`)**: for any adaptive adversary touching at most `q₁`
   distinct prefixes `n₁`:
   * IND-CPA advantage is bounded by the `q₁`-query PRF advantage of `kdf` on both challenge bits
     (`kdfCPAReduction`) plus the sum over `j ∈ Finset.range q₁` of the single-user `E.cpaAdvantage`
     of `hybridCPAReduction` (which assigns each distinct prefix an immutable discovery slot via
     `lookupSlot` and forwards slot `j` to the single-user `E` challenger, preserving nonce
     uniqueness on slot `j`).
   * INT-CTXT forgery probability is bounded by the `q₁`-query PRF advantage of `kdf`
     (`kdfIntCtxtReduction`) plus the sum over `j ∈ Finset.range q₁` of the single-user
     `E.intCtxtAdvantage` of `slotIntCtxtReduction` (guessing the forgery prefix's discovery slot,
     including the fresh-prefix case where the forgery's prefix was never encrypted).
4. **Fixed-parameter strict oracle-PPT efficiency certificates (`PolyCodec`,
   `isOraclePPTOn_kdfCPAReduction`, `isOraclePPTOn_hybridCPAReduction`,
   `isOraclePPTOn_kdfIntCtxtReduction`, `isOraclePPTOn_slotIntCtxtReduction`)**: direct
   `IsOraclePPTOn` certificates certifying all four reductions via `OracleCodec.toWord`,
   `IsOraclePPTOn.functionOracle_state`, and
   `IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth`.

## Main definitions

* `Cslib.Crypto.NonceCipher.EncQuery`, `Cslib.Crypto.NonceCipher.Forgery`,
  `Cslib.Crypto.NonceCipher.IntCtxtState`: typed query, forgery, and challenger state structures
  for nonce-based ciphertext integrity.
* `Cslib.Crypto.NonceCipher.intCtxtOracle`, `Cslib.Crypto.NonceCipher.intCtxtExperiment`,
  `Cslib.Crypto.NonceCipher.cpaAdvantage`, `Cslib.Crypto.NonceCipher.intCtxtAdvantage`:
  nonce-based ciphertext-integrity experiment and concrete CPA / INT-CTXT advantages.
* `Cslib.Crypto.Protocols.AEAD.validNoncePair`,
  `Cslib.Crypto.Protocols.AEAD.extendNonceCipher`: subkey-derivation nonce-extension construction.
* `Cslib.Crypto.Protocols.AEAD.cpaQueryPrefix`, `Cslib.Crypto.Protocols.AEAD.encQueryPrefix`,
  `Cslib.Crypto.Protocols.AEAD.forgeryPrefix`, `Cslib.Crypto.Protocols.AEAD.PrefixBudgeted`:
  prefix extractors and adaptive distinct-prefix budget predicate.
* `Cslib.Crypto.Protocols.AEAD.lookupSlot`: discovery-order prefix slot lookup.
* `Cslib.Crypto.Protocols.AEAD.kdfCPAReduction`,
  `Cslib.Crypto.Protocols.AEAD.hybridCPAReduction`,
  `Cslib.Crypto.Protocols.AEAD.kdfIntCtxtReduction`,
  `Cslib.Crypto.Protocols.AEAD.slotIntCtxtReduction`: explicit PRF and single-user AEAD reductions.
* `Cslib.Crypto.Protocols.AEAD.PolyCodec`: polynomial-time word codec bundle for certifying
  typed oracle reductions.

## Main results

* `Cslib.Crypto.NonceCipher.eval_intCtxtExperiment`: `ProbOracleComp.runWith` law of
  `intCtxtExperiment`.
* `Cslib.Crypto.Protocols.AEAD.correct_extendNonceCipher`: `extendNonceCipher` preserves
  decryption correctness.
* `Cslib.Crypto.Protocols.AEAD.PrefixBudgeted.of_isQueryBounded`,
  `Cslib.Crypto.Protocols.AEAD.PrefixBudgeted.of_isQueryBounded_succ`,
  `Cslib.Crypto.Protocols.AEAD.PrefixBudgeted.of_queriesSatisfy_finset`: query-count and
  fixed-prefix-set constructors for `PrefixBudgeted`.
* `Cslib.Crypto.Protocols.AEAD.isQueryBounded_kdfCPAReduction`,
  `Cslib.Crypto.Protocols.AEAD.isQueryBounded_hybridCPAReduction`,
  `Cslib.Crypto.Protocols.AEAD.isQueryBounded_kdfIntCtxtReduction`,
  `Cslib.Crypto.Protocols.AEAD.isQueryBounded_slotIntCtxtReduction`: exact query bounds for all
  four reductions.
* `Cslib.Crypto.Protocols.AEAD.cpaAdvantage_extendNonceCipher_le`,
  `Cslib.Crypto.Protocols.AEAD.cpaAdvantage_extendNonceCipher_le_of_bounds`: multi-prefix IND-CPA
  security reduction for `extendNonceCipher`.
* `Cslib.Crypto.Protocols.AEAD.intCtxtAdvantage_extendNonceCipher_le`,
  `Cslib.Crypto.Protocols.AEAD.intCtxtAdvantage_extendNonceCipher_le_of_bounds`: multi-prefix
  INT-CTXT security reduction for `extendNonceCipher`.
* `Cslib.Crypto.Protocols.AEAD.isOraclePPTOn_kdfCPAReduction`,
  `Cslib.Crypto.Protocols.AEAD.isOraclePPTOn_hybridCPAReduction`,
  `Cslib.Crypto.Protocols.AEAD.isOraclePPTOn_kdfIntCtxtReduction`,
  `Cslib.Crypto.Protocols.AEAD.isOraclePPTOn_slotIntCtxtReduction`: fixed-parameter strict
  oracle-PPT certificates for all four reductions.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.5 (Attack Game 5.3, printed pp. 201–202) and Section 9.5 (associated-data syntax,
  Definition 9.7, Attack Game 9.3, and Definition 9.8, printed pp. 378–379).
* [Community Cryptography Specification Project (C2SP), *The XAES-256-GCM Extended-Nonce
  AEAD*][C2SPXAES256GCM] (commit `036496465e60816d209d67dbf550e5f3d7c79d81`).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Nonce-based ciphertext integrity (`INT-CTXT`) and concrete advantages -/

namespace NonceCipher

/-- An encryption query `(msg, ad, nonce)` submitted to a nonce-based INT-CTXT challenger
([BonehShoup2023], Section 9.5, Attack Game 9.3, printed p. 379). -/
structure EncQuery (M D N : Type) where
  /-- Plaintext message to encrypt. -/
  msg : M
  /-- Associated data bound to the ciphertext. -/
  ad : D
  /-- Explicit nonce for this encryption query. -/
  nonce : N
  deriving DecidableEq

/-- A ciphertext-associated-data-nonce triple `(ct, ad, nonce)` logged by encryption or submitted
as a candidate forgery in nonce-based INT-CTXT ([BonehShoup2023], Section 9.5, Attack Game 9.3,
printed p. 379). -/
structure Forgery (C D N : Type) where
  /-- Candidate or logged ciphertext. -/
  ct : C
  /-- Associated data paired with the ciphertext. -/
  ad : D
  /-- Nonce paired with the ciphertext. -/
  nonce : N
  deriving DecidableEq

/-- Challenger state for `NonceCipher.intCtxtExperiment`. -/
structure IntCtxtState (C D N : Type) where
  /-- `true` while every encryption query so far was admissible and used a fresh nonce. -/
  ok : Bool
  /-- Nonces already used in admitted encryption queries. -/
  seen : List N
  /-- Transcript of admitted `(ct, ad, nonce)` encryption replies. -/
  log : List (Forgery C D N)
  deriving DecidableEq

section Encodings

variable {M D C N : Type}

/-- Framed tuple encoding of `NonceCipher.EncQuery M D N`. -/
enc_structure encEncQuery (encM : M ↪ List Bool) (encD : D ↪ List Bool) (encN : N ↪ List Bool) :
    EncQuery M D N where
  msg : encM, ad : encD, nonce : encN

/-- Framed tuple encoding of `NonceCipher.Forgery C D N`. -/
enc_structure encForgery (encC : C ↪ List Bool) (encD : D ↪ List Bool) (encN : N ↪ List Bool) :
    Forgery C D N where
  ct : encC, ad : encD, nonce : encN

/-- Framed tuple encoding of `NonceCipher.IntCtxtState C D N`. -/
enc_structure encIntCtxtState (encC : C ↪ List Bool) (encD : D ↪ List Bool)
    (encN : N ↪ List Bool) : IntCtxtState C D N where
  ok : encBool, seen : (encList encN), log : (encList (encForgery encC encD encN))

end Encodings

section ConcreteGames

variable {K M D C N : Type}

/-- Concrete left-or-right chosen-plaintext distinguishing advantage of `adversary` against `E`
under key sampler `sampleKey`. -/
@[expose] noncomputable def cpaAdvantage [DecidableEq N] (E : NonceCipher K M D C N)
    (sampleKey : ProbComp K) (valid : M → M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (fun _ : MessagePair M × D × N => Option C) Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval (E.cpaExperiment sampleKey valid validNonce adversary false))
    (ProbComp.eval (E.cpaExperiment sampleKey valid validNonce adversary true))

/-- Stateful encryption oracle for nonce-based ciphertext integrity ([BonehShoup2023], Section 9.5,
Attack Game 9.3, printed p. 379). Admits `q` when `st.ok`, `validMsg q.msg`, `validNonce q.nonce`,
and `q.nonce ∉ st.seen`; otherwise latches `ok := false` and returns `none` without invoking
`E.encrypt`. -/
@[expose] def intCtxtOracle [DecidableEq N] (E : NonceCipher K M D C N)
    (validMsg : M → Bool) (validNonce : N → Bool) (k : K) (q : EncQuery M D N) :
    StateT (IntCtxtState C D N) ProbComp (Option C)
  | st =>
    if st.ok && validMsg q.msg && validNonce q.nonce && decide (q.nonce ∉ st.seen) then
      let c := E.encrypt k q.msg q.ad q.nonce
      pure (some c, ⟨true, q.nonce :: st.seen, ⟨c, q.ad, q.nonce⟩ :: st.log⟩)
    else
      pure (none, ⟨false, st.seen, st.log⟩)

/-- Predicate checking whether a candidate forgery `opt` wins nonce-based INT-CTXT under key `k`
and final challenger state `st`. -/
@[expose] def intCtxtWins [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validNonce : N → Bool) (k : K)
    (opt : Option (Forgery C D N)) (st : IntCtxtState C D N) : Bool :=
  match opt with
  | none => false
  | some f =>
    st.ok && validNonce f.nonce && decide (f ∉ st.log) && (E.decrypt k f.ct f.ad f.nonce).isSome

@[simp, scoped grind =]
theorem intCtxtWins_none [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validNonce : N → Bool) (k : K) (st : IntCtxtState C D N) :
    E.intCtxtWins validNonce k none st = false := rfl

@[simp, scoped grind =]
theorem intCtxtWins_some [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validNonce : N → Bool) (k : K) (f : Forgery C D N)
    (st : IntCtxtState C D N) :
    E.intCtxtWins validNonce k (some f) st =
      (st.ok && validNonce f.nonce && decide (f ∉ st.log) &&
        (E.decrypt k f.ct f.ad f.nonce).isSome) := rfl

/-- Nonce-based ciphertext-integrity (`INT-CTXT`) experiment ([BonehShoup2023], Section 9.5,
Attack Game 9.3, printed p. 379). Samples `k ← sampleKey`, runs `adversary` against
`E.intCtxtOracle`, and accepts iff `adversary` outputs `some f` with `ok = true`,
`validNonce f.nonce = true`, `f ∉ log`, and `(E.decrypt k f.ct f.ad f.nonce).isSome`. Returning
`none` models aborting with no forgery attempt and requires no `[Inhabited C]`. -/
@[expose] def intCtxtExperiment [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (fun _ : EncQuery M D N => Option C) (Option (Forgery C D N))) :
    ProbComp Bool := do
  let k ← sampleKey
  let (out, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (E.intCtxtOracle validMsg validNonce k))
      adversary).run ⟨true, [], []⟩
  return E.intCtxtWins validNonce k out st

/-- Concrete nonce-based ciphertext-integrity forgery probability of `adversary` against `E`. -/
@[expose] noncomputable def intCtxtAdvantage [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (fun _ : EncQuery M D N => Option C) (Option (Forgery C D N))) :
    ℝ≥0 :=
  Game.succProbability (ProbComp.eval (E.intCtxtExperiment sampleKey validMsg validNonce adversary))

/-- Output distribution of `NonceCipher.intCtxtExperiment` via `ProbOracleComp.runWith`. -/
theorem eval_intCtxtExperiment [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (fun _ : EncQuery M D N => Option C) (Option (Forgery C D N))) :
    ProbComp.eval (E.intCtxtExperiment sampleKey validMsg validNonce adversary) =
      (ProbComp.eval sampleKey).bind fun k =>
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval (E.intCtxtOracle validMsg validNonce k q st))
          adversary ⟨true, [], []⟩).map fun (out, st) => E.intCtxtWins validNonce k out st := by
  simp only [intCtxtExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind (ProbComp.eval sampleKey)) (funext fun k => ?_)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map]
  rfl

end ConcreteGames

end NonceCipher

/-! ### 2. Subkey-derivation nonce extension and adaptive distinct-prefix budgets -/

namespace Protocols.AEAD

section Construction

variable {K K' M D C N₁ N₂ : Type}

/-- Product nonce-validity predicate `validN₁ n.1 && validN₂ n.2` on split nonces `N₁ × N₂`. -/
@[expose] def validNoncePair (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool) (n : N₁ × N₂) : Bool :=
  validN₁ n.1 && validN₂ n.2

@[simp, scoped grind =]
theorem validNoncePair_apply (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool) (n₁ : N₁) (n₂ : N₂) :
    validNoncePair validN₁ validN₂ (n₁, n₂) = (validN₁ n₁ && validN₂ n₂) := rfl

/-- Generic subkey-derivation nonce extension: derive a per-prefix subkey `kdf k n₁` and invoke
`E` with nonce suffix `n₂` (`(K, N₁ × N₂) ↦ E(kdf K N₁, M, D, N₂)`). -/
@[expose] def extendNonceCipher (kdf : K → N₁ → K') (E : NonceCipher K' M D C N₂) :
    NonceCipher K M D C (N₁ × N₂) where
  encrypt k m d n := E.encrypt (kdf k n.1) m d n.2
  decrypt k c d n := E.decrypt (kdf k n.1) c d n.2

@[simp, scoped grind =]
theorem extendNonceCipher_encrypt (kdf : K → N₁ → K') (E : NonceCipher K' M D C N₂)
    (k : K) (m : M) (d : D) (n₁ : N₁) (n₂ : N₂) :
    (extendNonceCipher kdf E).encrypt k m d (n₁, n₂) = E.encrypt (kdf k n₁) m d n₂ := rfl

@[simp, scoped grind =]
theorem extendNonceCipher_decrypt (kdf : K → N₁ → K') (E : NonceCipher K' M D C N₂)
    (k : K) (c : C) (d : D) (n₁ : N₁) (n₂ : N₂) :
    (extendNonceCipher kdf E).decrypt k c d (n₁, n₂) = E.decrypt (kdf k n₁) c d n₂ := rfl

/-- Subkey-derivation nonce extension preserves perfect decryption correctness unconditionally. -/
theorem correct_extendNonceCipher {kdf : K → N₁ → K'} {E : NonceCipher K' M D C N₂}
    (hE : E.Correct) : (extendNonceCipher kdf E).Correct :=
  fun k m d ⟨n₁, n₂⟩ => hE (kdf k n₁) m d n₂

/-- Extract the prefix `n₁` from an extended-nonce CPA query `(pair, d, (n₁, n₂))`. -/
@[expose] def cpaQueryPrefix (q : MessagePair M × D × (N₁ × N₂)) : N₁ :=
  match q with
  | (_, _, (n₁, _)) => n₁

@[simp, scoped grind =]
theorem cpaQueryPrefix_apply (pair : MessagePair M) (d : D) (n₁ : N₁) (n₂ : N₂) :
    cpaQueryPrefix (pair, d, (n₁, n₂)) = n₁ := rfl

/-- Extract the prefix `n₁` from an extended-nonce INT-CTXT encryption query. -/
@[expose] def encQueryPrefix (q : NonceCipher.EncQuery M D (N₁ × N₂)) : N₁ := q.nonce.1

@[simp, scoped grind =]
theorem encQueryPrefix_apply (m : M) (d : D) (n₁ : N₁) (n₂ : N₂) :
    encQueryPrefix ⟨m, d, (n₁, n₂)⟩ = n₁ := rfl

/-- Extract the prefix `n₁` from an optional candidate forgery. -/
@[expose] def forgeryPrefix (opt : Option (NonceCipher.Forgery C D (N₁ × N₂))) : Option N₁ :=
  opt.map fun f => f.nonce.1

@[simp, scoped grind =]
theorem forgeryPrefix_none :
    forgeryPrefix (C := C) (D := D) (N₁ := N₁) (N₂ := N₂) none = none := rfl

@[simp, scoped grind =]
theorem forgeryPrefix_some (f : NonceCipher.Forgery C D (N₁ × N₂)) :
    forgeryPrefix (some f) = some f.nonce.1 := rfl

end Construction

section PrefixBudget

/-- Pathwise adaptive distinct-prefix budget: along every execution path (under arbitrary oracle
replies and private coin draws), `prog` touches at most `budget` distinct prefixes outside `seen`
across all oracle queries (via `prefixOf`) and its terminal output (via `outPrefix`). -/
inductive PrefixBudgeted {N₁ Q α : Type} {spec : Q → Type}
    (prefixOf : Q → N₁) (outPrefix : α → Option N₁) :
    List N₁ → ℕ → ProbOracleComp spec α → Prop where
  /-- A terminal output with no prefix, or an already-seen prefix, consumes zero budget. -/
  | pureSeen {a : α} {seen : List N₁} {budget : ℕ}
      (h : ∀ p, outPrefix a = some p → p ∈ seen) :
      PrefixBudgeted prefixOf outPrefix seen budget (pure a)
  /-- A terminal output introducing a fresh prefix consumes one unit of budget. -/
  | pureFresh {a : α} {seen : List N₁} {budget : ℕ} :
      PrefixBudgeted prefixOf outPrefix seen (budget + 1) (pure a)
  /-- Private randomness preserves the seen prefixes and remaining distinct-prefix budget. -/
  | sample {k : ℕ} {cont : Fin (k + 1) → ProbOracleComp spec α} {seen : List N₁} {budget : ℕ}
      (h : ∀ r, PrefixBudgeted prefixOf outPrefix seen budget (cont r)) :
      PrefixBudgeted prefixOf outPrefix seen budget
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)
  /-- Querying an already-seen prefix consumes zero additional budget. -/
  | querySeen {q : Q} {cont : spec q → ProbOracleComp spec α} {seen : List N₁} {budget : ℕ}
      (hmem : prefixOf q ∈ seen)
      (h : ∀ r, PrefixBudgeted prefixOf outPrefix seen budget (cont r)) :
      PrefixBudgeted prefixOf outPrefix seen budget (ProbOracleComp.query q >>= cont)
  /-- Querying a (possibly fresh) prefix records it in `seen` and consumes one unit of budget. -/
  | queryFresh {q : Q} {cont : spec q → ProbOracleComp spec α} {seen : List N₁} {budget : ℕ}
      (h : ∀ r, PrefixBudgeted prefixOf outPrefix (prefixOf q :: seen) budget (cont r)) :
      PrefixBudgeted prefixOf outPrefix seen (budget + 1) (ProbOracleComp.query q >>= cont)

/-- Weakening a `PrefixBudgeted` witness to a larger budget or superset of seen prefixes. -/
theorem PrefixBudgeted.mono {N₁ Q α : Type} {spec : Q → Type}
    {prefixOf : Q → N₁} {outPrefix : α → Option N₁}
    {seen seen' : List N₁} {b b' : ℕ} {prog : ProbOracleComp spec α}
    (h : PrefixBudgeted prefixOf outPrefix seen b prog)
    (hsub : ∀ p ∈ seen, p ∈ seen') (hle : b ≤ b') :
    PrefixBudgeted prefixOf outPrefix seen' b' prog := by
  induction h generalizing seen' b' with
  | pureSeen ha => exact .pureSeen fun p hp => hsub p (ha p hp)
  | pureFresh =>
    cases b' with
    | zero => omega
    | succ _ => exact .pureFresh
  | sample _ ih => exact .sample fun r => ih r hsub hle
  | querySeen hmem _ ih => exact .querySeen (hsub _ hmem) fun r => ih r hsub hle
  | queryFresh _ ih =>
    cases b' with
    | zero => omega
    | succ _ =>
      refine .queryFresh fun r => ih r (fun p hp => ?_) (Nat.le_of_succ_le_succ hle)
      rcases List.mem_cons.mp hp with rfl | htail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub p htail)

/-- Every `q`-query-bounded program with `outPrefix = fun _ => none` touches at most `q` distinct
prefixes. -/
theorem PrefixBudgeted.of_isQueryBounded {N₁ Q α : Type} {spec : Q → Type}
    (prefixOf : Q → N₁) {q : ℕ} {prog : ProbOracleComp spec α} (hq : prog.IsQueryBounded q) :
    PrefixBudgeted prefixOf (fun _ => none) [] q prog := by
  have hgen : ∀ seen, PrefixBudgeted prefixOf (fun _ => none) seen q prog := by
    induction hq with
    | pure _ _ => intro _; exact .pureSeen fun _ h => by cases h
    | liftBind req cont n _ ih =>
      intro seen
      cases req with
      | inl k =>
        rw [← ProbOracleComp.sample_unifFin]
        simpa only [Sum.elim_inl, add_zero] using PrefixBudgeted.sample fun r => ih r seen
      | inr req' =>
        change PrefixBudgeted prefixOf (fun _ => none) seen
          (n + Sum.elim (fun _ => 0) (fun _ => 1) (Sum.inr req'))
          (ProbOracleComp.query req' >>= cont)
        simp only [Sum.elim_inr]
        exact PrefixBudgeted.queryFresh fun r => ih r (prefixOf req' :: seen)
  exact hgen []

/-- Every `q`-query-bounded program with an arbitrary output-prefix extractor touches at most
`q + 1` distinct prefixes in total (across queries and output). -/
theorem PrefixBudgeted.of_isQueryBounded_succ {N₁ Q α : Type} {spec : Q → Type}
    (prefixOf : Q → N₁) (outPrefix : α → Option N₁) {q : ℕ} {prog : ProbOracleComp spec α}
    (hq : prog.IsQueryBounded q) :
    PrefixBudgeted prefixOf outPrefix [] (q + 1) prog := by
  have hgen : ∀ seen, PrefixBudgeted prefixOf outPrefix seen (q + 1) prog := by
    induction hq with
    | pure _ _ => intro _; exact .pureFresh
    | liftBind req cont n _ ih =>
      intro seen
      cases req with
      | inl k =>
        rw [← ProbOracleComp.sample_unifFin]
        simpa only [Sum.elim_inl, add_zero] using PrefixBudgeted.sample fun r => ih r seen
      | inr req' =>
        change PrefixBudgeted prefixOf outPrefix seen
          (n + Sum.elim (fun _ => 0) (fun _ => 1) (Sum.inr req') + 1)
          (ProbOracleComp.query req' >>= cont)
        simp only [Sum.elim_inr]
        exact PrefixBudgeted.queryFresh fun r => ih r (prefixOf req' :: seen)
  exact hgen []

/-- Any program whose queries and terminal outputs draw prefixes from a finite set `S : Finset N₁`
satisfies `PrefixBudgeted` with budget `S.card`, regardless of how many total queries it makes
(including `S.card = 1` for arbitrary-query single-prefix adversaries). -/
theorem PrefixBudgeted.of_queriesSatisfy_finset {N₁ Q α : Type}
    {spec : Q → Type} (prefixOf : Q → N₁) (outPrefix : α → Option N₁) (S : Finset N₁)
    {prog : ProbOracleComp spec α}
    (hq : prog.QueriesSatisfy fun q => prefixOf q ∈ S)
    (hout : ∀ a p, outPrefix a = some p → p ∈ S) :
    PrefixBudgeted prefixOf outPrefix [] S.card prog := by
  classical
  have hgen : ∀ (seen : List N₁),
      PrefixBudgeted prefixOf outPrefix seen (S.filter (· ∉ seen)).card prog := by
    induction prog using ProbOracleComp.induction with
    | pure a =>
      intro seen
      by_cases hex : ∃ p, outPrefix a = some p ∧ p ∉ seen
      · obtain ⟨p, hp, hnot⟩ := hex
        have hpos : 0 < (S.filter (· ∉ seen)).card :=
          Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hout a p hp, hnot⟩⟩
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hm]
        exact .pureFresh
      · refine .pureSeen fun p hp => ?_
        by_contra hnot
        exact hex ⟨p, hp, hnot⟩
    | sample_bind k cont ih =>
      intro seen
      rw [ProbOracleComp.sample_unifFin] at hq
      have hcont := (OracleComp.QueriesSatisfy.liftBind_iff.mp hq).2
      change ∀ r, ProbOracleComp.QueriesSatisfy (fun q => prefixOf q ∈ S) (cont r) at hcont
      exact .sample fun r => ih r (hcont r) seen
    | query_bind req' cont ih =>
      intro seen
      obtain ⟨hreq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hq
      change ∀ r, ProbOracleComp.QueriesSatisfy (fun q => prefixOf q ∈ S) (cont r) at hcont
      by_cases hmem : prefixOf req' ∈ seen
      · exact .querySeen hmem fun r => ih r (hcont r) seen
      · have hmemF : prefixOf req' ∈ S.filter (· ∉ seen) :=
          Finset.mem_filter.mpr ⟨hreq, hmem⟩
        have hsub : S.filter (· ∉ prefixOf req' :: seen) =
            (S.filter (· ∉ seen)).erase (prefixOf req') := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, List.mem_cons, not_or]
          tauto
        have hcard : (S.filter (· ∉ prefixOf req' :: seen)).card + 1 =
            (S.filter (· ∉ seen)).card := by
          rw [hsub, Finset.card_erase_add_one hmemF]
        rw [← hcard]
        exact .queryFresh fun r => ih r (hcont r) (prefixOf req' :: seen)
  simpa only [List.not_mem_nil, not_false_eq_true, Finset.filter_true] using hgen []

end PrefixBudget

/-! ### 3. Discovery-order slot lookup and simulation transport -/

section PrefixSlots

/-- Look up `n₁` in a discovery-order association list `slots : List (N₁ × V)` (where each newly
discovered prefix is prepended), returning `(idx, v)` with immutable discovery index
`idx < slots.length`. -/
@[expose] def lookupSlot {N₁ V : Type} [DecidableEq N₁] :
    List (N₁ × V) → N₁ → Option (ℕ × V)
  | [], _ => none
  | (p, v) :: tl, n₁ => if n₁ == p then some (tl.length, v) else lookupSlot tl n₁

@[simp, scoped grind =]
theorem lookupSlot_nil {N₁ V : Type} [DecidableEq N₁] (n₁ : N₁) :
    lookupSlot ([] : List (N₁ × V)) n₁ = none := rfl

@[simp, scoped grind =]
theorem lookupSlot_cons_self {N₁ V : Type} [DecidableEq N₁] (n₁ : N₁) (v : V)
    (tl : List (N₁ × V)) :
    lookupSlot ((n₁, v) :: tl) n₁ = some (tl.length, v) := by
  simp [lookupSlot]

@[scoped grind =]
theorem lookupSlot_cons_ne {N₁ V : Type} [DecidableEq N₁] {p n₁ : N₁} (h : n₁ ≠ p) (v : V)
    (tl : List (N₁ × V)) :
    lookupSlot ((p, v) :: tl) n₁ = lookupSlot tl n₁ := by
  simp [lookupSlot, beq_eq_false_iff_ne.mpr h]

theorem lookupSlot_lt {N₁ V : Type} [DecidableEq N₁] {slots : List (N₁ × V)} {n₁ : N₁} {idx : ℕ}
    {v : V} (h : lookupSlot slots n₁ = some (idx, v)) : idx < slots.length := by
  induction slots with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨p, w⟩
    unfold lookupSlot at h
    split_ifs at h with hEq
    · cases h; simp
    · exact Nat.lt_succ_of_lt (ih h)

theorem lookupSlot_inj {N₁ V : Type} [DecidableEq N₁] {slots : List (N₁ × V)} {n₁ n₂ : N₁}
    {idx : ℕ} {v₁ v₂ : V}
    (h₁ : lookupSlot slots n₁ = some (idx, v₁)) (h₂ : lookupSlot slots n₂ = some (idx, v₂)) :
    n₁ = n₂ ∧ v₁ = v₂ := by
  induction slots with
  | nil => cases h₁
  | cons hd tl ih =>
    rcases hd with ⟨p, w⟩
    unfold lookupSlot at h₁ h₂
    by_cases hp₁ : (n₁ == p) = true <;> by_cases hp₂ : (n₂ == p) = true
    · simp only [hp₁, hp₂, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
      exact ⟨(beq_iff_eq.mp hp₁).trans (beq_iff_eq.mp hp₂).symm, h₁.2.symm.trans h₂.2⟩
    · simp only [hp₁, hp₂, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
      exact absurd (lookupSlot_lt h₂) (by omega)
    · simp only [hp₁, hp₂, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
      exact absurd (lookupSlot_lt h₁) (by omega)
    · simp only [hp₁, hp₂] at h₁ h₂
      exact ih h₁ h₂

@[scoped grind =]
theorem lookupSlot_snd_eq_lookup {N₁ V : Type} [DecidableEq N₁] (slots : List (N₁ × V)) (n₁ : N₁) :
    (lookupSlot slots n₁).map Prod.snd = slots.lookup n₁ := by
  induction slots with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, w⟩
    simp only [lookupSlot, List.lookup_cons]
    by_cases h : (n₁ == p) = true <;> simp [h, ih]

theorem lookupSlot_map_snd {N₁ V W : Type} [DecidableEq N₁] (f : V → W) (slots : List (N₁ × V))
    (n₁ : N₁) :
    lookupSlot (slots.map fun p => (p.1, f p.2)) n₁ =
      (lookupSlot slots n₁).map fun r => (r.1, f r.2) := by
  induction slots with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, w⟩
    simp only [List.map_cons, lookupSlot, List.length_map]
    by_cases h : (n₁ == p) = true <;> simp [h, ih]

private theorem mem_of_lookup_eq_some {α β : Type} [DecidableEq α]
    {l : List (α × β)} {a : α} {b : β} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.lookup_cons] at h
    by_cases heq : (a == k) = true
    · simp only [heq, Option.some.injEq] at h
      rw [beq_iff_eq.mp heq, h]
      exact List.mem_cons_self
    · simp only [Bool.eq_false_iff.mpr heq] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem mem_fst_of_lookup_eq_some {α β : Type} [DecidableEq α]
    {l : List (α × β)} {a : α} {b : β} (h : l.lookup a = some b) : a ∈ l.map Prod.fst :=
  List.mem_map.mpr ⟨(a, b), mem_of_lookup_eq_some h, rfl⟩

private theorem mem_fst_of_lookupSlot_eq_some {N₁ V : Type} [DecidableEq N₁]
    {slots : List (N₁ × V)} {n₁ : N₁} {idx : ℕ} {v : V}
    (h : lookupSlot slots n₁ = some (idx, v)) : n₁ ∈ slots.map Prod.fst := by
  have hl : slots.lookup n₁ = some v := by rw [← lookupSlot_snd_eq_lookup, h]; rfl
  exact mem_fst_of_lookup_eq_some hl

private theorem lookupSlot_ne_none_of_mem_fst {N₁ V : Type} [DecidableEq N₁]
    {slots : List (N₁ × V)} {n₁ : N₁} (h : n₁ ∈ slots.map Prod.fst) :
    lookupSlot slots n₁ ≠ none := by
  intro hnone
  have hl : slots.lookup n₁ = none := by rw [← lookupSlot_snd_eq_lookup, hnone]; rfl
  obtain ⟨⟨_, v⟩, hm, rfl⟩ := List.mem_map.mp h
  exact absurd (List.lookup_eq_none_iff.mp hl _ hm) (by simp)

private theorem lookup_ne_none_of_mem_fst {N₁ V : Type} [DecidableEq N₁]
    {slots : List (N₁ × V)} {n₁ : N₁} (h : n₁ ∈ slots.map Prod.fst) :
    slots.lookup n₁ ≠ none := by
  intro hnone
  obtain ⟨⟨_, v⟩, hm, rfl⟩ := List.mem_map.mp h
  exact absurd (List.lookup_eq_none_iff.mp hnone _ hm) (by simp)

private theorem lookupSlot_cons_of_none {N₁ V : Type} [DecidableEq N₁]
    {slots : List (N₁ × V)} {p n₁ : N₁} {idx : ℕ} {v w : V}
    (hp : lookupSlot slots p = none) (hn : lookupSlot slots n₁ = some (idx, v)) :
    lookupSlot ((p, w) :: slots) n₁ = some (idx, v) := by
  have hne : n₁ ≠ p := fun h => by rw [h, hp] at hn; cases hn
  rw [lookupSlot_cons_ne hne, hn]

private theorem lookup_eq_find? {N₁ V : Type} [DecidableEq N₁] (slots : List (N₁ × V)) (n₁ : N₁) :
    slots.lookup n₁ = (slots.find? fun e => n₁ == e.1).map Prod.snd := by
  induction slots with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, w⟩
    simp only [List.lookup_cons, List.find?_cons]
    by_cases h : (n₁ == p) = true <;> simp [h, ih]

private theorem lookupSlot_eq_find? {N₁ V : Type} [DecidableEq N₁] (slots : List (N₁ × V))
    (n₁ : N₁) :
    lookupSlot slots n₁ =
      ((slots.zip (List.range slots.length).reverse).find? fun e => n₁ == e.1.1).map
        fun e => (e.2, e.1.2) := by
  induction slots with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, w⟩
    simp only [lookupSlot, List.length_cons, List.range_succ, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.zip_cons_cons,
      List.find?_cons]
    by_cases h : (n₁ == p) = true <;> simp [h, ih]

private theorem run_interpret_sample_bind {Q₁ Q₂ S α : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type}
    (h : (q : Q₁) → StateT S (ProbOracleComp spec₂) (spec₁ q))
    (m : ℕ) (cont : Fin (m + 1) → ProbOracleComp spec₁ α) (s : S) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h)
      (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)).run s =
    ProbOracleComp.sample (ProbComp.unifFin m) >>= fun r =>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h)
        (cont r)).run s := by
  rw [ProbOracleComp.sample_unifFin, OracleComp.interpret_bind, OracleComp.interpret_query]
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]

private theorem run_interpret_query_bind {Q₁ Q₂ S α : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type}
    (h : (q : Q₁) → StateT S (ProbOracleComp spec₂) (spec₁ q))
    (q : Q₁) (cont : spec₁ q → ProbOracleComp spec₁ α) (s : S) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h)
      (ProbOracleComp.query q >>= cont)).run s =
    h q s >>= fun res =>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h)
        (cont res.1)).run res.2 := by
  rw [OracleComp.interpret_bind]
  simp only [ProbOracleComp.query, OracleComp.interpret_query, StateT.run_bind]
  rfl

private theorem simulate_run_interpret {Q₁ Q₂ Q₃ S α : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type}
    (sim : (q : Q₂) → ProbOracleComp spec₃ (spec₂ q))
    (h : (q : Q₁) → StateT S (ProbOracleComp spec₂) (spec₁ q))
    (A : ProbOracleComp spec₁ α) (s : S) :
    ProbOracleComp.simulate sim
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          h) A).run s) =
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (fun q st => ProbOracleComp.simulate sim (h q st))) A).run s := by
  induction A using ProbOracleComp.induction generalizing s with
  | pure a => rfl
  | sample_bind m cont ih =>
    rw [run_interpret_sample_bind, run_interpret_sample_bind, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample]
    exact congrArg (Bind.bind _) (funext fun r => ih r s)
  | query_bind q cont ih =>
    rw [run_interpret_query_bind, run_interpret_query_bind, ProbOracleComp.simulate_bind]
    exact congrArg (Bind.bind _) (funext fun ⟨r, s'⟩ => ih r s')

private theorem simulate_functionOracle {Q₁ Q₂ Q₃ R₁ S : Type}
    {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type}
    (c : OracleCodec Unit Q₁ fun _ => R₁)
    (sim : (q : Q₂) → ProbOracleComp spec₃ (spec₂ q))
    (h : (q : Q₁) → StateT S (ProbOracleComp spec₂) R₁) (req : Unit × List Bool) (s : S) :
    ProbOracleComp.simulate sim
      (c.functionOracle (m := StateT S (ProbOracleComp spec₂)) h req s) =
      c.functionOracle (m := StateT S (ProbOracleComp spec₃))
        (fun q st => ProbOracleComp.simulate sim (h q st)) req s := by
  unfold OracleCodec.functionOracle
  cases c.decodeQuery req with
  | none => rfl
  | some q =>
    dsimp only
    let h' : StateT S (ProbOracleComp spec₃) R₁ := fun st => ProbOracleComp.simulate sim (h q st)
    change ProbOracleComp.simulate sim ((c.encodeReply q <$> h q).run s) =
      (c.encodeReply q <$> h').run s
    rw [StateT.run_map, StateT.run_map, ProbOracleComp.simulate_map]
    rfl

end PrefixSlots

/-! ### 4. Layer-A IND-CPA reductions and multi-prefix hybrid theorem -/

section IndCPA

variable {K K' M D C N₁ N₂ : Type}

/-- Framed list encoding of seen extended-nonce pairs `(n₁, n₂)`. -/
abbrev encSeenNoncePairs {N₁ N₂ : Type} (encN₁ : N₁ ↪ List Bool) (encN₂ : N₂ ↪ List Bool) :
    List (N₁ × N₂) ↪ List Bool :=
  encList (encProd encN₁ encN₂)

/-- Framed tuple encoding of an extended-nonce CPA query `(pair, d, (n₁, n₂))`. -/
abbrev encExtCPAQuery {M D N₁ N₂ : Type} (encM : M ↪ List Bool) (encD : D ↪ List Bool)
    (encN₁ : N₁ ↪ List Bool) (encN₂ : N₂ ↪ List Bool) :
    (MessagePair M × D × (N₁ × N₂)) ↪ List Bool :=
  encProd (encMessagePair encM) (encProd encD (encProd encN₁ encN₂))

/-- Framed tuple encoding of a 4-tuple `(k', x, d, n₂)` passed to a single-user nonce-cipher
`encrypt` or `decrypt` function. -/
abbrev encNonceCipherInput {K' X D N₂ : Type} (encK' : K' ↪ List Bool) (encX : X ↪ List Bool)
    (encD : D ↪ List Bool) (encN₂ : N₂ ↪ List Bool) : (K' × X × D × N₂) ↪ List Bool :=
  encProd encK' (encProd encX (encProd encD encN₂))

/-- State of the KDF-to-IND-CPA PRF distinguisher `kdfCPAReduction`. -/
structure KdfCPAState (N₁ N₂ K' : Type) where
  /-- Admissibility flag matching `NonceCipher.cpaOracle`. -/
  ok : Bool
  /-- Seen full nonces `(n₁, n₂)`. -/
  seen : List (N₁ × N₂)
  /-- Memoized prefix-to-subkey map `(n₁, k')` avoiding redundant PRF oracle queries. -/
  cache : List (N₁ × K')
  deriving DecidableEq

/-- Framed tuple encoding of `KdfCPAState N₁ N₂ K'`. -/
enc_structure encKdfCPAState (encN₁ : N₁ ↪ List Bool) (encN₂ : N₂ ↪ List Bool)
    (encK' : K' ↪ List Bool) : KdfCPAState N₁ N₂ K' where
  ok : encBool, seen : (encSeenNoncePairs encN₁ encN₂), cache : (encList (encProd encN₁ encK'))

/-- Stateful handler for `kdfCPAReduction`: answers admissible fresh-nonce CPA queries by looking up
or querying the external PRF oracle once per distinct prefix `n₁`. -/
@[expose] def kdfCPAHandler [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool) (query : MessagePair M × D × (N₁ × N₂)) :
    StateT (KdfCPAState N₁ N₂ K') (ProbOracleComp (fun _ : N₁ => K')) (Option C)
  | st =>
    let (pair, d, (n₁, n₂)) := query
    if st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen) then
      match st.cache.lookup n₁ with
      | some k' =>
        pure (some (E.encrypt k' (pair.select b) d n₂), ⟨true, (n₁, n₂) :: st.seen, st.cache⟩)
      | none =>
        (fun k' => (some (E.encrypt k' (pair.select b) d n₂),
          ⟨true, (n₁, n₂) :: st.seen, (n₁, k') :: st.cache⟩)) <$>
          ProbOracleComp.query (spec := fun _ : N₁ => K') n₁
    else
      pure (none, ⟨false, st.seen, st.cache⟩)

/-- PRF distinguisher reducing IND-CPA (at challenge bit `b`) of `extendNonceCipher kdf E` to PRF
security of `kdf`. Caches derived subkeys per prefix so each distinct prefix `n₁` invokes the PRF
oracle at most once. -/
@[expose] def kdfCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool)
    (A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool) :
    ProbOracleComp (fun _ : N₁ => K') Bool := do
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (kdfCPAHandler E valid validN₁ validN₂ b))
      A).run ⟨true, [], []⟩
  return (st.ok && guess)

/-- Query bound for `kdfCPAReduction`: if `A` touches at most `q₁` distinct prefixes `n₁`, then
`kdfCPAReduction` makes at most `q₁` PRF queries. -/
theorem isQueryBounded_kdfCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool) {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool}
    (hA : PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ A) :
    (kdfCPAReduction E valid validN₁ validN₂ b A).IsQueryBounded q₁ := by
  have hgen : ∀ (seen : List N₁) (budget : ℕ)
      (prog : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool),
      PrefixBudgeted cpaQueryPrefix (fun _ => none) seen budget prog →
      ∀ (st : KdfCPAState N₁ N₂ K'),
        (st.ok = true → ∀ p ∈ seen, p ∈ st.cache.map Prod.fst) →
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (kdfCPAHandler E valid validN₁ validN₂ b))
          prog).run st).IsQueryBounded budget := by
    intro seen budget prog hbud
    induction hbud with
    | pureSeen _ => intro _ _; exact .pure _ _
    | pureFresh => intro _ _; exact .pure _ _
    | sample _ ih =>
      intro st hinv
      rw [run_interpret_sample_bind]
      exact ProbOracleComp.isCostBounded_sample_bind fun r => ih r st hinv
    | querySeen hmem _ ih =>
      intro st hinv
      rename_i q cont seen' budget' _
      rcases q with ⟨pair, d, n₁, n₂⟩
      rw [run_interpret_query_bind]
      conv_lhs => arg 1; unfold kdfCPAHandler
      dsimp only
      split_ifs with hcond
      · have hok : st.ok = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.1.1.1.1
        cases hlook : st.cache.lookup n₁ with
        | none => exact absurd hlook (lookup_ne_none_of_mem_fst (hinv hok n₁ hmem))
        | some k' =>
          simp only [pure_bind]
          exact ih _ _ fun _ p hp => hinv hok p hp
      · simp only [pure_bind]
        exact ih _ _ fun h => Bool.noConfusion h
    | queryFresh _ ih =>
      intro st hinv
      rename_i q cont seen' budget' _
      rcases q with ⟨pair, d, n₁, n₂⟩
      rw [run_interpret_query_bind]
      conv_lhs => arg 1; unfold kdfCPAHandler
      dsimp only
      split_ifs with hcond
      · have hok : st.ok = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.1.1.1.1
        cases hlook : st.cache.lookup n₁ with
        | some k' =>
          simp only [pure_bind]
          refine (ih _ _ fun _ p hp => ?_).mono (Nat.le_succ _)
          rcases List.mem_cons.mp hp with rfl | htail
          · exact mem_fst_of_lookup_eq_some hlook
          · exact hinv hok p htail
        | none =>
          rw [map_eq_bind_pure_comp, bind_assoc, Nat.add_comm budget' 1]
          refine (ProbOracleComp.IsQueryBounded.query n₁).bind fun k' => ?_
          simp only [Function.comp_apply, pure_bind]
          refine ih _ _ fun _ p hp => ?_
          rcases List.mem_cons.mp hp with rfl | htail
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hinv hok p htail)
      · simp only [pure_bind]
        exact (ih _ _ fun h => Bool.noConfusion h).mono (Nat.le_succ _)
  exact (hgen [] q₁ A hA ⟨true, [], []⟩ (by simp)).bind_pure

private theorem kdfCPAHandler_step_inv [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool) (g : N₁ → K')
    (q : MessagePair M × D × (N₁ × N₂)) (st : KdfCPAState N₁ N₂ K')
    (hinv : ∀ n₁ k', st.cache.lookup n₁ = some k' → k' = g n₁) :
    (∀ a st',
      (a, st') ∈ (OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun n₁ => PMF.pure (g n₁))
        (kdfCPAHandler E valid validN₁ validN₂ b q st)).support →
      ∀ n₁ k', st'.cache.lookup n₁ = some k' → k' = g n₁) ∧
    (OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle fun n₁ => PMF.pure (g n₁))
      (kdfCPAHandler E valid validN₁ validN₂ b q st)).map (fun (a, st') => (a, st'.ok, st'.seen)) =
      ProbComp.eval ((extendNonceCipher (fun (_ : Unit) => g) E).cpaOracle valid
        (validNoncePair validN₁ validN₂) () b q (st.ok, st.seen)) := by
  rcases q with ⟨pair, d, n₁, n₂⟩
  unfold kdfCPAHandler NonceCipher.cpaOracle
  dsimp only [validNoncePair, extendNonceCipher]
  by_cases hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
      decide ((n₁, n₂) ∉ st.seen)) = true
  · have hcond' : (st.ok && valid pair.msg₀ pair.msg₁ && (validN₁ n₁ && validN₂ n₂) &&
        decide ((n₁, n₂) ∉ st.seen)) = true := by simpa [Bool.and_assoc] using hcond
    simp only [hcond, hcond', ↓reduceIte]
    cases hlook : st.cache.lookup n₁ with
    | some k' =>
      rw [hinv n₁ k' hlook]
      simp only [OracleComp.interpret_pure, ProbComp.eval_pure, PMF.monad_pure_eq_pure,
        PMF.mem_support_pure_iff, PMF.pure_map]
      exact ⟨fun _ _ heq => by cases heq; exact hinv, trivial⟩
    | none =>
      simp only [OracleComp.interpret_map, ProbOracleComp.interpret_query,
        ProbComp.eval_pure, PMF.monad_map_eq_map, PMF.pure_map, PMF.mem_support_pure_iff]
      refine ⟨fun _ _ heq x y hxy => ?_, trivial⟩
      cases heq
      by_cases hxn : x = n₁
      · subst hxn
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hxy
        exact hxy.symm
      · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hxn] at hxy
        exact hinv x y hxy
  · have hcond' : (st.ok && valid pair.msg₀ pair.msg₁ && (validN₁ n₁ && validN₂ n₂) &&
        decide ((n₁, n₂) ∉ st.seen)) ≠ true := by simpa [Bool.and_assoc] using hcond
    simp only [hcond, hcond', Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure,
      ProbComp.eval_pure, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, PMF.pure_map]
    exact ⟨fun _ _ heq => by cases heq; exact hinv, trivial⟩

/-- Against any deterministic key-derivation function `g : N₁ → K'`, running `kdfCPAReduction`
produces the exact `cpaExperiment` output distribution of `extendNonceCipher (fun _ => g) E`. -/
private theorem eval_run_kdfCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool) (g : N₁ → K')
    (A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun n₁ => PMF.pure (g n₁))
        (kdfCPAReduction E valid validN₁ validN₂ b A) =
      (ProbOracleComp.runWith
        (fun q st => ProbComp.eval
          ((extendNonceCipher (fun (_ : Unit) => g) E).cpaOracle valid
            (validNoncePair validN₁ validN₂) () b q st))
        A (true, [])).map fun (guess, ok, _) => ok && guess := by
  have hrun :
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun n₁ => PMF.pure (g n₁))
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (kdfCPAHandler E valid validN₁ validN₂ b)) A).run ⟨true, [], []⟩) =
      ProbOracleComp.runWith
        (fun q st => OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle fun n₁ => PMF.pure (g n₁))
          (kdfCPAHandler E valid validN₁ validN₂ b q st)) A ⟨true, [], []⟩ := by
    rw [← OracleComp.evalWith_eq_interpret, ProbOracleComp.evalWith_run_interpret]
    simp only [OracleComp.evalWith_eq_interpret]; rfl
  have hsim := ProbOracleComp.runWith_map_state_of_invariant
    (fun q st => OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle fun n₁ => PMF.pure (g n₁))
      (kdfCPAHandler E valid validN₁ validN₂ b q st))
    (fun q st => ProbComp.eval
      ((extendNonceCipher (fun (_ : Unit) => g) E).cpaOracle valid
        (validNoncePair validN₁ validN₂) () b q st))
    (fun st => (st.ok, st.seen))
    (fun st => ∀ n₁ k', st.cache.lookup n₁ = some k' → k' = g n₁)
    (fun q st h => (kdfCPAHandler_step_inv E valid validN₁ validN₂ b g q st h).1)
    (fun q st h => (kdfCPAHandler_step_inv E valid validN₁ validN₂ b g q st h).2)
    A ⟨true, [], []⟩ (by simp)
  simp only [kdfCPAReduction, OracleComp.interpret_bind, OracleComp.interpret_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, hrun]
  rw [← PMF.bind_pure_comp, ← hsim, PMF.bind_map]
  rfl

/-- State of the single-user IND-CPA hybrid reduction `hybridCPAReduction`. Discovered prefixes
are prepended to `slots` in discovery order; `lookupSlot st.slots n₁` recovers the immutable slot
index, with `none` marking slot `j` (delegated to the external single-user oracle) and `some k'`
storing a locally sampled subkey. -/
structure HybridCPAState (N₁ N₂ K' : Type) where
  /-- Admissibility flag matching `NonceCipher.cpaOracle`. -/
  ok : Bool
  /-- Seen full nonces `(n₁, n₂)`. -/
  seen : List (N₁ × N₂)
  /-- Discovered prefix slots `(n₁, optKey)` prepended in discovery order. -/
  slots : List (N₁ × Option K')
  deriving DecidableEq

/-- Framed tuple encoding of `HybridCPAState N₁ N₂ K'`. -/
enc_structure encHybridCPAState (encN₁ : N₁ ↪ List Bool) (encN₂ : N₂ ↪ List Bool)
    (encK' : K' ↪ List Bool) : HybridCPAState N₁ N₂ K' where
  ok : encBool,
  seen : (encSeenNoncePairs encN₁ encN₂),
  slots : (encList (encProd encN₁ (encSilentOption encK')))

/-- Stateful handler for `hybridCPAReduction` at slot `j`: slots `< j` encrypt with bit `true`,
slot `j` forwards `(pair, d, n₂)` to the single-user `E` CPA oracle, and slots `> j` encrypt with
bit `false`. -/
@[expose] def hybridCPAHandler [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (query : MessagePair M × D × (N₁ × N₂)) :
    StateT (HybridCPAState N₁ N₂ K')
      (ProbOracleComp (fun _ : MessagePair M × D × N₂ => Option C)) (Option C)
  | st =>
    let (pair, d, (n₁, n₂)) := query
    if st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen) then
      match lookupSlot st.slots n₁ with
      | some (idx, some k') =>
        pure (some (E.encrypt k' (pair.select (decide (idx < j))) d n₂),
          ⟨true, (n₁, n₂) :: st.seen, st.slots⟩)
      | some (_, none) =>
        (fun reply => (reply, ⟨true, (n₁, n₂) :: st.seen, st.slots⟩)) <$>
          ProbOracleComp.query (spec := fun _ : MessagePair M × D × N₂ => Option C) (pair, d, n₂)
      | none =>
        let idx := st.slots.length
        if idx = j then
          (fun reply => (reply, ⟨true, (n₁, n₂) :: st.seen, (n₁, none) :: st.slots⟩)) <$>
            ProbOracleComp.query (spec := fun _ : MessagePair M × D × N₂ => Option C) (pair, d, n₂)
        else do
          let k' ← ProbOracleComp.sample sampleKey'
          return (some (E.encrypt k' (pair.select (decide (idx < j))) d n₂),
            ⟨true, (n₁, n₂) :: st.seen, (n₁, some k') :: st.slots⟩)
    else
      pure (none, ⟨false, st.seen, st.slots⟩)

/-- Single-user IND-CPA hybrid reduction at prefix discovery slot `j`: translates an extended-nonce
CPA adversary `A` into a single-user CPA adversary for `E`, forwarding only queries on the `j`-th
distinct prefix encountered while simulating all other prefixes with fresh local keys from
`sampleKey'`. -/
@[expose] def hybridCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool) :
    ProbOracleComp (fun _ : MessagePair M × D × N₂ => Option C) Bool := do
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (hybridCPAHandler E valid validN₁ validN₂ sampleKey' j))
      A).run ⟨true, [], []⟩
  return (st.ok && guess)

/-- Query preservation for `hybridCPAReduction`: each query of `A` triggers at most one query to
the single-user `E` CPA oracle. -/
theorem isQueryBounded_hybridCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ) {Q : ℕ}
    {A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool}
    (hQ : A.IsQueryBounded Q) :
    (hybridCPAReduction E valid validN₁ validN₂ sampleKey' j A).IsQueryBounded Q := by
  refine (ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) ?_ hQ
    (⟨true, [], []⟩ : HybridCPAState N₁ N₂ K')).bind_pure
  rintro ⟨pair, d, n₁, n₂⟩ st
  dsimp only [StateT.run, hybridCPAHandler]
  by_cases hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
      decide ((n₁, n₂) ∉ st.seen)) = true
  · simp only [hcond, ↓reduceIte]
    cases lookupSlot st.slots n₁ with
    | some val =>
      rcases val with ⟨_, _ | k'⟩
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
      · exact .pure _ 1
    | none =>
      by_cases hj : st.slots.length = j
      · simp only [hj, ↓reduceIte]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
      · simp only [hj, ↓reduceIte]
        exact (ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0).mono (Nat.zero_le 1)
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact .pure _ 1

private noncomputable def lazyCPAHybridOracle [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (j : ℕ)
    (query : MessagePair M × D × (N₁ × N₂)) :
    StateT (KdfCPAState N₁ N₂ K') PMF (Option C)
  | st =>
    let (pair, d, (n₁, n₂)) := query
    if st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen) then
      match lookupSlot st.cache n₁ with
      | some (idx, k') =>
        PMF.pure (some (E.encrypt k' (pair.select (decide (idx < j))) d n₂),
          ⟨true, (n₁, n₂) :: st.seen, st.cache⟩)
      | none =>
        let idx := st.cache.length
        keyLaw.map fun k' =>
          (some (E.encrypt k' (pair.select (decide (idx < j))) d n₂),
            ⟨true, (n₁, n₂) :: st.seen, (n₁, k') :: st.cache⟩)
    else
      PMF.pure (none, ⟨false, st.seen, st.cache⟩)

private noncomputable def preKeyCPAHybridOracle [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (j : ℕ) (kStar : K') (bStar : Bool)
    (query : MessagePair M × D × (N₁ × N₂)) :
    StateT (KdfCPAState N₁ N₂ K') PMF (Option C)
  | st =>
    let (pair, d, (n₁, n₂)) := query
    if st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen) then
      let bitOf (idx : ℕ) : Bool := if idx = j then bStar else decide (idx < j)
      match lookupSlot st.cache n₁ with
      | some (idx, k') =>
        PMF.pure (some (E.encrypt k' (pair.select (bitOf idx)) d n₂),
          ⟨true, (n₁, n₂) :: st.seen, st.cache⟩)
      | none =>
        let idx := st.cache.length
        if idx = j then
          PMF.pure (some (E.encrypt kStar (pair.select bStar) d n₂),
            ⟨true, (n₁, n₂) :: st.seen, (n₁, kStar) :: st.cache⟩)
        else
          keyLaw.map fun k' =>
            (some (E.encrypt k' (pair.select (bitOf idx)) d n₂),
              ⟨true, (n₁, n₂) :: st.seen, (n₁, k') :: st.cache⟩)
    else
      PMF.pure (none, ⟨false, st.seen, st.cache⟩)

private theorem bitOf_eq_decide (j : ℕ) (bStar : Bool) (idx : ℕ) :
    (if idx = j then bStar else decide (idx < j)) =
      decide (idx < if bStar then j + 1 else j) := by
  cases bStar with
  | false => by_cases h : idx = j <;> simp [h]
  | true => by_cases h : idx = j <;> simp [h, le_iff_lt_or_eq]

private theorem decide_lt_ite_eq_of_ne {a j : ℕ} (hne : a ≠ j) (bStar : Bool) :
    decide (a < j) = decide (a < if bStar then j + 1 else j) := by
  cases bStar with
  | false => rfl
  | true => simp [le_iff_lt_or_eq, hne]

private theorem decide_lt_ite_self (j : ℕ) (bStar : Bool) :
    decide (j < if bStar then j + 1 else j) = bStar := by
  cases bStar <;> simp

private theorem runWith_preKeyCPA_eq_of_gt [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (j : ℕ) (kStar : K') (bStar : Bool)
    (prog : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool)
    (st : KdfCPAState N₁ N₂ K') (hgt : j < st.cache.length) :
    ProbOracleComp.runWith
        (preKeyCPAHybridOracle E valid validN₁ validN₂ keyLaw j kStar bStar) prog st =
      ProbOracleComp.runWith
        (lazyCPAHybridOracle E valid validN₁ validN₂ keyLaw (if bStar then j + 1 else j))
        prog st := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.runWith_sample_bind]
    exact congrArg (PMF.bind _) (funext fun r => ih r st hgt)
  | query_bind q _ ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    rcases q with ⟨pair, d, n₁, n₂⟩
    conv_lhs => arg 1; unfold preKeyCPAHybridOracle
    conv_rhs => arg 1; unfold lazyCPAHybridOracle
    dsimp only
    by_cases hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen)) = true
    · simp only [hcond, ↓reduceIte]
      cases hlook : lookupSlot st.cache n₁ with
      | some val =>
        rcases val with ⟨idx, k'⟩
        simp only [bitOf_eq_decide, PMF.pure_bind]
        exact ih _ _ hgt
      | none =>
        have hne : st.cache.length ≠ j := Nat.ne_of_gt hgt
        simp only [hne, ↓reduceIte, decide_lt_ite_eq_of_ne hne bStar, PMF.bind_map,
          Function.comp_def]
        exact congrArg (PMF.bind keyLaw) (funext fun k' =>
          ih _ ⟨true, (n₁, n₂) :: st.seen, (n₁, k') :: st.cache⟩ (Nat.lt_succ_of_lt hgt))
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      exact ih _ _ hgt

private theorem bind_preKeyCPA_eq_lazyCPA [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (j : ℕ) (bStar : Bool)
    (prog : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool)
    (st : KdfCPAState N₁ N₂ K') (hle : st.cache.length ≤ j) :
    (keyLaw.bind fun kStar =>
      ProbOracleComp.runWith
        (preKeyCPAHybridOracle E valid validN₁ validN₂ keyLaw j kStar bStar) prog st) =
    ProbOracleComp.runWith
      (lazyCPAHybridOracle E valid validN₁ validN₂ keyLaw (if bStar then j + 1 else j))
      prog st := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure _ => simp [ProbOracleComp.runWith_pure, PMF.bind_const]
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.runWith_sample_bind]
    rw [PMF.bind_comm]
    exact congrArg (PMF.bind _) (funext fun r => ih r st hle)
  | query_bind q _ ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    rcases q with ⟨pair, d, n₁, n₂⟩
    conv_lhs => arg 2; ext kStar; arg 1; unfold preKeyCPAHybridOracle
    conv_rhs => arg 1; unfold lazyCPAHybridOracle
    dsimp only
    by_cases hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen)) = true
    · simp only [hcond, ↓reduceIte]
      cases hlook : lookupSlot st.cache n₁ with
      | some val =>
        rcases val with ⟨idx, k'⟩
        simp only [bitOf_eq_decide, PMF.pure_bind]
        exact ih _ _ hle
      | none =>
        by_cases heq : st.cache.length = j
        · simp only [heq, ↓reduceIte, decide_lt_ite_self, PMF.pure_bind, PMF.bind_map,
            Function.comp_def]
          refine congrArg (PMF.bind keyLaw) (funext fun kStar => ?_)
          exact runWith_preKeyCPA_eq_of_gt E valid validN₁ validN₂ keyLaw j kStar bStar _
            ⟨true, (n₁, n₂) :: st.seen, (n₁, kStar) :: st.cache⟩ (by simp [heq])
        · have hlt : st.cache.length < j := Nat.lt_of_le_of_ne hle heq
          simp only [heq, ↓reduceIte, decide_lt_ite_eq_of_ne heq bStar, PMF.bind_map,
            Function.comp_def]
          rw [PMF.bind_comm]
          exact congrArg (PMF.bind keyLaw) (funext fun k' =>
            ih _ ⟨true, (n₁, n₂) :: st.seen, (n₁, k') :: st.cache⟩ hlt)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      exact ih _ _ hle

private theorem lookupSlot_map_getD {N₁ K' : Type} [DecidableEq N₁] (slots : List (N₁ × Option K'))
    (kStar : K') (n₁ : N₁) :
    lookupSlot (slots.map fun p => (p.1, p.2.getD kStar)) n₁ =
      (lookupSlot slots n₁).map fun r => (r.1, r.2.getD kStar) :=
  lookupSlot_map_snd (fun o => o.getD kStar) slots n₁

private def fillHybridCPAState (kStar : K') (st : HybridCPAState N₁ N₂ K') :
    KdfCPAState N₁ N₂ K' :=
  ⟨st.ok, st.seen, st.slots.map fun p => (p.1, p.2.getD kStar)⟩

private def HybridCPACoupling [DecidableEq N₁] (j : ℕ)
    (st : HybridCPAState N₁ N₂ K') (single : Bool × List N₂) : Prop :=
  single.1 = true ∧
  (∀ n₁ idx optK, lookupSlot st.slots n₁ = some (idx, optK) → (optK = none ↔ idx = j)) ∧
  (∀ n₂, n₂ ∈ single.2 → ∃ n₁, lookupSlot st.slots n₁ = some (j, none) ∧ (n₁, n₂) ∈ st.seen)

private theorem hybridCPA_step_existing [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ) (kStar : K') (bStar : Bool)
    (pair : MessagePair M) (d : D) (n₁ : N₁) (n₂ : N₂)
    (st : HybridCPAState N₁ N₂ K') (seen_s : List N₂)
    (hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
      decide ((n₁, n₂) ∉ st.seen)) = true)
    (hnone : ∀ n idx optK, lookupSlot st.slots n = some (idx, optK) → (optK = none ↔ idx = j))
    (hseen : ∀ x, x ∈ seen_s → ∃ n, lookupSlot st.slots n = some (j, none) ∧ (n, x) ∈ st.seen)
    {idx : ℕ} {optK : Option K'} (hlook : lookupSlot st.slots n₁ = some (idx, optK)) :
    let oSingle := fun q s => ProbComp.eval (E.cpaOracle valid validN₂ kStar bStar q s)
    let step := (ProbOracleComp.runWith oSingle
      (hybridCPAHandler E valid validN₁ validN₂ sampleKey' j (pair, d, (n₁, n₂)) st)
      (true, seen_s)).map fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)
    (∀ a s', (a, s') ∈ step.support → HybridCPACoupling j s'.1 s'.2) ∧
    step.map (fun (a, s') => (a, fillHybridCPAState kStar s'.1)) =
      preKeyCPAHybridOracle E valid validN₁ validN₂ (ProbComp.eval sampleKey') j kStar bStar
        (pair, d, (n₁, n₂)) (fillHybridCPAState kStar st) := by
  have hparts := hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hparts
  dsimp only [hybridCPAHandler, preKeyCPAHybridOracle, fillHybridCPAState]
  rw [lookupSlot_map_getD]
  simp only [hcond, ↓reduceIte, hlook]
  cases optK with
  | none =>
    have hidx : idx = j := (hnone n₁ idx none hlook).mp rfl
    subst hidx
    have hfresh₂ : n₂ ∉ seen_s := fun hm => by
      obtain ⟨n₁', hn₁', hpair⟩ := hseen n₂ hm
      exact hparts.2 ((lookupSlot_inj hlook hn₁').1 ▸ hpair)
    have hcpa : ProbComp.eval (E.cpaOracle valid validN₂ kStar bStar (pair, d, n₂) (true, seen_s)) =
        PMF.pure (some (E.encrypt kStar (pair.select bStar) d n₂), (true, n₂ :: seen_s)) := by
      simp [NonceCipher.cpaOracle, hparts.1.1.1.2, hparts.1.2, hfresh₂]
    simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, hcpa, PMF.pure_map,
      Prod.map_apply, id_eq, PMF.mem_support_pure_iff, Option.map_some, Option.getD_none,
      ↓reduceIte]
    refine ⟨fun _ _ heq => ?_, trivial⟩
    cases heq
    refine ⟨rfl, hnone, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | htail
    · exact ⟨n₁, hlook, List.mem_cons_self⟩
    · obtain ⟨n₁', h₁, h₂⟩ := hseen x htail
      exact ⟨n₁', h₁, List.mem_cons_of_mem _ h₂⟩
  | some k' =>
    have hne : idx ≠ j := fun heq => by cases (hnone n₁ idx (some k') hlook).mpr heq
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      Option.map_some, Option.getD_some, hne, ↓reduceIte]
    refine ⟨fun _ _ heq => ?_, trivial⟩
    cases heq
    refine ⟨rfl, hnone, fun x hx => ?_⟩
    obtain ⟨n₁', h₁, h₂⟩ := hseen x hx
    exact ⟨n₁', h₁, List.mem_cons_of_mem _ h₂⟩

private theorem hybridCPA_step_fresh [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ) (kStar : K') (bStar : Bool)
    (pair : MessagePair M) (d : D) (n₁ : N₁) (n₂ : N₂)
    (st : HybridCPAState N₁ N₂ K') (seen_s : List N₂)
    (hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
      decide ((n₁, n₂) ∉ st.seen)) = true)
    (hnone : ∀ n idx optK, lookupSlot st.slots n = some (idx, optK) → (optK = none ↔ idx = j))
    (hseen : ∀ x, x ∈ seen_s → ∃ n, lookupSlot st.slots n = some (j, none) ∧ (n, x) ∈ st.seen)
    (hlook : lookupSlot st.slots n₁ = none) :
    let oSingle := fun q s => ProbComp.eval (E.cpaOracle valid validN₂ kStar bStar q s)
    let step := (ProbOracleComp.runWith oSingle
      (hybridCPAHandler E valid validN₁ validN₂ sampleKey' j (pair, d, (n₁, n₂)) st)
      (true, seen_s)).map fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)
    (∀ a s', (a, s') ∈ step.support → HybridCPACoupling j s'.1 s'.2) ∧
    step.map (fun (a, s') => (a, fillHybridCPAState kStar s'.1)) =
      preKeyCPAHybridOracle E valid validN₁ validN₂ (ProbComp.eval sampleKey') j kStar bStar
        (pair, d, (n₁, n₂)) (fillHybridCPAState kStar st) := by
  have hparts := hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hparts
  dsimp only [hybridCPAHandler, preKeyCPAHybridOracle, fillHybridCPAState]
  rw [lookupSlot_map_getD]
  simp only [hcond, ↓reduceIte, hlook, Option.map_none, List.length_map]
  by_cases hidx : st.slots.length = j
  · have hfresh₂ : n₂ ∉ seen_s := fun hm => by
      obtain ⟨n₁', hn₁', _⟩ := hseen n₂ hm
      have hlt := lookupSlot_lt hn₁'
      omega
    have hcpa : ProbComp.eval (E.cpaOracle valid validN₂ kStar bStar (pair, d, n₂) (true, seen_s)) =
        PMF.pure (some (E.encrypt kStar (pair.select bStar) d n₂), (true, n₂ :: seen_s)) := by
      simp [NonceCipher.cpaOracle, hparts.1.1.1.2, hparts.1.2, hfresh₂]
    simp only [hidx, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      hcpa, PMF.pure_map, Prod.map_apply, id_eq, PMF.mem_support_pure_iff, List.map_cons,
      Option.getD_none]
    refine ⟨fun _ _ heq => ?_, trivial⟩
    cases heq
    refine ⟨rfl, fun p i o hm => ?_, fun x hx => ?_⟩
    · by_cases hp : p = n₁
      · subst hp; rw [lookupSlot_cons_self] at hm; cases hm; simp [hidx]
      · rw [lookupSlot_cons_ne hp] at hm; exact hnone p i o hm
    · rcases List.mem_cons.mp hx with rfl | htail
      · exact ⟨n₁, hidx ▸ lookupSlot_cons_self n₁ none st.slots, List.mem_cons_self⟩
      · obtain ⟨n₁', h₁, h₂⟩ := hseen x htail
        exact ⟨n₁', lookupSlot_cons_of_none hlook h₁, List.mem_cons_of_mem _ h₂⟩
  · simp only [hidx, ↓reduceIte, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
      PMF.map_bind, PMF.pure_map]
    refine ⟨fun _ _ hmem => ?_, ?_⟩
    · obtain ⟨k', -, heq⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      rw [PMF.mem_support_pure_iff] at heq
      cases heq
      refine ⟨rfl, fun p i o hm => ?_, fun x hx => ?_⟩
      · by_cases hp : p = n₁
        · subst hp; rw [lookupSlot_cons_self] at hm; cases hm; simp [hidx]
        · rw [lookupSlot_cons_ne hp] at hm; exact hnone p i o hm
      · obtain ⟨n₁', h₁, h₂⟩ := hseen x hx
        exact ⟨n₁', lookupSlot_cons_of_none hlook h₁, List.mem_cons_of_mem _ h₂⟩
    · rw [PMF.map]
      simp only [List.map_cons, Option.getD_some, Function.comp_def]

private theorem eval_cpaExperiment_hybridCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool) (bStar : Bool) :
    ProbComp.eval (E.cpaExperiment sampleKey' valid validN₂
        (hybridCPAReduction E valid validN₁ validN₂ sampleKey' j A) bStar) =
      (ProbOracleComp.runWith
        (lazyCPAHybridOracle E valid validN₁ validN₂ (ProbComp.eval sampleKey')
          (if bStar then j + 1 else j))
        A ⟨true, [], []⟩).map fun (guess, st) => st.ok && guess := by
  rw [NonceCipher.eval_cpaExperiment]
  have hperKey (kStar : K') :
      (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (E.cpaOracle valid validN₂ kStar bStar q s))
        (hybridCPAReduction E valid validN₁ validN₂ sampleKey' j A) (true, [])).map
          (fun (guess, ok_s, _) => ok_s && guess) =
      (ProbOracleComp.runWith
        (preKeyCPAHybridOracle E valid validN₁ validN₂ (ProbComp.eval sampleKey') j kStar bStar)
        A ⟨true, [], []⟩).map fun (guess, st) => st.ok && guess := by
    let oSingle := fun q s => ProbComp.eval (E.cpaOracle valid validN₂ kStar bStar q s)
    let joint (q : MessagePair M × D × (N₁ × N₂))
        (s : HybridCPAState N₁ N₂ K' × (Bool × List N₂)) :=
      (ProbOracleComp.runWith oSingle
        (hybridCPAHandler E valid validN₁ validN₂ sampleKey' j q s.1) s.2).map
        fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)
    have hstep : ∀ q (s : HybridCPAState N₁ N₂ K' × (Bool × List N₂)),
        HybridCPACoupling j s.1 s.2 →
        (∀ a s', (a, s') ∈ (joint q s).support → HybridCPACoupling j s'.1 s'.2) ∧
        (joint q s).map (fun (a, s') => (a, fillHybridCPAState kStar s'.1)) =
          preKeyCPAHybridOracle E valid validN₁ validN₂ (ProbComp.eval sampleKey') j kStar bStar
            q (fillHybridCPAState kStar s.1) := by
      rintro ⟨pair, d, n₁, n₂⟩ ⟨st, ok_s, seen_s⟩ ⟨rfl, hnone, hseen⟩
      by_cases hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
          decide ((n₁, n₂) ∉ st.seen)) = true
      · cases hlook : lookupSlot st.slots n₁ with
        | some val =>
          exact hybridCPA_step_existing E valid validN₁ validN₂ sampleKey' j kStar bStar pair d
            n₁ n₂ st seen_s hcond hnone hseen hlook
        | none =>
          exact hybridCPA_step_fresh E valid validN₁ validN₂ sampleKey' j kStar bStar pair d
            n₁ n₂ st seen_s hcond hnone hseen hlook
      · dsimp only [joint, hybridCPAHandler, preKeyCPAHybridOracle, fillHybridCPAState]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
          PMF.pure_map, PMF.mem_support_pure_iff]
        exact ⟨fun _ _ heq => by cases heq; exact ⟨rfl, hnone, hseen⟩, trivial⟩
    have hinit : HybridCPACoupling (N₁ := N₁) (N₂ := N₂) (K' := K') j ⟨true, [], []⟩ (true, []) :=
      ⟨rfl, by simp, by simp⟩
    have hsim := ProbOracleComp.runWith_map_state_of_invariant joint
      (preKeyCPAHybridOracle E valid validN₁ validN₂ (ProbComp.eval sampleKey') j kStar bStar)
      (fun s => fillHybridCPAState kStar s.1) (fun s => HybridCPACoupling j s.1 s.2)
      (fun q s hs => (hstep q s hs).1) (fun q s hs => (hstep q s hs).2) A
      (⟨true, [], []⟩, (true, [])) hinit
    have hinv_end : ∀ res ∈ (ProbOracleComp.runWith joint A (⟨true, [], []⟩, (true, []))).support,
        res.2.2.1 = true := fun res hres =>
      (ProbOracleComp.runWith_invariant joint (fun s => HybridCPACoupling j s.1 s.2)
        (fun q s hs => (hstep q s hs).1) A (⟨true, [], []⟩, (true, [])) hinit res.1 res.2 hres).1
    simp only [hybridCPAReduction, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_run_interpret]
    change (((ProbOracleComp.runWith joint A (⟨true, [], []⟩, (true, []))).map
        fun ⟨guess, st, s₂⟩ => ((guess, st), s₂)).bind
        fun ⟨⟨guess, st⟩, s₂⟩ => PMF.pure (st.ok && guess, s₂)).map
        (fun (g, ok_s, _) => ok_s && g) = _
    rw [PMF.bind_map, PMF.map_bind]
    simp only [Function.comp_def, PMF.pure_map]
    have heq : (ProbOracleComp.runWith joint A (⟨true, [], []⟩, (true, []))).bind
        (fun res => PMF.pure (res.2.2.1 && (res.2.1.ok && res.1))) =
      (ProbOracleComp.runWith joint A (⟨true, [], []⟩, (true, []))).map
        (fun res => (fillHybridCPAState kStar res.2.1).ok && res.1) := by
      rw [PMF.map]
      refine PMF.bind_congr_on_support _ _ _ fun res hres => ?_
      simp [hinv_end res hres, fillHybridCPAState]
    simp only [fillHybridCPAState, List.map_nil] at hsim
    rw [heq, ← hsim, PMF.map_comp]
    rfl
  simp_rw [hperKey, ← PMF.map_bind]
  rw [bind_preKeyCPA_eq_lazyCPA E valid validN₁ validN₂ (ProbComp.eval sampleKey') j bStar A
    ⟨true, [], []⟩ (Nat.zero_le j)]

private theorem eval_lazyCPAHybrid_eq_kdf [DecidableEq N₁] [DecidableEq N₂]
    [Fintype K'] [Nonempty K']
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool) (j : ℕ) (hj : if b then True else j = 0)
    {seen : List N₁} {budget : ℕ}
    {prog : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool}
    (hbud : PrefixBudgeted cpaQueryPrefix (fun _ => none) seen budget prog)
    (st : KdfCPAState N₁ N₂ K')
    (hinv : st.ok = true → (∀ p ∈ seen, p ∈ st.cache.map Prod.fst) ∧
      (b = true → st.cache.length + budget ≤ j)) :
    (ProbOracleComp.runWith
      (lazyCPAHybridOracle E valid validN₁ validN₂ (PMF.uniformOfFintype K') j)
      prog st).map (fun (guess, st') => st'.ok && guess) =
    (ProbOracleComp.runWith
      (fun q (s : KdfCPAState N₁ N₂ K' × List (N₁ × K')) =>
        (ProbOracleComp.runWith (memoize fun _ : N₁ => PMF.uniformOfFintype K')
          (kdfCPAHandler E valid validN₁ validN₂ b q s.1) s.2).map
          fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂))
      prog (st, st.cache)).map (fun (guess, s₁, _) => s₁.ok && guess) := by
  induction hbud generalizing st with
  | pureSeen _ => simp [ProbOracleComp.runWith_pure]
  | pureFresh => simp [ProbOracleComp.runWith_pure]
  | sample _ ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun r => ih r st hinv)
  | querySeen hmem _ ih =>
    rename_i q cont seen' budget' _
    rcases q with ⟨pair, d, n₁, n₂⟩
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, PMF.map_bind, PMF.map_bind]
    conv_lhs => arg 1; unfold lazyCPAHybridOracle
    conv_rhs => arg 1; unfold kdfCPAHandler
    dsimp only
    by_cases hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen)) = true
    · have hok : st.ok = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.1.1.1.1
      obtain ⟨hseen, hlen⟩ := hinv hok
      simp only [hcond, ↓reduceIte, ← lookupSlot_snd_eq_lookup]
      cases hlook : lookupSlot st.cache n₁ with
      | none => exact absurd hlook (lookupSlot_ne_none_of_mem_fst (hseen n₁ hmem))
      | some val =>
        rcases val with ⟨idx, k'⟩
        have hbit : decide (idx < j) = b := by
          have hlt := lookupSlot_lt hlook
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hj; subst hj; simp
          · exact decide_eq_true (by have := hlen rfl; omega)
        simp only [Option.map_some, hbit, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
        exact ih _ _ fun _ => ⟨hseen, hlen⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
        PMF.pure_bind]
      exact ih _ _ fun h => Bool.noConfusion h
  | queryFresh _ ih =>
    rename_i q cont seen' budget' _
    rcases q with ⟨pair, d, n₁, n₂⟩
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, PMF.map_bind, PMF.map_bind]
    conv_lhs => arg 1; unfold lazyCPAHybridOracle
    conv_rhs => arg 1; unfold kdfCPAHandler
    dsimp only
    by_cases hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen)) = true
    · have hok : st.ok = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.1.1.1.1
      obtain ⟨hseen, hlen⟩ := hinv hok
      simp only [hcond, ↓reduceIte, ← lookupSlot_snd_eq_lookup]
      cases hlook : lookupSlot st.cache n₁ with
      | some val =>
        rcases val with ⟨idx, k'⟩
        have hbit : decide (idx < j) = b := by
          have hlt := lookupSlot_lt hlook
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hj; subst hj; simp
          · exact decide_eq_true (by have := hlen rfl; omega)
        simp only [Option.map_some, hbit, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
        refine ih _ _ fun _ => ⟨fun p hp => ?_, fun hb => by have := hlen hb; dsimp only; omega⟩
        rcases List.mem_cons.mp hp with rfl | htail
        · exact mem_fst_of_lookupSlot_eq_some hlook
        · exact hseen p htail
      | none =>
        have hbit : decide (st.cache.length < j) = b := by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hj; subst hj; simp
          · exact decide_eq_true (by have := hlen rfl; omega)
        have hlookM : st.cache.lookup n₁ = none := by rw [← lookupSlot_snd_eq_lookup, hlook]; rfl
        simp only [Option.map_none, hbit, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          memoize_of_none _ _ _ hlookM, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind,
          Prod.map_apply, id_eq, Function.comp_def]
        refine congrArg (PMF.bind (PMF.uniformOfFintype K')) (funext fun k' => ?_)
        refine ih _ ⟨true, (n₁, n₂) :: st.seen, (n₁, k') :: st.cache⟩ fun _ => ⟨fun p hp => ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | htail
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hseen p htail)
        · intro hb; have := hlen hb; simp only [List.length_cons]; omega
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
        PMF.pure_bind]
      exact ih _ _ fun h => Bool.noConfusion h

private theorem eval_lazyCPAHybrid_endpoints [DecidableEq N₁] [DecidableEq N₂]
    [Fintype N₁] [Fintype K'] [Nonempty K']
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool}
    (hA : PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ A) :
    (ProbOracleComp.runWith
      (lazyCPAHybridOracle E valid validN₁ validN₂ (PMF.uniformOfFintype K') 0)
      A ⟨true, [], []⟩).map (fun (guess, st) => st.ok && guess) =
        ProbComp.eval (PRF.idealExperiment (kdfCPAReduction E valid validN₁ validN₂ false A)) ∧
    (ProbOracleComp.runWith
      (lazyCPAHybridOracle E valid validN₁ validN₂ (PMF.uniformOfFintype K') q₁)
      A ⟨true, [], []⟩).map (fun (guess, st) => st.ok && guess) =
        ProbComp.eval (PRF.idealExperiment (kdfCPAReduction E valid validN₁ validN₂ true A)) := by
  have hwrap (b : Bool) (j : ℕ) (hj : if b then True else j = 0)
      (hle : b = true → q₁ ≤ j) :
      (ProbOracleComp.runWith
        (lazyCPAHybridOracle E valid validN₁ validN₂ (PMF.uniformOfFintype K') j)
        A ⟨true, [], []⟩).map (fun (guess, st) => st.ok && guess) =
      ProbComp.eval (PRF.idealExperiment (kdfCPAReduction E valid validN₁ validN₂ b A)) := by
    rw [PRF.eval_idealExperiment_eq_runWith_memoize]
    simp only [kdfCPAReduction, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_run_interpret, PMF.map_bind, PMF.pure_map]
    rw [← PMF.bind_pure_comp, PMF.bind_map]
    dsimp only [StateT.run]
    simpa only [PMF.map, Function.comp_def] using
      eval_lazyCPAHybrid_eq_kdf E valid validN₁ validN₂ b j hj hA ⟨true, [], []⟩
        (fun _ => ⟨by simp, fun hb => by simpa using hle hb⟩)
  exact ⟨hwrap false 0 rfl (by simp), hwrap true q₁ trivial (fun _ => le_rfl)⟩

/-- **Multi-prefix IND-CPA security reduction for `extendNonceCipher`**: for any adaptive adversary
`A` touching at most `q₁` distinct prefixes `n₁`, the IND-CPA advantage of `extendNonceCipher kdf E`
is at most the PRF advantage of `kdf` on both challenge bits (`kdfCPAReduction`) plus the sum over
the `q₁` discovery slots of the single-user IND-CPA advantages of `E` (`hybridCPAReduction`). -/
theorem cpaAdvantage_extendNonceCipher_le [Fintype K] [Nonempty K] [Fintype N₁] [DecidableEq N₁]
    [Fintype K'] [Nonempty K'] [DecidableEq N₂]
    (kdf : K → N₁ → K') (E : NonceCipher K' M D C N₂)
    (valid : M → M → Bool) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool)
    {sampleKey' : ProbComp K'} (hSample : ProbComp.eval sampleKey' = PMF.uniformOfFintype K')
    {q₁ : ℕ} {A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool}
    (hA : PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ A) :
    (extendNonceCipher kdf E).cpaAdvantage (ProbComp.uniform K) valid
        (validNoncePair validN₁ validN₂) A ≤
      PRF.advantage kdf (kdfCPAReduction E valid validN₁ validN₂ false A) +
        PRF.advantage kdf (kdfCPAReduction E valid validN₁ validN₂ true A) +
        ∑ j ∈ Finset.range q₁,
          E.cpaAdvantage sampleKey' valid validN₂
            (hybridCPAReduction E valid validN₁ validN₂ sampleKey' j A) := by
  have hreal (b : Bool) :
      ProbComp.eval ((extendNonceCipher kdf E).cpaExperiment (ProbComp.uniform K) valid
        (validNoncePair validN₁ validN₂) A b) =
      ProbComp.eval (PRF.realExperiment kdf (kdfCPAReduction E valid validN₁ validN₂ b A)) := by
    rw [NonceCipher.eval_cpaExperiment, PRF.eval_realExperiment, ProbComp.eval_uniform]
    exact congrArg (PMF.bind _) (funext fun k =>
      (eval_run_kdfCPAReduction E valid validN₁ validN₂ b (kdf k) A).symm)
  let H (j : ℕ) : Game :=
    (ProbOracleComp.runWith
      (lazyCPAHybridOracle E valid validN₁ validN₂ (PMF.uniformOfFintype K') j)
      A ⟨true, [], []⟩).map fun (guess, st) => st.ok && guess
  obtain ⟨hH0, hHq⟩ := eval_lazyCPAHybrid_endpoints E valid validN₁ validN₂ hA
  change H 0 = _ at hH0
  change H q₁ = _ at hHq
  have hstep (j : ℕ) :
      Game.advantage (H j) (H (j + 1)) =
        E.cpaAdvantage sampleKey' valid validN₂
          (hybridCPAReduction E valid validN₁ validN₂ sampleKey' j A) := by
    simp only [NonceCipher.cpaAdvantage, eval_cpaExperiment_hybridCPAReduction, hSample,
      Bool.false_eq_true, ↓reduceIte, H]
  have hhyb : Game.advantage (H 0) (H q₁) ≤
      ∑ j ∈ Finset.range q₁,
        E.cpaAdvantage sampleKey' valid validN₂
          (hybridCPAReduction E valid validN₁ validN₂ sampleKey' j A) :=
    (Game.advantage_hybrid_le_sum H q₁).trans (by simp [hstep])
  rw [NonceCipher.cpaAdvantage, hreal false, hreal true]
  have htri1 := Game.advantage_triangle
    (ProbComp.eval (PRF.realExperiment kdf (kdfCPAReduction E valid validN₁ validN₂ false A)))
    (H 0)
    (ProbComp.eval (PRF.realExperiment kdf (kdfCPAReduction E valid validN₁ validN₂ true A)))
  have htri2 := Game.advantage_triangle (H 0) (H q₁)
    (ProbComp.eval (PRF.realExperiment kdf (kdfCPAReduction E valid validN₁ validN₂ true A)))
  have hright : Game.advantage (H q₁)
      (ProbComp.eval (PRF.realExperiment kdf (kdfCPAReduction E valid validN₁ validN₂ true A))) =
      PRF.advantage kdf (kdfCPAReduction E valid validN₁ validN₂ true A) := by
    rw [hHq, Game.advantage_comm]
  rw [hH0] at htri1
  rw [hright] at htri2
  calc Game.advantage _ _
      ≤ PRF.advantage kdf (kdfCPAReduction E valid validN₁ validN₂ false A) +
          (PRF.advantage kdf (kdfCPAReduction E valid validN₁ validN₂ true A) +
            Game.advantage (H 0) (H q₁)) := by
        refine htri1.trans (add_le_add le_rfl ?_)
        rw [← hH0]
        simpa only [add_comm] using htri2
    _ = PRF.advantage kdf (kdfCPAReduction E valid validN₁ validN₂ false A) +
          PRF.advantage kdf (kdfCPAReduction E valid validN₁ validN₂ true A) +
          Game.advantage (H 0) (H q₁) := (add_assoc _ _ _).symm
    _ ≤ _ := add_le_add le_rfl hhyb

/-- Uniform-bound corollary of `cpaAdvantage_extendNonceCipher_le`: if `kdf` has `q₁`-query PRF
advantage at most `εPRF` and `E` has `Q`-query single-user IND-CPA advantage at most `εCPA`, then
any `Q`-query adversary touching at most `q₁` distinct prefixes has advantage at most
`2 * εPRF + q₁ * εCPA`. -/
theorem cpaAdvantage_extendNonceCipher_le_of_bounds [Fintype K] [Nonempty K] [Fintype N₁]
    [DecidableEq N₁] [Fintype K'] [Nonempty K'] [DecidableEq N₂]
    (kdf : K → N₁ → K') (E : NonceCipher K' M D C N₂)
    (valid : M → M → Bool) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool)
    {sampleKey' : ProbComp K'} (hSample : ProbComp.eval sampleKey' = PMF.uniformOfFintype K')
    {Q q₁ : ℕ} {εPRF εCPA : ℝ≥0}
    (hPRF : ∀ D : PRF.Adversary N₁ K', D.IsQueryBounded q₁ → PRF.advantage kdf D ≤ εPRF)
    (hCPA : ∀ B : ProbOracleComp (fun _ : MessagePair M × D × N₂ => Option C) Bool,
      B.IsQueryBounded Q → E.cpaAdvantage sampleKey' valid validN₂ B ≤ εCPA)
    {A : ProbOracleComp (fun _ : MessagePair M × D × (N₁ × N₂) => Option C) Bool}
    (hQ : A.IsQueryBounded Q)
    (hA : PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ A) :
    (extendNonceCipher kdf E).cpaAdvantage (ProbComp.uniform K) valid
        (validNoncePair validN₁ validN₂) A ≤
      2 * εPRF + q₁ * εCPA := by
  refine (cpaAdvantage_extendNonceCipher_le kdf E valid validN₁ validN₂ hSample hA).trans ?_
  have hb0 := hPRF _ (isQueryBounded_kdfCPAReduction E valid validN₁ validN₂ false hA)
  have hb1 := hPRF _ (isQueryBounded_kdfCPAReduction E valid validN₁ validN₂ true hA)
  have hsum : (∑ j ∈ Finset.range q₁, E.cpaAdvantage sampleKey' valid validN₂
      (hybridCPAReduction E valid validN₁ validN₂ sampleKey' j A)) ≤ q₁ * εCPA := by
    calc _ ≤ ∑ _j ∈ Finset.range q₁, εCPA :=
          Finset.sum_le_sum fun j _ =>
            hCPA _ (isQueryBounded_hybridCPAReduction E valid validN₁ validN₂ sampleKey' j hQ)
      _ = q₁ * εCPA := by simp
  calc _ ≤ εPRF + εPRF + q₁ * εCPA := add_le_add (add_le_add hb0 hb1) hsum
    _ = 2 * εPRF + q₁ * εCPA := by rw [two_mul]

end IndCPA

/-! ### 5. Layer-A INT-CTXT reductions and multi-prefix forgery theorem -/

section IntCtxt

variable {K K' M D C N₁ N₂ : Type}

/-- State of the KDF-to-INT-CTXT PRF distinguisher `kdfIntCtxtReduction`. -/
structure KdfIntCtxtState (C D N₁ N₂ K' : Type) where
  /-- Admissibility flag matching `NonceCipher.intCtxtOracle`. -/
  ok : Bool
  /-- Seen full encryption nonces `(n₁, n₂)`. -/
  seen : List (N₁ × N₂)
  /-- Admitted encryption reply log `(ct, ad, (n₁, n₂))`. -/
  log : List (NonceCipher.Forgery C D (N₁ × N₂))
  /-- Memoized prefix-to-subkey map `(n₁, k')`. -/
  cache : List (N₁ × K')
  deriving DecidableEq

/-- Framed tuple encoding of `KdfIntCtxtState C D N₁ N₂ K'`. -/
enc_structure encKdfIntCtxtState (encC : C ↪ List Bool) (encD : D ↪ List Bool)
    (encN₁ : N₁ ↪ List Bool) (encN₂ : N₂ ↪ List Bool) (encK' : K' ↪ List Bool) :
    KdfIntCtxtState C D N₁ N₂ K' where
  ok : encBool,
  seen : (encSeenNoncePairs encN₁ encN₂),
  log : (encList (NonceCipher.encForgery encC encD (encProd encN₁ encN₂))),
  cache : (encList (encProd encN₁ encK'))

/-- Stateful encryption handler for `kdfIntCtxtReduction`: queries the external PRF oracle at most
once per distinct prefix `n₁`. -/
@[expose] def kdfIntCtxtHandler [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (q : NonceCipher.EncQuery M D (N₁ × N₂)) :
    StateT (KdfIntCtxtState C D N₁ N₂ K') (ProbOracleComp (fun _ : N₁ => K')) (Option C)
  | st =>
    let n₁ := q.nonce.1
    let n₂ := q.nonce.2
    if st.ok && validMsg q.msg && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen) then
      match st.cache.lookup n₁ with
      | some k' =>
        let c := E.encrypt k' q.msg q.ad n₂
        pure (some c, ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log, st.cache⟩)
      | none =>
        (fun k' =>
          let c := E.encrypt k' q.msg q.ad n₂
          (some c,
            ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log, (n₁, k') :: st.cache⟩)) <$>
          ProbOracleComp.query (spec := fun _ : N₁ => K') n₁
    else
      pure (none, ⟨false, st.seen, st.log, st.cache⟩)

/-- Final forgery-verification step of `kdfIntCtxtReduction`. -/
@[expose] def kdfIntCtxtFinish [DecidableEq C] [DecidableEq D] [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool)
    (out : Option (NonceCipher.Forgery C D (N₁ × N₂)))
    (st : KdfIntCtxtState C D N₁ N₂ K') : ProbOracleComp (fun _ : N₁ => K') Bool :=
  match out with
  | none => pure false
  | some f =>
    if st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log) then
      match st.cache.lookup f.nonce.1 with
      | some k' => pure (E.decrypt k' f.ct f.ad f.nonce.2).isSome
      | none =>
        (fun k' => (E.decrypt k' f.ct f.ad f.nonce.2).isSome) <$>
          ProbOracleComp.query (spec := fun _ : N₁ => K') f.nonce.1
    else
      pure false

/-- PRF distinguisher reducing INT-CTXT of `extendNonceCipher kdf E` to PRF security of `kdf`.
Caches derived subkeys across encryption queries and the final forgery verification. -/
@[expose] def kdfIntCtxtReduction [DecidableEq C] [DecidableEq D] [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool)
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))) :
    ProbOracleComp (fun _ : N₁ => K') Bool := do
  let (out, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (kdfIntCtxtHandler E validMsg validN₁ validN₂))
      A).run ⟨true, [], [], []⟩
  kdfIntCtxtFinish E validN₁ validN₂ out st

/-- Query bound for `kdfIntCtxtReduction`: if `A` touches at most `q₁` distinct prefixes across its
encryption queries and candidate forgery, then `kdfIntCtxtReduction` makes at most `q₁` PRF queries.
-/
theorem isQueryBounded_kdfIntCtxtReduction [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))}
    (hA : PrefixBudgeted encQueryPrefix forgeryPrefix [] q₁ A) :
    (kdfIntCtxtReduction E validMsg validN₁ validN₂ A).IsQueryBounded q₁ := by
  have hgen : ∀ (seen : List N₁) (budget : ℕ)
      (prog : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
        (Option (NonceCipher.Forgery C D (N₁ × N₂)))),
      PrefixBudgeted encQueryPrefix forgeryPrefix seen budget prog →
      ∀ (st : KdfIntCtxtState C D N₁ N₂ K'),
        (st.ok = true → ∀ p ∈ seen, p ∈ st.cache.map Prod.fst) →
        (((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (kdfIntCtxtHandler E validMsg validN₁ validN₂))
          prog).run st) >>= fun (out, st') =>
            kdfIntCtxtFinish E validN₁ validN₂ out st').IsQueryBounded budget := by
    intro seen budget prog hbud
    induction hbud with
    | pureSeen ha =>
      intro st hinv
      rename_i a _ _
      simp only [OracleComp.interpret_pure, StateT.run_pure, pure_bind]
      cases a with
      | none => exact .pure _ _
      | some f =>
        dsimp only [kdfIntCtxtFinish]
        by_cases hcond : (st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 &&
            decide (f ∉ st.log)) = true
        · simp only [hcond, ↓reduceIte]
          have hok : st.ok = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.1.1.1
          cases hlook : st.cache.lookup f.nonce.1 with
          | none => exact absurd hlook (lookup_ne_none_of_mem_fst (hinv hok f.nonce.1 (ha _ rfl)))
          | some _ => exact .pure _ _
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact .pure _ _
    | pureFresh =>
      rename_i a _ budget'
      intro st _
      simp only [OracleComp.interpret_pure, StateT.run_pure, pure_bind]
      cases a with
      | none => exact .pure _ _
      | some f =>
        dsimp only [kdfIntCtxtFinish]
        by_cases hcond : (st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 &&
            decide (f ∉ st.log)) = true
        · simp only [hcond, ↓reduceIte]
          cases st.cache.lookup f.nonce.1 with
          | some _ => exact .pure _ _
          | none =>
            exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
              (ProbOracleComp.IsQueryBounded.query _)).mono (Nat.le_add_left 1 budget')
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact .pure _ _
    | sample _ ih =>
      intro st hinv
      rw [run_interpret_sample_bind, bind_assoc]
      exact ProbOracleComp.isCostBounded_sample_bind fun r => ih r st hinv
    | querySeen hmem _ ih =>
      intro st hinv
      rename_i q cont _ budget' _
      rw [run_interpret_query_bind, bind_assoc]
      conv_lhs => arg 1; unfold kdfIntCtxtHandler
      dsimp only
      split_ifs with hcond
      · have hok : st.ok = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.1.1.1.1
        cases hlook : st.cache.lookup q.nonce.1 with
        | none => exact absurd hlook (lookup_ne_none_of_mem_fst (hinv hok q.nonce.1 hmem))
        | some _ => simp only [pure_bind]; exact ih _ _ fun _ p hp => hinv hok p hp
      · simp only [pure_bind]; exact ih _ _ fun h => Bool.noConfusion h
    | queryFresh _ ih =>
      intro st hinv
      rename_i q cont _ budget' _
      rw [run_interpret_query_bind, bind_assoc]
      conv_lhs => arg 1; unfold kdfIntCtxtHandler
      dsimp only
      split_ifs with hcond
      · have hok : st.ok = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.1.1.1.1
        cases hlook : st.cache.lookup q.nonce.1 with
        | some _ =>
          simp only [pure_bind]
          refine (ih _ _ fun _ p hp => ?_).mono (Nat.le_succ _)
          rcases List.mem_cons.mp hp with rfl | htail
          · exact mem_fst_of_lookup_eq_some hlook
          · exact hinv hok p htail
        | none =>
          rw [map_eq_bind_pure_comp, bind_assoc, Nat.add_comm budget' 1]
          refine (ProbOracleComp.IsQueryBounded.query q.nonce.1).bind fun k' => ?_
          simp only [Function.comp_apply, pure_bind]
          refine ih _ _ fun _ p hp => ?_
          rcases List.mem_cons.mp hp with rfl | htail
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hinv hok p htail)
      · simp only [pure_bind]; exact (ih _ _ fun h => Bool.noConfusion h).mono (Nat.le_succ _)
  exact hgen [] q₁ A hA ⟨true, [], [], []⟩ (by simp)

private theorem kdfIntCtxtHandler_step_inv [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (g : N₁ → K') (q : NonceCipher.EncQuery M D (N₁ × N₂))
    (st : KdfIntCtxtState C D N₁ N₂ K')
    (hinv : ∀ n₁ k', st.cache.lookup n₁ = some k' → k' = g n₁) :
    (∀ a st',
      (a, st') ∈ (OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun n₁ => PMF.pure (g n₁))
        (kdfIntCtxtHandler E validMsg validN₁ validN₂ q st)).support →
      ∀ n₁ k', st'.cache.lookup n₁ = some k' → k' = g n₁) ∧
    (OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle fun n₁ => PMF.pure (g n₁))
      (kdfIntCtxtHandler E validMsg validN₁ validN₂ q st)).map
        (fun (a, st') =>
          (a, (⟨st'.ok, st'.seen, st'.log⟩ : NonceCipher.IntCtxtState C D (N₁ × N₂)))) =
      ProbComp.eval ((extendNonceCipher (fun (_ : Unit) => g) E).intCtxtOracle validMsg
        (validNoncePair validN₁ validN₂) () q ⟨st.ok, st.seen, st.log⟩) := by
  unfold kdfIntCtxtHandler NonceCipher.intCtxtOracle
  dsimp only [validNoncePair, extendNonceCipher]
  by_cases hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
      decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true
  · have hcond' : (st.ok && validMsg q.msg && (validN₁ q.nonce.1 && validN₂ q.nonce.2) &&
        decide (q.nonce ∉ st.seen)) = true := by simpa [Bool.and_assoc] using hcond
    simp only [hcond, hcond', ↓reduceIte]
    cases hlook : st.cache.lookup q.nonce.1 with
    | some k' =>
      rw [hinv q.nonce.1 k' hlook]
      simp only [OracleComp.interpret_pure, ProbComp.eval_pure, PMF.monad_pure_eq_pure,
        PMF.mem_support_pure_iff, PMF.pure_map]
      exact ⟨fun _ _ heq => by cases heq; exact hinv, trivial⟩
    | none =>
      simp only [OracleComp.interpret_map, ProbOracleComp.interpret_query,
        ProbComp.eval_pure, PMF.monad_map_eq_map, PMF.pure_map, PMF.mem_support_pure_iff]
      refine ⟨fun _ _ heq x y hxy => ?_, trivial⟩
      cases heq
      by_cases hxn : x = q.nonce.1
      · subst hxn
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hxy
        exact hxy.symm
      · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hxn] at hxy
        exact hinv x y hxy
  · have hcond' : (st.ok && validMsg q.msg && (validN₁ q.nonce.1 && validN₂ q.nonce.2) &&
        decide (q.nonce ∉ st.seen)) ≠ true := by simpa [Bool.and_assoc] using hcond
    simp only [hcond, hcond', Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure,
      ProbComp.eval_pure, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, PMF.pure_map]
    exact ⟨fun _ _ heq => by cases heq; exact hinv, trivial⟩

private theorem eval_run_kdfIntCtxtReduction [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (g : N₁ → K')
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun n₁ => PMF.pure (g n₁))
        (kdfIntCtxtReduction E validMsg validN₁ validN₂ A) =
      (ProbOracleComp.runWith
        (fun q st => ProbComp.eval
          ((extendNonceCipher (fun (_ : Unit) => g) E).intCtxtOracle validMsg
            (validNoncePair validN₁ validN₂) () q st))
        A ⟨true, [], []⟩).map fun (out, st) =>
          (extendNonceCipher (fun (_ : Unit) => g) E).intCtxtWins
            (validNoncePair validN₁ validN₂) () out st := by
  let inv : KdfIntCtxtState C D N₁ N₂ K' → Prop :=
    fun st => ∀ n₁ k', st.cache.lookup n₁ = some k' → k' = g n₁
  let proj : KdfIntCtxtState C D N₁ N₂ K' → NonceCipher.IntCtxtState C D (N₁ × N₂) :=
    fun st => ⟨st.ok, st.seen, st.log⟩
  let step := fun q st => OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun n₁ => PMF.pure (g n₁))
    (kdfIntCtxtHandler E validMsg validN₁ validN₂ q st)
  have hrun : OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle fun n₁ => PMF.pure (g n₁))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (kdfIntCtxtHandler E validMsg validN₁ validN₂)) A).run ⟨true, [], [], []⟩) =
      ProbOracleComp.runWith step A ⟨true, [], [], []⟩ := by
    rw [← OracleComp.evalWith_eq_interpret, ProbOracleComp.evalWith_run_interpret]
    simp only [OracleComp.evalWith_eq_interpret]; rfl
  have hsim := ProbOracleComp.runWith_map_state_of_invariant step
    (fun q st => ProbComp.eval ((extendNonceCipher (fun (_ : Unit) => g) E).intCtxtOracle
      validMsg (validNoncePair validN₁ validN₂) () q st))
    proj inv
    (fun q st h => (kdfIntCtxtHandler_step_inv E validMsg validN₁ validN₂ g q st h).1)
    (fun q st h => (kdfIntCtxtHandler_step_inv E validMsg validN₁ validN₂ g q st h).2)
    A ⟨true, [], [], []⟩ (by simp [inv])
  simp only [kdfIntCtxtReduction, OracleComp.interpret_bind, PMF.monad_bind_eq_bind, hrun]
  rw [← hsim, PMF.map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨out, st⟩ hmem => ?_
  have hinv_st := ProbOracleComp.runWith_invariant step inv
    (fun q st h => (kdfIntCtxtHandler_step_inv E validMsg validN₁ validN₂ g q st h).1) A
    ⟨true, [], [], []⟩ (by simp [inv]) out st hmem
  cases out with
  | none => simp [kdfIntCtxtFinish, OracleComp.interpret_pure, PMF.monad_pure_eq_pure]
  | some f =>
    dsimp only [Function.comp_def, proj, kdfIntCtxtFinish, NonceCipher.intCtxtWins, validNoncePair,
      extendNonceCipher]
    by_cases hc : (st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log)) = true
    · have hc' : (st.ok && (validN₁ f.nonce.1 && validN₂ f.nonce.2) &&
          decide (f ∉ st.log)) = true := by simpa [Bool.and_assoc] using hc
      simp only [hc, ↓reduceIte, hc', Bool.true_and]
      cases hlook : st.cache.lookup f.nonce.1 with
      | some k' =>
        rw [hinv_st f.nonce.1 k' hlook]
        simp [OracleComp.interpret_pure, PMF.monad_pure_eq_pure]
      | none =>
        simp [OracleComp.interpret_map, ProbOracleComp.interpret_query, PMF.monad_map_eq_map,
          PMF.pure_map]
    · have hc' : (st.ok && (validN₁ f.nonce.1 && validN₂ f.nonce.2) &&
          decide (f ∉ st.log)) = false := by
        simpa [Bool.and_assoc] using Bool.eq_false_iff.mpr hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hc', Bool.false_and, OracleComp.interpret_pure,
        PMF.monad_pure_eq_pure]

/-- State of the single-user INT-CTXT slot reduction `slotIntCtxtReduction`. -/
structure SlotIntCtxtState (C D N₁ N₂ K' : Type) where
  /-- Admissibility flag matching `NonceCipher.intCtxtOracle`. -/
  ok : Bool
  /-- Seen full encryption nonces `(n₁, n₂)`. -/
  seen : List (N₁ × N₂)
  /-- Admitted encryption reply log `(ct, ad, (n₁, n₂))`. -/
  log : List (NonceCipher.Forgery C D (N₁ × N₂))
  /-- Discovered prefix slots `(n₁, optKey)` prepended in discovery order (`none` at slot `j`). -/
  slots : List (N₁ × Option K')
  deriving DecidableEq

/-- Framed tuple encoding of `SlotIntCtxtState C D N₁ N₂ K'`. -/
enc_structure encSlotIntCtxtState (encC : C ↪ List Bool) (encD : D ↪ List Bool)
    (encN₁ : N₁ ↪ List Bool) (encN₂ : N₂ ↪ List Bool) (encK' : K' ↪ List Bool) :
    SlotIntCtxtState C D N₁ N₂ K' where
  ok : encBool,
  seen : (encSeenNoncePairs encN₁ encN₂),
  log : (encList (NonceCipher.encForgery encC encD (encProd encN₁ encN₂))),
  slots : (encList (encProd encN₁ (encSilentOption encK')))

/-- Stateful encryption handler for `slotIntCtxtReduction` at slot `j`. -/
@[expose] def slotIntCtxtHandler [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (q : NonceCipher.EncQuery M D (N₁ × N₂)) :
    StateT (SlotIntCtxtState C D N₁ N₂ K')
      (ProbOracleComp (fun _ : NonceCipher.EncQuery M D N₂ => Option C)) (Option C)
  | st =>
    let n₁ := q.nonce.1
    let n₂ := q.nonce.2
    if st.ok && validMsg q.msg && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen) then
      match lookupSlot st.slots n₁ with
      | some (_, some k') =>
        let c := E.encrypt k' q.msg q.ad n₂
        pure (some c, ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log, st.slots⟩)
      | some (_, none) =>
        (fun reply =>
          match reply with
          | some c => (some c, ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log, st.slots⟩)
          | none => (none, ⟨false, st.seen, st.log, st.slots⟩)) <$>
          ProbOracleComp.query (spec := fun _ : NonceCipher.EncQuery M D N₂ => Option C)
            ⟨q.msg, q.ad, n₂⟩
      | none =>
        if st.slots.length = j then
          (fun reply =>
            match reply with
            | some c =>
              (some c, ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log,
                (n₁, none) :: st.slots⟩)
            | none => (none, ⟨false, st.seen, st.log, st.slots⟩)) <$>
            ProbOracleComp.query (spec := fun _ : NonceCipher.EncQuery M D N₂ => Option C)
              ⟨q.msg, q.ad, n₂⟩
        else do
          let k' ← ProbOracleComp.sample sampleKey'
          let c := E.encrypt k' q.msg q.ad n₂
          return (some c, ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log,
            (n₁, some k') :: st.slots⟩)
    else
      pure (none, ⟨false, st.seen, st.log, st.slots⟩)

/-- Candidate-forgery projection for `slotIntCtxtReduction` at slot `j`: emits
`some ⟨c*, d*, n₂*⟩` iff `A`'s candidate forgery is admissible, fresh, and targets discovery slot
`j`. -/
@[expose] def slotIntCtxtFinish [DecidableEq C] [DecidableEq D] [DecidableEq N₁] [DecidableEq N₂]
    (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool) (j : ℕ)
    (out : Option (NonceCipher.Forgery C D (N₁ × N₂))) (st : SlotIntCtxtState C D N₁ N₂ K') :
    Option (NonceCipher.Forgery C D N₂) :=
  match out with
  | none => none
  | some f =>
    let targetIdx :=
      match lookupSlot st.slots f.nonce.1 with
      | some (idx, _) => idx
      | none => st.slots.length
    if st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log) &&
        decide (targetIdx = j) then
      some ⟨f.ct, f.ad, f.nonce.2⟩
    else
      none

/-- Single-user INT-CTXT reduction at prefix discovery slot `j`: routes queries on the `j`-th
distinct prefix encountered to the single-user `E` encryption oracle, simulates all other prefixes
with local keys from `sampleKey'`, and emits the projected candidate forgery via
`slotIntCtxtFinish`. -/
@[expose] def slotIntCtxtReduction [DecidableEq C] [DecidableEq D] [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))) :
    ProbOracleComp (fun _ : NonceCipher.EncQuery M D N₂ => Option C)
      (Option (NonceCipher.Forgery C D N₂)) := do
  let (out, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (slotIntCtxtHandler E validMsg validN₁ validN₂ sampleKey' j))
      A).run ⟨true, [], [], []⟩
  return slotIntCtxtFinish validN₁ validN₂ j out st

/-- Query preservation for `slotIntCtxtReduction`: each encryption query of `A` triggers at most
one query to the single-user `E` encryption oracle. -/
theorem isQueryBounded_slotIntCtxtReduction [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ) {Q : ℕ}
    {A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))}
    (hQ : A.IsQueryBounded Q) :
    (slotIntCtxtReduction E validMsg validN₁ validN₂ sampleKey' j A).IsQueryBounded Q := by
  have h1 : ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (slotIntCtxtHandler E validMsg validN₁ validN₂ sampleKey' j))
      A).run (⟨true, [], [], []⟩ : SlotIntCtxtState C D N₁ N₂ K')).IsQueryBounded Q := by
    refine ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) ?_ hQ
      (⟨true, [], [], []⟩ : SlotIntCtxtState C D N₁ N₂ K')
    intro q st
    dsimp only [StateT.run, slotIntCtxtHandler]
    by_cases hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
        decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true
    · simp only [hcond, ↓reduceIte]
      cases lookupSlot st.slots q.nonce.1 with
      | some val =>
        rcases val with ⟨_, _ | k'⟩
        · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
        · exact .pure _ 1
      | none =>
        by_cases hj : st.slots.length = j
        · simp only [hj, ↓reduceIte]
          exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
        · simp only [hj, ↓reduceIte]
          exact (ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0).mono (Nat.zero_le 1)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact .pure _ 1
  have h2 := h1.bind (next := fun p : Option (NonceCipher.Forgery C D (N₁ × N₂)) ×
      SlotIntCtxtState C D N₁ N₂ K' =>
    return slotIntCtxtFinish validN₁ validN₂ j p.1 p.2) fun _ => .pure _ 0
  simpa only [slotIntCtxtReduction, Nat.add_zero] using h2

private noncomputable def lazyIntCtxtOracle [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (q : NonceCipher.EncQuery M D (N₁ × N₂)) :
    StateT (KdfIntCtxtState C D N₁ N₂ K') PMF (Option C)
  | st =>
    let n₁ := q.nonce.1
    let n₂ := q.nonce.2
    if st.ok && validMsg q.msg && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen) then
      match lookupSlot st.cache n₁ with
      | some (_, k') =>
        let c := E.encrypt k' q.msg q.ad n₂
        PMF.pure (some c, ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log, st.cache⟩)
      | none =>
        keyLaw.map fun k' =>
          let c := E.encrypt k' q.msg q.ad n₂
          (some c, ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log, (n₁, k') :: st.cache⟩)
    else
      PMF.pure (none, ⟨false, st.seen, st.log, st.cache⟩)

private noncomputable def preKeyIntCtxtOracle [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (j : ℕ) (kStar : K')
    (q : NonceCipher.EncQuery M D (N₁ × N₂)) :
    StateT (KdfIntCtxtState C D N₁ N₂ K') PMF (Option C)
  | st =>
    let n₁ := q.nonce.1
    let n₂ := q.nonce.2
    if st.ok && validMsg q.msg && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen) then
      match lookupSlot st.cache n₁ with
      | some (_, k') =>
        let c := E.encrypt k' q.msg q.ad n₂
        PMF.pure (some c, ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log, st.cache⟩)
      | none =>
        if st.cache.length = j then
          let c := E.encrypt kStar q.msg q.ad n₂
          PMF.pure (some c,
            ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log, (n₁, kStar) :: st.cache⟩)
        else
          keyLaw.map fun k' =>
            let c := E.encrypt k' q.msg q.ad n₂
            (some c,
              ⟨true, (n₁, n₂) :: st.seen, ⟨c, q.ad, (n₁, n₂)⟩ :: st.log, (n₁, k') :: st.cache⟩)
    else
      PMF.pure (none, ⟨false, st.seen, st.log, st.cache⟩)

private noncomputable def lazyIntCtxtWinSlot [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool)
    (keyLaw : PMF K') (out : Option (NonceCipher.Forgery C D (N₁ × N₂)))
    (st : KdfIntCtxtState C D N₁ N₂ K') : PMF (Option ℕ) :=
  match out with
  | none => PMF.pure none
  | some f =>
    if st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log) then
      match lookupSlot st.cache f.nonce.1 with
      | some (idx, k') =>
        PMF.pure (if (E.decrypt k' f.ct f.ad f.nonce.2).isSome then some idx else none)
      | none =>
        keyLaw.map fun k' =>
          if (E.decrypt k' f.ct f.ad f.nonce.2).isSome then some st.cache.length else none
    else
      PMF.pure none

private def preKeyWinsAtSlot [DecidableEq C] [DecidableEq D] [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool)
    (j : ℕ) (kStar : K') (out : Option (NonceCipher.Forgery C D (N₁ × N₂)))
    (st : KdfIntCtxtState C D N₁ N₂ K') : Bool :=
  match out with
  | none => false
  | some f =>
    let targetIdx :=
      match lookupSlot st.cache f.nonce.1 with
      | some (idx, _) => idx
      | none => st.cache.length
    st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log) &&
      decide (targetIdx = j) && (E.decrypt kStar f.ct f.ad f.nonce.2).isSome

private theorem runWith_preKeyIntCtxt_eq_of_gt [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (j : ℕ) (kStar : K')
    (prog : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂))))
    (st : KdfIntCtxtState C D N₁ N₂ K') (hgt : j < st.cache.length)
    (hk : ∀ n₁ k', lookupSlot st.cache n₁ = some (j, k') → k' = kStar) :
    (ProbOracleComp.runWith
        (preKeyIntCtxtOracle E validMsg validN₁ validN₂ keyLaw j kStar) prog st).map
        (fun (out, st') => preKeyWinsAtSlot E validN₁ validN₂ j kStar out st') =
      ((ProbOracleComp.runWith
        (lazyIntCtxtOracle E validMsg validN₁ validN₂ keyLaw) prog st).bind
        fun (out, st') => lazyIntCtxtWinSlot E validN₁ validN₂ keyLaw out st').map
        (fun opt => decide (opt = some j)) := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure out =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind,
      preKeyWinsAtSlot, lazyIntCtxtWinSlot]
    cases out with
    | none => simp
    | some f =>
      by_cases hcond : (st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 &&
          decide (f ∉ st.log)) = true
      · simp only [hcond, ↓reduceIte]
        cases hlook : lookupSlot st.cache f.nonce.1 with
        | some val =>
          rcases val with ⟨idx, k'⟩
          by_cases hidx : idx = j
          · subst hidx; rw [hk f.nonce.1 k' hlook]
            cases hdec : E.decrypt kStar f.ct f.ad f.nonce.2 <;> simp [hdec]
          · cases hdec : E.decrypt k' f.ct f.ad f.nonce.2 <;> simp [hdec, hidx]
        | none =>
          have hne : st.cache.length ≠ j := Nat.ne_of_gt hgt
          simp only [Bool.true_and, decide_eq_false hne, Bool.false_and, PMF.map_comp,
            Function.comp_def]
          rw [← PMF.map_const keyLaw false]
          refine congrArg (PMF.map · keyLaw) (funext fun k' => ?_)
          cases hdec : E.decrypt k' f.ct f.ad f.nonce.2 <;> simp [hne]
      · have hf : (st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 &&
            decide (f ∉ st.log)) = false := Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
        rfl
  | sample_bind _ _ ih =>
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.map_bind,
      PMF.bind_bind, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun r => ih r st hgt hk)
  | query_bind q _ ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, PMF.map_bind, PMF.bind_bind, PMF.map_bind]
    conv_lhs => arg 1; unfold preKeyIntCtxtOracle
    conv_rhs => arg 1; unfold lazyIntCtxtOracle
    dsimp only
    by_cases hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
        decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true
    · simp only [hcond, ↓reduceIte]
      cases hlook : lookupSlot st.cache q.nonce.1 with
      | some _ => simp only [PMF.pure_bind]; exact ih _ _ hgt hk
      | none =>
        have hne : st.cache.length ≠ j := Nat.ne_of_gt hgt
        simp only [hne, ↓reduceIte, PMF.bind_map, Function.comp_def]
        refine congrArg (PMF.bind keyLaw) (funext fun k' =>
          ih _ ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
            ⟨E.encrypt k' q.msg q.ad q.nonce.2, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log,
            (q.nonce.1, k') :: st.cache⟩ (Nat.lt_succ_of_lt hgt) fun x y hxy => ?_)
        by_cases hx : x = q.nonce.1
        · subst hx; rw [lookupSlot_cons_self] at hxy; cases hxy; exact absurd rfl hne
        · rw [lookupSlot_cons_ne hx] at hxy; exact hk x y hxy
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]; exact ih _ _ hgt hk

private theorem bind_preKeyIntCtxt_eq_lazyIntCtxt [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (j : ℕ)
    (prog : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂))))
    (st : KdfIntCtxtState C D N₁ N₂ K') (hle : st.cache.length ≤ j) :
    (keyLaw.bind fun kStar =>
      (ProbOracleComp.runWith
        (preKeyIntCtxtOracle E validMsg validN₁ validN₂ keyLaw j kStar) prog st).map
        (fun (out, st') => preKeyWinsAtSlot E validN₁ validN₂ j kStar out st')) =
    ((ProbOracleComp.runWith
      (lazyIntCtxtOracle E validMsg validN₁ validN₂ keyLaw) prog st).bind
      fun (out, st') => lazyIntCtxtWinSlot E validN₁ validN₂ keyLaw out st').map
      (fun opt => decide (opt = some j)) := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure out =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind,
      preKeyWinsAtSlot, lazyIntCtxtWinSlot]
    cases out with
    | none => simp [PMF.bind_const]
    | some f =>
      by_cases hcond : (st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 &&
          decide (f ∉ st.log)) = true
      · simp only [hcond, ↓reduceIte]
        cases hlook : lookupSlot st.cache f.nonce.1 with
        | some val =>
          rcases val with ⟨idx, k'⟩
          have hne : idx ≠ j := Nat.ne_of_lt ((lookupSlot_lt hlook).trans_le hle)
          simp only [Bool.true_and, decide_eq_false hne, Bool.false_and, PMF.bind_const]
          cases E.decrypt k' f.ct f.ad f.nonce.2 <;> simp [hne]
        | none =>
          by_cases heq : st.cache.length = j
          · simp only [Bool.true_and, heq, decide_true, PMF.map, PMF.bind_bind, PMF.pure_bind,
              Function.comp_def]
            refine congrArg (PMF.bind keyLaw) (funext fun k' => ?_)
            cases E.decrypt k' f.ct f.ad f.nonce.2 <;> simp
          · simp only [Bool.true_and, decide_eq_false heq, Bool.false_and, PMF.bind_const,
              PMF.map_comp, Function.comp_def]
            rw [← PMF.map_const keyLaw false]
            refine congrArg (PMF.map · keyLaw) (funext fun k' => ?_)
            cases E.decrypt k' f.ct f.ad f.nonce.2 <;> simp [heq]
      · have hf : (st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 &&
            decide (f ∉ st.log)) = false := Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.pure_map, PMF.bind_const]
        rfl
  | sample_bind _ _ ih =>
    simp_rw [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    rw [PMF.bind_comm, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    rw [← PMF.map_bind]
    exact ih r st hle
  | query_bind q cont ih =>
    have hstepL (kStar : K') :
        (ProbOracleComp.runWith (preKeyIntCtxtOracle E validMsg validN₁ validN₂ keyLaw j kStar)
          (ProbOracleComp.query q >>= cont) st).map
          (fun (out, st') => preKeyWinsAtSlot E validN₁ validN₂ j kStar out st') =
        (preKeyIntCtxtOracle E validMsg validN₁ validN₂ keyLaw j kStar q st).bind fun res =>
          (ProbOracleComp.runWith (preKeyIntCtxtOracle E validMsg validN₁ validN₂ keyLaw j kStar)
            (cont res.1) res.2).map
            (fun (out, st') => preKeyWinsAtSlot E validN₁ validN₂ j kStar out st') := by
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    simp_rw [hstepL]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind, PMF.map_bind]
    conv_lhs => arg 2; ext kStar; arg 1; unfold preKeyIntCtxtOracle
    conv_rhs => arg 1; unfold lazyIntCtxtOracle
    dsimp only
    by_cases hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
        decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true
    · simp only [hcond, ↓reduceIte]
      cases hlook : lookupSlot st.cache q.nonce.1 with
      | some _ => simp only [PMF.pure_bind]; exact ih _ _ hle
      | none =>
        by_cases heq : st.cache.length = j
        · simp only [heq, ↓reduceIte, PMF.pure_bind, PMF.bind_map, Function.comp_def]
          refine congrArg (PMF.bind keyLaw) (funext fun kStar => ?_)
          refine runWith_preKeyIntCtxt_eq_of_gt E validMsg validN₁ validN₂ keyLaw j kStar _
            ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
              ⟨E.encrypt kStar q.msg q.ad q.nonce.2, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log,
              (q.nonce.1, kStar) :: st.cache⟩
            (by simp [heq]) fun x y hxy => ?_
          by_cases hx : x = q.nonce.1
          · subst hx; rw [lookupSlot_cons_self] at hxy; cases hxy; rfl
          · rw [lookupSlot_cons_ne hx] at hxy
            exact absurd (lookupSlot_lt hxy) (by omega)
        · have hltj : st.cache.length < j := Nat.lt_of_le_of_ne hle heq
          simp only [heq, ↓reduceIte, PMF.bind_map, Function.comp_def]
          rw [PMF.bind_comm]
          exact congrArg (PMF.bind keyLaw) (funext fun k' =>
            ih _ ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
              ⟨E.encrypt k' q.msg q.ad q.nonce.2, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log,
              (q.nonce.1, k') :: st.cache⟩ hltj)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]; exact ih _ _ hle

private def fillSlotIntCtxtState (kStar : K') (st : SlotIntCtxtState C D N₁ N₂ K') :
    KdfIntCtxtState C D N₁ N₂ K' :=
  ⟨st.ok, st.seen, st.log, st.slots.map fun p => (p.1, p.2.getD kStar)⟩

private def SlotIntCtxtCoupling [DecidableEq N₁]
    (j : ℕ) (st : SlotIntCtxtState C D N₁ N₂ K') (single : NonceCipher.IntCtxtState C D N₂) :
    Prop :=
  single.ok = true ∧
  (∀ n₁ idx optK, lookupSlot st.slots n₁ = some (idx, optK) → (optK = none ↔ idx = j)) ∧
  (∀ n₂, n₂ ∈ single.seen → ∃ n₁, lookupSlot st.slots n₁ = some (j, none) ∧ (n₁, n₂) ∈ st.seen) ∧
  (∀ f, f ∈ single.log → ∃ n₁, lookupSlot st.slots n₁ = some (j, none) ∧
    ⟨f.ct, f.ad, (n₁, f.nonce)⟩ ∈ st.log)

private theorem slotIntCtxt_step_existing [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ) (kStar : K')
    (q : NonceCipher.EncQuery M D (N₁ × N₂)) (st : SlotIntCtxtState C D N₁ N₂ K')
    (seen_s : List N₂) (log_s : List (NonceCipher.Forgery C D N₂))
    (hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
      decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true)
    (hnone : ∀ n idx optK, lookupSlot st.slots n = some (idx, optK) → (optK = none ↔ idx = j))
    (hseen : ∀ x, x ∈ seen_s → ∃ n, lookupSlot st.slots n = some (j, none) ∧ (n, x) ∈ st.seen)
    (hlog : ∀ f, f ∈ log_s → ∃ n, lookupSlot st.slots n = some (j, none) ∧
      ⟨f.ct, f.ad, (n, f.nonce)⟩ ∈ st.log)
    {idx : ℕ} {optK : Option K'} (hlook : lookupSlot st.slots q.nonce.1 = some (idx, optK)) :
    let oSingle := fun q' s => ProbComp.eval (E.intCtxtOracle validMsg validN₂ kStar q' s)
    let step := (ProbOracleComp.runWith oSingle
      (slotIntCtxtHandler E validMsg validN₁ validN₂ sampleKey' j q st)
      ⟨true, seen_s, log_s⟩).map fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)
    (∀ a s', (a, s') ∈ step.support → SlotIntCtxtCoupling j s'.1 s'.2) ∧
    step.map (fun (a, s') => (a, fillSlotIntCtxtState kStar s'.1)) =
      preKeyIntCtxtOracle E validMsg validN₁ validN₂ (ProbComp.eval sampleKey') j kStar
        q (fillSlotIntCtxtState kStar st) := by
  have hparts := hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hparts
  dsimp only [slotIntCtxtHandler, preKeyIntCtxtOracle, fillSlotIntCtxtState]
  rw [lookupSlot_map_getD]
  simp only [hcond, ↓reduceIte, hlook]
  cases optK with
  | none =>
    have hidx : idx = j := (hnone q.nonce.1 idx none hlook).mp rfl
    subst hidx
    have hfresh₂ : q.nonce.2 ∉ seen_s := fun hm => by
      obtain ⟨n₁', hn₁', hpair⟩ := hseen q.nonce.2 hm
      exact hparts.2 ((lookupSlot_inj hlook hn₁').1 ▸ hpair)
    have hor : ProbComp.eval (E.intCtxtOracle validMsg validN₂ kStar ⟨q.msg, q.ad, q.nonce.2⟩
        ⟨true, seen_s, log_s⟩) =
        PMF.pure (some (E.encrypt kStar q.msg q.ad q.nonce.2),
          ⟨true, q.nonce.2 :: seen_s,
            ⟨E.encrypt kStar q.msg q.ad q.nonce.2, q.ad, q.nonce.2⟩ :: log_s⟩) := by
      simp [NonceCipher.intCtxtOracle, hparts.1.1.1.2, hparts.1.2, hfresh₂]
    simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, hor, PMF.pure_map,
      Prod.map_apply, id_eq, PMF.mem_support_pure_iff, Option.map_some, Option.getD_none]
    refine ⟨fun _ _ heq => ?_, trivial⟩
    cases heq
    refine ⟨rfl, hnone, fun x hx => ?_, fun f hf => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | htail
      · exact ⟨q.nonce.1, hlook, List.mem_cons_self⟩
      · obtain ⟨n₁', h₁, h₂⟩ := hseen x htail; exact ⟨n₁', h₁, List.mem_cons_of_mem _ h₂⟩
    · rcases List.mem_cons.mp hf with rfl | htail
      · exact ⟨q.nonce.1, hlook, List.mem_cons_self⟩
      · obtain ⟨n₁', h₁, h₂⟩ := hlog f htail; exact ⟨n₁', h₁, List.mem_cons_of_mem _ h₂⟩
  | some k' =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      Option.map_some, Option.getD_some]
    refine ⟨fun _ _ heq => ?_, trivial⟩
    cases heq
    refine ⟨rfl, hnone, fun x hx => ?_, fun f hf => ?_⟩
    · obtain ⟨n₁', h₁, h₂⟩ := hseen x hx; exact ⟨n₁', h₁, List.mem_cons_of_mem _ h₂⟩
    · obtain ⟨n₁', h₁, h₂⟩ := hlog f hf; exact ⟨n₁', h₁, List.mem_cons_of_mem _ h₂⟩

private theorem slotIntCtxt_step_fresh [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ) (kStar : K')
    (q : NonceCipher.EncQuery M D (N₁ × N₂)) (st : SlotIntCtxtState C D N₁ N₂ K')
    (seen_s : List N₂) (log_s : List (NonceCipher.Forgery C D N₂))
    (hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
      decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true)
    (hnone : ∀ n idx optK, lookupSlot st.slots n = some (idx, optK) → (optK = none ↔ idx = j))
    (hseen : ∀ x, x ∈ seen_s → ∃ n, lookupSlot st.slots n = some (j, none) ∧ (n, x) ∈ st.seen)
    (hlog : ∀ f, f ∈ log_s → ∃ n, lookupSlot st.slots n = some (j, none) ∧
      ⟨f.ct, f.ad, (n, f.nonce)⟩ ∈ st.log)
    (hlook : lookupSlot st.slots q.nonce.1 = none) :
    let oSingle := fun q' s => ProbComp.eval (E.intCtxtOracle validMsg validN₂ kStar q' s)
    let step := (ProbOracleComp.runWith oSingle
      (slotIntCtxtHandler E validMsg validN₁ validN₂ sampleKey' j q st)
      ⟨true, seen_s, log_s⟩).map fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)
    (∀ a s', (a, s') ∈ step.support → SlotIntCtxtCoupling j s'.1 s'.2) ∧
    step.map (fun (a, s') => (a, fillSlotIntCtxtState kStar s'.1)) =
      preKeyIntCtxtOracle E validMsg validN₁ validN₂ (ProbComp.eval sampleKey') j kStar
        q (fillSlotIntCtxtState kStar st) := by
  have hparts := hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hparts
  dsimp only [slotIntCtxtHandler, preKeyIntCtxtOracle, fillSlotIntCtxtState]
  rw [lookupSlot_map_getD]
  simp only [hcond, ↓reduceIte, hlook, Option.map_none, List.length_map]
  by_cases hidx : st.slots.length = j
  · have hfresh₂ : q.nonce.2 ∉ seen_s := fun hm => by
      obtain ⟨n₁', hn₁', _⟩ := hseen q.nonce.2 hm
      have hlt := lookupSlot_lt hn₁'
      omega
    have hor : ProbComp.eval (E.intCtxtOracle validMsg validN₂ kStar ⟨q.msg, q.ad, q.nonce.2⟩
        ⟨true, seen_s, log_s⟩) =
        PMF.pure (some (E.encrypt kStar q.msg q.ad q.nonce.2),
          ⟨true, q.nonce.2 :: seen_s,
            ⟨E.encrypt kStar q.msg q.ad q.nonce.2, q.ad, q.nonce.2⟩ :: log_s⟩) := by
      simp [NonceCipher.intCtxtOracle, hparts.1.1.1.2, hparts.1.2, hfresh₂]
    simp only [hidx, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      hor, PMF.pure_map, Prod.map_apply, id_eq, PMF.mem_support_pure_iff, List.map_cons,
      Option.getD_none]
    refine ⟨fun _ _ heq => ?_, trivial⟩
    cases heq
    refine ⟨rfl, fun p i o hm => ?_, fun x hx => ?_, fun f hf => ?_⟩
    · by_cases hp : p = q.nonce.1
      · subst hp; rw [lookupSlot_cons_self] at hm; cases hm; simp [hidx]
      · rw [lookupSlot_cons_ne hp] at hm; exact hnone p i o hm
    · rcases List.mem_cons.mp hx with rfl | htail
      · exact ⟨q.nonce.1, hidx ▸ lookupSlot_cons_self _ none st.slots, List.mem_cons_self⟩
      · obtain ⟨n₁', h₁, h₂⟩ := hseen x htail
        exact ⟨n₁', lookupSlot_cons_of_none hlook h₁, List.mem_cons_of_mem _ h₂⟩
    · rcases List.mem_cons.mp hf with rfl | htail
      · exact ⟨q.nonce.1, hidx ▸ lookupSlot_cons_self _ none st.slots, List.mem_cons_self⟩
      · obtain ⟨n₁', h₁, h₂⟩ := hlog f htail
        exact ⟨n₁', lookupSlot_cons_of_none hlook h₁, List.mem_cons_of_mem _ h₂⟩
  · simp only [hidx, ↓reduceIte, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
      PMF.map_bind, PMF.pure_map]
    refine ⟨fun _ _ hmem => ?_, ?_⟩
    · obtain ⟨k', -, heq⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      rw [PMF.mem_support_pure_iff] at heq
      cases heq
      refine ⟨rfl, fun p i o hm => ?_, fun x hx => ?_, fun f hf => ?_⟩
      · by_cases hp : p = q.nonce.1
        · subst hp; rw [lookupSlot_cons_self] at hm; cases hm; simp [hidx]
        · rw [lookupSlot_cons_ne hp] at hm; exact hnone p i o hm
      · obtain ⟨n₁', h₁, h₂⟩ := hseen x hx
        exact ⟨n₁', lookupSlot_cons_of_none hlook h₁, List.mem_cons_of_mem _ h₂⟩
      · obtain ⟨n₁', h₁, h₂⟩ := hlog f hf
        exact ⟨n₁', lookupSlot_cons_of_none hlook h₁, List.mem_cons_of_mem _ h₂⟩
    · rw [PMF.map]
      simp only [List.map_cons, Option.getD_some, Function.comp_def]

private theorem eval_intCtxtExperiment_slotIntCtxtReduction [DecidableEq C] [DecidableEq D]
    [DecidableEq N₁] [DecidableEq N₂] (E : NonceCipher K' M D C N₂) (validMsg : M → Bool)
    (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))) :
    ProbComp.eval (E.intCtxtExperiment sampleKey' validMsg validN₂
        (slotIntCtxtReduction E validMsg validN₁ validN₂ sampleKey' j A)) =
      ((ProbOracleComp.runWith
        (lazyIntCtxtOracle E validMsg validN₁ validN₂ (ProbComp.eval sampleKey'))
        A ⟨true, [], [], []⟩).bind
        fun (out, st) => lazyIntCtxtWinSlot E validN₁ validN₂ (ProbComp.eval sampleKey') out st).map
        (fun opt => decide (opt = some j)) := by
  rw [NonceCipher.eval_intCtxtExperiment]
  have hperKey (kStar : K') :
      (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (E.intCtxtOracle validMsg validN₂ kStar q s))
        (slotIntCtxtReduction E validMsg validN₁ validN₂ sampleKey' j A) ⟨true, [], []⟩).map
          (fun (out, st_s) => E.intCtxtWins validN₂ kStar out st_s) =
      (ProbOracleComp.runWith
        (preKeyIntCtxtOracle E validMsg validN₁ validN₂ (ProbComp.eval sampleKey') j kStar)
        A ⟨true, [], [], []⟩).map
          (fun (out, st') => preKeyWinsAtSlot E validN₁ validN₂ j kStar out st') := by
    let oSingle := fun q s => ProbComp.eval (E.intCtxtOracle validMsg validN₂ kStar q s)
    let joint (q : NonceCipher.EncQuery M D (N₁ × N₂))
        (s : SlotIntCtxtState C D N₁ N₂ K' × NonceCipher.IntCtxtState C D N₂) :=
      (ProbOracleComp.runWith oSingle
        (slotIntCtxtHandler E validMsg validN₁ validN₂ sampleKey' j q s.1) s.2).map
        fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)
    have hstep : ∀ q s, SlotIntCtxtCoupling j s.1 s.2 →
        (∀ a s', (a, s') ∈ (joint q s).support → SlotIntCtxtCoupling j s'.1 s'.2) ∧
        (joint q s).map (fun (a, s') => (a, fillSlotIntCtxtState kStar s'.1)) =
          preKeyIntCtxtOracle E validMsg validN₁ validN₂ (ProbComp.eval sampleKey') j kStar
            q (fillSlotIntCtxtState kStar s.1) := by
      rintro q ⟨st, ⟨ok_s, seen_s, log_s⟩⟩ ⟨hok_s, hnone, hseen, hlog⟩
      dsimp only at hok_s; subst hok_s
      by_cases hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
          decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true
      · cases hlook : lookupSlot st.slots q.nonce.1 with
        | some _ =>
          exact slotIntCtxt_step_existing E validMsg validN₁ validN₂ sampleKey' j kStar q st
            seen_s log_s hcond hnone hseen hlog hlook
        | none =>
          exact slotIntCtxt_step_fresh E validMsg validN₁ validN₂ sampleKey' j kStar q st
            seen_s log_s hcond hnone hseen hlog hlook
      · dsimp only [joint, slotIntCtxtHandler, preKeyIntCtxtOracle, fillSlotIntCtxtState]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
          PMF.pure_map, PMF.mem_support_pure_iff]
        exact ⟨fun _ _ heq => by cases heq; exact ⟨rfl, hnone, hseen, hlog⟩, trivial⟩
    have hinit : SlotIntCtxtCoupling (C := C) (D := D) (N₁ := N₁) (N₂ := N₂) (K' := K') j
        ⟨true, [], [], []⟩ ⟨true, [], []⟩ := ⟨rfl, by simp, by simp, by simp⟩
    have hsim := ProbOracleComp.runWith_map_state_of_invariant joint
      (preKeyIntCtxtOracle E validMsg validN₁ validN₂ (ProbComp.eval sampleKey') j kStar)
      (fun s => fillSlotIntCtxtState kStar s.1) (fun s => SlotIntCtxtCoupling j s.1 s.2)
      (fun q s hs => (hstep q s hs).1) (fun q s hs => (hstep q s hs).2) A
      (⟨true, [], [], []⟩, ⟨true, [], []⟩) hinit
    simp only [slotIntCtxtReduction, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_run_interpret]
    change (((ProbOracleComp.runWith joint A (⟨true, [], [], []⟩, ⟨true, [], []⟩)).map
        fun ⟨out, st, s₂⟩ => ((out, st), s₂)).bind
        fun ⟨⟨out, st⟩, s₂⟩ => ProbOracleComp.runWith oSingle
          (pure (slotIntCtxtFinish validN₁ validN₂ j out st)) s₂).map
        (fun x => E.intCtxtWins validN₂ kStar x.1 x.2) =
      (ProbOracleComp.runWith
        (preKeyIntCtxtOracle E validMsg validN₁ validN₂ (ProbComp.eval sampleKey') j kStar) A
        (fillSlotIntCtxtState kStar (⟨true, [], [], []⟩ : SlotIntCtxtState C D N₁ N₂ K'))).map
        (fun x => preKeyWinsAtSlot E validN₁ validN₂ j kStar x.1 x.2)
    rw [← hsim, PMF.map_comp, PMF.map_bind, PMF.bind_map, PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨out, st, single⟩ hmem => ?_
    obtain ⟨hok_s, _, _, hlog⟩ := ProbOracleComp.runWith_invariant joint
      (fun s => SlotIntCtxtCoupling j s.1 s.2) (fun q s hs => (hstep q s hs).1) A
      (⟨true, [], [], []⟩, ⟨true, [], []⟩) hinit out (st, single) hmem
    dsimp only at hok_s hlog
    cases out with
    | none => simp [slotIntCtxtFinish, ProbOracleComp.runWith_pure, preKeyWinsAtSlot]
    | some f =>
      rcases f with ⟨ct, ad, n₁, n₂⟩
      let tidx := match lookupSlot st.slots n₁ with
        | some (idx, _) => idx
        | none => st.slots.length
      have hidxEq : (match lookupSlot (fillSlotIntCtxtState kStar st).cache n₁ with
          | some (idx, _) => idx | none => (fillSlotIntCtxtState kStar st).cache.length) =
          tidx := by
        simp only [tidx, fillSlotIntCtxtState, lookupSlot_map_getD, List.length_map]
        cases lookupSlot st.slots n₁ <;> rfl
      dsimp only [Function.comp_def, preKeyWinsAtSlot, fillSlotIntCtxtState,
        slotIntCtxtFinish] at hidxEq ⊢
      rw [hidxEq]
      change (ProbOracleComp.runWith oSingle (pure (if st.ok && validN₁ n₁ && validN₂ n₂ &&
          decide (⟨ct, ad, (n₁, n₂)⟩ ∉ st.log) && decide (tidx = j) then some ⟨ct, ad, n₂⟩
          else none)) single).map (fun x => E.intCtxtWins validN₂ kStar x.1 x.2) = _
      by_cases hcond : (st.ok && validN₁ n₁ && validN₂ n₂ && decide (⟨ct, ad, (n₁, n₂)⟩ ∉ st.log) &&
          decide (tidx = j)) = true
      · simp only [hcond, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
          NonceCipher.intCtxtWins_some, Bool.true_and, hok_s]
        have hparts := hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hparts
        have hfreshS : (⟨ct, ad, n₂⟩ : NonceCipher.Forgery C D N₂) ∉ single.log := by
          intro hm
          obtain ⟨n₁', hn₁', hmemL⟩ := hlog _ hm
          cases hlook : lookupSlot st.slots n₁ with
          | none =>
            have ht : tidx = st.slots.length := by simp [tidx, hlook]
            rw [ht] at hparts
            have hlt := lookupSlot_lt hn₁'
            omega
          | some val =>
            rcases val with ⟨idx, _⟩
            have ht : tidx = idx := by simp [tidx, hlook]
            rw [ht] at hparts
            have hne := (lookupSlot_inj (hparts.2 ▸ hlook) hn₁').1
            subst hne
            exact hparts.1.2 hmemL
        simp [hparts.1.1.2, hfreshS]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hf : (st.ok && validN₁ n₁ && validN₂ n₂ && decide (⟨ct, ad, (n₁, n₂)⟩ ∉ st.log) &&
            decide (tidx = j)) = false := Bool.eq_false_iff.mpr hcond
        simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Bool.false_and,
          NonceCipher.intCtxtWins_none]
  simp_rw [hperKey]
  exact bind_preKeyIntCtxt_eq_lazyIntCtxt E validMsg validN₁ validN₂ (ProbComp.eval sampleKey') j A
    ⟨true, [], [], []⟩ (Nat.zero_le j)

private theorem lazyIntCtxtOracle_apply [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (keyLaw : PMF K') (q : NonceCipher.EncQuery M D (N₁ × N₂))
    (st : KdfIntCtxtState C D N₁ N₂ K') :
    lazyIntCtxtOracle E validMsg validN₁ validN₂ keyLaw q st =
      if st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
          decide ((q.nonce.1, q.nonce.2) ∉ st.seen) then
        match lookupSlot st.cache q.nonce.1 with
        | some (_, k') =>
          let c := E.encrypt k' q.msg q.ad q.nonce.2
          PMF.pure (some c,
            ⟨true, (q.nonce.1, q.nonce.2) :: st.seen, ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log,
              st.cache⟩)
        | none =>
          keyLaw.map fun k' =>
            let c := E.encrypt k' q.msg q.ad q.nonce.2
            (some c,
              ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
                ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, (q.nonce.1, k') :: st.cache⟩)
      else
        PMF.pure (none, ⟨false, st.seen, st.log, st.cache⟩) := rfl

private theorem kdfIntCtxtHandler_apply [DecidableEq N₁] [DecidableEq N₂]
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (q : NonceCipher.EncQuery M D (N₁ × N₂))
    (st : KdfIntCtxtState C D N₁ N₂ K') :
    kdfIntCtxtHandler E validMsg validN₁ validN₂ q st =
      if st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
          decide ((q.nonce.1, q.nonce.2) ∉ st.seen) then
        match st.cache.lookup q.nonce.1 with
        | some k' =>
          let c := E.encrypt k' q.msg q.ad q.nonce.2
          pure (some c,
            ⟨true, (q.nonce.1, q.nonce.2) :: st.seen, ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log,
              st.cache⟩)
        | none =>
          (fun k' =>
            let c := E.encrypt k' q.msg q.ad q.nonce.2
            (some c,
              ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
                ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, (q.nonce.1, k') :: st.cache⟩)) <$>
            ProbOracleComp.query (spec := fun _ : N₁ => K') q.nonce.1
      else
        pure (none, ⟨false, st.seen, st.log, st.cache⟩) := rfl

private theorem eval_lazyIntCtxt_eq_kdf [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] [Fintype K'] [Nonempty K']
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (q₁ : ℕ) {seen : List N₁} {budget : ℕ}
    {prog : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))}
    (hbud : PrefixBudgeted encQueryPrefix forgeryPrefix seen budget prog)
    (st : KdfIntCtxtState C D N₁ N₂ K')
    (hinv : st.ok = true →
      (∀ p ∈ seen, p ∈ st.cache.map Prod.fst) ∧ st.cache.length + budget ≤ q₁) :
    let μ := (ProbOracleComp.runWith
      (lazyIntCtxtOracle E validMsg validN₁ validN₂ (PMF.uniformOfFintype K')) prog st).bind
      fun (out, st') => lazyIntCtxtWinSlot E validN₁ validN₂ (PMF.uniformOfFintype K') out st'
    μ.map Option.isSome =
      ((ProbOracleComp.runWith
        (fun q (s : KdfIntCtxtState C D N₁ N₂ K' × List (N₁ × K')) =>
          (ProbOracleComp.runWith (memoize fun _ : N₁ => PMF.uniformOfFintype K')
            (kdfIntCtxtHandler E validMsg validN₁ validN₂ q s.1) s.2).map
            fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂))
        prog (st, st.cache)).bind fun (out, s₁, c) =>
          (ProbOracleComp.runWith (memoize fun _ : N₁ => PMF.uniformOfFintype K')
            (kdfIntCtxtFinish E validN₁ validN₂ out s₁) c).map Prod.fst) ∧
    ∀ idx, some idx ∈ μ.support → idx < q₁ := by
  induction hbud generalizing st with
  | pureSeen ha =>
    rename_i a _ _
    dsimp only
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, lazyIntCtxtWinSlot, kdfIntCtxtFinish]
    cases a with
    | none => simp [ProbOracleComp.runWith_pure, PMF.pure_map]
    | some f =>
      by_cases hc : (st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log)) = true
      · have hok : st.ok = true := by simp only [Bool.and_eq_true] at hc; exact hc.1.1.1
        obtain ⟨hseen, hlen⟩ := hinv hok
        simp only [hc, ↓reduceIte, ← lookupSlot_snd_eq_lookup]
        cases hlook : lookupSlot st.cache f.nonce.1 with
        | none => exact absurd hlook (lookupSlot_ne_none_of_mem_fst (hseen f.nonce.1 (ha _ rfl)))
        | some val =>
          rcases val with ⟨idx, k'⟩
          have hidx : idx < q₁ := by have := lookupSlot_lt hlook; omega
          cases hdec : E.decrypt k' f.ct f.ad f.nonce.2 <;>
            simp [hdec, ProbOracleComp.runWith_pure, PMF.pure_map, hidx]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
        simp
  | pureFresh =>
    rename_i a _ _
    dsimp only
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, lazyIntCtxtWinSlot, kdfIntCtxtFinish]
    cases a with
    | none => simp [ProbOracleComp.runWith_pure, PMF.pure_map]
    | some f =>
      by_cases hc : (st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log)) = true
      · have hok : st.ok = true := by simp only [Bool.and_eq_true] at hc; exact hc.1.1.1
        obtain ⟨_, hlen⟩ := hinv hok
        simp only [hc, ↓reduceIte, ← lookupSlot_snd_eq_lookup]
        cases hlook : lookupSlot st.cache f.nonce.1 with
        | some val =>
          rcases val with ⟨idx, k'⟩
          have hidx : idx < q₁ := by have := lookupSlot_lt hlook; omega
          cases hdec : E.decrypt k' f.ct f.ad f.nonce.2 <;>
            simp [hdec, ProbOracleComp.runWith_pure, PMF.pure_map, hidx]
        | none =>
          have hlookM : st.cache.lookup f.nonce.1 = none := by
            rw [← lookupSlot_snd_eq_lookup, hlook]; rfl
          simp only [Option.map_none, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
            memoize_of_none _ _ _ hlookM, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
            PMF.map_bind, PMF.pure_map, PMF.map_comp, Function.comp_def]
          refine ⟨by rw [PMF.map]; exact congrArg (PMF.bind _) (funext fun k' => by
              cases hdec : E.decrypt k' f.ct f.ad f.nonce.2 <;> simp [hdec]), fun idx hmem => ?_⟩
          obtain ⟨k', -, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
          by_cases hd : (E.decrypt k' f.ct f.ad f.nonce.2).isSome = true
          · simp only [hd, ↓reduceIte, Option.some.injEq] at heq; omega
          · simp only [hd, Bool.false_eq_true, ↓reduceIte] at heq; cases heq
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
        simp
  | sample _ ih =>
    dsimp only
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind,
      PMF.bind_bind, PMF.map_bind, PMF.bind_bind]
    refine ⟨congrArg (PMF.bind _) (funext fun r => (ih r st hinv).1), fun idx hmem => ?_⟩
    obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    exact (ih r st hinv).2 idx hr
  | querySeen hmem _ ih =>
    rename_i q _ _ _ _
    dsimp only
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, PMF.bind_bind, PMF.map_bind, PMF.bind_bind,
      lazyIntCtxtOracle_apply, kdfIntCtxtHandler_apply]
    dsimp only
    by_cases hc : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
        decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true
    · have hok : st.ok = true := by simp only [Bool.and_eq_true] at hc; exact hc.1.1.1.1
      obtain ⟨hseen, hlen⟩ := hinv hok
      simp only [hc, ↓reduceIte, ← lookupSlot_snd_eq_lookup]
      cases hlook : lookupSlot st.cache q.nonce.1 with
      | none => exact absurd hlook (lookupSlot_ne_none_of_mem_fst (hseen q.nonce.1 hmem))
      | some _ =>
        simp only [Option.map_some, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
        exact ih _ _ fun _ => ⟨hseen, hlen⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
        PMF.pure_bind]
      exact ih _ _ fun h => Bool.noConfusion h
  | queryFresh _ ih =>
    rename_i q _ _ _ _
    dsimp only
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, PMF.bind_bind, PMF.map_bind, PMF.bind_bind,
      lazyIntCtxtOracle_apply, kdfIntCtxtHandler_apply]
    dsimp only
    by_cases hc : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
        decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true
    · have hok : st.ok = true := by simp only [Bool.and_eq_true] at hc; exact hc.1.1.1.1
      obtain ⟨hseen, hlen⟩ := hinv hok
      simp only [hc, ↓reduceIte, ← lookupSlot_snd_eq_lookup]
      cases hlook : lookupSlot st.cache q.nonce.1 with
      | some _ =>
        simp only [Option.map_some, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
        refine ih _ _ fun _ => ⟨fun p hp => ?_, by dsimp only; omega⟩
        rcases List.mem_cons.mp hp with rfl | htail
        · exact mem_fst_of_lookupSlot_eq_some hlook
        · exact hseen p htail
      | none =>
        have hlookM : st.cache.lookup q.nonce.1 = none := by
          rw [← lookupSlot_snd_eq_lookup, hlook]; rfl
        simp only [Option.map_none, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          memoize_of_none _ _ _ hlookM, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind,
          Prod.map_apply, id_eq, Function.comp_def]
        have hstep (k' : K') := ih (some (E.encrypt k' q.msg q.ad q.nonce.2))
          ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
            ⟨E.encrypt k' q.msg q.ad q.nonce.2, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log,
            (q.nonce.1, k') :: st.cache⟩
          fun _ => ⟨fun p hp => by
            rcases List.mem_cons.mp hp with rfl | htail
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hseen p htail), by simp; omega⟩
        refine ⟨congrArg (PMF.bind (PMF.uniformOfFintype K')) (funext fun k' => by
            rw [← PMF.map_bind]; exact (hstep k').1), fun idx hmem => ?_⟩
        obtain ⟨k', -, hk'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
        exact (hstep k').2 idx hk'
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
        PMF.pure_bind]
      exact ih _ _ fun h => Bool.noConfusion h

private theorem eval_lazyIntCtxt_eq_ideal [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂] [Fintype N₁] [Fintype K'] [Nonempty K']
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))}
    (hA : PrefixBudgeted encQueryPrefix forgeryPrefix [] q₁ A) :
    let μ := (ProbOracleComp.runWith
      (lazyIntCtxtOracle E validMsg validN₁ validN₂ (PMF.uniformOfFintype K'))
      A ⟨true, [], [], []⟩).bind
      fun (out, st) => lazyIntCtxtWinSlot E validN₁ validN₂ (PMF.uniformOfFintype K') out st
    μ.map Option.isSome =
      ProbComp.eval (PRF.idealExperiment (kdfIntCtxtReduction E validMsg validN₁ validN₂ A)) ∧
    ∀ idx, some idx ∈ μ.support → idx < q₁ := by
  obtain ⟨heq, hsupp⟩ := eval_lazyIntCtxt_eq_kdf E validMsg validN₁ validN₂ q₁ hA
    ⟨true, [], [], []⟩ (by simp)
  refine ⟨heq.trans ?_, hsupp⟩
  rw [PRF.eval_idealExperiment_eq_runWith_memoize]
  simp only [kdfIntCtxtReduction, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret,
    PMF.map_bind, PMF.bind_map]
  rfl

private theorem succProbability_isSome_eq_sum (μ : PMF (Option ℕ)) (q₁ : ℕ)
    (hsupp : ∀ idx, some idx ∈ μ.support → idx < q₁) :
    Game.succProbability (μ.map Option.isSome) =
      ∑ j ∈ Finset.range q₁, Game.succProbability (μ.map fun opt => decide (opt = some j)) := by
  have henn : (μ.map Option.isSome) true =
      ∑ j ∈ Finset.range q₁, (μ.map fun opt => decide (opt = some j)) true := by
    have hpt (j : ℕ) : (μ.map fun opt => decide (opt = some j)) true = μ (some j) := by
      simp [PMF.map_apply]
    simp_rw [hpt]
    rw [PMF.map_apply, tsum_option_eq]
    simp only [Option.isSome_none, ↓reduceIte, Option.isSome_some]
    rw [tsum_eq_sum fun idx hnot => by
      by_contra hnz
      exact hnot (Finset.mem_range.mpr (hsupp idx ((PMF.mem_support_iff μ (some idx)).mpr hnz)))]
    simp
  apply NNReal.eq
  simp only [Game.coe_succProbability, NNReal.coe_sum, henn,
    ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]

/-- **Multi-prefix INT-CTXT security reduction for `extendNonceCipher`**: for any adaptive adversary
`A` touching at most `q₁` distinct prefixes `n₁` across its encryption queries and candidate
forgery, the INT-CTXT forgery probability of `extendNonceCipher kdf E` is at most the `q₁`-query
PRF advantage of `kdf` (`kdfIntCtxtReduction`) plus the sum over the `q₁` discovery slots of the
single-user INT-CTXT forgery probabilities of `E` (`slotIntCtxtReduction`). -/
theorem intCtxtAdvantage_extendNonceCipher_le [Fintype K] [Nonempty K] [Fintype N₁]
    [DecidableEq N₁] [Fintype K'] [Nonempty K'] [DecidableEq C] [DecidableEq D] [DecidableEq N₂]
    (kdf : K → N₁ → K') (E : NonceCipher K' M D C N₂)
    (validMsg : M → Bool) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool)
    {sampleKey' : ProbComp K'} (hSample : ProbComp.eval sampleKey' = PMF.uniformOfFintype K')
    {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))}
    (hA : PrefixBudgeted encQueryPrefix forgeryPrefix [] q₁ A) :
    (extendNonceCipher kdf E).intCtxtAdvantage (ProbComp.uniform K) validMsg
        (validNoncePair validN₁ validN₂) A ≤
      PRF.advantage kdf (kdfIntCtxtReduction E validMsg validN₁ validN₂ A) +
        ∑ j ∈ Finset.range q₁,
          E.intCtxtAdvantage sampleKey' validMsg validN₂
            (slotIntCtxtReduction E validMsg validN₁ validN₂ sampleKey' j A) := by
  have hreal :
      ProbComp.eval ((extendNonceCipher kdf E).intCtxtExperiment (ProbComp.uniform K) validMsg
        (validNoncePair validN₁ validN₂) A) =
      ProbComp.eval
        (PRF.realExperiment kdf (kdfIntCtxtReduction E validMsg validN₁ validN₂ A)) := by
    rw [NonceCipher.eval_intCtxtExperiment, PRF.eval_realExperiment, ProbComp.eval_uniform]
    exact congrArg (PMF.bind _) (funext fun k =>
      (eval_run_kdfIntCtxtReduction E validMsg validN₁ validN₂ (kdf k) A).symm)
  obtain ⟨hideal, hsupp⟩ := eval_lazyIntCtxt_eq_ideal E validMsg validN₁ validN₂ hA
  have hslot (j : ℕ) :
      E.intCtxtAdvantage sampleKey' validMsg validN₂
        (slotIntCtxtReduction E validMsg validN₁ validN₂ sampleKey' j A) =
      Game.succProbability
        (((ProbOracleComp.runWith
          (lazyIntCtxtOracle E validMsg validN₁ validN₂ (PMF.uniformOfFintype K'))
          A ⟨true, [], [], []⟩).bind
          fun (out, st) =>
            lazyIntCtxtWinSlot E validN₁ validN₂ (PMF.uniformOfFintype K') out st).map
          fun opt => decide (opt = some j)) := by
    simp only [NonceCipher.intCtxtAdvantage, eval_intCtxtExperiment_slotIntCtxtReduction, hSample]
  have hpart :
      Game.succProbability
          (ProbComp.eval (PRF.idealExperiment (kdfIntCtxtReduction E validMsg validN₁ validN₂ A))) =
        ∑ j ∈ Finset.range q₁,
          E.intCtxtAdvantage sampleKey' validMsg validN₂
            (slotIntCtxtReduction E validMsg validN₁ validN₂ sampleKey' j A) := by
    simp_rw [hslot, ← hideal]
    exact succProbability_isSome_eq_sum _ q₁ hsupp
  rw [NonceCipher.intCtxtAdvantage, hreal, ← hpart]
  have htri := Game.advantage_triangle
    (ProbComp.eval (PRF.realExperiment kdf (kdfIntCtxtReduction E validMsg validN₁ validN₂ A)))
    (ProbComp.eval (PRF.idealExperiment (kdfIntCtxtReduction E validMsg validN₁ validN₂ A)))
    (PMF.pure false)
  simpa only [Game.advantage_pure_false, PRF.advantage] using htri

/-- Uniform-bound corollary of `intCtxtAdvantage_extendNonceCipher_le`: if `kdf` has `q₁`-query PRF
advantage at most `εPRF` and `E` has `Q`-query single-user INT-CTXT forgery probability at most
`εINT`, then any `Q`-query adversary touching at most `q₁` distinct prefixes across encryption
queries and its forgery has forgery probability at most `εPRF + q₁ * εINT`. -/
theorem intCtxtAdvantage_extendNonceCipher_le_of_bounds [Fintype K] [Nonempty K] [Fintype N₁]
    [DecidableEq N₁] [Fintype K'] [Nonempty K'] [DecidableEq C] [DecidableEq D] [DecidableEq N₂]
    (kdf : K → N₁ → K') (E : NonceCipher K' M D C N₂)
    (validMsg : M → Bool) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool)
    {sampleKey' : ProbComp K'} (hSample : ProbComp.eval sampleKey' = PMF.uniformOfFintype K')
    {Q q₁ : ℕ} {εPRF εINT : ℝ≥0}
    (hPRF : ∀ D : PRF.Adversary N₁ K', D.IsQueryBounded q₁ → PRF.advantage kdf D ≤ εPRF)
    (hINT : ∀ B : ProbOracleComp (fun _ : NonceCipher.EncQuery M D N₂ => Option C)
      (Option (NonceCipher.Forgery C D N₂)),
      B.IsQueryBounded Q → E.intCtxtAdvantage sampleKey' validMsg validN₂ B ≤ εINT)
    {A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (N₁ × N₂) => Option C)
      (Option (NonceCipher.Forgery C D (N₁ × N₂)))}
    (hQ : A.IsQueryBounded Q)
    (hA : PrefixBudgeted encQueryPrefix forgeryPrefix [] q₁ A) :
    (extendNonceCipher kdf E).intCtxtAdvantage (ProbComp.uniform K) validMsg
        (validNoncePair validN₁ validN₂) A ≤
      εPRF + q₁ * εINT := by
  refine (intCtxtAdvantage_extendNonceCipher_le kdf E validMsg validN₁ validN₂ hSample hA).trans ?_
  have hprf := hPRF _ (isQueryBounded_kdfIntCtxtReduction E validMsg validN₁ validN₂ hA)
  have hsum : (∑ j ∈ Finset.range q₁, E.intCtxtAdvantage sampleKey' validMsg validN₂
      (slotIntCtxtReduction E validMsg validN₁ validN₂ sampleKey' j A)) ≤ q₁ * εINT := by
    calc _ ≤ ∑ _j ∈ Finset.range q₁, εINT :=
          Finset.sum_le_sum fun j _ =>
            hINT _ (isQueryBounded_slotIntCtxtReduction E validMsg validN₁ validN₂ sampleKey' j hQ)
      _ = q₁ * εINT := by simp
  exact add_le_add hprf hsum

end IntCtxt

/-! ### 6. Fixed-parameter strict oracle-PPT efficiency certificates -/

section Efficiency

open scoped NonceCipher

/-- A typed single-channel word codec paired with polynomial-time query/reply coders and a reply
length cap, used to certify typed oracle reductions with `IsOraclePPTOn`. -/
structure PolyCodec (Q R : Type) (encQ : Q ↪ List Bool) (encR : R ↪ List Bool) where
  /-- Underlying `OracleCodec` between typed queries `Q → R` and single-channel word requests. -/
  codec : OracleCodec Unit Q (fun _ => R)
  /-- Polynomial-time query decoder. -/
  hDecodeQuery : ComputableInPolyTime codec.decodeQuery (encProd (encFinEnum Unit) encBits)
    (encSilentOption encQ)
  /-- Polynomial-time query encoder. -/
  hEncodeQuery : ComputableInPolyTime codec.encodeQuery encQ (encProd (encFinEnum Unit) encBits)
  /-- Polynomial-time reply encoder. -/
  hEncodeReply : ComputableInPolyTime (fun p : Q × R => codec.encodeReply p.1 p.2)
    (encProd encQ encR) encBits
  /-- Per-query word-reply truncation cap. -/
  replyCap : Q → ℕ
  /-- Total reply decoder from capped word replies. -/
  decodeReply : Q → List Bool → R
  /-- Polynomial-time reply-cap schedule. -/
  hReplyCap : ComputableInPolyTime replyCap encQ encUnary
  /-- Polynomial-time reply decoder. -/
  hDecodeReply : ComputableInPolyTime (fun p : Q × List Bool => decodeReply p.1 p.2)
    (encProd encQ encBits) encR
  /-- Inhabited fallback query for dead `Option.getD` branches. -/
  defaultQuery : Q

private theorem polyCodec_query_len_le {Q R : Type} {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    (pc : PolyCodec Q R encQ encR) :
    ∃ c d : ℕ, ∀ q : Q, (encQ q).length ≤ c * ((pc.codec.encodeQuery q).2.length + 1) ^ d := by
  obtain ⟨c, d, hlen⟩ := pc.hDecodeQuery.polyBounded_length.exists_le
  refine ⟨c * 2 ^ d, d, fun q => ?_⟩
  have h := hlen (pc.codec.encodeQuery q)
  rw [pc.codec.decodeQuery_encodeQuery] at h
  have hunit : (encFinEnum Unit (pc.codec.encodeQuery q).1).length = 0 := by
    cases (pc.codec.encodeQuery q).1; rfl
  have h2 : (encSilentOption encQ (some q)).length = (encQ q).length + 1 := by enc_len
  have h3 : (encProd (encFinEnum Unit) encBits (pc.codec.encodeQuery q)).length =
      (pc.codec.encodeQuery q).2.length + 1 := by
    rw [length_encProd, hunit, encBits_apply]
    omega
  rw [h2, h3] at h
  have h1 : (encQ q).length ≤ c * ((pc.codec.encodeQuery q).2.length + 2) ^ d := by
    have heq : (pc.codec.encodeQuery q).2.length + 1 + 1 = (pc.codec.encodeQuery q).2.length + 2 :=
      Nat.add_assoc _ 1 1
    rw [heq] at h
    omega
  calc (encQ q).length ≤ c * ((pc.codec.encodeQuery q).2.length + 2) ^ d := h1
    _ ≤ c * (2 * ((pc.codec.encodeQuery q).2.length + 1)) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
    _ = c * 2 ^ d * ((pc.codec.encodeQuery q).2.length + 1) ^ d := by
        rw [Nat.mul_pow, mul_assoc]

private theorem polyCodec_reply_len_le {Q R : Type} {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    (pc : PolyCodec Q R encQ encR) :
    ∃ c d : ℕ, ∀ (q : Q) (w : List Bool),
      (encR (pc.decodeReply q (List.take (pc.replyCap q) w))).length ≤
        c * ((encQ q).length + 1) ^ d := by
  obtain ⟨cr, dr, hcap⟩ := pc.hReplyCap.polyBounded_length.exists_le
  obtain ⟨cd, dd, hdec⟩ := pc.hDecodeReply.polyBounded_length.exists_le
  refine ⟨cd * (2 + cr + 2) ^ dd, (dr + 1) * dd, fun q w => ?_⟩
  have hw : (List.take (pc.replyCap q) w).length ≤ cr * ((encQ q).length + 1) ^ dr := by
    have h := hcap q
    simp only [encUnary_apply, List.length_replicate] at h
    exact (List.length_take_le _ _).trans h
  have h := hdec (q, List.take (pc.replyCap q) w)
  have hbase : (encProd encQ encBits (q, List.take (pc.replyCap q) w)).length + 1 ≤
      (2 + cr + 2) * ((encQ q).length + 1) ^ (dr + 1) := by
    have hp : (encProd encQ encBits (q, List.take (pc.replyCap q) w)).length =
        2 * (encQ q).length + (List.take (pc.replyCap q) w).length + 1 := by enc_len
    have hpow1 : (encQ q).length + 1 ≤ ((encQ q).length + 1) ^ (dr + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero dr) _
    have hpow2 : ((encQ q).length + 1) ^ dr ≤ ((encQ q).length + 1) ^ (dr + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ dr)
    have h1 : 2 * (encQ q).length + 2 ≤ 2 * ((encQ q).length + 1) ^ (dr + 1) := by
      have := Nat.mul_le_mul_left 2 hpow1; omega
    have h2 : cr * ((encQ q).length + 1) ^ dr ≤ cr * ((encQ q).length + 1) ^ (dr + 1) :=
      Nat.mul_le_mul_left cr hpow2
    have h3 : (2 + cr) * ((encQ q).length + 1) ^ (dr + 1) ≤
        (2 + cr + 2) * ((encQ q).length + 1) ^ (dr + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [hp]
    calc 2 * (encQ q).length + (List.take (pc.replyCap q) w).length + 1 + 1
        ≤ (2 * (encQ q).length + 2) + cr * ((encQ q).length + 1) ^ dr := by omega
      _ ≤ 2 * ((encQ q).length + 1) ^ (dr + 1) + cr * ((encQ q).length + 1) ^ (dr + 1) :=
          Nat.add_le_add h1 h2
      _ = (2 + cr) * ((encQ q).length + 1) ^ (dr + 1) := (Nat.add_mul _ _ _).symm
      _ ≤ _ := h3
  calc (encR (pc.decodeReply q (List.take (pc.replyCap q) w))).length
      ≤ cd * ((encProd encQ encBits (q, List.take (pc.replyCap q) w)).length + 1) ^ dd := h
    _ ≤ cd * ((2 + cr + 2) * ((encQ q).length + 1) ^ (dr + 1)) ^ dd :=
        Nat.mul_le_mul_left cd (Nat.pow_le_pow_left hbase dd)
    _ = cd * (2 + cr + 2) ^ dd * ((encQ q).length + 1) ^ ((dr + 1) * dd) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, mul_assoc]

private theorem computableInPolyTime_lookup {N₁ V : Type} [DecidableEq N₁]
    {encN₁ : N₁ ↪ List Bool} {encV : V ↪ List Bool} :
    ComputableInPolyTime (fun p : List (N₁ × V) × N₁ => p.1.lookup p.2)
      (encProd (encList (encProd encN₁ encV)) encN₁) (encSilentOption encV) := by
  have heq : (fun p : List (N₁ × V) × N₁ => p.1.lookup p.2) =
      fun p => (p.1.find? fun e => p.2 == e.1).map Prod.snd :=
    funext fun ⟨l, n₁⟩ => lookup_eq_find? l n₁
  rw [heq]
  realize_ppt

private theorem computableInPolyTime_lookupSlot {N₁ V : Type} [DecidableEq N₁]
    {encN₁ : N₁ ↪ List Bool} {encV : V ↪ List Bool} :
    ComputableInPolyTime (fun p : List (N₁ × V) × N₁ => lookupSlot p.1 p.2)
      (encProd (encList (encProd encN₁ encV)) encN₁) (encSilentOption (encProd encUnary encV)) := by
  have heq : (fun p : List (N₁ × V) × N₁ => lookupSlot p.1 p.2) =
      fun p => ((p.1.zip (List.range p.1.length).reverse).find? fun e => p.2 == e.1.1).map
        fun e => (e.2, e.1.2) :=
    funext fun ⟨l, n₁⟩ => lookupSlot_eq_find? l n₁
  rw [heq]
  realize_ppt

private theorem run_functionOracle_bounded_growth
    {Q R α State : Type} {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    {encOut : α ↪ List Bool} {encSt : State ↪ List Bool}
    (pcIn : PolyCodec Q R encQ encR)
    {AWord : FunctionOracleComp Unit α}
    (hA : IsOraclePPTOn encUnit encOut fun _ => AWord)
    {typed : Q → StateT State (FunctionOracleComp Unit) R}
    (htyped : IsOraclePPTOn (encProd encUnit (encProd encQ encSt)) (encProd encR encSt)
      fun p => typed p.2.1 p.2.2)
    (init : State) (inv : State → Prop) (hinit : inv init)
    {growth : List Bool → ℕ}
    (hgrowth : PolyBounded (fun p : Unit × List Bool => (encProd encUnit encBits p).length)
      fun p => growth p.2)
    (hpreserve : ∀ q st, inv st → ∀ res ∈ OracleComp.support (typed q st),
      inv res.2 ∧ (encSt res.2).length ≤ (encSt st).length + growth (pcIn.codec.encodeQuery q).2) :
    IsOraclePPTOn encUnit (encProd encOut encSt) fun _ =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (pcIn.codec.functionOracle typed)) AWord).run init := by
  have hhandler := IsOraclePPTOn.functionOracle_state (Caller := Unit)
    (input := encUnit) (opEncoding := encFinEnum Unit) (typed := fun _ => typed)
    pcIn.codec pcIn.defaultQuery pcIn.hDecodeQuery pcIn.hEncodeReply htyped
  refine hA.run_interpret_preprocess_open_of_bounded_growth
    (input := encUnit) (prepare := fun _ => ()) (initial := fun _ => init)
    (growth := fun _ w => growth w) (.const ()) hhandler (.const init)
    (fun _ => inv) (fun _ => hinit) hgrowth ?_
  intro _ req st hinv res hres
  unfold OracleCodec.functionOracle at hres
  cases hd : pcIn.codec.decodeQuery req with
  | none =>
    simp only [hd] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    exact ⟨hinv, Nat.le_add_right _ _⟩
  | some q =>
    simp only [hd] at hres
    change res ∈ OracleComp.support ((pcIn.codec.encodeReply q <$> typed q).run st) at hres
    rw [StateT.run_map] at hres
    obtain ⟨raw, hraw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    have hreq := (pcIn.codec.decodeQuery_eq_some_iff req q).mp hd
    rw [← hreq]
    exact hpreserve q st hinv raw hraw

variable {K' M D C N₁ N₂ : Type}

/-- **Fixed-parameter strict oracle-PPT certificate for `kdfCPAReduction`**: given polynomial-time
encryption/validity checks and word codecs for the extended-nonce CPA oracle (`pcIn`) and PRF
oracle (`pcOut`), translating `kdfCPAReduction` to word queries via `pcOut.codec.toWord` preserves
`IsOraclePPTOn`. -/
theorem isOraclePPTOn_kdfCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcIn : PolyCodec (MessagePair M × D × (N₁ × N₂)) (Option C)
      (encExtCPAQuery encM encD encN₁ encN₂) (encSilentOption encC))
    (pcOut : PolyCodec N₁ K' encN₁ encK')
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (AWord : FunctionOracleComp Unit Bool) (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (kdfCPAReduction E valid validN₁ validN₂ b (pcIn.codec.adapt AWord)) := by
  let typed (q : MessagePair M × D × (N₁ × N₂)) (st : KdfCPAState N₁ N₂ K') :
      FunctionOracleComp Unit (Option C × KdfCPAState N₁ N₂ K') :=
    pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (kdfCPAHandler E valid validN₁ validN₂ b q st)
  have hLookup := computableInPolyTime_lookup (encN₁ := encN₁) (encV := encK')
  have hQueryWord : IsOraclePPTOn encN₁ encK'
      (fun n₁ => pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply n₁) :=
    IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap pcOut.hDecodeReply
  let encIn := encProd encUnit
    (encProd (encExtCPAQuery encM encD encN₁ encN₂)
      (encKdfCPAState encN₁ encN₂ encK'))
  let encOut := encProd (encSilentOption encC) (encKdfCPAState encN₁ encN₂ encK')
  have hGuard : ComputableInPolyTime
      (fun p : Unit × (MessagePair M × D × (N₁ × N₂)) × KdfCPAState N₁ N₂ K' =>
        p.2.2.ok && valid p.2.1.1.msg₀ p.2.1.1.msg₁ && validN₁ p.2.1.2.2.1 &&
          validN₂ p.2.1.2.2.2 && decide ((p.2.1.2.2.1, p.2.1.2.2.2) ∉ p.2.2.seen))
      encIn encBool := by
    realize_ppt
  have hLook : ComputableInPolyTime
      (fun p : Unit × (MessagePair M × D × (N₁ × N₂)) × KdfCPAState N₁ N₂ K' =>
        p.2.2.cache.lookup p.2.1.2.2.1) encIn (encSilentOption encK') :=
    hLookup.comp
      (g := fun p : Unit × (MessagePair M × D × (N₁ × N₂)) × KdfCPAState N₁ N₂ K' =>
        (p.2.2.cache, p.2.1.2.2.1))
      (by realize_ppt)
  have hTyped : IsOraclePPTOn encIn encOut fun p => typed p.2.1 p.2.2 := by
    have hNone : IsOraclePPTOn encIn encOut fun p =>
        (fun k' => (some (E.encrypt k' (if b then p.2.1.1.msg₁ else p.2.1.1.msg₀)
          p.2.1.2.1 p.2.1.2.2.2),
          ⟨true, (p.2.1.2.2.1, p.2.1.2.2.2) :: p.2.2.seen, (p.2.1.2.2.1, k') :: p.2.2.cache⟩)) <$>
          pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply p.2.1.2.2.1 :=
      (hQueryWord.preprocess (by realize_ppt)).map_with (by realize_ppt)
    have hSome : IsOraclePPTOn (Operation := Unit) (encProd encIn encK') encOut fun q =>
        pure (some (E.encrypt q.2 (if b then q.1.2.1.1.msg₁ else q.1.2.1.1.msg₀)
          q.1.2.1.2.1 q.1.2.1.2.2.2),
          ⟨true, (q.1.2.1.2.2.1, q.1.2.1.2.2.2) :: q.1.2.2.seen, q.1.2.2.cache⟩) := by
      realize_ppt
    have hElse : IsOraclePPTOn (Operation := Unit) encIn encOut fun p =>
        pure (none, ⟨false, p.2.2.seen, p.2.2.cache⟩) := by
      realize_ppt
    refine (IsOraclePPTOn.cond hGuard
      (IsOraclePPTOn.optionElim hLook
        (onSome := fun p k' =>
          pure (some (E.encrypt k' (if b then p.2.1.1.msg₁ else p.2.1.1.msg₀)
            p.2.1.2.1 p.2.1.2.2.2),
            ⟨true, (p.2.1.2.2.1, p.2.1.2.2.2) :: p.2.2.seen, p.2.2.cache⟩))
        hNone hSome) hElse).of_eq ?_
    rintro ⟨_, ⟨pair, d, n₁, n₂⟩, st⟩
    dsimp only [typed, kdfCPAHandler, MessagePair.select]
    by_cases hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
        decide ((n₁, n₂) ∉ st.seen)) = true
    · simp only [hcond, ↓reduceIte]
      cases st.cache.lookup n₁ <;>
        simp [Option.elim, Bool.cond_eq_ite, OracleCodec.toWord_pure, OracleCodec.toWord_map,
          OracleCodec.toWord_query]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]
  obtain ⟨cq, dq, hqLen⟩ := polyCodec_query_len_le pcIn
  obtain ⟨ck, dk, hkLen⟩ := polyCodec_reply_len_le pcOut
  let growth (w : List Bool) : ℕ :=
    16 * (cq * (w.length + 1) ^ dq) + 8 * (ck * (cq * (w.length + 1) ^ dq + 1) ^ dk) + 64
  have hRun := run_functionOracle_bounded_growth pcIn hA hTyped ⟨true, [], []⟩ (fun _ => True)
    trivial (growth := growth) (by dsimp only [growth]; growth_poly) fun q st _ res hres => by
      refine ⟨trivial, ?_⟩
      rcases q with ⟨pair, d, n₁, n₂⟩
      have hQ := hqLen (pair, d, (n₁, n₂))
      have hN₁ : (encN₁ n₁).length ≤
          cq * ((pcIn.codec.encodeQuery (pair, d, (n₁, n₂))).2.length + 1) ^ dq := by
        enc_len at hQ ⊢
      have hN₂ : (encN₂ n₂).length ≤
          cq * ((pcIn.codec.encodeQuery (pair, d, (n₁, n₂))).2.length + 1) ^ dq := by
        enc_len at hQ ⊢
      dsimp only [typed, kdfCPAHandler] at hres
      split_ifs at hres
      · cases hlook : st.cache.lookup n₁ with
        | some k' =>
          simp only [hlook, OracleCodec.toWord_pure] at hres
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
          enc_len [encKdfCPAState_apply, encSeenNoncePairs, growth]
        | none =>
          simp only [hlook, OracleCodec.toWord_map, OracleCodec.toWord_query,
            OracleCodec.queryWord, Functor.map_map] at hres
          obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
          have hk : (encK' (pcOut.decodeReply n₁ (List.take (pcOut.replyCap n₁) w))).length ≤
              ck * (cq * ((pcIn.codec.encodeQuery (pair, d, (n₁, n₂))).2.length + 1) ^ dq +
                1) ^ dk :=
            (hkLen n₁ w).trans (Nat.mul_le_mul_left ck (Nat.pow_le_pow_left (by omega) dk))
          enc_len [encKdfCPAState_apply, encSeenNoncePairs, growth]
      · simp only [OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        enc_len [encKdfCPAState_apply, encSeenNoncePairs, growth]
  refine (hRun.map (f := fun p => p.2.ok && p.1) (by realize_ppt)).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [kdfCPAReduction, OracleCodec.toWord, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, simulate_run_interpret, OracleCodec.interpret_adapt,
    map_eq_bind_pure_comp, Function.comp_def]
  simp_rw [simulate_functionOracle]
  rfl

/-- Fixed-parameter strict oracle-PPT certificate for the stateful CPA hybrid handler
`hybridCPAHandler`. -/
theorem isOraclePPTOn_hybridCPAHandler [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcOut : PolyCodec (MessagePair M × D × N₂) (Option C)
      (encProd (encMessagePair encM) (encProd encD encN₂)) (encSilentOption encC))
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (hSample : IsPPTOn encUnit encK' fun _ => sampleKey') :
    IsOraclePPTOn
      (encProd encUnit
        (encProd (encExtCPAQuery encM encD encN₁ encN₂)
          (encHybridCPAState encN₁ encN₂ encK')))
      (encProd (encSilentOption encC) (encHybridCPAState encN₁ encN₂ encK'))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (hybridCPAHandler E valid validN₁ validN₂ sampleKey' j p.2.1 p.2.2) := by
  have hLookup := computableInPolyTime_lookupSlot (encN₁ := encN₁) (encV := encSilentOption encK')
  have hQueryWord : IsOraclePPTOn (encProd (encMessagePair encM) (encProd encD encN₂))
      (encSilentOption encC)
      (fun q => pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply q) :=
    IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap pcOut.hDecodeReply
  let encIn := encProd encUnit
    (encProd (encExtCPAQuery encM encD encN₁ encN₂)
      (encHybridCPAState encN₁ encN₂ encK'))
  let encOut := encProd (encSilentOption encC) (encHybridCPAState encN₁ encN₂ encK')
  have hGuard : ComputableInPolyTime
      (fun p : Unit × (MessagePair M × D × (N₁ × N₂)) × HybridCPAState N₁ N₂ K' =>
        p.2.2.ok && valid p.2.1.1.msg₀ p.2.1.1.msg₁ && validN₁ p.2.1.2.2.1 &&
          validN₂ p.2.1.2.2.2 && decide ((p.2.1.2.2.1, p.2.1.2.2.2) ∉ p.2.2.seen))
      encIn encBool := by
    realize_ppt
  have hLook : ComputableInPolyTime
      (fun p : Unit × (MessagePair M × D × (N₁ × N₂)) × HybridCPAState N₁ N₂ K' =>
        lookupSlot p.2.2.slots p.2.1.2.2.1)
      encIn (encSilentOption (encProd encUnary (encSilentOption encK'))) :=
    hLookup.comp
      (g := fun p : Unit × (MessagePair M × D × (N₁ × N₂)) × HybridCPAState N₁ N₂ K' =>
        (p.2.2.slots, p.2.1.2.2.1))
      (by realize_ppt)
  have hNewEq : IsOraclePPTOn encIn encOut fun p =>
      (fun reply => (reply, ⟨true, (p.2.1.2.2.1, p.2.1.2.2.2) :: p.2.2.seen,
        (p.2.1.2.2.1, none) :: p.2.2.slots⟩)) <$>
        pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply
          (p.2.1.1, p.2.1.2.1, p.2.1.2.2.2) :=
    (hQueryWord.preprocess (by realize_ppt)).map_with (by realize_ppt)
  have hNewNe : IsOraclePPTOn encIn encOut fun p =>
      (fun k' => (some (E.encrypt k'
        (if p.2.2.slots.length < j then p.2.1.1.msg₁ else p.2.1.1.msg₀)
        p.2.1.2.1 p.2.1.2.2.2),
        ⟨true, (p.2.1.2.2.1, p.2.1.2.2.2) :: p.2.2.seen,
          (p.2.1.2.2.1, some k') :: p.2.2.slots⟩)) <$>
        ProbOracleComp.sample sampleKey' :=
    ((hSample.isOraclePPTOn (Operation := Unit)).preprocess (.const ())).map_with (by realize_ppt)
  have hNone := IsOraclePPTOn.cond
    (by realize_ppt : ComputableInPolyTime (fun p => decide (p.2.2.slots.length = j))
      encIn encBool)
    hNewEq hNewNe
  have hSomeNone : IsOraclePPTOn (encProd encIn (encProd encUnary (encSilentOption encK')))
      encOut fun q =>
      (fun reply => (reply, ⟨true, (q.1.2.1.2.2.1, q.1.2.1.2.2.2) :: q.1.2.2.seen,
        q.1.2.2.slots⟩)) <$>
        pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply
          (q.1.2.1.1, q.1.2.1.2.1, q.1.2.1.2.2.2) :=
    (hQueryWord.preprocess (by realize_ppt)).map_with (by realize_ppt)
  have hSomeSome : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encIn (encProd encUnary (encSilentOption encK'))) encK') encOut fun r =>
      pure (some (E.encrypt r.2 (if r.1.2.1 < j then r.1.1.2.1.1.msg₁ else r.1.1.2.1.1.msg₀)
        r.1.1.2.1.2.1 r.1.1.2.1.2.2.2),
        ⟨true, (r.1.1.2.1.2.2.1, r.1.1.2.1.2.2.2) :: r.1.1.2.2.seen, r.1.1.2.2.slots⟩) := by
    realize_ppt
  have hSome := IsOraclePPTOn.optionElim
    (opt := fun q : (Unit × (MessagePair M × D × (N₁ × N₂)) × HybridCPAState N₁ N₂ K') ×
      (ℕ × Option K') => q.2.2) (by realize_ppt)
    (onSome := fun q k' =>
      pure (some (E.encrypt k' (if q.2.1 < j then q.1.2.1.1.msg₁ else q.1.2.1.1.msg₀)
        q.1.2.1.2.1 q.1.2.1.2.2.2),
        ⟨true, (q.1.2.1.2.2.1, q.1.2.1.2.2.2) :: q.1.2.2.seen, q.1.2.2.slots⟩))
    hSomeNone hSomeSome
  have hElse : IsOraclePPTOn (Operation := Unit) encIn encOut fun p =>
      pure (none, ⟨false, p.2.2.seen, p.2.2.slots⟩) := by
    realize_ppt
  refine (IsOraclePPTOn.cond hGuard
    (IsOraclePPTOn.optionElim hLook
      (onSome := fun p v =>
        v.2.elim
          ((fun reply => (reply, ⟨true, (p.2.1.2.2.1, p.2.1.2.2.2) :: p.2.2.seen,
            p.2.2.slots⟩)) <$>
            pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply
              (p.2.1.1, p.2.1.2.1, p.2.1.2.2.2))
          (fun k' =>
            pure (some (E.encrypt k' (if v.1 < j then p.2.1.1.msg₁ else p.2.1.1.msg₀)
              p.2.1.2.1 p.2.1.2.2.2),
              ⟨true, (p.2.1.2.2.1, p.2.1.2.2.2) :: p.2.2.seen, p.2.2.slots⟩)))
      hNone hSome) hElse).of_eq ?_
  rintro ⟨_, ⟨pair, d, n₁, n₂⟩, st⟩
  dsimp only [hybridCPAHandler, MessagePair.select]
  by_cases hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
      decide ((n₁, n₂) ∉ st.seen)) = true
  · simp only [hcond, ↓reduceIte]
    cases lookupSlot st.slots n₁ with
    | some val =>
      rcases val with ⟨idx, _ | k'⟩ <;>
        simp [Option.elim, Bool.cond_eq_ite, OracleCodec.toWord_pure, OracleCodec.toWord_map,
          OracleCodec.toWord_query]
    | none =>
      by_cases hj : st.slots.length = j
      · simp only [Option.elim, hj, ↓reduceIte, decide_true, OracleCodec.toWord_map,
          OracleCodec.toWord_query]
      · simp only [Option.elim, hj, ↓reduceIte, decide_false, Bool.false_eq_true,
          Bool.cond_eq_ite, decide_eq_true_eq, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
          OracleCodec.toWord_pure, map_eq_bind_pure_comp, Function.comp_def]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]

/-- **Fixed-parameter strict oracle-PPT certificate for `hybridCPAReduction`**: given
polynomial-time encryption/validity checks, an `IsPPTOn` subkey sampler `sampleKey'`, and word
codecs for the extended-nonce (`pcIn`) and single-user (`pcOut`) CPA oracles, `hybridCPAReduction`
preserves `IsOraclePPTOn`. -/
theorem isOraclePPTOn_hybridCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcIn : PolyCodec (MessagePair M × D × (N₁ × N₂)) (Option C)
      (encExtCPAQuery encM encD encN₁ encN₂) (encSilentOption encC))
    (pcOut : PolyCodec (MessagePair M × D × N₂) (Option C)
      (encProd (encMessagePair encM) (encProd encD encN₂)) (encSilentOption encC))
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (hSample : IsPPTOn encUnit encK' fun _ => sampleKey')
    (AWord : FunctionOracleComp Unit Bool) (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (hybridCPAReduction E valid validN₁ validN₂ sampleKey' j (pcIn.codec.adapt AWord)) := by
  let typed (q : MessagePair M × D × (N₁ × N₂)) (st : HybridCPAState N₁ N₂ K') :
      FunctionOracleComp Unit (Option C × HybridCPAState N₁ N₂ K') :=
    pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (hybridCPAHandler E valid validN₁ validN₂ sampleKey' j q st)
  have hTyped : IsOraclePPTOn
      (encProd encUnit
        (encProd (encExtCPAQuery encM encD encN₁ encN₂)
          (encHybridCPAState encN₁ encN₂ encK')))
      (encProd (encSilentOption encC) (encHybridCPAState encN₁ encN₂ encK'))
      fun p => typed p.2.1 p.2.2 :=
    isOraclePPTOn_hybridCPAHandler pcOut E valid validN₁ validN₂ sampleKey' j
      hEnc hValid hValidN₁ hValidN₂ hSample
  obtain ⟨cq, dq, hqLen⟩ := polyCodec_query_len_le pcIn
  obtain ⟨ck, dk, hSampLen⟩ := hSample.length_le
  let kMax : ℕ := ck * ((encUnit ()).length + 1) ^ dk
  let growth (w : List Bool) : ℕ := 16 * (cq * (w.length + 1) ^ dq) + 8 * kMax + 64
  have hRun := run_functionOracle_bounded_growth pcIn hA hTyped ⟨true, [], []⟩ (fun _ => True)
    trivial (growth := growth) (by dsimp only [growth]; growth_poly) fun q st _ res hres => by
      refine ⟨trivial, ?_⟩
      rcases q with ⟨pair, d, n₁, n₂⟩
      have hQ := hqLen (pair, d, (n₁, n₂))
      have hN₁ : (encN₁ n₁).length ≤
          cq * ((pcIn.codec.encodeQuery (pair, d, (n₁, n₂))).2.length + 1) ^ dq := by
        enc_len at hQ ⊢
      have hN₂ : (encN₂ n₂).length ≤
          cq * ((pcIn.codec.encodeQuery (pair, d, (n₁, n₂))).2.length + 1) ^ dq := by
        enc_len at hQ ⊢
      dsimp only [typed, hybridCPAHandler] at hres
      by_cases hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
          decide ((n₁, n₂) ∉ st.seen)) = true
      · simp only [hcond, ↓reduceIte] at hres
        cases hlook : lookupSlot st.slots n₁ with
        | some val =>
          rcases val with ⟨idx, _ | k'⟩
          · simp only [hlook, OracleCodec.toWord_map, OracleCodec.toWord_query,
              OracleCodec.queryWord, Functor.map_map] at hres
            obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
            enc_len [encHybridCPAState_apply, encSeenNoncePairs, growth]
          · simp only [hlook, OracleCodec.toWord_pure] at hres
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
            enc_len [encHybridCPAState_apply, encSeenNoncePairs, growth]
        | none =>
          simp only [hlook] at hres
          by_cases hj : st.slots.length = j
          · simp only [hj, ↓reduceIte, OracleCodec.toWord_map, OracleCodec.toWord_query,
              OracleCodec.queryWord, Functor.map_map] at hres
            obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
            enc_len [encHybridCPAState_apply, encSeenNoncePairs, growth]
          · simp only [hj, ↓reduceIte, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
              OracleCodec.toWord_pure] at hres
            obtain ⟨k', hk', heq⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure heq
            have hk : (encK' k').length ≤ kMax :=
              hSampLen () k' ((ProbOracleComp.support_sample sampleKey').subset hk')
            enc_len [encHybridCPAState_apply, encSeenNoncePairs, growth]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        enc_len [encHybridCPAState_apply, encSeenNoncePairs, growth]
  refine (hRun.map (f := fun p => p.2.ok && p.1) (by realize_ppt)).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [hybridCPAReduction, OracleCodec.toWord, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, simulate_run_interpret, OracleCodec.interpret_adapt,
    map_eq_bind_pure_comp, Function.comp_def]
  simp_rw [simulate_functionOracle]
  rfl

/-- Fixed-parameter strict oracle-PPT certificate for the stateful INT-CTXT PRF-reduction handler
`kdfIntCtxtHandler`. -/
theorem isOraclePPTOn_kdfIntCtxtHandler [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcOut : PolyCodec N₁ K' encN₁ encK')
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool) :
    IsOraclePPTOn
      (encProd encUnit
        (encProd (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂))
          (encKdfIntCtxtState encC encD encN₁ encN₂ encK')))
      (encProd (encSilentOption encC) (encKdfIntCtxtState encC encD encN₁ encN₂ encK'))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (kdfIntCtxtHandler E validMsg validN₁ validN₂ p.2.1 p.2.2) := by
  have hLookup := computableInPolyTime_lookup (encN₁ := encN₁) (encV := encK')
  have hQueryWord : IsOraclePPTOn encN₁ encK'
      (fun n₁ => pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply n₁) :=
    IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap pcOut.hDecodeReply
  let encIn := encProd encUnit
    (encProd (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂))
      (encKdfIntCtxtState encC encD encN₁ encN₂ encK'))
  let encOut := encProd (encSilentOption encC) (encKdfIntCtxtState encC encD encN₁ encN₂ encK')
  have hGuard : ComputableInPolyTime
      (fun p : Unit × NonceCipher.EncQuery M D (N₁ × N₂) × KdfIntCtxtState C D N₁ N₂ K' =>
        p.2.2.ok && validMsg p.2.1.msg && validN₁ p.2.1.nonce.1 && validN₂ p.2.1.nonce.2 &&
          decide ((p.2.1.nonce.1, p.2.1.nonce.2) ∉ p.2.2.seen))
      encIn encBool := by
    realize_ppt
  have hLook : ComputableInPolyTime
      (fun p : Unit × NonceCipher.EncQuery M D (N₁ × N₂) × KdfIntCtxtState C D N₁ N₂ K' =>
        p.2.2.cache.lookup p.2.1.nonce.1) encIn (encSilentOption encK') :=
    hLookup.comp
      (g := fun p : Unit × NonceCipher.EncQuery M D (N₁ × N₂) × KdfIntCtxtState C D N₁ N₂ K' =>
        (p.2.2.cache, p.2.1.nonce.1))
      (by realize_ppt)
  have hNone : IsOraclePPTOn encIn encOut fun p =>
      (fun k' =>
        let c := E.encrypt k' p.2.1.msg p.2.1.ad p.2.1.nonce.2
        (some c, ⟨true, (p.2.1.nonce.1, p.2.1.nonce.2) :: p.2.2.seen,
          ⟨c, p.2.1.ad, (p.2.1.nonce.1, p.2.1.nonce.2)⟩ :: p.2.2.log,
          (p.2.1.nonce.1, k') :: p.2.2.cache⟩)) <$>
        pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply p.2.1.nonce.1 :=
    (hQueryWord.preprocess (by realize_ppt)).map_with (by realize_ppt)
  have hSome : IsOraclePPTOn (Operation := Unit) (encProd encIn encK') encOut fun q =>
      let c := E.encrypt q.2 q.1.2.1.msg q.1.2.1.ad q.1.2.1.nonce.2
      pure (some c, ⟨true, (q.1.2.1.nonce.1, q.1.2.1.nonce.2) :: q.1.2.2.seen,
        ⟨c, q.1.2.1.ad, (q.1.2.1.nonce.1, q.1.2.1.nonce.2)⟩ :: q.1.2.2.log,
        q.1.2.2.cache⟩) := by
    realize_ppt
  have hElse : IsOraclePPTOn (Operation := Unit) encIn encOut fun p =>
      pure (none, ⟨false, p.2.2.seen, p.2.2.log, p.2.2.cache⟩) := by
    realize_ppt
  refine (IsOraclePPTOn.cond hGuard
    (IsOraclePPTOn.optionElim hLook
      (onSome := fun p k' =>
        let c := E.encrypt k' p.2.1.msg p.2.1.ad p.2.1.nonce.2
        pure (some c, ⟨true, (p.2.1.nonce.1, p.2.1.nonce.2) :: p.2.2.seen,
          ⟨c, p.2.1.ad, (p.2.1.nonce.1, p.2.1.nonce.2)⟩ :: p.2.2.log,
          p.2.2.cache⟩))
      hNone hSome) hElse).of_eq ?_
  rintro ⟨_, q, st⟩
  dsimp only [kdfIntCtxtHandler]
  by_cases hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
      decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true
  · simp only [hcond, ↓reduceIte]
    cases st.cache.lookup q.nonce.1 <;>
      simp [Option.elim, OracleCodec.toWord_pure, OracleCodec.toWord_map,
        OracleCodec.toWord_query]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]

/-- Fixed-parameter strict oracle-PPT certificate for the candidate-forgery verification step
`kdfIntCtxtFinish`. -/
theorem isOraclePPTOn_kdfIntCtxtFinish [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcOut : PolyCodec N₁ K' encN₁ encK')
    (E : NonceCipher K' M D C N₂) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool)
    (hDec : ComputableInPolyTime (fun p : K' × C × D × N₂ => E.decrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encC encD encN₂) (encSilentOption encM))
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool) :
    IsOraclePPTOn
      (encProd (encSilentOption (NonceCipher.encForgery encC encD (encProd encN₁ encN₂)))
        (encKdfIntCtxtState encC encD encN₁ encN₂ encK')) encBool
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (kdfIntCtxtFinish E validN₁ validN₂ p.1 p.2) := by
  have hLookup := computableInPolyTime_lookup (encN₁ := encN₁) (encV := encK')
  have hQueryWord : IsOraclePPTOn encN₁ encK'
      (fun n₁ => pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply n₁) :=
    IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap pcOut.hDecodeReply
  let encFP := encProd (encSilentOption (NonceCipher.encForgery encC encD (encProd encN₁ encN₂)))
    (encKdfIntCtxtState encC encD encN₁ encN₂ encK')
  let encFS := encProd encFP (NonceCipher.encForgery encC encD (encProd encN₁ encN₂))
  have hFGuard : ComputableInPolyTime
      (fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) × KdfIntCtxtState C D N₁ N₂ K') ×
        NonceCipher.Forgery C D (N₁ × N₂) =>
        q.1.2.ok && validN₁ q.2.nonce.1 && validN₂ q.2.nonce.2 && decide (q.2 ∉ q.1.2.log))
      encFS encBool := by
    realize_ppt
  have hFLook : ComputableInPolyTime
      (fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) × KdfIntCtxtState C D N₁ N₂ K') ×
        NonceCipher.Forgery C D (N₁ × N₂) => q.1.2.cache.lookup q.2.nonce.1)
      encFS (encSilentOption encK') :=
    hLookup.comp
      (g := fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) ×
        KdfIntCtxtState C D N₁ N₂ K') × NonceCipher.Forgery C D (N₁ × N₂) =>
        (q.1.2.cache, q.2.nonce.1))
      (by realize_ppt)
  have hFNone : IsOraclePPTOn encFS encBool fun q =>
      (fun k' => (E.decrypt k' q.2.ct q.2.ad q.2.nonce.2).isSome) <$>
        pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply q.2.nonce.1 :=
    (hQueryWord.preprocess (by realize_ppt)).map_with (by realize_ppt)
  have hFSome : IsOraclePPTOn (Operation := Unit) (encProd encFS encK') encBool fun r =>
      pure (E.decrypt r.2 r.1.2.ct r.1.2.ad r.1.2.nonce.2).isSome := by
    realize_ppt
  have hFElse : IsOraclePPTOn (Operation := Unit) encFS encBool fun _ => pure false := by
    realize_ppt
  have hSomeBranch := IsOraclePPTOn.cond hFGuard
    (IsOraclePPTOn.optionElim hFLook
      (onSome := fun q k' => pure (E.decrypt k' q.2.ct q.2.ad q.2.nonce.2).isSome)
      hFNone hFSome) hFElse
  refine (IsOraclePPTOn.optionElim (opt := fun p => p.1) (by realize_ppt)
    (onSome := fun p f =>
      if (p.2.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ p.2.log)) = true then
        (p.2.cache.lookup f.nonce.1).elim
          ((fun k' => (E.decrypt k' f.ct f.ad f.nonce.2).isSome) <$>
            pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply f.nonce.1)
          (fun k' => pure (E.decrypt k' f.ct f.ad f.nonce.2).isSome)
      else pure false)
    (by realize_ppt : IsOraclePPTOn (Operation := Unit) encFP encBool fun _ => pure false)
    hSomeBranch).of_eq ?_
  rintro ⟨out, st⟩
  cases out with
  | none => simp [Option.elim, kdfIntCtxtFinish, OracleCodec.toWord_pure]
  | some f =>
    dsimp only [Option.elim, kdfIntCtxtFinish]
    by_cases hc : (st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log)) = true
    · simp only [hc, ↓reduceIte]
      cases st.cache.lookup f.nonce.1 <;>
        simp [OracleCodec.toWord_pure, OracleCodec.toWord_map, OracleCodec.toWord_query]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]

/-- **Fixed-parameter strict oracle-PPT certificate for `kdfIntCtxtReduction`**: given
polynomial-time encryption/decryption/validity checks and word codecs for the extended-nonce
encryption oracle (`pcIn`) and PRF oracle (`pcOut`), `kdfIntCtxtReduction` preserves
`IsOraclePPTOn`. -/
theorem isOraclePPTOn_kdfIntCtxtReduction [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcIn : PolyCodec (NonceCipher.EncQuery M D (N₁ × N₂)) (Option C)
      (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂)) (encSilentOption encC))
    (pcOut : PolyCodec N₁ K' encN₁ encK')
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hDec : ComputableInPolyTime (fun p : K' × C × D × N₂ => E.decrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encC encD encN₂) (encSilentOption encM))
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (AWord : FunctionOracleComp Unit (Option (NonceCipher.Forgery C D (N₁ × N₂))))
    (hA : IsOraclePPTOn encUnit
      (encSilentOption (NonceCipher.encForgery encC encD (encProd encN₁ encN₂))) fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (kdfIntCtxtReduction E validMsg validN₁ validN₂ (pcIn.codec.adapt AWord)) := by
  let typed (q : NonceCipher.EncQuery M D (N₁ × N₂)) (st : KdfIntCtxtState C D N₁ N₂ K') :
      FunctionOracleComp Unit (Option C × KdfIntCtxtState C D N₁ N₂ K') :=
    pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (kdfIntCtxtHandler E validMsg validN₁ validN₂ q st)
  have hTyped : IsOraclePPTOn
      (encProd encUnit
        (encProd (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂))
          (encKdfIntCtxtState encC encD encN₁ encN₂ encK')))
      (encProd (encSilentOption encC) (encKdfIntCtxtState encC encD encN₁ encN₂ encK'))
      fun p => typed p.2.1 p.2.2 :=
    isOraclePPTOn_kdfIntCtxtHandler pcOut E validMsg validN₁ validN₂
      hEnc hValidMsg hValidN₁ hValidN₂
  obtain ⟨cq, dq, hqLen⟩ := polyCodec_query_len_le pcIn
  obtain ⟨ck, dk, hkLen⟩ := polyCodec_reply_len_le pcOut
  obtain ⟨ce, de, heLen⟩ := hEnc.polyBounded_length.exists_le
  let inv (st : KdfIntCtxtState C D N₁ N₂ K') : Prop :=
    ∀ p ∈ st.cache, (encK' p.2).length ≤ ck * ((encN₁ p.1).length + 1) ^ dk
  let Q (w : List Bool) : ℕ := cq * (w.length + 1) ^ dq
  let KLen (w : List Bool) : ℕ := ck * (Q w + 1) ^ dk
  let CLen (w : List Bool) : ℕ := ce * (2 * KLen w + 6 * Q w + 8) ^ de
  let growth (w : List Bool) : ℕ := 64 * Q w + 16 * KLen w + 32 * CLen w + 256
  have hEncBound : ∀ (q : NonceCipher.EncQuery M D (N₁ × N₂)) (k' : K'),
      (encK' k').length ≤ KLen (pcIn.codec.encodeQuery q).2 →
      (encC (E.encrypt k' q.msg q.ad q.nonce.2)).length ≤ CLen (pcIn.codec.encodeQuery q).2 := by
    intro q k' hk
    have hQ := hqLen q
    have hM : (encM q.msg).length ≤ Q (pcIn.codec.encodeQuery q).2 := by
      enc_len [NonceCipher.encEncQuery_apply, Q] at hQ ⊢
    have hD : (encD q.ad).length ≤ Q (pcIn.codec.encodeQuery q).2 := by
      enc_len [NonceCipher.encEncQuery_apply, Q] at hQ ⊢
    have hN₂ : (encN₂ q.nonce.2).length ≤ Q (pcIn.codec.encodeQuery q).2 := by
      enc_len [NonceCipher.encEncQuery_apply, Q] at hQ ⊢
    refine (heLen (k', q.msg, q.ad, q.nonce.2)).trans
      (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left ?_ de))
    enc_len
  have hRun := run_functionOracle_bounded_growth pcIn hA hTyped ⟨true, [], [], []⟩ inv
    (by simp [inv]) (growth := growth) (by dsimp only [growth, CLen, KLen, Q]; growth_poly)
    fun q st hinv res hres => by
      have hQ := hqLen q
      have hN₁ : (encN₁ q.nonce.1).length ≤ Q (pcIn.codec.encodeQuery q).2 := by
        enc_len [NonceCipher.encEncQuery_apply, Q] at hQ ⊢
      have hN₂ : (encN₂ q.nonce.2).length ≤ Q (pcIn.codec.encodeQuery q).2 := by
        enc_len [NonceCipher.encEncQuery_apply, Q] at hQ ⊢
      have hD : (encD q.ad).length ≤ Q (pcIn.codec.encodeQuery q).2 := by
        enc_len [NonceCipher.encEncQuery_apply, Q] at hQ ⊢
      dsimp only [typed, kdfIntCtxtHandler] at hres
      split_ifs at hres
      · cases hlook : st.cache.lookup q.nonce.1 with
        | some k' =>
          simp only [hlook, OracleCodec.toWord_pure] at hres
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
          have hk : (encK' k').length ≤ KLen (pcIn.codec.encodeQuery q).2 :=
            (hinv _ (mem_of_lookup_eq_some hlook)).trans
              (Nat.mul_le_mul_left ck (Nat.pow_le_pow_left (Nat.add_le_add_right hN₁ 1) dk))
          have hC := hEncBound q k' hk
          refine ⟨hinv, ?_⟩
          enc_len
            [encKdfIntCtxtState_apply, encSeenNoncePairs, NonceCipher.encForgery_apply, growth]
        | none =>
          simp only [hlook, OracleCodec.toWord_map, OracleCodec.toWord_query,
            OracleCodec.queryWord, Functor.map_map] at hres
          obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
          have hk0 := hkLen q.nonce.1 w
          have hk : (encK' (pcOut.decodeReply q.nonce.1
              (List.take (pcOut.replyCap q.nonce.1) w))).length ≤
              KLen (pcIn.codec.encodeQuery q).2 :=
            hk0.trans (Nat.mul_le_mul_left ck (Nat.pow_le_pow_left (by omega) dk))
          have hC := hEncBound q _ hk
          refine ⟨fun p hp => ?_, ?_⟩
          · rcases List.mem_cons.mp hp with rfl | htail
            · exact hk0
            · exact hinv p htail
          · enc_len
              [encKdfIntCtxtState_apply, encSeenNoncePairs, NonceCipher.encForgery_apply, growth]
      · simp only [OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        refine ⟨hinv, ?_⟩
        enc_len [encKdfIntCtxtState_apply, encSeenNoncePairs, growth]
  have hFinish := isOraclePPTOn_kdfIntCtxtFinish pcOut E validN₁ validN₂ hDec hValidN₁ hValidN₂
  refine (hRun.bind hFinish).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [kdfIntCtxtReduction, OracleCodec.toWord, ProbOracleComp.simulate_bind,
    simulate_run_interpret, OracleCodec.interpret_adapt]
  simp_rw [simulate_functionOracle]
  rfl

/-- Fixed-parameter strict oracle-PPT certificate for the stateful slot-reduction handler
`slotIntCtxtHandler`. -/
theorem isOraclePPTOn_slotIntCtxtHandler [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcOut : PolyCodec (NonceCipher.EncQuery M D N₂) (Option C)
      (NonceCipher.encEncQuery encM encD encN₂) (encSilentOption encC))
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (hSample : IsPPTOn encUnit encK' fun _ => sampleKey') :
    IsOraclePPTOn
      (encProd encUnit
        (encProd (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂))
          (encSlotIntCtxtState encC encD encN₁ encN₂ encK')))
      (encProd (encSilentOption encC) (encSlotIntCtxtState encC encD encN₁ encN₂ encK'))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (slotIntCtxtHandler E validMsg validN₁ validN₂ sampleKey' j p.2.1 p.2.2) := by
  have hLookup := computableInPolyTime_lookupSlot (encN₁ := encN₁) (encV := encSilentOption encK')
  have hQueryWord : IsOraclePPTOn (NonceCipher.encEncQuery encM encD encN₂) (encSilentOption encC)
      (fun q => pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply q) :=
    IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap pcOut.hDecodeReply
  let encIn := encProd encUnit
    (encProd (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂))
      (encSlotIntCtxtState encC encD encN₁ encN₂ encK'))
  let encOut := encProd (encSilentOption encC) (encSlotIntCtxtState encC encD encN₁ encN₂ encK')
  have hGuard : ComputableInPolyTime
      (fun p : Unit × NonceCipher.EncQuery M D (N₁ × N₂) × SlotIntCtxtState C D N₁ N₂ K' =>
        p.2.2.ok && validMsg p.2.1.msg && validN₁ p.2.1.nonce.1 && validN₂ p.2.1.nonce.2 &&
          decide ((p.2.1.nonce.1, p.2.1.nonce.2) ∉ p.2.2.seen))
      encIn encBool := by
    realize_ppt
  have hLook : ComputableInPolyTime
      (fun p : Unit × NonceCipher.EncQuery M D (N₁ × N₂) × SlotIntCtxtState C D N₁ N₂ K' =>
        lookupSlot p.2.2.slots p.2.1.nonce.1)
      encIn (encSilentOption (encProd encUnary (encSilentOption encK'))) :=
    hLookup.comp
      (g := fun p : Unit × NonceCipher.EncQuery M D (N₁ × N₂) × SlotIntCtxtState C D N₁ N₂ K' =>
        (p.2.2.slots, p.2.1.nonce.1))
      (by realize_ppt)
  have hNewEq : IsOraclePPTOn encIn encOut fun p =>
      (fun reply =>
        match reply with
        | some c => (some c, ⟨true, (p.2.1.nonce.1, p.2.1.nonce.2) :: p.2.2.seen,
            ⟨c, p.2.1.ad, (p.2.1.nonce.1, p.2.1.nonce.2)⟩ :: p.2.2.log,
            (p.2.1.nonce.1, none) :: p.2.2.slots⟩)
        | none => (none, ⟨false, p.2.2.seen, p.2.2.log, p.2.2.slots⟩)) <$>
        pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply
          ⟨p.2.1.msg, p.2.1.ad, p.2.1.nonce.2⟩ :=
    (hQueryWord.preprocess (by realize_ppt)).map_with (by realize_ppt)
  have hNewNe : IsOraclePPTOn encIn encOut fun p =>
      (fun k' =>
        let c := E.encrypt k' p.2.1.msg p.2.1.ad p.2.1.nonce.2
        (some c, ⟨true, (p.2.1.nonce.1, p.2.1.nonce.2) :: p.2.2.seen,
          ⟨c, p.2.1.ad, (p.2.1.nonce.1, p.2.1.nonce.2)⟩ :: p.2.2.log,
          (p.2.1.nonce.1, some k') :: p.2.2.slots⟩)) <$>
        ProbOracleComp.sample sampleKey' :=
    ((hSample.isOraclePPTOn (Operation := Unit)).preprocess (.const ())).map_with (by realize_ppt)
  have hNone := IsOraclePPTOn.cond
    (by realize_ppt : ComputableInPolyTime (fun p => decide (p.2.2.slots.length = j))
      encIn encBool)
    hNewEq hNewNe
  have hSomeNone : IsOraclePPTOn (encProd encIn (encProd encUnary (encSilentOption encK')))
      encOut fun q =>
      (fun reply =>
        match reply with
        | some c => (some c, ⟨true, (q.1.2.1.nonce.1, q.1.2.1.nonce.2) :: q.1.2.2.seen,
            ⟨c, q.1.2.1.ad, (q.1.2.1.nonce.1, q.1.2.1.nonce.2)⟩ :: q.1.2.2.log,
            q.1.2.2.slots⟩)
        | none => (none, ⟨false, q.1.2.2.seen, q.1.2.2.log, q.1.2.2.slots⟩)) <$>
        pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply
          ⟨q.1.2.1.msg, q.1.2.1.ad, q.1.2.1.nonce.2⟩ :=
    (hQueryWord.preprocess (by realize_ppt)).map_with (by realize_ppt)
  have hSomeSome : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encIn (encProd encUnary (encSilentOption encK'))) encK') encOut fun r =>
      let c := E.encrypt r.2 r.1.1.2.1.msg r.1.1.2.1.ad r.1.1.2.1.nonce.2
      pure (some c, ⟨true, (r.1.1.2.1.nonce.1, r.1.1.2.1.nonce.2) :: r.1.1.2.2.seen,
        ⟨c, r.1.1.2.1.ad, (r.1.1.2.1.nonce.1, r.1.1.2.1.nonce.2)⟩ :: r.1.1.2.2.log,
        r.1.1.2.2.slots⟩) := by
    realize_ppt
  have hSome := IsOraclePPTOn.optionElim
    (opt := fun q : (Unit × NonceCipher.EncQuery M D (N₁ × N₂) × SlotIntCtxtState C D N₁ N₂ K') ×
      (ℕ × Option K') => q.2.2) (by realize_ppt)
    (onSome := fun q k' =>
      let c := E.encrypt k' q.1.2.1.msg q.1.2.1.ad q.1.2.1.nonce.2
      pure (some c, ⟨true, (q.1.2.1.nonce.1, q.1.2.1.nonce.2) :: q.1.2.2.seen,
        ⟨c, q.1.2.1.ad, (q.1.2.1.nonce.1, q.1.2.1.nonce.2)⟩ :: q.1.2.2.log,
        q.1.2.2.slots⟩))
    hSomeNone hSomeSome
  have hElse : IsOraclePPTOn (Operation := Unit) encIn encOut fun p =>
      pure (none, ⟨false, p.2.2.seen, p.2.2.log, p.2.2.slots⟩) := by
    realize_ppt
  refine (IsOraclePPTOn.cond hGuard
    (IsOraclePPTOn.optionElim hLook
      (onSome := fun p v =>
        v.2.elim
          ((fun reply =>
            match reply with
            | some c => (some c, ⟨true, (p.2.1.nonce.1, p.2.1.nonce.2) :: p.2.2.seen,
                ⟨c, p.2.1.ad, (p.2.1.nonce.1, p.2.1.nonce.2)⟩ :: p.2.2.log,
                p.2.2.slots⟩)
            | none => (none, ⟨false, p.2.2.seen, p.2.2.log, p.2.2.slots⟩)) <$>
            pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply
              ⟨p.2.1.msg, p.2.1.ad, p.2.1.nonce.2⟩)
          (fun k' =>
            let c := E.encrypt k' p.2.1.msg p.2.1.ad p.2.1.nonce.2
            pure (some c, ⟨true, (p.2.1.nonce.1, p.2.1.nonce.2) :: p.2.2.seen,
              ⟨c, p.2.1.ad, (p.2.1.nonce.1, p.2.1.nonce.2)⟩ :: p.2.2.log,
              p.2.2.slots⟩)))
      hNone hSome) hElse).of_eq ?_
  rintro ⟨_, q, st⟩
  dsimp only [slotIntCtxtHandler]
  by_cases hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
      decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true
  · simp only [hcond, ↓reduceIte]
    cases lookupSlot st.slots q.nonce.1 with
    | some val =>
      rcases val with ⟨_, _ | k'⟩ <;>
        simp [Option.elim, OracleCodec.toWord_pure, OracleCodec.toWord_map,
          OracleCodec.toWord_query]
    | none =>
      by_cases hj : st.slots.length = j
      · simp only [Option.elim, hj, ↓reduceIte, decide_true, OracleCodec.toWord_map,
          OracleCodec.toWord_query]
      · simp only [Option.elim, hj, ↓reduceIte, decide_false, Bool.false_eq_true,
          OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_pure,
          map_eq_bind_pure_comp, Function.comp_def]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]

/-- Polynomial-time certificate for the candidate-forgery projection `slotIntCtxtFinish`. -/
theorem computableInPolyTime_slotIntCtxtFinish [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encD : D ↪ List Bool} {encC : C ↪ List Bool}
    {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool) (j : ℕ)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool) :
    ComputableInPolyTime
      (fun p : Option (NonceCipher.Forgery C D (N₁ × N₂)) × SlotIntCtxtState C D N₁ N₂ K' =>
        slotIntCtxtFinish validN₁ validN₂ j p.1 p.2)
      (encProd (encSilentOption (NonceCipher.encForgery encC encD (encProd encN₁ encN₂)))
        (encSlotIntCtxtState encC encD encN₁ encN₂ encK'))
      (encSilentOption (NonceCipher.encForgery encC encD encN₂)) := by
  have hLookup := computableInPolyTime_lookupSlot (encN₁ := encN₁) (encV := encSilentOption encK')
  let encPP := encProd (encSilentOption (NonceCipher.encForgery encC encD (encProd encN₁ encN₂)))
    (encSlotIntCtxtState encC encD encN₁ encN₂ encK')
  let encPS := encProd encPP (NonceCipher.encForgery encC encD (encProd encN₁ encN₂))
  have hPLook : ComputableInPolyTime
      (fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) × SlotIntCtxtState C D N₁ N₂ K') ×
        NonceCipher.Forgery C D (N₁ × N₂) => lookupSlot q.1.2.slots q.2.nonce.1)
      encPS (encSilentOption (encProd encUnary (encSilentOption encK'))) :=
    hLookup.comp
      (g := fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) ×
        SlotIntCtxtState C D N₁ N₂ K') × NonceCipher.Forgery C D (N₁ × N₂) =>
        (q.1.2.slots, q.2.nonce.1))
      (by realize_ppt)
  have hPTidx : ComputableInPolyTime
      (fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) × SlotIntCtxtState C D N₁ N₂ K') ×
        NonceCipher.Forgery C D (N₁ × N₂) =>
        (lookupSlot q.1.2.slots q.2.nonce.1).elim q.1.2.slots.length Prod.fst)
      encPS encUnary :=
    ComputableInPolyTime.optionElimWithInput hPLook (by realize_ppt) (by realize_ppt)
  have hPCond : ComputableInPolyTime
      (fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) × SlotIntCtxtState C D N₁ N₂ K') ×
        NonceCipher.Forgery C D (N₁ × N₂) =>
        q.1.2.ok && validN₁ q.2.nonce.1 && validN₂ q.2.nonce.2 && decide (q.2 ∉ q.1.2.log) &&
          decide ((lookupSlot q.1.2.slots q.2.nonce.1).elim q.1.2.slots.length Prod.fst = j))
      encPS encBool := by
    realize_ppt
  have hPSome : ComputableInPolyTime
      (fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) × SlotIntCtxtState C D N₁ N₂ K') ×
        NonceCipher.Forgery C D (N₁ × N₂) =>
        if q.1.2.ok && validN₁ q.2.nonce.1 && validN₂ q.2.nonce.2 && decide (q.2 ∉ q.1.2.log) &&
            decide ((lookupSlot q.1.2.slots q.2.nonce.1).elim q.1.2.slots.length Prod.fst = j)
        then
          some ⟨q.2.ct, q.2.ad, q.2.nonce.2⟩
        else none)
      encPS (encSilentOption (NonceCipher.encForgery encC encD encN₂)) :=
    hPCond.ite (by realize_ppt) (by realize_ppt)
  refine (ComputableInPolyTime.optionElimWithInput
    (value := fun p : Option (NonceCipher.Forgery C D (N₁ × N₂)) ×
      SlotIntCtxtState C D N₁ N₂ K' => p.1)
    (fallback := fun _ => (none : Option (NonceCipher.Forgery C D N₂)))
    (body := fun p f =>
      if p.2.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ p.2.log) &&
          decide ((lookupSlot p.2.slots f.nonce.1).elim p.2.slots.length Prod.fst = j) then
        some ⟨f.ct, f.ad, f.nonce.2⟩
      else none)
    (by realize_ppt)
    (by realize_ppt : ComputableInPolyTime
      (fun _ => (none : Option (NonceCipher.Forgery C D N₂)))
      encPP (encSilentOption (NonceCipher.encForgery encC encD encN₂)))
    hPSome).of_enc_eq fun ⟨out, st⟩ => ?_
  cases out with
  | none => rfl
  | some f =>
    dsimp only [slotIntCtxtFinish, Option.elim]
    cases lookupSlot st.slots f.nonce.1 <;> rfl

/-- **Fixed-parameter strict oracle-PPT certificate for `slotIntCtxtReduction`**: given
polynomial-time encryption/validity checks, an `IsPPTOn` subkey sampler `sampleKey'`, and word
codecs for the extended-nonce (`pcIn`) and single-user (`pcOut`) encryption oracles,
`slotIntCtxtReduction` preserves `IsOraclePPTOn`. -/
theorem isOraclePPTOn_slotIntCtxtReduction [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcIn : PolyCodec (NonceCipher.EncQuery M D (N₁ × N₂)) (Option C)
      (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂)) (encSilentOption encC))
    (pcOut : PolyCodec (NonceCipher.EncQuery M D N₂) (Option C)
      (NonceCipher.encEncQuery encM encD encN₂) (encSilentOption encC))
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (hSample : IsPPTOn encUnit encK' fun _ => sampleKey')
    (AWord : FunctionOracleComp Unit (Option (NonceCipher.Forgery C D (N₁ × N₂))))
    (hA : IsOraclePPTOn encUnit
      (encSilentOption (NonceCipher.encForgery encC encD (encProd encN₁ encN₂))) fun _ => AWord) :
    IsOraclePPTOn encUnit (encSilentOption (NonceCipher.encForgery encC encD encN₂)) fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (slotIntCtxtReduction E validMsg validN₁ validN₂ sampleKey' j
          (pcIn.codec.adapt AWord)) := by
  let typed (q : NonceCipher.EncQuery M D (N₁ × N₂)) (st : SlotIntCtxtState C D N₁ N₂ K') :
      FunctionOracleComp Unit (Option C × SlotIntCtxtState C D N₁ N₂ K') :=
    pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (slotIntCtxtHandler E validMsg validN₁ validN₂ sampleKey' j q st)
  have hTyped : IsOraclePPTOn
      (encProd encUnit
        (encProd (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂))
          (encSlotIntCtxtState encC encD encN₁ encN₂ encK')))
      (encProd (encSilentOption encC) (encSlotIntCtxtState encC encD encN₁ encN₂ encK'))
      fun p => typed p.2.1 p.2.2 :=
    isOraclePPTOn_slotIntCtxtHandler pcOut E validMsg validN₁ validN₂ sampleKey' j
      hEnc hValidMsg hValidN₁ hValidN₂ hSample
  obtain ⟨cq, dq, hqLen⟩ := polyCodec_query_len_le pcIn
  obtain ⟨cr, dr, hrLen⟩ := polyCodec_reply_len_le pcOut
  obtain ⟨ck, dk, hSampLen⟩ := hSample.length_le
  obtain ⟨ce, de, heLen⟩ := hEnc.polyBounded_length.exists_le
  let kMax : ℕ := ck * ((encUnit ()).length + 1) ^ dk
  let inv (st : SlotIntCtxtState C D N₁ N₂ K') : Prop :=
    ∀ p ∈ st.slots, ∀ k', p.2 = some k' → (encK' k').length ≤ kMax
  let Q (w : List Bool) : ℕ := cq * (w.length + 1) ^ dq
  let CLen (w : List Bool) : ℕ := ce * (2 * kMax + 6 * Q w + 8) ^ de
  let RLen (w : List Bool) : ℕ := cr * (6 * Q w + 8) ^ dr
  let growth (w : List Bool) : ℕ := 64 * Q w + 16 * kMax + 32 * CLen w + 32 * RLen w + 256
  have hEncBound : ∀ (q : NonceCipher.EncQuery M D (N₁ × N₂)) (k' : K'),
      (encK' k').length ≤ kMax →
      (encC (E.encrypt k' q.msg q.ad q.nonce.2)).length ≤ CLen (pcIn.codec.encodeQuery q).2 := by
    intro q k' hk
    have hQ := hqLen q
    have hM : (encM q.msg).length ≤ Q (pcIn.codec.encodeQuery q).2 := by
      enc_len [NonceCipher.encEncQuery_apply, Q] at hQ ⊢
    have hD : (encD q.ad).length ≤ Q (pcIn.codec.encodeQuery q).2 := by
      enc_len [NonceCipher.encEncQuery_apply, Q] at hQ ⊢
    have hN₂ : (encN₂ q.nonce.2).length ≤ Q (pcIn.codec.encodeQuery q).2 := by
      enc_len [NonceCipher.encEncQuery_apply, Q] at hQ ⊢
    refine (heLen (k', q.msg, q.ad, q.nonce.2)).trans
      (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left ?_ de))
    enc_len
  have hRepBound : ∀ (q : NonceCipher.EncQuery M D (N₁ × N₂)) (w : List Bool) (c : C),
      pcOut.decodeReply ⟨q.msg, q.ad, q.nonce.2⟩
        (List.take (pcOut.replyCap ⟨q.msg, q.ad, q.nonce.2⟩) w) = some c →
      (encC c).length ≤ RLen (pcIn.codec.encodeQuery q).2 := by
    intro q w c hdec
    have hQ := hqLen q
    have hM : (encM q.msg).length ≤ Q (pcIn.codec.encodeQuery q).2 := by
      enc_len [NonceCipher.encEncQuery_apply, Q] at hQ ⊢
    have hD : (encD q.ad).length ≤ Q (pcIn.codec.encodeQuery q).2 := by
      enc_len [NonceCipher.encEncQuery_apply, Q] at hQ ⊢
    have hN₂ : (encN₂ q.nonce.2).length ≤ Q (pcIn.codec.encodeQuery q).2 := by
      enc_len [NonceCipher.encEncQuery_apply, Q] at hQ ⊢
    have hr := hrLen ⟨q.msg, q.ad, q.nonce.2⟩ w
    rw [hdec] at hr
    refine (Nat.le_of_lt (Nat.lt_succ_self _)).trans (hr.trans
      (Nat.mul_le_mul_left cr (Nat.pow_le_pow_left ?_ dr)))
    enc_len [NonceCipher.encEncQuery_apply]
  have hRun := run_functionOracle_bounded_growth pcIn hA hTyped ⟨true, [], [], []⟩ inv
    (by simp [inv]) (growth := growth) (by dsimp only [growth, CLen, RLen, Q]; growth_poly)
    fun q st hinv res hres => by
      have hQ := hqLen q
      have hN₁ : (encN₁ q.nonce.1).length ≤ Q (pcIn.codec.encodeQuery q).2 := by
        enc_len [NonceCipher.encEncQuery_apply, Q] at hQ ⊢
      have hN₂ : (encN₂ q.nonce.2).length ≤ Q (pcIn.codec.encodeQuery q).2 := by
        enc_len [NonceCipher.encEncQuery_apply, Q] at hQ ⊢
      have hD : (encD q.ad).length ≤ Q (pcIn.codec.encodeQuery q).2 := by
        enc_len [NonceCipher.encEncQuery_apply, Q] at hQ ⊢
      dsimp only [typed, slotIntCtxtHandler] at hres
      by_cases hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
          decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true
      · simp only [hcond, ↓reduceIte] at hres
        cases hlook : lookupSlot st.slots q.nonce.1 with
        | some val =>
          rcases val with ⟨idx, _ | k'⟩
          · simp only [hlook, OracleCodec.toWord_map, OracleCodec.toWord_query,
              OracleCodec.queryWord, Functor.map_map] at hres
            obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
            cases hdec : pcOut.decodeReply ⟨q.msg, q.ad, q.nonce.2⟩
                (List.take (pcOut.replyCap ⟨q.msg, q.ad, q.nonce.2⟩) w) with
            | none =>
              refine ⟨hinv, ?_⟩
              enc_len [encSlotIntCtxtState_apply, encSeenNoncePairs, growth]
            | some c =>
              have hC := hRepBound q w c hdec
              refine ⟨hinv, ?_⟩
              enc_len
                [encSlotIntCtxtState_apply, encSeenNoncePairs, NonceCipher.encForgery_apply, growth]
          · simp only [hlook, OracleCodec.toWord_pure] at hres
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
            have hl : st.slots.lookup q.nonce.1 = some (some k') := by
              rw [← lookupSlot_snd_eq_lookup, hlook]; rfl
            have hk := hinv _ (mem_of_lookup_eq_some hl) k' rfl
            have hC := hEncBound q k' hk
            refine ⟨hinv, ?_⟩
            enc_len
              [encSlotIntCtxtState_apply, encSeenNoncePairs, NonceCipher.encForgery_apply, growth]
        | none =>
          simp only [hlook] at hres
          by_cases hj : st.slots.length = j
          · simp only [hj, ↓reduceIte, OracleCodec.toWord_map, OracleCodec.toWord_query,
              OracleCodec.queryWord, Functor.map_map] at hres
            obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
            cases hdec : pcOut.decodeReply ⟨q.msg, q.ad, q.nonce.2⟩
                (List.take (pcOut.replyCap ⟨q.msg, q.ad, q.nonce.2⟩) w) with
            | none =>
              refine ⟨hinv, ?_⟩
              enc_len [encSlotIntCtxtState_apply, encSeenNoncePairs, growth]
            | some c =>
              have hC := hRepBound q w c hdec
              refine ⟨fun p hp k' hk' => ?_, ?_⟩
              · rcases List.mem_cons.mp hp with rfl | htail
                · cases hk'
                · exact hinv p htail k' hk'
              · enc_len
                  [encSlotIntCtxtState_apply, encSeenNoncePairs, NonceCipher.encForgery_apply,
                    growth]
          · simp only [hj, ↓reduceIte, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
              OracleCodec.toWord_pure] at hres
            obtain ⟨k', hk', heq⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure heq
            have hk : (encK' k').length ≤ kMax :=
              hSampLen () k' ((ProbOracleComp.support_sample sampleKey').subset hk')
            have hC := hEncBound q k' hk
            refine ⟨fun p hp k'' hk'' => ?_, ?_⟩
            · rcases List.mem_cons.mp hp with rfl | htail
              · cases hk''; exact hk
              · exact hinv p htail k'' hk''
            · enc_len
                [encSlotIntCtxtState_apply, encSeenNoncePairs, NonceCipher.encForgery_apply, growth]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        refine ⟨hinv, ?_⟩
        enc_len [encSlotIntCtxtState_apply, encSeenNoncePairs, growth]
  have hPost := computableInPolyTime_slotIntCtxtFinish (encK' := encK') (encD := encD)
    (encC := encC) (encN₁ := encN₁) (encN₂ := encN₂) validN₁ validN₂ j hValidN₁ hValidN₂
  refine (hRun.map hPost).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [slotIntCtxtReduction, OracleCodec.toWord, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, simulate_run_interpret, OracleCodec.interpret_adapt,
    map_eq_bind_pure_comp, Function.comp_def]
  simp_rw [simulate_functionOracle]
  rfl

end Efficiency

/-! ### 7. Concrete non-vacuity witnesses -/

section NonVacuity

/-- Trivial concrete nonce cipher on `Bool` (encrypting by XOR with `k`, authenticating with a tag
equal to `k`) witnessing non-vacuity of `correct_extendNonceCipher`,
`cpaAdvantage_extendNonceCipher_le`, and `intCtxtAdvantage_extendNonceCipher_le`. -/
private def toyNonceCipher : NonceCipher Bool Bool Unit (Bool × Bool) Bool where
  encrypt k m _ _ := (xor m k, k)
  decrypt k c _ _ := if c.2 == k then some (xor c.1 k) else none

private theorem toyNonceCipher_correct : toyNonceCipher.Correct := by
  intro k m _ _
  cases k <;> cases m <;> rfl

/-- Non-vacuity witness exercising correctness, single-prefix (`q₁ = 1` via
`PrefixBudgeted.of_queriesSatisfy_finset`), and multi-prefix (`q₁ = 2` via
`PrefixBudgeted.of_isQueryBounded` / `of_isQueryBounded_succ`) IND-CPA and INT-CTXT bounds on
concrete finite types with strictly nontrivial (`< 1`) upper bounds. -/
private example :
    let kdf : (Bool → Bool) → Bool → Bool := fun f n₁ => f n₁
    (extendNonceCipher kdf toyNonceCipher).Correct ∧
    (∀ (A : ProbOracleComp
        (fun _ : MessagePair Bool × Unit × (Bool × Bool) => Option (Bool × Bool)) Bool),
      A.QueriesSatisfy (fun q => cpaQueryPrefix q ∈ ({false} : Finset Bool)) →
      (extendNonceCipher kdf toyNonceCipher).cpaAdvantage (ProbComp.uniform (Bool → Bool))
          (fun _ _ => true) (validNoncePair (fun _ => true) (fun _ => true)) A ≤
        0 + 0 + ∑ j ∈ Finset.range 1,
          toyNonceCipher.cpaAdvantage (ProbComp.uniform Bool) (fun _ _ => true) (fun _ => true)
            (hybridCPAReduction toyNonceCipher (fun _ _ => true) (fun _ => true) (fun _ => true)
              (ProbComp.uniform Bool) j A)) ∧
    (∀ (A : ProbOracleComp
        (fun _ : NonceCipher.EncQuery Bool Unit (Bool × Bool) => Option (Bool × Bool))
        (Option (NonceCipher.Forgery (Bool × Bool) Unit (Bool × Bool)))),
      A.IsQueryBounded 1 →
      (extendNonceCipher kdf toyNonceCipher).intCtxtAdvantage (ProbComp.uniform (Bool → Bool))
          (fun _ => true) (validNoncePair (fun _ => true) (fun _ => true)) A ≤
        0 + ∑ j ∈ Finset.range 2,
          toyNonceCipher.intCtxtAdvantage (ProbComp.uniform Bool) (fun _ => true) (fun _ => true)
            (slotIntCtxtReduction toyNonceCipher (fun _ => true) (fun _ => true) (fun _ => true)
              (ProbComp.uniform Bool) j A)) := by
  intro kdf
  have hprf0 (D : PRF.Adversary Bool Bool) : PRF.advantage kdf D = 0 := by
    have heq :
        ProbComp.eval (PRF.realExperiment kdf D) = ProbComp.eval (PRF.idealExperiment D) := by
      simp [PRF.eval_realExperiment, PRF.eval_idealExperiment, kdf]
    rw [PRF.advantage, heq, Game.advantage_self]
  refine ⟨correct_extendNonceCipher toyNonceCipher_correct, fun A hS => ?_, fun A hQ => ?_⟩
  · have hbud := PrefixBudgeted.of_queriesSatisfy_finset cpaQueryPrefix (fun _ => none)
      ({false} : Finset Bool) hS (fun _ _ h => by cases h)
    have hle := cpaAdvantage_extendNonceCipher_le kdf toyNonceCipher (fun _ _ => true)
      (fun _ => true) (fun _ => true) (ProbComp.eval_uniform Bool) hbud
    simpa [hprf0] using hle
  · have hbud := PrefixBudgeted.of_isQueryBounded_succ encQueryPrefix forgeryPrefix hQ
    have hle := intCtxtAdvantage_extendNonceCipher_le kdf toyNonceCipher (fun _ => true)
      (fun _ => true) (fun _ => true) (ProbComp.eval_uniform Bool) hbud
    simpa [hprf0] using hle

end NonVacuity

end Protocols.AEAD

end Cslib.Crypto
