/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.AE
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Crypto.Protocols.SFrame.TruncatedTagForgery
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PMFSwap

/-!
# Multi-User Real-or-Random Confidentiality for RFC 9605 SFrame (`mu-IND$-CPA`)

This module formalizes multi-user real-or-random chosen-plaintext confidentiality (`mu-IND$-CPA`)
for RFC 9605 SFrame under unique `(KID, CTR)` pairs, reducing multi-user SFrame confidentiality
directly to:
1. PRF security of `HKDF-Extract` (`1` query per user),
2. PRF security of `HKDF-Expand` on domain-separated key and salt labels (`2` queries per user),
3. Single-user nonce-respecting `IND$-CPA` security of the base AEAD (`Cslib.Crypto.NonceCipher`),
   which is connected directly to `NonceCipher.aeRealExperiment` / `NonceCipher.aeIdealExperiment`
   via `baseIndDollarAdv_eq_aeAdv`.

## Security model and scope

* **Multi-user SFrame `mu-IND$-CPA` games (`sframeMuIndDollarReal`, `sframeMuIndDollarIdeal`):**
  Models `u` independent SFrame senders (`Fin u`), each holding an independent uniform base key
  `base_key_i` from which `prk_i = extract base_key_i extractLabel`,
  `aead_key_i = toAeadKey (expand prk_i (keyLabel i))`, and
  `salt_i = toSalt (expand prk_i (saltLabel i))` are derived. On each encryption query
  `(user, ctr, aad, pt)`:
  - If `ok`, `validMsg pt`, and `(user, ctr) ∉ seen`, the real oracle returns
    `some (baseAead.encrypt aead_key_user pt aad (deriveNonce salt_user ctr))` while the ideal
    oracle returns `some ct` for a fresh random ciphertext `ct ← sampleCt pt`, recording
    `(user, ctr) :: seen`.
  - On any inadmissible message or repeated `(user, ctr)`, both worlds latch `ok := false`,
    return `none`, and output `ok && guess = false` at the end.
* **Nonce uniqueness preservation:** Whenever `∀ s, Function.Injective (S.deriveNonce s)` (proved
  for RFC 9605 salt-XOR nonces in `Spec.lean` via `deriveNonce_injective`), uniqueness of
  `(j, ctr)` guarantees that user `j`'s base AEAD hybrid reduction `sframeMuCpaToBaseAead` never
  repeats a nonce against the single-user base AEAD oracle.
* **Fair-coin sampler parameterization:** All three reductions (`sframeMuCpaToExtract`,
  `sframeMuCpaToExpand`, `sframeMuCpaToBaseAead`) take explicit `ProbComp` samplers (zero
  hardcoded `ProbComp.uniform`) for direct strict oracle-PPT certification in `PolyTime.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.SFrame.SFrameAeadScheme`: abstract finite-type RFC 9605 SFrame AEAD
  scheme (`extract`, `expand`, `toAeadKey`, `toSalt`, `deriveNonce`, `baseAead`, `validMsg`).
* `Cslib.Crypto.Protocols.SFrame.BaseCpaState`,
  `Cslib.Crypto.Protocols.SFrame.baseIndDollarReal`,
  `Cslib.Crypto.Protocols.SFrame.baseIndDollarIdeal`,
  `Cslib.Crypto.Protocols.SFrame.baseIndDollarAdv`: single-user nonce-respecting `IND$-CPA` games
  and advantage for a `NonceCipher`, plus `indDollarToAE` embedding into `NonceCipher.AE`.
* `Cslib.Crypto.Protocols.SFrame.MuCpaState`,
  `Cslib.Crypto.Protocols.SFrame.sframeMuIndDollarReal`,
  `Cslib.Crypto.Protocols.SFrame.sframeMuIndDollarIdeal`: multi-user SFrame `mu-IND$-CPA` games.
* `Cslib.Crypto.Protocols.SFrame.sframeMuCpaToExtract`,
  `Cslib.Crypto.Protocols.SFrame.sframeMuCpaToExpand`,
  `Cslib.Crypto.Protocols.SFrame.sframeMuCpaToBaseAead`: explicit per-user hybrid reductions.

## Main results

* `Cslib.Crypto.Protocols.SFrame.baseIndDollarAdv_eq_aeAdv`: `baseIndDollarAdv` equals the
  advantage of `indDollarToAE A` in `NonceCipher.aeRealExperiment` vs `aeIdealExperiment`.
* `Cslib.Crypto.Protocols.SFrame.isQueryBounded_sframeMuCpaToExtract`,
  `Cslib.Crypto.Protocols.SFrame.isQueryBounded_sframeMuCpaToExpand`,
  `Cslib.Crypto.Protocols.SFrame.isQueryBounded_sframeMuCpaToBaseAead`: exact query bounds (`1`,
  `2`, and `q`).
* `Cslib.Crypto.Protocols.SFrame.advantage_sframeMuIndDollar_le`: concrete multi-user `mu-IND$-CPA`
  reduction bounding SFrame confidentiality by
  `∑ j, Adv_Extract + ∑ j, Adv_Expand + ∑ j, Adv_{IND$-CPA}(baseAead)`.

## References

* E. Omara, J. Uberti, S. G. Murillo, R. Barnes, and Y. Fablet, *Secure Frame (SFrame):
  Lightweight Authenticated Encryption for Real-Time Media*, IETF RFC 9605, August 2024, Sections
  4.4, 4.5, and 7 (primary text verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 4.4, 5.5, and 9.5.
-/

public section

namespace Cslib.Crypto.Protocols.SFrame

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ## 1. Single-User Nonce-Respecting `IND$-CPA` for `NonceCipher` -/

/-- Challenger state for single-user nonce-respecting `IND$-CPA` over a `NonceCipher`. -/
structure BaseCpaState (Nonce : Type) where
  /-- `true` while every query so far satisfied `validMsg` and used a fresh nonce. -/
  ok : Bool
  /-- Nonces already used in admitted encryption queries. -/
  seen : List Nonce
  deriving DecidableEq

/-- Real-world single-user `IND$-CPA` oracle for a deterministic nonce-based AEAD cipher `E`. -/
@[expose] def baseIndDollarRealOracle {AEADKey PT AAD CT Nonce : Type} [DecidableEq Nonce]
    (E : NonceCipher AEADKey PT AAD CT Nonce) (validMsg : PT → Bool) (k : AEADKey)
    (q : NonceCipher.EncQuery PT AAD Nonce) :
    StateT (BaseCpaState Nonce) ProbComp (Option CT)
  | st =>
    if st.ok && validMsg q.msg && decide (q.nonce ∉ st.seen) then
      pure (some (E.encrypt k q.msg q.ad q.nonce), ⟨true, q.nonce :: st.seen⟩)
    else
      pure (none, ⟨false, st.seen⟩)

/-- Ideal-world single-user `IND$-CPA` oracle answering each admissible fresh-nonce query with an
independent draw from `sampleCt q.msg`. -/
@[expose] def baseIndDollarIdealOracle {PT AAD CT Nonce : Type} [DecidableEq Nonce]
    (sampleCt : PT → ProbComp CT) (validMsg : PT → Bool)
    (q : NonceCipher.EncQuery PT AAD Nonce) :
    StateT (BaseCpaState Nonce) ProbComp (Option CT)
  | st =>
    if st.ok && validMsg q.msg && decide (q.nonce ∉ st.seen) then do
      let ct ← sampleCt q.msg
      return (some ct, ⟨true, q.nonce :: st.seen⟩)
    else
      pure (none, ⟨false, st.seen⟩)

/-- Single-user real-world `IND$-CPA` experiment for a `NonceCipher`. -/
@[expose] def baseIndDollarReal {AEADKey PT AAD CT Nonce : Type} [DecidableEq Nonce]
    (E : NonceCipher AEADKey PT AAD CT Nonce) (sampleKey : ProbComp AEADKey)
    (validMsg : PT → Bool)
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT) Bool) :
    ProbComp Bool := do
  let k ← sampleKey
  let (guess, st) ← (A.runState (baseIndDollarRealOracle E validMsg k)).run ⟨true, []⟩
  return (st.ok && guess)

/-- Single-user ideal-world `IND$-CPA` experiment sampling random ciphertexts via `sampleCt`. -/
@[expose] def baseIndDollarIdeal {PT AAD CT Nonce : Type} [DecidableEq Nonce]
    (sampleCt : PT → ProbComp CT) (validMsg : PT → Bool)
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT) Bool) :
    ProbComp Bool := do
  let (guess, st) ← (A.runState (baseIndDollarIdealOracle sampleCt validMsg)).run ⟨true, []⟩
  return (st.ok && guess)

/-- Single-user nonce-respecting `IND$-CPA` distinguishing advantage of `A` against `E`. -/
@[expose] noncomputable def baseIndDollarAdv {AEADKey PT AAD CT Nonce : Type} [DecidableEq Nonce]
    (E : NonceCipher AEADKey PT AAD CT Nonce) (sampleKey : ProbComp AEADKey)
    (sampleCt : PT → ProbComp CT) (validMsg : PT → Bool)
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT) Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval (baseIndDollarReal E sampleKey validMsg A))
    (ProbComp.eval (baseIndDollarIdeal sampleCt validMsg A))

/-- Query handler forwarding an encryption query `q` onto the `Sum.inl` channel of
`NonceCipher.AE`. -/
@[expose] def indDollarToAEHandler {PT AAD CT Nonce : Type}
    (q : NonceCipher.EncQuery PT AAD Nonce) :
    ProbOracleComp
      (Sum.elim (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT)
        (fun _ : NonceCipher.DecQuery CT AAD Nonce => Option PT)) (Option CT) :=
  ProbOracleComp.query
    (spec := Sum.elim (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT)
      (fun _ : NonceCipher.DecQuery CT AAD Nonce => Option PT))
    (Sum.inl q)

/-- Embed an encryption-only `IND$-CPA` adversary as a two-channel `NonceCipher.AE` adversary
issuing only `Sum.inl` encryption queries. -/
@[expose] def indDollarToAE {PT AAD CT Nonce : Type}
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT) Bool) :
    ProbOracleComp
      (Sum.elim (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT)
        (fun _ : NonceCipher.DecQuery CT AAD Nonce => Option PT)) Bool :=
  ProbOracleComp.simulate indDollarToAEHandler A

/-- `indDollarToAE` preserves external query budgets `1:1`. -/
theorem isQueryBounded_indDollarToAE {PT AAD CT Nonce : Type} {q : ℕ}
    {A : ProbOracleComp (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT) Bool}
    (hQ : A.IsQueryBounded q) :
    (indDollarToAE A).IsQueryBounded q := by
  unfold indDollarToAE ProbOracleComp.simulate
  rw [OracleComp.substitute_eq_interpret]
  refine hQ.interpret fun req => ?_
  rcases req with m | encQ
  · exact ProbOracleComp.isCostBounded_sample _ (ProbComp.unifFin m)
  · exact ProbOracleComp.IsQueryBounded.query (Sum.inl encQ)

/-- **Connection to canonical `NonceCipher.AE`**: single-user `baseIndDollarAdv` equals the
distinguishing advantage of `indDollarToAE A` between `NonceCipher.aeRealExperiment` and
`NonceCipher.aeIdealExperiment`. -/
theorem baseIndDollarAdv_eq_aeAdv {AEADKey PT AAD CT Nonce : Type}
    [DecidableEq CT] [DecidableEq AAD] [DecidableEq Nonce]
    (E : NonceCipher AEADKey PT AAD CT Nonce) (sampleKey : ProbComp AEADKey)
    (sampleCt : PT → ProbComp CT) (validMsg : PT → Bool)
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT) Bool) :
    baseIndDollarAdv E sampleKey sampleCt validMsg A =
      Game.advantage
        (ProbComp.eval (E.aeRealExperiment sampleKey validMsg (fun _ => true) (indDollarToAE A)))
        (ProbComp.eval
          (NonceCipher.aeIdealExperiment sampleCt validMsg (fun _ => true) (indDollarToAE A))) := by
  have hreal :
      ProbComp.eval (baseIndDollarReal E sampleKey validMsg A) =
        ProbComp.eval
          (E.aeRealExperiment sampleKey validMsg (fun _ => true) (indDollarToAE A)) := by
    rw [NonceCipher.eval_aeRealExperiment]
    simp only [baseIndDollarReal, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_runState]
    refine congrArg (PMF.bind _) (funext fun k => ?_)
    let proj : NonceCipher.AEState CT AAD Nonce → BaseCpaState Nonce :=
      fun st => ⟨st.ok, st.seenNonces⟩
    have hsim :
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval (E.aeRealOracle validMsg (fun _ => true) k q st))
          (indDollarToAE A) ⟨true, [], []⟩).map (Prod.map id proj) =
        ProbOracleComp.runWith
          (fun q st => ProbComp.eval (baseIndDollarRealOracle E validMsg k q st))
          A ⟨true, []⟩ := by
      rw [indDollarToAE, ProbOracleComp.runWith_simulate]
      refine ProbOracleComp.runWith_map_state _ _ proj (fun q st => ?_) A ⟨true, [], []⟩
      have hq : ProbOracleComp.runWith
          (fun q st => ProbComp.eval (E.aeRealOracle validMsg (fun _ => true) k q st))
          (indDollarToAEHandler q) st =
          ProbComp.eval (E.aeRealOracle validMsg (fun _ => true) k (Sum.inl q) st) :=
        ProbOracleComp.runWith_query _ (Sum.inl q) st
      rw [hq]
      simp only [NonceCipher.aeRealOracle, baseIndDollarRealOracle, Bool.and_true, proj]
      split_ifs <;> simp
    have hfin := congrArg (PMF.map fun p => p.2.ok && p.1) hsim
    simp only [PMF.map_comp, Function.comp_def, Prod.map, id_eq, proj] at hfin
    simpa only [PMF.map, Function.comp_def, Bool.and_comm] using hfin.symm
  have hideal :
      ProbComp.eval (baseIndDollarIdeal sampleCt validMsg A) =
        ProbComp.eval
          (NonceCipher.aeIdealExperiment sampleCt validMsg (fun _ => true) (indDollarToAE A)) := by
    rw [NonceCipher.eval_aeIdealExperiment]
    simp only [baseIndDollarIdeal, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_runState]
    let proj : NonceCipher.AEIdealState Nonce → BaseCpaState Nonce :=
      fun st => ⟨st.ok, st.seenNonces⟩
    have hsim :
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval
            (NonceCipher.aeIdealOracle (D := AAD) sampleCt validMsg (fun _ => true) q st))
          (indDollarToAE A) ⟨true, []⟩).map (Prod.map id proj) =
        ProbOracleComp.runWith
          (fun q st => ProbComp.eval (baseIndDollarIdealOracle sampleCt validMsg q st))
          A ⟨true, []⟩ := by
      rw [indDollarToAE, ProbOracleComp.runWith_simulate]
      refine ProbOracleComp.runWith_map_state _ _ proj (fun q st => ?_) A ⟨true, []⟩
      have hq : ProbOracleComp.runWith
          (fun q st => ProbComp.eval
            (NonceCipher.aeIdealOracle (D := AAD) sampleCt validMsg (fun _ => true) q st))
          (indDollarToAEHandler q) st =
          ProbComp.eval
            (NonceCipher.aeIdealOracle (D := AAD) sampleCt validMsg (fun _ => true)
              (Sum.inl q) st) :=
        ProbOracleComp.runWith_query _ (Sum.inl q) st
      rw [hq]
      simp only [NonceCipher.aeIdealOracle, baseIndDollarIdealOracle, Bool.and_true, proj]
      split_ifs <;> simp [pmf_norm]
    have hfin := congrArg (PMF.map fun p => p.2.ok && p.1) hsim
    simp only [PMF.map_comp, Function.comp_def, Prod.map, id_eq, proj] at hfin
    simpa only [PMF.map, Function.comp_def, Bool.and_comm] using hfin.symm
  rw [baseIndDollarAdv, hreal, hideal]

/-! ## 2. Multi-User SFrame `mu-IND$-CPA` Scheme and Games -/

/-- Abstract finite-type RFC 9605 SFrame AEAD scheme with `u` users, `HKDF-Extract`,
`HKDF-Expand`, salt-XOR nonce derivation, and a deterministic `NonceCipher` base AEAD. -/
structure SFrameAeadScheme (u : ℕ)
    (BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce AAD PT CT : Type) where
  /-- Key-extraction step `HKDF-Extract` keyed by `base_key` on domain label `extractLabel`. -/
  extract : BaseKey → ExtractLabel → PRK
  /-- Public extraction label (e.g. `"SFrame 1.0"`). -/
  extractLabel : ExtractLabel
  /-- Key-expansion step `HKDF-Expand` keyed by `prk` on domain-separated labels. -/
  expand : PRK → ExpandLabel → KeyOut
  /-- Per-user key-derivation label (RFC 9605 Section 4.4.2 `"SFrame 1.0 Secret key ..."`). -/
  keyLabel : Fin u → ExpandLabel
  /-- Per-user salt-derivation label (RFC 9605 Section 4.4.2 `"SFrame 1.0 Secret salt ..."`). -/
  saltLabel : Fin u → ExpandLabel
  /-- Extract the base AEAD key from expanded key material. -/
  toAeadKey : KeyOut → AEADKey
  /-- Extract the `Nn`-byte salt from expanded salt material. -/
  toSalt : KeyOut → Salt
  /-- Salt-XOR counter nonce derivation `salt ⊕ I2OSP(ctr, Nn)` (RFC 9605 Section 4.4.1). -/
  deriveNonce : Salt → CTR → Nonce
  /-- Underlying deterministic nonce-based AEAD cipher. -/
  baseAead : NonceCipher AEADKey PT AAD CT Nonce
  /-- Admissible plaintext predicate (e.g. bounded/fixed frame length). -/
  validMsg : PT → Bool

/-- Multi-user SFrame `mu-IND$-CPA` challenger state enforcing unique `(user, ctr)` pairs. -/
structure MuCpaState (u : ℕ) (CTR : Type) where
  /-- `true` while every encryption query so far was admissible and used a fresh `(user, ctr)`. -/
  ok : Bool
  /-- `(user, ctr)` pairs already encrypted. -/
  seen : List (Fin u × CTR)
  deriving DecidableEq

/-- Multi-user `mu-IND$-CPA` adversary type issuing `(user, ctr, aad, pt)` queries and receiving
`Option CT` replies (`none` on admissibility or `(user, ctr)`-uniqueness failure). -/
abbrev MuIndDollarAdversary (u : ℕ) (CTR AAD PT CT : Type) : Type :=
  ProbOracleComp (fun _ : MuEncQuery u CTR AAD PT => Option CT) Bool

section MultiUserConfidentiality

variable {u : ℕ}
variable {BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce AAD PT CT : Type}

/-- Stateful multi-user SFrame real-world `mu-IND$-CPA` oracle for `(aeadKeys, salts)`. -/
@[expose] def sframeMuRealOracle [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (aeadKeys : Fin u → AEADKey) (salts : Fin u → Salt) (q : MuEncQuery u CTR AAD PT) :
    StateT (MuCpaState u CTR) ProbComp (Option CT)
  | st =>
    if st.ok && S.validMsg q.pt && decide ((q.user, q.ctr) ∉ st.seen) then
      let nonce := S.deriveNonce (salts q.user) q.ctr
      pure (some (S.baseAead.encrypt (aeadKeys q.user) q.pt q.aad nonce),
        ⟨true, (q.user, q.ctr) :: st.seen⟩)
    else
      pure (none, ⟨false, st.seen⟩)

/-- Stateful multi-user SFrame ideal-world `mu-IND$-CPA` oracle returning fresh ciphertexts from
`sampleCt` on every admissible unique-`(user, ctr)` query. -/
@[expose] def sframeMuIdealOracle [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleCt : PT → ProbComp CT) (q : MuEncQuery u CTR AAD PT) :
    StateT (MuCpaState u CTR) ProbComp (Option CT)
  | st =>
    if st.ok && S.validMsg q.pt && decide ((q.user, q.ctr) ∉ st.seen) then do
      let ct ← sampleCt q.pt
      return (some ct, ⟨true, (q.user, q.ctr) :: st.seen⟩)
    else
      pure (none, ⟨false, st.seen⟩)

/-- Run a `mu-IND$-CPA` adversary against fixed `(aeadKeys, salts)` and return `st.ok && guess`. -/
@[expose] def sframeMuRealRunWith [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (aeadKeys : Fin u → AEADKey) (salts : Fin u → Salt)
    (A : MuIndDollarAdversary u CTR AAD PT CT) : ProbComp Bool := do
  let (guess, st) ← (A.runState (sframeMuRealOracle S aeadKeys salts)).run ⟨true, []⟩
  return (st.ok && guess)

/-- **Multi-user RFC 9605 SFrame real-world `mu-IND$-CPA` experiment**:
samples `u` independent base keys via `sampleBaseKey`, derives each user's `(aeadKey, salt)`
through `S.extract` and `S.expand`, and runs `A` under unique-`(user, ctr)` enforcement. -/
@[expose] def sframeMuIndDollarReal [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleBaseKey : ProbComp BaseKey) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbComp Bool := do
  let baseKeys ← OracleComp.replicateFin u sampleBaseKey
  let prks : Fin u → PRK := fun i => S.extract (baseKeys i) S.extractLabel
  let aeadKeys : Fin u → AEADKey := fun i => S.toAeadKey (S.expand (prks i) (S.keyLabel i))
  let salts : Fin u → Salt := fun i => S.toSalt (S.expand (prks i) (S.saltLabel i))
  sframeMuRealRunWith S aeadKeys salts A

/-- **Multi-user RFC 9605 SFrame ideal-world `mu-IND$-CPA` experiment**:
answers every admissible unique-`(user, ctr)` query with an independent draw from `sampleCt`. -/
@[expose] def sframeMuIndDollarIdeal [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleCt : PT → ProbComp CT) (A : MuIndDollarAdversary u CTR AAD PT CT) : ProbComp Bool := do
  let (guess, st) ← (A.runState (sframeMuIdealOracle S sampleCt)).run ⟨true, []⟩
  return (st.ok && guess)

/-! ## 3. Explicit Fair-Coin-Compatible Hybrid Reductions -/

/-- **Hop 1 reduction (`Extract` PRF)**: replaces user `j`'s `S.extract` call with `1` external
PRF query. -/
@[expose] def sframeMuCpaToExtract [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleBaseKey : ProbComp BaseKey) (samplePRK : ProbComp PRK) (j : Fin u)
    (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbOracleComp (fun _ : ExtractLabel => PRK) Bool := do
  let baseKeys ← ProbOracleComp.sample (OracleComp.replicateFin u sampleBaseKey)
  let prks ← ProbOracleComp.sample (OracleComp.replicateFin u samplePRK)
  let prkJ ← ProbOracleComp.query (spec := fun _ : ExtractLabel => PRK) S.extractLabel
  let effPRKs : Fin u → PRK := fun i =>
    if i.val < j.val then prks i else if i = j then prkJ else S.extract (baseKeys i) S.extractLabel
  let aeadKeys : Fin u → AEADKey := fun i => S.toAeadKey (S.expand (effPRKs i) (S.keyLabel i))
  let salts : Fin u → Salt := fun i => S.toSalt (S.expand (effPRKs i) (S.saltLabel i))
  ProbOracleComp.sample (sframeMuRealRunWith S aeadKeys salts A)

/-- `sframeMuCpaToExtract` makes at most `1` external `Extract` PRF query. -/
theorem isQueryBounded_sframeMuCpaToExtract [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleBaseKey : ProbComp BaseKey) (samplePRK : ProbComp PRK) (j : Fin u)
    (A : MuIndDollarAdversary u CTR AAD PT CT) :
    (sframeMuCpaToExtract S sampleBaseKey samplePRK j A).IsQueryBounded 1 := by
  unfold sframeMuCpaToExtract
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun _ =>
      (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query S.extractLabel)
        fun _ => ProbOracleComp.IsQueryBounded.sample _).mono (by omega)

/-- **Hop 2 reduction (`Expand` PRF)**: replaces user `j`'s two `S.expand` calls (`keyLabel j` and
`saltLabel j`) with `2` external PRF queries. -/
@[expose] def sframeMuCpaToExpand [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (samplePRK : ProbComp PRK) (sampleAeadKey : ProbComp AEADKey) (sampleSalt : ProbComp Salt)
    (j : Fin u) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbOracleComp (fun _ : ExpandLabel => KeyOut) Bool := do
  let prks ← ProbOracleComp.sample (OracleComp.replicateFin u samplePRK)
  let aeadKeys ← ProbOracleComp.sample (OracleComp.replicateFin u sampleAeadKey)
  let salts ← ProbOracleComp.sample (OracleComp.replicateFin u sampleSalt)
  let kOut ← ProbOracleComp.query (spec := fun _ : ExpandLabel => KeyOut) (S.keyLabel j)
  let sOut ← ProbOracleComp.query (spec := fun _ : ExpandLabel => KeyOut) (S.saltLabel j)
  let effKeys : Fin u → AEADKey := fun i =>
    if i.val < j.val then aeadKeys i
    else if i = j then S.toAeadKey kOut
    else S.toAeadKey (S.expand (prks i) (S.keyLabel i))
  let effSalts : Fin u → Salt := fun i =>
    if i.val < j.val then salts i
    else if i = j then S.toSalt sOut
    else S.toSalt (S.expand (prks i) (S.saltLabel i))
  ProbOracleComp.sample (sframeMuRealRunWith S effKeys effSalts A)

/-- `sframeMuCpaToExpand` makes at most `2` external `Expand` PRF queries. -/
theorem isQueryBounded_sframeMuCpaToExpand [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (samplePRK : ProbComp PRK) (sampleAeadKey : ProbComp AEADKey) (sampleSalt : ProbComp Salt)
    (j : Fin u) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    (sframeMuCpaToExpand S samplePRK sampleAeadKey sampleSalt j A).IsQueryBounded 2 := by
  unfold sframeMuCpaToExpand
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ =>
        (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query (S.keyLabel j))
          fun _ => OracleComp.IsCostBounded.bind
            (ProbOracleComp.IsQueryBounded.query (S.saltLabel j)) fun _ =>
              ProbOracleComp.IsQueryBounded.sample _).mono (by omega)

/-- Stateful handler for the `j`-th user base-AEAD `IND$-CPA` hybrid reduction: answers users `< j`
with `sampleCt`, forwards user `j` to the external base AEAD oracle with nonce
`S.deriveNonce (salts j) q.ctr`, and encrypts users `> j` locally with `aeadKeys`. -/
@[expose] def sframeMuCpaBaseHandler [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (aeadKeys : Fin u → AEADKey) (salts : Fin u → Salt) (sampleCt : PT → ProbComp CT)
    (j : Fin u) (q : MuEncQuery u CTR AAD PT) :
    StateT (MuCpaState u CTR)
      (ProbOracleComp (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT)) (Option CT)
  | st =>
    if st.ok && S.validMsg q.pt && decide ((q.user, q.ctr) ∉ st.seen) then
      if q.user.val < j.val then do
        let ct ← ProbOracleComp.sample (sampleCt q.pt)
        return (some ct, ⟨true, (q.user, q.ctr) :: st.seen⟩)
      else if q.user = j then do
        let ctOpt ← ProbOracleComp.query
          (spec := fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT)
          ⟨q.pt, q.aad, S.deriveNonce (salts j) q.ctr⟩
        return (ctOpt, ⟨true, (q.user, q.ctr) :: st.seen⟩)
      else
        let nonce := S.deriveNonce (salts q.user) q.ctr
        pure (some (S.baseAead.encrypt (aeadKeys q.user) q.pt q.aad nonce),
          ⟨true, (q.user, q.ctr) :: st.seen⟩)
    else
      pure (none, ⟨false, st.seen⟩)

/-- **Hop 3 reduction (base AEAD `IND$-CPA`)**: replaces user `j`'s base AEAD encryptions with
the external single-user `IND$-CPA` challenger, preserving `(user, ctr)` uniqueness and `1:1` query
budgets. -/
@[expose] def sframeMuCpaToBaseAead [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleAeadKey : ProbComp AEADKey) (sampleSalt : ProbComp Salt)
    (sampleCt : PT → ProbComp CT) (j : Fin u) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbOracleComp (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT) Bool := do
  let aeadKeys ← ProbOracleComp.sample (OracleComp.replicateFin u sampleAeadKey)
  let salts ← ProbOracleComp.sample (OracleComp.replicateFin u sampleSalt)
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (sframeMuCpaBaseHandler S aeadKeys salts sampleCt j))
      A).run ⟨true, []⟩
  return (st.ok && guess)

/-- `sframeMuCpaToBaseAead` preserves external query budgets `1:1`. -/
theorem isQueryBounded_sframeMuCpaToBaseAead [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleAeadKey : ProbComp AEADKey) (sampleSalt : ProbComp Salt)
    (sampleCt : PT → ProbComp CT) (j : Fin u)
    {A : MuIndDollarAdversary u CTR AAD PT CT} {q : ℕ} (hQ : A.IsQueryBounded q) :
    (sframeMuCpaToBaseAead S sampleAeadKey sampleSalt sampleCt j A).IsQueryBounded q := by
  unfold sframeMuCpaToBaseAead
  refine ProbOracleComp.isCostBounded_sample_bind fun aeadKeys =>
    ProbOracleComp.isCostBounded_sample_bind fun salts => ?_
  have hrun := ProbOracleComp.IsCostBounded.run_interpret
    (cost := fun _ => 1) (cost' := fun _ => 1)
    (handler := sframeMuCpaBaseHandler S aeadKeys salts sampleCt j)
    (fun req st => by
      simp only [StateT.run, sframeMuCpaBaseHandler]
      split_ifs
      · exact (ProbOracleComp.isCostBounded_sample_bind (cost := fun _ => 1) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
      · exact (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      · exact OracleComp.IsCostBounded.pure _ 1
      · exact OracleComp.IsCostBounded.pure _ 1)
    hQ ⟨true, []⟩
  exact hrun.bind_pure

/-! ## 4. Hybrid Proof Steps and Main `mu-IND$-CPA` Bound -/

private theorem cpa_hybrid_update_real {α β : Type} (j : Fin u) (v : α)
    (arr : Fin u → α) (left : Fin u → β) (f : Fin u → α → β) :
    (fun i : Fin u => if i.val < j.val then left i else if i = j then f j v else f i (arr i)) =
      fun i : Fin u => if i.val < j.val then left i else f i (Function.update arr j v i) := by
  funext i
  by_cases hlt : i.val < j.val
  · simp [hlt]
  · by_cases heq : i = j
    · subst heq
      simp
    · simp [hlt, heq]

private theorem cpa_hybrid_update_ideal {α : Type} (j : Fin u) (v : α) (arr other : Fin u → α) :
    (fun i : Fin u => if i.val < j.val then arr i else if i = j then v else other i) =
      fun i : Fin u => if i.val < j.val + 1 then Function.update arr j v i else other i := by
  funext i
  by_cases hlt : i.val < j.val
  · have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hlt
    have hlt' : i.val < j.val + 1 := by omega
    simp [hlt, hlt', Function.update_of_ne hne]
  · by_cases heq : i = j
    · subst heq
      simp
    · have hgt : ¬ i.val < j.val + 1 := by
        have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
        omega
      simp [hlt, heq, hgt]

private noncomputable def cpaExtractHybrid [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype PRK] [Nonempty PRK]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (A : MuIndDollarAdversary u CTR AAD PT CT) (j : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin u → BaseKey)).bind fun baseKeys =>
    (PMF.uniformOfFintype (Fin u → PRK)).bind fun prks =>
      let effPRKs : Fin u → PRK := fun i =>
        if i.val < j then prks i else S.extract (baseKeys i) S.extractLabel
      let aeadKeys : Fin u → AEADKey := fun i => S.toAeadKey (S.expand (effPRKs i) (S.keyLabel i))
      let salts : Fin u → Salt := fun i => S.toSalt (S.expand (effPRKs i) (S.saltLabel i))
      ProbComp.eval (sframeMuRealRunWith S aeadKeys salts A)

private theorem eval_sframeMuIndDollarReal_eq_hybrid_zero [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype PRK] [Nonempty PRK]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {sampleBaseKey : ProbComp BaseKey}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbComp.eval (sframeMuIndDollarReal S sampleBaseKey A) = cpaExtractHybrid S A 0 := by
  simp only [sframeMuIndDollarReal, cpaExtractHybrid, ProbComp.eval_bind,
    eval_replicateFin_uniform hBase, Nat.not_lt_zero, ↓reduceIte, PMF.bind_const]

private theorem eval_real_sframeMuCpaToExtract [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype PRK] [Nonempty PRK]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {sampleBaseKey : ProbComp BaseKey} {samplePRK : ProbComp PRK}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (hPRK : ProbComp.eval samplePRK = PMF.uniformOfFintype PRK)
    (j : Fin u) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbComp.eval
        (PRF.realExperiment S.extract (sframeMuCpaToExtract S sampleBaseKey samplePRK j A)) =
      cpaExtractHybrid S A j.val := by
  simp only [PRF.realExperiment, sframeMuCpaToExtract, cpaExtractHybrid, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, pure_bind, eval_replicateFin_uniform hBase,
    eval_replicateFin_uniform hPRK]
  conv_rhs => rw [PMF.bind_uniformOfFintype_update j]
  pmf_swap with k baseKeys prks
  have heff := cpa_hybrid_update_real j k baseKeys prks (fun _ b => S.extract b S.extractLabel)
  simp only [congrFun heff]

private theorem eval_ideal_sframeMuCpaToExtract [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype ExtractLabel] [DecidableEq ExtractLabel]
    [Fintype PRK] [Nonempty PRK]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {sampleBaseKey : ProbComp BaseKey} {samplePRK : ProbComp PRK}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (hPRK : ProbComp.eval samplePRK = PMF.uniformOfFintype PRK)
    (j : Fin u) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbComp.eval (PRF.idealExperiment (sframeMuCpaToExtract S sampleBaseKey samplePRK j A)) =
      cpaExtractHybrid S A (j.val + 1) := by
  simp only [PRF.idealExperiment, sframeMuCpaToExtract, cpaExtractHybrid, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, pure_bind, eval_replicateFin_uniform hBase,
    eval_replicateFin_uniform hPRK]
  let body : PRK → PMF Bool := fun prkJ =>
    (PMF.uniformOfFintype (Fin u → BaseKey)).bind fun baseKeys =>
      (PMF.uniformOfFintype (Fin u → PRK)).bind fun prks =>
        let effPRKs : Fin u → PRK := fun i =>
          if i.val < j.val then prks i else if i = j then prkJ
          else S.extract (baseKeys i) S.extractLabel
        ProbComp.eval (sframeMuRealRunWith S
          (fun i => S.toAeadKey (S.expand (effPRKs i) (S.keyLabel i)))
          (fun i => S.toSalt (S.expand (effPRKs i) (S.saltLabel i))) A)
  have hpush :
      (PMF.uniformOfFintype (ExtractLabel → PRK)).bind (fun f => body (f S.extractLabel)) =
        (PMF.uniformOfFintype PRK).bind body := by
    rw [← uniformOfFintype_eval_single (R := PRK) S.extractLabel, PMF.bind_map]
    rfl
  change (PMF.uniformOfFintype (ExtractLabel → PRK)).bind (fun f => body (f S.extractLabel)) = _
  rw [hpush]
  dsimp only [body]
  conv_rhs =>
    enter [2, baseKeys]
    rw [PMF.bind_uniformOfFintype_update j]
  pmf_swap with baseKeys prkJ prks
  have heff := cpa_hybrid_update_ideal j prkJ prks (fun i => S.extract (baseKeys i) S.extractLabel)
  simp only [congrFun heff]

private noncomputable def cpaExpandHybrid [DecidableEq CTR]
    [Fintype PRK] [Nonempty PRK] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (A : MuIndDollarAdversary u CTR AAD PT CT) (j : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin u → PRK)).bind fun prks =>
    (PMF.uniformOfFintype (Fin u → AEADKey)).bind fun aeadKeys =>
      (PMF.uniformOfFintype (Fin u → Salt)).bind fun salts =>
        let effKeys : Fin u → AEADKey := fun i =>
          if i.val < j then aeadKeys i else S.toAeadKey (S.expand (prks i) (S.keyLabel i))
        let effSalts : Fin u → Salt := fun i =>
          if i.val < j then salts i else S.toSalt (S.expand (prks i) (S.saltLabel i))
        ProbComp.eval (sframeMuRealRunWith S effKeys effSalts A)

private theorem cpaExtractHybrid_u_eq_cpaExpandHybrid_zero [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype PRK] [Nonempty PRK]
    [Fintype AEADKey] [Nonempty AEADKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (A : MuIndDollarAdversary u CTR AAD PT CT) :
    cpaExtractHybrid S A u = cpaExpandHybrid S A 0 := by
  simp only [cpaExtractHybrid, cpaExpandHybrid, Fin.is_lt, Nat.not_lt_zero, ↓reduceIte,
    PMF.bind_const]

private theorem eval_real_sframeMuCpaToExpand [DecidableEq CTR]
    [Fintype PRK] [Nonempty PRK] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {samplePRK : ProbComp PRK} {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hPRK : ProbComp.eval samplePRK = PMF.uniformOfFintype PRK)
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (j : Fin u) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbComp.eval (PRF.realExperiment S.expand
        (sframeMuCpaToExpand S samplePRK sampleAeadKey sampleSalt j A)) =
      cpaExpandHybrid S A j.val := by
  simp only [PRF.realExperiment, sframeMuCpaToExpand, cpaExpandHybrid, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, pure_bind, eval_replicateFin_uniform hPRK,
    eval_replicateFin_uniform hKey, eval_replicateFin_uniform hSalt]
  conv_rhs => rw [PMF.bind_uniformOfFintype_update j]
  pmf_swap with prkJ prks aeadKeys salts
  have he1 := cpa_hybrid_update_real j prkJ prks aeadKeys
    (fun i p => S.toAeadKey (S.expand p (S.keyLabel i)))
  have he2 := cpa_hybrid_update_real j prkJ prks salts
    (fun i p => S.toSalt (S.expand p (S.saltLabel i)))
  simp only [he1, he2]

private theorem eval_ideal_sframeMuCpaToExpand [DecidableEq CTR]
    [Fintype PRK] [Nonempty PRK] [Fintype ExpandLabel] [DecidableEq ExpandLabel]
    [Fintype KeyOut] [Nonempty KeyOut] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (j : Fin u) (hLabelNe : S.keyLabel j ≠ S.saltLabel j)
    (hToKey : (PMF.uniformOfFintype KeyOut).map S.toAeadKey = PMF.uniformOfFintype AEADKey)
    (hToSalt : (PMF.uniformOfFintype KeyOut).map S.toSalt = PMF.uniformOfFintype Salt)
    {samplePRK : ProbComp PRK} {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hPRK : ProbComp.eval samplePRK = PMF.uniformOfFintype PRK)
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbComp.eval (PRF.idealExperiment
        (sframeMuCpaToExpand S samplePRK sampleAeadKey sampleSalt j A)) =
      cpaExpandHybrid S A (j.val + 1) := by
  simp only [PRF.idealExperiment, sframeMuCpaToExpand, cpaExpandHybrid, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, pure_bind, eval_replicateFin_uniform hPRK,
    eval_replicateFin_uniform hKey, eval_replicateFin_uniform hSalt]
  have hpair :
      (PMF.uniformOfFintype (ExpandLabel → KeyOut)).map
        (fun f => (S.toAeadKey (f (S.keyLabel j)), S.toSalt (f (S.saltLabel j)))) =
      (PMF.uniformOfFintype AEADKey).bind fun k =>
        (PMF.uniformOfFintype Salt).map fun s => (k, s) := by
    have h1 : (PMF.uniformOfFintype (ExpandLabel → KeyOut)).map
        (fun f => (S.toAeadKey (f (S.keyLabel j)), S.toSalt (f (S.saltLabel j)))) =
        ((PMF.uniformOfFintype (ExpandLabel → KeyOut)).map
          (fun f => (f (S.keyLabel j), f (S.saltLabel j)))).map
            (Prod.map S.toAeadKey S.toSalt) := by
      rw [PMF.map_comp]
      rfl
    rw [h1, uniformOfFintype_eval_pair hLabelNe, uniformOfFintype_map_prodMap hToKey hToSalt,
      ← PMF.uniformOfFintype_prod]
  let body : AEADKey × Salt → PMF Bool := fun p =>
    (PMF.uniformOfFintype (Fin u → PRK)).bind fun prks =>
      (PMF.uniformOfFintype (Fin u → AEADKey)).bind fun aeadKeys =>
        (PMF.uniformOfFintype (Fin u → Salt)).bind fun salts =>
          let effKeys : Fin u → AEADKey := fun i =>
            if i.val < j.val then aeadKeys i else if i = j then p.1
            else S.toAeadKey (S.expand (prks i) (S.keyLabel i))
          let effSalts : Fin u → Salt := fun i =>
            if i.val < j.val then salts i else if i = j then p.2
            else S.toSalt (S.expand (prks i) (S.saltLabel i))
          ProbComp.eval (sframeMuRealRunWith S effKeys effSalts A)
  have hpush :
      (PMF.uniformOfFintype (ExpandLabel → KeyOut)).bind
        (fun f => body (S.toAeadKey (f (S.keyLabel j)), S.toSalt (f (S.saltLabel j)))) =
      (PMF.uniformOfFintype AEADKey).bind fun k =>
        (PMF.uniformOfFintype Salt).bind fun s => body (k, s) := by
    have hcomp := congrArg (fun μ => μ.bind body) hpair
    simpa only [PMF.bind_map, PMF.bind_bind, Function.comp_def] using hcomp
  change (PMF.uniformOfFintype (ExpandLabel → KeyOut)).bind
    (fun f => body (S.toAeadKey (f (S.keyLabel j)), S.toSalt (f (S.saltLabel j)))) = _
  rw [hpush]
  dsimp only [body]
  conv_rhs =>
    enter [2, prks]
    rw [PMF.bind_uniformOfFintype_update j]
    enter [2, k, 2, aeadKeys]
    rw [PMF.bind_uniformOfFintype_update j]
  pmf_swap with prks k aeadKeys s salts
  have he1 := cpa_hybrid_update_ideal j k aeadKeys
    (fun i => S.toAeadKey (S.expand (prks i) (S.keyLabel i)))
  have he2 := cpa_hybrid_update_ideal j s salts
    (fun i => S.toSalt (S.expand (prks i) (S.saltLabel i)))
  simp only [he1, he2]

/-- Hybrid multi-user `mu-IND$-CPA` oracle answering users `< j` with fresh ciphertexts from
`sampleCt` and users `≥ j` with real `S.baseAead` encryptions. -/
@[expose] def aeadHybridOracle [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (aeadKeys : Fin u → AEADKey) (salts : Fin u → Salt) (sampleCt : PT → ProbComp CT)
    (j : ℕ) (q : MuEncQuery u CTR AAD PT) :
    StateT (MuCpaState u CTR) ProbComp (Option CT)
  | st =>
    if st.ok && S.validMsg q.pt && decide ((q.user, q.ctr) ∉ st.seen) then
      if q.user.val < j then do
        let ct ← sampleCt q.pt
        return (some ct, ⟨true, (q.user, q.ctr) :: st.seen⟩)
      else
        let nonce := S.deriveNonce (salts q.user) q.ctr
        pure (some (S.baseAead.encrypt (aeadKeys q.user) q.pt q.aad nonce),
          ⟨true, (q.user, q.ctr) :: st.seen⟩)
    else
      pure (none, ⟨false, st.seen⟩)

/-- `j`-th base-AEAD hybrid game for multi-user SFrame `mu-IND$-CPA`. -/
@[expose] noncomputable def cpaAeadHybrid [DecidableEq CTR]
    [Fintype AEADKey] [Nonempty AEADKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleCt : PT → ProbComp CT) (A : MuIndDollarAdversary u CTR AAD PT CT) (j : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin u → AEADKey)).bind fun aeadKeys =>
    (PMF.uniformOfFintype (Fin u → Salt)).bind fun salts =>
      ProbComp.eval do
        let (guess, st) ← (A.runState (aeadHybridOracle S aeadKeys salts sampleCt j)).run ⟨true, []⟩
        return (st.ok && guess)

/-- At `j = 0`, `cpaAeadHybrid` equals the post-KDF real-encryption experiment. -/
theorem cpaAeadHybrid_zero_eq [DecidableEq CTR]
    [Fintype AEADKey] [Nonempty AEADKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleCt : PT → ProbComp CT) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    cpaAeadHybrid S sampleCt A 0 =
      (PMF.uniformOfFintype (Fin u → AEADKey)).bind fun aeadKeys =>
        (PMF.uniformOfFintype (Fin u → Salt)).bind fun salts =>
          ProbComp.eval (sframeMuRealRunWith S aeadKeys salts A) := by
  have hor (aeadKeys : Fin u → AEADKey) (salts : Fin u → Salt) :
      aeadHybridOracle S aeadKeys salts sampleCt 0 = sframeMuRealOracle S aeadKeys salts := by
    funext q st
    simp [aeadHybridOracle, sframeMuRealOracle]
  simp only [cpaAeadHybrid, sframeMuRealRunWith, hor]

private theorem cpaExpandHybrid_u_eq_cpaAeadHybrid_zero [DecidableEq CTR]
    [Fintype PRK] [Nonempty PRK] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleCt : PT → ProbComp CT) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    cpaExpandHybrid S A u = cpaAeadHybrid S sampleCt A 0 := by
  rw [cpaAeadHybrid_zero_eq]
  simp only [cpaExpandHybrid, Fin.is_lt, ↓reduceIte, PMF.bind_const]

/-- At `j = u`, `cpaAeadHybrid` equals the ideal multi-user `mu-IND$-CPA` game. -/
theorem cpaAeadHybrid_u_eq_ideal [DecidableEq CTR]
    [Fintype AEADKey] [Nonempty AEADKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleCt : PT → ProbComp CT) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    cpaAeadHybrid S sampleCt A u = ProbComp.eval (sframeMuIndDollarIdeal S sampleCt A) := by
  have hor (aeadKeys : Fin u → AEADKey) (salts : Fin u → Salt) :
      aeadHybridOracle S aeadKeys salts sampleCt u = sframeMuIdealOracle S sampleCt := by
    funext q st
    simp [aeadHybridOracle, sframeMuIdealOracle]
  simp only [cpaAeadHybrid, sframeMuIndDollarIdeal, hor, PMF.bind_const]

private theorem nonce_not_mem_filter_map
    {deriveNonce : Salt → CTR → Nonce}
    (hNonceInj : ∀ s : Salt, Function.Injective (deriveNonce s))
    (salt : Salt) (j : Fin u) (ctr : CTR) (seen : List (Fin u × CTR))
    (hfresh : (j, ctr) ∉ seen) :
    deriveNonce salt ctr ∉
      (seen.filter fun p => decide (p.1 = j)).map (fun p => deriveNonce salt p.2) := by
  intro hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨i, c⟩, hfilt, heq⟩
  rw [List.mem_filter] at hfilt
  have hi : i = j := of_decide_eq_true hfilt.2
  have hc : c = ctr := hNonceInj salt heq
  subst hi
  subst hc
  exact hfresh hfilt.1

/-- Against `baseIndDollarReal`, `sframeMuCpaToBaseAead j A` evaluates to `cpaAeadHybrid j`. -/
theorem eval_real_sframeMuCpaToBaseAead [DecidableEq CTR] [DecidableEq Nonce]
    [Fintype AEADKey] [Nonempty AEADKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hNonceInj : ∀ s : Salt, Function.Injective (S.deriveNonce s))
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (sampleCt : PT → ProbComp CT) (j : Fin u) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbComp.eval (baseIndDollarReal S.baseAead sampleAeadKey S.validMsg
        (sframeMuCpaToBaseAead S sampleAeadKey sampleSalt sampleCt j A)) =
      cpaAeadHybrid S sampleCt A j.val := by
  simp only [baseIndDollarReal, sframeMuCpaToBaseAead, cpaAeadHybrid, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.eval_runState, hKey, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, eval_replicateFin_uniform hKey,
    eval_replicateFin_uniform hSalt, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def]
  conv_rhs => rw [PMF.bind_uniformOfFintype_update j]
  pmf_swap with k aeadKeys salts
  let extSeen (st : MuCpaState u CTR) : List Nonce :=
    (st.seen.filter fun p => decide (p.1 = j)).map fun p => S.deriveNonce (salts j) p.2
  let liftSt (st : MuCpaState u CTR) : MuCpaState u CTR × BaseCpaState Nonce :=
    (st, ⟨true, extSeen st⟩)
  have hsim :
      (ProbOracleComp.runWith
        (fun q st => ProbComp.eval
          (aeadHybridOracle S (Function.update aeadKeys j k) salts sampleCt j.val q st))
        A ⟨true, []⟩).map (fun (a, s) => (a, liftSt s)) =
      (ProbOracleComp.runWith
        (fun q st => ProbComp.eval (baseIndDollarRealOracle S.baseAead S.validMsg k q st))
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (sframeMuCpaBaseHandler S aeadKeys salts sampleCt j)) A).run ⟨true, []⟩)
        ⟨true, []⟩).map (fun ((res, st₁), st₂) => (res, (st₁, st₂))) := by
    rw [ProbOracleComp.runWith_run_interpret, PMF.map_comp]
    have hcompId :
        (fun x : (Bool × MuCpaState u CTR) × BaseCpaState Nonce => (x.1.1, (x.1.2, x.2))) ∘
          (fun x : Bool × MuCpaState u CTR × BaseCpaState Nonce => ((x.1, x.2.1), x.2.2)) =
        id := by
      funext ⟨_, _, _⟩
      rfl
    rw [hcompId, PMF.map_id]
    refine ProbOracleComp.runWith_map_state _ _ liftSt (fun q st => ?_) A ⟨true, []⟩
    simp only [aeadHybridOracle, StateT.run, sframeMuCpaBaseHandler, liftSt, extSeen]
    by_cases hadm : st.ok && S.validMsg q.pt && decide ((q.user, q.ctr) ∉ st.seen)
    · simp only [hadm, ↓reduceIte]
      have hvalid : S.validMsg q.pt = true := by
        cases h1 : st.ok <;> cases h2 : S.validMsg q.pt <;> simp_all
      have hfresh : (q.user, q.ctr) ∉ st.seen := by
        have h3 : decide ((q.user, q.ctr) ∉ st.seen) = true := by
          cases h1 : st.ok <;> cases h2 : S.validMsg q.pt <;> simp_all
        exact of_decide_eq_true h3
      by_cases hlt : q.user.val < j.val
      · have hne : q.user ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hlt
        simp only [hlt, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
          PMF.pure_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def, List.filter_cons,
          decide_eq_false hne, Bool.false_eq_true]
      · by_cases heq : q.user = j
        · subst heq
          have hnf := nonce_not_mem_filter_map hNonceInj (salts q.user) q.user q.ctr st.seen hfresh
          simp only [hlt, ↓reduceIte, Function.update_self, ProbComp.eval_pure, PMF.pure_map,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_pure, baseIndDollarRealOracle, hvalid, Bool.true_and,
            decide_eq_true hnf, PMF.pure_bind, List.filter_cons, decide_true, List.map_cons]
        · simp only [hlt, heq, ↓reduceIte, Function.update_of_ne heq, ProbComp.eval_pure,
            PMF.pure_map, ProbOracleComp.runWith_pure, List.filter_cons, decide_false,
            Bool.false_eq_true]
    · simp only [hadm, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
        ProbOracleComp.runWith_pure]
  have hfin := congrArg (PMF.map fun p => p.2.2.ok && (p.2.1.ok && p.1)) hsim
  simp only [PMF.map_comp, Function.comp_def, liftSt, Bool.true_and] at hfin
  simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using hfin.symm

/-- Against `baseIndDollarIdeal`, `sframeMuCpaToBaseAead j A` evaluates to `cpaAeadHybrid (j+1)`. -/
theorem eval_ideal_sframeMuCpaToBaseAead [DecidableEq CTR] [DecidableEq Nonce]
    [Fintype AEADKey] [Nonempty AEADKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hNonceInj : ∀ s : Salt, Function.Injective (S.deriveNonce s))
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (sampleCt : PT → ProbComp CT) (j : Fin u) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbComp.eval (baseIndDollarIdeal sampleCt S.validMsg
        (sframeMuCpaToBaseAead S sampleAeadKey sampleSalt sampleCt j A)) =
      cpaAeadHybrid S sampleCt A (j.val + 1) := by
  simp only [baseIndDollarIdeal, sframeMuCpaToBaseAead, cpaAeadHybrid, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, eval_replicateFin_uniform hKey,
    eval_replicateFin_uniform hSalt, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun aeadKeys =>
    congrArg (PMF.bind _) (funext fun salts => ?_))
  let extSeen (st : MuCpaState u CTR) : List Nonce :=
    (st.seen.filter fun p => decide (p.1 = j)).map fun p => S.deriveNonce (salts j) p.2
  let liftSt (st : MuCpaState u CTR) : MuCpaState u CTR × BaseCpaState Nonce :=
    (st, ⟨true, extSeen st⟩)
  have hsim :
      (ProbOracleComp.runWith
        (fun q st => ProbComp.eval
          (aeadHybridOracle S aeadKeys salts sampleCt (j.val + 1) q st))
        A ⟨true, []⟩).map (fun (a, s) => (a, liftSt s)) =
      (ProbOracleComp.runWith
        (fun q st => ProbComp.eval (baseIndDollarIdealOracle sampleCt S.validMsg q st))
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (sframeMuCpaBaseHandler S aeadKeys salts sampleCt j)) A).run ⟨true, []⟩)
        ⟨true, []⟩).map (fun ((res, st₁), st₂) => (res, (st₁, st₂))) := by
    rw [ProbOracleComp.runWith_run_interpret, PMF.map_comp]
    have hcompId :
        (fun x : (Bool × MuCpaState u CTR) × BaseCpaState Nonce => (x.1.1, (x.1.2, x.2))) ∘
          (fun x : Bool × MuCpaState u CTR × BaseCpaState Nonce => ((x.1, x.2.1), x.2.2)) =
        id := by
      funext ⟨_, _, _⟩
      rfl
    rw [hcompId, PMF.map_id]
    refine ProbOracleComp.runWith_map_state _ _ liftSt (fun q st => ?_) A ⟨true, []⟩
    simp only [aeadHybridOracle, StateT.run, sframeMuCpaBaseHandler, liftSt, extSeen]
    by_cases hadm : st.ok && S.validMsg q.pt && decide ((q.user, q.ctr) ∉ st.seen)
    · simp only [hadm, ↓reduceIte]
      have hvalid : S.validMsg q.pt = true := by
        cases h1 : st.ok <;> cases h2 : S.validMsg q.pt <;> simp_all
      have hfresh : (q.user, q.ctr) ∉ st.seen := by
        have h3 : decide ((q.user, q.ctr) ∉ st.seen) = true := by
          cases h1 : st.ok <;> cases h2 : S.validMsg q.pt <;> simp_all
        exact of_decide_eq_true h3
      by_cases hlt : q.user.val < j.val
      · have hne : q.user ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hlt
        have hlt' : q.user.val < j.val + 1 := by omega
        simp only [hlt, hlt', ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
          PMF.pure_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def, List.filter_cons,
          decide_eq_false hne, Bool.false_eq_true]
      · by_cases heq : q.user = j
        · subst heq
          have hlt' : q.user.val < q.user.val + 1 := Nat.lt_succ_self _
          have hnf := nonce_not_mem_filter_map hNonceInj (salts q.user) q.user q.ctr st.seen hfresh
          simp only [hlt, hlt', ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
            PMF.pure_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_pure, baseIndDollarIdealOracle, hvalid, Bool.true_and,
            decide_eq_true hnf, PMF.bind_bind, PMF.pure_bind, List.filter_cons, decide_true,
            List.map_cons]
        · have hgt : ¬ q.user.val < j.val + 1 := by
            have hne : q.user.val ≠ j.val := fun h => heq (Fin.ext h)
            omega
          simp only [hlt, heq, hgt, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
            ProbOracleComp.runWith_pure, List.filter_cons, decide_false, Bool.false_eq_true]
    · simp only [hadm, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
        ProbOracleComp.runWith_pure]
  have hfin := congrArg (PMF.map fun p => p.2.2.ok && (p.2.1.ok && p.1)) hsim
  simp only [PMF.map_comp, Function.comp_def, liftSt, Bool.true_and] at hfin
  simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using hfin.symm

private theorem cpa_hybrid_le_fin (H : ℕ → Game) (bound : Fin u → ℝ≥0)
    (hstep : ∀ j : Fin u, Game.advantage (H j.val) (H (j.val + 1)) = bound j) :
    Game.advantage (H 0) (H u) ≤ ∑ j : Fin u, bound j := by
  refine (Game.advantage_hybrid_le_sum H u).trans ?_
  rw [← Fin.sum_univ_eq_sum_range (fun k => Game.advantage (H k) (H (k + 1)))]
  exact Finset.sum_le_sum fun j _ => le_of_eq (hstep j)

/-- **Main Theorem (Multi-User SFrame `mu-IND$-CPA` Confidentiality)**:
under unique `(KID, CTR)` pairs, domain-separated key/salt labels `S.keyLabel j ≠ S.saltLabel j`,
uniform-preserving `S.toAeadKey` / `S.toSalt`, and injective salt-XOR nonce derivation `hNonceInj`,
the multi-user `mu-IND$-CPA` distinguishing advantage of any adversary `A` against RFC 9605 SFrame
is bounded by:
`∑ j : Fin u, PRF.advantage S.extract (sframeMuCpaToExtract ... j A) +`
`∑ j : Fin u, PRF.advantage S.expand (sframeMuCpaToExpand ... j A) +`
`∑ j : Fin u, baseIndDollarAdv S.baseAead sampleAeadKey sampleCt S.validMsg`
`  (sframeMuCpaToBaseAead ... j A)`. -/
theorem advantage_sframeMuIndDollar_le [DecidableEq CTR] [DecidableEq Nonce]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype ExtractLabel] [DecidableEq ExtractLabel]
    [Fintype PRK] [Nonempty PRK] [Fintype ExpandLabel] [DecidableEq ExpandLabel]
    [Fintype KeyOut] [Nonempty KeyOut] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hLabelNe : ∀ j : Fin u, S.keyLabel j ≠ S.saltLabel j)
    (hToKey : (PMF.uniformOfFintype KeyOut).map S.toAeadKey = PMF.uniformOfFintype AEADKey)
    (hToSalt : (PMF.uniformOfFintype KeyOut).map S.toSalt = PMF.uniformOfFintype Salt)
    (hNonceInj : ∀ s : Salt, Function.Injective (S.deriveNonce s))
    {sampleBaseKey : ProbComp BaseKey} {samplePRK : ProbComp PRK}
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (hPRK : ProbComp.eval samplePRK = PMF.uniformOfFintype PRK)
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (sampleCt : PT → ProbComp CT) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    Game.advantage
        (ProbComp.eval (sframeMuIndDollarReal S sampleBaseKey A))
        (ProbComp.eval (sframeMuIndDollarIdeal S sampleCt A)) ≤
      (∑ j : Fin u, PRF.advantage S.extract (sframeMuCpaToExtract S sampleBaseKey samplePRK j A)) +
      (∑ j : Fin u, PRF.advantage S.expand
        (sframeMuCpaToExpand S samplePRK sampleAeadKey sampleSalt j A)) +
      (∑ j : Fin u, baseIndDollarAdv S.baseAead sampleAeadKey sampleCt S.validMsg
        (sframeMuCpaToBaseAead S sampleAeadKey sampleSalt sampleCt j A)) := by
  have h1 := cpa_hybrid_le_fin (cpaExtractHybrid S A)
    (fun j => PRF.advantage S.extract (sframeMuCpaToExtract S sampleBaseKey samplePRK j A))
    fun j => by
      rw [PRF.advantage, eval_real_sframeMuCpaToExtract S hBase hPRK j A,
        eval_ideal_sframeMuCpaToExtract S hBase hPRK j A]
  have h2 := cpa_hybrid_le_fin (cpaExpandHybrid S A)
    (fun j => PRF.advantage S.expand
      (sframeMuCpaToExpand S samplePRK sampleAeadKey sampleSalt j A))
    fun j => by
      rw [PRF.advantage, eval_real_sframeMuCpaToExpand S hPRK hKey hSalt j A,
        eval_ideal_sframeMuCpaToExpand S j (hLabelNe j) hToKey hToSalt hPRK hKey hSalt A]
  have h3 := cpa_hybrid_le_fin (cpaAeadHybrid S sampleCt A)
    (fun j => baseIndDollarAdv S.baseAead sampleAeadKey sampleCt S.validMsg
      (sframeMuCpaToBaseAead S sampleAeadKey sampleSalt sampleCt j A))
    fun j => by
      rw [baseIndDollarAdv, eval_real_sframeMuCpaToBaseAead S hNonceInj hKey hSalt sampleCt j A,
        eval_ideal_sframeMuCpaToBaseAead S hNonceInj hKey hSalt sampleCt j A]
  rw [eval_sframeMuIndDollarReal_eq_hybrid_zero S hBase A, ← cpaAeadHybrid_u_eq_ideal S sampleCt A]
  have hchain :
      Game.advantage (cpaExtractHybrid S A 0) (cpaAeadHybrid S sampleCt A u) ≤
        Game.advantage (cpaExtractHybrid S A 0) (cpaExtractHybrid S A u) +
        Game.advantage (cpaExpandHybrid S A 0) (cpaExpandHybrid S A u) +
        Game.advantage (cpaAeadHybrid S sampleCt A 0) (cpaAeadHybrid S sampleCt A u) := by
    rw [← cpaExtractHybrid_u_eq_cpaExpandHybrid_zero S A,
      ← cpaExpandHybrid_u_eq_cpaAeadHybrid_zero S sampleCt A]
    have t1 := Game.advantage_triangle
      (cpaExtractHybrid S A 0) (cpaExtractHybrid S A u) (cpaAeadHybrid S sampleCt A u)
    have t2 := Game.advantage_triangle
      (cpaExtractHybrid S A u) (cpaExpandHybrid S A u) (cpaAeadHybrid S sampleCt A u)
    calc
      Game.advantage (cpaExtractHybrid S A 0) (cpaAeadHybrid S sampleCt A u)
        ≤ Game.advantage (cpaExtractHybrid S A 0) (cpaExtractHybrid S A u) +
            Game.advantage (cpaExtractHybrid S A u) (cpaAeadHybrid S sampleCt A u) := t1
      _ ≤ Game.advantage (cpaExtractHybrid S A 0) (cpaExtractHybrid S A u) +
            (Game.advantage (cpaExtractHybrid S A u) (cpaExpandHybrid S A u) +
              Game.advantage (cpaExpandHybrid S A u) (cpaAeadHybrid S sampleCt A u)) := by gcongr
      _ = _ := by ac_rfl
  exact hchain.trans (add_le_add (add_le_add h1 h2) h3)

end MultiUserConfidentiality

end Cslib.Crypto.Protocols.SFrame
