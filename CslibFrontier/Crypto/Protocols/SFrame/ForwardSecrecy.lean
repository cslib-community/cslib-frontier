/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SFrame.Confidentiality
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PMFSwap

/-!
# Forward Secrecy of RFC 9605 SFrame Epoch/KID Key Ratcheting

This module formalizes forward secrecy for RFC 9605 Section 5.1 symmetric epoch/KID key
ratcheting: starting from an initial uniform base key `base_key_0`, each epoch `e ∈ {0, …, E - 1}`
derives its per-epoch pseudorandom key `prk_e = extract base_key_e extractLabel`, its encryption
key `aead_key_e = toAeadKey (expand prk_e (keyLabel e))`, its salt
`salt_e = toSalt (expand prk_e (saltLabel e))`, and the next epoch's base key
`base_key_{e + 1} = toNextBaseKey (expand prk_e ratchetLabel)` using pairwise distinct domain
labels (`keyLabel e`, `saltLabel e`, `ratchetLabel`, verified for RFC 9605 in `Spec.lean` via
`sframeKeyLabel_ne_saltLabel`, `sframeKeyLabel_ne_ratchetLabel`, and
`sframeSaltLabel_ne_ratchetLabel`).

## Security model and scope

* **Post-compromise epoch-ratchet forward-secrecy game (`sframeRatchetFSReal`,
  `sframeRatchetFSIdeal`):** Models an adversary `A : BaseKey → MuIndDollarAdversary E CTR AAD PT
  CT` that **receives the compromised post-ratchet base key `base_key_E` as explicit input** (which
  suffices to derive all keys for epochs `≥ E`) and adaptively queries encryption across all past
  epochs `e : Fin E` under unique `(epoch, ctr)` pairs.
  - In `sframeRatchetFSReal`, `base_key_E` is the real `E`-times-ratcheted key from `base_key_0`,
    and past epochs `0, …, E - 1` encrypt with the real ratcheted `(aead_key_e, salt_e)`.
  - In `sframeRatchetFSIdeal`, `base_key_E` is an independent fresh uniform `BaseKey`, and all
    past-epoch ciphertexts are replaced by independent draws from `sampleCt`.
* **`E`-step chain-decoupling hybrid:** At epoch `j : Fin E`, replacing `extract base_key_j` with a
  uniform `prk_j` (`1`-query Extract PRF reduction `sframeRatchetToExtract`) and then replacing
  `expand prk_j` at the three pairwise distinct labels `(keyLabel j, saltLabel j, ratchetLabel)`
  with independent uniform `(aead_key_j, salt_j, base_key_{j + 1})` (`3`-query Expand PRF reduction
  `sframeRatchetToExpand`) decouples epoch `j` from the downstream chain `(j + 1, …, E)` and from
  the compromised key `base_key_E`. After `E` steps, all past-epoch keys and `base_key_E` are
  jointly independent and uniform, and `sframeRatchetToBaseAead` reduces the remaining `E` epochs
  to single-user `baseIndDollarAdv` (`NonceCipher` `IND$-CPA`).
* **Fair-coin sampler parameterization:** All three explicit reductions (`sframeRatchetToExtract`,
  `sframeRatchetToExpand`, `sframeRatchetToBaseAead`) take explicit `ProbComp` samplers for direct
  strict oracle-PPT certification in `PolyTime.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.SFrame.SFrameRatchetScheme`: extends `SFrameAeadScheme` with
  `ratchetLabel` and `toNextBaseKey`.
* `Cslib.Crypto.Protocols.SFrame.ratchetStep`, `Cslib.Crypto.Protocols.SFrame.ratchetFrom`:
  deterministic single-step and iterated base-key ratchet chain.
* `Cslib.Crypto.Protocols.SFrame.sframeRatchetFSReal`,
  `Cslib.Crypto.Protocols.SFrame.sframeRatchetFSIdeal`: epoch-ratchet forward-secrecy games.
* `Cslib.Crypto.Protocols.SFrame.sframeRatchetToExtract`,
  `Cslib.Crypto.Protocols.SFrame.sframeRatchetToExpand`,
  `Cslib.Crypto.Protocols.SFrame.sframeRatchetToBaseAead`: explicit per-epoch hybrid reductions.

## Main results

* `Cslib.Crypto.Protocols.SFrame.uniformOfFintype_eval_triple`: evaluating a uniform random
  function at three pairwise distinct points yields three independent uniform outputs.
* `Cslib.Crypto.Protocols.SFrame.ratchetFrom_self`,
  `Cslib.Crypto.Protocols.SFrame.ratchetFrom_succ`: exact base and step equations for the ratchet
  chain.
* `Cslib.Crypto.Protocols.SFrame.isQueryBounded_sframeRatchetToExtract`,
  `Cslib.Crypto.Protocols.SFrame.isQueryBounded_sframeRatchetToExpand`,
  `Cslib.Crypto.Protocols.SFrame.isQueryBounded_sframeRatchetToBaseAead`: exact query bounds (`1`,
  `3`, and `q`).
* `Cslib.Crypto.Protocols.SFrame.advantage_sframeRatchetFS_le`: concrete forward-secrecy bound
  `∑ j, Adv_Extract + ∑ j, Adv_Expand + ∑ j, Adv_{IND$-CPA}(baseAead)`.

## References

* E. Omara, J. Uberti, S. G. Murillo, R. Barnes, and Y. Fablet, *Secure Frame (SFrame):
  Lightweight Authenticated Encryption for Real-Time Media*, IETF RFC 9605, August 2024, Sections
  4.4.2 and 5.1 (primary text verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 4.4 and 9.5.
-/

public section

namespace Cslib.Crypto.Protocols.SFrame

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ## 1. Three-Point Distinct Uniform Function Evaluation -/

/-- Evaluating a uniformly random function `D → R` at three pairwise distinct points `x, y, z`
yields three independent uniform draws in `R × R × R`. -/
theorem uniformOfFintype_eval_triple {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {x y z : D} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (PMF.uniformOfFintype (D → R)).map (fun f => (f x, f y, f z)) =
      PMF.uniformOfFintype (R × R × R) := by
  let e : (D → R) ≃ (R × R × R) × ({d : D // d ≠ x ∧ d ≠ y ∧ d ≠ z} → R) :=
    { toFun := fun f => ((f x, f y, f z), fun d => f d.val)
      invFun := fun p d =>
        if hx : d = x then p.1.1
        else if hy : d = y then p.1.2.1
        else if hz : d = z then p.1.2.2
        else p.2 ⟨d, hx, hy, hz⟩
      left_inv := fun f => funext fun d => by
        by_cases hx : d = x
        · simp [hx]
        · by_cases hy : d = y
          · subst hy
            simp [hx]
          · by_cases hz : d = z
            · subst hz
              simp [hx, hy]
            · simp [hx, hy, hz]
      right_inv := fun p => by
        refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (funext fun d => ?_)
        · simp
        · simp [hxy.symm]
        · simp [hxz.symm, hyz.symm]
        · simp [d.property.1, d.property.2.1, d.property.2.2] }
  have hmap : (PMF.uniformOfFintype (D → R)).map (fun f => (f x, f y, f z)) =
      ((PMF.uniformOfFintype (D → R)).map e).map Prod.fst := by
    rw [PMF.map_comp]
    rfl
  rw [hmap, PMF.uniformOfFintype_map_equiv e, ← PMF.uniformOfFintype_prod]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.bind_const]
  exact PMF.bind_pure _

/-! ## 2. Epoch-Ratchet SFrame Scheme and Forward-Secrecy Games -/

/-- RFC 9605 Section 5.1 epoch-ratcheting SFrame scheme over `E` epochs, extending
`SFrameAeadScheme` with the ratchet domain label `"SFrame 1.0 Ratchet"` and next-base-key
projection `toNextBaseKey`. -/
structure SFrameRatchetScheme (E : ℕ)
    (BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce AAD PT CT : Type) where
  /-- Underlying `E`-epoch SFrame AEAD scheme (extract, expand, per-epoch key/salt labels,
  salt-XOR nonce, and base `NonceCipher`). -/
  aead : SFrameAeadScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
    AAD PT CT
  /-- Ratchet expansion label (RFC 9605 Section 5.1 `"SFrame 1.0 Ratchet"`). -/
  ratchetLabel : ExpandLabel
  /-- Extract the next epoch's `BaseKey` from expanded ratchet output. -/
  toNextBaseKey : KeyOut → BaseKey

section RatchetForwardSecrecy

variable {E : ℕ}
variable {BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce AAD PT CT : Type}

/-- Single RFC 9605 Section 5.1 key-ratchet step
`base_key_{e+1} = toNextBaseKey (expand (extract base_key_e extractLabel) ratchetLabel)`. -/
@[expose] def ratchetStep
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (bk : BaseKey) : BaseKey :=
  S.toNextBaseKey (S.aead.expand (S.aead.extract bk S.aead.extractLabel) S.ratchetLabel)

/-- Base key at epoch `i` obtained by starting from `bk` at epoch `k` and applying `ratchetStep`
`i - k` times. -/
@[expose] def ratchetFrom
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (k : ℕ) (bk : BaseKey) (i : ℕ) : BaseKey :=
  (ratchetStep S)^[i - k] bk

/-- Starting a ratchet chain at epoch `k` with `bk` leaves epoch `k` equal to `bk`. -/
@[simp, scoped grind =]
theorem ratchetFrom_self
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (k : ℕ) (bk : BaseKey) :
    ratchetFrom S k bk k = bk := by
  simp [ratchetFrom]

/-- Advancing a ratchet chain one step from `k` to `k + 1` replaces `bk` by `ratchetStep S bk` for
every epoch `i > k`. -/
theorem ratchetFrom_succ
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {k i : ℕ} (hki : k < i) (bk : BaseKey) :
    ratchetFrom S k bk i = ratchetFrom S (k + 1) (ratchetStep S bk) i := by
  have hsub : i - k = (i - (k + 1)) + 1 := by omega
  simp only [ratchetFrom, hsub, Function.iterate_succ_apply]

/-- Derive an epoch's `(aeadKey, salt)` from its base key `bk` and epoch index `i : Fin E`. -/
@[expose] def epochAeadKey
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (i : Fin E) (bk : BaseKey) : AEADKey :=
  S.aead.toAeadKey (S.aead.expand (S.aead.extract bk S.aead.extractLabel) (S.aead.keyLabel i))

/-- Derive an epoch's salt from its base key `bk` and epoch index `i : Fin E`. -/
@[expose] def epochSalt
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (i : Fin E) (bk : BaseKey) : Salt :=
  S.aead.toSalt (S.aead.expand (S.aead.extract bk S.aead.extractLabel) (S.aead.saltLabel i))

/-- **Real-world RFC 9605 epoch-ratchet forward-secrecy game**:
samples initial `base_key_0 ← sampleBaseKey`, derives all past-epoch keys `0, …, E - 1` along the
ratchet chain together with the **compromised post-ratchet base key `base_key_E`**, gives
`base_key_E` to `A`, and answers `A`'s adaptive encryption queries across epochs `0, …, E - 1`. -/
@[expose] def sframeRatchetFSReal [DecidableEq CTR]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleBaseKey : ProbComp BaseKey)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) : ProbComp Bool := do
  let baseKey₀ ← sampleBaseKey
  let aeadKeys : Fin E → AEADKey := fun i => epochAeadKey S i (ratchetFrom S 0 baseKey₀ i.val)
  let salts : Fin E → Salt := fun i => epochSalt S i (ratchetFrom S 0 baseKey₀ i.val)
  let compromisedBaseKey : BaseKey := ratchetFrom S 0 baseKey₀ E
  sframeMuRealRunWith S.aead aeadKeys salts (A compromisedBaseKey)

/-- **Ideal-world RFC 9605 epoch-ratchet forward-secrecy game**:
gives `A` an independent fresh uniform `compromisedBaseKey ← sampleBaseKey` and answers every
admissible unique-`(epoch, ctr)` past-epoch query with a fresh ciphertext from `sampleCt`. -/
@[expose] def sframeRatchetFSIdeal [DecidableEq CTR]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleBaseKey : ProbComp BaseKey) (sampleCt : PT → ProbComp CT)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) : ProbComp Bool := do
  let compromisedBaseKey ← sampleBaseKey
  sframeMuIndDollarIdeal S.aead sampleCt (A compromisedBaseKey)

/-! ## 3. Explicit Fair-Coin-Compatible Per-Epoch Hybrid Reductions -/

/-- **Epoch-`j` `Extract` PRF reduction**: replaces epoch `j`'s `extract base_key_j extractLabel`
with `1` external `Extract` PRF query, sampling independent `(aeadKey, salt)` for epochs `< j`,
expanding epoch `j`'s key/salt/next-base-key from the returned `prkJ`, and continuing the real
ratchet chain from epoch `j + 1` up to the compromised key `base_key_E`. -/
@[expose] def sframeRatchetToExtract [DecidableEq CTR]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleAeadKey : ProbComp AEADKey) (sampleSalt : ProbComp Salt) (j : Fin E)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ProbOracleComp (fun _ : ExtractLabel => PRK) Bool := do
  let aeadKeys ← ProbOracleComp.sample (OracleComp.replicateFin E sampleAeadKey)
  let salts ← ProbOracleComp.sample (OracleComp.replicateFin E sampleSalt)
  let prkJ ← ProbOracleComp.query (spec := fun _ : ExtractLabel => PRK) S.aead.extractLabel
  let nextBase := S.toNextBaseKey (S.aead.expand prkJ S.ratchetLabel)
  let effKeys : Fin E → AEADKey := fun i =>
    if i.val < j.val then aeadKeys i
    else if i = j then S.aead.toAeadKey (S.aead.expand prkJ (S.aead.keyLabel j))
    else epochAeadKey S i (ratchetFrom S (j.val + 1) nextBase i.val)
  let effSalts : Fin E → Salt := fun i =>
    if i.val < j.val then salts i
    else if i = j then S.aead.toSalt (S.aead.expand prkJ (S.aead.saltLabel j))
    else epochSalt S i (ratchetFrom S (j.val + 1) nextBase i.val)
  let finalBase := ratchetFrom S (j.val + 1) nextBase E
  ProbOracleComp.sample (sframeMuRealRunWith S.aead effKeys effSalts (A finalBase))

/-- `sframeRatchetToExtract` makes at most `1` external `Extract` PRF query. -/
theorem isQueryBounded_sframeRatchetToExtract [DecidableEq CTR]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleAeadKey : ProbComp AEADKey) (sampleSalt : ProbComp Salt) (j : Fin E)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    (sframeRatchetToExtract S sampleAeadKey sampleSalt j A).IsQueryBounded 1 := by
  unfold sframeRatchetToExtract
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun _ =>
      (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query S.aead.extractLabel)
        fun _ => ProbOracleComp.IsQueryBounded.sample _).mono (by omega)

/-- **Epoch-`j` `Expand` PRF reduction**: replaces epoch `j`'s three `expand prk_j` evaluations
(`keyLabel j`, `saltLabel j`, `ratchetLabel`) with `3` external `Expand` PRF queries, continuing
the real ratchet chain from epoch `j + 1` up to `base_key_E`. -/
@[expose] def sframeRatchetToExpand [DecidableEq CTR]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleAeadKey : ProbComp AEADKey) (sampleSalt : ProbComp Salt) (j : Fin E)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ProbOracleComp (fun _ : ExpandLabel => KeyOut) Bool := do
  let aeadKeys ← ProbOracleComp.sample (OracleComp.replicateFin E sampleAeadKey)
  let salts ← ProbOracleComp.sample (OracleComp.replicateFin E sampleSalt)
  let kOut ← ProbOracleComp.query (spec := fun _ : ExpandLabel => KeyOut) (S.aead.keyLabel j)
  let sOut ← ProbOracleComp.query (spec := fun _ : ExpandLabel => KeyOut) (S.aead.saltLabel j)
  let rOut ← ProbOracleComp.query (spec := fun _ : ExpandLabel => KeyOut) S.ratchetLabel
  let nextBase := S.toNextBaseKey rOut
  let effKeys : Fin E → AEADKey := fun i =>
    if i.val < j.val then aeadKeys i
    else if i = j then S.aead.toAeadKey kOut
    else epochAeadKey S i (ratchetFrom S (j.val + 1) nextBase i.val)
  let effSalts : Fin E → Salt := fun i =>
    if i.val < j.val then salts i
    else if i = j then S.aead.toSalt sOut
    else epochSalt S i (ratchetFrom S (j.val + 1) nextBase i.val)
  let finalBase := ratchetFrom S (j.val + 1) nextBase E
  ProbOracleComp.sample (sframeMuRealRunWith S.aead effKeys effSalts (A finalBase))

/-- `sframeRatchetToExpand` makes at most `3` external `Expand` PRF queries. -/
theorem isQueryBounded_sframeRatchetToExpand [DecidableEq CTR]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleAeadKey : ProbComp AEADKey) (sampleSalt : ProbComp Salt) (j : Fin E)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    (sframeRatchetToExpand S sampleAeadKey sampleSalt j A).IsQueryBounded 3 := by
  unfold sframeRatchetToExpand
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun _ =>
      (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query (S.aead.keyLabel j))
        fun _ => OracleComp.IsCostBounded.bind
          (ProbOracleComp.IsQueryBounded.query (S.aead.saltLabel j))
          fun _ => OracleComp.IsCostBounded.bind
            (ProbOracleComp.IsQueryBounded.query S.ratchetLabel) fun _ =>
              ProbOracleComp.IsQueryBounded.sample _).mono (by omega)

/-- **Epoch-`j` base-AEAD `IND$-CPA` reduction**: samples an independent compromised base key
`finalBase ← sampleBaseKey` and delegates epoch `j`'s encryptions to `sframeMuCpaToBaseAead`. -/
@[expose] def sframeRatchetToBaseAead [DecidableEq CTR]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleBaseKey : ProbComp BaseKey) (sampleAeadKey : ProbComp AEADKey)
    (sampleSalt : ProbComp Salt) (sampleCt : PT → ProbComp CT) (j : Fin E)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ProbOracleComp (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT) Bool := do
  let finalBase ← ProbOracleComp.sample sampleBaseKey
  sframeMuCpaToBaseAead S.aead sampleAeadKey sampleSalt sampleCt j (A finalBase)

/-- `sframeRatchetToBaseAead` preserves external query budgets `1:1`. -/
theorem isQueryBounded_sframeRatchetToBaseAead [DecidableEq CTR]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleBaseKey : ProbComp BaseKey) (sampleAeadKey : ProbComp AEADKey)
    (sampleSalt : ProbComp Salt) (sampleCt : PT → ProbComp CT) (j : Fin E)
    {A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT} {q : ℕ}
    (hQ : ∀ bk, (A bk).IsQueryBounded q) :
    (sframeRatchetToBaseAead S sampleBaseKey sampleAeadKey sampleSalt sampleCt j A).IsQueryBounded
      q := by
  unfold sframeRatchetToBaseAead
  refine ProbOracleComp.isCostBounded_sample_bind fun bk =>
    isQueryBounded_sframeMuCpaToBaseAead S.aead sampleAeadKey sampleSalt sampleCt j (hQ bk)

/-! ## 4. Chain-Decoupling Hybrid Proofs and Main Forward-Secrecy Bound -/

private noncomputable def ratchetChainHybrid [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) (k : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin E → AEADKey)).bind fun aeadKeys =>
    (PMF.uniformOfFintype (Fin E → Salt)).bind fun salts =>
      (PMF.uniformOfFintype BaseKey).bind fun curBase =>
        let effKeys : Fin E → AEADKey := fun i =>
          if i.val < k then aeadKeys i else epochAeadKey S i (ratchetFrom S k curBase i.val)
        let effSalts : Fin E → Salt := fun i =>
          if i.val < k then salts i else epochSalt S i (ratchetFrom S k curBase i.val)
        let finalBase := ratchetFrom S k curBase E
        ProbComp.eval (sframeMuRealRunWith S.aead effKeys effSalts (A finalBase))

private noncomputable def ratchetMidHybrid [DecidableEq CTR]
    [Fintype PRK] [Nonempty PRK] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) (j : Fin E) : Game :=
  (PMF.uniformOfFintype (Fin E → AEADKey)).bind fun aeadKeys =>
    (PMF.uniformOfFintype (Fin E → Salt)).bind fun salts =>
      (PMF.uniformOfFintype PRK).bind fun prkJ =>
        let nextBase := S.toNextBaseKey (S.aead.expand prkJ S.ratchetLabel)
        let effKeys : Fin E → AEADKey := fun i =>
          if i.val < j.val then aeadKeys i
          else if i = j then S.aead.toAeadKey (S.aead.expand prkJ (S.aead.keyLabel j))
          else epochAeadKey S i (ratchetFrom S (j.val + 1) nextBase i.val)
        let effSalts : Fin E → Salt := fun i =>
          if i.val < j.val then salts i
          else if i = j then S.aead.toSalt (S.aead.expand prkJ (S.aead.saltLabel j))
          else epochSalt S i (ratchetFrom S (j.val + 1) nextBase i.val)
        let finalBase := ratchetFrom S (j.val + 1) nextBase E
        ProbComp.eval (sframeMuRealRunWith S.aead effKeys effSalts (A finalBase))

private theorem eval_sframeRatchetFSReal_eq_chainHybrid_zero [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {sampleBaseKey : ProbComp BaseKey}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ProbComp.eval (sframeRatchetFSReal S sampleBaseKey A) = ratchetChainHybrid S A 0 := by
  simp only [sframeRatchetFSReal, ratchetChainHybrid, ProbComp.eval_bind, hBase, Nat.not_lt_zero,
    ↓reduceIte, PMF.bind_const]

private theorem eval_real_sframeRatchetToExtract [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey]
    [Fintype AEADKey] [Nonempty AEADKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (j : Fin E) (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ProbComp.eval
        (PRF.realExperiment S.aead.extract
          (sframeRatchetToExtract S sampleAeadKey sampleSalt j A)) =
      ratchetChainHybrid S A j.val := by
  simp only [PRF.realExperiment, sframeRatchetToExtract, ratchetChainHybrid, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, pure_bind, eval_replicateFin_uniform hKey,
    eval_replicateFin_uniform hSalt]
  pmf_swap with aeadKeys salts curBase
  have hfin : ratchetFrom S (j.val + 1) (ratchetStep S curBase) E =
      ratchetFrom S j.val curBase E := (ratchetFrom_succ S j.isLt curBase).symm
  have hk :
      (fun i : Fin E =>
        if i.val < j.val then aeadKeys i
        else if i = j then
          S.aead.toAeadKey (S.aead.expand (S.aead.extract curBase S.aead.extractLabel)
            (S.aead.keyLabel j))
        else epochAeadKey S i (ratchetFrom S (j.val + 1) (ratchetStep S curBase) i.val)) =
      fun i : Fin E =>
        if i.val < j.val then aeadKeys i
        else epochAeadKey S i (ratchetFrom S j.val curBase i.val) := by
    funext i
    by_cases hlt : i.val < j.val
    · simp [hlt]
    · by_cases heq : i = j
      · subst heq
        simp [epochAeadKey]
      · have hgt : j.val < i.val := by
          have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
          omega
        simp [hlt, heq, ratchetFrom_succ S hgt curBase]
  have hs :
      (fun i : Fin E =>
        if i.val < j.val then salts i
        else if i = j then
          S.aead.toSalt (S.aead.expand (S.aead.extract curBase S.aead.extractLabel)
            (S.aead.saltLabel j))
        else epochSalt S i (ratchetFrom S (j.val + 1) (ratchetStep S curBase) i.val)) =
      fun i : Fin E =>
        if i.val < j.val then salts i
        else epochSalt S i (ratchetFrom S j.val curBase i.val) := by
    funext i
    by_cases hlt : i.val < j.val
    · simp [hlt]
    · by_cases heq : i = j
      · subst heq
        simp [epochSalt]
      · have hgt : j.val < i.val := by
          have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
          omega
        simp [hlt, heq, ratchetFrom_succ S hgt curBase]
  change ProbComp.eval (sframeMuRealRunWith S.aead
    (fun i : Fin E =>
      if i.val < j.val then aeadKeys i
      else if i = j then
        S.aead.toAeadKey (S.aead.expand (S.aead.extract curBase S.aead.extractLabel)
          (S.aead.keyLabel j))
      else epochAeadKey S i (ratchetFrom S (j.val + 1) (ratchetStep S curBase) i.val))
    (fun i : Fin E =>
      if i.val < j.val then salts i
      else if i = j then
        S.aead.toSalt (S.aead.expand (S.aead.extract curBase S.aead.extractLabel)
          (S.aead.saltLabel j))
      else epochSalt S i (ratchetFrom S (j.val + 1) (ratchetStep S curBase) i.val))
    (A (ratchetFrom S (j.val + 1) (ratchetStep S curBase) E))) = _
  rw [hk, hs, hfin]

private theorem eval_ideal_sframeRatchetToExtract [DecidableEq CTR]
    [Fintype ExtractLabel] [DecidableEq ExtractLabel] [Fintype PRK] [Nonempty PRK]
    [Fintype AEADKey] [Nonempty AEADKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (j : Fin E) (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ProbComp.eval (PRF.idealExperiment (sframeRatchetToExtract S sampleAeadKey sampleSalt j A)) =
      ratchetMidHybrid S A j := by
  simp only [PRF.idealExperiment, sframeRatchetToExtract, ratchetMidHybrid, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, pure_bind, eval_replicateFin_uniform hKey,
    eval_replicateFin_uniform hSalt]
  let body : PRK → PMF Bool := fun prkJ =>
    (PMF.uniformOfFintype (Fin E → AEADKey)).bind fun aeadKeys =>
      (PMF.uniformOfFintype (Fin E → Salt)).bind fun salts =>
        let nextBase := S.toNextBaseKey (S.aead.expand prkJ S.ratchetLabel)
        let effKeys : Fin E → AEADKey := fun i =>
          if i.val < j.val then aeadKeys i
          else if i = j then S.aead.toAeadKey (S.aead.expand prkJ (S.aead.keyLabel j))
          else epochAeadKey S i (ratchetFrom S (j.val + 1) nextBase i.val)
        let effSalts : Fin E → Salt := fun i =>
          if i.val < j.val then salts i
          else if i = j then S.aead.toSalt (S.aead.expand prkJ (S.aead.saltLabel j))
          else epochSalt S i (ratchetFrom S (j.val + 1) nextBase i.val)
        ProbComp.eval (sframeMuRealRunWith S.aead effKeys effSalts
          (A (ratchetFrom S (j.val + 1) nextBase E)))
  have hpush :
      (PMF.uniformOfFintype (ExtractLabel → PRK)).bind (fun f => body (f S.aead.extractLabel)) =
        (PMF.uniformOfFintype PRK).bind body := by
    rw [← uniformOfFintype_eval_single (R := PRK) S.aead.extractLabel, PMF.bind_map]
    rfl
  change (PMF.uniformOfFintype (ExtractLabel → PRK)).bind
    (fun f => body (f S.aead.extractLabel)) = _
  rw [hpush]
  dsimp only [body]
  pmf_swap with aeadKeys salts prkJ
  rfl

private theorem eval_real_sframeRatchetToExpand [DecidableEq CTR]
    [Fintype PRK] [Nonempty PRK] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (j : Fin E) (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ProbComp.eval
        (PRF.realExperiment S.aead.expand (sframeRatchetToExpand S sampleAeadKey sampleSalt j A)) =
      ratchetMidHybrid S A j := by
  simp only [PRF.realExperiment, sframeRatchetToExpand, ratchetMidHybrid, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, pure_bind, eval_replicateFin_uniform hKey,
    eval_replicateFin_uniform hSalt]
  pmf_swap with aeadKeys salts prkJ
  rfl

private theorem eval_ideal_sframeRatchetToExpand [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype ExpandLabel] [DecidableEq ExpandLabel]
    [Fintype KeyOut] [Nonempty KeyOut] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (j : Fin E)
    (hKeySalt : S.aead.keyLabel j ≠ S.aead.saltLabel j)
    (hKeyRatchet : S.aead.keyLabel j ≠ S.ratchetLabel)
    (hSaltRatchet : S.aead.saltLabel j ≠ S.ratchetLabel)
    (hToKey : (PMF.uniformOfFintype KeyOut).map S.aead.toAeadKey = PMF.uniformOfFintype AEADKey)
    (hToSalt : (PMF.uniformOfFintype KeyOut).map S.aead.toSalt = PMF.uniformOfFintype Salt)
    (hToNext : (PMF.uniformOfFintype KeyOut).map S.toNextBaseKey = PMF.uniformOfFintype BaseKey)
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ProbComp.eval (PRF.idealExperiment (sframeRatchetToExpand S sampleAeadKey sampleSalt j A)) =
      ratchetChainHybrid S A (j.val + 1) := by
  simp only [PRF.idealExperiment, sframeRatchetToExpand, ratchetChainHybrid, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, pure_bind, eval_replicateFin_uniform hKey,
    eval_replicateFin_uniform hSalt]
  have htriple :
      (PMF.uniformOfFintype (ExpandLabel → KeyOut)).map
        (fun f =>
          (S.aead.toAeadKey (f (S.aead.keyLabel j)),
           S.aead.toSalt (f (S.aead.saltLabel j)),
           S.toNextBaseKey (f S.ratchetLabel))) =
      (PMF.uniformOfFintype AEADKey).bind fun ek =>
        (PMF.uniformOfFintype Salt).bind fun s =>
          (PMF.uniformOfFintype BaseKey).map fun nb => (ek, s, nb) := by
    have h1 :
        (PMF.uniformOfFintype (ExpandLabel → KeyOut)).map
          (fun f =>
            (S.aead.toAeadKey (f (S.aead.keyLabel j)),
             S.aead.toSalt (f (S.aead.saltLabel j)),
             S.toNextBaseKey (f S.ratchetLabel))) =
        ((PMF.uniformOfFintype (ExpandLabel → KeyOut)).map
          (fun f => (f (S.aead.keyLabel j), f (S.aead.saltLabel j), f S.ratchetLabel))).map
            (Prod.map S.aead.toAeadKey (Prod.map S.aead.toSalt S.toNextBaseKey)) := by
      rw [PMF.map_comp]
      rfl
    rw [h1, uniformOfFintype_eval_triple hKeySalt hKeyRatchet hSaltRatchet,
      uniformOfFintype_map_prodMap hToKey (uniformOfFintype_map_prodMap hToSalt hToNext),
      ← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  let body : AEADKey × Salt × BaseKey → PMF Bool := fun p =>
    (PMF.uniformOfFintype (Fin E → AEADKey)).bind fun aeadKeys =>
      (PMF.uniformOfFintype (Fin E → Salt)).bind fun salts =>
        let effKeys : Fin E → AEADKey := fun i =>
          if i.val < j.val then aeadKeys i else if i = j then p.1
          else epochAeadKey S i (ratchetFrom S (j.val + 1) p.2.2 i.val)
        let effSalts : Fin E → Salt := fun i =>
          if i.val < j.val then salts i else if i = j then p.2.1
          else epochSalt S i (ratchetFrom S (j.val + 1) p.2.2 i.val)
        ProbComp.eval (sframeMuRealRunWith S.aead effKeys effSalts
          (A (ratchetFrom S (j.val + 1) p.2.2 E)))
  have hpush :
      (PMF.uniformOfFintype (ExpandLabel → KeyOut)).bind
        (fun f => body (S.aead.toAeadKey (f (S.aead.keyLabel j)),
          S.aead.toSalt (f (S.aead.saltLabel j)), S.toNextBaseKey (f S.ratchetLabel))) =
      (PMF.uniformOfFintype AEADKey).bind fun ek =>
        (PMF.uniformOfFintype Salt).bind fun s =>
          (PMF.uniformOfFintype BaseKey).bind fun nb => body (ek, s, nb) := by
    have hcomp := congrArg (fun μ => μ.bind body) htriple
    simpa only [PMF.bind_map, PMF.bind_bind, Function.comp_def] using hcomp
  change (PMF.uniformOfFintype (ExpandLabel → KeyOut)).bind
    (fun f => body (S.aead.toAeadKey (f (S.aead.keyLabel j)),
      S.aead.toSalt (f (S.aead.saltLabel j)), S.toNextBaseKey (f S.ratchetLabel))) = _
  rw [hpush]
  dsimp only [body]
  conv_rhs =>
    rw [PMF.bind_uniformOfFintype_update j]
    enter [2, ek, 2, aeadKeys]
    rw [PMF.bind_uniformOfFintype_update j]
  pmf_swap with ek aeadKeys s salts nb
  have hstep {α : Type} (v : α) (arr other : Fin E → α) :
      (fun i : Fin E => if i.val < j.val then arr i else if i = j then v else other i) =
      fun i : Fin E => if i.val < j.val + 1 then Function.update arr j v i else other i := by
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
  simp only [hstep]

private noncomputable def ratchetAeadHybrid [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleCt : PT → ProbComp CT)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) (j : ℕ) : Game :=
  (PMF.uniformOfFintype BaseKey).bind fun finalBase =>
    cpaAeadHybrid S.aead sampleCt (A finalBase) j

private theorem ratchetChainHybrid_E_eq_aeadHybrid_zero [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleCt : PT → ProbComp CT) (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ratchetChainHybrid S A E = ratchetAeadHybrid S sampleCt A 0 := by
  simp only [ratchetChainHybrid, ratchetAeadHybrid, cpaAeadHybrid_zero_eq, Fin.is_lt, ↓reduceIte,
    ratchetFrom_self]
  pmf_swap with finalBase aeadKeys salts
  rfl

private theorem ratchetAeadHybrid_E_eq_ideal [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {sampleBaseKey : ProbComp BaseKey}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (sampleCt : PT → ProbComp CT) (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ratchetAeadHybrid S sampleCt A E =
      ProbComp.eval (sframeRatchetFSIdeal S sampleBaseKey sampleCt A) := by
  simp only [ratchetAeadHybrid, sframeRatchetFSIdeal, ProbComp.eval_bind, hBase,
    cpaAeadHybrid_u_eq_ideal]

private theorem eval_real_sframeRatchetToBaseAead [DecidableEq CTR] [DecidableEq Nonce]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hNonceInj : ∀ s : Salt, Function.Injective (S.aead.deriveNonce s))
    {sampleBaseKey : ProbComp BaseKey} {sampleAeadKey : ProbComp AEADKey}
    {sampleSalt : ProbComp Salt}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (sampleCt : PT → ProbComp CT) (j : Fin E)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ProbComp.eval (baseIndDollarReal S.aead.baseAead sampleAeadKey S.aead.validMsg
        (sframeRatchetToBaseAead S sampleBaseKey sampleAeadKey sampleSalt sampleCt j A)) =
      ratchetAeadHybrid S sampleCt A j.val := by
  have hcomm :
      ProbComp.eval (baseIndDollarReal S.aead.baseAead sampleAeadKey S.aead.validMsg
        (sframeRatchetToBaseAead S sampleBaseKey sampleAeadKey sampleSalt sampleCt j A)) =
      (PMF.uniformOfFintype BaseKey).bind fun finalBase =>
        ProbComp.eval (baseIndDollarReal S.aead.baseAead sampleAeadKey S.aead.validMsg
          (sframeMuCpaToBaseAead S.aead sampleAeadKey sampleSalt sampleCt j (A finalBase))) := by
    simp only [baseIndDollarReal, sframeRatchetToBaseAead, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      hBase, PMF.bind_map, PMF.bind_bind, Function.comp_def]
    pmf_swap with finalBase k
    rfl
  rw [hcomm]
  refine congrArg (PMF.bind _) (funext fun finalBase => ?_)
  exact eval_real_sframeMuCpaToBaseAead S.aead hNonceInj hKey hSalt sampleCt j (A finalBase)

private theorem eval_ideal_sframeRatchetToBaseAead [DecidableEq CTR] [DecidableEq Nonce]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hNonceInj : ∀ s : Salt, Function.Injective (S.aead.deriveNonce s))
    {sampleBaseKey : ProbComp BaseKey} {sampleAeadKey : ProbComp AEADKey}
    {sampleSalt : ProbComp Salt}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (sampleCt : PT → ProbComp CT) (j : Fin E)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ProbComp.eval (baseIndDollarIdeal sampleCt S.aead.validMsg
        (sframeRatchetToBaseAead S sampleBaseKey sampleAeadKey sampleSalt sampleCt j A)) =
      ratchetAeadHybrid S sampleCt A (j.val + 1) := by
  have hcomm :
      ProbComp.eval (baseIndDollarIdeal sampleCt S.aead.validMsg
        (sframeRatchetToBaseAead S sampleBaseKey sampleAeadKey sampleSalt sampleCt j A)) =
      (PMF.uniformOfFintype BaseKey).bind fun finalBase =>
        ProbComp.eval (baseIndDollarIdeal sampleCt S.aead.validMsg
          (sframeMuCpaToBaseAead S.aead sampleAeadKey sampleSalt sampleCt j (A finalBase))) := by
    simp only [baseIndDollarIdeal, sframeRatchetToBaseAead, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      hBase, PMF.bind_map, PMF.bind_bind, Function.comp_def]
  rw [hcomm]
  refine congrArg (PMF.bind _) (funext fun finalBase => ?_)
  exact eval_ideal_sframeMuCpaToBaseAead S.aead hNonceInj hKey hSalt sampleCt j (A finalBase)

/-- **Main Theorem (Forward Secrecy of RFC 9605 Epoch/KID Key Ratcheting)**:
even when the adversary receives the compromised post-ratchet base key `base_key_E` at epoch `E`,
under pairwise distinct per-epoch key/salt/ratchet labels (`keyLabel j`, `saltLabel j`,
`ratchetLabel`), uniform-preserving `toAeadKey`/`toSalt`/`toNextBaseKey`, and injective salt-XOR
nonces `hNonceInj`, the distinguishing advantage between real ratcheted past-epoch ciphertexts
(jointly with the real `base_key_E`) and random past-epoch ciphertexts (jointly with an independent
uniform `base_key_E`) is bounded by:
`∑ j : Fin E, PRF.advantage S.aead.extract (sframeRatchetToExtract ... j A) +`
`∑ j : Fin E, PRF.advantage S.aead.expand (sframeRatchetToExpand ... j A) +`
`∑ j : Fin E, baseIndDollarAdv S.aead.baseAead sampleAeadKey sampleCt S.aead.validMsg`
`  (sframeRatchetToBaseAead ... j A)`. -/
theorem advantage_sframeRatchetFS_le [DecidableEq CTR] [DecidableEq Nonce]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype ExtractLabel] [DecidableEq ExtractLabel]
    [Fintype PRK] [Nonempty PRK] [Fintype ExpandLabel] [DecidableEq ExpandLabel]
    [Fintype KeyOut] [Nonempty KeyOut] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hKeySalt : ∀ j : Fin E, S.aead.keyLabel j ≠ S.aead.saltLabel j)
    (hKeyRatchet : ∀ j : Fin E, S.aead.keyLabel j ≠ S.ratchetLabel)
    (hSaltRatchet : ∀ j : Fin E, S.aead.saltLabel j ≠ S.ratchetLabel)
    (hToKey : (PMF.uniformOfFintype KeyOut).map S.aead.toAeadKey = PMF.uniformOfFintype AEADKey)
    (hToSalt : (PMF.uniformOfFintype KeyOut).map S.aead.toSalt = PMF.uniformOfFintype Salt)
    (hToNext : (PMF.uniformOfFintype KeyOut).map S.toNextBaseKey = PMF.uniformOfFintype BaseKey)
    (hNonceInj : ∀ s : Salt, Function.Injective (S.aead.deriveNonce s))
    {sampleBaseKey : ProbComp BaseKey} {sampleAeadKey : ProbComp AEADKey}
    {sampleSalt : ProbComp Salt}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (sampleCt : PT → ProbComp CT)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    Game.advantage
        (ProbComp.eval (sframeRatchetFSReal S sampleBaseKey A))
        (ProbComp.eval (sframeRatchetFSIdeal S sampleBaseKey sampleCt A)) ≤
      (∑ j : Fin E,
        PRF.advantage S.aead.extract (sframeRatchetToExtract S sampleAeadKey sampleSalt j A)) +
      (∑ j : Fin E,
        PRF.advantage S.aead.expand (sframeRatchetToExpand S sampleAeadKey sampleSalt j A)) +
      (∑ j : Fin E,
        baseIndDollarAdv S.aead.baseAead sampleAeadKey sampleCt S.aead.validMsg
          (sframeRatchetToBaseAead S sampleBaseKey sampleAeadKey sampleSalt sampleCt j A)) := by
  have hchain :
      Game.advantage (ratchetChainHybrid S A 0) (ratchetChainHybrid S A E) ≤
        (∑ j : Fin E,
          PRF.advantage S.aead.extract (sframeRatchetToExtract S sampleAeadKey sampleSalt j A)) +
        (∑ j : Fin E,
          PRF.advantage S.aead.expand (sframeRatchetToExpand S sampleAeadKey sampleSalt j A)) := by
    refine (Game.advantage_hybrid_le_sum (ratchetChainHybrid S A) E).trans ?_
    rw [← Fin.sum_univ_eq_sum_range
      (fun k => Game.advantage (ratchetChainHybrid S A k) (ratchetChainHybrid S A (k + 1))),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [PRF.advantage, PRF.advantage,
      eval_real_sframeRatchetToExtract S hKey hSalt j A,
      eval_ideal_sframeRatchetToExtract S hKey hSalt j A,
      eval_real_sframeRatchetToExpand S hKey hSalt j A,
      eval_ideal_sframeRatchetToExpand S j (hKeySalt j) (hKeyRatchet j) (hSaltRatchet j)
        hToKey hToSalt hToNext hKey hSalt A]
    exact Game.advantage_triangle _ _ _
  have haead :
      Game.advantage (ratchetAeadHybrid S sampleCt A 0) (ratchetAeadHybrid S sampleCt A E) ≤
        ∑ j : Fin E,
          baseIndDollarAdv S.aead.baseAead sampleAeadKey sampleCt S.aead.validMsg
            (sframeRatchetToBaseAead S sampleBaseKey sampleAeadKey sampleSalt sampleCt j A) := by
    refine (Game.advantage_hybrid_le_sum (ratchetAeadHybrid S sampleCt A) E).trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun k =>
      Game.advantage (ratchetAeadHybrid S sampleCt A k) (ratchetAeadHybrid S sampleCt A (k + 1)))]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [baseIndDollarAdv,
      eval_real_sframeRatchetToBaseAead S hNonceInj hBase hKey hSalt sampleCt j A,
      eval_ideal_sframeRatchetToBaseAead S hNonceInj hBase hKey hSalt sampleCt j A]
  rw [eval_sframeRatchetFSReal_eq_chainHybrid_zero S hBase A,
    ← ratchetAeadHybrid_E_eq_ideal S hBase sampleCt A]
  have htri := Game.advantage_triangle
    (ratchetChainHybrid S A 0) (ratchetChainHybrid S A E) (ratchetAeadHybrid S sampleCt A E)
  rw [← ratchetChainHybrid_E_eq_aeadHybrid_zero S sampleCt A] at haead
  exact htri.trans (add_le_add hchain haead)

end RatchetForwardSecrecy

end Cslib.Crypto.Protocols.SFrame
