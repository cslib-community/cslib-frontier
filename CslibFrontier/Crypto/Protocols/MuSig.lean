/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.AdaptorSig
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Defs
import CslibFrontier.Probability.Uniform

/-!
# MuSig1 and MuSig2 Key-Aggregation Schnorr Multi-Signatures

This module formalizes the algebraic and exact finite-`PMF` core of the post-commitment MuSig1
([Maxwell et al., May 2018 revision, §§3.1–3.2](https://nt4tn.net/papers/iacr2018068.pdf#page=10))
and two-round MuSig2
([Nick–Ruffing–Seurin, CRYPTO 2021, §4 and Fig. 2](https://iacr.org/archive/crypto2021/12826100/12826100.pdf#page=15))
Schnorr multi-signature protocols over an additive `ZMod q`-module `G`, together with the naive
additive-key rogue-key attack that motivates key aggregation.

## Construction

* **Standard Schnorr signature (`AdaptorSig.SchnorrSig`, `AdaptorSig.verify`,
  `AdaptorSig.schnorrSign`):** reused from `Cslib.Crypto.Protocols.AdaptorSig`.
* **Naive additive key aggregation (`naiveAggPk`, `naiveRoguePks`, `naiveRogueKey_forge`):**
  summing public keys directly (`∑ i, pks i`) allows a single rogue key
  `x_rogue • g - ∑_{j ≠ rog} pks j` to forge valid Schnorr signatures under the aggregate key for
  any message without knowing any honest secret key.
* **Post-commitment MuSig1 key aggregation (`keyAggCoeff`, `aggPk`, `aggSk`, `musig1PartialSig`,
  `musig1Aggregate`, `verify_musig1Aggregate`;
  [Maxwell et al., May 2018 revision, §§3.1–3.2](https://nt4tn.net/papers/iacr2018068.pdf#page=10)):**
  weights each key by `H_agg pks (pks i)`, supporting partial signing (`musig1PartialSig`),
  aggregation (`musig1Aggregate`), permutation invariance (`aggPk_comp_equiv`), and standard
  single-key verification (`verify_musig1Aggregate`). While both papers' basic coefficient hashes
  take a public-key multiset, the generic Lean hash `H_agg : (Fin n → G) → G → ZMod q` receives
  an ordered vector `pks`, so `aggPk_comp_equiv` requires `H_agg` to be permutation-invariant.
* **MuSig2 `ν`-nonce protocol and BIP-327 second-key optimization
  ([Nick–Ruffing–Seurin, CRYPTO 2021, §4 and Fig. 2](https://iacr.org/archive/crypto2021/12826100/12826100.pdf#page=15);
  [BIP 327, Key Aggregation](https://github.com/bitcoin/bips/blob/master/bip-0327.mediawiki#key-aggregation)):**
  in round 1, each signer publishes `ν` nonce points aggregated into `R_agg = musig2AggNonce R_pub`.
  The round-2 aggregate-input helpers (`musig2Binding`, `musig2RoundNonce`, `musig2Challenge`) take
  `R_agg : Fin ν → G` (corresponding to `Sign'` in Fig. 2), while `musig2PartialSig`,
  `musig2VerifyPartial`, and `musig2Aggregate` form the direct-broadcast specialization taking the
  full public nonce matrix `R_pub`, satisfying partial verification
  (`musig2VerifyPartial_partialSig`), aggregate Schnorr verification (`verify_musig2Aggregate`),
  and fixed-`b` aggregate-nonce uniformity (`map_musig2EffNonce_uniform`). `aggCoeffOpt` applies the
  BIP-327 optimization assigning coefficient `1` to `secondDistinctKey? pks` (first key differing
  from `pks 0`).

## Scope

* **Algebraic & exact `PMF` core:** Formalizes the post-commitment MuSig1 key-aggregation and
  signing equations (§§3.1–3.2, omitting MuSig1 §3.1's round-1 nonce commitment exchange `H_com`),
  the MuSig2 round equations (§4 and Fig. 2, exposing direct-broadcast signing/verification over
  `R_pub` on top of the aggregate-input `R_agg` round-2 core), permutation invariance for
  permutation-invariant ordered-vector hashes `H_agg`, rogue-key forgery, the `ν = 1` equality of
  the effective nonce and partial/final signature values with post-commitment MuSig1
  (`musig2_finOne_eq_musig1`), and exact `PMF` uniformity of fixed-`b` effective nonces and
  prime-order aggregate nonces.
* **Out of scope (#640, #5770, #5293):** Computational EUF-CMA security (`DL` / `OMDL`),
  random-oracle / algebraic group model forking reductions, Wagner's subexponential attack on
  two-round MuSig1 (`ν = 1`), and word-level PPT encodings are not formalized here (deliberate
  algebraic/`PMF` model boundary). Notably, `map_musig2EffNonce_uniform` holds `b` fixed; in the
  interactive protocol `b = H_non pk_agg R_agg m` depends on `R_pub`, which is handled at the
  ROM/OMDL security level rather than here. No theorem or `CslibFrontierResults/` registration
  entries are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.MuSig.naiveAggPk`, `Cslib.Crypto.Protocols.MuSig.naiveRoguePks`: naive
  additive multi-signature aggregation and rogue-key update.
* `Cslib.Crypto.Protocols.MuSig.keyAggCoeff`, `Cslib.Crypto.Protocols.MuSig.aggPk`,
  `Cslib.Crypto.Protocols.MuSig.aggSk`, `Cslib.Crypto.Protocols.MuSig.secondDistinctKey?`,
  `Cslib.Crypto.Protocols.MuSig.aggCoeffOpt`: MuSig1/MuSig2 key aggregation and BIP-327 second-key
  coefficient optimization.
* `Cslib.Crypto.Protocols.MuSig.musig1PartialSig`,
  `Cslib.Crypto.Protocols.MuSig.musig1Aggregate`: post-commitment MuSig1 partial signing and
  aggregation.
* `Cslib.Crypto.Protocols.MuSig.musig2AggNonce`, `Cslib.Crypto.Protocols.MuSig.musig2EffAggNonce`,
  `Cslib.Crypto.Protocols.MuSig.musig2EffNonce`,
  `Cslib.Crypto.Protocols.MuSig.musig2Binding`,
  `Cslib.Crypto.Protocols.MuSig.musig2RoundNonce`,
  `Cslib.Crypto.Protocols.MuSig.musig2Challenge`,
  `Cslib.Crypto.Protocols.MuSig.musig2PartialSig`,
  `Cslib.Crypto.Protocols.MuSig.musig2VerifyPartial`,
  `Cslib.Crypto.Protocols.MuSig.musig2Aggregate`: MuSig2 two-round `ν`-nonce protocol.

## Main results

* `Cslib.Crypto.Protocols.MuSig.secondDistinctKey?_eq_some`,
  `Cslib.Crypto.Protocols.MuSig.secondDistinctKey?_eq_none_iff`: membership/distinctness and
  constant-vector characterization of `secondDistinctKey?`.
* `Cslib.Crypto.Protocols.MuSig.naiveRogueKey_forge`: one rogue key controls the naive additive
  aggregate key and forges valid Schnorr signatures on every message.
* `Cslib.Crypto.Protocols.MuSig.aggSk_smul_eq_aggPk`,
  `Cslib.Crypto.Protocols.MuSig.aggPk_comp_equiv`: key-aggregation consistency and permutation
  invariance under permutation-invariant `H_agg`.
* `Cslib.Crypto.Protocols.MuSig.verify_musig1Aggregate`: post-commitment MuSig1 aggregate
  signatures verify under `AdaptorSig.verify`.
* `Cslib.Crypto.Protocols.MuSig.musig2VerifyPartial_partialSig`,
  `Cslib.Crypto.Protocols.MuSig.verify_musig2Aggregate`,
  `Cslib.Crypto.Protocols.MuSig.verify_musig2Aggregate_honest`,
  `Cslib.Crypto.Protocols.MuSig.musig2_finOne_eq_musig1`: MuSig2 partial and aggregate
  correctness and `ν = 1` equality of effective nonce and partial/final signature values with
  post-commitment MuSig1.
* `Cslib.Crypto.Protocols.MuSig.map_musig2EffNonce_uniform`,
  `Cslib.Crypto.Protocols.MuSig.map_musig2AggNonce_uniform`: exact `PMF` uniformity of the
  fixed-`b` aggregate effective nonce and prime-order aggregate public nonce with one honest
  signer.
-/

public section

namespace Cslib.Crypto.Protocols.MuSig

open Cslib.Probability
open scoped BigOperators

section OptKeyCoeffs

variable {q : ℕ} {G : Type*}

/-- Second distinct public key in `pks` (`GetSecondKey` in
[BIP 327, Key Aggregation](https://github.com/bitcoin/bips/blob/master/bip-0327.mediawiki#key-aggregation)),
choosing the first entry differing from `pks 0`. -/
@[expose] def secondDistinctKey? [DecidableEq G] {n : ℕ} (pks : Fin n → G) : Option G :=
  if h : 0 < n then (List.ofFn pks).find? (fun k => decide (k ≠ pks ⟨0, h⟩)) else none

/-- If `secondDistinctKey? pks = some pk`, then `pk` appears in `pks` and differs from `pks 0`. -/
theorem secondDistinctKey?_eq_some [DecidableEq G] {n : ℕ} {pks : Fin n → G} {pk : G}
    (hsnd : secondDistinctKey? pks = some pk) :
    ∃ h : 0 < n, (∃ i : Fin n, pks i = pk) ∧ pk ≠ pks ⟨0, h⟩ := by
  rw [secondDistinctKey?] at hsnd
  split_ifs at hsnd with h
  refine ⟨h, ?_, ?_⟩
  · simpa only [List.mem_ofFn, Set.mem_range] using List.mem_of_find?_eq_some hsnd
  · simpa only [decide_eq_true_eq] using List.find?_some hsnd

/-- `secondDistinctKey? pks = none` if and only if all entries of `pks` are equal. -/
theorem secondDistinctKey?_eq_none_iff [DecidableEq G] {n : ℕ} (pks : Fin n → G) :
    secondDistinctKey? pks = none ↔ ∀ i j : Fin n, pks i = pks j := by
  rw [secondDistinctKey?]
  split_ifs with h
  · rw [List.find?_eq_none]
    simp only [List.mem_ofFn, decide_eq_true_eq, not_not, forall_exists_index,
      forall_apply_eq_imp_iff]
    exact ⟨fun hall i j => (hall i).trans (hall j).symm, fun hall i => hall i ⟨0, h⟩⟩
  · exact ⟨fun _ i => absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) h, fun _ => rfl⟩

/-- Optimized key-aggregation hash assigning coefficient `1` to `secondDistinctKey? pks`. -/
@[expose] def aggCoeffOpt [DecidableEq G] {n : ℕ} (H_agg : (Fin n → G) → G → ZMod q)
    (pks : Fin n → G) (pk : G) : ZMod q :=
  if secondDistinctKey? pks = some pk then 1 else H_agg pks pk

end OptKeyCoeffs

section SchnorrCore

variable {q : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-! ### Naive additive multi-signature and rogue-key attack -/

/-- Naive additive public-key aggregation `∑ i, pks i` (vulnerable to rogue-key attacks). -/
@[expose] def naiveAggPk {n : ℕ} (pks : Fin n → G) : G :=
  ∑ i : Fin n, pks i

/-- Replace signer `rog`'s public key with the rogue key `x_rogue • g - ∑_{j ≠ rog} pks j`
to force `naiveAggPk` to equal `x_rogue • g`. -/
@[expose] def naiveRoguePks {n : ℕ} (g : G) (pks : Fin n → G) (rog : Fin n)
    (x_rogue : ZMod q) : Fin n → G :=
  Function.update pks rog (x_rogue • g - ∑ j ∈ Finset.univ.erase rog, pks j)

/-- **Naive rogue-key attack:** replacing a single key `rog` with `naiveRoguePks` sets
`naiveAggPk` to `x_rogue • g` and lets the adversary produce a valid Schnorr signature on every
message `m` without knowing any honest secret key. -/
theorem naiveRogueKey_forge {n : ℕ} (g : G) (H_sig : G → G → M → ZMod q) (pks : Fin n → G)
    (rog : Fin n) (x_rogue r : ZMod q) (m : M) :
    naiveAggPk (naiveRoguePks g pks rog x_rogue) = x_rogue • g ∧
    AdaptorSig.verify g H_sig (naiveAggPk (naiveRoguePks g pks rog x_rogue)) m
      (AdaptorSig.schnorrSign g H_sig x_rogue m r) := by
  have hagg : naiveAggPk (naiveRoguePks g pks rog x_rogue) = x_rogue • g := by
    rw [naiveAggPk, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rog)]
    have hrest :
        ∑ j ∈ Finset.univ.erase rog, naiveRoguePks g pks rog x_rogue j =
          ∑ j ∈ Finset.univ.erase rog, pks j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      exact Function.update_of_ne (Finset.mem_erase.mp hj).left _ _
    rw [hrest, naiveRoguePks, Function.update_self, sub_add_cancel]
  refine ⟨hagg, ?_⟩
  rw [hagg]
  exact AdaptorSig.verify_schnorrSign g H_sig x_rogue m r

/-! ### Post-commitment MuSig1 key aggregation, optimization, and signing -/

/-- MuSig key-aggregation coefficient `H_agg pks (pks i)` for signer `i`. Unlike the multiset
hashes in [Maxwell et al., May 2018 revision, §§3.1–3.2](https://nt4tn.net/papers/iacr2018068.pdf#page=10)
and [Nick–Ruffing–Seurin, CRYPTO 2021, §4 and Fig. 2](https://iacr.org/archive/crypto2021/12826100/12826100.pdf#page=15),
the generic Lean hash `H_agg` takes an ordered vector `pks`. -/
@[expose] def keyAggCoeff {n : ℕ} (H_agg : (Fin n → G) → G → ZMod q) (pks : Fin n → G)
    (i : Fin n) : ZMod q :=
  H_agg pks (pks i)

/-- MuSig aggregate public key `∑ i, H_agg pks (pks i) • pks i`
([Maxwell et al., May 2018 revision, §3.1](https://nt4tn.net/papers/iacr2018068.pdf#page=10);
[Nick–Ruffing–Seurin, CRYPTO 2021, Fig. 2](https://iacr.org/archive/crypto2021/12826100/12826100.pdf#page=15)). -/
@[expose] def aggPk {n : ℕ} (H_agg : (Fin n → G) → G → ZMod q) (pks : Fin n → G) : G :=
  ∑ i : Fin n, keyAggCoeff H_agg pks i • pks i

/-- Corresponding MuSig aggregate secret key `∑ i, H_agg pks (pks i) * sks i`. -/
@[expose] def aggSk {n : ℕ} (H_agg : (Fin n → G) → G → ZMod q) (pks : Fin n → G)
    (sks : Fin n → ZMod q) : ZMod q :=
  ∑ i : Fin n, keyAggCoeff H_agg pks i * sks i

/-- Aggregate secret key lifts to the aggregate public key: `(aggSk H_agg pks sks) • g =
aggPk H_agg pks` whenever `pks i = sks i • g` for every signer `i`. -/
theorem aggSk_smul_eq_aggPk {n : ℕ} (g : G) (H_agg : (Fin n → G) → G → ZMod q) (pks : Fin n → G)
    (sks : Fin n → ZMod q) (hsk : ∀ i, pks i = sks i • g) :
    aggSk H_agg pks sks • g = aggPk H_agg pks := by
  rw [aggSk, Finset.sum_smul, aggPk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul, hsk i]

/-- **Key-order invariance:** whenever the ordered-vector hash `H_agg` is invariant under permuting
`pks` by `π` (mirroring the multiset hash of both papers), `aggPk H_agg (pks ∘ π) =`
`aggPk H_agg pks`. -/
theorem aggPk_comp_equiv {n : ℕ} (H_agg : (Fin n → G) → G → ZMod q) (pks : Fin n → G)
    (π : Equiv.Perm (Fin n)) (hinv : ∀ pk : G, H_agg (pks ∘ π) pk = H_agg pks pk) :
    aggPk H_agg (pks ∘ π) = aggPk H_agg pks := by
  simp only [aggPk, keyAggCoeff, Function.comp_apply]
  refine Fintype.sum_equiv π _ _ fun i => ?_
  rw [hinv (pks (π i))]

/-- Post-commitment MuSig1 partial signature `s_i = r_i + H_sig pk_agg R m * (a_i * sk_i)` for
signer `i` ([Maxwell et al., May 2018 revision, §3.1](https://nt4tn.net/papers/iacr2018068.pdf#page=10),
omitting the round-1 nonce commitment `H_com`). -/
@[expose] def musig1PartialSig {n : ℕ} (H_agg : (Fin n → G) → G → ZMod q)
    (H_sig : G → G → M → ZMod q) (pks : Fin n → G) (R : G) (m : M) (i : Fin n)
    (r_i sk_i : ZMod q) : ZMod q :=
  r_i + H_sig (aggPk H_agg pks) R m * (keyAggCoeff H_agg pks i * sk_i)

/-- Aggregate post-commitment MuSig1 nonce `R` and partial signatures `s : Fin n → ZMod q`
([Maxwell et al., May 2018 revision, §§3.1–3.2](https://nt4tn.net/papers/iacr2018068.pdf#page=10)). -/
@[expose] def musig1Aggregate {n : ℕ} (R : G) (s : Fin n → ZMod q) :
    AdaptorSig.SchnorrSig G q where
  R := R
  s := ∑ i : Fin n, s i

/-- **Completeness of post-commitment MuSig1:** aggregating honest `musig1PartialSig` values
produces a valid standard single-key Schnorr signature under `aggPk H_agg pks`
([Maxwell et al., May 2018 revision, §3.2](https://nt4tn.net/papers/iacr2018068.pdf#page=10)). -/
theorem verify_musig1Aggregate {n : ℕ} (g : G) (H_agg : (Fin n → G) → G → ZMod q)
    (H_sig : G → G → M → ZMod q) (pks : Fin n → G) (sks r : Fin n → ZMod q) (R : G) (m : M)
    (hsk : ∀ i, pks i = sks i • g) (hR : R = ∑ i : Fin n, r i • g) :
    AdaptorSig.verify g H_sig (aggPk H_agg pks) m
      (musig1Aggregate R (fun i => musig1PartialSig H_agg H_sig pks R m i (r i) (sks i))) := by
  rw [AdaptorSig.verify, musig1Aggregate]
  dsimp only [musig1PartialSig]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_smul, Finset.sum_smul, ← hR, mul_smul,
    ← aggSk, aggSk_smul_eq_aggPk g H_agg pks sks hsk]

/-! ### MuSig2 two-round `ν`-nonce protocol ([Nick–Ruffing–Seurin, CRYPTO 2021, §4 and Fig. 2](https://iacr.org/archive/crypto2021/12826100/12826100.pdf#page=15)) -/

/-- Round-1 aggregate nonce vector `R_agg j = ∑ i, R_pub i j` for `j : Fin ν` (`SignAgg` in
[Nick–Ruffing–Seurin, CRYPTO 2021, §4 and Fig. 2](https://iacr.org/archive/crypto2021/12826100/12826100.pdf#page=15)). -/
@[expose] def musig2AggNonce {n ν : ℕ} (R_pub : Fin n → Fin ν → G) (j : Fin ν) : G :=
  ∑ i : Fin n, R_pub i j

/-- Effective aggregate nonce `R = ∑ j, b ^ (j : ℕ) • R_agg j` from aggregate nonces `R_agg` and
binding scalar `b` ([Nick–Ruffing–Seurin, CRYPTO 2021, Fig. 2](https://iacr.org/archive/crypto2021/12826100/12826100.pdf#page=15)). -/
@[expose] def musig2EffAggNonce {ν : ℕ} (R_agg : Fin ν → G) (b : ZMod q) : G :=
  ∑ j : Fin ν, b ^ (j : ℕ) • R_agg j

/-- Single-signer effective secret nonce `r_eff = ∑ j, b ^ (j : ℕ) * r_i j` from local nonces
`r_i : Fin ν → ZMod q` and binding scalar `b`. -/
@[expose] def musig2EffNonce {ν : ℕ} (r_i : Fin ν → ZMod q) (b : ZMod q) : ZMod q :=
  ∑ j : Fin ν, b ^ (j : ℕ) * r_i j

/-- Sum of effective secret nonces lifts to `musig2EffAggNonce (musig2AggNonce R_pub) b` whenever
`R_pub i j = r i j • g` for all `i, j`. -/
theorem musig2EffNonce_sum_smul {n ν : ℕ} (g : G) (R_pub : Fin n → Fin ν → G)
    (r : Fin n → Fin ν → ZMod q) (b : ZMod q) (hR : ∀ i j, R_pub i j = r i j • g) :
    (∑ i : Fin n, musig2EffNonce (r i) b) • g =
      musig2EffAggNonce (musig2AggNonce R_pub) b := by
  simp only [musig2EffNonce, musig2EffAggNonce, musig2AggNonce, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul, hR i j]

/-- Aggregate-input MuSig2 binding scalar `b = H_non (aggPk H_agg pks) R_agg m` (`Sign'` in
[Nick–Ruffing–Seurin, CRYPTO 2021, §4 and Fig. 2](https://iacr.org/archive/crypto2021/12826100/12826100.pdf#page=15)). -/
@[expose] def musig2Binding {n ν : ℕ} (H_agg : (Fin n → G) → G → ZMod q)
    (H_non : G → (Fin ν → G) → M → ZMod q) (pks : Fin n → G) (R_agg : Fin ν → G)
    (m : M) : ZMod q :=
  H_non (aggPk H_agg pks) R_agg m

/-- Aggregate-input effective nonce `R = musig2EffAggNonce R_agg (musig2Binding ...)` (`Sign'` in
[Nick–Ruffing–Seurin, CRYPTO 2021, Fig. 2](https://iacr.org/archive/crypto2021/12826100/12826100.pdf#page=15)). -/
@[expose] def musig2RoundNonce {n ν : ℕ} (H_agg : (Fin n → G) → G → ZMod q)
    (H_non : G → (Fin ν → G) → M → ZMod q) (pks : Fin n → G) (R_agg : Fin ν → G)
    (m : M) : G :=
  musig2EffAggNonce R_agg (musig2Binding H_agg H_non pks R_agg m)

/-- Aggregate-input MuSig2 signature challenge `c = H_sig (aggPk H_agg pks) R m` shared across
partial signing and partial verification. -/
@[expose] def musig2Challenge {n ν : ℕ} (H_agg : (Fin n → G) → G → ZMod q)
    (H_non : G → (Fin ν → G) → M → ZMod q) (H_sig : G → G → M → ZMod q)
    (pks : Fin n → G) (R_agg : Fin ν → G) (m : M) : ZMod q :=
  H_sig (aggPk H_agg pks) (musig2RoundNonce H_agg H_non pks R_agg m) m

/-- Direct-broadcast MuSig2 partial signature `s_i = r_eff_i + c * (a_i * sk_i)` for signer `i`
with `ν` local nonces `r_i : Fin ν → ZMod q`, specializing round-2 `Sign'`
([Nick–Ruffing–Seurin, CRYPTO 2021, Fig. 2](https://iacr.org/archive/crypto2021/12826100/12826100.pdf#page=15))
to `R_agg = musig2AggNonce R_pub`. -/
@[expose] def musig2PartialSig {n ν : ℕ} (H_agg : (Fin n → G) → G → ZMod q)
    (H_non : G → (Fin ν → G) → M → ZMod q) (H_sig : G → G → M → ZMod q)
    (pks : Fin n → G) (R_pub : Fin n → Fin ν → G) (m : M) (i : Fin n)
    (r_i : Fin ν → ZMod q) (sk_i : ZMod q) : ZMod q :=
  let R_agg := musig2AggNonce R_pub
  musig2EffNonce r_i (musig2Binding H_agg H_non pks R_agg m) +
    musig2Challenge H_agg H_non H_sig pks R_agg m * (keyAggCoeff H_agg pks i * sk_i)

/-- Direct-broadcast MuSig2 partial-signature verification for signer `i`'s response `s_i`. -/
@[expose] def musig2VerifyPartial {n ν : ℕ} (g : G) (H_agg : (Fin n → G) → G → ZMod q)
    (H_non : G → (Fin ν → G) → M → ZMod q) (H_sig : G → G → M → ZMod q)
    (pks : Fin n → G) (R_pub : Fin n → Fin ν → G) (m : M) (i : Fin n) (s_i : ZMod q) : Prop :=
  let R_agg := musig2AggNonce R_pub
  s_i • g =
    musig2EffAggNonce (R_pub i) (musig2Binding H_agg H_non pks R_agg m) +
      musig2Challenge H_agg H_non H_sig pks R_agg m • (keyAggCoeff H_agg pks i • pks i)

/-- Computable `Decidable` instance for `musig2VerifyPartial`. -/
instance instDecidableMusig2VerifyPartial [DecidableEq G] {n ν : ℕ} (g : G)
    (H_agg : (Fin n → G) → G → ZMod q) (H_non : G → (Fin ν → G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) (pks : Fin n → G) (R_pub : Fin n → Fin ν → G) (m : M)
    (i : Fin n) (s_i : ZMod q) :
    Decidable (musig2VerifyPartial g H_agg H_non H_sig pks R_pub m i s_i) :=
  inferInstanceAs (Decidable (_ = _))

/-- Aggregate MuSig2 public nonces and partial signatures into a single `AdaptorSig.SchnorrSig`
([Nick–Ruffing–Seurin, CRYPTO 2021, Fig. 2](https://iacr.org/archive/crypto2021/12826100/12826100.pdf#page=15)). -/
@[expose] def musig2Aggregate {n ν : ℕ} (H_agg : (Fin n → G) → G → ZMod q)
    (H_non : G → (Fin ν → G) → M → ZMod q) (pks : Fin n → G) (R_pub : Fin n → Fin ν → G)
    (m : M) (s : Fin n → ZMod q) : AdaptorSig.SchnorrSig G q where
  R := musig2RoundNonce H_agg H_non pks (musig2AggNonce R_pub) m
  s := ∑ i : Fin n, s i

/-- Honest direct-broadcast MuSig2 partial signatures pass `musig2VerifyPartial`. -/
theorem musig2VerifyPartial_partialSig {n ν : ℕ} (g : G) (H_agg : (Fin n → G) → G → ZMod q)
    (H_non : G → (Fin ν → G) → M → ZMod q) (H_sig : G → G → M → ZMod q)
    (pks : Fin n → G) (R_pub : Fin n → Fin ν → G) (m : M) (i : Fin n)
    (r_i : Fin ν → ZMod q) (sk_i : ZMod q)
    (hsk : pks i = sk_i • g) (hR : ∀ j : Fin ν, R_pub i j = r_i j • g) :
    musig2VerifyPartial g H_agg H_non H_sig pks R_pub m i
      (musig2PartialSig H_agg H_non H_sig pks R_pub m i r_i sk_i) := by
  dsimp only [musig2VerifyPartial, musig2PartialSig, musig2EffNonce, musig2EffAggNonce]
  rw [add_smul, Finset.sum_smul, mul_smul, mul_smul, ← hsk]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul, hR j]

/-- **MuSig2 aggregate completeness from partial verification:** any tuple of partial
signatures passing `musig2VerifyPartial` aggregates to a valid standard single-key Schnorr
signature under `aggPk H_agg pks`
([Nick–Ruffing–Seurin, CRYPTO 2021, §4 and Fig. 2](https://iacr.org/archive/crypto2021/12826100/12826100.pdf#page=15)). -/
theorem verify_musig2Aggregate {n ν : ℕ} (g : G) (H_agg : (Fin n → G) → G → ZMod q)
    (H_non : G → (Fin ν → G) → M → ZMod q) (H_sig : G → G → M → ZMod q)
    (pks : Fin n → G) (R_pub : Fin n → Fin ν → G) (m : M) (s : Fin n → ZMod q)
    (hs : ∀ i, musig2VerifyPartial g H_agg H_non H_sig pks R_pub m i (s i)) :
    AdaptorSig.verify g H_sig (aggPk H_agg pks) m
      (musig2Aggregate H_agg H_non pks R_pub m s) := by
  rw [AdaptorSig.verify, musig2Aggregate]
  dsimp only [musig2VerifyPartial] at hs
  rw [Finset.sum_smul]
  simp only [hs, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [← aggPk]
  congr 1
  simp only [musig2RoundNonce, musig2EffAggNonce, musig2AggNonce]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]

/-- **Honest MuSig2 completeness:** honest partial signatures verify under the standard single-key
Schnorr verifier
([Nick–Ruffing–Seurin, CRYPTO 2021, §4 and Fig. 2](https://iacr.org/archive/crypto2021/12826100/12826100.pdf#page=15)). -/
theorem verify_musig2Aggregate_honest {n ν : ℕ} (g : G) (H_agg : (Fin n → G) → G → ZMod q)
    (H_non : G → (Fin ν → G) → M → ZMod q) (H_sig : G → G → M → ZMod q)
    (pks : Fin n → G) (sks : Fin n → ZMod q) (R_pub : Fin n → Fin ν → G)
    (r : Fin n → Fin ν → ZMod q) (m : M)
    (hsk : ∀ i, pks i = sks i • g) (hR : ∀ i j, R_pub i j = r i j • g) :
    AdaptorSig.verify g H_sig (aggPk H_agg pks) m
      (musig2Aggregate H_agg H_non pks R_pub m
        (fun i => musig2PartialSig H_agg H_non H_sig pks R_pub m i (r i) (sks i))) :=
  verify_musig2Aggregate g H_agg H_non H_sig pks R_pub m _ fun i =>
    musig2VerifyPartial_partialSig g H_agg H_non H_sig pks R_pub m i (r i) (sks i) (hsk i)
      (hR i)

/-- **Equality with post-commitment MuSig1 values at `ν = 1`:** with a single nonce per signer
(`ν = 1`), MuSig2's effective aggregate nonce and partial/final signature values coincide with
post-commitment `musig1PartialSig` and `musig1Aggregate`. -/
theorem musig2_finOne_eq_musig1 {n : ℕ} (H_agg : (Fin n → G) → G → ZMod q)
    (H_non : G → (Fin 1 → G) → M → ZMod q) (H_sig : G → G → M → ZMod q)
    (pks : Fin n → G) (R_pub : Fin n → Fin 1 → G) (r : Fin n → Fin 1 → ZMod q)
    (sks : Fin n → ZMod q) (m : M) :
    musig2RoundNonce H_agg H_non pks (musig2AggNonce R_pub) m = (∑ i : Fin n, R_pub i 0) ∧
    (∀ i, musig2PartialSig H_agg H_non H_sig pks R_pub m i (r i) (sks i) =
      musig1PartialSig H_agg H_sig pks (∑ i : Fin n, R_pub i 0) m i (r i 0) (sks i)) ∧
    musig2Aggregate H_agg H_non pks R_pub m
        (fun i => musig2PartialSig H_agg H_non H_sig pks R_pub m i (r i) (sks i)) =
      musig1Aggregate (∑ i : Fin n, R_pub i 0)
        (fun i => musig1PartialSig H_agg H_sig pks (∑ i : Fin n, R_pub i 0) m i
          (r i 0) (sks i)) := by
  have heff :
      musig2RoundNonce H_agg H_non pks (musig2AggNonce R_pub) m = ∑ i : Fin n, R_pub i 0 := by
    simp [musig2RoundNonce, musig2EffAggNonce, musig2AggNonce]
  have hpart : ∀ i,
      musig2PartialSig H_agg H_non H_sig pks R_pub m i (r i) (sks i) =
        musig1PartialSig H_agg H_sig pks (∑ i : Fin n, R_pub i 0) m i (r i 0) (sks i) := by
    intro i
    simp only [musig2PartialSig, musig2EffNonce, musig2Challenge, musig1PartialSig,
      Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul, heff]
  refine ⟨heff, hpart, ?_⟩
  apply AdaptorSig.SchnorrSig.ext
  · exact heff
  · dsimp only [musig2Aggregate, musig1Aggregate]
    exact Finset.sum_congr rfl fun i _ => hpart i

end SchnorrCore

/-! ### Exact `PMF` uniformity of aggregate effective and public nonces -/

section Uniformity

/-- **Exact `PMF` uniformity of the fixed-`b` MuSig2 effective nonce sum:** when `0 < ν` and one
honest signer `h` draws its zero-th nonce `r₀` uniformly from `ZMod q` (for any fixed adversarial
choices `r` of all other nonces and any fixed binding scalar `b`), the sum `∑ i, musig2EffNonce`
is exact uniform over `ZMod q` because `b ^ 0 = 1`. Note that in the full protocol `b` depends on
`R_pub`, which is handled separately from this fixed-`b` algebraic step. -/
theorem map_musig2EffNonce_uniform {q n ν : ℕ} [NeZero q] (hν : 0 < ν) (h : Fin n)
    (r : Fin n → Fin ν → ZMod q) (b : ZMod q) :
    ((PMF.uniformOfFintype (ZMod q)).map fun r0 =>
        ∑ i : Fin n,
          musig2EffNonce (Function.update r h (Function.update (r h) ⟨0, hν⟩ r0) i) b) =
      PMF.uniformOfFintype (ZMod q) := by
  let rest : ZMod q :=
    (∑ i ∈ Finset.univ.erase h, musig2EffNonce (r i) b) +
      ∑ j ∈ Finset.univ.erase (⟨0, hν⟩ : Fin ν), b ^ (j : ℕ) * r h j
  have hfn :
      (fun r0 : ZMod q =>
          ∑ i : Fin n,
            musig2EffNonce (Function.update r h (Function.update (r h) ⟨0, hν⟩ r0) i) b) =
        (· + rest) := by
    funext r0
    have h1 :
        (fun i => musig2EffNonce (Function.update r h (Function.update (r h) ⟨0, hν⟩ r0) i) b) =
          Function.update (fun i => musig2EffNonce (r i) b) h
            (musig2EffNonce (Function.update (r h) ⟨0, hν⟩ r0) b) := by
      ext i
      by_cases hi : i = h <;> simp [hi]
    rw [h1, Finset.sum_update_of_mem (Finset.mem_univ h)]
    dsimp only [musig2EffNonce]
    have h2 :
        (fun j : Fin ν => b ^ (j : ℕ) * Function.update (r h) ⟨0, hν⟩ r0 j) =
          Function.update (fun j : Fin ν => b ^ (j : ℕ) * r h j) ⟨0, hν⟩ r0 := by
      ext j
      by_cases hj : j = ⟨0, hν⟩ <;> simp [hj]
    rw [h2, Finset.sum_update_of_mem (Finset.mem_univ (⟨0, hν⟩ : Fin ν))]
    simp only [Finset.sdiff_singleton_eq_erase, rest, musig2EffNonce]
    ring
  rw [hfn, PMF.uniformOfFintype_map_add_right]

/-- **Exact `PMF` uniformity of the `j`-th aggregate nonce `R_agg j` in `G`:** over a prime-order
group `G` generated by `g ≠ 0` (`Fintype.card G = q`), drawing a single honest signer `h`'s
component `r0` uniformly makes `r0 • g + ∑_{i ≠ h} R_pub i j` exact uniform over `G`. -/
theorem map_musig2AggNonce_uniform {q n ν : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [Fintype G] (hq : Fintype.card G = q) (g : G)
    (hg : g ≠ 0) (h : Fin n) (R_pub : Fin n → Fin ν → G) (j : Fin ν) :
    ((PMF.uniformOfFintype (ZMod q)).map fun r0 =>
        musig2AggNonce (Function.update R_pub h (Function.update (R_pub h) j (r0 • g))) j) =
      PMF.uniformOfFintype G := by
  let rest : G := ∑ i ∈ Finset.univ.erase h, R_pub i j
  have hinj : Function.Injective (fun r0 : ZMod q => r0 • g + rest) :=
    (add_left_injective rest).comp (smul_left_injective (ZMod q) hg)
  have hbij : Function.Bijective (fun r0 : ZMod q => r0 • g + rest) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [ZMod.card, hq]⟩
  have hfn :
      (fun r0 : ZMod q =>
          musig2AggNonce (Function.update R_pub h (Function.update (R_pub h) j (r0 • g))) j) =
        Equiv.ofBijective (fun r0 : ZMod q => r0 • g + rest) hbij := by
    funext r0
    have h1 :
        (fun i => Function.update R_pub h (Function.update (R_pub h) j (r0 • g)) i j) =
          Function.update (fun i => R_pub i j) h (r0 • g) := by
      ext i
      by_cases hi : i = h <;> simp [hi]
    rw [musig2AggNonce, h1, Finset.sum_update_of_mem (Finset.mem_univ h)]
    simp only [Finset.sdiff_singleton_eq_erase, Equiv.ofBijective_apply, rest]
  rw [hfn, PMF.uniformOfFintype_map_equiv]

end Uniformity

end Cslib.Crypto.Protocols.MuSig
