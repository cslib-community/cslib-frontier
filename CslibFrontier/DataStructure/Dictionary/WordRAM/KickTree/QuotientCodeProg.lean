/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.BallsToSlots.KickTree
public import CslibFrontier.DataStructure.Dictionary.KickTree.QuotientPerm
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SeedBundleProg
public import CslibFrontier.DataStructure.HashFamily.WordRAM.MultiLimbDoubleTabulation
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Injective Key Quotienting and Auxiliary Hash Compilation for `k`-Kick Trees

Intermediate building block toward the STOC 2022 `k`-kick tree dynamic dictionary tracked in
#5186 (not the full dictionary endpoint). This module compiles deterministic injective,
left-invertible key quotienting (`encodeKey`, `decodeKey`) with modular cubby-index shifting and
7-block intra-cubby Naor–Reingold permutations, together with auxiliary per-key hashes
(`evalAuxKey`), into parameter-free (`¬ReadsWidth`) and specialized Word-RAM `Memory.Prog`
evaluators (`encodeKeyGenProg`, `decodeKeyGenProg`, `evalAuxKeyGenProg`, `encodeKeyProg`,
`decodeKeyProg`, `evalAuxKeyProg`) wired directly over `MultiLimbDoubleTabulation`,
`SeedBundleProg`, and `Memory.FramedTriple`, supporting Sections 5.1 and 5.3 of
[BenderFarachColtonKuszmaulKuszmaulLiu2022] (`arXiv:2111.00602v2`).

The hierarchical Word-RAM quotienting code (`Seed 0` 5-limb facility Feistel mask, `Seed 1`
modular cubby shift reducing a `SuccinctWhp.bCharWhp n_max`-bit hash modulo
`C_f = max 1 (cubbiesPerFac n_max)` alongside the 1-bit wrap flag `bWrap = uCub / C_f`, `Seed 2`
pre-whitening mask, `Seeds 3..23` 7-block 3-round Feistel intra-cubby Naor–Reingold permutation
[NaorReingold1999], and `Seed 24` 4-salt auxiliary hashes over Thorup double tabulation
[Thorup2013]) and its `Memory.Prog` compilation in this file are **original** formalization
adaptations for seeded Word-RAM execution across all word widths `w` and key universes `U`.
For every 32-seed prefix bundle `θ`, `encodeKey` is injective (`encodeKey_injective`) and
left-inverted by `decodeKey` (`decodeKey_encodeKey`); `{ek | ek.Valid U n_max}` strictly contains
its image because `cubbySize n_max < 2 * cubbiesPerFac n_max` above `kickThreshold c`, while the
intra-cubby stage `intraNREquiv` is a permutation (`Equiv.Perm`) on `Fin (cubbySize n_max)`.

### Relation to `QuotientPerm` and `SmallUniversePerm`

`CslibFrontier/DataStructure/Dictionary/KickTree/QuotientPerm.lean` constructs the purely
mathematical universal key-quotienting bijection (`quotientPermEquiv`, `fullQuotientPermEquiv`,
`fullBucket`, `fullQuot`, `fullDecode`, `fullAux`) over `QuotientPermSeed` (combining Case A
2-round Feistel and Case B Arbitman–Naor–Segev sharded `nrRounds c` Naor–Reingold blocks built on
`DoubleTabTopSeed` and `ReducedLimbs`), returning a flat `(bucket, quotient)` pair with no
Word-RAM `Memory.Prog` compilation. This module reuses `bucketIndexBits` and `fullQuotBits` from
`CslibFrontier/DataStructure/Dictionary/KickTree/QuotientPerm.lean` and reuses the 3-round Feistel
Naor–Reingold block combinators (`NRBlockFuncs`, `nrHalfLow`, `nrHalfHigh`, `nrSplitEquiv`,
`nrPairBlock`, `nrComposedEquiv`) declared in
`CslibFrontier/DataStructure/Dictionary/KickTree/SmallUniversePerm.lean` (re-exported via
`RoundSeed` and `QuotientPerm`). Rather than compiling `QuotientPermSeed`'s two-case split and
flat `(bucket, quotient)` map, it provides a unified 5-stage hierarchical code (`encodeKey`,
`decodeKey`, `evalAuxKey`) directly over the bit-packed 32-seed bundle
`KickSeedPrefix c U n_max 32` (`SeedBundleProg` / `BitPackedDoubleTabulation` /
`MultiLimbDoubleTabulation`) whose 5-field `EncodedKey` (`fac`, `cLocal`, `bWrap`, `sPref`,
`quot`) directly matches the large-regime facility/cubby/slot physical memory layout and compiles
to single-pass width-free (`¬ReadsWidth`) `Memory.Prog` routines at `O_c(1)` memory cost.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.EncodedKey`, `encEncodedKey`,
  `EncodedKey.Valid`, `AuxKeyHashes`, `encAuxKeyHashes`: quotiented key coordinates and auxiliary
  per-key hash records with `word_enc_structure` register encodings.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.cubbyExp`, `cubbySize`, `cubbiesPerFac`,
  `bChunk`, `cubbyCapBits`, `redBitsKick`: large-regime cubby geometry and auxiliary bit-widths.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.evalSingleSeed`, `evalFacSeed`,
  `intraNRBlocks`, `intraNREquiv`, `encodeKey`, `decodeKey`, `evalAuxKey`: pure injective,
  left-invertible key quotienting and auxiliary per-key hashes over `KickSeedPrefix c U n_max 32`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.QuotientParams`, `encQuotientParams`,
  `mkQuotientParams`, `QEnv`, `encQEnv`, `mkQEnv`, `QuotientWitness`, `QuotientEnv`,
  `EncodeKeyPre`, `DecodeKeyPre`: runtime parameter records, register encodings, and safety
  preconditions.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.encodeKeyGenProg`, `decodeKeyGenProg`,
  `evalAuxKeyGenProg`, `encodeKeyProg`, `decodeKeyProg`, `evalAuxKeyProg`, `singleEvalCost`:
  parameter-free and specialized Word-RAM `Memory.Prog` evaluators and single-seed memory cost.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.valid_encodeKey`, `decodeKey_encodeKey`,
  `encodeKey_injective`: range validity, exact left-invertibility (`decodeKey (encodeKey u) = u`),
  and deterministic injectivity of `encodeKey` across every 32-seed prefix bundle `θ`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.quotientWitness_of_seedPrefixRep`,
  `quotientEnv_of_seedPrefixRep`, `fits_encQEnv`: `QuotientWitness` / `QuotientEnv` construction
  from `SeedPrefixRep` and 30-word fit certificate for `encQEnv`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizes_encodeKeyGen`,
  `realizes_decodeKeyGen`, `realizes_evalAuxKeyGen`: uniform width-free (`¬ReadsWidth`, zero
  auxiliary work) `Realizes .exact` certificates.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.encodeKeyProg_spec`, `decodeKeyProg_spec`,
  `evalAuxKeyProg_spec`, `memoryCost_encodeKeyProg`, `memoryCost_decodeKeyProg`,
  `memoryCost_evalAuxKeyProg`: read-only `Memory.FramedTriple` specifications (empty frame `∅`,
  `ValidHistory` admissibility, unchanged state, exact pure refinement) and `O_c(1)` exact memory
  charges (`28 * singleEvalCost c`, `28 * singleEvalCost c`, `4 * singleEvalCost c`).

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`, Sections 5.1 and 5.3).
* [M. Naor and O. Reingold, *On the Construction of Pseudorandom Permutations: Luby–Rackoff
  Revisited*][NaorReingold1999], *J. Cryptology* 12(1):29–66, 1999.
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation,
  and High Independence*][Thorup2013], FOCS 2013, pp. 90–99 (`arXiv:1311.3121`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelPerm
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.HashFamily.WordRAM

/-- Base-2 logarithm `6 * Dynamic.logLogFactor n_max` of the power-of-two cubby capacity. -/
@[expose] def cubbyExp (n_max : ℕ) : ℕ :=
  6 * Dynamic.logLogFactor n_max

/-- Power-of-two primary slot count `2 ^ cubbyExp n_max = (slabScale n_max) ^ 6` per cubby. -/
@[expose] def cubbySize (n_max : ℕ) : ℕ :=
  2 ^ cubbyExp n_max

/-- Number of full `cubbySize n_max`-slot cubbies allocated per facility in Zone 1. -/
@[expose] def cubbiesPerFac (n_max : ℕ) : ℕ :=
  let F := SuccinctWhp.numBucketsWhp n_max
  let delta := n_max / (F * (8 * (slabScale n_max) ^ 2))
  (n_max / F - 4 * delta) / cubbySize n_max

/-- Four-Russians router mini-slab and tag bit-width `max 8 (⌊log₂ n_max⌋ / 64) / 4`. -/
@[expose] def bChunk (n_max : ℕ) : ℕ :=
  max 8 (Nat.log 2 n_max / 64) / 4

/-- Bit-width `capBits` of the intra-cubby depth-cap hash at kick depth `k - 1`. -/
@[expose] def cubbyCapBits (k n_max : ℕ) : ℕ :=
  (BallsToSlots.KickTree.standardParams (cubbyExp n_max) (k - 1)).capBits

/-- Stage-1 multiply-shift reduced bit-width `(8 * (max c 1 + 6) + 6) * ⌈log₂ (max n_max 4)⌉`. -/
@[expose] def redBitsKick (c n_max : ℕ) : ℕ :=
  (8 * (max c 1 + 6) + 6) * Nat.clog 2 (max n_max 4)

/-- Quotiented key coordinates `(fac, cLocal, bWrap, sPref, quot)` produced by
`encodeKey` for the large-capacity quotiented `k`-kick tree. -/
structure EncodedKey where
  /-- Facility index in `[0, SuccinctWhp.numBucketsWhp n_max)`. -/
  fac : ℕ
  /-- Intra-facility cubby index in `[0, cubbiesPerFac n_max)`. -/
  cLocal : ℕ
  /-- 1-bit wrap flag `uCub / cubbiesPerFac n_max ∈ {0, 1}`. -/
  bWrap : ℕ
  /-- Intra-cubby preferred primary slot in `[0, cubbySize n_max)`. -/
  sPref : ℕ
  /-- Stored quotient in `[0, 2 ^ fullQuotBits U n_max)`. -/
  quot : ℕ
  deriving DecidableEq

/-- Faithful 5-word register encoding of `EncodedKey`:
* word `0`: `fac` (facility index),
* word `1`: `cLocal` (intra-facility cubby index),
* word `2`: `bWrap` (1-bit wrap flag),
* word `3`: `sPref` (intra-cubby preferred primary slot),
* word `4`: `quot` (stored quotient). -/
word_enc_structure encEncodedKey : EncodedKey where
  fac : wordWords,
  cLocal : wordWords,
  bWrap : wordWords,
  sPref : wordWords,
  quot : wordWords

/-- Range validity of an `EncodedKey` at universe `U` and capacity `n_max`. -/
@[expose] def EncodedKey.Valid (U n_max : ℕ) (ek : EncodedKey) : Prop :=
  ek.fac < SuccinctWhp.numBucketsWhp n_max ∧
  ek.cLocal < cubbiesPerFac n_max ∧
  ek.bWrap < 2 ∧
  ek.sPref < cubbySize n_max ∧
  ek.quot < 2 ^ fullQuotBits U n_max

/-- Auxiliary per-key hash values `(capHash, auxSub, bTag, z2Hash)` evaluated from `Seed 24`
at salts `0 .. 3`. -/
structure AuxKeyHashes where
  /-- Kick-tree depth-cap hash in `[0, 2 ^ cubbyCapBits k n_max)`. -/
  capHash : ℕ
  /-- Intra-cubby query-router sub-bucket index in `[0, cubbySize n_max)`. -/
  auxSub : ℕ
  /-- Four-Russians router mini-slab tag in `[0, 2 ^ bChunk n_max)`. -/
  bTag : ℕ
  /-- Shared Zone-2 backyard directory hash in `[0, 2 ^ SuccinctWhp.bCharWhp n_max)`. -/
  z2Hash : ℕ
  deriving DecidableEq

/-- Faithful 4-word register encoding of `AuxKeyHashes`:
* word `0`: `capHash` (kick-tree depth-cap hash),
* word `1`: `auxSub` (intra-cubby query-router sub-bucket index),
* word `2`: `bTag` (Four-Russians router mini-slab tag),
* word `3`: `z2Hash` (shared Zone-2 backyard directory hash). -/
word_enc_structure encAuxKeyHashes : AuxKeyHashes where
  capHash : wordWords,
  auxSub : wordWords,
  bTag : wordWords,
  z2Hash : wordWords

private theorem cubbySize_eq_slabScale_pow (n_max : ℕ) :
    cubbySize n_max = (slabScale n_max) ^ 6 := by
  unfold cubbySize cubbyExp slabScale
  rw [← Nat.pow_mul, Nat.mul_comm]

private theorem cubbyCapBits_le_two_mul_cubbyExp (k n_max : ℕ) :
    cubbyCapBits k n_max ≤ 2 * cubbyExp n_max := by
  unfold cubbyCapBits BallsToSlots.KickTree.standardParams
  dsimp only
  split_ifs with hD
  · exact Nat.zero_le _
  · have h1 : Nat.iterLog 2 (2 ^ cubbyExp n_max) ≤ Nat.iterLog 1 (2 ^ cubbyExp n_max) :=
      Nat.iterLog_anti_left _ (by decide)
    have h2 : Nat.iterLog 1 (2 ^ cubbyExp n_max) = cubbyExp n_max := by
      simp [Nat.log_pow Nat.one_lt_two]
    omega

private theorem log_ge_of_kickThreshold {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    26224640 ≤ Nat.log 2 n_max :=
  (le_bMinKick c).trans (Nat.le_log_of_pow_le Nat.one_lt_two hth)

private theorem mul_logLogFactor_le_bCharWhp {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    640 * Dynamic.logLogFactor n_max ≤ SuccinctWhp.bCharWhp n_max := by
  have hgen : ∀ A : ℕ, 64 * A ^ 2 + 16 * A ≤ bMinKick c →
      A * Dynamic.logLogFactor n_max ≤ SuccinctWhp.bCharWhp n_max := fun A hAb =>
    SuccinctWhp.mul_logLogFactor_le_bCharWhp ((Nat.pow_le_pow_right two_pos hAb).trans hth)
  exact hgen 640 (by have := le_bMinKick c; omega)

private theorem numFac_mul_scale_pow12_eq {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    SuccinctWhp.numBucketsWhp n_max * (slabScale n_max) ^ 12 = 2 ^ Nat.log 2 n_max := by
  have h := mul_logLogFactor_le_bCharWhp hth
  have hadd : SuccinctWhp.bWhp n_max + 12 * Dynamic.logLogFactor n_max = Nat.log 2 n_max := by
    unfold SuccinctWhp.bWhp SuccinctWhp.bCharWhp at *
    omega
  unfold SuccinctWhp.numBucketsWhp slabScale
  rw [← Nat.pow_mul, Nat.mul_comm _ 12, ← Nat.pow_add, hadd]

private theorem numFac_mul_scale_pow12_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    SuccinctWhp.numBucketsWhp n_max * (slabScale n_max) ^ 12 ≤ n_max :=
  (numFac_mul_scale_pow12_eq hth).le.trans
    (Nat.pow_log_le_self 2 (lt_of_lt_of_le (Nat.two_pow_pos _) hth).ne')

private theorem n_max_lt_two_mul_numFac_pow12 {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    n_max < 2 * SuccinctWhp.numBucketsWhp n_max * (slabScale n_max) ^ 12 := by
  have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two n_max
  rw [Nat.pow_succ, Nat.mul_comm, ← numFac_mul_scale_pow12_eq hth, ← mul_assoc] at hlt
  exact hlt

private theorem cubbiesPerFac_bounds {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (slabScale n_max) ^ 6 / 2 < cubbiesPerFac n_max ∧
      cubbiesPerFac n_max < 2 ^ (cubbyExp n_max + 1) := by
  have hFL12 := numFac_mul_scale_pow12_le hth
  have hn_lt := n_max_lt_two_mul_numFac_pow12 hth
  set F := SuccinctWhp.numBucketsWhp n_max
  set L := slabScale n_max
  have hF_pos : 0 < F := Nat.two_pow_pos _
  have hL_ge : 26224640 ≤ L := by
    have hm := log_ge_of_kickThreshold hth
    have hlog : Nat.log 2 n_max ≤ Nat.clog 2 (max n_max 4) :=
      (Nat.log_mono_right (le_max_left n_max 4)).trans (Nat.log_le_clog 2 _)
    exact hm.trans (hlog.trans (Nat.le_pow_clog Nat.one_lt_two _))
  have hL2 : 2 ≤ L := by omega
  have hL12_le_div : L ^ 12 ≤ n_max / F :=
    (Nat.le_div_iff_mul_le hF_pos).mpr (by rw [Nat.mul_comm]; exact hFL12)
  have hdiv_lt : n_max / F < 2 * L ^ 12 := (Nat.div_lt_iff_lt_mul hF_pos).mpr (by linarith)
  have hdelta_ub : 4 * (n_max / (F * (8 * L ^ 2))) ≤ L ^ 11 + 4 := by
    have hmul : n_max < (2 * L ^ 10 / 8 + 1) * (F * (8 * L ^ 2)) := by
      have h8 : 2 * L ^ 10 < (2 * L ^ 10 / 8 + 1) * 8 := by omega
      calc n_max < 2 * F * L ^ 12 := hn_lt
        _ = F * L ^ 2 * (2 * L ^ 10) := by ring
        _ < F * L ^ 2 * ((2 * L ^ 10 / 8 + 1) * 8) :=
            Nat.mul_lt_mul_of_pos_left h8 (by positivity)
        _ = (2 * L ^ 10 / 8 + 1) * (F * (8 * L ^ 2)) := by ring
    have hdiv' := (Nat.div_lt_iff_lt_mul (by positivity : 0 < F * (8 * L ^ 2))).mpr hmul
    have hL10_11 : L ^ 10 ≤ L ^ 11 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  refine ⟨?_, ?_⟩
  · unfold cubbiesPerFac
    dsimp only
    rw [cubbySize_eq_slabScale_pow]
    have h2L11 : L ^ 11 + 4 ≤ 2 * L ^ 11 := by
      have : 4 ≤ L ^ 11 := (by decide : 4 ≤ 2 ^ 11).trans (Nat.pow_le_pow_left hL2 11)
      omega
    have hdiv_lo : L ^ 6 - 2 * L ^ 5 ≤ (L ^ 12 - 2 * L ^ 11) / L ^ 6 := by
      rw [Nat.le_div_iff_mul_le (by positivity), Nat.sub_mul]
      ring_nf
      exact le_rfl
    have hle_cf := hdiv_lo.trans (Nat.div_le_div_right (by omega : L ^ 12 - 2 * L ^ 11 ≤
      n_max / F - 4 * (n_max / (F * (8 * L ^ 2)))))
    have h4L5 : 4 * L ^ 5 < L ^ 6 :=
      (Nat.mul_lt_mul_of_pos_right (by omega : 4 < L) (by positivity)).trans_eq (by ring)
    change L ^ 6 / 2 < (n_max / F - 4 * (n_max / (F * (8 * L ^ 2)))) / L ^ 6
    omega
  · unfold cubbiesPerFac
    rw [cubbySize_eq_slabScale_pow]
    have hcf_lt : (n_max / F - 4 * (n_max / (F * (8 * L ^ 2)))) / L ^ 6 < 2 * L ^ 6 :=
      Nat.div_lt_of_lt_mul (by
        calc n_max / F - 4 * (n_max / (F * (8 * L ^ 2))) ≤ n_max / F := Nat.sub_le _ _
          _ < 2 * L ^ 12 := hdiv_lt
          _ = L ^ 6 * (2 * L ^ 6) := by ring)
    calc (n_max / F - 4 * (n_max / (F * (8 * L ^ 2)))) / L ^ 6
        < 2 * L ^ 6 := hcf_lt
      _ = 2 * cubbySize n_max := by rw [cubbySize_eq_slabScale_pow]
      _ = 2 ^ (cubbyExp n_max + 1) := by unfold cubbySize; rw [Nat.pow_succ, Nat.mul_comm]

/-- Pure evaluation of seed `idx : Fin 32` at `(salt, xWord)` masked to `sOut` bits. -/
@[expose] def evalSingleSeed (c U n_max : ℕ) (idx : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) (salt xWord sOut : ℕ) : ℕ :=
  let w₀ := SuccinctWhp.w0Whp U
  let b := SuccinctWhp.bCharWhp n_max
  let saltFin : Fin (2 ^ b) := ⟨salt % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩
  let xFin : Fin (2 ^ w₀) := ⟨xWord % 2 ^ w₀, Nat.mod_lt _ (Nat.two_pow_pos w₀)⟩
  (BitPackedDoubleTabulation.evalSalted (2 ^ w₀) w₀ (redBitsKick c n_max)
    (cTabKick c) (dTabKick c) b b (2 ^ b) (θ idx) (saltFin, xFin)).val &&& (2 ^ sOut - 1)

/-- Pure `5`-limb evaluation of `Seed 0` at `xWord` masked to `SuccinctWhp.bWhp n_max` bits. -/
@[expose] def evalFacSeed (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (xWord : ℕ) : ℕ :=
  let b := SuccinctWhp.bCharWhp n_max
  if hs : 5 ≤ 2 ^ b then
    let w₀ := SuccinctWhp.w0Whp U
    let xFin : Fin (2 ^ w₀) := ⟨xWord % 2 ^ w₀, Nat.mod_lt _ (Nat.two_pow_pos w₀)⟩
    (MultiLimbDoubleTabulation.evalMultiLimb (2 ^ w₀) w₀ (redBitsKick c n_max)
      (cTabKick c) (dTabKick c) b 0 5 (SuccinctWhp.bWhp n_max)
      (by simpa only [Nat.zero_add] using hs) (θ 0) xFin).val
  else 0

/-- Pure intra-cubby `NRBlockFuncs (cubbyExp n_max)` for block `r : Fin 7` at prefix `pfx`
(`fac ||| (cLocal <<< SuccinctWhp.bWhp n_max)`). -/
@[expose] def intraNRBlocks (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (pfx : ℕ) :
    Fin 7 → NRBlockFuncs (cubbyExp n_max) := fun r =>
  let h := 3 * Dynamic.logLogFactor n_max
  let sh := SuccinctWhp.bWhp n_max + cubbyExp n_max + 1
  have hlow : nrHalfLow (cubbyExp n_max) = h := by unfold nrHalfLow cubbyExp; omega
  have hhigh : nrHalfHigh (cubbyExp n_max) = h := by unfold nrHalfHigh cubbyExp; omega
  { f₀ := fun lo =>
      ⟨evalSingleSeed c U n_max ⟨3 + 3 * r.val, by omega⟩ θ 0 (pfx ||| (lo.val <<< sh)) h,
        by rw [hhigh]; exact Nat.and_two_pow_sub_one_lt _ h⟩
    f₁ := fun hi =>
      ⟨evalSingleSeed c U n_max ⟨3 + 3 * r.val + 1, by omega⟩ θ 0 (pfx ||| (hi.val <<< sh)) h,
        by rw [hlow]; exact Nat.and_two_pow_sub_one_lt _ h⟩
    f₂ := fun lo =>
      ⟨evalSingleSeed c U n_max ⟨3 + 3 * r.val + 2, by omega⟩ θ 0 (pfx ||| (lo.val <<< sh)) h,
        by rw [hhigh]; exact Nat.and_two_pow_sub_one_lt _ h⟩ }

/-- Pure forward 7-block Naor–Reingold permutation on `Fin (cubbySize n_max)` at prefix `pfx`. -/
@[expose] def intraNREquiv (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (pfx : ℕ) :
    Equiv.Perm (Fin (cubbySize n_max)) :=
  nrComposedEquiv (cubbyExp n_max) 7 (intraNRBlocks c U n_max θ pfx)

/-- Pure forward injective key-quotienting encoder `u ↦ EncodedKey` for `u : Fin U`. -/
@[expose] def encodeKey (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    EncodedKey :=
  let fBits := SuccinctWhp.bWhp n_max
  let sixEll := cubbyExp n_max
  let K := cubbySize n_max
  let C_f := max 1 (cubbiesPerFac n_max)
  let uFac := u.val &&& (2 ^ fBits - 1)
  let uRest := u.val >>> fBits
  let uCub := uRest &&& (K - 1)
  let uRest2 := uRest >>> sixEll
  let uSlot := uRest2 &&& (K - 1)
  let quot := uRest2 >>> sixEll
  let fac := uFac ^^^ evalFacSeed c U n_max θ uRest
  let inCub := fac ||| (uSlot <<< fBits) ||| (quot <<< (fBits + sixEll))
  let rShift := (evalSingleSeed c U n_max 1 θ 0 inCub (SuccinctWhp.bCharWhp n_max)) % C_f
  let cLocal := (uCub + rShift) % C_f
  let bWrap := uCub / C_f
  let pfx := fac ||| (cLocal <<< fBits)
  let inPre := pfx ||| (bWrap <<< (fBits + sixEll + 1)) ||| (quot <<< (fBits + sixEll + 2))
  let maskPre := evalSingleSeed c U n_max 2 θ 0 inPre sixEll
  let s1 : Fin K := ⟨(uSlot ^^^ maskPre) % K, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let sPref := (intraNREquiv c U n_max θ pfx s1).val
  ⟨fac, cLocal, bWrap, sPref, quot⟩

/-- Pure left-inverse key-reconstruction map `EncodedKey ↦ ℕ` satisfying
`decodeKey c U n_max θ (encodeKey c U n_max θ u) = u.val`. -/
@[expose] def decodeKey (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (ek : EncodedKey) : ℕ :=
  let fBits := SuccinctWhp.bWhp n_max
  let sixEll := cubbyExp n_max
  let K := cubbySize n_max
  let C_f := max 1 (cubbiesPerFac n_max)
  let pfx := ek.fac ||| (ek.cLocal <<< fBits)
  let sPrefFin : Fin K := ⟨ek.sPref % K, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let s1 := ((intraNREquiv c U n_max θ pfx).symm sPrefFin).val
  let inPre := pfx ||| (ek.bWrap <<< (fBits + sixEll + 1)) ||| (ek.quot <<< (fBits + sixEll + 2))
  let maskPre := evalSingleSeed c U n_max 2 θ 0 inPre sixEll
  let uSlot := s1 ^^^ maskPre
  let inCub := ek.fac ||| (uSlot <<< fBits) ||| (ek.quot <<< (fBits + sixEll))
  let rShift := (evalSingleSeed c U n_max 1 θ 0 inCub (SuccinctWhp.bCharWhp n_max)) % C_f
  let uCub := (ek.bWrap * C_f + (ek.cLocal + C_f - rShift) % C_f) &&& (K - 1)
  let uRest := uCub ||| (uSlot <<< sixEll) ||| (ek.quot <<< (sixEll + sixEll))
  let uFac := ek.fac ^^^ evalFacSeed c U n_max θ uRest
  uFac ||| (uRest <<< fBits)

/-- Pure auxiliary hash evaluation `u ↦ AuxKeyHashes` from `Seed 24` at salts `0 .. 3`. -/
@[expose] def evalAuxKey (c U k n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    AuxKeyHashes :=
  { capHash := evalSingleSeed c U n_max 24 θ 0 u.val (cubbyCapBits k n_max)
    auxSub := evalSingleSeed c U n_max 24 θ 1 u.val (cubbyExp n_max)
    bTag := evalSingleSeed c U n_max 24 θ 2 u.val (bChunk n_max)
    z2Hash := evalSingleSeed c U n_max 24 θ 3 u.val (SuccinctWhp.bCharWhp n_max) }

private theorem evalFacSeed_lt (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (xWord : ℕ) :
    evalFacSeed c U n_max θ xWord < 2 ^ SuccinctWhp.bWhp n_max := by
  unfold evalFacSeed
  dsimp only
  split_ifs with hs
  · exact (MultiLimbDoubleTabulation.evalMultiLimb _ _ _ _ _ _ 0 5 _ _ _ _).isLt
  · exact Nat.two_pow_pos _

private theorem or_shiftLeft_reconstruct (x b : ℕ) :
    (x &&& (2 ^ b - 1)) ||| ((x >>> b) <<< b) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases hi : i < b
  · simp [hi]
  · have hge : b ≤ i := not_lt.mp hi
    simp [hi, hge, Nat.add_sub_of_le hge]

private theorem or_shiftLeft_two_reconstruct (x b : ℕ) :
    ((x &&& (2 ^ b - 1)) ||| (((x >>> b) &&& (2 ^ b - 1)) <<< b)) |||
      (((x >>> b) >>> b) <<< (b + b)) = x := by
  have hsh : ((x >>> b) >>> b) <<< (b + b) = (((x >>> b) >>> b) <<< b) <<< b := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_add, ← Nat.mul_assoc]
  have hdist : (((x >>> b) &&& (2 ^ b - 1)) <<< b) ||| ((((x >>> b) >>> b) <<< b) <<< b) =
      (((x >>> b) &&& (2 ^ b - 1)) ||| (((x >>> b) >>> b) <<< b)) <<< b := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.and_or_distrib_left]
  rw [Nat.or_assoc, hsh, hdist, or_shiftLeft_reconstruct (x >>> b) b, or_shiftLeft_reconstruct]

private theorem mod_shift_recover {u r C : ℕ} (hr : r < C) :
    u / C * C + ((u + r) % C + C - r) % C = u := by
  have hsub : (u + r) % C + C - r = (u + r) % C + (C - r) := by omega
  have hmod : ((u + r) % C + (C - r)) % C = u % C := by
    rw [Nat.mod_add_mod, show u + r + (C - r) = u + C by omega, Nat.add_mod_right]
  rw [hsub, hmod]
  have hdiv := Nat.div_add_mod u C
  linarith

private theorem quot_lt_fullQuotBits {c U n_max uVal : ℕ} (hth : kickThreshold c ≤ n_max)
    (hnU : n_max ≤ U) (hu : uVal < 2 ^ keyBits U) :
    ((uVal >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max <
      2 ^ fullQuotBits U n_max := by
  have h := mul_logLogFactor_le_bCharWhp hth
  have hadd_m : SuccinctWhp.bWhp n_max + (cubbyExp n_max + cubbyExp n_max) =
      bucketIndexBits n_max := by
    unfold SuccinctWhp.bWhp SuccinctWhp.bCharWhp cubbyExp bucketIndexBits at *
    omega
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.pow_add, hadd_m]
  have ha_eq := bucketIndexBits_add_fullQuotBits hnU
  rw [← ha_eq, Nat.pow_add] at hu
  exact Nat.div_lt_of_lt_mul hu

/-- Every `encodeKey c U n_max θ u` satisfies `EncodedKey.Valid U n_max` whenever
`kickThreshold c ≤ n_max` and `n_max ≤ U`. -/
theorem valid_encodeKey {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max) (hnU : n_max ≤ U)
    (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    (encodeKey c U n_max θ u).Valid U n_max := by
  have hcf_lo := (cubbiesPerFac_bounds hth).1
  have hcf_pos : 0 < cubbiesPerFac n_max := by omega
  have hmax_cf : max 1 (cubbiesPerFac n_max) = cubbiesPerFac n_max := max_eq_right hcf_pos
  have hu_lt_a : u.val < 2 ^ keyBits U := u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)
  unfold EncodedKey.Valid encodeKey
  refine ⟨Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _) (evalFacSeed_lt c U n_max θ _),
    ?_, ?_, (intraNREquiv c U n_max θ _ _).isLt, quot_lt_fullQuotBits hth hnU hu_lt_a⟩
  · change _ % max 1 (cubbiesPerFac n_max) < cubbiesPerFac n_max
    rw [hmax_cf]
    exact Nat.mod_lt _ hcf_pos
  · change ((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) /
        max 1 (cubbiesPerFac n_max) < 2
    rw [hmax_cf]
    have huCub_lt : (u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1) <
        cubbySize n_max := Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max)
    have h2cf : cubbySize n_max ≤ 2 * cubbiesPerFac n_max := by
      rw [cubbySize_eq_slabScale_pow]
      omega
    exact Nat.div_lt_of_lt_mul (by linarith)

/-- Exact deterministic left-invertibility of `encodeKey` on every 32-seed prefix bundle `θ`:
`decodeKey c U n_max θ (encodeKey c U n_max θ u) = u.val` for all `u : Fin U`. -/
theorem decodeKey_encodeKey (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    decodeKey c U n_max θ (encodeKey c U n_max θ u) = u.val := by
  let fBits := SuccinctWhp.bWhp n_max
  let sixEll := cubbyExp n_max
  let K := cubbySize n_max
  let C_f := max 1 (cubbiesPerFac n_max)
  let uFac := u.val &&& (2 ^ fBits - 1)
  let uRest := u.val >>> fBits
  let uCub := uRest &&& (K - 1)
  let uRest2 := uRest >>> sixEll
  let uSlot := uRest2 &&& (K - 1)
  let quot := uRest2 >>> sixEll
  let fac := uFac ^^^ evalFacSeed c U n_max θ uRest
  let inCub := fac ||| (uSlot <<< fBits) ||| (quot <<< (fBits + sixEll))
  let rShift := (evalSingleSeed c U n_max 1 θ 0 inCub (SuccinctWhp.bCharWhp n_max)) % C_f
  let cLocal := (uCub + rShift) % C_f
  let bWrap := uCub / C_f
  let pfx := fac ||| (cLocal <<< fBits)
  let inPre := pfx ||| (bWrap <<< (fBits + sixEll + 1)) ||| (quot <<< (fBits + sixEll + 2))
  let maskPre := evalSingleSeed c U n_max 2 θ 0 inPre sixEll
  let s1Fin : Fin K := ⟨(uSlot ^^^ maskPre) % K, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let sPrefFin := intraNREquiv c U n_max θ pfx s1Fin
  have henc : encodeKey c U n_max θ u = ⟨fac, cLocal, bWrap, sPrefFin.val, quot⟩ := rfl
  let sPrefMod : Fin K := ⟨sPrefFin.val % K, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let s1' := ((intraNREquiv c U n_max θ pfx).symm sPrefMod).val
  let uSlot' := s1' ^^^ maskPre
  let inCub' := fac ||| (uSlot' <<< fBits) ||| (quot <<< (fBits + sixEll))
  let rShift' := (evalSingleSeed c U n_max 1 θ 0 inCub' (SuccinctWhp.bCharWhp n_max)) % C_f
  let uCub' := (bWrap * C_f + (cLocal + C_f - rShift') % C_f) &&& (K - 1)
  let uRest' := uCub' ||| (uSlot' <<< sixEll) ||| (quot <<< (sixEll + sixEll))
  let uFac' := fac ^^^ evalFacSeed c U n_max θ uRest'
  have hdec : decodeKey c U n_max θ ⟨fac, cLocal, bWrap, sPrefFin.val, quot⟩ =
      uFac' ||| (uRest' <<< fBits) := rfl
  rw [henc, hdec]
  have hs1_lt : uSlot ^^^ maskPre < K :=
    Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt uRest2 sixEll)
      (Nat.and_two_pow_sub_one_lt _ sixEll)
  have hsPref_mod : sPrefMod = sPrefFin := Fin.ext (Nat.mod_eq_of_lt sPrefFin.isLt)
  have huSlot_eq : uSlot' = uSlot := by
    change ((intraNREquiv c U n_max θ pfx).symm sPrefMod).val ^^^ maskPre = uSlot
    rw [hsPref_mod, Equiv.symm_apply_apply]
    change (uSlot ^^^ maskPre) % K ^^^ maskPre = uSlot
    rw [Nat.mod_eq_of_lt hs1_lt, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hrShift_eq : rShift' = rShift := by
    change evalSingleSeed c U n_max 1 θ 0 (fac ||| (uSlot' <<< fBits) ||| _) _ % C_f = _
    rw [huSlot_eq]
  have huCub_eq : uCub' = uCub := by
    change (bWrap * C_f + (cLocal + C_f - rShift') % C_f) &&& (2 ^ sixEll - 1) = uCub
    rw [hrShift_eq, mod_shift_recover (Nat.mod_lt _ (by omega : 0 < C_f)),
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (Nat.and_two_pow_sub_one_lt uRest sixEll)
  have huRest_eq : uRest' = uRest := by
    change uCub' ||| (uSlot' <<< sixEll) ||| (quot <<< (sixEll + sixEll)) = uRest
    rw [huCub_eq, huSlot_eq]
    exact or_shiftLeft_two_reconstruct uRest sixEll
  have huFac_eq : uFac' = uFac := by
    change (uFac ^^^ evalFacSeed c U n_max θ uRest) ^^^ evalFacSeed c U n_max θ uRest' = uFac
    rw [huRest_eq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [huFac_eq, huRest_eq]
  exact or_shiftLeft_reconstruct u.val fBits

/-- `encodeKey c U n_max θ` is deterministically injective on `Fin U` for every seed `θ`. -/
theorem encodeKey_injective (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) :
    Function.Injective (encodeKey c U n_max θ) := fun u₁ u₂ heq =>
  Fin.ext (by rw [← decodeKey_encodeKey c U n_max θ u₁, ← decodeKey_encodeKey c U n_max θ u₂, heq])

/-- Named 14-word quotienting parameter record for parameter-free `Realizes .exact` compilation of
`encodeKeyGenProg`, `decodeKeyGenProg`, and `evalAuxKeyGenProg`. -/
structure QuotientParams where
  /-- Base word address `base + headerWords` of `Seed 0`. -/
  sBase0 : ℕ
  /-- Word stride `seedSpace c w n_max` between consecutive seeds. -/
  sStride : ℕ
  /-- Facility bit-width `SuccinctWhp.bWhp n_max`. -/
  fBits : ℕ
  /-- Facility bitmask `2 ^ SuccinctWhp.bWhp n_max - 1`. -/
  maskFac : ℕ
  /-- Half-block Feistel bit-width `3 * Dynamic.logLogFactor n_max`. -/
  threeEll : ℕ
  /-- Half-block Feistel bitmask `2 ^ (3 * Dynamic.logLogFactor n_max) - 1`. -/
  maskHalf : ℕ
  /-- Intra-cubby bit-width `cubbyExp n_max = 6 * Dynamic.logLogFactor n_max`. -/
  sixEll : ℕ
  /-- Intra-cubby slot bitmask `cubbySize n_max - 1`. -/
  maskCub : ℕ
  /-- Positive cubbies-per-facility count `max 1 (cubbiesPerFac n_max)`. -/
  cPerFac : ℕ
  /-- Quotient shift `SuccinctWhp.bWhp n_max + cubbyExp n_max` for `Seed 1`. -/
  shCubQ : ℕ
  /-- High prefix shift `SuccinctWhp.bWhp n_max + cubbyExp n_max + 1`. -/
  shPfxHi : ℕ
  /-- Quotient shift `SuccinctWhp.bWhp n_max + cubbyExp n_max + 2` for `Seed 2`. -/
  shPreQ : ℕ
  /-- Capacity-hash bitmask `2 ^ cubbyCapBits k n_max - 1`. -/
  maskCap : ℕ
  /-- Router tag bitmask `2 ^ bChunk n_max - 1`. -/
  maskBChunk : ℕ

/-- Faithful 14-word register encoding of `QuotientParams`:
* word `0`: `sBase0` (base word address of `Seed 0`),
* word `1`: `sStride` (word stride between consecutive seeds),
* word `2`: `fBits` (facility bit-width),
* word `3`: `maskFac` (facility bitmask),
* word `4`: `threeEll` (half-block Feistel bit-width),
* word `5`: `maskHalf` (half-block Feistel bitmask),
* word `6`: `sixEll` (intra-cubby bit-width),
* word `7`: `maskCub` (intra-cubby slot bitmask),
* word `8`: `cPerFac` (positive cubbies-per-facility count),
* word `9`: `shCubQ` (quotient shift for `Seed 1`),
* word `10`: `shPfxHi` (high prefix shift),
* word `11`: `shPreQ` (quotient shift for `Seed 2`),
* word `12`: `maskCap` (capacity-hash bitmask),
* word `13`: `maskBChunk` (router tag bitmask). -/
word_enc_structure encQuotientParams : QuotientParams where
  sBase0 : wordWords,
  sStride : wordWords,
  fBits : wordWords,
  maskFac : wordWords,
  threeEll : wordWords,
  maskHalf : wordWords,
  sixEll : wordWords,
  maskCub : wordWords,
  cPerFac : wordWords,
  shCubQ : wordWords,
  shPfxHi : wordWords,
  shPreQ : wordWords,
  maskCap : wordWords,
  maskBChunk : wordWords

/-- Construct `QuotientParams` for `(c, w, k, n_max, base)`. -/
@[expose] def mkQuotientParams (c w k n_max base : ℕ) : QuotientParams where
  sBase0 := base + headerWords
  sStride := seedSpace c w n_max
  fBits := SuccinctWhp.bWhp n_max
  maskFac := 2 ^ SuccinctWhp.bWhp n_max - 1
  threeEll := 3 * Dynamic.logLogFactor n_max
  maskHalf := 2 ^ (3 * Dynamic.logLogFactor n_max) - 1
  sixEll := cubbyExp n_max
  maskCub := cubbySize n_max - 1
  cPerFac := max 1 (cubbiesPerFac n_max)
  shCubQ := SuccinctWhp.bWhp n_max + cubbyExp n_max
  shPfxHi := SuccinctWhp.bWhp n_max + cubbyExp n_max + 1
  shPreQ := SuccinctWhp.bWhp n_max + cubbyExp n_max + 2
  maskCap := 2 ^ cubbyCapBits k n_max - 1
  maskBChunk := 2 ^ bChunk n_max - 1

/-- Shared runtime quotienting environment combining double-tabulation `HashParams` and
`QuotientParams` (`30` encoded words). -/
structure QEnv where
  /-- Underlying `BitPackedDoubleTabulation` hash configuration. -/
  hp : BitPackedDoubleTabulation.HashParams
  /-- Key-quotienting offsets, bit-widths, and masks. -/
  qp : QuotientParams

/-- Faithful 30-word register encoding of `QEnv`:
* words `0..15`: `hp` (`BitPackedDoubleTabulation.HashParams`, see
  `BitPackedDoubleTabulation.mkHashParams` for its 16-word sublayout),
* words `16..29`: `qp` (`QuotientParams`, see `encQuotientParams` for its 14-word sublayout). -/
word_enc_structure encQEnv : QEnv where
  hp : (Function.Embedding.refl BitPackedDoubleTabulation.HashParams),
  qp : encQuotientParams

/-- Construct the concrete `QEnv` for `(c, U, w, k, n_max, base)`. -/
@[expose] def mkQEnv (c U w k n_max base : ℕ) : QEnv :=
  ⟨BitPackedDoubleTabulation.mkHashParams w (SuccinctWhp.w0Whp U) (redBitsKick c n_max)
     (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max),
   mkQuotientParams c w k n_max base⟩

private theorem mkQEnv_hp (c U w k n_max base : ℕ) :
    (mkQEnv c U w k n_max base).hp =
      BitPackedDoubleTabulation.mkHashParams w (SuccinctWhp.w0Whp U) (redBitsKick c n_max)
        (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max) :=
  rfl

private theorem mkQEnv_qp (c U w k n_max base : ℕ) :
    (mkQEnv c U w k n_max base).qp = mkQuotientParams c w k n_max base := rfl

/-- Concrete parameter witness certifying `qenv = mkQEnv c U w k n_max base` and seed-multiplier
bounds in memory state `s` at word width `w`. -/
structure QuotientWitness (w c U k n_max base : ℕ) (qenv : QEnv) (s : Memory.State) : Prop where
  /-- Capacity lies in the large quotiented regime. -/
  hth : kickThreshold c ≤ n_max
  /-- Capacity fits in a `w`-bit word. -/
  hn : n_max < 2 ^ w
  /-- Capacity does not exceed the key universe. -/
  hnU : n_max ≤ U
  /-- Key universe fits in `w`-bit keys. -/
  hU : U ≤ 2 ^ w
  /-- Active 32-seed window address range fits in a `w`-bit word. -/
  hfit : Fits w (base + headerWords + 32 * seedSpace c w n_max)
  /-- Stage-1 odd multipliers for `Seeds 0..31` fit in `SuccinctWhp.w0Whp U - 1` bits. -/
  halpha : ∀ idx < 32,
    s.mem (seedBase c w n_max base idx) ≤ 2 ^ (SuccinctWhp.w0Whp U - 1) - 1
  /-- Environment equals `mkQEnv c U w k n_max base`. -/
  hqenv : qenv = mkQEnv c U w k n_max base

/-- Existential well-formedness of `qenv : QEnv` in state `s` at word width `w`. -/
@[expose] def QuotientEnv (w : ℕ) (qenv : QEnv) (s : Memory.State) : Prop :=
  ∃ c U k n_max base, QuotientWitness w c U k n_max base qenv s

/-- Build a `QuotientWitness` from a `SeedPrefixRep` on the active 32-seed window. -/
theorem quotientWitness_of_seedPrefixRep {c U w k n_max base : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w)
    (hfit : Fits w (base + headerWords + 32 * seedSpace c w n_max))
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem) :
    QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s :=
  ⟨hth, hn, hnU, hU, hfit, fun idx hidx => by
    rw [(hrep ⟨idx, hidx⟩).1]
    exact Nat.le_sub_one_of_lt (θ ⟨idx, hidx⟩).1.isLt, rfl⟩

/-- Build a `QuotientEnv` from a `SeedPrefixRep` on the active 32-seed window. -/
theorem quotientEnv_of_seedPrefixRep {c U w k n_max base : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w)
    (hfit : Fits w (base + headerWords + 32 * seedSpace c w n_max))
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem) :
    QuotientEnv w (mkQEnv c U w k n_max base) s :=
  ⟨c, U, k, n_max, base, quotientWitness_of_seedPrefixRep hth hn hnU hU hfit hrep⟩

private structure KickGeom (U w n_max : ℕ) : Prop where
  hm_ge : 26224640 ≤ Nat.log 2 n_max
  hm_lt_w : Nat.log 2 n_max < w
  hm_le_a : Nat.log 2 n_max ≤ keyBits U
  ha_le_w : keyBits U ≤ w
  hmax_a : SuccinctWhp.w0Whp U = keyBits U
  hell1 : 1 ≤ Dynamic.logLogFactor n_max
  h640 : 640 * Dynamic.logLogFactor n_max ≤ SuccinctWhp.bCharWhp n_max
  h4b : 4 * SuccinctWhp.bCharWhp n_max ≤ Nat.log 2 n_max
  hadd_m : SuccinctWhp.bWhp n_max + cubbyExp n_max + cubbyExp n_max = Nat.log 2 n_max
  hcf_pos : 0 < cubbiesPerFac n_max
  hcf_lt : cubbiesPerFac n_max < 2 ^ (cubbyExp n_max + 1)
  h2cf : 2 ^ cubbyExp n_max ≤ 2 * cubbiesPerFac n_max

private theorem kickGeom_of_params {c U w n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w) (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w) :
    KickGeom U w n_max := by
  have hm_ge := log_ge_of_kickThreshold hth
  have hm_lt_w : Nat.log 2 n_max < w :=
    Nat.log_lt_of_lt_pow (lt_of_lt_of_le (Nat.two_pow_pos _) hth).ne' hn
  have hm_le_a : Nat.log 2 n_max ≤ keyBits U := bucketIndexBits_le_keyBits hnU
  have ha_le_w : keyBits U ≤ w := Nat.clog_le_of_le_pow hU
  have h640 := mul_logLogFactor_le_bCharWhp hth
  have h4b : 4 * SuccinctWhp.bCharWhp n_max ≤ Nat.log 2 n_max := Nat.mul_div_le _ 4
  have ⟨hcf_lo, hcf_lt⟩ := cubbiesPerFac_bounds hth
  refine ⟨hm_ge, hm_lt_w, hm_le_a, ha_le_w, max_eq_right (by omega), Dynamic.one_le_logLogFactor _,
    h640, h4b, ?_, by omega, hcf_lt, ?_⟩
  · unfold SuccinctWhp.bWhp cubbyExp
    omega
  · change cubbySize n_max ≤ 2 * cubbiesPerFac n_max
    rw [cubbySize_eq_slabScale_pow]
    omega

private theorem fits_of_lt_pow64 {w c U k n_max base : ℕ} {qenv : QEnv} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base qenv s) {x : ℕ} (hx : x < 2 ^ 64) : Fits w x := by
  have g := kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU
  exact hx.trans (Nat.pow_lt_pow_right Nat.one_lt_two
    (by have := g.hm_ge; have := g.hm_lt_w; omega))

private theorem maskM_shift_add_one_eq (w w₀ R c_tab d b_char M_out : ℕ) (hw₀ : 0 < w₀) :
    (BitPackedDoubleTabulation.hpMaskM
      (BitPackedDoubleTabulation.mkHashParams w w₀ R c_tab d b_char M_out) <<< 1) + 1 =
      2 ^ w₀ - 1 := by
  dsimp only [BitPackedDoubleTabulation.hpMaskM_mk]
  rw [Nat.shiftLeft_eq, pow_one]
  have h1 : 1 ≤ 2 ^ (w₀ - 1) := Nat.two_pow_pos _
  have h2 : 2 ^ w₀ = 2 ^ (w₀ - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hw₀, Nat.pow_succ]
  omega

private theorem le_maskM_of_lt_keyBits {w c U k n_max base : ℕ} {qenv : QEnv} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base qenv s) {x e : ℕ}
    (hx : x < 2 ^ e) (he : e ≤ keyBits U) :
    Fits w x ∧ x ≤ (BitPackedDoubleTabulation.hpMaskM qenv.hp <<< 1) + 1 := by
  have g := kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU
  have hx_a : x < 2 ^ keyBits U := hx.trans_le (Nat.pow_le_pow_right two_pos he)
  refine ⟨hx_a.trans_le (Nat.pow_le_pow_right two_pos g.ha_le_w), ?_⟩
  rw [hw.hqenv]
  dsimp only [mkQEnv]
  rw [maskM_shift_add_one_eq _ _ _ _ _ _ _ (SuccinctWhp.w0Whp_pos U), g.hmax_a]
  omega

private theorem lt_keyBits_of_le_maskM {w c U k n_max base : ℕ} {qenv : QEnv} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base qenv s) {x : ℕ}
    (hx : x ≤ (BitPackedDoubleTabulation.hpMaskM qenv.hp <<< 1) + 1) :
    x < 2 ^ keyBits U := by
  have g := kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU
  rw [hw.hqenv] at hx
  dsimp only [mkQEnv] at hx
  rw [maskM_shift_add_one_eq _ _ _ _ _ _ _ (SuccinctWhp.w0Whp_pos U), g.hmax_a] at hx
  have := Nat.two_pow_pos (keyBits U)
  omega

private theorem hashEnv_of_params {w c U k n_max base idx : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w) (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w)
    (hfit : Fits w (base + headerWords + 32 * seedSpace c w n_max)) (hidx : idx < 32) :
    let qenv := mkQEnv c U w k n_max base
    Fits w (idx * qenv.qp.sStride) ∧
    Fits w (qenv.qp.sBase0 + idx * qenv.qp.sStride) ∧
    BitPackedDoubleTabulation.HashEnv w qenv.hp (qenv.qp.sBase0 + idx * qenv.qp.sStride) := by
  have g := kickGeom_of_params hth hn hnU hU
  dsimp only [mkQEnv, mkQuotientParams]
  have hsp_end : base + headerWords + idx * seedSpace c w n_max + seedSpace c w n_max ≤
      base + headerWords + 32 * seedSpace c w n_max := by
    have hmul : (idx + 1) * seedSpace c w n_max ≤ 32 * seedSpace c w n_max :=
      Nat.mul_le_mul_right _ hidx
    linarith
  have hfit_end := hfit.of_le hsp_end
  have hfit_base := hfit_end.of_le (Nat.le_add_right _ _)
  refine ⟨hfit_base.of_le (Nat.le_add_left _ _), hfit_base, ?_⟩
  have hb_pos : 0 < SuccinctWhp.bCharWhp n_max := by
    have := g.hm_ge
    unfold SuccinctWhp.bCharWhp
    omega
  have hb_lt : SuccinctWhp.bCharWhp n_max < w := by
    have := g.h4b
    have := g.hm_lt_w
    omega
  have h1_le : 1 ≤ numHashSeeds c := (by decide : 1 ≤ 64).trans (sixtyFour_le_numHashSeeds c)
  have hone_bits :
      BitPackedDoubleTabulation.topEntries (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) *
        SuccinctWhp.bCharWhp n_max +
      BitPackedDoubleTabulation.botEntries (dTabKick c) (SuccinctWhp.bCharWhp n_max) *
        SuccinctWhp.bCharWhp n_max ≤ n_max :=
    (Nat.le_mul_of_pos_left _ h1_le).trans (hashTotalBits_le_nMax hth)
  have htop_lt : BitPackedDoubleTabulation.topEntries (cTabKick c) (dTabKick c)
      (SuccinctWhp.bCharWhp n_max) < 2 ^ w :=
    ((Nat.le_mul_of_pos_right _ hb_pos).trans ((Nat.le_add_right _ _).trans hone_bits)).trans_lt hn
  have hbot_lt : BitPackedDoubleTabulation.botEntries (dTabKick c)
      (SuccinctWhp.bCharWhp n_max) < 2 ^ w :=
    ((Nat.le_mul_of_pos_right _ hb_pos).trans ((Nat.le_add_left _ _).trans hone_bits)).trans_lt hn
  have hd_pos : 0 < dTabKick c := by
    unfold dTabKick qTabKick SuccinctWhp.qTabWhp
    positivity
  have hc1_lt : cTabKick c + 1 < 2 ^ w :=
    ((Nat.le_mul_of_pos_right _ hd_pos).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))).trans_lt htop_lt
  have hd_lt : dTabKick c < 2 ^ w :=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans_lt hbot_lt
  have hw_pos : 0 < w := by
    have := g.hm_ge
    have := g.hm_lt_w
    omega
  exact ⟨SuccinctWhp.w0Whp U, redBitsKick c n_max, cTabKick c, dTabKick c,
    SuccinctWhp.bCharWhp n_max, SuccinctWhp.bCharWhp n_max, hw_pos, SuccinctWhp.w0Whp_pos U,
    by rw [g.hmax_a]; exact g.ha_le_w, hb_lt, hb_lt.le, htop_lt, hbot_lt, hc1_lt, hd_lt,
    hfit_end, rfl⟩

private theorem hashEnv_of_witness {w c U k n_max base : ℕ} {qenv : QEnv} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base qenv s) {idx : ℕ} (hidx : idx < 32) :
    Fits w (idx * qenv.qp.sStride) ∧
    Fits w (qenv.qp.sBase0 + idx * qenv.qp.sStride) ∧
    s.mem (qenv.qp.sBase0 + idx * qenv.qp.sStride) ≤
      BitPackedDoubleTabulation.hpMaskM qenv.hp ∧
    BitPackedDoubleTabulation.HashEnv w qenv.hp (qenv.qp.sBase0 + idx * qenv.qp.sStride) := by
  have ⟨h1, h2, h3⟩ := hashEnv_of_params (k := k) hw.hth hw.hn hw.hnU hw.hU hw.hfit hidx
  rw [hw.hqenv]
  exact ⟨h1, h2, by
    dsimp only [mkQEnv, BitPackedDoubleTabulation.hpMaskM_mk, mkQuotientParams]
    exact hw.halpha idx hidx, h3⟩

/-- Every one of the `30` words of `encQEnv (mkQEnv c U w k n_max base)` fits in `w` bits. -/
theorem fits_encQEnv {w c U k n_max base : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w) (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w)
    (hfit : Fits w (base + headerWords + 32 * seedSpace c w n_max)) :
    ∀ j, Fits w (encQEnv (mkQEnv c U w k n_max base) j) := by
  obtain ⟨hm_ge, hm_lt_w, _, _, _, _, h640, h4b, hadd_m, hcf_pos, hcf_lt, _⟩ :=
    kickGeom_of_params hth hn hnU hU
  have ⟨_, _, henv0⟩ := hashEnv_of_params (k := k) hth hn hnU hU hfit (idx := 0) (by decide)
  have hhpFits := BitPackedDoubleTabulation.fits_mkHashParams henv0
  have hbase : Fits w (base + headerWords) := hfit.of_le (Nat.le_add_right _ _)
  have hstride : Fits w (seedSpace c w n_max) :=
    hfit.of_le ((Nat.le_mul_of_pos_left _ (by decide : 0 < 32)).trans (Nat.le_add_left _ _))
  have hpow_lt {e : ℕ} (he : e < w) : Fits w (2 ^ e - 1) :=
    (Nat.sub_lt (Nat.two_pow_pos e) one_pos).trans (Nat.pow_lt_pow_right Nat.one_lt_two he)
  have hnat_lt {x : ℕ} (hx : x < w) : Fits w x := hx.trans Nat.lt_two_pow_self
  have hcap := cubbyCapBits_le_two_mul_cubbyExp k n_max
  unfold SuccinctWhp.bWhp at hadd_m
  unfold cubbyExp at hadd_m hcap hcf_lt
  have hcf_fit : Fits w (max 1 (cubbiesPerFac n_max)) := by
    rw [max_eq_right hcf_pos]
    exact hcf_lt.trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  refine encQEnv_fits hhpFits ?_
  rw [mkQEnv_qp]
  refine encQuotientParams_fits (a := mkQuotientParams c w k n_max base)
    hbase hstride ?_ ?_ ?_ ?_ ?_ ?_ hcf_fit ?_ ?_ ?_ ?_ ?_ <;>
    dsimp only [mkQuotientParams, SuccinctWhp.bWhp, cubbySize, cubbyExp, bChunk]
  · exact hnat_lt (by omega)
  · exact hpow_lt (by omega)
  · exact hnat_lt (by omega)
  · exact hpow_lt (by omega)
  · exact hnat_lt (by omega)
  · exact hpow_lt (by omega)
  · exact hnat_lt (by omega)
  · exact hnat_lt (by omega)
  · exact hnat_lt (by omega)
  · exact hpow_lt (by omega)
  · exact hpow_lt (by omega)

private theorem evalGenPre_of_witness {w c U k n_max base : ℕ} {qenv : QEnv} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base qenv s) {idx salt uVal : ℕ}
    (hidx : idx < 32) (hsalt : salt < 5)
    (hu : uVal ≤ (BitPackedDoubleTabulation.hpMaskM qenv.hp <<< 1) + 1) :
    BitPackedDoubleTabulation.EvalGenPre w
      (qenv.hp, ((qenv.qp.sBase0 + idx * qenv.qp.sStride, salt), uVal)) s := by
  have g := kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU
  obtain ⟨_, _, hα_le, henv⟩ := hashEnv_of_witness hw hidx
  refine ⟨henv, hα_le, ?_, hu⟩
  rw [hw.hqenv]
  dsimp only [mkQEnv, BitPackedDoubleTabulation.hpPowB_mk]
  have hb_ge : 16 ≤ SuccinctWhp.bCharWhp n_max := by
    have := g.hm_ge
    unfold SuccinctWhp.bCharWhp
    omega
  exact (by omega : salt < 2 ^ 3).trans_le (Nat.pow_le_pow_right two_pos (by omega))

private theorem multiLimbPre_fac_of_witness {w c U k n_max base : ℕ} {qenv : QEnv}
    {s : Memory.State} (hw : QuotientWitness w c U k n_max base qenv s) {uVal : ℕ}
    (hu : uVal ≤ (BitPackedDoubleTabulation.hpMaskM qenv.hp <<< 1) + 1) :
    MultiLimbDoubleTabulation.MultiLimbPre w
      ⟨qenv.hp, qenv.qp.sBase0, uVal, 0, 5, qenv.qp.fBits⟩ s := by
  have g := kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU
  obtain ⟨_, _, hα_le, henv⟩ := hashEnv_of_witness hw (idx := 0) (by decide)
  simp only [Nat.zero_mul, Nat.add_zero] at hα_le henv
  refine ⟨henv, hα_le, hu, ?_, ?_, ?_⟩
  · rw [hw.hqenv]
    dsimp only [mkQEnv, mkQuotientParams]
    have := g.hm_lt_w
    unfold SuccinctWhp.bWhp
    omega
  · rw [hw.hqenv]
    dsimp only [mkQEnv, BitPackedDoubleTabulation.hpPowB_mk]
    have hb_ge : 16 ≤ SuccinctWhp.bCharWhp n_max := by
      have := g.hm_ge
      unfold SuccinctWhp.bCharWhp
      omega
    exact (by decide : 0 + 5 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right two_pos (by omega))
  · rw [hw.hqenv]
    dsimp only [mkQEnv, BitPackedDoubleTabulation.hpBChar_mk, Fits]
    have h5b : 5 * SuccinctWhp.bCharWhp n_max < 2 * w := by
      have := g.h4b
      have := g.hm_lt_w
      omega
    have h2w : 2 * w ≤ 2 ^ w := by
      have hw_pos : 0 < w := by
        have := g.hm_ge
        have := g.hm_lt_w
        omega
      have hw1 : w - 1 < 2 ^ (w - 1) := Nat.lt_two_pow_self
      have hpow : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hw_pos, Nat.pow_succ, Nat.mul_two]
      omega
    omega

private theorem inCub_lt {U w n_max fac uSlot quot : ℕ} (g : KickGeom U w n_max)
    (hfac : fac < 2 ^ SuccinctWhp.bWhp n_max) (hslot : uSlot < 2 ^ cubbyExp n_max)
    (hquot : quot < 2 ^ fullQuotBits U n_max) :
    let e := keyBits U - cubbyExp n_max
    uSlot <<< SuccinctWhp.bWhp n_max < 2 ^ e ∧
    quot <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max) < 2 ^ e ∧
    fac ||| (uSlot <<< SuccinctWhp.bWhp n_max) < 2 ^ e ∧
    (fac ||| (uSlot <<< SuccinctWhp.bWhp n_max)) |||
      (quot <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max)) < 2 ^ e := by
  have h1 : uSlot <<< SuccinctWhp.bWhp n_max < 2 ^ (keyBits U - cubbyExp n_max) :=
    shiftLeft_lt_two_pow_of_lt hslot (by have := g.hadd_m; have := g.hm_le_a; omega)
  have h2 : quot <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max) < 2 ^ (keyBits U - cubbyExp n_max) :=
    shiftLeft_lt_two_pow_of_lt hquot (by
      unfold fullQuotBits bucketIndexBits
      have := g.hadd_m
      have := g.hm_le_a
      omega)
  have h3 := Nat.or_lt_two_pow
    (hfac.trans_le (Nat.pow_le_pow_right two_pos
      (by have := g.hadd_m; have := g.hm_le_a; omega))) h1
  exact ⟨h1, h2, h3, Nat.or_lt_two_pow h3 h2⟩

private theorem pfx_inPre_lt {U w n_max fac cLocal bWrap quot : ℕ} (g : KickGeom U w n_max)
    (hfac : fac < 2 ^ SuccinctWhp.bWhp n_max) (hcLocal : cLocal < cubbiesPerFac n_max)
    (hbWrap : bWrap < 2) (hquot : quot < 2 ^ fullQuotBits U n_max) :
    let shPfx := SuccinctWhp.bWhp n_max + cubbyExp n_max + 1
    let pfx := fac ||| (cLocal <<< SuccinctWhp.bWhp n_max)
    let e := keyBits U - cubbyExp n_max + 2
    cLocal <<< SuccinctWhp.bWhp n_max < 2 ^ shPfx ∧
    pfx < 2 ^ shPfx ∧
    bWrap <<< shPfx < 2 ^ e ∧
    quot <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2) < 2 ^ e ∧
    pfx ||| (bWrap <<< shPfx) < 2 ^ e ∧
    (pfx ||| (bWrap <<< shPfx)) |||
      (quot <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2)) < 2 ^ e ∧
    e ≤ keyBits U := by
  have hc_lt : cLocal < 2 ^ (cubbyExp n_max + 1) := hcLocal.trans g.hcf_lt
  have hshCub : cLocal <<< SuccinctWhp.bWhp n_max <
      2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1) :=
    shiftLeft_lt_two_pow_of_lt hc_lt (by omega)
  have hpfx : fac ||| (cLocal <<< SuccinctWhp.bWhp n_max) <
      2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1) :=
    Nat.or_lt_two_pow (hfac.trans_le (Nat.pow_le_pow_right two_pos (by omega))) hshCub
  have hshWrap : bWrap <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1) <
      2 ^ (keyBits U - cubbyExp n_max + 2) :=
    shiftLeft_lt_two_pow_of_lt (show bWrap < 2 ^ 1 from hbWrap)
      (by have := g.hadd_m; have := g.hm_le_a; omega)
  have hshQ : quot <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2) <
      2 ^ (keyBits U - cubbyExp n_max + 2) :=
    shiftLeft_lt_two_pow_of_lt hquot
      (by unfold fullQuotBits bucketIndexBits; have := g.hadd_m; have := g.hm_le_a; omega)
  have h1 := Nat.or_lt_two_pow
    (hpfx.trans_le (Nat.pow_le_pow_right two_pos (by have := g.hadd_m; have := g.hm_le_a; omega)))
    hshWrap
  have he : keyBits U - cubbyExp n_max + 2 ≤ keyBits U := by
    have := g.hell1
    have := g.hadd_m
    have := g.hm_le_a
    unfold cubbyExp at *
    omega
  exact ⟨hshCub, hpfx, hshWrap, hshQ, h1, Nat.or_lt_two_pow h1 hshQ, he⟩

private theorem uRest_reconstruct_lt {U w n_max uCub uSlot quot uFac : ℕ}
    (g : KickGeom U w n_max) (huCub : uCub < 2 ^ cubbyExp n_max)
    (huSlot : uSlot < 2 ^ cubbyExp n_max) (hquot : quot < 2 ^ fullQuotBits U n_max)
    (huFac : uFac < 2 ^ SuccinctWhp.bWhp n_max) :
    let e := keyBits U - SuccinctWhp.bWhp n_max
    let uRest := (uCub ||| (uSlot <<< cubbyExp n_max)) |||
      (quot <<< (cubbyExp n_max + cubbyExp n_max))
    uSlot <<< cubbyExp n_max < 2 ^ e ∧
    quot <<< (cubbyExp n_max + cubbyExp n_max) < 2 ^ e ∧
    uCub ||| (uSlot <<< cubbyExp n_max) < 2 ^ e ∧
    uRest < 2 ^ e ∧
    uRest <<< SuccinctWhp.bWhp n_max < 2 ^ keyBits U ∧
    uFac ||| (uRest <<< SuccinctWhp.bWhp n_max) < 2 ^ keyBits U := by
  have h1 : uSlot <<< cubbyExp n_max < 2 ^ (keyBits U - SuccinctWhp.bWhp n_max) :=
    shiftLeft_lt_two_pow_of_lt huSlot (by have := g.hadd_m; have := g.hm_le_a; omega)
  have h2 : quot <<< (cubbyExp n_max + cubbyExp n_max) <
      2 ^ (keyBits U - SuccinctWhp.bWhp n_max) :=
    shiftLeft_lt_two_pow_of_lt hquot
      (by unfold fullQuotBits bucketIndexBits; have := g.hadd_m; have := g.hm_le_a; omega)
  have h3 := Nat.or_lt_two_pow
    (huCub.trans_le (Nat.pow_le_pow_right two_pos (by have := g.hadd_m; have := g.hm_le_a; omega)))
    h1
  have huRest := Nat.or_lt_two_pow h3 h2
  have hshRest : ((uCub ||| (uSlot <<< cubbyExp n_max)) |||
      (quot <<< (cubbyExp n_max + cubbyExp n_max))) <<< SuccinctWhp.bWhp n_max < 2 ^ keyBits U :=
    shiftLeft_lt_two_pow_of_lt huRest (by have := g.hadd_m; have := g.hm_le_a; omega)
  have hfinal := Nat.or_lt_two_pow
    (huFac.trans_le (Nat.pow_le_pow_right two_pos (by have := g.hadd_m; have := g.hm_le_a; omega)))
    hshRest
  exact ⟨h1, h2, h3, huRest, hshRest, hfinal⟩

private theorem nrIn_lt {U w n_max pfx inHalf : ℕ} (g : KickGeom U w n_max)
    (hpfx : pfx < 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))
    (hin : inHalf < 2 ^ (3 * Dynamic.logLogFactor n_max)) :
    let sh := SuccinctWhp.bWhp n_max + cubbyExp n_max + 1
    inHalf <<< sh < 2 ^ Nat.log 2 n_max ∧
    pfx ||| (inHalf <<< sh) < 2 ^ Nat.log 2 n_max := by
  have hsum : SuccinctWhp.bWhp n_max + cubbyExp n_max + 1 + 3 * Dynamic.logLogFactor n_max ≤
      Nat.log 2 n_max := by
    have := g.hadd_m
    have := g.hell1
    unfold cubbyExp at *
    omega
  have hsh : inHalf <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1) < 2 ^ Nat.log 2 n_max :=
    shiftLeft_lt_two_pow_of_lt hin (by omega)
  exact ⟨hsh, Nat.or_lt_two_pow (hpfx.trans_le (Nat.pow_le_pow_right two_pos (by omega))) hsh⟩

private structure NrIntraEnv where
  qenv : QEnv
  pfx : ℕ
  dir : ℕ

private word_enc_structure encNrIntraEnv : NrIntraEnv where
  qenv : encQEnv,
  pfx : wordWords,
  dir : wordWords

private structure NrIntraState where
  j : ℕ
  lo : ℕ
  hi : ℕ

private word_enc_structure encNrIntraState : NrIntraState where
  j : wordWords,
  lo : wordWords,
  hi : wordWords

private instance : WordEncoding NrIntraState := ⟨3, encNrIntraState⟩

private structure NrIntraLoopInput where
  qenv : QEnv
  pfx : ℕ
  dir : ℕ
  sIn : ℕ
  nRounds : ℕ

private word_enc_structure encNrIntraLoopInput : NrIntraLoopInput where
  qenv : encQEnv,
  pfx : wordWords,
  dir : wordWords,
  sIn : wordWords,
  nRounds : wordWords

private def nrIntraStepGenProg (d : NrIntraEnv × NrIntraState) : Memory.Prog NrIntraState := do
  let env := d.1
  let st := d.2
  let hp := env.qenv.hp
  let qp := env.qenv.qp
  let idx ←
    if env.dir = 0 then
      let c3 ← pure 3
      pure (c3 + st.j)
    else
      let c23 ← pure 23
      pure (c23 - st.j)
  let off ← pure (idx * qp.sStride)
  let sBase ← pure (qp.sBase0 + off)
  let c3 ← pure 3
  let rem ← pure (st.j % c3)
  let c1 ← pure 1
  let inHalf ← if rem = c1 then pure st.hi else pure st.lo
  let shHalf ← pure (inHalf <<< qp.shPfxHi)
  let uVal ← pure (env.pfx ||| shHalf)
  let c0 ← pure 0
  let raw ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase, c0), uVal))
  let mVal ← pure (raw &&& qp.maskHalf)
  let jNext ← pure (st.j + c1)
  if rem = c1 then
    let loNext ← pure (st.lo ^^^ mVal)
    pure ⟨jNext, loNext, st.hi⟩
  else
    let hiNext ← pure (st.hi ^^^ mVal)
    pure ⟨jNext, st.lo, hiNext⟩

private structure NrIntraStepPre (w : ℕ) (d : NrIntraEnv × NrIntraState)
    (s : Memory.State) : Prop where
  env : QuotientEnv w d.1.qenv s
  jLt : d.2.j < 21
  dirFit : Fits w d.1.dir
  pfxLt : d.1.pfx < 2 ^ d.1.qenv.qp.shPfxHi
  loLt : d.2.lo < 2 ^ d.1.qenv.qp.threeEll
  hiLt : d.2.hi < 2 ^ d.1.qenv.qp.threeEll

private theorem memoryCost_nrIntraStepGenProg (d : NrIntraEnv × NrIntraState) (s : Memory.State) :
    memoryCost (nrIntraStepGenProg d) s =
      1 + 2 * BitPackedDoubleTabulation.hpD d.1.qenv.hp *
        (BitPackedDoubleTabulation.hpCTab d.1.qenv.hp + 2) := by
  unfold nrIntraStepGenProg
  by_cases hdir : d.1.dir = 0 <;> by_cases hrem : d.2.j % 3 = 1 <;>
    simp only [hdir, hrem, ↓reduceIte, pure_bind, memoryCost_bind',
      BitPackedDoubleTabulation.memoryCost_evalGenProg, memoryCost_pure, Nat.add_zero]

private theorem memoryCost_nrIntraStepGenProg_pos (d : NrIntraEnv × NrIntraState)
    (s : Memory.State) : 1 ≤ memoryCost (nrIntraStepGenProg d) s := by
  rw [memoryCost_nrIntraStepGenProg]
  omega

private theorem clientState_nrIntraStepGenProg (d : NrIntraEnv × NrIntraState)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (nrIntraStepGenProg d) = s := by
  unfold nrIntraStepGenProg
  by_cases hdir : d.1.dir = 0 <;> by_cases hrem : d.2.j % 3 = 1 <;>
    simp only [hdir, hrem, ↓reduceIte, pure_bind] <;>
    rw [StateTransitionSpec.clientState_bind, BitPackedDoubleTabulation.clientState_evalGenProg] <;>
    rfl

private theorem clientResult_nrIntraStepGenProg (env : NrIntraEnv) (j lo hi : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (nrIntraStepGenProg (env, ⟨j, lo, hi⟩)) =
      let idx := if env.dir = 0 then 3 + j else 23 - j
      let sBase := env.qenv.qp.sBase0 + idx * env.qenv.qp.sStride
      let inHalf := if j % 3 = 1 then hi else lo
      let uVal := env.pfx ||| (inHalf <<< env.qenv.qp.shPfxHi)
      let raw := (Memory.spec 0).clientResult s
        (BitPackedDoubleTabulation.evalGenProg (env.qenv.hp, ((sBase, 0), uVal)))
      let mVal := raw &&& env.qenv.qp.maskHalf
      if j % 3 = 1 then ⟨j + 1, lo ^^^ mVal, hi⟩ else ⟨j + 1, lo, hi ^^^ mVal⟩ := by
  unfold nrIntraStepGenProg
  by_cases hdir : env.dir = 0 <;> by_cases hrem : j % 3 = 1 <;>
    simp only [hdir, hrem, ↓reduceIte, pure_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_pure]

private theorem realizes_nrIntraStepGen :
    Realizes .exact nrIntraStepGenProg
      (appendWords encNrIntraEnv encNrIntraState) encNrIntraState
      NrIntraStepPre (fun _ _ => 0) := by
  unfold nrIntraStepGenProg
  realize [BitPackedDoubleTabulation.realizes_evalGen]
  all_goals
    rcases d with ⟨⟨qenv, pfx, dir⟩, ⟨j, lo, hi⟩⟩
    obtain ⟨⟨c, U, k, n_max, base, hw⟩, hj, hdir, hpfx, hlo, hhi⟩ := h
    dsimp only at hw hj hdir hpfx hlo hhi ⊢
    have g := kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU
    have hpfx' : pfx < 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1) := by
      rw [hw.hqenv] at hpfx
      exact hpfx
    have hlo' : lo < 2 ^ (3 * Dynamic.logLogFactor n_max) := by
      rw [hw.hqenv] at hlo
      exact hlo
    have hhi' : hi < 2 ^ (3 * Dynamic.logLogFactor n_max) := by
      rw [hw.hqenv] at hhi
      exact hhi
    have hnrLo := nrIn_lt g hpfx' hlo'
    have hnrHi := nrIn_lt g hpfx' hhi'
    have hloMask := le_maskM_of_lt_keyBits hw hnrLo.2 g.hm_le_a
    have hhiMask := le_maskM_of_lt_keyBits hw hnrHi.2 g.hm_le_a
    have hshFit : ∀ {x}, x < 2 ^ Nat.log 2 n_max → Fits w x :=
      fun hx => hx.trans (Nat.pow_lt_pow_right Nat.one_lt_two g.hm_lt_w)
    have hxorFit : ∀ {half raw}, half < 2 ^ (3 * Dynamic.logLogFactor n_max) →
        Fits w (half ^^^ (raw &&& qenv.qp.maskHalf)) := fun {half raw} hhalf => by
      have hm : raw &&& qenv.qp.maskHalf < 2 ^ (3 * Dynamic.logLogFactor n_max) := by
        rw [hw.hqenv]
        exact Nat.and_two_pow_sub_one_lt _ _
      exact (Nat.xor_lt_two_pow hhalf hm).trans (Nat.pow_lt_pow_right Nat.one_lt_two
        (by have := g.hadd_m; have := g.hm_lt_w; unfold cubbyExp at *; omega))
    have hqsh : qenv.qp.shPfxHi = SuccinctWhp.bWhp n_max + cubbyExp n_max + 1 := by
      rw [hw.hqenv]
      rfl
    first
    | omega
    | exact fits_of_lt_pow64 hw (by omega)
    | exact (hashEnv_of_witness hw (by omega)).1
    | exact (hashEnv_of_witness hw (by omega)).2.1
    | exact hshFit (hqsh ▸ hnrLo.1)
    | exact hshFit (hqsh ▸ hnrHi.1)
    | exact hqsh ▸ hloMask.1
    | exact hqsh ▸ hhiMask.1
    | exact evalGenPre_of_witness hw (by omega) (by decide) (hqsh ▸ hloMask.2)
    | exact evalGenPre_of_witness hw (by omega) (by decide) (hqsh ▸ hhiMask.2)
    | exact hxorFit hlo'
    | exact hxorFit hhi'

private def nrIntraLoopInnerGenProg (p : (NrIntraEnv × NrIntraState) × ℕ) :
    Memory.Prog NrIntraState :=
  iterate nrIntraStepGenProg p.1.1 p.2 p.1.2

private theorem realizes_nrIntraLoopInnerGen :
    Realizes .exact nrIntraLoopInnerGenProg
      (appendWords (appendWords encNrIntraEnv encNrIntraState) wordWords) encNrIntraState
      (fun w p s => iterationSafe nrIntraStepGenProg NrIntraStepPre w p.1.1 p.2 p.1.2 s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ encNrIntraEnv encNrIntraState
    realizes_nrIntraStepGen memoryCost_nrIntraStepGenProg_pos

private def nrIntraLoopGenProg (d : NrIntraLoopInput) : Memory.Prog ℕ := do
  let qp := d.qenv.qp
  let lo0 ← pure (d.sIn &&& qp.maskHalf)
  let hi0 ← pure (d.sIn >>> qp.threeEll)
  let c0 ← pure 0
  let res ← nrIntraLoopInnerGenProg ((⟨d.qenv, d.pfx, d.dir⟩, ⟨c0, lo0, hi0⟩), d.nRounds)
  let shHi ← pure (res.hi <<< qp.threeEll)
  pure (res.lo ||| shHi)

private structure NrIntraLoopPre (w : ℕ) (d : NrIntraLoopInput) (s : Memory.State) : Prop where
  env : QuotientEnv w d.qenv s
  nLe : d.nRounds ≤ 21
  dirFit : Fits w d.dir
  pfxLt : d.pfx < 2 ^ d.qenv.qp.shPfxHi
  sInLt : d.sIn < 2 ^ d.qenv.qp.sixEll

private theorem nrIntraLoop_stepInv {w : ℕ} {d : NrIntraLoopInput} {s : Memory.State}
    (hpre : NrIntraLoopPre w d s)
    (hmask : d.qenv.qp.maskHalf = 2 ^ d.qenv.qp.threeEll - 1)
    (rem : ℕ) (st : NrIntraState) (t : Memory.State)
    (hI : st.j + (rem + 1) = d.nRounds ∧ st.lo < 2 ^ d.qenv.qp.threeEll ∧
      st.hi < 2 ^ d.qenv.qp.threeEll ∧ t = s) :
    let env : NrIntraEnv := ⟨d.qenv, d.pfx, d.dir⟩
    let res := (Memory.spec 0).clientResult t (nrIntraStepGenProg (env, st))
    NrIntraStepPre w (env, st) t ∧
    res.j + rem = d.nRounds ∧ res.lo < 2 ^ d.qenv.qp.threeEll ∧
      res.hi < 2 ^ d.qenv.qp.threeEll ∧
      (Memory.spec 0).clientState t (nrIntraStepGenProg (env, st)) = s := by
  rcases st with ⟨j, lo, hi⟩
  rcases hI with ⟨hsum, hlo, hhi, ht⟩
  dsimp only at hsum hlo hhi
  subst t
  have hnLe := hpre.nLe
  refine ⟨⟨hpre.env, ?_, hpre.dirFit, hpre.pfxLt, hlo, hhi⟩, ?_⟩
  · change j < 21
    omega
  · dsimp only
    rw [clientState_nrIntraStepGenProg, clientResult_nrIntraStepGenProg]
    by_cases hrem : j % 3 = 1 <;> simp only [hrem, ↓reduceIte]
    · exact ⟨by omega, hmask ▸ Nat.xor_lt_two_pow hlo (Nat.and_two_pow_sub_one_lt _ _), hhi,
        trivial⟩
    · exact ⟨by omega, hlo, hmask ▸ Nat.xor_lt_two_pow hhi (Nat.and_two_pow_sub_one_lt _ _),
        trivial⟩

private theorem nrIntraLoop_safe_and_bounds {w : ℕ} {d : NrIntraLoopInput} {s : Memory.State}
    (hpre : NrIntraLoopPre w d s) :
    let env : NrIntraEnv := ⟨d.qenv, d.pfx, d.dir⟩
    let st0 : NrIntraState := ⟨0, d.sIn &&& d.qenv.qp.maskHalf, d.sIn >>> d.qenv.qp.threeEll⟩
    let res := (Memory.spec 0).clientResult s (iterate nrIntraStepGenProg env d.nRounds st0)
    iterationSafe nrIntraStepGenProg NrIntraStepPre w env d.nRounds st0 s ∧
    res.lo ||| (res.hi <<< d.qenv.qp.threeEll) < 2 ^ d.qenv.qp.sixEll ∧
    Fits w (res.hi <<< d.qenv.qp.threeEll) ∧
    Fits w (res.lo ||| (res.hi <<< d.qenv.qp.threeEll)) := by
  obtain ⟨c, U, k, n_max, base, hw⟩ := hpre.env
  have g := kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU
  have hqp := congrArg QEnv.qp hw.hqenv
  have hmask : d.qenv.qp.maskHalf = 2 ^ d.qenv.qp.threeEll - 1 := by
    rw [hqp]
    rfl
  have hlo0 : d.sIn &&& d.qenv.qp.maskHalf < 2 ^ d.qenv.qp.threeEll :=
    hmask ▸ Nat.and_two_pow_sub_one_lt _ _
  have hhi0 : d.sIn >>> d.qenv.qp.threeEll < 2 ^ d.qenv.qp.threeEll := by
    have hsIn := hpre.sInLt
    rw [hw.hqenv] at hsIn ⊢
    change d.sIn >>> (3 * Dynamic.logLogFactor n_max) < 2 ^ (3 * Dynamic.logLogFactor n_max)
    change d.sIn < 2 ^ (6 * Dynamic.logLogFactor n_max) at hsIn
    rw [Nat.shiftRight_eq_div_pow]
    refine Nat.div_lt_of_lt_mul ?_
    rw [← Nat.pow_add]
    exact hsIn.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  let env : NrIntraEnv := ⟨d.qenv, d.pfx, d.dir⟩
  let I : ℕ → NrIntraState → Memory.State → Prop := fun rem st t =>
    st.j + rem = d.nRounds ∧ st.lo < 2 ^ d.qenv.qp.threeEll ∧
      st.hi < 2 ^ d.qenv.qp.threeEll ∧ t = s
  let st0 : NrIntraState := ⟨0, d.sIn &&& d.qenv.qp.maskHalf, d.sIn >>> d.qenv.qp.threeEll⟩
  have h0 : I d.nRounds st0 s := ⟨Nat.zero_add _, hlo0, hhi0, rfl⟩
  have hinv := iterate_invariant_of nrIntraStepGenProg env I
    (fun rem st t hi => (nrIntraLoop_stepInv hpre hmask rem st t hi).2) h0
  have h3 : d.qenv.qp.threeEll = 3 * Dynamic.logLogFactor n_max :=
    congrArg QuotientParams.threeEll hqp
  have h6 : d.qenv.qp.sixEll = cubbyExp n_max := congrArg QuotientParams.sixEll hqp
  have h33 : d.qenv.qp.threeEll + d.qenv.qp.threeEll ≤ d.qenv.qp.sixEll := by
    rw [h3, h6]
    unfold cubbyExp
    omega
  let res := (Memory.spec 0).clientResult s (iterate nrIntraStepGenProg env d.nRounds st0)
  have hsh : res.hi <<< d.qenv.qp.threeEll < 2 ^ d.qenv.qp.sixEll :=
    shiftLeft_lt_two_pow_of_lt hinv.2.2.1 h33
  have hor : res.lo ||| (res.hi <<< d.qenv.qp.threeEll) < 2 ^ d.qenv.qp.sixEll :=
    Nat.or_lt_two_pow (hinv.2.1.trans_le (Nat.pow_le_pow_right two_pos (by omega))) hsh
  have hw6 : d.qenv.qp.sixEll < w := by
    rw [h6]
    have := g.hadd_m
    have := g.hm_lt_w
    omega
  exact ⟨iterationSafe_of_stepInv nrIntraStepGenProg NrIntraStepPre w env I
      (nrIntraLoop_stepInv hpre hmask) h0, hor,
    hsh.trans (Nat.pow_lt_pow_right Nat.one_lt_two hw6),
    hor.trans (Nat.pow_lt_pow_right Nat.one_lt_two hw6)⟩

private theorem realizes_nrIntraLoopGen :
    Realizes .exact nrIntraLoopGenProg
      encNrIntraLoopInput wordWords NrIntraLoopPre (fun _ _ => 0) := by
  unfold nrIntraLoopGenProg
  realize [realizes_nrIntraLoopInnerGen]
  all_goals
    obtain ⟨hsafe, _, hshFit, horFit⟩ := nrIntraLoop_safe_and_bounds h
    first
    | exact hsafe
    | exact hshFit
    | exact horFit

private theorem clientState_nrIntraLoopGenProg (d : NrIntraLoopInput) (s : Memory.State) :
    (Memory.spec 0).clientState s (nrIntraLoopGenProg d) = s := by
  unfold nrIntraLoopGenProg nrIntraLoopInnerGenProg
  simp only [pure_bind]
  rw [StateTransitionSpec.clientState_bind,
    clientState_iterate_eq_of nrIntraStepGenProg _ (fun _ t => clientState_nrIntraStepGenProg _ t)]
  rfl

private theorem clientResult_nrIntraLoopGenProg_lt {w : ℕ} {d : NrIntraLoopInput}
    {s : Memory.State} (hpre : NrIntraLoopPre w d s) :
    (Memory.spec 0).clientResult s (nrIntraLoopGenProg d) < 2 ^ d.qenv.qp.sixEll := by
  unfold nrIntraLoopGenProg nrIntraLoopInnerGenProg
  simp only [pure_bind, StateTransitionSpec.clientResult_bind,
    StateTransitionSpec.clientResult_pure]
  exact (nrIntraLoop_safe_and_bounds hpre).2.1

private theorem add_lt_two_pow_of_cubby {U w n_max x y : ℕ} (g : KickGeom U w n_max)
    (hx : x ≤ 2 ^ (cubbyExp n_max + 1)) (hy : y < 2 ^ (cubbyExp n_max + 1)) : x + y < 2 ^ w := by
  have h1 : x + y < 2 ^ (cubbyExp n_max + 3) := by
    rw [Nat.pow_add]
    change x + y < 2 ^ cubbyExp n_max * 8
    have h2 : 2 ^ (cubbyExp n_max + 1) = 2 ^ cubbyExp n_max * 2 := Nat.pow_succ _ _
    omega
  exact h1.trans ((Nat.pow_le_pow_right two_pos (by
    have := g.hadd_m
    have := g.hell1
    unfold cubbyExp at *
    omega)).trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two g.hm_lt_w))

private theorem sBase12_fits {w c U k n_max base : ℕ} {qenv : QEnv} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base qenv s) :
    Fits w (qenv.qp.sBase0 + qenv.qp.sStride) ∧
    Fits w (qenv.qp.sBase0 + qenv.qp.sStride + qenv.qp.sStride) := by
  have hs1 : qenv.qp.sBase0 + qenv.qp.sStride = qenv.qp.sBase0 + 1 * qenv.qp.sStride := by
    rw [one_mul]
  have hs2 : qenv.qp.sBase0 + qenv.qp.sStride + qenv.qp.sStride =
      qenv.qp.sBase0 + 2 * qenv.qp.sStride := by ring
  exact ⟨hs1 ▸ (hashEnv_of_witness hw (idx := 1) (by decide)).2.1,
    hs2 ▸ (hashEnv_of_witness hw (idx := 2) (by decide)).2.1⟩

private theorem inCub_realize {w c U k n_max base fac uSlot quot : ℕ} {qenv : QEnv}
    {s : Memory.State} (hw : QuotientWitness w c U k n_max base qenv s)
    (hfac : fac < 2 ^ SuccinctWhp.bWhp n_max) (huSlot : uSlot < 2 ^ cubbyExp n_max)
    (hquot : quot < 2 ^ fullQuotBits U n_max) :
    let inCub := (fac ||| (uSlot <<< qenv.qp.fBits)) ||| (quot <<< qenv.qp.shCubQ)
    Fits w (uSlot <<< qenv.qp.fBits) ∧
    Fits w (quot <<< qenv.qp.shCubQ) ∧
    Fits w (fac ||| (uSlot <<< qenv.qp.fBits)) ∧
    Fits w inCub ∧
    BitPackedDoubleTabulation.EvalGenPre w
      (qenv.hp, ((qenv.qp.sBase0 + qenv.qp.sStride, 0), inCub)) s := by
  have g := kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU
  have hcub := inCub_lt g hfac huSlot hquot
  have hqp := congrArg QEnv.qp hw.hqenv
  have hs1 : qenv.qp.sBase0 + qenv.qp.sStride = qenv.qp.sBase0 + 1 * qenv.qp.sStride := by
    rw [one_mul]
  refine ⟨by rw [hqp]; exact (le_maskM_of_lt_keyBits hw hcub.1 (Nat.sub_le _ _)).1,
    by rw [hqp]; exact (le_maskM_of_lt_keyBits hw hcub.2.1 (Nat.sub_le _ _)).1,
    by rw [hqp]; exact (le_maskM_of_lt_keyBits hw hcub.2.2.1 (Nat.sub_le _ _)).1,
    by rw [hqp]; exact (le_maskM_of_lt_keyBits hw hcub.2.2.2 (Nat.sub_le _ _)).1,
    hs1 ▸ evalGenPre_of_witness hw (idx := 1) (by decide) (by decide)
      (by rw [hqp]; exact (le_maskM_of_lt_keyBits hw hcub.2.2.2 (Nat.sub_le _ _)).2)⟩

private theorem inPre_realize {w c U k n_max base fac cLocal bWrap quot : ℕ} {qenv : QEnv}
    {s : Memory.State} (hw : QuotientWitness w c U k n_max base qenv s)
    (hfac : fac < 2 ^ SuccinctWhp.bWhp n_max) (hcLocal : cLocal < cubbiesPerFac n_max)
    (hbWrap : bWrap < 2) (hquot : quot < 2 ^ fullQuotBits U n_max) :
    let pfx := fac ||| (cLocal <<< qenv.qp.fBits)
    let inPre := (pfx ||| (bWrap <<< qenv.qp.shPfxHi)) ||| (quot <<< qenv.qp.shPreQ)
    pfx < 2 ^ qenv.qp.shPfxHi ∧
    Fits w (cLocal <<< qenv.qp.fBits) ∧
    Fits w pfx ∧
    Fits w (bWrap <<< qenv.qp.shPfxHi) ∧
    Fits w (quot <<< qenv.qp.shPreQ) ∧
    Fits w (pfx ||| (bWrap <<< qenv.qp.shPfxHi)) ∧
    Fits w inPre ∧
    BitPackedDoubleTabulation.EvalGenPre w
      (qenv.hp, ((qenv.qp.sBase0 + qenv.qp.sStride + qenv.qp.sStride, 0), inPre)) s := by
  have g := kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU
  have hpre := pfx_inPre_lt g hfac hcLocal hbWrap hquot
  have hqp := congrArg QEnv.qp hw.hqenv
  have hs2 : qenv.qp.sBase0 + qenv.qp.sStride + qenv.qp.sStride =
      qenv.qp.sBase0 + 2 * qenv.qp.sStride := by ring
  have hshLe : SuccinctWhp.bWhp n_max + cubbyExp n_max + 1 ≤ keyBits U := by
    have := g.hadd_m
    have := g.hm_le_a
    omega
  refine ⟨by rw [hqp]; exact hpre.2.1,
    by rw [hqp]; exact (le_maskM_of_lt_keyBits hw hpre.1 hshLe).1,
    by rw [hqp]; exact (le_maskM_of_lt_keyBits hw hpre.2.1 hshLe).1,
    by rw [hqp]; exact (le_maskM_of_lt_keyBits hw hpre.2.2.1 hpre.2.2.2.2.2.2).1,
    by rw [hqp]; exact (le_maskM_of_lt_keyBits hw hpre.2.2.2.1 hpre.2.2.2.2.2.2).1,
    by rw [hqp]; exact (le_maskM_of_lt_keyBits hw hpre.2.2.2.2.1 hpre.2.2.2.2.2.2).1,
    by rw [hqp]; exact (le_maskM_of_lt_keyBits hw hpre.2.2.2.2.2.1 hpre.2.2.2.2.2.2).1,
    hs2 ▸ evalGenPre_of_witness hw (idx := 2) (by decide) (by decide)
      (by rw [hqp]; exact (le_maskM_of_lt_keyBits hw hpre.2.2.2.2.2.1 hpre.2.2.2.2.2.2).2)⟩

private theorem cPerFac_of_witness {w c U k n_max base : ℕ} {qenv : QEnv} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base qenv s) :
    qenv.qp.cPerFac = cubbiesPerFac n_max := by
  rw [hw.hqenv]
  exact max_eq_right (kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU).hcf_pos

/-- Safety precondition for `encodeKeyGenProg` and `evalAuxKeyGenProg`. -/
structure EncodeKeyPre (w : ℕ) (d : QEnv × ℕ) (s : Memory.State) : Prop where
  /-- Well-formed runtime quotienting environment in `s`. -/
  env : QuotientEnv w d.1 s
  /-- Input key fits in `w₀` bits. -/
  keyLe : d.2 ≤ (BitPackedDoubleTabulation.hpMaskM d.1.hp <<< 1) + 1

/-- Safety precondition for `decodeKeyGenProg`. -/
@[expose] def DecodeKeyPre (w : ℕ) (d : QEnv × EncodedKey) (s : Memory.State) : Prop :=
  ∃ c U k n_max base, QuotientWitness w c U k n_max base d.1 s ∧ d.2.Valid U n_max

/-- Parameter-free `Memory.Prog` auxiliary hash evaluator `uVal ↦ AuxKeyHashes`. -/
def evalAuxKeyGenProg : QEnv × ℕ → Memory.Prog AuxKeyHashes
  | (qenv, uVal) => do
    let hp := qenv.hp
    let qp := qenv.qp
    let c24 ← pure 24
    let sBase24 ← pure (qp.sBase0 + c24 * qp.sStride)
    let c0 ← pure 0
    let r0 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase24, c0), uVal))
    let c1 ← pure 1
    let r1 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase24, c1), uVal))
    let c2 ← pure 2
    let r2 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase24, c2), uVal))
    let c3 ← pure 3
    let r3 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase24, c3), uVal))
    pure ⟨r0 &&& qp.maskCap, r1 &&& qp.maskCub, r2 &&& qp.maskBChunk, r3⟩

/-- Uniform width-free (`¬ReadsWidth`, zero auxiliary local work) `Realizes .exact` certificate for
`evalAuxKeyGenProg` on 31 input words (`words 0..29` = `encQEnv`, `word 30` = key `uVal`) and
4 output words (`encAuxKeyHashes`). -/
theorem realizes_evalAuxKeyGen :
    Realizes .exact evalAuxKeyGenProg
      (appendWords encQEnv wordWords) encAuxKeyHashes
      EncodeKeyPre (fun _ _ => 0) := by
  unfold evalAuxKeyGenProg
  realize [BitPackedDoubleTabulation.realizes_evalGen]
  all_goals
    rcases d with ⟨qenv, uVal⟩
    obtain ⟨⟨c, U, k, n_max, base, hw⟩, hu⟩ := h
    dsimp only at hw hu ⊢
    repeat rw [BitPackedDoubleTabulation.clientState_evalGenProg]
    first
    | exact fits_of_lt_pow64 hw (by omega)
    | exact (hashEnv_of_witness hw (idx := 24) (by decide)).2.1
    | (refine evalGenPre_of_witness hw (idx := 24) (by decide) ?_ hu; decide)

/-- Parameter-free `Memory.Prog` forward injective key-quotienting encoder
`uVal ↦ EncodedKey`. -/
def encodeKeyGenProg : QEnv × ℕ → Memory.Prog EncodedKey
  | (qenv, uVal) => do
    let hp := qenv.hp
    let qp := qenv.qp
    let uRest ← pure (uVal >>> qp.fBits)
    let c0 ← pure 0
    let c5 ← pure 5
    let fMask ← MultiLimbDoubleTabulation.evalMultiLimbGenProg
      ⟨hp, qp.sBase0, uRest, c0, c5, qp.fBits⟩
    let fac ← pure ((uVal &&& qp.maskFac) ^^^ fMask)
    let uCub ← pure (uRest &&& qp.maskCub)
    let uRest2 ← pure (uRest >>> qp.sixEll)
    let uSlot ← pure (uRest2 &&& qp.maskCub)
    let quot ← pure (uRest2 >>> qp.sixEll)
    let sBase1 ← pure (qp.sBase0 + qp.sStride)
    let inCub ← pure ((fac ||| (uSlot <<< qp.fBits)) ||| (quot <<< qp.shCubQ))
    let raw1 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase1, c0), inCub))
    let cLocal ← pure ((uCub + raw1 % qp.cPerFac) % qp.cPerFac)
    let bWrap ← pure (uCub / qp.cPerFac)
    let sBase2 ← pure (sBase1 + qp.sStride)
    let pfx ← pure (fac ||| (cLocal <<< qp.fBits))
    let inPre ← pure ((pfx ||| (bWrap <<< qp.shPfxHi)) ||| (quot <<< qp.shPreQ))
    let raw2 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase2, c0), inPre))
    let s1 ← pure (uSlot ^^^ (raw2 &&& qp.maskCub))
    let c21 ← pure 21
    let sPref ← nrIntraLoopGenProg ⟨qenv, pfx, c0, s1, c21⟩
    pure ⟨fac, cLocal, bWrap, sPref, quot⟩

private theorem witness_qp_setup {w c U k n_max base : ℕ} {qenv : QEnv} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base qenv s) :
    KickGeom U w n_max ∧
    qenv.qp = mkQuotientParams c w k n_max base ∧
    qenv.qp.cPerFac = cubbiesPerFac n_max ∧
    qenv.qp.fBits = SuccinctWhp.bWhp n_max ∧
    qenv.qp.sixEll = cubbyExp n_max ∧
    Fits w (qenv.qp.sBase0 + qenv.qp.sStride) ∧
    Fits w (qenv.qp.sBase0 + qenv.qp.sStride + qenv.qp.sStride) ∧
    Fits w (qenv.qp.sixEll + qenv.qp.sixEll) := by
  have hqp := congrArg QEnv.qp hw.hqenv
  have hsb := sBase12_fits hw
  have g := kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU
  have hq_6 : qenv.qp.sixEll = cubbyExp n_max := congrArg QuotientParams.sixEll hqp
  have h26 : Fits w (qenv.qp.sixEll + qenv.qp.sixEll) := by
    rw [hq_6]
    have := g.hadd_m
    have := g.hm_lt_w
    exact (by omega : cubbyExp n_max + cubbyExp n_max < w).trans Nat.lt_two_pow_self
  exact ⟨g, hqp, cPerFac_of_witness hw, congrArg QuotientParams.fBits hqp, hq_6, hsb.1, hsb.2,
    h26⟩

private theorem encodeKey_words_bounds {w c U k n_max base uVal fMask raw1 raw2 : ℕ}
    {qenv : QEnv} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base qenv s)
    (hu : uVal ≤ (BitPackedDoubleTabulation.hpMaskM qenv.hp <<< 1) + 1)
    (hfMask : fMask < 2 ^ SuccinctWhp.bWhp n_max) :
    let uRest := uVal >>> qenv.qp.fBits
    let fac := (uVal &&& qenv.qp.maskFac) ^^^ fMask
    let uCub := uRest &&& qenv.qp.maskCub
    let uSlot := (uRest >>> qenv.qp.sixEll) &&& qenv.qp.maskCub
    let quot := (uRest >>> qenv.qp.sixEll) >>> qenv.qp.sixEll
    let cLocal := (uCub + raw1 % qenv.qp.cPerFac) % qenv.qp.cPerFac
    let bWrap := uCub / qenv.qp.cPerFac
    fac < 2 ^ SuccinctWhp.bWhp n_max ∧
    uCub < 2 ^ cubbyExp n_max ∧
    uSlot < 2 ^ cubbyExp n_max ∧
    quot < 2 ^ fullQuotBits U n_max ∧
    raw1 % qenv.qp.cPerFac < cubbiesPerFac n_max ∧
    cLocal < cubbiesPerFac n_max ∧
    bWrap < 2 ∧
    uSlot ^^^ (raw2 &&& qenv.qp.maskCub) < 2 ^ cubbyExp n_max := by
  obtain ⟨g, hqp, hcper, -, -, -, -, -⟩ := witness_qp_setup hw
  have hfac : (uVal &&& qenv.qp.maskFac) ^^^ fMask < 2 ^ SuccinctWhp.bWhp n_max := by
    refine Nat.xor_lt_two_pow ?_ hfMask
    rw [hqp]
    exact Nat.and_two_pow_sub_one_lt _ _
  have huCub : (uVal >>> qenv.qp.fBits) &&& qenv.qp.maskCub < 2 ^ cubbyExp n_max := by
    rw [hqp]
    exact Nat.and_two_pow_sub_one_lt _ _
  have huSlot : ((uVal >>> qenv.qp.fBits) >>> qenv.qp.sixEll) &&& qenv.qp.maskCub <
      2 ^ cubbyExp n_max := by
    rw [hqp]
    exact Nat.and_two_pow_sub_one_lt _ _
  have hquot : ((uVal >>> qenv.qp.fBits) >>> qenv.qp.sixEll) >>> qenv.qp.sixEll <
      2 ^ fullQuotBits U n_max := by
    rw [hqp]
    exact quot_lt_fullQuotBits hw.hth hw.hnU (lt_keyBits_of_le_maskM hw hu)
  have hrMod : raw1 % qenv.qp.cPerFac < cubbiesPerFac n_max := by
    rw [hcper]
    exact Nat.mod_lt _ g.hcf_pos
  have hcLocal : (((uVal >>> qenv.qp.fBits) &&& qenv.qp.maskCub) + raw1 % qenv.qp.cPerFac) %
      qenv.qp.cPerFac < cubbiesPerFac n_max := by
    rw [hcper]
    exact Nat.mod_lt _ g.hcf_pos
  have hbWrap : ((uVal >>> qenv.qp.fBits) &&& qenv.qp.maskCub) / qenv.qp.cPerFac < 2 := by
    rw [hcper]
    exact Nat.div_lt_of_lt_mul (by linarith [g.h2cf])
  have hs1 : (((uVal >>> qenv.qp.fBits) >>> qenv.qp.sixEll) &&& qenv.qp.maskCub) ^^^
      (raw2 &&& qenv.qp.maskCub) < 2 ^ cubbyExp n_max := by
    refine Nat.xor_lt_two_pow huSlot ?_
    rw [hqp]
    exact Nat.and_two_pow_sub_one_lt _ _
  exact ⟨hfac, huCub, huSlot, hquot, hrMod, hcLocal, hbWrap, hs1⟩

/-- Uniform width-free (`¬ReadsWidth`, zero auxiliary local work) `Realizes .exact` certificate for
`encodeKeyGenProg` on 31 input words (`words 0..29` = `encQEnv`, `word 30` = key `uVal`) and
5 output words (`encEncodedKey`). -/
theorem realizes_encodeKeyGen :
    Realizes .exact encodeKeyGenProg
      (appendWords encQEnv wordWords) encEncodedKey
      EncodeKeyPre (fun _ _ => 0) := by
  unfold encodeKeyGenProg
  realize [MultiLimbDoubleTabulation.realizes_evalMultiLimbGen,
    BitPackedDoubleTabulation.realizes_evalGen, realizes_nrIntraLoopGen]
  all_goals
    rcases d with ⟨qenv, uVal⟩
    obtain ⟨⟨c, U, k, n_max, base, hw⟩, hu⟩ := h
    dsimp only at hw hu ⊢
    repeat first
      | rw [MultiLimbDoubleTabulation.clientState_evalMultiLimbGenProg]
      | rw [BitPackedDoubleTabulation.clientState_evalGenProg]
    obtain ⟨g, -, hcper, hq_f, hq_6, hsb1, hsb2, -⟩ := witness_qp_setup hw
    have hadd := g.hadd_m
    have hma := g.hm_le_a
    let uRest := uVal >>> qenv.qp.fBits
    have hml := multiLimbPre_fac_of_witness hw ((Nat.shiftRight_le uVal qenv.qp.fBits).trans hu)
    let fMask := (Memory.spec 0).clientResult s (MultiLimbDoubleTabulation.evalMultiLimbGenProg
      ⟨qenv.hp, qenv.qp.sBase0, uRest, 0, 5, qenv.qp.fBits⟩)
    let fac := (uVal &&& qenv.qp.maskFac) ^^^ fMask
    let uCub := uRest &&& qenv.qp.maskCub
    let uSlot := (uRest >>> qenv.qp.sixEll) &&& qenv.qp.maskCub
    let quot := (uRest >>> qenv.qp.sixEll) >>> qenv.qp.sixEll
    let raw1 := (Memory.spec 0).clientResult s (BitPackedDoubleTabulation.evalGenProg
      (qenv.hp, ((qenv.qp.sBase0 + qenv.qp.sStride, 0),
        (fac ||| (uSlot <<< qenv.qp.fBits)) ||| (quot <<< qenv.qp.shCubQ))))
    let cLocal := (uCub + raw1 % qenv.qp.cPerFac) % qenv.qp.cPerFac
    let bWrap := uCub / qenv.qp.cPerFac
    let raw2 := (Memory.spec 0).clientResult s (BitPackedDoubleTabulation.evalGenProg
      (qenv.hp, ((qenv.qp.sBase0 + qenv.qp.sStride + qenv.qp.sStride, 0),
        ((fac ||| (cLocal <<< qenv.qp.fBits)) ||| (bWrap <<< qenv.qp.shPfxHi)) |||
          (quot <<< qenv.qp.shPreQ))))
    have hfMask : fMask < 2 ^ SuccinctWhp.bWhp n_max :=
      hq_f ▸ MultiLimbDoubleTabulation.clientResult_evalMultiLimbGenProg_lt (by
        rw [hw.hqenv]
        rfl)
    obtain ⟨hfac, huCub, huSlot, hquot, hrMod, hcLocal, hbWrap, hs1⟩ :=
      encodeKey_words_bounds hw hu hfMask (raw1 := raw1) (raw2 := raw2)
    have hcub := inCub_realize hw hfac huSlot hquot
    have hpre := inPre_realize hw hfac hcLocal hbWrap hquot
    first
    | exact fits_of_lt_pow64 hw (by omega)
    | exact hml | exact hsb1 | exact hsb2
    | exact (le_maskM_of_lt_keyBits hw hfac (by omega)).1
    | exact hcub.2.2.2.1 | exact hcub.2.2.2.2
    | exact hcper.symm ▸ g.hcf_pos.ne'
    | exact add_lt_two_pow_of_cubby g
        (huCub.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _))) (hrMod.trans g.hcf_lt)
    | exact hpre.2.2.1 | exact hpre.2.2.2.2.2.2.1 | exact hpre.2.2.2.2.2.2.2
    | exact (le_maskM_of_lt_keyBits hw hs1 (by omega)).1
    | exact ⟨⟨c, U, k, n_max, base, hw⟩, le_rfl, fits_of_lt_pow64 hw (by decide : 0 < 2 ^ 64),
        hpre.1, Nat.lt_of_lt_of_eq hs1 (congrArg (2 ^ ·) hq_6.symm)⟩

/-- Parameter-free `Memory.Prog` left-inverse key reconstruction `EncodedKey ↦ ℕ`. -/
def decodeKeyGenProg : QEnv × EncodedKey → Memory.Prog ℕ
  | (qenv, ek) => do
    let hp := qenv.hp
    let qp := qenv.qp
    let pfx ← pure (ek.fac ||| (ek.cLocal <<< qp.fBits))
    let c1 ← pure 1
    let c21 ← pure 21
    let s1 ← nrIntraLoopGenProg ⟨qenv, pfx, c1, ek.sPref, c21⟩
    let sBase1 ← pure (qp.sBase0 + qp.sStride)
    let sBase2 ← pure (sBase1 + qp.sStride)
    let c0 ← pure 0
    let inPre ← pure ((pfx ||| (ek.bWrap <<< qp.shPfxHi)) ||| (ek.quot <<< qp.shPreQ))
    let raw2 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase2, c0), inPre))
    let uSlot ← pure (s1 ^^^ (raw2 &&& qp.maskCub))
    let inCub ← pure ((ek.fac ||| (uSlot <<< qp.fBits)) ||| (ek.quot <<< qp.shCubQ))
    let raw1 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase1, c0), inCub))
    let rShift ← pure (raw1 % qp.cPerFac)
    let modLocal ← pure ((ek.cLocal + qp.cPerFac - rShift) % qp.cPerFac)
    let uCub ← pure ((ek.bWrap * qp.cPerFac + modLocal) &&& qp.maskCub)
    let uRest ← pure
      ((uCub ||| (uSlot <<< qp.sixEll)) ||| (ek.quot <<< (qp.sixEll + qp.sixEll)))
    let c5 ← pure 5
    let fMask ← MultiLimbDoubleTabulation.evalMultiLimbGenProg
      ⟨hp, qp.sBase0, uRest, c0, c5, qp.fBits⟩
    pure ((ek.fac ^^^ fMask) ||| (uRest <<< qp.fBits))

private theorem decodeKey_words_bounds {w c U k n_max base s1 raw2 raw1 fMask : ℕ}
    {qenv : QEnv} {ek : EncodedKey} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base qenv s)
    (hfac : ek.fac < 2 ^ SuccinctWhp.bWhp n_max)
    (hbWrap : ek.bWrap < 2)
    (hquot : ek.quot < 2 ^ fullQuotBits U n_max)
    (hs1 : s1 < 2 ^ cubbyExp n_max)
    (hfMask : fMask < 2 ^ SuccinctWhp.bWhp n_max) :
    let uSlot := s1 ^^^ (raw2 &&& qenv.qp.maskCub)
    let modLoc := (ek.cLocal + qenv.qp.cPerFac - raw1 % qenv.qp.cPerFac) % qenv.qp.cPerFac
    let uCub := (ek.bWrap * qenv.qp.cPerFac + modLoc) &&& qenv.qp.maskCub
    let uRest := (uCub ||| (uSlot <<< qenv.qp.sixEll)) |||
      (ek.quot <<< (qenv.qp.sixEll + qenv.qp.sixEll))
    uSlot < 2 ^ cubbyExp n_max ∧
    ek.bWrap * qenv.qp.cPerFac ≤ 2 ^ (cubbyExp n_max + 1) ∧
    modLoc < 2 ^ (cubbyExp n_max + 1) ∧
    uRest < 2 ^ (keyBits U - SuccinctWhp.bWhp n_max) ∧
    (ek.fac ^^^ fMask) ||| (uRest <<< qenv.qp.fBits) < 2 ^ keyBits U := by
  intro uSlot modLoc uCub uRest
  obtain ⟨g, hqp, hcper, hq_f, hq_6, -, -, -⟩ := witness_qp_setup hw
  have huSlot : uSlot < 2 ^ cubbyExp n_max := by
    refine Nat.xor_lt_two_pow hs1 ?_
    rw [hqp]
    exact Nat.and_two_pow_sub_one_lt _ _
  have hwrap_le : ek.bWrap * qenv.qp.cPerFac ≤ 2 ^ (cubbyExp n_max + 1) := by
    rw [hcper]
    exact ((Nat.mul_le_mul_right _ (by omega : ek.bWrap ≤ 1)).trans_eq (one_mul _)).trans
      g.hcf_lt.le
  have hmodLt : modLoc < 2 ^ (cubbyExp n_max + 1) := by
    refine Nat.lt_trans ?_ g.hcf_lt
    dsimp only [modLoc]
    rw [hcper]
    exact Nat.mod_lt _ g.hcf_pos
  have huCub : uCub < 2 ^ cubbyExp n_max := by
    dsimp only [uCub]
    rw [hqp]
    exact Nat.and_two_pow_sub_one_lt _ _
  have hrec0 := uRest_reconstruct_lt g huCub huSlot hquot hfac
  have huRest : uRest < 2 ^ (keyBits U - SuccinctWhp.bWhp n_max) := by
    dsimp only [uRest]
    rw [hq_6]
    exact hrec0.2.2.2.1
  have hrec := uRest_reconstruct_lt g huCub huSlot hquot (Nat.xor_lt_two_pow hfac hfMask)
  have hfinal : (ek.fac ^^^ fMask) ||| (uRest <<< qenv.qp.fBits) < 2 ^ keyBits U := by
    dsimp only [uRest]
    rw [hq_f, hq_6]
    exact hrec.2.2.2.2.2
  exact ⟨huSlot, hwrap_le, hmodLt, huRest, hfinal⟩

/-- Uniform width-free (`¬ReadsWidth`, zero auxiliary local work) `Realizes .exact` certificate for
`decodeKeyGenProg` on 35 input words (`words 0..29` = `encQEnv`, `words 30..34` = `encEncodedKey`)
and 1 output word (`wordWords`). -/
theorem realizes_decodeKeyGen :
    Realizes .exact decodeKeyGenProg
      (appendWords encQEnv encEncodedKey) wordWords
      DecodeKeyPre (fun _ _ => 0) := by
  unfold decodeKeyGenProg
  realize [realizes_nrIntraLoopGen, BitPackedDoubleTabulation.realizes_evalGen,
    MultiLimbDoubleTabulation.realizes_evalMultiLimbGen]
  all_goals
    rcases d with ⟨qenv, ek⟩
    obtain ⟨c, U, k, n_max, base, hw, hfac, hcLocal, hbWrap, hsPref, hquot⟩ := h
    dsimp only at hw hfac hcLocal hbWrap hsPref hquot ⊢
    repeat first
      | rw [clientState_nrIntraLoopGenProg]
      | rw [BitPackedDoubleTabulation.clientState_evalGenProg]
    obtain ⟨g, -, hcper, hq_f, hq_6, hsb1, hsb2, h26⟩ := witness_qp_setup hw
    have hadd := g.hadd_m
    have hma := g.hm_le_a
    have hpre := inPre_realize hw hfac hcLocal hbWrap hquot
    let pfx := ek.fac ||| (ek.cLocal <<< qenv.qp.fBits)
    have hnrPre : NrIntraLoopPre w ⟨qenv, pfx, 1, ek.sPref, 21⟩ s :=
      ⟨⟨c, U, k, n_max, base, hw⟩, le_rfl, fits_of_lt_pow64 hw (by decide : 1 < 2 ^ 64),
        hpre.1, hq_6.symm ▸ hsPref⟩
    let s1 := (Memory.spec 0).clientResult s (nrIntraLoopGenProg ⟨qenv, pfx, 1, ek.sPref, 21⟩)
    let raw2 := (Memory.spec 0).clientResult s (BitPackedDoubleTabulation.evalGenProg
      (qenv.hp, ((qenv.qp.sBase0 + qenv.qp.sStride + qenv.qp.sStride, 0),
        (pfx ||| (ek.bWrap <<< qenv.qp.shPfxHi)) ||| (ek.quot <<< qenv.qp.shPreQ))))
    let uSlot := s1 ^^^ (raw2 &&& qenv.qp.maskCub)
    let raw1 := (Memory.spec 0).clientResult s (BitPackedDoubleTabulation.evalGenProg
      (qenv.hp, ((qenv.qp.sBase0 + qenv.qp.sStride, 0),
        (ek.fac ||| (uSlot <<< qenv.qp.fBits)) ||| (ek.quot <<< qenv.qp.shCubQ))))
    let modLoc := (ek.cLocal + qenv.qp.cPerFac - raw1 % qenv.qp.cPerFac) % qenv.qp.cPerFac
    let uCub := (ek.bWrap * qenv.qp.cPerFac + modLoc) &&& qenv.qp.maskCub
    let uRest := (uCub ||| (uSlot <<< qenv.qp.sixEll)) |||
      (ek.quot <<< (qenv.qp.sixEll + qenv.qp.sixEll))
    let fMask := (Memory.spec 0).clientResult s (MultiLimbDoubleTabulation.evalMultiLimbGenProg
      ⟨qenv.hp, qenv.qp.sBase0, uRest, 0, 5, qenv.qp.fBits⟩)
    have hs1 : s1 < 2 ^ cubbyExp n_max := hq_6 ▸ clientResult_nrIntraLoopGenProg_lt hnrPre
    have hfMask : fMask < 2 ^ SuccinctWhp.bWhp n_max :=
      hq_f ▸ MultiLimbDoubleTabulation.clientResult_evalMultiLimbGenProg_lt (by
        rw [hw.hqenv]
        rfl)
    obtain ⟨huSlot, hwrap_le, hmodLt, huRest, hfinal⟩ :=
      decodeKey_words_bounds hw hfac hbWrap hquot hs1 hfMask (raw2 := raw2) (raw1 := raw1)
    have hcub := inCub_realize hw hfac huSlot hquot
    have hml := multiLimbPre_fac_of_witness (uVal := uRest) hw
      (le_maskM_of_lt_keyBits hw huRest (Nat.sub_le _ _)).2
    have hfitK {x e} (hx : x < 2 ^ e) (he : e ≤ keyBits U) : Fits w x :=
      (le_maskM_of_lt_keyBits hw hx he).1
    first
    | exact fits_of_lt_pow64 hw (by omega)
    | exact hnrPre | exact hsb1 | exact hsb2
    | exact hpre.2.2.1 | exact hpre.2.2.2.2.2.2.1 | exact hpre.2.2.2.2.2.2.2
    | exact hfitK huSlot (by omega)
    | exact hcub.2.2.2.1 | exact hcub.2.2.2.2
    | exact hcper.symm ▸ g.hcf_pos.ne'
    | exact by
        rw [hcper]
        exact (Nat.mod_lt _ g.hcf_pos).le.trans (Nat.le_add_left _ _)
    | exact add_lt_two_pow_of_cubby g (hcLocal.trans g.hcf_lt).le (hcper ▸ g.hcf_lt)
    | exact add_lt_two_pow_of_cubby g hwrap_le hmodLt
    | exact h26
    | exact hfitK huRest (Nat.sub_le _ _)
    | exact hml
    | exact hfitK hfinal le_rfl

/-- Specialized `Memory.Prog` auxiliary hash evaluator at `(c, U, w, k, n_max, base, uVal)`. -/
abbrev evalAuxKeyProg (c U w k n_max base uVal : ℕ) : Memory.Prog AuxKeyHashes :=
  evalAuxKeyGenProg (mkQEnv c U w k n_max base, uVal)

/-- Specialized `Memory.Prog` forward key-quotienting evaluator at
`(c, U, w, k, n_max, base, uVal)`. -/
abbrev encodeKeyProg (c U w k n_max base uVal : ℕ) : Memory.Prog EncodedKey :=
  encodeKeyGenProg (mkQEnv c U w k n_max base, uVal)

/-- Specialized `Memory.Prog` left-inverse key reconstruction at `(c, U, w, k, n_max, base, ek)`. -/
abbrev decodeKeyProg (c U w k n_max base : ℕ) (ek : EncodedKey) : Memory.Prog ℕ :=
  decodeKeyGenProg (mkQEnv c U w k n_max base, ek)

/-- Single-seed `BitPackedDoubleTabulation.evalGenProg` memory cost at failure exponent `c`. -/
@[expose] def singleEvalCost (c : ℕ) : ℕ :=
  1 + 2 * dTabKick c * (cTabKick c + 2)

private theorem memoryCost_evalGen_mkQEnv (c U w k n_max base : ℕ)
    (arg : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (BitPackedDoubleTabulation.evalGenProg ((mkQEnv c U w k n_max base).hp, arg)) s =
      singleEvalCost c :=
  BitPackedDoubleTabulation.memoryCost_evalGenProg _ s

private theorem memoryCost_nrIntraLoop_mkQEnv (c U w k n_max base pfx dir sIn n : ℕ)
    (s : Memory.State) :
    memoryCost (nrIntraLoopGenProg ⟨mkQEnv c U w k n_max base, pfx, dir, sIn, n⟩) s =
      n * singleEvalCost c := by
  let env : NrIntraEnv := ⟨mkQEnv c U w k n_max base, pfx, dir⟩
  have hstep : ∀ st t, memoryCost (nrIntraStepGenProg (env, st)) t = singleEvalCost c :=
    fun st t => memoryCost_nrIntraStepGenProg (env, st) t
  unfold nrIntraLoopGenProg nrIntraLoopInnerGenProg
  simp only [pure_bind, memoryCost_bind', memoryCost_pure, Nat.add_zero]
  rw [memoryCost_iterate_eq_of nrIntraStepGenProg (singleEvalCost c) env hstep n _ s, Nat.mul_comm]

private theorem memoryCost_evalMultiLimb_mkQEnv (c U w k n_max base sBase uVal sStart L sOut : ℕ)
    (s : Memory.State) :
    memoryCost (MultiLimbDoubleTabulation.evalMultiLimbGenProg
      ⟨(mkQEnv c U w k n_max base).hp, sBase, uVal, sStart, L, sOut⟩) s =
      L * singleEvalCost c :=
  MultiLimbDoubleTabulation.memoryCost_evalMultiLimbProg w (SuccinctWhp.w0Whp U)
    (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
    sBase uVal sStart L sOut s

/-- Exact memory charge of `evalAuxKeyProg`: `4 * singleEvalCost c` (`O_c(1)`). -/
theorem memoryCost_evalAuxKeyProg (c U w k n_max base uVal : ℕ) (s : Memory.State) :
    memoryCost (evalAuxKeyProg c U w k n_max base uVal) s = 4 * singleEvalCost c := by
  unfold evalAuxKeyProg evalAuxKeyGenProg
  simp only [pure_bind, memoryCost_bind', memoryCost_evalGen_mkQEnv, memoryCost_pure]
  ring

/-- Exact memory charge of `encodeKeyProg`: `28 * singleEvalCost c` (`O_c(1)`). -/
theorem memoryCost_encodeKeyProg (c U w k n_max base uVal : ℕ) (s : Memory.State) :
    memoryCost (encodeKeyProg c U w k n_max base uVal) s = 28 * singleEvalCost c := by
  unfold encodeKeyProg encodeKeyGenProg
  simp only [pure_bind, memoryCost_bind', memoryCost_evalGen_mkQEnv,
    memoryCost_nrIntraLoop_mkQEnv, memoryCost_evalMultiLimb_mkQEnv, memoryCost_pure]
  ring

/-- Exact memory charge of `decodeKeyProg`: `28 * singleEvalCost c` (`O_c(1)`). -/
theorem memoryCost_decodeKeyProg (c U w k n_max base : ℕ) (ek : EncodedKey) (s : Memory.State) :
    memoryCost (decodeKeyProg c U w k n_max base ek) s = 28 * singleEvalCost c := by
  unfold decodeKeyProg decodeKeyGenProg
  simp only [pure_bind, memoryCost_bind', memoryCost_evalGen_mkQEnv,
    memoryCost_nrIntraLoop_mkQEnv, memoryCost_evalMultiLimb_mkQEnv, memoryCost_pure]
  ring

private theorem seed_in_frontier {c w n_max base idx : ℕ} {s : Memory.State}
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier) (hidx : idx < 32) :
    seedBase c w n_max base idx + seedSpace c w n_max ≤ s.frontier := by
  unfold seedBase
  have hmul : (idx + 1) * seedSpace c w n_max ≤ 32 * seedSpace c w n_max :=
    Nat.mul_le_mul_right _ hidx
  linarith

private theorem evalSingleSeed_and_mask {c U n_max : ℕ} {idx : Fin 32}
    {θ : KickSeedPrefix c U n_max 32} {salt xWord m k : ℕ} (hkm : k ≤ m) :
    evalSingleSeed c U n_max idx θ salt xWord m &&& (2 ^ k - 1) =
      evalSingleSeed c U n_max idx θ salt xWord k := by
  unfold evalSingleSeed
  rw [Nat.and_assoc, Nat.and_comm (2 ^ m - 1), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt ((Nat.sub_lt (Nat.two_pow_pos k) one_pos).trans_le
      (Nat.pow_le_pow_right two_pos hkm))]

private theorem evalGen_framedTriple_hp {w : ℕ} {hp : BitPackedDoubleTabulation.HashParams}
    {sBase salt xWord r cost : ℕ} {s : Memory.State}
    (hpre : BitPackedDoubleTabulation.EvalGenPre w (hp, ((sBase, salt), xWord)) s)
    (hfr : sBase + BitPackedDoubleTabulation.space w
      (BitPackedDoubleTabulation.hpCTab hp) (BitPackedDoubleTabulation.hpD hp)
      (BitPackedDoubleTabulation.hpBChar hp) (BitPackedDoubleTabulation.hpMOut hp) ≤ s.frontier)
    (hres : (Memory.spec 0).clientResult s
      (BitPackedDoubleTabulation.evalGenProg (hp, ((sBase, salt), xWord))) = r)
    (hcost : 1 + 2 * BitPackedDoubleTabulation.hpD hp *
      (BitPackedDoubleTabulation.hpCTab hp + 2) ≤ cost) :
    Memory.FramedTriple w s
      (BitPackedDoubleTabulation.evalGenProg (hp, ((sBase, salt), xWord)))
      cost ∅ fun r' t => r' = r ∧ t = s :=
  Memory.FramedTriple.of_readOnly
    (BitPackedDoubleTabulation.validHistory_evalGenProg hpre hfr)
    (BitPackedDoubleTabulation.clientState_evalGenProg _ s)
    hres
    ((BitPackedDoubleTabulation.memoryCost_evalGenProg _ s).le.trans hcost)

private theorem evalGen_framedTriple {c U w k n_max base salt xWord : ℕ} {idx : Fin 32}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hsalt : salt < 5) (hx : xWord < 2 ^ keyBits U) :
    Memory.FramedTriple w s
      (BitPackedDoubleTabulation.evalGenProg
        (BitPackedDoubleTabulation.mkHashParams w (SuccinctWhp.w0Whp U) (redBitsKick c n_max)
          (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max),
          ((base + headerWords + idx.val * seedSpace c w n_max, salt), xWord)))
      (singleEvalCost c) ∅ fun r t =>
        r = evalSingleSeed c U n_max idx θ salt xWord (SuccinctWhp.bCharWhp n_max) ∧
        t = s := by
  have g := kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU
  have hb_ge : 16 ≤ SuccinctWhp.bCharWhp n_max := by
    have := g.hm_ge
    unfold SuccinctWhp.bCharWhp
    omega
  have hs_lt : salt < 2 ^ SuccinctWhp.bCharWhp n_max :=
    (by omega : salt < 2 ^ 3).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hx_w0 : xWord < 2 ^ SuccinctWhp.w0Whp U := by rwa [g.hmax_a]
  have hpre := evalGenPre_of_witness hw idx.isLt hsalt
    (le_maskM_of_lt_keyBits hw hx le_rfl).2
  rw [mkQEnv_hp, mkQEnv_qp] at hpre
  dsimp only [mkQuotientParams] at hpre
  have hfr_idx : base + headerWords + idx.val * seedSpace c w n_max +
      BitPackedDoubleTabulation.space w (cTabKick c) (dTabKick c)
        (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max) ≤ s.frontier := by
    simpa only [seedBase, seedSpace] using seed_in_frontier hfr idx.isLt
  refine evalGen_framedTriple_hp hpre
    (by
      simp only [BitPackedDoubleTabulation.hpCTab_mk, BitPackedDoubleTabulation.hpD_mk,
        BitPackedDoubleTabulation.hpBChar_mk, BitPackedDoubleTabulation.hpMOut_mk]
      exact hfr_idx)
    ?_
    (by
      simp only [BitPackedDoubleTabulation.hpCTab_mk, BitPackedDoubleTabulation.hpD_mk,
        singleEvalCost]
      exact le_rfl)
  have hsp := (BitPackedDoubleTabulation.evalProg_spec (U := 2 ^ SuccinctWhp.w0Whp U)
    (R := redBitsKick c n_max) (SuccinctWhp.w0Whp_pos U) le_rfl (hrep idx)
    ⟨salt, hs_lt⟩ ⟨xWord, hx_w0⟩).1
  dsimp only [BitPackedDoubleTabulation.evalProg, seedBase] at hsp
  rw [hsp]
  unfold evalSingleSeed
  have hsfin : (⟨salt % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
      Fin (2 ^ SuccinctWhp.bCharWhp n_max)) = ⟨salt, hs_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hs_lt)
  have hxfin : (⟨xWord % 2 ^ SuccinctWhp.w0Whp U, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) = ⟨xWord, hx_w0⟩ := Fin.ext (Nat.mod_eq_of_lt hx_w0)
  rw [Nat.and_two_pow_sub_one_eq_mod, hsfin, hxfin]
  exact (Nat.mod_eq_of_lt (BitPackedDoubleTabulation.evalSalted _ _ _ _ _ _ _ _ _ _).isLt).symm

private theorem evalFac_framedTriple {c U w k n_max base xWord : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hx : xWord < 2 ^ keyBits U) :
    Memory.FramedTriple w s
      (MultiLimbDoubleTabulation.evalMultiLimbGenProg
        ⟨BitPackedDoubleTabulation.mkHashParams w (SuccinctWhp.w0Whp U) (redBitsKick c n_max)
          (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max),
          base + headerWords, xWord, 0, 5, SuccinctWhp.bWhp n_max⟩)
      (5 * singleEvalCost c) ∅ fun r t =>
        r = evalFacSeed c U n_max θ xWord ∧ t = s := by
  have g := kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU
  have hx_w0 : xWord < 2 ^ SuccinctWhp.w0Whp U := by rwa [g.hmax_a]
  have hml := multiLimbPre_fac_of_witness hw (le_maskM_of_lt_keyBits hw hx le_rfl).2
  rw [mkQEnv_hp, mkQEnv_qp] at hml
  dsimp only [mkQuotientParams] at hml
  have hrep0 := hrep 0
  simp only [seedBase, Fin.val_zero, Nat.zero_mul, Nat.add_zero] at hrep0
  have hfr0 : base + headerWords + BitPackedDoubleTabulation.space w
      (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max) ≤
      s.frontier := by
    simpa only [seedBase, seedSpace, Nat.zero_mul, Nat.add_zero] using
      seed_in_frontier hfr (idx := 0) (by decide)
  have hft := MultiLimbDoubleTabulation.evalMultiLimbProg_spec
    (U := 2 ^ SuccinctWhp.w0Whp U) (R := redBitsKick c n_max)
    (sStart := 0) (L := 5) (sOut := SuccinctWhp.bWhp n_max)
    (SuccinctWhp.w0Whp_pos U) hrep0 ⟨xWord, hx_w0⟩ hml hfr0
  refine hft.mono le_rfl fun r t ⟨hr, ht⟩ => ⟨?_, ht⟩
  have hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max := by
    have := hml.saltsLe
    dsimp only [BitPackedDoubleTabulation.hpPowB_mk] at this
    omega
  rw [hr]
  unfold evalFacSeed
  rw [dite_eq_left hs5]
  dsimp only
  have hxfin : (⟨xWord % 2 ^ SuccinctWhp.w0Whp U, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) = ⟨xWord, hx_w0⟩ := Fin.ext (Nat.mod_eq_of_lt hx_w0)
  rw [hxfin]

private theorem evalSeed1_framedTriple {c U w k n_max base fac uSlot quot : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hfac : fac < 2 ^ SuccinctWhp.bWhp n_max) (huSlot : uSlot < 2 ^ cubbyExp n_max)
    (hquot : quot < 2 ^ fullQuotBits U n_max) :
    let inCub := (fac ||| (uSlot <<< SuccinctWhp.bWhp n_max)) |||
      (quot <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max))
    Memory.FramedTriple w s
      (BitPackedDoubleTabulation.evalGenProg
        (BitPackedDoubleTabulation.mkHashParams w (SuccinctWhp.w0Whp U) (redBitsKick c n_max)
          (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max),
          ((base + headerWords + seedSpace c w n_max, 0), inCub)))
      (singleEvalCost c) ∅ fun r t =>
        r = evalSingleSeed c U n_max 1 θ 0 inCub (SuccinctWhp.bCharWhp n_max) ∧ t = s := by
  have g := kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU
  have hcub := inCub_lt g hfac huSlot hquot
  have hft := evalGen_framedTriple (idx := 1) (salt := 0) hw hrep hfr (by decide)
    (hcub.2.2.2.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)))
  simpa only [Fin.val_one, one_mul] using hft

private theorem evalSeed2_framedTriple {c U w k n_max base fac cLocal bWrap quot : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hfac : fac < 2 ^ SuccinctWhp.bWhp n_max) (hcLocal : cLocal < cubbiesPerFac n_max)
    (hbWrap : bWrap < 2) (hquot : quot < 2 ^ fullQuotBits U n_max) :
    let pfx := fac ||| (cLocal <<< SuccinctWhp.bWhp n_max)
    let inPre := (pfx ||| (bWrap <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))) |||
      (quot <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2))
    Memory.FramedTriple w s
      (BitPackedDoubleTabulation.evalGenProg
        (BitPackedDoubleTabulation.mkHashParams w (SuccinctWhp.w0Whp U) (redBitsKick c n_max)
          (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max),
          ((base + headerWords + seedSpace c w n_max + seedSpace c w n_max, 0), inPre)))
      (singleEvalCost c) ∅ fun r t =>
        r = evalSingleSeed c U n_max 2 θ 0 inPre (SuccinctWhp.bCharWhp n_max) ∧ t = s := by
  have g := kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU
  have hpre := pfx_inPre_lt g hfac hcLocal hbWrap hquot
  have hft := evalGen_framedTriple (idx := 2) (salt := 0) hw hrep hfr (by decide)
    (hpre.2.2.2.2.2.1.trans_le (Nat.pow_le_pow_right two_pos hpre.2.2.2.2.2.2))
  simpa only [show (2 : Fin 32).val = 2 from rfl,
    show base + headerWords + 2 * seedSpace c w n_max =
      base + headerWords + seedSpace c w n_max + seedSpace c w n_max by ring] using hft

private theorem or_shiftLeft_eq_add_mul {lo hi h : ℕ} (hlo : lo < 2 ^ h) :
    lo ||| (hi <<< h) = lo + 2 ^ h * hi := by
  have h1 : (lo + 2 ^ h * hi) &&& (2 ^ h - 1) = lo := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm (2 ^ h) hi, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hlo]
  have h2 : (lo + 2 ^ h * hi) >>> h = hi := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm (2 ^ h) hi,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos h), Nat.div_eq_of_lt hlo, Nat.zero_add]
  calc lo ||| (hi <<< h)
      = ((lo + 2 ^ h * hi) &&& (2 ^ h - 1)) ||| (((lo + 2 ^ h * hi) >>> h) <<< h) := by
        rw [h1, h2]
    _ = lo + 2 ^ h * hi := or_shiftLeft_reconstruct (lo + 2 ^ h * hi) h

private def nrComposedPair (a' : ℕ) :
    (t : ℕ) → (Fin t → NRBlockFuncs a') →
      Equiv.Perm (Fin (2 ^ nrHalfLow a') × Fin (2 ^ nrHalfHigh a'))
  | 0, _ => Equiv.refl _
  | t + 1, blks =>
    (nrComposedPair a' t (fun i => blks i.castSucc)).trans (nrPairBlock (blks (Fin.last t)))

private theorem nrComposedEquiv_eq_permCongr (a' : ℕ) :
    ∀ (t : ℕ) (blks : Fin t → NRBlockFuncs a'),
      nrComposedEquiv a' t blks = (nrSplitEquiv a').symm.permCongr (nrComposedPair a' t blks)
  | 0, _ => by
    rw [nrComposedEquiv_zero]
    exact Equiv.ext fun x => (Equiv.symm_apply_apply (nrSplitEquiv a') x).symm
  | t + 1, blks => by
    rw [nrComposedEquiv_succ, nrComposedEquiv_eq_permCongr a' t]
    exact Equiv.ext fun x => by
      simp only [nrComposedPair, nrBlockEquiv, Equiv.trans_apply, Equiv.permCongr_def,
        Equiv.symm_symm, Equiv.apply_symm_apply]

private theorem nrIntraStep_framedTriple {c U w k n_max base pfx dir j lo hi : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hpfx : pfx < 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)) (hj : j < 21)
    (hin : (if j % 3 = 1 then hi else lo) < 2 ^ (3 * Dynamic.logLogFactor n_max)) :
    let idx := if dir = 0 then 3 + j else 23 - j
    have hidx : idx < 32 := by by_cases hd : dir = 0 <;> simp only [idx, hd, ↓reduceIte] <;> omega
    let sh := SuccinctWhp.bWhp n_max + cubbyExp n_max + 1
    let inHalf := if j % 3 = 1 then hi else lo
    let mVal := evalSingleSeed c U n_max ⟨idx, hidx⟩ θ 0 (pfx ||| (inHalf <<< sh))
      (3 * Dynamic.logLogFactor n_max)
    Memory.FramedTriple w s
      (nrIntraStepGenProg (⟨mkQEnv c U w k n_max base, pfx, dir⟩, ⟨j, lo, hi⟩))
      (singleEvalCost c) ∅ fun res t =>
        res = (if j % 3 = 1 then ⟨j + 1, lo ^^^ mVal, hi⟩
               else ⟨j + 1, lo, hi ^^^ mVal⟩) ∧ t = s := by
  intro idx hidx sh inHalf mVal
  have g := kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU
  have hinKey := (nrIn_lt g hpfx hin).2.trans_le (Nat.pow_le_pow_right two_pos g.hm_le_a)
  have hft := evalGen_framedTriple (idx := ⟨idx, hidx⟩) (salt := 0) hw hrep hfr (by decide) hinKey
  have hmask : evalSingleSeed c U n_max ⟨idx, hidx⟩ θ 0 (pfx ||| (inHalf <<< sh))
      (SuccinctWhp.bCharWhp n_max) &&& (2 ^ (3 * Dynamic.logLogFactor n_max) - 1) = mVal :=
    evalSingleSeed_and_mask (by have := g.h640; omega)
  unfold nrIntraStepGenProg
  by_cases hd : dir = 0 <;> by_cases hrem : j % 3 = 1 <;>
    simp only [idx, inHalf, sh, hd, hrem, ↓reduceIte, pure_bind, mkQEnv_hp, mkQEnv_qp,
      mkQuotientParams] at hft hmask ⊢ <;>
    refine Memory.FramedTriple.mono (c := singleEvalCost c + 0) ?_ (by omega)
      (fun _ _ h => h) <;>
    refine Memory.FramedTriple.call_eq hft subset_rfl ?_ <;>
    refine Memory.FramedTriple.pure ⟨?_, rfl⟩ <;>
    rw [hmask]

private theorem nrIntra_round_seeds_eq {c U n_max r : ℕ}
    (θ : KickSeedPrefix c U n_max 32) (pfx dir : ℕ) (hr : r < 7)
    (x₀ : Fin (2 ^ nrHalfLow (cubbyExp n_max)))
    (x₁ : Fin (2 ^ nrHalfHigh (cubbyExp n_max)))
    (x₂ : Fin (2 ^ nrHalfLow (cubbyExp n_max))) :
    let h := 3 * Dynamic.logLogFactor n_max
    let sh := SuccinctWhp.bWhp n_max + cubbyExp n_max + 1
    let blk := (if dir = 0 then intraNRBlocks c U n_max θ pfx
      else fun i => (intraNRBlocks c U n_max θ pfx (Fin.rev i)).rev) ⟨r, hr⟩
    evalSingleSeed c U n_max
      ⟨if dir = 0 then 3 + 3 * r else 23 - 3 * r, by split_ifs <;> omega⟩
      θ 0 (pfx ||| (x₀.val <<< sh)) h = (blk.f₀ x₀).val ∧
    evalSingleSeed c U n_max
      ⟨if dir = 0 then 3 + (3 * r + 1) else 23 - (3 * r + 1), by split_ifs <;> omega⟩
      θ 0 (pfx ||| (x₁.val <<< sh)) h = (blk.f₁ x₁).val ∧
    evalSingleSeed c U n_max
      ⟨if dir = 0 then 3 + (3 * r + 2) else 23 - (3 * r + 2), by split_ifs <;> omega⟩
      θ 0 (pfx ||| (x₂.val <<< sh)) h = (blk.f₂ x₂).val := by
  intro h sh blk
  have mkEq {a b : ℕ} {ha : a < 32} {hb : b < 32} (hab : a = b) :
      (⟨a, ha⟩ : Fin 32) = ⟨b, hb⟩ := Fin.ext hab
  dsimp only [blk]
  by_cases hd : dir = 0
  · simp only [hd, ↓reduceIte, intraNRBlocks]
    exact ⟨congrArg (fun i => evalSingleSeed c U n_max i θ 0 _ h) (mkEq (by omega)),
      congrArg (fun i => evalSingleSeed c U n_max i θ 0 _ h) (mkEq (by omega)),
      congrArg (fun i => evalSingleSeed c U n_max i θ 0 _ h) (mkEq (by omega))⟩
  · simp only [hd, ↓reduceIte, intraNRBlocks, NRBlockFuncs.rev, Fin.val_rev]
    exact ⟨congrArg (fun i => evalSingleSeed c U n_max i θ 0 _ h) (mkEq (by omega)),
      congrArg (fun i => evalSingleSeed c U n_max i θ 0 _ h) (mkEq (by omega)),
      congrArg (fun i => evalSingleSeed c U n_max i θ 0 _ h) (mkEq (by omega))⟩

private theorem nrIntra_block_framedTriple {c U w k n_max base pfx dir r : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hpfx : pfx < 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)) (hr : r < 7)
    (p : Fin (2 ^ nrHalfLow (cubbyExp n_max)) × Fin (2 ^ nrHalfHigh (cubbyExp n_max))) :
    let blks : Fin 7 → NRBlockFuncs (cubbyExp n_max) :=
      if dir = 0 then intraNRBlocks c U n_max θ pfx
      else fun i => (intraNRBlocks c U n_max θ pfx (Fin.rev i)).rev
    let p' := nrPairBlock (blks ⟨r, hr⟩) p
    Memory.FramedTriple w s
      (iterate nrIntraStepGenProg ⟨mkQEnv c U w k n_max base, pfx, dir⟩ 3
        ⟨3 * r, p.1.val, p.2.val⟩)
      (3 * singleEvalCost c) ∅ fun res t =>
        res = ⟨3 * (r + 1), p'.1.val, p'.2.val⟩ ∧ t = s := by
  intro blks p'
  set h := 3 * Dynamic.logLogFactor n_max
  have hlow : nrHalfLow (cubbyExp n_max) = h := by unfold nrHalfLow cubbyExp; omega
  have hhigh : nrHalfHigh (cubbyExp n_max) = h := by unfold nrHalfHigh cubbyExp; omega
  set blk := blks ⟨r, hr⟩
  set p1 := FeistelPerm.feistelRightEquiv blk.f₀ p
  set p2 := FeistelPerm.feistelPairEquiv blk.f₁ p1
  set p3 := FeistelPerm.feistelRightEquiv blk.f₂ p2
  have hp1_1 : p1.1 = p.1 := by simp [p1, FeistelPerm.feistelRightEquiv_apply]
  have hp2_2 : p2.2 = p1.2 := by
    simp [p2, FeistelPerm.feistelPairEquiv_apply, FeistelPerm.feistelPair]
  have hp3_1 : p3.1 = p2.1 := by simp [p3, FeistelPerm.feistelRightEquiv_apply]
  have hf0 := nrIntraStep_framedTriple (dir := dir) (j := 3 * r) (lo := p.1.val) (hi := p.2.val)
    hw hrep hfr hpfx (by omega)
    (by simpa [show (3 * r) % 3 ≠ 1 by omega] using
      Nat.lt_of_lt_of_eq p.1.isLt (congrArg (2 ^ ·) hlow))
  have hf1 := nrIntraStep_framedTriple (dir := dir) (j := 3 * r + 1) (lo := p.1.val)
    (hi := p1.2.val) hw hrep hfr hpfx (by omega)
    (by simpa [show (3 * r + 1) % 3 = 1 by omega] using
      Nat.lt_of_lt_of_eq p1.2.isLt (congrArg (2 ^ ·) hhigh))
  have hf2 := nrIntraStep_framedTriple (dir := dir) (j := 3 * r + 2) (lo := p2.1.val)
    (hi := p1.2.val) hw hrep hfr hpfx (by omega)
    (by simpa [show (3 * r + 2) % 3 ≠ 1 by omega] using
      Nat.lt_of_lt_of_eq p2.1.isLt (congrArg (2 ^ ·) hlow))
  dsimp only at hf0 hf1 hf2
  simp only [show (3 * r) % 3 ≠ 1 by omega, show (3 * r + 1) % 3 = 1 by omega,
    show (3 * r + 2) % 3 ≠ 1 by omega, ↓reduceIte] at hf0 hf1 hf2
  obtain ⟨h0_eq, h1_eq, h2_eq⟩ := nrIntra_round_seeds_eq θ pfx dir hr p.1 p1.2 p2.1
  rw [h0_eq, ← FeistelPerm.val_recoverLeft blk.f₀ p.2 p.1] at hf0
  rw [h1_eq, show p.1.val ^^^ (blk.f₁ p1.2).val = p2.1.val by
    simp [p2, FeistelPerm.feistelPairEquiv_apply, FeistelPerm.feistelPair,
      FeistelPerm.val_feistelHead, hp1_1]] at hf1
  rw [h2_eq, show p1.2.val ^^^ (blk.f₂ p2.1).val = p3.2.val by
    simp [p3, FeistelPerm.feistelRightEquiv_apply, hp2_2]] at hf2
  let env : NrIntraEnv := ⟨mkQEnv c U w k n_max base, pfx, dir⟩
  change Memory.FramedTriple w s
    (nrIntraStepGenProg (env, ⟨3 * r, p.1.val, p.2.val⟩) >>= fun st1 =>
      nrIntraStepGenProg (env, st1) >>= fun st2 =>
        nrIntraStepGenProg (env, st2) >>= fun st3 => pure st3) _ _ _
  have hpure : Memory.FramedTriple w s
      (pure (⟨3 * r + 2 + 1, p2.1.val, p3.2.val⟩ : NrIntraState)) 0 ∅
      fun res t => res = ⟨3 * (r + 1), p'.1.val, p'.2.val⟩ ∧ t = s :=
    Memory.FramedTriple.pure ⟨by
      change NrIntraState.mk (3 * r + 2 + 1) p2.1.val p3.2.val =
        NrIntraState.mk (3 * (r + 1)) p3.1.val p3.2.val
      rw [hp3_1, show 3 * r + 2 + 1 = 3 * (r + 1) by omega], rfl⟩
  exact (Memory.FramedTriple.call_eq hf0 subset_rfl
    (Memory.FramedTriple.call_eq hf1 subset_rfl
      (Memory.FramedTriple.call_eq hf2 subset_rfl hpure))).mono (by omega) fun _ _ h => h

private theorem nrIntra_blocks_framedTriple {c U w k n_max base pfx dir : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hpfx : pfx < 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))
    (p0 : Fin (2 ^ nrHalfLow (cubbyExp n_max)) × Fin (2 ^ nrHalfHigh (cubbyExp n_max)))
    (t : ℕ) (ht : t ≤ 7) :
    let blks : Fin 7 → NRBlockFuncs (cubbyExp n_max) :=
      if dir = 0 then intraNRBlocks c U n_max θ pfx
      else fun i => (intraNRBlocks c U n_max θ pfx (Fin.rev i)).rev
    let pt := nrComposedPair (cubbyExp n_max) t (fun i => blks ⟨i.val, i.isLt.trans_le ht⟩) p0
    Memory.FramedTriple w s
      (iterate nrIntraStepGenProg ⟨mkQEnv c U w k n_max base, pfx, dir⟩ (3 * t)
        ⟨0, p0.1.val, p0.2.val⟩)
      (3 * t * singleEvalCost c) ∅ fun res t' =>
        res = ⟨3 * t, pt.1.val, pt.2.val⟩ ∧ t' = s := by
  induction t with
  | zero =>
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  | succ t ih =>
    intro blks pt
    rw [show 3 * (t + 1) = 3 * t + 3 by ring, iterate_add]
    have h1 := ih (Nat.le_of_succ_le ht)
    have h2 := nrIntra_block_framedTriple (dir := dir) hw hrep hfr hpfx ht
      (nrComposedPair (cubbyExp n_max) t
        (fun i => blks ⟨i.val, i.isLt.trans_le (Nat.le_of_succ_le ht)⟩) p0)
    exact (Memory.FramedTriple.call_eq h1 subset_rfl h2).mono (by ring_nf; exact le_rfl)
      fun _ _ h => h

private theorem nrIntraLoop_framedTriple {c U w k n_max base pfx dir : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hpfx : pfx < 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))
    (sIn : Fin (cubbySize n_max)) :
    Memory.FramedTriple w s
      (nrIntraLoopGenProg ⟨mkQEnv c U w k n_max base, pfx, dir, sIn.val, 21⟩)
      (21 * singleEvalCost c) ∅ fun r t =>
        r = (if dir = 0 then (intraNREquiv c U n_max θ pfx sIn).val
             else ((intraNREquiv c U n_max θ pfx).symm sIn).val) ∧ t = s := by
  let sIn' : Fin (2 ^ cubbyExp n_max) := ⟨sIn.val, sIn.isLt⟩
  let p0 := nrSplitEquiv (cubbyExp n_max) sIn'
  have h7 := nrIntra_blocks_framedTriple (dir := dir) hw hrep hfr hpfx p0 7 le_rfl
  dsimp only at h7
  set blks : Fin 7 → NRBlockFuncs (cubbyExp n_max) :=
    if dir = 0 then intraNRBlocks c U n_max θ pfx
    else fun i => (intraNRBlocks c U n_max θ pfx (Fin.rev i)).rev
  have hlow : nrHalfLow (cubbyExp n_max) = 3 * Dynamic.logLogFactor n_max := by
    unfold nrHalfLow cubbyExp
    omega
  have hp0_1 : sIn.val &&& (mkQEnv c U w k n_max base).qp.maskHalf = p0.1.val := by
    rw [mkQEnv_qp]
    dsimp only [mkQuotientParams]
    change sIn.val &&& (2 ^ (3 * Dynamic.logLogFactor n_max) - 1) =
      FeistelQuotient.keyLow (nrHalfLow (cubbyExp n_max)) sIn.val
    rw [FeistelQuotient.keyLow, hlow, Nat.and_two_pow_sub_one_eq_mod]
  have hp0_2 : sIn.val >>> (mkQEnv c U w k n_max base).qp.threeEll = p0.2.val := by
    rw [mkQEnv_qp]
    dsimp only [mkQuotientParams]
    change sIn.val >>> (3 * Dynamic.logLogFactor n_max) =
      FeistelQuotient.keyQuotient (nrHalfLow (cubbyExp n_max)) sIn.val
    rw [FeistelQuotient.keyQuotient, hlow, Nat.shiftRight_eq_div_pow]
  set pFinal := nrComposedPair (cubbyExp n_max) 7 blks p0
  have h7' : Memory.FramedTriple w s
      (iterate nrIntraStepGenProg ⟨mkQEnv c U w k n_max base, pfx, dir⟩ 21
        ⟨0, p0.1.val, p0.2.val⟩)
      (21 * singleEvalCost c) ∅ fun res t' =>
        res = ⟨21, pFinal.1.val, pFinal.2.val⟩ ∧ t' = s := h7
  have hpure : Memory.FramedTriple w s
      (pure (pFinal.1.val ||| (pFinal.2.val <<< (mkQEnv c U w k n_max base).qp.threeEll))) 0 ∅
      fun r t => r = (if dir = 0 then (intraNREquiv c U n_max θ pfx sIn).val
        else ((intraNREquiv c U n_max θ pfx).symm sIn).val) ∧ t = s := by
    refine Memory.FramedTriple.pure ⟨?_, rfl⟩
    rw [mkQEnv_qp]
    dsimp only [mkQuotientParams]
    rw [← hlow, or_shiftLeft_eq_add_mul pFinal.1.isLt]
    have hcomp_fin : (nrSplitEquiv (cubbyExp n_max)).symm pFinal =
        nrComposedEquiv (cubbyExp n_max) 7 blks sIn' := by
      rw [nrComposedEquiv_eq_permCongr, Equiv.permCongr_apply, Equiv.symm_symm]
    have hcomp : pFinal.1.val + 2 ^ nrHalfLow (cubbyExp n_max) * pFinal.2.val =
        (nrComposedEquiv (cubbyExp n_max) 7 blks sIn).val :=
      (congrArg Fin.val hcomp_fin).trans
        (congrArg (fun x => (nrComposedEquiv (cubbyExp n_max) 7 blks x).val) (Fin.ext rfl))
    rw [hcomp]
    by_cases hdir : dir = 0
    · simp only [hdir, ↓reduceIte, blks]
      rfl
    · simp only [hdir, ↓reduceIte, blks, ← nrComposedEquiv_symm]
      rfl
  unfold nrIntraLoopGenProg nrIntraLoopInnerGenProg
  simp only [pure_bind, hp0_1, hp0_2]
  exact (Memory.FramedTriple.call_eq h7' subset_rfl hpure).mono (by omega) fun _ _ h => h

private theorem framedTriple_seq4 {α₁ α₂ α₃ α₄ β : Type} {w : ℕ} {s : Memory.State}
    {p₁ : Memory.Prog α₁} {p₂ : α₁ → Memory.Prog α₂} {p₃ : α₁ → α₂ → Memory.Prog α₃}
    {p₄ : α₁ → α₂ → α₃ → Memory.Prog α₄} {out : α₁ → α₂ → α₃ → α₄ → β}
    {c₁ c₂ c₃ c₄ cTot : ℕ} {v₁ : α₁} {v₂ : α₂} {v₃ : α₃} {v₄ : α₄} {vOut : β}
    (h₁ : Memory.FramedTriple w s p₁ c₁ ∅ fun r t => r = v₁ ∧ t = s)
    (h₂ : Memory.FramedTriple w s (p₂ v₁) c₂ ∅ fun r t => r = v₂ ∧ t = s)
    (h₃ : Memory.FramedTriple w s (p₃ v₁ v₂) c₃ ∅ fun r t => r = v₃ ∧ t = s)
    (h₄ : Memory.FramedTriple w s (p₄ v₁ v₂ v₃) c₄ ∅ fun r t => r = v₄ ∧ t = s)
    (hcost : c₁ + (c₂ + (c₃ + (c₄ + 0))) ≤ cTot)
    (hout : out v₁ v₂ v₃ v₄ = vOut) :
    Memory.FramedTriple w s
      (p₁ >>= fun x₁ => p₂ x₁ >>= fun x₂ => p₃ x₁ x₂ >>= fun x₃ =>
        p₄ x₁ x₂ x₃ >>= fun x₄ => pure (out x₁ x₂ x₃ x₄))
      cTot ∅ fun r t => r = vOut ∧ t = s := by
  refine Memory.FramedTriple.mono ?_ hcost fun _ _ h => h
  refine Memory.FramedTriple.call_eq h₁ subset_rfl ?_
  refine Memory.FramedTriple.call_eq h₂ subset_rfl ?_
  refine Memory.FramedTriple.call_eq h₃ subset_rfl ?_
  refine Memory.FramedTriple.call_eq h₄ subset_rfl ?_
  exact Memory.FramedTriple.pure ⟨hout, rfl⟩

/-- Read-only `Memory.FramedTriple` specification (empty frame `∅`, admissibility, unchanged state,
memory charge `4 * singleEvalCost c`, and exact pure refinement against `evalAuxKey`) for
`evalAuxKeyProg`. -/
theorem evalAuxKeyProg_spec {c U w k n_max base : ℕ} {θ : KickSeedPrefix c U n_max 32}
    {s : Memory.State} (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier) (u : Fin U) :
    Memory.FramedTriple w s (evalAuxKeyProg c U w k n_max base u.val)
      (4 * singleEvalCost c) ∅ fun r t => r = evalAuxKey c U k n_max θ u ∧ t = s := by
  have hu : u.val < 2 ^ keyBits U := u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)
  have h0 := evalGen_framedTriple (idx := 24) (salt := 0) hw hrep hfr (by decide) hu
  have h1 := evalGen_framedTriple (idx := 24) (salt := 1) hw hrep hfr (by decide) hu
  have h2 := evalGen_framedTriple (idx := 24) (salt := 2) hw hrep hfr (by decide) hu
  have h3 := evalGen_framedTriple (idx := 24) (salt := 3) hw hrep hfr (by decide) hu
  simp only [show (24 : Fin 32).val = 24 from rfl] at h0 h1 h2 h3
  have g := kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU
  unfold evalAuxKeyProg evalAuxKeyGenProg
  simp only [pure_bind, mkQEnv_hp, mkQEnv_qp, mkQuotientParams]
  refine framedTriple_seq4 h0 h1 h2 h3 (by omega) ?_
  unfold evalAuxKey
  congr 1
  · exact evalSingleSeed_and_mask ((cubbyCapBits_le_two_mul_cubbyExp k n_max).trans
      (by have := g.h640; unfold cubbyExp; omega))
  · exact evalSingleSeed_and_mask (by have := g.h640; unfold cubbyExp; omega)
  · exact evalSingleSeed_and_mask (by have := g.hm_ge; unfold bChunk SuccinctWhp.bCharWhp; omega)

/-- Read-only `Memory.FramedTriple` specification (empty frame `∅`, admissibility, unchanged state,
memory charge `28 * singleEvalCost c`, and exact pure refinement against `encodeKey`) for
`encodeKeyProg`. -/
theorem encodeKeyProg_spec {c U w k n_max base : ℕ} {θ : KickSeedPrefix c U n_max 32}
    {s : Memory.State} (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier) (u : Fin U) :
    Memory.FramedTriple w s (encodeKeyProg c U w k n_max base u.val)
      (28 * singleEvalCost c) ∅ fun r t => r = encodeKey c U n_max θ u ∧ t = s := by
  have g := kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU
  have hu : u.val < 2 ^ keyBits U := u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)
  set uRest := u.val >>> SuccinctWhp.bWhp n_max
  have hfacFt := evalFac_framedTriple hw hrep hfr
    ((Nat.shiftRight_le u.val (SuccinctWhp.bWhp n_max)).trans_lt hu)
  set fac := (u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^ evalFacSeed c U n_max θ uRest
  set uSlot := (uRest >>> cubbyExp n_max) &&& (cubbySize n_max - 1)
  set quot := (uRest >>> cubbyExp n_max) >>> cubbyExp n_max
  set inCub := (fac ||| (uSlot <<< SuccinctWhp.bWhp n_max)) |||
    (quot <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max))
  have hfac_lt : fac < 2 ^ SuccinctWhp.bWhp n_max :=
    Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _) (evalFacSeed_lt c U n_max θ uRest)
  have hraw1Ft := evalSeed1_framedTriple hw hrep hfr hfac_lt
    (Nat.and_two_pow_sub_one_lt (uRest >>> cubbyExp n_max) (cubbyExp n_max))
    (quot_lt_fullQuotBits hw.hth hw.hnU hu)
  set C_f := max 1 (cubbiesPerFac n_max)
  set cLocal := ((uRest &&& (cubbySize n_max - 1)) +
    evalSingleSeed c U n_max 1 θ 0 inCub (SuccinctWhp.bCharWhp n_max) % C_f) % C_f
  set bWrap := (uRest &&& (cubbySize n_max - 1)) / C_f
  set pfx := fac ||| (cLocal <<< SuccinctWhp.bWhp n_max)
  set inPre := (pfx ||| (bWrap <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))) |||
    (quot <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2))
  have hcLocal_lt : cLocal < cubbiesPerFac n_max := by
    dsimp only [cLocal, C_f]
    rw [max_eq_right g.hcf_pos]
    exact Nat.mod_lt _ g.hcf_pos
  have hbWrap_lt : bWrap < 2 := (valid_encodeKey hw.hth hw.hnU θ u).2.2.1
  have hpre := pfx_inPre_lt g hfac_lt hcLocal_lt hbWrap_lt (quot_lt_fullQuotBits hw.hth hw.hnU hu)
  have hraw2Ft := evalSeed2_framedTriple hw hrep hfr hfac_lt hcLocal_lt hbWrap_lt
    (quot_lt_fullQuotBits hw.hth hw.hnU hu)
  have hmask2 : evalSingleSeed c U n_max 2 θ 0 inPre (SuccinctWhp.bCharWhp n_max) &&&
      (cubbySize n_max - 1) = evalSingleSeed c U n_max 2 θ 0 inPre (cubbyExp n_max) :=
    evalSingleSeed_and_mask (by have := g.h640; unfold cubbyExp; omega)
  have hs1_lt : uSlot ^^^ evalSingleSeed c U n_max 2 θ 0 inPre (cubbyExp n_max) < cubbySize n_max :=
    Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _) (Nat.and_two_pow_sub_one_lt _ _)
  have hnrFt := nrIntraLoop_framedTriple (dir := 0) hw hrep hfr hpre.2.1
    ⟨uSlot ^^^ evalSingleSeed c U n_max 2 θ 0 inPre (cubbyExp n_max), hs1_lt⟩
  simp only [↓reduceIte] at hnrFt
  unfold encodeKeyProg encodeKeyGenProg
  simp only [pure_bind, mkQEnv_hp, mkQEnv_qp, mkQuotientParams]
  refine framedTriple_seq4 hfacFt hraw1Ft hraw2Ft (by rw [hmask2]; exact hnrFt) (by omega) ?_
  have henc : encodeKey c U n_max θ u = ⟨fac, cLocal, bWrap,
      (intraNREquiv c U n_max θ pfx ⟨(uSlot ^^^ evalSingleSeed c U n_max 2 θ 0 inPre
        (cubbyExp n_max)) % cubbySize n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩).val, quot⟩ := rfl
  rw [henc]
  congr 1
  exact congrArg (fun x => (intraNREquiv c U n_max θ pfx x).val)
    (Fin.ext (Nat.mod_eq_of_lt hs1_lt).symm)

/-- Read-only `Memory.FramedTriple` specification (empty frame `∅`, admissibility, unchanged state,
memory charge `28 * singleEvalCost c`, and exact pure refinement against `decodeKey`) for
`decodeKeyProg`. -/
theorem decodeKeyProg_spec {c U w k n_max base : ℕ} {θ : KickSeedPrefix c U n_max 32}
    {s : Memory.State} {ek : EncodedKey}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hval : ek.Valid U n_max) :
    Memory.FramedTriple w s (decodeKeyProg c U w k n_max base ek)
      (28 * singleEvalCost c) ∅ fun r t => r = decodeKey c U n_max θ ek ∧ t = s := by
  have g := kickGeom_of_params hw.hth hw.hn hw.hnU hw.hU
  obtain ⟨hfac_lt, hcLocal_lt, hbWrap_lt, hsPref_lt, hquot_lt⟩ := hval
  set pfx := ek.fac ||| (ek.cLocal <<< SuccinctWhp.bWhp n_max)
  have hpre := pfx_inPre_lt g hfac_lt hcLocal_lt hbWrap_lt hquot_lt
  have hnrFt := nrIntraLoop_framedTriple (dir := 1) hw hrep hfr hpre.2.1 ⟨ek.sPref, hsPref_lt⟩
  simp only [one_ne_zero, ↓reduceIte] at hnrFt
  set s1 := ((intraNREquiv c U n_max θ pfx).symm ⟨ek.sPref, hsPref_lt⟩).val
  set inPre := (pfx ||| (ek.bWrap <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))) |||
    (ek.quot <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2))
  have hraw2Ft := evalSeed2_framedTriple hw hrep hfr hfac_lt hcLocal_lt hbWrap_lt hquot_lt
  have hmask2 : evalSingleSeed c U n_max 2 θ 0 inPre (SuccinctWhp.bCharWhp n_max) &&&
      (cubbySize n_max - 1) = evalSingleSeed c U n_max 2 θ 0 inPre (cubbyExp n_max) :=
    evalSingleSeed_and_mask (by have := g.h640; unfold cubbyExp; omega)
  set uSlot := s1 ^^^ evalSingleSeed c U n_max 2 θ 0 inPre (cubbyExp n_max)
  have huSlot_lt : uSlot < 2 ^ cubbyExp n_max :=
    Nat.xor_lt_two_pow ((intraNREquiv c U n_max θ pfx).symm ⟨ek.sPref, hsPref_lt⟩).isLt
      (Nat.and_two_pow_sub_one_lt _ _)
  have hraw1Ft := evalSeed1_framedTriple hw hrep hfr hfac_lt huSlot_lt hquot_lt
  set C_f := max 1 (cubbiesPerFac n_max)
  set inCub := (ek.fac ||| (uSlot <<< SuccinctWhp.bWhp n_max)) |||
    (ek.quot <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max))
  set rShift := evalSingleSeed c U n_max 1 θ 0 inCub (SuccinctWhp.bCharWhp n_max) % C_f
  set uCub := (ek.bWrap * C_f + (ek.cLocal + C_f - rShift) % C_f) &&& (cubbySize n_max - 1)
  have hrec := uRest_reconstruct_lt g
    (Nat.and_two_pow_sub_one_lt (ek.bWrap * C_f + (ek.cLocal + C_f - rShift) % C_f)
      (cubbyExp n_max))
    huSlot_lt hquot_lt hfac_lt
  have hfacFt := evalFac_framedTriple hw hrep hfr
    (hrec.2.2.2.1.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)))
  unfold decodeKeyProg decodeKeyGenProg
  simp only [pure_bind, mkQEnv_hp, mkQEnv_qp, mkQuotientParams]
  refine framedTriple_seq4 hnrFt hraw2Ft
    (by rw [hmask2]; exact hraw1Ft) (by rw [hmask2]; exact hfacFt) (by omega) ?_
  rw [hmask2]
  have hsPref_eq : (⟨ek.sPref % cubbySize n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
      Fin (cubbySize n_max)) = ⟨ek.sPref, hsPref_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hsPref_lt)
  unfold decodeKey
  simp only [hsPref_eq]
  rfl

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
