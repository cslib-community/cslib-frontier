/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCodeProg.Env
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCodeProg.Codec

/-!
# Word-RAM Injective Key Quotienting and Auxiliary Hash Compilation for `k`-Kick Trees

Intermediate building block toward the STOC 2022 `k`-kick tree dynamic dictionary tracked in
#5186 (not the full dictionary endpoint). Building directly atop
`CslibFrontier/DataStructure/Dictionary/WordRAM/KickTree/QuotientCode.lean`, this umbrella module
re-exports the `word_enc_structure` register layouts (`encEncodedKey`, `encAuxKeyHashes`,
`QuotientParams`, `QEnv`), runtime safety witnesses (`QuotientWitness`, `QuotientEnv`), and
parameter-free (`¬ReadsWidth`) plus specialized Word-RAM `Memory.Prog` evaluators
(`encodeKeyGenProg`, `decodeKeyGenProg`, `evalAuxKeyGenProg`, `encodeKeyProg`, `decodeKeyProg`,
`evalAuxKeyProg`) wired directly over `MultiLimbDoubleTabulation`, `BitPackedDoubleTabulation`,
`SeedBundleProg`, and `Memory.FramedTriple`, supporting Sections 5.1 and 5.3 of
[BenderFarachColtonKuszmaulKuszmaulLiu2022] (`arXiv:2111.00602v2`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.encEncodedKey`, `encAuxKeyHashes`: 5-word and
  4-word `word_enc_structure` register encodings for `EncodedKey` and `AuxKeyHashes`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.QuotientParams`, `encQuotientParams`,
  `mkQuotientParams`, `QEnv`, `encQEnv`, `mkQEnv`, `QuotientWitness`, `QuotientEnv`,
  `EncodeKeyPre`, `DecodeKeyPre`: runtime parameter records, register encodings, and safety
  preconditions.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.encodeKeyGenProg`, `decodeKeyGenProg`,
  `evalAuxKeyGenProg`, `encodeKeyProg`, `decodeKeyProg`, `evalAuxKeyProg`, `singleEvalCost`:
  parameter-free and specialized Word-RAM `Memory.Prog` evaluators and single-seed memory cost.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.quotientWitness_of_seedPrefixRep`,
  `quotientEnv_of_seedPrefixRep`, `fits_encQEnv`: `QuotientWitness` / `QuotientEnv` construction
  from `SeedPrefixRep` and 30-word fit certificate for `encQEnv`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizes_encodeKeyGen`,
  `realizes_decodeKeyGen`, `realizes_evalAuxKeyGen`, `clientState_encodeKeyGenProg`,
  `clientState_decodeKeyGenProg`, `clientState_evalAuxKeyGenProg`: uniform width-free
  (`¬ReadsWidth`, zero auxiliary work) `Realizes .exact` certificates and unconditional read-only
  state preservation lemmas.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.encodeKeyProg_spec`, `decodeKeyProg_spec`,
  `evalAuxKeyProg_spec`, `memoryCost_encodeKeyProg`, `memoryCost_decodeKeyProg`,
  `memoryCost_evalAuxKeyProg`: read-only `Memory.FramedTriple` specifications (empty frame `∅`,
  `ValidHistory` admissibility, unchanged state, exact pure refinement) and `O_c(1)` exact memory
  charges (`28 * singleEvalCost c`, `28 * singleEvalCost c`, `4 * singleEvalCost c`).

## Implementation notes

The implementation is decomposed into three cohesive submodules under `QuotientCodeProg/`:
* `QuotientCodeProg.Env`: register encodings, `QuotientParams`/`QEnv` records, runtime witnesses
  (`QuotientWitness`, `QuotientEnv`, `EncodeKeyPre`, `DecodeKeyPre`), large-regime geometry
  (`KickGeom`), and single-seed framed evaluation (`evalGen_framedTriple`).
* `QuotientCodeProg.IntraNR`: the 7-block (21-step) intra-cubby Naor–Reingold permutation loop
  (`nrIntraLoopGenProg`), its `Realizes .exact` certificate, and its `Memory.FramedTriple`
  refinement against `intraNREquiv` (imported privately by `QuotientCodeProg.Codec`).
* `QuotientCodeProg.Codec`: the three top-level evaluators (`evalAuxKey*`, `encodeKey*`,
  `decodeKey*`), their `Realizes .exact` certificates, exact memory charges, and
  `Memory.FramedTriple` specifications.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`, Sections 5.1 and 5.3).
* [M. Naor and O. Reingold, *On the Construction of Pseudorandom Permutations: Luby–Rackoff
  Revisited*][NaorReingold1999], *J. Cryptology* 12(1):29–66, 1999.
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation,
  and High Independence*][Thorup2013], FOCS 2013, pp. 90–99 (`arXiv:1311.3121`).
-/
