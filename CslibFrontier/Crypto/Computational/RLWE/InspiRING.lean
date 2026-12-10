/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.InspiRING.Basic
public import CslibFrontier.Crypto.Computational.RLWE.InspiRING.Pack
public import CslibFrontier.Crypto.Computational.RLWE.InspiRING.Security

/-!
# InspiRING 2-KSK LWE-to-RLWE Ring Packing and Fixed-Query Pseudorandomness

Hub module for the two-key-switching-key InspiRING LWE-to-RLWE ring-packing construction over
`R_q = ℤ_q[X] / (X^d + 1)` (`d = 2^m`, `1 ≤ m`, odd modulus `q`), stacked on
`CslibFrontier.Crypto.Computational.RLWE.KeySwitch`:

* `CslibFrontier.Crypto.Computational.RLWE.InspiRING.Basic`: negacyclic reversal and LWE
  inner-product embedding (`negacyclicRev`, `negacyclicRevInv`, `negacyclicRevEquiv`,
  `rotMatrix_zero_eq_negacyclicRevInv`, `coeffs_zero_negacyclicRev_mul`), two-KSK key bundle
  (`KeyBundle`, `IsKeyBundle`), Horner `⟨5⟩`-chain (`fiveChainSteps`, `fiveChainNoise`), and full
  two-KSK Galois trace chain (`traceChain2KSK`, `traceChain2KSK_phase`,
  `abs_traceChain2KSKNoise_le`) with sharp `2^b - 1` digit bounds.
* `CslibFrontier.Crypto.Computational.RLWE.InspiRING.Pack`: shared `LWEQueries` /
  `encryptLWEQueries` ciphertext format, offline mask-only CRS preprocessing (`preprocessPack`),
  single-addition online packing (`pack`, `phase_pack`), exact packed-phase identity
  (`pack_phase`, `pack_phase_encryptLWEQueries`), and sharp `ℓ_∞` noise bound
  (`abs_packNoise_le`).
* `CslibFrontier.Crypto.Computational.RLWE.InspiRING.Security`: rank-1 Module-LWE query
  extraction (`extractLWEQueries`, `extractLWEQueries_uniform_eq`, `clientViewLaw_eq_map`),
  concrete two-hop advantage bound (`keyBundle_and_queries_advantage_le`), explicit two-key RLWE
  automorphism key-decoupling assumption (`AutomorphCircularSecure`, novel to this library), and
  modular asymptotic PPT reductions for arbitrary nonzero binary modulus families `q κ` (including
  odd moduli) (`clientView_indistinguishable_hybrid_of_automorphCircularSecure`,
  `hybridView_indistinguishable_uniform_of_moduleLWEWith`,
  `keyBundle_and_queries_indistinguishable_of_automorphCircularSecure`,
  `fixedQueries_indistinguishable_of_automorphCircularSecure`).

## Scope

Packing correctness proves deterministic algebraic phase recovery and worst-case `ℓ_∞` noise bounds
for offline CRS `preprocessPack` and online `pack` given caller-supplied `IsKeyBundle` parameters
(`1 ≤ m`, odd `q`, `q ≤ 2 ^ (ℓ * b)`). Security proves fixed-query pseudorandomness and two-message
fixed-query indistinguishability of `(kb, queries)` for preselected query vectors independent of
the sampled key bundle under rank-1 `DecisionModuleLWEWith` and the novel key-decoupling assumption
`AutomorphCircularSecure`. It does not construct a full PIR protocol, adaptive chosen-query PIR
privacy, sampled-noise decryption failure bounds, or machine runtime certificates; full PIR and FHE
objectives are tracked in
[roadmap/cryptography.md](https://github.com/cslib-community/cslib-frontier/blob/main/roadmap/cryptography.md).
No primary-source internal theorem/section locators or `register_result` entries are claimed.

## References

Background references for InspiRING ring packing, LWE-to-RLWE conversion, and RLWE circular
security (primary PDFs were not locally inspected for internal theorem/section locators):

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [D. Boneh, S. Halevi, M. Hamburg, and R. Ostrovsky, *Circular-Secure Encryption from Decision
  Diffie-Hellman*][BonehHaleviHamburgOstrovsky2008], CRYPTO 2008.
-/
