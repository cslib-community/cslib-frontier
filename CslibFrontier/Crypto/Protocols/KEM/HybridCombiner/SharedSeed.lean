/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Framing
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.NominalGroup
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Seeded Component KEMs, Shared-Seed Key Generation, and Key-Format Equivalence

This module formalizes the seeded component KEM interface and the shared-seed vs. expanded
key-generation formats of [ConnollyBarnesGrubbs2026], Sections 4.1, 4.3, 5.1.1, 5.1.2, and 5.2,
together with the `DeriveKeyPair` / `GenerateKeyPair` distribution requirement and two-step hybrid
reduction of PR `#130`, Sections 4.1 and 6.4.1.

In [ConnollyBarnesGrubbs2026], Section 5.2, the default hybrid decapsulation key is a single
shared seed expanded by a `PRG` into component seeds (`expandDecapsKeyG` for `UG`/`CG`,
`expandDecapsKeyK` for `UK`/`CK`), whereas the alternative expanded format stores
`HybridSecretKey` (`(dk_PQ, dk_T, ek_PQ, ek_T)`) generated independently by the components.
PR `#130` Section 6.4.1 bridges the two formats in two steps (yielding three concrete advantage
terms):
1. replacing the `PRG`-expanded component seeds with independent seeds,
2. replacing `KEM_PQ.DeriveKeyPair` on a fresh seed with `KEM_PQ.GenerateKeyPair`, and
3. replacing `Group_T.RandomScalar` (for `G`) or `KEM_T.DeriveKeyPair` (for `K`) on a fresh seed
   with the corresponding independent component sampler.

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.ComponentKEM`: component KEM interface with fallible
  `generateKeyPair`, deterministic fallible `deriveKeyPair`, fallible `encaps`, and fallible
  `decaps` ([ConnollyBarnesGrubbs2026], Section 4.1 and PR `#130` Section 5.7), plus
  `KEM.toComponentKEM` bridging from `Cslib.Crypto.KEM`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.ComponentKEM.Correct`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ComponentKEM.ByteSizes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ComponentKEM.ByteWellFormed`: exact correctness and
  fixed-width byte-length invariants.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.SharedSeedKeyPair`: named `(ek, dk)` key pair in the
  shared-seed format.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.expandDecapsKeyG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.expandDecapsKeyK`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.deriveKeyPairG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.deriveKeyPairK`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.decapsToEncapsG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.decapsToEncapsK`: shared-seed key expansion and
  derivation subroutines ([ConnollyBarnesGrubbs2026], Sections 5.1.1, 5.1.2, and 5.2).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.generateExpandedKeyPairG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.generateExpandedKeyPairK`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.expandedKeyDistG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.expandedKeyDistK`: independent expanded-key samplers
  and shared-seed-induced expanded-key distributions.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.DeriveKeyPairDistEq`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.RandomScalarDistEq`: exact distribution-equivalence
  hypotheses ([ConnollyBarnesGrubbs2026], PR `#130` Section 4.1).

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.decapsToEncapsG_of_deriveKeyPairG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.decapsToEncapsK_of_deriveKeyPairK`: `DecapsToEncaps`
  recovers the encapsulation key from any derived shared-seed key pair.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.closeTo_expandedKeyDistG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.closeTo_expandedKeyDistK`: statistical-distance
  (`CloseTo`) three-term hybrid bounds transferring seed-expansion and component derivation
  closeness (e.g., rejection sampling) to expanded hybrid key material.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.advantage_sharedSeed_vs_independent_G_le`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.advantage_sharedSeed_vs_independent_K_le`:
  concrete three-term distinguishing-advantage hybrid bounds reducing shared-seed vs. independent
  key generation to `PRG` distinguishing plus one `DeriveKeyPair`/`GenerateKeyPair` (or
  `RandomScalar`/`sampleScalar`) distinguishing term per component.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.eval_expandedKeyDistG_eq_of_exact`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.eval_expandedKeyDistK_eq_of_exact`: exact equality
  of key-material distributions when `expandSeed` and both component derivations are
  distributionally exact.

## References

* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 4.1, 4.3, 5.1.1, 5.1.2, 5.2, and PR `#130`
  Sections 4.1, 5.7, and 6.4.1.
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Probability
open scoped ENNReal NNReal

/-! ### Seeded Component KEM Interface -/

/-- A component KEM supporting both fallible randomized `generateKeyPair` and deterministic
fallible `deriveKeyPair`, together with fallible `encaps` and `decaps`
([ConnollyBarnesGrubbs2026], Section 4.1 and PR `#130` Section 5.7). -/
structure ComponentKEM (PK SK CT SS Seed : Type) where
  /-- Fallible randomized key generation `GenerateKeyPair() -> ProbComp (Option (ek, dk))`. -/
  generateKeyPair : ProbComp (Option (PK × SK))
  /-- Deterministic fallible key derivation `DeriveKeyPair(seed) -> Option (ek, dk)`. -/
  deriveKeyPair : Seed → Option (PK × SK)
  /-- Fallible probabilistic encapsulation `Encaps(ek) -> ProbComp (Option (ct, ss))`. -/
  encaps : PK → ProbComp (Option (CT × SS))
  /-- Deterministic fallible decapsulation `Decaps(dk, ct) -> Option ss`. -/
  decaps : SK → CT → Option SS

/-- Lift any `Cslib.Crypto.KEM` into a `ComponentKEM` by supplying its deterministic seed-based
key derivation `derive`. -/
@[expose] def _root_.Cslib.Crypto.KEM.toComponentKEM {PK SK CT SS Seed : Type}
    (E : KEM PK SK CT SS) (derive : Seed → Option (PK × SK)) : ComponentKEM PK SK CT SS Seed where
  generateKeyPair := some <$> E.keyGen
  deriveKeyPair := derive
  encaps pk := some <$> E.encaps pk
  decaps := E.decaps

/-- Exact distribution-equivalence condition for a component KEM ([ConnollyBarnesGrubbs2026],
PR `#130` Section 4.1): `DeriveKeyPair` applied to `sampleSeed` has the exact same law as
`GenerateKeyPair()`. -/
@[expose] def DeriveKeyPairDistEq {PK SK CT SS Seed : Type} (E : ComponentKEM PK SK CT SS Seed)
    (sampleSeed : ProbComp Seed) : Prop :=
  ProbComp.eval (E.deriveKeyPair <$> sampleSeed) = ProbComp.eval E.generateKeyPair

namespace ComponentKEM

variable {PK SK CT SS Seed : Type}

/-- Exact correctness of a `ComponentKEM`: every key pair produced either by `generateKeyPair` or
by `deriveKeyPair` encapsulates without error and decapsulates back to the exact encapsulated key.
-/
structure Correct (E : ComponentKEM PK SK CT SS Seed) : Prop where
  /-- Correctness for independently generated key pairs. -/
  generate_correct :
    ∀ keys, some keys ∈ (ProbComp.eval E.generateKeyPair).support →
      ∀ out ∈ (ProbComp.eval (E.encaps keys.1)).support,
        ∃ ct ss, out = some (ct, ss) ∧ E.decaps keys.2 ct = some ss
  /-- Correctness for deterministically derived key pairs. -/
  derive_correct :
    ∀ seed keys, E.deriveKeyPair seed = some keys →
      ∀ out ∈ (ProbComp.eval (E.encaps keys.1)).support,
        ∃ ct ss, out = some (ct, ss) ∧ E.decaps keys.2 ct = some ss

/-- Construct `ComponentKEM.Correct` when `generateKeyPair` is backed by a `Cslib.Crypto.KEM`
satisfying `KEM.Correct` and `deriveKeyPair` only emits keys whose encapsulations also decapsulate
correctly. -/
theorem Correct.of_kem {E : KEM PK SK CT SS} {derive : Seed → Option (PK × SK)}
    (hCorr : E.Correct)
    (hDerive : ∀ seed keys, derive seed = some keys →
      ∀ ck ∈ (ProbComp.eval (E.encaps keys.1)).support, E.decaps keys.2 ck.1 = some ck.2) :
    (E.toComponentKEM derive).Correct where
  generate_correct keys hkeys out hout := by
    supp_cases hkeys [KEM.toComponentKEM] with ⟨keys', hkeys', hEq⟩
    cases hEq
    supp_cases hout [KEM.toComponentKEM] with ⟨ck, hck, rfl⟩
    exact ⟨ck.1, ck.2, rfl, hCorr keys hkeys' ck hck⟩
  derive_correct seed keys hseed out hout := by
    supp_cases hout [KEM.toComponentKEM] with ⟨ck, hck, rfl⟩
    exact ⟨ck.1, ck.2, rfl, hDerive seed keys hseed ck hck⟩

/-- Construct `ComponentKEM.Correct` when `generateKeyPair` has the exact same law as
`deriveKeyPair <$> sampleSeed` (`DeriveKeyPairDistEq`) and `deriveKeyPair` satisfies
`derive_correct` (covering both infallible seed derivation like ML-KEM and fallible
rejection-sampling shared-seed key generation). -/
theorem Correct.of_derive_eq {E : ComponentKEM PK SK CT SS Seed}
    {sampleSeed : ProbComp Seed}
    (hGen : DeriveKeyPairDistEq E sampleSeed)
    (hDerive : ∀ seed keys, E.deriveKeyPair seed = some keys →
      ∀ out ∈ (ProbComp.eval (E.encaps keys.1)).support,
        ∃ ct ss, out = some (ct, ss) ∧ E.decaps keys.2 ct = some ss) :
    E.Correct where
  generate_correct keys hkeys out hout := by
    rw [← hGen] at hkeys
    simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hkeys
    obtain ⟨seed, _, hseed⟩ := hkeys
    exact hDerive seed keys hseed out hout
  derive_correct := hDerive

/-- Fixed byte-length parameters of a byte-serialized component KEM ([ConnollyBarnesGrubbs2026],
Section 4.1). -/
structure ByteSizes where
  /-- Key seed length in bytes (`Nseed`). -/
  nSeed : ℕ
  /-- Encapsulation key length in bytes (`Nek`). -/
  nEK : ℕ
  /-- Decapsulation key length in bytes (`Ndk`). -/
  nDK : ℕ
  /-- Ciphertext length in bytes (`Nct`). -/
  nCT : ℕ
  /-- Shared secret length in bytes (`Nss`). -/
  nSS : ℕ
  deriving DecidableEq, Repr

/-- Fixed-width byte-length contract for a byte-serialized `ComponentKEM`
([ConnollyBarnesGrubbs2026], Sections 4.1 and 6.5.2). -/
structure ByteWellFormed
    (E : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (sizes : ByteSizes) : Prop where
  /-- Every generated key pair has lengths `(nEK, nDK)`. -/
  generate_lengths : ∀ keys, some keys ∈ (ProbComp.eval E.generateKeyPair).support →
    keys.1.length = sizes.nEK ∧ keys.2.length = sizes.nDK
  /-- `deriveKeyPair` accepts only `nSeed`-byte seeds and produces `(nEK, nDK)`-byte keys. -/
  derive_lengths : ∀ seed keys, E.deriveKeyPair seed = some keys →
    seed.length = sizes.nSeed ∧ keys.1.length = sizes.nEK ∧ keys.2.length = sizes.nDK
  /-- Every accepted encapsulation output has lengths `(nCT, nSS)`. -/
  encaps_lengths : ∀ ek ct ss, some (ct, ss) ∈ (ProbComp.eval (E.encaps ek)).support →
    ek.length = sizes.nEK ∧ ct.length = sizes.nCT ∧ ss.length = sizes.nSS
  /-- Every accepted decapsulation output has length `nSS` and came from an `nCT`-byte ciphertext.
  -/
  decaps_lengths : ∀ dk ct ss, E.decaps dk ct = some ss →
    ct.length = sizes.nCT ∧ ss.length = sizes.nSS

end ComponentKEM

/-! ### Shared-Seed vs. Expanded Key Formats -/

/-- A hybrid key pair in the default shared-seed format ([ConnollyBarnesGrubbs2026], Section 5.2),
storing the hybrid encapsulation key `ek` alongside the compact seed `dk`. -/
@[ext] structure SharedSeedKeyPair (PK Seed : Type) where
  /-- Hybrid encapsulation key `ek_H`. -/
  ek : PK
  /-- Shared seed used as the hybrid decapsulation key `dk_H = seed`. -/
  dk : Seed
  deriving DecidableEq, Repr

/-- Extract the hybrid public key from an expanded `HybridSecretKey`. -/
@[expose] def HybridSecretKey.publicKey {SK₁ SK₂ PK₁ PK₂ : Type}
    (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂) : HybridPublicKey PK₁ PK₂ :=
  ⟨sk.pkPQ, sk.pkTrad⟩

/-- `expandDecapsKeyG` ([ConnollyBarnesGrubbs2026], Section 5.1.1 and PR `#130` Section 5.7):
expand a hybrid seed via `expandSeed` into `(seed_PQ, seed_T)`, derive `(ek_PQ, dk_PQ)` and
`(ek_T, dk_T)` via `groupT.deriveKeyPair`. Returns `none` if any derivation step fails. -/
@[expose] def expandDecapsKeyG {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ SeedH : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (seed : SeedH) :
    Option (HybridSecretKey SK₁ Scalar PK₁ WireElem) :=
  (expandSeed seed).bind fun seeds =>
    (kemPQ.deriveKeyPair seeds.1).bind fun pq =>
      (groupT.deriveKeyPair seeds.2).map fun grp =>
        ⟨pq.2, grp.dk, pq.1, grp.ek⟩

/-- Exact characterization of `expandDecapsKeyG kemPQ groupT expandSeed seed = some sk`. -/
theorem expandDecapsKeyG_eq_some_iff
    {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ SeedH : Type}
    {kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁}
    {groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂}
    {expandSeed : SeedH → Option (Seed₁ × Seed₂)} {seed : SeedH}
    {sk : HybridSecretKey SK₁ Scalar PK₁ WireElem} :
    expandDecapsKeyG kemPQ groupT expandSeed seed = some sk ↔
      ∃ s₁ s₂ ekPQ dkPQ dkT,
        expandSeed seed = some (s₁, s₂) ∧
        kemPQ.deriveKeyPair s₁ = some (ekPQ, dkPQ) ∧
        groupT.randomScalar s₂ = some dkT ∧
        sk = ⟨dkPQ, dkT, ekPQ, groupT.publicKey dkT⟩ := by
  simp only [expandDecapsKeyG, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨s₁, s₂⟩, hs, ⟨ekPQ, dkPQ⟩, hpq, grp, hgrp, rfl⟩
    obtain ⟨hdkT, hekT⟩ := groupT.deriveKeyPair_eq_some_iff.mp hgrp
    exact ⟨s₁, s₂, ekPQ, dkPQ, grp.dk, hs, hpq, hdkT, by rw [hekT]⟩
  · rintro ⟨s₁, s₂, ekPQ, dkPQ, dkT, hs, hpq, hdkT, rfl⟩
    exact ⟨(s₁, s₂), hs, (ekPQ, dkPQ), hpq, ⟨groupT.publicKey dkT, dkT⟩,
      groupT.deriveKeyPair_eq_some_iff.mpr ⟨hdkT, rfl⟩, rfl⟩

/-- `expandDecapsKeyK` ([ConnollyBarnesGrubbs2026], Section 5.1.2 and PR `#130` Section 5.7):
expand a hybrid seed via `expandSeed` into `(seed_PQ, seed_T)` and derive both component key pairs.
Returns `none` if any derivation step fails. -/
@[expose] def expandDecapsKeyK {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ SeedH : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (seed : SeedH) :
    Option (HybridSecretKey SK₁ SK₂ PK₁ PK₂) :=
  (expandSeed seed).bind fun seeds =>
    (kemPQ.deriveKeyPair seeds.1).bind fun pq =>
      (kemTrad.deriveKeyPair seeds.2).map fun trad =>
        ⟨pq.2, trad.2, pq.1, trad.1⟩

/-- Exact characterization of `expandDecapsKeyK kemPQ kemTrad expandSeed seed = some sk`. -/
theorem expandDecapsKeyK_eq_some_iff
    {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ SeedH : Type}
    {kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁}
    {kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂}
    {expandSeed : SeedH → Option (Seed₁ × Seed₂)} {seed : SeedH}
    {sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂} :
    expandDecapsKeyK kemPQ kemTrad expandSeed seed = some sk ↔
      ∃ s₁ s₂ ekPQ dkPQ ekT dkT,
        expandSeed seed = some (s₁, s₂) ∧
        kemPQ.deriveKeyPair s₁ = some (ekPQ, dkPQ) ∧
        kemTrad.deriveKeyPair s₂ = some (ekT, dkT) ∧
        sk = ⟨dkPQ, dkT, ekPQ, ekT⟩ := by
  simp only [expandDecapsKeyK, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨s₁, s₂⟩, hs, ⟨ekPQ, dkPQ⟩, hpq, ⟨ekT, dkT⟩, htrad, rfl⟩
    exact ⟨s₁, s₂, ekPQ, dkPQ, ekT, dkT, hs, hpq, htrad, rfl⟩
  · rintro ⟨s₁, s₂, ekPQ, dkPQ, ekT, dkT, hs, hpq, htrad, rfl⟩
    exact ⟨(s₁, s₂), hs, (ekPQ, dkPQ), hpq, (ekT, dkT), htrad, rfl⟩

/-- Nominal-group `DeriveKeyPair(seed)` ([ConnollyBarnesGrubbs2026], Sections 5.3 and 5.5):
returns `⟨⟨ek_PQ, ek_T⟩, seed⟩` when `expandDecapsKeyG` succeeds, and `none` otherwise. -/
@[expose] def deriveKeyPairG {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ SeedH : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (seed : SeedH) :
    Option (SharedSeedKeyPair (HybridPublicKey PK₁ WireElem) SeedH) :=
  (expandDecapsKeyG kemPQ groupT expandSeed seed).map fun sk => ⟨sk.publicKey, seed⟩

/-- Traditional-KEM `DeriveKeyPair(seed)` ([ConnollyBarnesGrubbs2026], Sections 5.4 and 5.6):
returns `⟨⟨ek_PQ, ek_T⟩, seed⟩` when `expandDecapsKeyK` succeeds, and `none` otherwise. -/
@[expose] def deriveKeyPairK {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ SeedH : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (seed : SeedH) :
    Option (SharedSeedKeyPair (HybridPublicKey PK₁ PK₂) SeedH) :=
  (expandDecapsKeyK kemPQ kemTrad expandSeed seed).map fun sk => ⟨sk.publicKey, seed⟩

/-- `DecapsToEncaps(dk)` for nominal-group frameworks ([ConnollyBarnesGrubbs2026], Section 5.2). -/
@[expose] def decapsToEncapsG {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ SeedH : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (dk : SeedH) :
    Option (HybridPublicKey PK₁ WireElem) :=
  (deriveKeyPairG kemPQ groupT expandSeed dk).map SharedSeedKeyPair.ek

/-- `DecapsToEncaps(dk)` for traditional-KEM frameworks ([ConnollyBarnesGrubbs2026], Section 5.2).
-/
@[expose] def decapsToEncapsK {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ SeedH : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (dk : SeedH) :
    Option (HybridPublicKey PK₁ PK₂) :=
  (deriveKeyPairK kemPQ kemTrad expandSeed dk).map SharedSeedKeyPair.ek

/-- `decapsToEncapsG` recovers the encapsulation key from any derived key pair. -/
theorem decapsToEncapsG_of_deriveKeyPairG
    {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ SeedH : Type}
    {kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁}
    {groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂}
    {expandSeed : SeedH → Option (Seed₁ × Seed₂)} {seed : SeedH}
    {kp : SharedSeedKeyPair (HybridPublicKey PK₁ WireElem) SeedH}
    (h : deriveKeyPairG kemPQ groupT expandSeed seed = some kp) :
    decapsToEncapsG kemPQ groupT expandSeed kp.dk = some kp.ek := by
  simp only [deriveKeyPairG, Option.map_eq_some_iff] at h
  obtain ⟨sk, hsk, rfl⟩ := h
  simp only [decapsToEncapsG, deriveKeyPairG, hsk, Option.map_some]

/-- `decapsToEncapsK` recovers the encapsulation key from any derived key pair. -/
theorem decapsToEncapsK_of_deriveKeyPairK
    {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ SeedH : Type}
    {kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁}
    {kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂}
    {expandSeed : SeedH → Option (Seed₁ × Seed₂)} {seed : SeedH}
    {kp : SharedSeedKeyPair (HybridPublicKey PK₁ PK₂) SeedH}
    (h : deriveKeyPairK kemPQ kemTrad expandSeed seed = some kp) :
    decapsToEncapsK kemPQ kemTrad expandSeed kp.dk = some kp.ek := by
  simp only [deriveKeyPairK, Option.map_eq_some_iff] at h
  obtain ⟨sk, hsk, rfl⟩ := h
  simp only [decapsToEncapsK, deriveKeyPairK, hsk, Option.map_some]

/-- Independent key generation in the expanded key format for nominal-group frameworks (`UG`/`CG`,
[ConnollyBarnesGrubbs2026], Section 5.2), delegating traditional key generation to
`groupT.generateKeyPair`. -/
@[expose] def generateExpandedKeyPairG {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂) :
    ProbComp (Option (HybridPublicKey PK₁ WireElem × HybridSecretKey SK₁ Scalar PK₁ WireElem)) := do
  let pq? ← kemPQ.generateKeyPair
  let grp ← groupT.generateKeyPair
  return pq?.map fun pq => (⟨pq.1, grp.ek⟩, ⟨pq.2, grp.dk, pq.1, grp.ek⟩)

/-- Independent key generation in the expanded key format for traditional-KEM frameworks (`UK`/`CK`,
[ConnollyBarnesGrubbs2026], Section 5.2). -/
@[expose] def generateExpandedKeyPairK {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂) :
    ProbComp (Option (HybridPublicKey PK₁ PK₂ × HybridSecretKey SK₁ SK₂ PK₁ PK₂)) := do
  let pq? ← kemPQ.generateKeyPair
  let trad? ← kemTrad.generateKeyPair
  return pq?.bind fun pq => trad?.map fun trad => (⟨pq.1, trad.1⟩, ⟨pq.2, trad.2, pq.1, trad.1⟩)

/-- Expanded component key material induced by shared-seed `GenerateKeyPair()` for nominal-group
frameworks (`UG`/`CG`). -/
@[expose] def expandedKeyDistG {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ SeedH : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (sampleSeed : ProbComp SeedH) :
    ProbComp (Option (HybridSecretKey SK₁ Scalar PK₁ WireElem)) :=
  expandDecapsKeyG kemPQ groupT expandSeed <$> sampleSeed

/-- Expanded component key material induced by shared-seed `GenerateKeyPair()` for traditional-KEM
frameworks (`UK`/`CK`). -/
@[expose] def expandedKeyDistK {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ SeedH : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (sampleSeed : ProbComp SeedH) :
    ProbComp (Option (HybridSecretKey SK₁ SK₂ PK₁ PK₂)) :=
  expandDecapsKeyK kemPQ kemTrad expandSeed <$> sampleSeed

/-- Byte-level PRG seed splitter `fun seed => splitBytes nSeedPQ nSeedTrad (prg seed)` matching
[ConnollyBarnesGrubbs2026], Sections 4.3, 5.1.1, and 5.1.2. -/
@[expose] def prgExpandSeedBytes (nSeedPQ nSeedTrad : ℕ) (prg : List Byte → List Byte)
    (seed : List Byte) : Option (List Byte × List Byte) :=
  splitBytes nSeedPQ nSeedTrad (prg seed)

/-- `prgExpandSeedBytes` always succeeds when `prg` outputs `nSeedPQ + nSeedTrad` bytes. -/
theorem prgExpandSeedBytes_isSome_of_length {nSeedPQ nSeedTrad : ℕ} {prg : List Byte → List Byte}
    {seed : List Byte} (h : (prg seed).length = nSeedPQ + nSeedTrad) :
    (prgExpandSeedBytes nSeedPQ nSeedTrad prg seed).isSome := by
  simp only [prgExpandSeedBytes, splitBytes, h, ↓reduceIte, Option.isSome_some]

/-! ### `DeriveKeyPair` / `GenerateKeyPair` Distribution Equivalence & Two-Step Hybrid -/

/-- Exact distribution-equivalence condition for a nominal group's `RandomScalar`
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.4.1): `RandomScalar` applied to `sampleSeed` has
the exact same law as `some <$> sampleScalar`. -/
@[expose] def RandomScalarDistEq {Elem Scalar WireElem Seed SS : Type}
    (G : NominalGroup Elem Scalar WireElem Seed SS) (sampleSeed : ProbComp Seed) : Prop :=
  ProbComp.eval (G.randomScalar <$> sampleSeed) = ProbComp.eval (some <$> G.sampleScalar)

private theorem advantage_pairedOption_le {SeedH Seed₁ Seed₂ A B R : Type}
    (expandSeed : SeedH → Option (Seed₁ × Seed₂))
    (f₁ : Seed₁ → Option A) (f₂ : Seed₂ → Option B)
    (gen₁ : ProbComp (Option A)) (gen₂ : ProbComp (Option B)) (combine : A → B → R)
    (sampleSeedH : ProbComp SeedH) (sampleSeed₁ : ProbComp Seed₁) (sampleSeed₂ : ProbComp Seed₂)
    (D : Option R → Experiment) :
    distAdvantage
        ((fun seed => (expandSeed seed).bind fun s =>
          (f₁ s.1).bind fun a => (f₂ s.2).map fun b => combine a b) <$> sampleSeedH)
        (do
          let a? ← gen₁
          let b? ← gen₂
          return a?.bind fun a => b?.map fun b => combine a b) D ≤
      distAdvantage
          (expandSeed <$> sampleSeedH)
          (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return some (s₁, s₂))
          (fun seeds? => D (seeds?.bind fun s =>
            (f₁ s.1).bind fun a => (f₂ s.2).map fun b => combine a b)) +
      distAdvantage
          (f₁ <$> sampleSeed₁)
          gen₁
          (fun a? => do
            let s₂ ← sampleSeed₂
            D (a?.bind fun a => (f₂ s₂).map fun b => combine a b)) +
      distAdvantage
          (f₂ <$> sampleSeed₂)
          gen₂
          (fun b? => do
            let a? ← gen₁
            D (a?.bind fun a => b?.map fun b => combine a b)) := by
  let h1 : ProbComp Bool := do
    let s₁ ← sampleSeed₁
    let s₂ ← sampleSeed₂
    D ((f₁ s₁).bind fun a => (f₂ s₂).map fun b => combine a b)
  let h2 : ProbComp Bool := do
    let a? ← gen₁
    let s₂ ← sampleSeed₂
    D (a?.bind fun a => (f₂ s₂).map fun b => combine a b)
  have e0 : ProbComp.eval (((fun seed => (expandSeed seed).bind fun s =>
      (f₁ s.1).bind fun a => (f₂ s.2).map fun b => combine a b) <$> sampleSeedH) >>= D) =
      ProbComp.eval ((expandSeed <$> sampleSeedH) >>= fun seeds? =>
        D (seeds?.bind fun s => (f₁ s.1).bind fun a => (f₂ s.2).map fun b => combine a b)) := by
    simp only [bind_map_left]
  have e1a : ProbComp.eval ((do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return some (s₁, s₂))
      >>= fun seeds? =>
        D (seeds?.bind fun s => (f₁ s.1).bind fun a => (f₂ s.2).map fun b => combine a b)) =
      ProbComp.eval h1 := by
    simp only [h1, bind_assoc, pure_bind, Option.bind_some]
  have e1b : ProbComp.eval ((f₁ <$> sampleSeed₁) >>= fun a? => do
      let s₂ ← sampleSeed₂
      D (a?.bind fun a => (f₂ s₂).map fun b => combine a b)) = ProbComp.eval h1 := by
    simp only [h1, bind_map_left]
  have e2a : ProbComp.eval (gen₁ >>= fun a? => do
      let s₂ ← sampleSeed₂
      D (a?.bind fun a => (f₂ s₂).map fun b => combine a b)) = ProbComp.eval h2 := rfl
  have e2b : ProbComp.eval ((f₂ <$> sampleSeed₂) >>= fun b? => do
      let a? ← gen₁
      D (a?.bind fun a => b?.map fun b => combine a b)) = ProbComp.eval h2 := by
    simp only [h2, bind_map_left, ProbComp.eval_bind]
    pmf_swap
  have e3 : ProbComp.eval ((do
      let a? ← gen₁
      let b? ← gen₂
      return a?.bind fun a => b?.map fun b => combine a b) >>= D) =
      ProbComp.eval (gen₂ >>= fun b? => do
        let a? ← gen₁
        D (a?.bind fun a => b?.map fun b => combine a b)) := by
    simp only [bind_assoc, pure_bind, ProbComp.eval_bind]
    pmf_swap
  simp only [distAdvantage, Experiment.advantage, e0, e1a, e1b, e2a, e2b, e3]
  game_trans [ProbComp.eval h1, ProbComp.eval h2] using [le_rfl, le_rfl, le_rfl]

private theorem eval_pairedOption_eq {SeedH Seed₁ Seed₂ A B R : Type}
    (expandSeed : SeedH → Option (Seed₁ × Seed₂))
    (f₁ : Seed₁ → Option A) (f₂ : Seed₂ → Option B)
    (gen₁ : ProbComp (Option A)) (gen₂ : ProbComp (Option B)) (combine : A → B → R)
    (sampleSeedH : ProbComp SeedH) (sampleSeed₁ : ProbComp Seed₁) (sampleSeed₂ : ProbComp Seed₂)
    (hPRG : ProbComp.eval (expandSeed <$> sampleSeedH) =
      ProbComp.eval (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return some (s₁, s₂)))
    (h₁ : ProbComp.eval (f₁ <$> sampleSeed₁) = ProbComp.eval gen₁)
    (h₂ : ProbComp.eval (f₂ <$> sampleSeed₂) = ProbComp.eval gen₂) :
    ProbComp.eval ((fun seed => (expandSeed seed).bind fun s =>
        (f₁ s.1).bind fun a => (f₂ s.2).map fun b => combine a b) <$> sampleSeedH) =
      ProbComp.eval (do
        let a? ← gen₁
        let b? ← gen₂
        return a?.bind fun a => b?.map fun b => combine a b) := by
  let optComb : Option A → Option B → Option R :=
    fun a? b? => a?.bind fun a => b?.map fun b => combine a b
  have step1 : ProbComp.eval ((fun seed => (expandSeed seed).bind fun s =>
        (f₁ s.1).bind fun a => (f₂ s.2).map fun b => combine a b) <$> sampleSeedH) =
      (ProbComp.eval (expandSeed <$> sampleSeedH)).bind fun seeds? =>
        PMF.pure (seeds?.bind fun s => optComb (f₁ s.1) (f₂ s.2)) := by
    simp only [optComb, ProbComp.eval_map, PMF.map, PMF.bind_bind, Function.comp_apply,
      PMF.pure_bind]
    rfl
  rw [step1, hPRG]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, Option.bind_some]
  have step2 : (ProbComp.eval sampleSeed₁).bind (fun s₁ => (ProbComp.eval sampleSeed₂).bind
      fun s₂ => PMF.pure (optComb (f₁ s₁) (f₂ s₂))) =
      (ProbComp.eval (f₁ <$> sampleSeed₁)).bind fun a? =>
        (ProbComp.eval (f₂ <$> sampleSeed₂)).bind fun b? => PMF.pure (optComb a? b?) := by
    simp only [ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  rw [step2, h₁, h₂]

private theorem closeTo_pairedOption {SeedH Seed₁ Seed₂ A B R : Type}
    (expandSeed : SeedH → Option (Seed₁ × Seed₂))
    (f₁ : Seed₁ → Option A) (f₂ : Seed₂ → Option B)
    (gen₁ : ProbComp (Option A)) (gen₂ : ProbComp (Option B)) (combine : A → B → R)
    (sampleSeedH : ProbComp SeedH) (sampleSeed₁ : ProbComp Seed₁) (sampleSeed₂ : ProbComp Seed₂)
    {εPRG ε₁ ε₂ : ℝ≥0∞}
    (hPRG : CloseTo (ProbComp.eval (expandSeed <$> sampleSeedH))
      (ProbComp.eval (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return some (s₁, s₂))) εPRG)
    (h₁ : CloseTo (ProbComp.eval (f₁ <$> sampleSeed₁)) (ProbComp.eval gen₁) ε₁)
    (h₂ : CloseTo (ProbComp.eval (f₂ <$> sampleSeed₂)) (ProbComp.eval gen₂) ε₂) :
    CloseTo
      (ProbComp.eval ((fun seed => (expandSeed seed).bind fun s =>
        (f₁ s.1).bind fun a => (f₂ s.2).map fun b => combine a b) <$> sampleSeedH))
      (ProbComp.eval (do
        let a? ← gen₁
        let b? ← gen₂
        return a?.bind fun a => b?.map fun b => combine a b))
      (εPRG + ε₁ + ε₂) := by
  let optComb : Option A → Option B → Option R :=
    fun a? b? => a?.bind fun a => b?.map fun b => combine a b
  have step1 : ProbComp.eval ((fun seed => (expandSeed seed).bind fun s =>
        (f₁ s.1).bind fun a => (f₂ s.2).map fun b => combine a b) <$> sampleSeedH) =
      (ProbComp.eval (expandSeed <$> sampleSeedH)).map fun seeds? =>
        seeds?.bind fun s => optComb (f₁ s.1) (f₂ s.2) := by
    simp only [optComb, ProbComp.eval_map, PMF.map_comp]
    rfl
  have step2 :
      (ProbComp.eval (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return some (s₁, s₂))).map
          (fun seeds? => seeds?.bind fun s => optComb (f₁ s.1) (f₂ s.2)) =
        (ProbComp.eval (f₁ <$> sampleSeed₁)).bind fun a? =>
          (ProbComp.eval (f₂ <$> sampleSeed₂)).map fun b? => optComb a? b? := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.map, PMF.bind_bind,
      Function.comp_apply, PMF.pure_bind, Option.bind_some]
  have step3 :
      ProbComp.eval (do
        let a? ← gen₁
        let b? ← gen₂
        return a?.bind fun a => b?.map fun b => combine a b) =
      (ProbComp.eval gen₁).bind fun a? => (ProbComp.eval gen₂).map fun b? => optComb a? b? := by
    simp only [optComb, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map]
    rfl
  rw [step1, step3]
  have hA := hPRG.map (fun seeds? => seeds?.bind fun s => optComb (f₁ s.1) (f₂ s.2))
  rw [step2] at hA
  have hB : CloseTo
      ((ProbComp.eval (f₁ <$> sampleSeed₁)).bind fun a? =>
        (ProbComp.eval (f₂ <$> sampleSeed₂)).map fun b? => optComb a? b?)
      ((ProbComp.eval gen₁).bind fun a? =>
        (ProbComp.eval gen₂).map fun b? => optComb a? b?) (ε₁ + ε₂) :=
    h₁.bind fun a? _ => h₂.map (optComb a?)
  simpa only [add_assoc] using hA.trans hB

section SharedSeedHybridG

variable {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ SeedH : Type}
variable (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
variable (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)

private theorem option_map_deriveKeyPair_eq_randomScalar (pq : PK₁ × SK₁) (s₂ : Seed₂) :
    (groupT.deriveKeyPair s₂).map
        (fun grp => (⟨pq.2, grp.dk, pq.1, grp.ek⟩ : HybridSecretKey SK₁ Scalar PK₁ WireElem)) =
      (groupT.randomScalar s₂).map
        (fun dkT => ⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩) := by
  simp only [NominalGroup.deriveKeyPair]
  cases groupT.randomScalar s₂ <;> rfl

private theorem eval_map_snd_generateExpandedKeyPairG :
    ProbComp.eval ((fun p? => p?.map Prod.snd) <$> generateExpandedKeyPairG kemPQ groupT) =
      ProbComp.eval (do
        let pq? ← kemPQ.generateKeyPair
        let dkT? ← some <$> groupT.sampleScalar
        return pq?.bind fun pq => dkT?.map fun dkT =>
          (⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩ :
            HybridSecretKey SK₁ Scalar PK₁ WireElem)) := by
  simp only [generateExpandedKeyPairG, NominalGroup.generateKeyPair, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind, Function.comp_apply,
    PMF.pure_bind, Option.map_map, Option.map_some]
  congr 1
  funext pq?
  congr 1
  funext dkT
  cases pq? <;> rfl

private theorem expandDecapsKeyG_eq_randomScalar
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) :
    expandDecapsKeyG kemPQ groupT expandSeed = fun seed =>
      (expandSeed seed).bind fun s => (kemPQ.deriveKeyPair s.1).bind fun pq =>
        (groupT.randomScalar s.2).map fun dkT => ⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩ := by
  funext seed
  simp only [expandDecapsKeyG, option_map_deriveKeyPair_eq_randomScalar]

/-- **Statistical-distance shared-seed hybrid bound (`UG`/`CG`)** ([ConnollyBarnesGrubbs2026],
PR `#130` Section 6.4.1): `CloseTo` bounds on seed expansion, `KEM_PQ.DeriveKeyPair`, and
`Group_T.RandomScalar` (such as rejection-sampling error for P-256 / P-384) add to bound the
statistical distance between shared-seed and independent expanded key material. -/
theorem closeTo_expandedKeyDistG
    (expandSeed : SeedH → Option (Seed₁ × Seed₂))
    (sampleSeedH : ProbComp SeedH) (sampleSeed₁ : ProbComp Seed₁) (sampleSeed₂ : ProbComp Seed₂)
    {εPRG εPQ εGrp : ℝ≥0}
    (hPRG : CloseTo (ProbComp.eval (expandSeed <$> sampleSeedH))
      (ProbComp.eval (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return some (s₁, s₂))) εPRG)
    (hPQ : CloseTo (ProbComp.eval (kemPQ.deriveKeyPair <$> sampleSeed₁))
      (ProbComp.eval kemPQ.generateKeyPair) εPQ)
    (hGrp : CloseTo (ProbComp.eval (groupT.randomScalar <$> sampleSeed₂))
      (ProbComp.eval (some <$> groupT.sampleScalar)) εGrp) :
    CloseTo
      (ProbComp.eval (expandedKeyDistG kemPQ groupT expandSeed sampleSeedH))
      (ProbComp.eval ((fun p? => p?.map Prod.snd) <$> generateExpandedKeyPairG kemPQ groupT))
      (εPRG + εPQ + εGrp : ℝ≥0) := by
  rw [expandedKeyDistG, expandDecapsKeyG_eq_randomScalar, eval_map_snd_generateExpandedKeyPairG,
    ENNReal.coe_add, ENNReal.coe_add]
  exact closeTo_pairedOption expandSeed kemPQ.deriveKeyPair groupT.randomScalar
    kemPQ.generateKeyPair (some <$> groupT.sampleScalar)
    (fun pq dkT => (⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩ :
      HybridSecretKey SK₁ Scalar PK₁ WireElem))
    sampleSeedH sampleSeed₁ sampleSeed₂ hPRG hPQ hGrp

/-- **Two-step shared-seed hybrid bound (`UG`/`CG`)** ([ConnollyBarnesGrubbs2026], PR `#130`
Section 6.4.1): any distinguisher `D` between shared-seed-expanded keys and independently
generated expanded keys has advantage at most the sum of:
1. the `PRG` seed-expansion distinguishing advantage,
2. the `KEM_PQ` `DeriveKeyPair` vs. `GenerateKeyPair` advantage, and
3. the `Group_T` `RandomScalar` vs. `sampleScalar` advantage. -/
theorem advantage_sharedSeed_vs_independent_G_le
    (expandSeed : SeedH → Option (Seed₁ × Seed₂))
    (sampleSeedH : ProbComp SeedH) (sampleSeed₁ : ProbComp Seed₁) (sampleSeed₂ : ProbComp Seed₂)
    (D : Option (HybridSecretKey SK₁ Scalar PK₁ WireElem) → Experiment) :
    distAdvantage
        (expandedKeyDistG kemPQ groupT expandSeed sampleSeedH)
        ((fun p? => p?.map Prod.snd) <$> generateExpandedKeyPairG kemPQ groupT) D ≤
      distAdvantage
          (expandSeed <$> sampleSeedH)
          (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return some (s₁, s₂))
          (fun seeds? => D (seeds?.bind fun seeds =>
            (kemPQ.deriveKeyPair seeds.1).bind fun pq =>
              (groupT.deriveKeyPair seeds.2).map fun grp => ⟨pq.2, grp.dk, pq.1, grp.ek⟩)) +
      distAdvantage
          (kemPQ.deriveKeyPair <$> sampleSeed₁)
          kemPQ.generateKeyPair
          (fun pq? => do
            let seed₂ ← sampleSeed₂
            D (pq?.bind fun pq =>
              (groupT.deriveKeyPair seed₂).map fun grp => ⟨pq.2, grp.dk, pq.1, grp.ek⟩)) +
      distAdvantage
          (groupT.randomScalar <$> sampleSeed₂)
          (some <$> groupT.sampleScalar)
          (fun dkT? => do
            let pq? ← kemPQ.generateKeyPair
            D (pq?.bind fun pq =>
              dkT?.map fun dkT => ⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩)) := by
  have hprg : (fun seeds? : Option (Seed₁ × Seed₂) => D (seeds?.bind fun seeds =>
      (kemPQ.deriveKeyPair seeds.1).bind fun pq =>
        (groupT.deriveKeyPair seeds.2).map fun grp => ⟨pq.2, grp.dk, pq.1, grp.ek⟩)) =
      fun seeds? => D (seeds?.bind fun s => (kemPQ.deriveKeyPair s.1).bind fun pq =>
        (groupT.randomScalar s.2).map fun dkT => ⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩) := by
    funext seeds?
    simp only [option_map_deriveKeyPair_eq_randomScalar]
  have hpq : (fun pq? : Option (PK₁ × SK₁) => do
      let seed₂ ← sampleSeed₂
      D (pq?.bind fun pq =>
        (groupT.deriveKeyPair seed₂).map fun grp => ⟨pq.2, grp.dk, pq.1, grp.ek⟩)) =
      (fun pq? => do
        let s₂ ← sampleSeed₂
        D (pq?.bind fun pq =>
          (groupT.randomScalar s₂).map fun dkT => ⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩)) := by
    funext pq?
    simp only [option_map_deriveKeyPair_eq_randomScalar]
  have hgen :
      ProbComp.eval
        (((fun p? => p?.map Prod.snd) <$> generateExpandedKeyPairG kemPQ groupT) >>= D) =
      ProbComp.eval ((do
        let pq? ← kemPQ.generateKeyPair
        let dkT? ← some <$> groupT.sampleScalar
        return pq?.bind fun pq => dkT?.map fun dkT =>
          (⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩ :
            HybridSecretKey SK₁ Scalar PK₁ WireElem)) >>= D) := by
    simp only [ProbComp.eval_bind, eval_map_snd_generateExpandedKeyPairG]
  change Game.advantage _ _ ≤ _
  rw [expandedKeyDistG, expandDecapsKeyG_eq_randomScalar, hprg, hpq, hgen]
  exact advantage_pairedOption_le expandSeed kemPQ.deriveKeyPair groupT.randomScalar
    kemPQ.generateKeyPair (some <$> groupT.sampleScalar)
    (fun pq dkT => (⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩ :
      HybridSecretKey SK₁ Scalar PK₁ WireElem))
    sampleSeedH sampleSeed₁ sampleSeed₂ D

/-- When `expandSeed` distributes identically to independent seeds and both components satisfy
exact `DeriveKeyPairDistEq` / `RandomScalarDistEq`, shared-seed key generation produces the exact
same expanded key-material distribution as independent key generation (`UG`/`CG`). -/
theorem eval_expandedKeyDistG_eq_of_exact
    (expandSeed : SeedH → Option (Seed₁ × Seed₂))
    (sampleSeedH : ProbComp SeedH) (sampleSeed₁ : ProbComp Seed₁) (sampleSeed₂ : ProbComp Seed₂)
    (hPRG : ProbComp.eval (expandSeed <$> sampleSeedH) =
      ProbComp.eval (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return some (s₁, s₂)))
    (hPQ : DeriveKeyPairDistEq kemPQ sampleSeed₁)
    (hGrp : RandomScalarDistEq groupT sampleSeed₂) :
    ProbComp.eval (expandedKeyDistG kemPQ groupT expandSeed sampleSeedH) =
      ProbComp.eval ((fun p? => p?.map Prod.snd) <$> generateExpandedKeyPairG kemPQ groupT) := by
  rw [expandedKeyDistG, expandDecapsKeyG_eq_randomScalar, eval_map_snd_generateExpandedKeyPairG]
  exact eval_pairedOption_eq expandSeed kemPQ.deriveKeyPair groupT.randomScalar
    kemPQ.generateKeyPair (some <$> groupT.sampleScalar)
    (fun pq dkT => (⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩ :
      HybridSecretKey SK₁ Scalar PK₁ WireElem))
    sampleSeedH sampleSeed₁ sampleSeed₂ hPRG hPQ hGrp

end SharedSeedHybridG

section SharedSeedHybridK

variable {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ SeedH : Type}
variable (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
variable (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)

private theorem eval_map_snd_generateExpandedKeyPairK :
    ProbComp.eval ((fun p? => p?.map Prod.snd) <$> generateExpandedKeyPairK kemPQ kemTrad) =
      ProbComp.eval (do
        let pq? ← kemPQ.generateKeyPair
        let trad? ← kemTrad.generateKeyPair
        return pq?.bind fun pq => trad?.map fun trad =>
          (⟨pq.2, trad.2, pq.1, trad.1⟩ :
            HybridSecretKey SK₁ SK₂ PK₁ PK₂)) := by
  simp only [generateExpandedKeyPairK, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
  congr 1
  funext pq?
  congr 1
  funext trad?
  cases pq? <;> cases trad? <;> rfl

/-- **Statistical-distance shared-seed hybrid bound (`UK`/`CK`)** ([ConnollyBarnesGrubbs2026],
PR `#130` Section 6.4.1): `CloseTo` bounds on seed expansion, `KEM_PQ.DeriveKeyPair`, and
`KEM_T.DeriveKeyPair` add to bound the statistical distance between shared-seed and independent
expanded key material. -/
theorem closeTo_expandedKeyDistK
    (expandSeed : SeedH → Option (Seed₁ × Seed₂))
    (sampleSeedH : ProbComp SeedH) (sampleSeed₁ : ProbComp Seed₁) (sampleSeed₂ : ProbComp Seed₂)
    {εPRG εPQ εTrad : ℝ≥0}
    (hPRG : CloseTo (ProbComp.eval (expandSeed <$> sampleSeedH))
      (ProbComp.eval (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return some (s₁, s₂))) εPRG)
    (hPQ : CloseTo (ProbComp.eval (kemPQ.deriveKeyPair <$> sampleSeed₁))
      (ProbComp.eval kemPQ.generateKeyPair) εPQ)
    (hTrad : CloseTo (ProbComp.eval (kemTrad.deriveKeyPair <$> sampleSeed₂))
      (ProbComp.eval kemTrad.generateKeyPair) εTrad) :
    CloseTo
      (ProbComp.eval (expandedKeyDistK kemPQ kemTrad expandSeed sampleSeedH))
      (ProbComp.eval ((fun p? => p?.map Prod.snd) <$> generateExpandedKeyPairK kemPQ kemTrad))
      (εPRG + εPQ + εTrad : ℝ≥0) := by
  rw [eval_map_snd_generateExpandedKeyPairK, ENNReal.coe_add, ENNReal.coe_add]
  exact closeTo_pairedOption expandSeed kemPQ.deriveKeyPair kemTrad.deriveKeyPair
    kemPQ.generateKeyPair kemTrad.generateKeyPair
    (fun pq trad => (⟨pq.2, trad.2, pq.1, trad.1⟩ :
      HybridSecretKey SK₁ SK₂ PK₁ PK₂))
    sampleSeedH sampleSeed₁ sampleSeed₂ hPRG hPQ hTrad

/-- **Two-step shared-seed hybrid bound (`UK`/`CK`)** ([ConnollyBarnesGrubbs2026], PR `#130`
Section 6.4.1): any distinguisher `D` between shared-seed-expanded keys and independently
generated expanded keys has advantage at most the sum of:
1. the `PRG` seed-expansion distinguishing advantage,
2. the `KEM_PQ` `DeriveKeyPair` vs. `GenerateKeyPair` advantage, and
3. the `KEM_T` `DeriveKeyPair` vs. `GenerateKeyPair` advantage. -/
theorem advantage_sharedSeed_vs_independent_K_le
    (expandSeed : SeedH → Option (Seed₁ × Seed₂))
    (sampleSeedH : ProbComp SeedH) (sampleSeed₁ : ProbComp Seed₁) (sampleSeed₂ : ProbComp Seed₂)
    (D : Option (HybridSecretKey SK₁ SK₂ PK₁ PK₂) → Experiment) :
    distAdvantage
        (expandedKeyDistK kemPQ kemTrad expandSeed sampleSeedH)
        ((fun p? => p?.map Prod.snd) <$> generateExpandedKeyPairK kemPQ kemTrad) D ≤
      distAdvantage
          (expandSeed <$> sampleSeedH)
          (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return some (s₁, s₂))
          (fun seeds? => D (seeds?.bind fun seeds =>
            (kemPQ.deriveKeyPair seeds.1).bind fun pq =>
              (kemTrad.deriveKeyPair seeds.2).map fun trad => ⟨pq.2, trad.2, pq.1, trad.1⟩)) +
      distAdvantage
          (kemPQ.deriveKeyPair <$> sampleSeed₁)
          kemPQ.generateKeyPair
          (fun pq? => do
            let seed₂ ← sampleSeed₂
            D (pq?.bind fun pq =>
              (kemTrad.deriveKeyPair seed₂).map fun trad => ⟨pq.2, trad.2, pq.1, trad.1⟩)) +
      distAdvantage
          (kemTrad.deriveKeyPair <$> sampleSeed₂)
          kemTrad.generateKeyPair
          (fun trad? => do
            let pq? ← kemPQ.generateKeyPair
            D (pq?.bind fun pq => trad?.map fun trad => ⟨pq.2, trad.2, pq.1, trad.1⟩)) := by
  have hgen :
      ProbComp.eval
        (((fun p? => p?.map Prod.snd) <$> generateExpandedKeyPairK kemPQ kemTrad) >>= D) =
      ProbComp.eval ((do
        let pq? ← kemPQ.generateKeyPair
        let trad? ← kemTrad.generateKeyPair
        return pq?.bind fun pq => trad?.map fun trad =>
          (⟨pq.2, trad.2, pq.1, trad.1⟩ :
            HybridSecretKey SK₁ SK₂ PK₁ PK₂)) >>= D) := by
    simp only [ProbComp.eval_bind, eval_map_snd_generateExpandedKeyPairK]
  change Game.advantage _ _ ≤ _
  rw [hgen]
  exact advantage_pairedOption_le expandSeed kemPQ.deriveKeyPair kemTrad.deriveKeyPair
    kemPQ.generateKeyPair kemTrad.generateKeyPair
    (fun pq trad => (⟨pq.2, trad.2, pq.1, trad.1⟩ :
      HybridSecretKey SK₁ SK₂ PK₁ PK₂))
    sampleSeedH sampleSeed₁ sampleSeed₂ D

/-- When `expandSeed` distributes identically to independent seeds and both component KEMs satisfy
exact `DeriveKeyPairDistEq`, shared-seed key generation produces the exact same expanded
key-material distribution as independent key generation (`UK`/`CK`). -/
theorem eval_expandedKeyDistK_eq_of_exact
    (expandSeed : SeedH → Option (Seed₁ × Seed₂))
    (sampleSeedH : ProbComp SeedH) (sampleSeed₁ : ProbComp Seed₁) (sampleSeed₂ : ProbComp Seed₂)
    (hPRG : ProbComp.eval (expandSeed <$> sampleSeedH) =
      ProbComp.eval (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return some (s₁, s₂)))
    (hPQ : DeriveKeyPairDistEq kemPQ sampleSeed₁)
    (hTrad : DeriveKeyPairDistEq kemTrad sampleSeed₂) :
    ProbComp.eval (expandedKeyDistK kemPQ kemTrad expandSeed sampleSeedH) =
      ProbComp.eval ((fun p? => p?.map Prod.snd) <$> generateExpandedKeyPairK kemPQ kemTrad) := by
  rw [eval_map_snd_generateExpandedKeyPairK]
  exact eval_pairedOption_eq expandSeed kemPQ.deriveKeyPair kemTrad.deriveKeyPair
    kemPQ.generateKeyPair kemTrad.generateKeyPair
    (fun pq trad => (⟨pq.2, trad.2, pq.1, trad.1⟩ :
      HybridSecretKey SK₁ SK₂ PK₁ PK₂))
    sampleSeedH sampleSeed₁ sampleSeed₂ hPRG hPQ hTrad

end SharedSeedHybridK

/-! ### Non-Vacuity Witness -/

section NonVacuity

private def trivialComponentKEM : ComponentKEM Byte Byte Byte Byte Byte where
  generateKeyPair := pure (some (0x01, 0x01))
  deriveKeyPair s := some (s, s)
  encaps ek := pure (some (ek, ek))
  decaps dk ct := if dk = ct then some ct else none

private example :
    DeriveKeyPairDistEq trivialComponentKEM (pure 0x01) ∧
    (expandDecapsKeyK trivialComponentKEM trivialComponentKEM
      (fun s : Byte => some (s, s)) 0x01 = some ⟨0x01, 0x01, 0x01, 0x01⟩) ∧
    decapsToEncapsK trivialComponentKEM trivialComponentKEM
      (fun s : Byte => some (s, s)) 0x01 = some ⟨0x01, 0x01⟩ ∧
    -- Failing seed expansion is distinguished with advantage `1` from independent key generation
    distAdvantage
      (expandedKeyDistK trivialComponentKEM trivialComponentKEM (fun _ : Byte => none) (pure 0x01))
      ((fun p? => p?.map Prod.snd) <$>
        generateExpandedKeyPairK trivialComponentKEM trivialComponentKEM)
      (fun sk? => pure sk?.isSome) = 1 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [distAdvantage, Experiment.advantage, expandedKeyDistK, expandDecapsKeyK,
    generateExpandedKeyPairK, trivialComponentKEM, bind_map_left, pure_bind,
    Option.bind_none, Option.bind_some, Option.map_some, Option.isSome_none, Option.isSome_some,
    ProbComp.eval_pure, Game.advantage_pure_false_left, Game.succProbability, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

end NonVacuity

end Cslib.Crypto.Protocols.KEM.HybridCombiner
