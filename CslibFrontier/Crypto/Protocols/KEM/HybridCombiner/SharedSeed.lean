/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Framing
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.NominalGroup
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

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.ComponentKEM`: component KEM interface with both
  `generateKeyPair` and fallible `deriveKeyPair`, fallible `encaps`, and fallible `decaps`
  ([ConnollyBarnesGrubbs2026], Section 4.1 and PR `#130` Section 5.7), plus `KEM.toComponentKEM`
  bridging from `Cslib.Crypto.KEM`.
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
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.groupPRGDistinguisher`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.groupPQKeyGenDistinguisher`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.groupScalarDistinguisher`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.kemPRGDistinguisher`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.kemPQKeyGenDistinguisher`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.kemTradKeyGenDistinguisher`: explicit reduction
  distinguishers for the two-step shared-seed hybrid argument.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.decapsToEncapsG_of_deriveKeyPairG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.decapsToEncapsK_of_deriveKeyPairK`: `DecapsToEncaps`
  recovers the encapsulation key from any derived shared-seed key pair.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.advantage_sharedSeed_vs_independent_G_le`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.advantage_sharedSeed_vs_independent_K_le`:
  three-term hybrid bounds reducing shared-seed vs. independent key generation to `PRG`
  distinguishing plus one `DeriveKeyPair`/`GenerateKeyPair` (or `RandomScalar`/`sampleScalar`)
  distinguishing term per component.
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
open scoped NNReal

/-! ### Seeded Component KEM Interface -/

/-- A component KEM supporting both randomized `generateKeyPair` and deterministic fallible
`deriveKeyPair`, together with fallible `encaps` and `decaps` ([ConnollyBarnesGrubbs2026],
Section 4.1 and PR `#130` Section 5.7). -/
structure ComponentKEM (PK SK CT SS Seed : Type) where
  /-- Randomized key generation `GenerateKeyPair() -> (ek, dk)`. -/
  generateKeyPair : ProbComp (PK × SK)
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
  generateKeyPair := E.keyGen
  deriveKeyPair := derive
  encaps pk := some <$> E.encaps pk
  decaps := E.decaps

namespace ComponentKEM

variable {PK SK CT SS Seed : Type}

/-- Exact correctness of a `ComponentKEM`: every key pair produced either by `generateKeyPair` or
by `deriveKeyPair` encapsulates without error and decapsulates back to the exact encapsulated key.
-/
structure Correct (E : ComponentKEM PK SK CT SS Seed) : Prop where
  /-- Correctness for independently generated key pairs. -/
  generate_correct :
    ∀ keys ∈ (ProbComp.eval E.generateKeyPair).support,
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
    supp_cases hout [KEM.toComponentKEM] with ⟨ck, hck, rfl⟩
    exact ⟨ck.1, ck.2, rfl, hCorr keys hkeys ck hck⟩
  derive_correct seed keys hseed out hout := by
    supp_cases hout [KEM.toComponentKEM] with ⟨ck, hck, rfl⟩
    exact ⟨ck.1, ck.2, rfl, hDerive seed keys hseed ck hck⟩

/-- Construct `ComponentKEM.Correct` when `generateKeyPair` draws from a seed sampler whose derived
keys all succeed and satisfy `derive_correct` (as in ML-KEM). -/
theorem Correct.of_derive_eq {E : ComponentKEM PK SK CT SS Seed}
    {sampleSeed : ProbComp Seed}
    (hGen : ProbComp.eval (some <$> E.generateKeyPair) =
      ProbComp.eval (E.deriveKeyPair <$> sampleSeed))
    (hDerive : ∀ seed keys, E.deriveKeyPair seed = some keys →
      ∀ out ∈ (ProbComp.eval (E.encaps keys.1)).support,
        ∃ ct ss, out = some (ct, ss) ∧ E.decaps keys.2 ct = some ss) :
    E.Correct where
  generate_correct keys hkeys out hout := by
    have hmem : some keys ∈ (ProbComp.eval (some <$> E.generateKeyPair)).support := by
      simp only [ProbComp.eval_map, PMF.mem_support_map_iff]
      exact ⟨keys, hkeys, rfl⟩
    rw [hGen] at hmem
    simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
    obtain ⟨seed, _, hseed⟩ := hmem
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
  generate_lengths : ∀ keys ∈ (ProbComp.eval E.generateKeyPair).support,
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
expand a hybrid seed via `expandSeed` into `(seed_PQ, seed_T)`, derive `(ek_PQ, dk_PQ)` and `dk_T`,
and compute `ek_T = Exp(g, dk_T)`. Returns `none` if any derivation step fails. -/
@[expose] def expandDecapsKeyG {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ SeedH : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (seed : SeedH) :
    Option (HybridSecretKey SK₁ Scalar PK₁ WireElem) :=
  (expandSeed seed).bind fun seeds =>
    (kemPQ.deriveKeyPair seeds.1).bind fun pq =>
      (groupT.randomScalar seeds.2).map fun dkT =>
        ⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩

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
  · rintro ⟨⟨s₁, s₂⟩, hs, ⟨ekPQ, dkPQ⟩, hpq, dkT, hdkT, rfl⟩
    exact ⟨s₁, s₂, ekPQ, dkPQ, dkT, hs, hpq, hdkT, rfl⟩
  · rintro ⟨s₁, s₂, ekPQ, dkPQ, dkT, hs, hpq, hdkT, rfl⟩
    exact ⟨(s₁, s₂), hs, (ekPQ, dkPQ), hpq, dkT, hdkT, rfl⟩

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
[ConnollyBarnesGrubbs2026], Section 5.2). -/
@[expose] def generateExpandedKeyPairG {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂) :
    ProbComp (HybridPublicKey PK₁ WireElem × HybridSecretKey SK₁ Scalar PK₁ WireElem) := do
  let pq ← kemPQ.generateKeyPair
  let dkT ← groupT.sampleScalar
  let ekT := groupT.publicKey dkT
  return (⟨pq.1, ekT⟩, ⟨pq.2, dkT, pq.1, ekT⟩)

/-- Independent key generation in the expanded key format for traditional-KEM frameworks (`UK`/`CK`,
[ConnollyBarnesGrubbs2026], Section 5.2). -/
@[expose] def generateExpandedKeyPairK {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂) :
    ProbComp (HybridPublicKey PK₁ PK₂ × HybridSecretKey SK₁ SK₂ PK₁ PK₂) := do
  let pq ← kemPQ.generateKeyPair
  let trad ← kemTrad.generateKeyPair
  return (⟨pq.1, trad.1⟩, ⟨pq.2, trad.2, pq.1, trad.1⟩)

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

/-- Exact distribution-equivalence condition for a component KEM ([ConnollyBarnesGrubbs2026],
PR `#130` Section 4.1): `DeriveKeyPair` applied to `sampleSeed` has the exact same law as
`some <$> GenerateKeyPair()`. -/
def DeriveKeyPairDistEq {PK SK CT SS Seed : Type} (E : ComponentKEM PK SK CT SS Seed)
    (sampleSeed : ProbComp Seed) : Prop :=
  ProbComp.eval (E.deriveKeyPair <$> sampleSeed) = ProbComp.eval (some <$> E.generateKeyPair)

/-- Exact distribution-equivalence condition for a nominal group's `RandomScalar`
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.4.1): `RandomScalar` applied to `sampleSeed` has
the exact same law as `some <$> sampleScalar`. -/
def RandomScalarDistEq {Elem Scalar WireElem Seed SS : Type}
    (G : NominalGroup Elem Scalar WireElem Seed SS) (sampleSeed : ProbComp Seed) : Prop :=
  ProbComp.eval (G.randomScalar <$> sampleSeed) = ProbComp.eval (some <$> G.sampleScalar)

private theorem advantage_pairedOption_le {SeedH Seed₁ Seed₂ A B R : Type}
    (expandSeed : SeedH → Option (Seed₁ × Seed₂))
    (f₁ : Seed₁ → Option A) (f₂ : Seed₂ → Option B)
    (gen₁ : ProbComp A) (gen₂ : ProbComp B) (combine : A → B → R)
    (sampleSeedH : ProbComp SeedH) (sampleSeed₁ : ProbComp Seed₁) (sampleSeed₂ : ProbComp Seed₂)
    (D : Option R → Experiment) :
    distAdvantage
        ((fun seed => (expandSeed seed).bind fun s =>
          (f₁ s.1).bind fun a => (f₂ s.2).map fun b => combine a b) <$> sampleSeedH)
        (do let a ← gen₁; let b ← gen₂; return some (combine a b)) D ≤
      distAdvantage
          (expandSeed <$> sampleSeedH)
          (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return some (s₁, s₂))
          (fun seeds? => D (seeds?.bind fun s =>
            (f₁ s.1).bind fun a => (f₂ s.2).map fun b => combine a b)) +
      distAdvantage
          (f₁ <$> sampleSeed₁)
          (some <$> gen₁)
          (fun a? => do
            let s₂ ← sampleSeed₂
            D (a?.bind fun a => (f₂ s₂).map fun b => combine a b)) +
      distAdvantage
          (f₂ <$> sampleSeed₂)
          (some <$> gen₂)
          (fun b? => do
            let a ← gen₁
            D (b?.map fun b => combine a b)) := by
  let h1 : ProbComp Bool := do
    let s₁ ← sampleSeed₁
    let s₂ ← sampleSeed₂
    D ((f₁ s₁).bind fun a => (f₂ s₂).map fun b => combine a b)
  let h2 : ProbComp Bool := do
    let a ← gen₁
    let s₂ ← sampleSeed₂
    D ((f₂ s₂).map fun b => combine a b)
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
  have e2a : ProbComp.eval ((some <$> gen₁) >>= fun a? => do
      let s₂ ← sampleSeed₂
      D (a?.bind fun a => (f₂ s₂).map fun b => combine a b)) = ProbComp.eval h2 := by
    simp only [h2, bind_map_left, Option.bind_some]
  have e2b : ProbComp.eval ((f₂ <$> sampleSeed₂) >>= fun b? => do
      let a ← gen₁
      D (b?.map fun b => combine a b)) = ProbComp.eval h2 := by
    simp only [h2, bind_map_left, ProbComp.eval_bind]
    pmf_swap
  have e3 : ProbComp.eval ((do let a ← gen₁; let b ← gen₂; return some (combine a b)) >>= D) =
      ProbComp.eval ((some <$> gen₂) >>= fun b? => do
        let a ← gen₁
        D (b?.map fun b => combine a b)) := by
    simp only [bind_map_left, bind_assoc, pure_bind, Option.map_some, ProbComp.eval_bind]
    pmf_swap
  simp only [distAdvantage, Experiment.advantage, e0, e1a, e1b, e2a, e2b, e3]
  game_trans [ProbComp.eval h1, ProbComp.eval h2] using [le_rfl, le_rfl, le_rfl]

private theorem eval_pairedOption_eq {SeedH Seed₁ Seed₂ A B R : Type}
    (expandSeed : SeedH → Option (Seed₁ × Seed₂))
    (f₁ : Seed₁ → Option A) (f₂ : Seed₂ → Option B)
    (gen₁ : ProbComp A) (gen₂ : ProbComp B) (combine : A → B → R)
    (sampleSeedH : ProbComp SeedH) (sampleSeed₁ : ProbComp Seed₁) (sampleSeed₂ : ProbComp Seed₂)
    (hPRG : ProbComp.eval (expandSeed <$> sampleSeedH) =
      ProbComp.eval (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return some (s₁, s₂)))
    (h₁ : ProbComp.eval (f₁ <$> sampleSeed₁) = ProbComp.eval (some <$> gen₁))
    (h₂ : ProbComp.eval (f₂ <$> sampleSeed₂) = ProbComp.eval (some <$> gen₂)) :
    ProbComp.eval ((fun seed => (expandSeed seed).bind fun s =>
        (f₁ s.1).bind fun a => (f₂ s.2).map fun b => combine a b) <$> sampleSeedH) =
      ProbComp.eval (do let a ← gen₁; let b ← gen₂; return some (combine a b)) := by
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
  simp only [optComb, ProbComp.eval_map, PMF.map, Function.comp_apply, PMF.bind_bind,
    PMF.pure_bind, Option.bind_some, Option.map_some]

section SharedSeedHybridG

variable {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ SeedH : Type}
variable (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
variable (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)

/-- Step-1 `PRG` distinguisher for nominal-group shared-seed key generation: given candidate
component seeds `seeds?`, derives component keys and runs `D`. -/
@[expose] def groupPRGDistinguisher
    (D : Option (HybridSecretKey SK₁ Scalar PK₁ WireElem) → Experiment)
    (seeds? : Option (Seed₁ × Seed₂)) : Experiment :=
  D (seeds?.bind fun seeds =>
    (kemPQ.deriveKeyPair seeds.1).bind fun pq =>
      (groupT.randomScalar seeds.2).map fun dkT =>
        ⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩)

/-- Step-2a `KEM_PQ` key-generation distinguisher (`DeriveKeyPair` vs. `GenerateKeyPair`) for
nominal-group shared-seed key generation. -/
@[expose] def groupPQKeyGenDistinguisher (sampleSeed₂ : ProbComp Seed₂)
    (D : Option (HybridSecretKey SK₁ Scalar PK₁ WireElem) → Experiment)
    (pq? : Option (PK₁ × SK₁)) : Experiment := do
  let seed₂ ← sampleSeed₂
  D (pq?.bind fun pq =>
    (groupT.randomScalar seed₂).map fun dkT =>
      ⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩)

/-- Step-2b `Group_T` scalar-derivation distinguisher (`RandomScalar` vs. `sampleScalar`) for
nominal-group shared-seed key generation. -/
@[expose] def groupScalarDistinguisher
    (D : Option (HybridSecretKey SK₁ Scalar PK₁ WireElem) → Experiment)
    (dkT? : Option Scalar) : Experiment := do
  let pq ← kemPQ.generateKeyPair
  D (dkT?.map fun dkT => ⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩)

/-- **Two-step shared-seed hybrid bound (`UG`/`CG`)** ([ConnollyBarnesGrubbs2026], PR `#130`
Section 6.4.1): any distinguisher `D` between shared-seed-expanded keys and independently
generated expanded keys has advantage at most the sum of:
1. the `PRG` seed-expansion distinguishing advantage (`groupPRGDistinguisher`),
2. the `KEM_PQ` `DeriveKeyPair` vs. `GenerateKeyPair` advantage (`groupPQKeyGenDistinguisher`), and
3. the `Group_T` `RandomScalar` vs. `sampleScalar` advantage (`groupScalarDistinguisher`). -/
theorem advantage_sharedSeed_vs_independent_G_le
    (expandSeed : SeedH → Option (Seed₁ × Seed₂))
    (sampleSeedH : ProbComp SeedH) (sampleSeed₁ : ProbComp Seed₁) (sampleSeed₂ : ProbComp Seed₂)
    (D : Option (HybridSecretKey SK₁ Scalar PK₁ WireElem) → Experiment) :
    distAdvantage
        (expandedKeyDistG kemPQ groupT expandSeed sampleSeedH)
        ((fun p => some p.2) <$> generateExpandedKeyPairG kemPQ groupT) D ≤
      distAdvantage
          (expandSeed <$> sampleSeedH)
          (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return some (s₁, s₂))
          (groupPRGDistinguisher kemPQ groupT D) +
      distAdvantage
          (kemPQ.deriveKeyPair <$> sampleSeed₁)
          (some <$> kemPQ.generateKeyPair)
          (groupPQKeyGenDistinguisher groupT sampleSeed₂ D) +
      distAdvantage
          (groupT.randomScalar <$> sampleSeed₂)
          (some <$> groupT.sampleScalar)
          (groupScalarDistinguisher kemPQ groupT D) := by
  have hgen :
      ProbComp.eval (((fun p => some p.2) <$> generateExpandedKeyPairG kemPQ groupT) >>= D) =
      ProbComp.eval ((do
        let pq ← kemPQ.generateKeyPair
        let dkT ← groupT.sampleScalar
        return some (⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩ :
          HybridSecretKey SK₁ Scalar PK₁ WireElem)) >>= D) := by
    simp only [generateExpandedKeyPairG, bind_map_left, bind_assoc, pure_bind]
  change Game.advantage _ _ ≤ _
  rw [hgen]
  exact advantage_pairedOption_le expandSeed kemPQ.deriveKeyPair groupT.randomScalar
    kemPQ.generateKeyPair groupT.sampleScalar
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
      ProbComp.eval ((fun p => some p.2) <$> generateExpandedKeyPairG kemPQ groupT) := by
  have hgen : ProbComp.eval ((fun p => some p.2) <$> generateExpandedKeyPairG kemPQ groupT) =
      ProbComp.eval (do
        let pq ← kemPQ.generateKeyPair
        let dkT ← groupT.sampleScalar
        return some (⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩ :
          HybridSecretKey SK₁ Scalar PK₁ WireElem)) := by
    simp only [generateExpandedKeyPairG, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
  rw [hgen]
  exact eval_pairedOption_eq expandSeed kemPQ.deriveKeyPair groupT.randomScalar
    kemPQ.generateKeyPair groupT.sampleScalar
    (fun pq dkT => (⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩ :
      HybridSecretKey SK₁ Scalar PK₁ WireElem))
    sampleSeedH sampleSeed₁ sampleSeed₂ hPRG hPQ hGrp

end SharedSeedHybridG

section SharedSeedHybridK

variable {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ SeedH : Type}
variable (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
variable (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)

/-- Step-1 `PRG` distinguisher for traditional-KEM shared-seed key generation (`UK`/`CK`). -/
@[expose] def kemPRGDistinguisher
    (D : Option (HybridSecretKey SK₁ SK₂ PK₁ PK₂) → Experiment)
    (seeds? : Option (Seed₁ × Seed₂)) : Experiment :=
  D (seeds?.bind fun seeds =>
    (kemPQ.deriveKeyPair seeds.1).bind fun pq =>
      (kemTrad.deriveKeyPair seeds.2).map fun trad =>
        ⟨pq.2, trad.2, pq.1, trad.1⟩)

/-- Step-2a `KEM_PQ` key-generation distinguisher (`DeriveKeyPair` vs. `GenerateKeyPair`) for
traditional-KEM shared-seed key generation (`UK`/`CK`). -/
@[expose] def kemPQKeyGenDistinguisher (sampleSeed₂ : ProbComp Seed₂)
    (D : Option (HybridSecretKey SK₁ SK₂ PK₁ PK₂) → Experiment)
    (pq? : Option (PK₁ × SK₁)) : Experiment := do
  let seed₂ ← sampleSeed₂
  D (pq?.bind fun pq =>
    (kemTrad.deriveKeyPair seed₂).map fun trad =>
      ⟨pq.2, trad.2, pq.1, trad.1⟩)

/-- Step-2b `KEM_T` key-generation distinguisher (`DeriveKeyPair` vs. `GenerateKeyPair`) for
traditional-KEM shared-seed key generation (`UK`/`CK`). -/
@[expose] def kemTradKeyGenDistinguisher
    (D : Option (HybridSecretKey SK₁ SK₂ PK₁ PK₂) → Experiment)
    (trad? : Option (PK₂ × SK₂)) : Experiment := do
  let pq ← kemPQ.generateKeyPair
  D (trad?.map fun trad => ⟨pq.2, trad.2, pq.1, trad.1⟩)

/-- **Two-step shared-seed hybrid bound (`UK`/`CK`)** ([ConnollyBarnesGrubbs2026], PR `#130`
Section 6.4.1): any distinguisher `D` between shared-seed-expanded keys and independently
generated expanded keys has advantage at most the sum of:
1. the `PRG` seed-expansion distinguishing advantage (`kemPRGDistinguisher`),
2. the `KEM_PQ` `DeriveKeyPair` vs. `GenerateKeyPair` advantage (`kemPQKeyGenDistinguisher`), and
3. the `KEM_T` `DeriveKeyPair` vs. `GenerateKeyPair` advantage (`kemTradKeyGenDistinguisher`). -/
theorem advantage_sharedSeed_vs_independent_K_le
    (expandSeed : SeedH → Option (Seed₁ × Seed₂))
    (sampleSeedH : ProbComp SeedH) (sampleSeed₁ : ProbComp Seed₁) (sampleSeed₂ : ProbComp Seed₂)
    (D : Option (HybridSecretKey SK₁ SK₂ PK₁ PK₂) → Experiment) :
    distAdvantage
        (expandedKeyDistK kemPQ kemTrad expandSeed sampleSeedH)
        ((fun p => some p.2) <$> generateExpandedKeyPairK kemPQ kemTrad) D ≤
      distAdvantage
          (expandSeed <$> sampleSeedH)
          (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return some (s₁, s₂))
          (kemPRGDistinguisher kemPQ kemTrad D) +
      distAdvantage
          (kemPQ.deriveKeyPair <$> sampleSeed₁)
          (some <$> kemPQ.generateKeyPair)
          (kemPQKeyGenDistinguisher kemTrad sampleSeed₂ D) +
      distAdvantage
          (kemTrad.deriveKeyPair <$> sampleSeed₂)
          (some <$> kemTrad.generateKeyPair)
          (kemTradKeyGenDistinguisher kemPQ D) := by
  have hgen :
      ProbComp.eval (((fun p => some p.2) <$> generateExpandedKeyPairK kemPQ kemTrad) >>= D) =
      ProbComp.eval ((do
        let pq ← kemPQ.generateKeyPair
        let trad ← kemTrad.generateKeyPair
        return some (⟨pq.2, trad.2, pq.1, trad.1⟩ :
          HybridSecretKey SK₁ SK₂ PK₁ PK₂)) >>= D) := by
    simp only [generateExpandedKeyPairK, bind_map_left, bind_assoc, pure_bind]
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
      ProbComp.eval ((fun p => some p.2) <$> generateExpandedKeyPairK kemPQ kemTrad) := by
  have hgen : ProbComp.eval ((fun p => some p.2) <$> generateExpandedKeyPairK kemPQ kemTrad) =
      ProbComp.eval (do
        let pq ← kemPQ.generateKeyPair
        let trad ← kemTrad.generateKeyPair
        return some (⟨pq.2, trad.2, pq.1, trad.1⟩ :
          HybridSecretKey SK₁ SK₂ PK₁ PK₂)) := by
    simp only [generateExpandedKeyPairK, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
  rw [hgen]
  exact eval_pairedOption_eq expandSeed kemPQ.deriveKeyPair kemTrad.deriveKeyPair
    kemPQ.generateKeyPair kemTrad.generateKeyPair
    (fun pq trad => (⟨pq.2, trad.2, pq.1, trad.1⟩ :
      HybridSecretKey SK₁ SK₂ PK₁ PK₂))
    sampleSeedH sampleSeed₁ sampleSeed₂ hPRG hPQ hTrad

end SharedSeedHybridK

/-! ### Non-Vacuity Witness -/

section NonVacuity

private def trivialComponentKEM : ComponentKEM Byte Byte Byte Byte Byte where
  generateKeyPair := pure (0x01, 0x01)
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
      ((fun p => some p.2) <$> generateExpandedKeyPairK trivialComponentKEM trivialComponentKEM)
      (fun sk? => pure sk?.isSome) = 1 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [distAdvantage, Experiment.advantage, expandedKeyDistK, expandDecapsKeyK,
    generateExpandedKeyPairK, trivialComponentKEM, bind_map_left, pure_bind,
    Option.bind_none, Option.isSome_none, Option.isSome_some, ProbComp.eval_pure,
    Game.advantage_pure_false_left, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

end NonVacuity

end Cslib.Crypto.Protocols.KEM.HybridCombiner
