/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: candidate

public import Cslib.Crypto.Primitives.PRG.Defs
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Frameworks
public import CslibFrontier.Init
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Hybrid KEM `MAL-BIND-K-PK` Separations and Cached-`pkPQ` Consistency Hazards

This module formalizes key-bound `MALSEED-BIND-K-PK` and expanded `MAL-BIND-K-PK` separations
across seeded and expanded hybrid PQ/T KEM combiners over `MLKEMTransform.DecapsKey` and
`MLKEMTransform.decapsWith` ([ConnollyBarnesGrubbs2026], Sections 5.1–5.6, commit `7f5e2c605c22`,
and PR `#130` Section 5.7, commit `f66e61012992`; [NISTFIPS203], Section 6, Algorithms 16–18):

1. **Seeded ML-KEM adapter and key-bound winning predicates**:
   * `SeededMLKEMConfig.toComponentKEM` packages a seeded `(d, z)` FO implicit-rejection KEM
     directly over `MLKEMTransform` (satisfying `DeriveKeyPairDistEq` by definition) and proves
     conditional exact correctness (`SeededMLKEMConfig.toComponentKEM_correct`).
   * `isMalSeedBindKPKWin` binds each advertised encapsulation key `ekᵢ` to `dkᵢ` through
     `decapsToEncaps dkᵢ = some ekᵢ`, and `isExpandedMalBindKPKWin` specializes this to expanded
     `HybridSecretKey` values via `ekᵢ = dkᵢ.publicKey`.
2. **Positive non-vacuity for `UG` and `UK`**:
   * Whenever `kdf ∘ fmt` (or `combine`) is injective, no `MalBindKPKClaim` can satisfy
     `isMalSeedBindKPKWin` for seeded `UG` (`ugSharedSeed_not_malSeedBindKPKWin_of_injective`) or
     `isExpandedMalBindKPKWin` for expanded `UG`/`UK`
     (`ugExpanded_not_expandedMalBindKPKWin_of_injective`,
     `qsfHybridKEM_not_expandedMalBindKPKWin_of_injective`).
3. **Split-seed `prgDagger` break on seeded `CG` and `CK`**:
   * `prgDagger (s₀, s₁) = ((G₁ s₀, (G₂₃ s₁).1), (G₂₃ s₁).2)` satisfies a concrete finite-type
     2-step hybrid advantage bound (`advantage_prgDaggerGen_le`) for unrestricted `PMF`-kernel
     adversaries (without a running-time or admissibility certificate), yet breaks
     `isMalSeedBindKPKWin` on seeded `CG` and `CK` for every `fmt` and `kdf`
     (`cgSharedSeed_splitSeedPRG_malBindKPK_break`,
     `ckSharedSeed_splitSeedPRG_malBindKPK_break`).
4. **Expanded `CG` and `CK` shared-`z` breaks on internally consistent 4-tuples**:
   * Even with internally consistent `HybridSecretKey` values (`ekT = groupT.publicKey dkT` for
     `CG`, and `expandDecapsKeyK ... = some skᵢ` via `kemTrad.deriveKeyPair seedT = some (ekT, dkT)`
     for `CK`), sharing the ML-KEM implicit-rejection secret `z` breaks `isExpandedMalBindKPKWin`
     for every `fmt` and `kdf` (`cgExpanded_sharedZ_malBindKPK_break`,
     `ckExpanded_sharedZ_malBindKPK_break`).
5. **Expanded `UG` and `UK` unchecked cached-`pkPQ` consistency hazards**:
   * Because `ugDecapsExpanded` and `qsfHybridKEM.decaps` hash the cached `sk.pkPQ` field without
     checking `sk.pkPQ = sk.skPQ.pk`, an inconsistent key `sk₁` satisfying
     `sk₁.skPQ.pk = ek₁.pq`, `sk₁.pkPQ = ek₀.pq`, and `sk₁.publicKey ≠ ek₁` collides with `sk₀`
     (`sk₀ ≠ sk₁`) on every rejecting ciphertext (`ugExpanded_mismatchedCachedPK_collision`,
     `qsfHybridKEM_mismatchedCachedPK_collision`). Because `sk₁.publicKey ≠ ek₁`, these hazards do
     not satisfy `isExpandedMalBindKPKWin`; they show why expanded `UG`/`UK` implementations must
     validate cached public keys against inner decapsulation keys.

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.SeededMLKEMConfig`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.SeededMLKEMConfig.derivedDecapsKey`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.SeededMLKEMConfig.toComponentKEM`: seeded `(d, z)` FO
  implicit-rejection KEM configuration and `ComponentKEM` adapter over `MLKEMTransform`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.MalBindKPKClaim`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.isMalSeedBindKPKWin`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.isExpandedMalBindKPKWin`: key-bound
  `MALSEED-BIND-K-PK` and expanded `MAL-BIND-K-PK` claim record and winning predicates.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.prgDagger`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.prgDaggerGen`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.prgDaggerLeftRed`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.prgDaggerRightRed`: split-seed PRG and its two
  finite-PRG hybrid reductions.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.SeededMLKEMConfig.toComponentKEM_correct`:
  conditional exact correctness of `SeededMLKEMConfig.toComponentKEM`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.ugSharedSeed_not_malSeedBindKPKWin_of_injective`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ugExpanded_not_expandedMalBindKPKWin_of_injective`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.qsfHybridKEM_not_expandedMalBindKPKWin_of_injective`:
  unconditional impossibility of winning `isMalSeedBindKPKWin` / `isExpandedMalBindKPKWin` on `UG`
  and `UK` under an injective combiner.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.advantage_prgDaggerGen_le`: concrete finite-type
  2-step hybrid advantage bound for `prgDaggerGen` against unrestricted `PMF`-kernel adversaries
  (without a running-time or admissibility certificate).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.cgSharedSeed_splitSeedPRG_malBindKPK_break`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckSharedSeed_splitSeedPRG_malBindKPK_break`: seeded
  `CG` and `CK` `MALSEED-BIND-K-PK` breaks via `prgDagger`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.cgExpanded_sharedZ_malBindKPK_break`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckExpanded_sharedZ_malBindKPK_break`: expanded `CG`
  and `CK` shared-`z` `MAL-BIND-K-PK` breaks on internally consistent 4-tuple `HybridSecretKey`s.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.ugExpanded_mismatchedCachedPK_collision`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.qsfHybridKEM_mismatchedCachedPK_collision`: expanded
  `UG` and `UK` unchecked cached-`pkPQ` consistency hazards with `sk₀ ≠ sk₁` and
  `sk₁.publicKey ≠ ek₁`.

## References

* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 5.1–5.6 (commit `7f5e2c605c22`) and PR `#130`
  Section 5.7 (commit `f66e61012992`).
* [NIST, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*][NISTFIPS203], Section 6
  (Algorithms 16–18).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 3.1.
* C. Cremers, A. Dax, N. Medinger, *Keeping Up with the KEMs: Stronger Security Notions for KEMs
  and Automated Analysis of KEM-based Protocols* (USENIX Security 2024).
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Probability
open scoped ENNReal NNReal

/-! ### Section 1: Seeded ML-KEM Adapter and Key-Bound `MAL-BIND-K-PK` Predicates -/

/-- Seeded `(d, z)` FO implicit-rejection KEM configuration directly over
`Cslib.Crypto.Protocols.MLKEMTransform` ([NISTFIPS203], Section 6). -/
structure SeededMLKEMConfig (D Z PK SK M R CT Hk SS : Type) where
  /-- Underlying explicit-coin PKE. -/
  pke : ExplicitCoinPKE PK SK M R CT
  /-- Deterministic PKE key-pair derivation from seed `d`. -/
  deriveFromD : D → PK × SK
  /-- Public-key hash `H(ek)`. -/
  hashH : PK → Hk
  /-- FO key and coin derivation `G(m, H(ek)) = (K, r)`. -/
  hashG : M × Hk → SS × R
  /-- Implicit-rejection hash `J(z, ct)`. -/
  hashJ : Z × CT → SS
  /-- Seed sampler for randomized key generation. -/
  sampleSeed : ProbComp (D × Z)
  /-- Message sampler for encapsulation. -/
  sampleMsg : ProbComp M

/-- Deterministically derived `MLKEMTransform.DecapsKey` from seed pair `(d, z)`. -/
@[expose] def SeededMLKEMConfig.derivedDecapsKey {D Z PK SK M R CT Hk SS : Type}
    (cfg : SeededMLKEMConfig D Z PK SK M R CT Hk SS) (d : D) (z : Z) :
    MLKEMTransform.DecapsKey PK SK Hk Z :=
  ⟨(cfg.deriveFromD d).2, (cfg.deriveFromD d).1, cfg.hashH (cfg.deriveFromD d).1, z⟩

/-- Package a `SeededMLKEMConfig` as a `ComponentKEM` whose decapsulation keys are
`MLKEMTransform.DecapsKey PK SK Hk Z` and whose decapsulation is `MLKEMTransform.decapsWith`. -/
@[expose] def SeededMLKEMConfig.toComponentKEM {D Z PK SK M R CT Hk SS : Type} [DecidableEq CT]
    (cfg : SeededMLKEMConfig D Z PK SK M R CT Hk SS) :
    ComponentKEM PK (MLKEMTransform.DecapsKey PK SK Hk Z) CT SS (D × Z) where
  generateKeyPair :=
    (fun dz => some ((cfg.deriveFromD dz.1).1, cfg.derivedDecapsKey dz.1 dz.2)) <$> cfg.sampleSeed
  deriveKeyPair dz := some ((cfg.deriveFromD dz.1).1, cfg.derivedDecapsKey dz.1 dz.2)
  encaps pk := some <$> MLKEMTransform.encapsWith cfg.pke cfg.sampleMsg cfg.hashG cfg.hashH pk
  decaps dk ct := some (MLKEMTransform.decapsWith cfg.pke cfg.hashG cfg.hashJ dk ct)

/-- **Conditional exact correctness of `SeededMLKEMConfig.toComponentKEM`**: whenever the
underlying explicit-coin PKE decrypts every supported derived encryption for every seed `d : D`,
`cfg.toComponentKEM` satisfies `ComponentKEM.Correct`. -/
theorem SeededMLKEMConfig.toComponentKEM_correct
    {D Z PK SK M R CT Hk SS : Type} [DecidableEq CT]
    (cfg : SeededMLKEMConfig D Z PK SK M R CT Hk SS)
    (hpke : ∀ d : D, ∀ m ∈ (ProbComp.eval cfg.sampleMsg).support,
      let kp := cfg.deriveFromD d
      cfg.pke.dec kp.2 (cfg.pke.encDet kp.1 m (cfg.hashG (m, cfg.hashH kp.1)).2) = some m) :
    cfg.toComponentKEM.Correct := by
  refine ComponentKEM.Correct.of_derive_eq (sampleSeed := cfg.sampleSeed) rfl ?_
  intro dz keys hder ct ss hout
  simp only [SeededMLKEMConfig.toComponentKEM, Option.some.injEq] at hder
  subst hder
  supp_cases hout [SeededMLKEMConfig.toComponentKEM] with ⟨ck, hck, hEq⟩
  cases hEq
  supp_cases hck [MLKEMTransform.encapsWith] with ⟨m, hm, rfl, rfl⟩
  simp only [SeededMLKEMConfig.toComponentKEM, Option.some.injEq]
  exact MLKEMTransform.decapsWith_encT cfg.pke cfg.hashG cfg.hashJ
    (cfg.derivedDecapsKey dz.1 dz.2) m (hpke dz.1 m hm)

/-- Malicious-key public-key binding claim (`MALSEED-BIND-K-PK` / `MAL-BIND-K-PK`): two adversarial
`(ek, dk, ct)` triples targeting distinct encapsulation keys with identical decapsulated shared
secrets. -/
@[ext] structure MalBindKPKClaim (PK SK CT : Type) where
  /-- First advertised encapsulation key. -/
  ek₁ : PK
  /-- First decapsulation key. -/
  dk₁ : SK
  /-- First ciphertext. -/
  ct₁ : CT
  /-- Second advertised encapsulation key. -/
  ek₂ : PK
  /-- Second decapsulation key. -/
  dk₂ : SK
  /-- Second ciphertext. -/
  ct₂ : CT
  deriving DecidableEq, Repr

/-- Key-bound `MALSEED-BIND-K-PK` winning predicate for a seeded decapsulation key interface
`(decapsToEncaps, decaps)`: requires `ek₁ ≠ ek₂`, `decapsToEncaps dk₁ = some ek₁`,
`decapsToEncaps dk₂ = some ek₂`, and both `(dk₁, ct₁)` and `(dk₂, ct₂)` decapsulating to the same
`some ss`. -/
@[expose] def isMalSeedBindKPKWin {PK SK CT SS : Type} [DecidableEq PK] [DecidableEq SS]
    (decapsToEncaps : SK → Option PK) (decaps : SK → CT → Option SS)
    (claim : MalBindKPKClaim PK SK CT) : Bool :=
  decide (claim.ek₁ ≠ claim.ek₂) &&
    (decide (decapsToEncaps claim.dk₁ = some claim.ek₁) &&
      (decide (decapsToEncaps claim.dk₂ = some claim.ek₂) &&
        ((decaps claim.dk₁ claim.ct₁).isSome &&
          decide (decaps claim.dk₁ claim.ct₁ = decaps claim.dk₂ claim.ct₂))))

/-- Characterization of `isMalSeedBindKPKWin = true`. -/
@[simp, scoped grind =]
theorem isMalSeedBindKPKWin_eq_true_iff {PK SK CT SS : Type} [DecidableEq PK] [DecidableEq SS]
    {decapsToEncaps : SK → Option PK} {decaps : SK → CT → Option SS}
    {claim : MalBindKPKClaim PK SK CT} :
    isMalSeedBindKPKWin decapsToEncaps decaps claim = true ↔
      claim.ek₁ ≠ claim.ek₂ ∧
      decapsToEncaps claim.dk₁ = some claim.ek₁ ∧
      decapsToEncaps claim.dk₂ = some claim.ek₂ ∧
      ∃ ss, decaps claim.dk₁ claim.ct₁ = some ss ∧ decaps claim.dk₂ claim.ct₂ = some ss := by
  simp only [isMalSeedBindKPKWin, Bool.and_eq_true, decide_eq_true_eq]
  cases decaps claim.dk₁ claim.ct₁ <;> cases decaps claim.dk₂ claim.ct₂ <;> grind

/-- Key-bound expanded `MAL-BIND-K-PK` winning predicate on `HybridSecretKey`: requires
`ek₁ ≠ ek₂`, `ek₁ = dk₁.publicKey`, `ek₂ = dk₂.publicKey`, and equal non-`none` decapsulation
outputs. -/
@[expose] def isExpandedMalBindKPKWin {SK₁ SK₂ PK₁ PK₂ CT SS : Type}
    [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq SS]
    (decaps : HybridSecretKey SK₁ SK₂ PK₁ PK₂ → CT → Option SS)
    (claim : MalBindKPKClaim (HybridPublicKey PK₁ PK₂)
      (HybridSecretKey SK₁ SK₂ PK₁ PK₂) CT) : Bool :=
  isMalSeedBindKPKWin (fun sk => some sk.publicKey) decaps claim

/-- Characterization of `isExpandedMalBindKPKWin = true`. -/
@[simp, scoped grind =]
theorem isExpandedMalBindKPKWin_eq_true_iff {SK₁ SK₂ PK₁ PK₂ CT SS : Type}
    [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq SS]
    {decaps : HybridSecretKey SK₁ SK₂ PK₁ PK₂ → CT → Option SS}
    {claim : MalBindKPKClaim (HybridPublicKey PK₁ PK₂)
      (HybridSecretKey SK₁ SK₂ PK₁ PK₂) CT} :
    isExpandedMalBindKPKWin decaps claim = true ↔
      claim.ek₁ ≠ claim.ek₂ ∧
      claim.ek₁ = claim.dk₁.publicKey ∧
      claim.ek₂ = claim.dk₂.publicKey ∧
      ∃ ss, decaps claim.dk₁ claim.ct₁ = some ss ∧ decaps claim.dk₂ claim.ct₂ = some ss := by
  rw [isExpandedMalBindKPKWin, isMalSeedBindKPKWin_eq_true_iff]
  simp only [Option.some.injEq]
  constructor
  · rintro ⟨hne, h1, h2, hss⟩
    exact ⟨hne, h1.symm, h2.symm, hss⟩
  · rintro ⟨hne, h1, h2, hss⟩
    exact ⟨hne, h1.symm, h2.symm, hss⟩

/-! ### Section 2: Positive Non-Vacuity of Key-Bound Predicates on `UG` and `UK` -/

private theorem not_malSeedBindKPKWin_of_recovers_pk
    {PK₁ PK₂ SK CT SS₁ SS₂ CT₁ CT₂ L K : Type} [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq K]
    {decapsToEncaps : SK → Option (HybridPublicKey PK₁ PK₂)} {decaps : SK → CT → Option K}
    {f : QSFInput SS₁ SS₂ CT₁ CT₂ PK₁ PK₂ L → K} (hinj : Function.Injective f)
    (hrec : ∀ dk ct k ek, decapsToEncaps dk = some ek → decaps dk ct = some k →
      ∃ inp : QSFInput SS₁ SS₂ CT₁ CT₂ PK₁ PK₂ L,
        inp.pkPQ = ek.pq ∧ inp.pkTrad = ek.trad ∧ f inp = k)
    (claim : MalBindKPKClaim (HybridPublicKey PK₁ PK₂) SK CT) :
    isMalSeedBindKPKWin decapsToEncaps decaps claim = false := by
  rw [Bool.eq_false_iff]
  intro hwin
  obtain ⟨hne, hek₁, hek₂, k, hd₁, hd₂⟩ := isMalSeedBindKPKWin_eq_true_iff.mp hwin
  obtain ⟨inp₁, hpq₁, htr₁, hf₁⟩ := hrec claim.dk₁ claim.ct₁ k claim.ek₁ hek₁ hd₁
  obtain ⟨inp₂, hpq₂, htr₂, hf₂⟩ := hrec claim.dk₂ claim.ct₂ k claim.ek₂ hek₂ hd₂
  have hinp : inp₁ = inp₂ := hinj (hf₁.trans hf₂.symm)
  rcases claim with ⟨⟨ek₁pq, ek₁tr⟩, _, _, ⟨ek₂pq, ek₂tr⟩, _, _⟩
  dsimp only at hne hpq₁ htr₁ hpq₂ htr₂
  exact hne (by rw [← hpq₁, ← htr₁, ← hpq₂, ← htr₂, hinp])

/-- **Positive `MALSEED-BIND-K-PK` non-vacuity for seeded `UG`**: whenever `kdf ∘ fmt` is
injective, no claim can win `isMalSeedBindKPKWin` against `ugDecapsSharedSeed` with
`decapsToEncapsG`. -/
theorem ugSharedSeed_not_malSeedBindKPKWin_of_injective
    {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ SeedH L Dom K : Type}
    [DecidableEq PK₁] [DecidableEq WireElem] [DecidableEq K]
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
    (fmt : QSFInput SS₁ SS₂ CT₁ WireElem PK₁ WireElem L → Dom) (label : L)
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (kdf : Dom → K)
    (hinj : Function.Injective (kdf ∘ fmt))
    (claim : MalBindKPKClaim (HybridPublicKey PK₁ WireElem) SeedH
      (HybridCiphertext CT₁ WireElem)) :
    isMalSeedBindKPKWin (decapsToEncapsG kemPQ groupT expandSeed)
      (ugDecapsSharedSeed kemPQ groupT fmt label expandSeed kdf) claim = false := by
  refine not_malSeedBindKPKWin_of_recovers_pk hinj ?_ claim
  intro dk ct k ek hek hdec
  simp only [ugDecapsSharedSeed, ugDecapsSharedSeedOracle, evalPure_queryKDFOption,
    Option.map_eq_some_iff, Option.bind_eq_some_iff, ugDecapsKDFInput] at hdec
  obtain ⟨_, ⟨sk, hexp, prep, _, rfl⟩, rfl⟩ := hdec
  simp only [decapsToEncapsG, deriveKeyPairG, hexp, Option.map_some, Option.some.injEq] at hek
  exact ⟨⟨prep.ssPQ, prep.ssTrad, ct.pq, ct.trad, sk.pkPQ, sk.pkTrad, label⟩,
    congrArg HybridPublicKey.pq hek, congrArg HybridPublicKey.trad hek, rfl⟩

/-- **Positive expanded `MAL-BIND-K-PK` non-vacuity for expanded `UG`**: whenever `kdf ∘ fmt` is
injective, no claim can win `isExpandedMalBindKPKWin` against `ugDecapsExpanded`. -/
theorem ugExpanded_not_expandedMalBindKPKWin_of_injective
    {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ L Dom K : Type}
    [DecidableEq PK₁] [DecidableEq WireElem] [DecidableEq K]
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
    (fmt : QSFInput SS₁ SS₂ CT₁ WireElem PK₁ WireElem L → Dom) (label : L) (kdf : Dom → K)
    (hinj : Function.Injective (kdf ∘ fmt))
    (claim : MalBindKPKClaim (HybridPublicKey PK₁ WireElem)
      (HybridSecretKey SK₁ Scalar PK₁ WireElem) (HybridCiphertext CT₁ WireElem)) :
    isExpandedMalBindKPKWin (ugDecapsExpanded kemPQ groupT fmt label kdf) claim = false := by
  refine not_malSeedBindKPKWin_of_recovers_pk hinj ?_ claim
  intro sk ct k ek hek hdec
  simp only [Option.some.injEq] at hek
  simp only [ugDecapsExpanded, ugDecapsExpandedOracle, evalPure_queryKDFOption,
    Option.map_eq_some_iff, ugDecapsKDFInput] at hdec
  obtain ⟨_, ⟨prep, _, rfl⟩, rfl⟩ := hdec
  exact ⟨⟨prep.ssPQ, prep.ssTrad, ct.pq, ct.trad, sk.pkPQ, sk.pkTrad, label⟩,
    congrArg HybridPublicKey.pq hek, congrArg HybridPublicKey.trad hek, rfl⟩

/-- **Positive expanded `MAL-BIND-K-PK` non-vacuity for expanded `UK` (`qsfHybridKEM`)**: whenever
`combine` is injective, no claim can win `isExpandedMalBindKPKWin` against
`(qsfHybridKEM kemPQ kemTrad combine label).decaps`. -/
theorem qsfHybridKEM_not_expandedMalBindKPKWin_of_injective
    {PK₁ SK₁ CT₁ SS₁ PK₂ SK₂ CT₂ SS₂ L K : Type}
    [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq K]
    (kemPQ : KEM PK₁ SK₁ CT₁ SS₁) (kemTrad : KEM PK₂ SK₂ CT₂ SS₂)
    (combine : QSFInput SS₁ SS₂ CT₁ CT₂ PK₁ PK₂ L → K) (label : L)
    (hinj : Function.Injective combine)
    (claim : MalBindKPKClaim (HybridPublicKey PK₁ PK₂)
      (HybridSecretKey SK₁ SK₂ PK₁ PK₂) (HybridCiphertext CT₁ CT₂)) :
    isExpandedMalBindKPKWin (qsfHybridKEM kemPQ kemTrad combine label).decaps claim = false := by
  refine not_malSeedBindKPKWin_of_recovers_pk hinj ?_ claim
  intro sk ct k ek hek hdec
  simp only [Option.some.injEq] at hek
  simp only [qsfHybridKEM] at hdec
  cases hpq : kemPQ.decaps sk.skPQ ct.pq with
  | none => simp only [hpq, reduceCtorEq] at hdec
  | some ssPQ =>
    cases htr : kemTrad.decaps sk.skTrad ct.trad with
    | none => simp only [hpq, htr, reduceCtorEq] at hdec
    | some ssTrad =>
      simp only [hpq, htr, Option.some.injEq] at hdec
      exact ⟨⟨ssPQ, ssTrad, ct.pq, ct.trad, sk.pkPQ, sk.pkTrad, label⟩,
        congrArg HybridPublicKey.pq hek, congrArg HybridPublicKey.trad hek, hdec⟩

/-! ### Section 3: Split-Seed `prgDagger` PRG Hybrid and Seeded `CG`/`CK` Breaks -/

/-- Split-seed PRG `prgDagger G₁ G₂₃ (s₀, s₁) = ((G₁ s₀, (G₂₃ s₁).1), (G₂₃ s₁).2)`: derives the
ML-KEM PKE seed `d` from `s₀` while deriving the implicit-rejection seed `z` and traditional seed
jointly from `s₁`. -/
@[expose] def prgDagger {S₀ S₁ D Z SeedT : Type*}
    (G₁ : S₀ → D) (G₂₃ : S₁ → Z × SeedT) : S₀ × S₁ → (D × Z) × SeedT :=
  fun s => ((G₁ s.1, (G₂₃ s.2).1), (G₂₃ s.2).2)

/-- Finite `PRG.Generator` wrapper for `prgDagger`. -/
@[expose] def prgDaggerGen {S₀ S₁ D Z SeedT : Type*}
    (G₁ : PRG.Generator S₀ D) (G₂₃ : PRG.Generator S₁ (Z × SeedT)) :
    PRG.Generator (S₀ × S₁) ((D × Z) × SeedT) :=
  ⟨prgDagger G₁ G₂₃⟩

/-- Left hybrid reduction adversary against `G₁` for `prgDaggerGen`. -/
@[expose] noncomputable def prgDaggerLeftRed {S₁ D Z SeedT : Type*}
    [Fintype S₁] [Nonempty S₁]
    (G₂₃ : PRG.Generator S₁ (Z × SeedT))
    (A : PRG.Adversary ((D × Z) × SeedT)) : PRG.Adversary D :=
  fun d => G₂₃.outputDist.bind fun p => A ((d, p.1), p.2)

/-- Right hybrid reduction adversary against `G₂₃` for `prgDaggerGen`. -/
@[expose] noncomputable def prgDaggerRightRed {D Z SeedT : Type*}
    [Fintype D] [Nonempty D]
    (A : PRG.Adversary ((D × Z) × SeedT)) : PRG.Adversary (Z × SeedT) :=
  fun p => (PMF.uniformOfFintype D).bind fun d => A ((d, p.1), p.2)

/-- Concrete finite-type 2-step hybrid advantage bound for `prgDaggerGen` against unrestricted
`PMF`-kernel adversaries (without a running-time or admissibility certificate):
`(prgDaggerGen G₁ G₂₃).advantage A ≤ G₁.advantage (prgDaggerLeftRed G₂₃ A) +
G₂₃.advantage (prgDaggerRightRed A)`. -/
theorem advantage_prgDaggerGen_le {S₀ S₁ D Z SeedT : Type*}
    [Fintype S₀] [Nonempty S₀] [Fintype S₁] [Nonempty S₁]
    [Fintype D] [Nonempty D] [Fintype Z] [Nonempty Z] [Fintype SeedT] [Nonempty SeedT]
    (G₁ : PRG.Generator S₀ D) (G₂₃ : PRG.Generator S₁ (Z × SeedT))
    (A : PRG.Adversary ((D × Z) × SeedT)) :
    (prgDaggerGen G₁ G₂₃).advantage A ≤
      G₁.advantage (prgDaggerLeftRed G₂₃ A) + G₂₃.advantage (prgDaggerRightRed A) := by
  have hreal : (prgDaggerGen G₁ G₂₃).realExperiment A =
      G₁.realExperiment (prgDaggerLeftRed G₂₃ A) := by
    simp only [PRG.Generator.realExperiment, PRG.Generator.outputDist, prgDaggerGen, prgDagger,
      prgDaggerLeftRed, PRG.Generator.coe_mk, ← Cslib.Probability.PMF.uniformOfFintype_prod,
      pmf_norm, Function.comp_def]
  have hmid : PRG.Generator.idealExperiment (prgDaggerLeftRed G₂₃ A) =
      G₂₃.realExperiment (prgDaggerRightRed A) := by
    simp only [PRG.Generator.idealExperiment, PRG.Generator.realExperiment]
    exact PMF.bind_comm _ _ _
  have hideal : (PRG.Generator.idealExperiment A : Game) =
      PRG.Generator.idealExperiment (prgDaggerRightRed A) := by
    change (PMF.uniformOfFintype ((D × Z) × SeedT)).bind A =
      (PMF.uniformOfFintype (Z × SeedT)).bind fun p =>
        (PMF.uniformOfFintype D).bind fun d => A ((d, p.1), p.2)
    rw [PMF.bind_comm]
    relabel_uniform (Equiv.prodAssoc D Z SeedT) with x
  rw [PRG.Generator.advantage_eq_game, PRG.Generator.advantage_eq_game,
    PRG.Generator.advantage_eq_game, ← NNReal.coe_add]
  exact_mod_cast (by
    rw [hreal, hideal]
    calc Game.advantage (G₁.realExperiment (prgDaggerLeftRed G₂₃ A))
          (PRG.Generator.idealExperiment (prgDaggerRightRed A))
        ≤ Game.advantage (G₁.realExperiment (prgDaggerLeftRed G₂₃ A))
            (PRG.Generator.idealExperiment (prgDaggerLeftRed G₂₃ A)) +
          Game.advantage (PRG.Generator.idealExperiment (prgDaggerLeftRed G₂₃ A))
            (PRG.Generator.idealExperiment (prgDaggerRightRed A)) := Game.advantage_triangle _ _ _
      _ = Game.advantage (G₁.realExperiment (prgDaggerLeftRed G₂₃ A))
            (PRG.Generator.idealExperiment (prgDaggerLeftRed G₂₃ A)) +
          Game.advantage (G₂₃.realExperiment (prgDaggerRightRed A))
            (PRG.Generator.idealExperiment (prgDaggerRightRed A)) := by rw [hmid])

private theorem ugDecapsKDFInput_reject
    {D Z PK₁ SK₁ M R CT₁ Hk SS₁ Elem Scalar WireElem SeedT SS₂ L Dom : Type} [DecidableEq CT₁]
    (cfg : SeededMLKEMConfig D Z PK₁ SK₁ M R CT₁ Hk SS₁)
    (groupT : NominalGroup Elem Scalar WireElem SeedT SS₂)
    (fmt : QSFInput SS₁ SS₂ CT₁ WireElem PK₁ WireElem L → Dom) (label : L)
    (d : D) (z : Z) (dkT : Scalar) (pkPQ : PK₁) (ekT : WireElem)
    {ctBad : CT₁}
    (hrej : ∀ m', cfg.pke.dec (cfg.deriveFromD d).2 ctBad = some m' →
      cfg.pke.encDet (cfg.deriveFromD d).1 m'
        (cfg.hashG (m', cfg.hashH (cfg.deriveFromD d).1)).2 ≠ ctBad)
    {ctT : WireElem} {ssT : SS₂} (hDH : groupT.dhSharedSecret ctT dkT = some ssT) :
    ugDecapsKDFInput cfg.toComponentKEM groupT fmt label
      ⟨cfg.derivedDecapsKey d z, dkT, pkPQ, ekT⟩ ⟨ctBad, ctT⟩ =
      some (fmt ⟨cfg.hashJ (z, ctBad), ssT, ctBad, ctT, pkPQ, ekT, label⟩) := by
  have hdecPQ := MLKEMTransform.decapsWith_of_reencrypt_ne cfg.pke cfg.hashG cfg.hashJ
    (cfg.derivedDecapsKey d z) ctBad hrej
  simp only [ugDecapsKDFInput, prepareDecapsG, SeededMLKEMConfig.toComponentKEM, hdecPQ, hDH,
    Option.bind_some, Option.map_some]
  rfl

private theorem ckDecapsKDFInput_reject
    {D Z PK₁ SK₁ M R CT₁ Hk SS₁ PK₂ SK₂ CT₂ SS₂ SeedT L Dom : Type} [DecidableEq CT₁]
    (cfg : SeededMLKEMConfig D Z PK₁ SK₁ M R CT₁ Hk SS₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ SeedT)
    (fmt : C2PRIInput SS₁ SS₂ CT₂ PK₂ L → Dom) (label : L)
    (d : D) (z : Z) (dkT : SK₂) (pkPQ : PK₁) (ekT : PK₂)
    {ctBad : CT₁}
    (hrej : ∀ m', cfg.pke.dec (cfg.deriveFromD d).2 ctBad = some m' →
      cfg.pke.encDet (cfg.deriveFromD d).1 m'
        (cfg.hashG (m', cfg.hashH (cfg.deriveFromD d).1)).2 ≠ ctBad)
    {ctT : CT₂} {ssT : SS₂} (hTDec : kemTrad.decaps dkT ctT = some ssT) :
    ckDecapsKDFInput cfg.toComponentKEM kemTrad fmt label
      ⟨cfg.derivedDecapsKey d z, dkT, pkPQ, ekT⟩ ⟨ctBad, ctT⟩ =
      some (fmt ⟨cfg.hashJ (z, ctBad), ssT, ctT, ekT, label⟩) := by
  have hdecPQ := MLKEMTransform.decapsWith_of_reencrypt_ne cfg.pke cfg.hashG cfg.hashJ
    (cfg.derivedDecapsKey d z) ctBad hrej
  simp only [ckDecapsKDFInput, prepareDecapsK, SeededMLKEMConfig.toComponentKEM, hdecPQ, hTDec,
    Option.bind_some, Option.map_some]
  rfl

private theorem sharedSeed_malSeedBindKPK_of_expand
    {PK₁ PK₂ SK₁ SK₂ SeedH CT Dom K : Type} [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq K]
    (expand : SeedH → Option (HybridSecretKey SK₁ SK₂ PK₁ PK₂))
    (kdfInput : HybridSecretKey SK₁ SK₂ PK₁ PK₂ → CT → Option Dom) (kdf : Dom → K)
    {s₀ s₁ : SeedH} {sk₀ sk₁ : HybridSecretKey SK₁ SK₂ PK₁ PK₂} {ct : CT} {d : Dom}
    (hexp₀ : expand s₀ = some sk₀) (hexp₁ : expand s₁ = some sk₁)
    (hdiff : sk₀.pkPQ ≠ sk₁.pkPQ)
    (hinp₀ : kdfInput sk₀ ct = some d) (hinp₁ : kdfInput sk₁ ct = some d) :
    let derive := fun s => (expand s).map fun sk =>
      (⟨sk.publicKey, s⟩ : SharedSeedKeyPair (HybridPublicKey PK₁ PK₂) SeedH)
    let decaps := fun s c =>
      OracleComp.evalPure kdf (queryKDFOption ((expand s).bind fun sk => kdfInput sk c))
    derive s₀ = some ⟨sk₀.publicKey, s₀⟩ ∧
    derive s₁ = some ⟨sk₁.publicKey, s₁⟩ ∧
    sk₀.publicKey ≠ sk₁.publicKey ∧
    decaps s₀ ct = some (kdf d) ∧
    decaps s₁ ct = some (kdf d) ∧
    isMalSeedBindKPKWin (fun s => (derive s).map SharedSeedKeyPair.ek) decaps
      ⟨sk₀.publicKey, s₀, ct, sk₁.publicKey, s₁, ct⟩ = true := by
  intro derive decaps
  have hder₀ : derive s₀ = some ⟨sk₀.publicKey, s₀⟩ := by simp only [derive, hexp₀, Option.map_some]
  have hder₁ : derive s₁ = some ⟨sk₁.publicKey, s₁⟩ := by simp only [derive, hexp₁, Option.map_some]
  have hne : sk₀.publicKey ≠ sk₁.publicKey := fun h => hdiff (congrArg HybridPublicKey.pq h)
  have hd₀ : decaps s₀ ct = some (kdf d) := by
    simp only [decaps, evalPure_queryKDFOption, hexp₀, Option.bind_some, hinp₀, Option.map_some]
  have hd₁ : decaps s₁ ct = some (kdf d) := by
    simp only [decaps, evalPure_queryKDFOption, hexp₁, Option.bind_some, hinp₁, Option.map_some]
  refine ⟨hder₀, hder₁, hne, hd₀, hd₁, isMalSeedBindKPKWin_eq_true_iff.mpr ?_⟩
  exact ⟨hne, by simp only [hder₀, Option.map_some], by simp only [hder₁, Option.map_some],
    kdf d, hd₀, hd₁⟩

/-- **Seeded `CG` `MALSEED-BIND-K-PK` break via split-seed `prgDagger`**: for any `(s₀, s₀', s₁)`
producing distinct PQ public keys, any rejecting ciphertext `ctBad`, any valid `ctT`, and every
`fmt`/`kdf`, `deriveKeyPairG` emits distinct hybrid encapsulation keys whose `cgDecapsSharedSeed`
outputs collide identically under the key-bound `isMalSeedBindKPKWin` predicate. -/
theorem cgSharedSeed_splitSeedPRG_malBindKPK_break
    {S₀ S₁ D Z PK₁ SK₁ M R CT₁ Hk SS₁ Elem Scalar WireElem SeedT SS₂ L Dom K : Type}
    [DecidableEq CT₁] [DecidableEq PK₁] [DecidableEq WireElem] [DecidableEq K]
    (G₁ : S₀ → D) (G₂₃ : S₁ → Z × SeedT)
    (cfg : SeededMLKEMConfig D Z PK₁ SK₁ M R CT₁ Hk SS₁)
    (groupT : NominalGroup Elem Scalar WireElem SeedT SS₂)
    (fmt : C2PRIInput SS₁ SS₂ WireElem WireElem L → Dom) (label : L) (kdf : Dom → K)
    (s₀ s₀' : S₀) (s₁ : S₁)
    (hdiffEK : (cfg.deriveFromD (G₁ s₀)).1 ≠ (cfg.deriveFromD (G₁ s₀')).1)
    {dkT : Scalar} (hrand : groupT.randomScalar (G₂₃ s₁).2 = some dkT)
    {ctBad : CT₁}
    (hrej₀ : ∀ m', cfg.pke.dec (cfg.deriveFromD (G₁ s₀)).2 ctBad = some m' →
      cfg.pke.encDet (cfg.deriveFromD (G₁ s₀)).1 m'
        (cfg.hashG (m', cfg.hashH (cfg.deriveFromD (G₁ s₀)).1)).2 ≠ ctBad)
    (hrej₁ : ∀ m', cfg.pke.dec (cfg.deriveFromD (G₁ s₀')).2 ctBad = some m' →
      cfg.pke.encDet (cfg.deriveFromD (G₁ s₀')).1 m'
        (cfg.hashG (m', cfg.hashH (cfg.deriveFromD (G₁ s₀')).1)).2 ≠ ctBad)
    {ctT : WireElem} {ssT : SS₂} (hDH : groupT.dhSharedSecret ctT dkT = some ssT) :
    let expand : S₀ × S₁ → Option ((D × Z) × SeedT) := fun s => some (prgDagger G₁ G₂₃ s)
    let ek₀ : HybridPublicKey PK₁ WireElem :=
      ⟨(cfg.deriveFromD (G₁ s₀)).1, groupT.publicKey dkT⟩
    let ek₁ : HybridPublicKey PK₁ WireElem :=
      ⟨(cfg.deriveFromD (G₁ s₀')).1, groupT.publicKey dkT⟩
    let out := kdf (fmt ⟨cfg.hashJ ((G₂₃ s₁).1, ctBad), ssT, ctT, groupT.publicKey dkT, label⟩)
    deriveKeyPairG cfg.toComponentKEM groupT expand (s₀, s₁) = some ⟨ek₀, (s₀, s₁)⟩ ∧
    deriveKeyPairG cfg.toComponentKEM groupT expand (s₀', s₁) = some ⟨ek₁, (s₀', s₁)⟩ ∧
    ek₀ ≠ ek₁ ∧
    cgDecapsSharedSeed cfg.toComponentKEM groupT fmt label expand kdf (s₀, s₁) ⟨ctBad, ctT⟩ =
      some out ∧
    cgDecapsSharedSeed cfg.toComponentKEM groupT fmt label expand kdf (s₀', s₁) ⟨ctBad, ctT⟩ =
      some out ∧
    isMalSeedBindKPKWin (decapsToEncapsG cfg.toComponentKEM groupT expand)
      (cgDecapsSharedSeed cfg.toComponentKEM groupT fmt label expand kdf)
      ⟨ek₀, (s₀, s₁), ⟨ctBad, ctT⟩, ek₁, (s₀', s₁), ⟨ctBad, ctT⟩⟩ = true := by
  intro expand ek₀ ek₁ out
  exact sharedSeed_malSeedBindKPK_of_expand
    (expandDecapsKeyG cfg.toComponentKEM groupT expand)
    (ugDecapsKDFInput cfg.toComponentKEM groupT (fun inp => fmt inp.toC2PRIInput) label) kdf
    (expandDecapsKeyG_eq_some_iff.mpr
      ⟨(G₁ s₀, (G₂₃ s₁).1), (G₂₃ s₁).2, _, _, dkT, rfl, rfl, hrand, rfl⟩)
    (expandDecapsKeyG_eq_some_iff.mpr
      ⟨(G₁ s₀', (G₂₃ s₁).1), (G₂₃ s₁).2, _, _, dkT, rfl, rfl, hrand, rfl⟩)
    hdiffEK
    (ugDecapsKDFInput_reject cfg groupT (fun inp => fmt inp.toC2PRIInput) label
      (G₁ s₀) (G₂₃ s₁).1 dkT _ _ hrej₀ hDH)
    (ugDecapsKDFInput_reject cfg groupT (fun inp => fmt inp.toC2PRIInput) label
      (G₁ s₀') (G₂₃ s₁).1 dkT _ _ hrej₁ hDH)

/-- **Seeded `CK` `MALSEED-BIND-K-PK` break via split-seed `prgDagger`**. -/
theorem ckSharedSeed_splitSeedPRG_malBindKPK_break
    {S₀ S₁ D Z PK₁ SK₁ M R CT₁ Hk SS₁ PK₂ SK₂ CT₂ SS₂ SeedT L Dom K : Type}
    [DecidableEq CT₁] [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq K]
    (G₁ : S₀ → D) (G₂₃ : S₁ → Z × SeedT)
    (cfg : SeededMLKEMConfig D Z PK₁ SK₁ M R CT₁ Hk SS₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ SeedT)
    (fmt : C2PRIInput SS₁ SS₂ CT₂ PK₂ L → Dom) (label : L) (kdf : Dom → K)
    (s₀ s₀' : S₀) (s₁ : S₁)
    (hdiffEK : (cfg.deriveFromD (G₁ s₀)).1 ≠ (cfg.deriveFromD (G₁ s₀')).1)
    {ekT : PK₂} {dkT : SK₂} (hTDer : kemTrad.deriveKeyPair (G₂₃ s₁).2 = some (ekT, dkT))
    {ctBad : CT₁}
    (hrej₀ : ∀ m', cfg.pke.dec (cfg.deriveFromD (G₁ s₀)).2 ctBad = some m' →
      cfg.pke.encDet (cfg.deriveFromD (G₁ s₀)).1 m'
        (cfg.hashG (m', cfg.hashH (cfg.deriveFromD (G₁ s₀)).1)).2 ≠ ctBad)
    (hrej₁ : ∀ m', cfg.pke.dec (cfg.deriveFromD (G₁ s₀')).2 ctBad = some m' →
      cfg.pke.encDet (cfg.deriveFromD (G₁ s₀')).1 m'
        (cfg.hashG (m', cfg.hashH (cfg.deriveFromD (G₁ s₀')).1)).2 ≠ ctBad)
    {ctT : CT₂} {ssT : SS₂} (hTDec : kemTrad.decaps dkT ctT = some ssT) :
    let expand : S₀ × S₁ → Option ((D × Z) × SeedT) := fun s => some (prgDagger G₁ G₂₃ s)
    let ek₀ : HybridPublicKey PK₁ PK₂ := ⟨(cfg.deriveFromD (G₁ s₀)).1, ekT⟩
    let ek₁ : HybridPublicKey PK₁ PK₂ := ⟨(cfg.deriveFromD (G₁ s₀')).1, ekT⟩
    let out := kdf (fmt ⟨cfg.hashJ ((G₂₃ s₁).1, ctBad), ssT, ctT, ekT, label⟩)
    deriveKeyPairK cfg.toComponentKEM kemTrad expand (s₀, s₁) = some ⟨ek₀, (s₀, s₁)⟩ ∧
    deriveKeyPairK cfg.toComponentKEM kemTrad expand (s₀', s₁) = some ⟨ek₁, (s₀', s₁)⟩ ∧
    ek₀ ≠ ek₁ ∧
    ckDecapsSharedSeed cfg.toComponentKEM kemTrad fmt label expand kdf (s₀, s₁) ⟨ctBad, ctT⟩ =
      some out ∧
    ckDecapsSharedSeed cfg.toComponentKEM kemTrad fmt label expand kdf (s₀', s₁) ⟨ctBad, ctT⟩ =
      some out ∧
    isMalSeedBindKPKWin (decapsToEncapsK cfg.toComponentKEM kemTrad expand)
      (ckDecapsSharedSeed cfg.toComponentKEM kemTrad fmt label expand kdf)
      ⟨ek₀, (s₀, s₁), ⟨ctBad, ctT⟩, ek₁, (s₀', s₁), ⟨ctBad, ctT⟩⟩ = true := by
  intro expand ek₀ ek₁ out
  exact sharedSeed_malSeedBindKPK_of_expand
    (expandDecapsKeyK cfg.toComponentKEM kemTrad expand)
    (ckDecapsKDFInput cfg.toComponentKEM kemTrad fmt label) kdf
    (expandDecapsKeyK_eq_some_iff.mpr
      ⟨(G₁ s₀, (G₂₃ s₁).1), (G₂₃ s₁).2, _, _, ekT, dkT, rfl, rfl, hTDer, rfl⟩)
    (expandDecapsKeyK_eq_some_iff.mpr
      ⟨(G₁ s₀', (G₂₃ s₁).1), (G₂₃ s₁).2, _, _, ekT, dkT, rfl, rfl, hTDer, rfl⟩)
    hdiffEK
    (ckDecapsKDFInput_reject cfg kemTrad fmt label (G₁ s₀) (G₂₃ s₁).1 dkT _ ekT hrej₀ hTDec)
    (ckDecapsKDFInput_reject cfg kemTrad fmt label (G₁ s₀') (G₂₃ s₁).1 dkT _ ekT hrej₁ hTDec)

/-! ### Section 4: Expanded `CG`/`CK` Shared-`z` `MAL-BIND-K-PK` Breaks -/

private theorem expanded_malBindKPK_of_kdfInput
    {SK₁ SK₂ PK₁ PK₂ CT Dom K : Type} [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq K]
    (kdfInput : HybridSecretKey SK₁ SK₂ PK₁ PK₂ → CT → Option Dom) (kdf : Dom → K)
    {sk₀ sk₁ : HybridSecretKey SK₁ SK₂ PK₁ PK₂} {ct : CT} {d : Dom}
    (hdiff : sk₀.pkPQ ≠ sk₁.pkPQ)
    (hinp₀ : kdfInput sk₀ ct = some d) (hinp₁ : kdfInput sk₁ ct = some d) :
    let decaps := fun sk c => OracleComp.evalPure kdf (queryKDFOption (kdfInput sk c))
    sk₀.publicKey ≠ sk₁.publicKey ∧
    sk₀ ≠ sk₁ ∧
    decaps sk₀ ct = some (kdf d) ∧
    decaps sk₁ ct = some (kdf d) ∧
    isExpandedMalBindKPKWin decaps ⟨sk₀.publicKey, sk₀, ct, sk₁.publicKey, sk₁, ct⟩ = true := by
  intro decaps
  have hnePK : sk₀.publicKey ≠ sk₁.publicKey := fun h => hdiff (congrArg HybridPublicKey.pq h)
  have hneSK : sk₀ ≠ sk₁ := fun h => hdiff (congrArg HybridSecretKey.pkPQ h)
  have hd₀ : decaps sk₀ ct = some (kdf d) := by
    simp only [decaps, evalPure_queryKDFOption, hinp₀, Option.map_some]
  have hd₁ : decaps sk₁ ct = some (kdf d) := by
    simp only [decaps, evalPure_queryKDFOption, hinp₁, Option.map_some]
  exact ⟨hnePK, hneSK, hd₀, hd₁,
    isExpandedMalBindKPKWin_eq_true_iff.mpr ⟨hnePK, rfl, rfl, kdf d, hd₀, hd₁⟩⟩

/-- **Expanded `CG` shared-`z` `MAL-BIND-K-PK` break** ([ConnollyBarnesGrubbs2026], PR `#130`
commit `f66e61012992`, 4-tuple `HybridSecretKey`): even when both expanded keys `sk₀, sk₁` are
internally consistent (`ekT = groupT.publicKey dkT`, `skᵢ.pkPQ = skᵢ.skPQ.pk`) with distinct
`sk₀.publicKey ≠ sk₁.publicKey`, sharing the ML-KEM implicit-rejection secret `z` forces
`cgDecapsExpanded` to break `isExpandedMalBindKPKWin` on any rejecting `ctBad` for every `fmt`
and `kdf`. -/
theorem cgExpanded_sharedZ_malBindKPK_break
    {D Z PK₁ SK₁ M R CT₁ Hk SS₁ Elem Scalar WireElem SeedT SS₂ L Dom K : Type}
    [DecidableEq CT₁] [DecidableEq PK₁] [DecidableEq WireElem] [DecidableEq K]
    (cfg : SeededMLKEMConfig D Z PK₁ SK₁ M R CT₁ Hk SS₁)
    (groupT : NominalGroup Elem Scalar WireElem SeedT SS₂)
    (fmt : C2PRIInput SS₁ SS₂ WireElem WireElem L → Dom) (label : L) (kdf : Dom → K)
    (d₀ d₁ : D) (z : Z) (dkT : Scalar)
    (hdiffEK : (cfg.deriveFromD d₀).1 ≠ (cfg.deriveFromD d₁).1)
    {ctBad : CT₁}
    (hrej₀ : ∀ m', cfg.pke.dec (cfg.deriveFromD d₀).2 ctBad = some m' →
      cfg.pke.encDet (cfg.deriveFromD d₀).1 m'
        (cfg.hashG (m', cfg.hashH (cfg.deriveFromD d₀).1)).2 ≠ ctBad)
    (hrej₁ : ∀ m', cfg.pke.dec (cfg.deriveFromD d₁).2 ctBad = some m' →
      cfg.pke.encDet (cfg.deriveFromD d₁).1 m'
        (cfg.hashG (m', cfg.hashH (cfg.deriveFromD d₁).1)).2 ≠ ctBad)
    {ctT : WireElem} {ssT : SS₂} (hDH : groupT.dhSharedSecret ctT dkT = some ssT) :
    let ekT : WireElem := groupT.publicKey dkT
    let sk₀ : HybridSecretKey (MLKEMTransform.DecapsKey PK₁ SK₁ Hk Z) Scalar PK₁ WireElem :=
      ⟨cfg.derivedDecapsKey d₀ z, dkT, (cfg.deriveFromD d₀).1, ekT⟩
    let sk₁ : HybridSecretKey (MLKEMTransform.DecapsKey PK₁ SK₁ Hk Z) Scalar PK₁ WireElem :=
      ⟨cfg.derivedDecapsKey d₁ z, dkT, (cfg.deriveFromD d₁).1, ekT⟩
    let out := kdf (fmt ⟨cfg.hashJ (z, ctBad), ssT, ctT, ekT, label⟩)
    sk₀.publicKey ≠ sk₁.publicKey ∧
    sk₀ ≠ sk₁ ∧
    cgDecapsExpanded cfg.toComponentKEM groupT fmt label kdf sk₀ ⟨ctBad, ctT⟩ = some out ∧
    cgDecapsExpanded cfg.toComponentKEM groupT fmt label kdf sk₁ ⟨ctBad, ctT⟩ = some out ∧
    isExpandedMalBindKPKWin (cgDecapsExpanded cfg.toComponentKEM groupT fmt label kdf)
      ⟨sk₀.publicKey, sk₀, ⟨ctBad, ctT⟩, sk₁.publicKey, sk₁, ⟨ctBad, ctT⟩⟩ = true := by
  intro ekT sk₀ sk₁ out
  exact expanded_malBindKPK_of_kdfInput
    (ugDecapsKDFInput cfg.toComponentKEM groupT (fun inp => fmt inp.toC2PRIInput) label) kdf
    hdiffEK
    (ugDecapsKDFInput_reject cfg groupT (fun inp => fmt inp.toC2PRIInput) label
      d₀ z dkT _ ekT hrej₀ hDH)
    (ugDecapsKDFInput_reject cfg groupT (fun inp => fmt inp.toC2PRIInput) label
      d₁ z dkT _ ekT hrej₁ hDH)

/-- **Expanded `CK` shared-`z` `MAL-BIND-K-PK` break** ([ConnollyBarnesGrubbs2026], PR `#130`
commit `f66e61012992`, 4-tuple `HybridSecretKey`): with both 4-tuples derived consistently via
`expandDecapsKeyK` from `kemTrad.deriveKeyPair seedT = some (ekT, dkT)`, sharing `z` breaks
`isExpandedMalBindKPKWin` for every `fmt` and `kdf`. -/
theorem ckExpanded_sharedZ_malBindKPK_break
    {D Z PK₁ SK₁ M R CT₁ Hk SS₁ PK₂ SK₂ CT₂ SS₂ SeedT L Dom K : Type}
    [DecidableEq CT₁] [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq K]
    (cfg : SeededMLKEMConfig D Z PK₁ SK₁ M R CT₁ Hk SS₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ SeedT)
    (fmt : C2PRIInput SS₁ SS₂ CT₂ PK₂ L → Dom) (label : L) (kdf : Dom → K)
    (d₀ d₁ : D) (z : Z) (seedT : SeedT) {ekT : PK₂} {dkT : SK₂}
    (hTDer : kemTrad.deriveKeyPair seedT = some (ekT, dkT))
    (hdiffEK : (cfg.deriveFromD d₀).1 ≠ (cfg.deriveFromD d₁).1)
    {ctBad : CT₁}
    (hrej₀ : ∀ m', cfg.pke.dec (cfg.deriveFromD d₀).2 ctBad = some m' →
      cfg.pke.encDet (cfg.deriveFromD d₀).1 m'
        (cfg.hashG (m', cfg.hashH (cfg.deriveFromD d₀).1)).2 ≠ ctBad)
    (hrej₁ : ∀ m', cfg.pke.dec (cfg.deriveFromD d₁).2 ctBad = some m' →
      cfg.pke.encDet (cfg.deriveFromD d₁).1 m'
        (cfg.hashG (m', cfg.hashH (cfg.deriveFromD d₁).1)).2 ≠ ctBad)
    {ctT : CT₂} {ssT : SS₂} (hTDec : kemTrad.decaps dkT ctT = some ssT) :
    let sk₀ : HybridSecretKey (MLKEMTransform.DecapsKey PK₁ SK₁ Hk Z) SK₂ PK₁ PK₂ :=
      ⟨cfg.derivedDecapsKey d₀ z, dkT, (cfg.deriveFromD d₀).1, ekT⟩
    let sk₁ : HybridSecretKey (MLKEMTransform.DecapsKey PK₁ SK₁ Hk Z) SK₂ PK₁ PK₂ :=
      ⟨cfg.derivedDecapsKey d₁ z, dkT, (cfg.deriveFromD d₁).1, ekT⟩
    let out := kdf (fmt ⟨cfg.hashJ (z, ctBad), ssT, ctT, ekT, label⟩)
    expandDecapsKeyK cfg.toComponentKEM kemTrad some ((d₀, z), seedT) = some sk₀ ∧
    expandDecapsKeyK cfg.toComponentKEM kemTrad some ((d₁, z), seedT) = some sk₁ ∧
    sk₀.publicKey ≠ sk₁.publicKey ∧
    sk₀ ≠ sk₁ ∧
    ckDecapsExpanded cfg.toComponentKEM kemTrad fmt label kdf sk₀ ⟨ctBad, ctT⟩ = some out ∧
    ckDecapsExpanded cfg.toComponentKEM kemTrad fmt label kdf sk₁ ⟨ctBad, ctT⟩ = some out ∧
    isExpandedMalBindKPKWin (ckDecapsExpanded cfg.toComponentKEM kemTrad fmt label kdf)
      ⟨sk₀.publicKey, sk₀, ⟨ctBad, ctT⟩, sk₁.publicKey, sk₁, ⟨ctBad, ctT⟩⟩ = true := by
  intro sk₀ sk₁ out
  refine ⟨expandDecapsKeyK_eq_some_iff.mpr
      ⟨(d₀, z), seedT, _, _, ekT, dkT, rfl, rfl, hTDer, rfl⟩,
    expandDecapsKeyK_eq_some_iff.mpr
      ⟨(d₁, z), seedT, _, _, ekT, dkT, rfl, rfl, hTDer, rfl⟩, ?_⟩
  exact expanded_malBindKPK_of_kdfInput
    (ckDecapsKDFInput cfg.toComponentKEM kemTrad fmt label) kdf hdiffEK
    (ckDecapsKDFInput_reject cfg kemTrad fmt label d₀ z dkT _ ekT hrej₀ hTDec)
    (ckDecapsKDFInput_reject cfg kemTrad fmt label d₁ z dkT _ ekT hrej₁ hTDec)

/-! ### Section 5: Expanded `UG`/`UK` Unchecked Cached-`pkPQ` Consistency Hazards -/

private theorem mismatchedCachedPK_collision_of_decaps
    {PK₁ SK₁ Hk Z SK₂ PK₂ CT K : Type}
    (decaps : HybridSecretKey (MLKEMTransform.DecapsKey PK₁ SK₁ Hk Z) SK₂ PK₁ PK₂ → CT → Option K)
    {dkPQ₀ dkPQ₁ : MLKEMTransform.DecapsKey PK₁ SK₁ Hk Z} {dkT : SK₂} {ekT : PK₂} {ct : CT}
    {out : K}
    (hdiff : dkPQ₀.pk ≠ dkPQ₁.pk)
    (hd₀ : decaps ⟨dkPQ₀, dkT, dkPQ₀.pk, ekT⟩ ct = some out)
    (hd₁ : decaps ⟨dkPQ₁, dkT, dkPQ₀.pk, ekT⟩ ct = some out) :
    let ek₀ : HybridPublicKey PK₁ PK₂ := ⟨dkPQ₀.pk, ekT⟩
    let ek₁ : HybridPublicKey PK₁ PK₂ := ⟨dkPQ₁.pk, ekT⟩
    let sk₀ : HybridSecretKey (MLKEMTransform.DecapsKey PK₁ SK₁ Hk Z) SK₂ PK₁ PK₂ :=
      ⟨dkPQ₀, dkT, dkPQ₀.pk, ekT⟩
    let sk₁ : HybridSecretKey (MLKEMTransform.DecapsKey PK₁ SK₁ Hk Z) SK₂ PK₁ PK₂ :=
      ⟨dkPQ₁, dkT, dkPQ₀.pk, ekT⟩
    ek₀ ≠ ek₁ ∧
    sk₀ ≠ sk₁ ∧
    sk₁.skPQ.pk = ek₁.pq ∧
    sk₁.pkPQ = ek₀.pq ∧
    sk₁.publicKey ≠ ek₁ ∧
    decaps sk₀ ct = some out ∧
    decaps sk₁ ct = some out :=
  ⟨fun h => hdiff (congrArg HybridPublicKey.pq h),
    fun h => hdiff (congrArg (fun s => s.skPQ.pk) h),
    rfl, rfl, fun h => hdiff (congrArg HybridPublicKey.pq h), hd₀, hd₁⟩

/-- **Expanded `UG` unchecked cached-`pkPQ` consistency hazard**: because `ugDecapsExpanded`
hashes the cached `sk.pkPQ` field without checking `sk.pkPQ = sk.skPQ.pk`, an inconsistent key
`sk₁` with `sk₁.skPQ.pk = ek₁.pq`, `sk₁.pkPQ = ek₀.pq`, and `sk₁.publicKey ≠ ek₁` collides with
`sk₀` (`sk₀ ≠ sk₁`) on any rejecting `ctBad` for every `fmt` and `kdf`. By
`ugExpanded_not_expandedMalBindKPKWin_of_injective`, this collision is strictly a cached-key
consistency hazard (`sk₁.publicKey ≠ ek₁`) rather than a win of `isExpandedMalBindKPKWin`. -/
theorem ugExpanded_mismatchedCachedPK_collision
    {D Z PK₁ SK₁ M R CT₁ Hk SS₁ Elem Scalar WireElem SeedT SS₂ L Dom K : Type}
    [DecidableEq CT₁]
    (cfg : SeededMLKEMConfig D Z PK₁ SK₁ M R CT₁ Hk SS₁)
    (groupT : NominalGroup Elem Scalar WireElem SeedT SS₂)
    (fmt : QSFInput SS₁ SS₂ CT₁ WireElem PK₁ WireElem L → Dom) (label : L) (kdf : Dom → K)
    (d₀ d₁ : D) (z : Z) (dkT : Scalar)
    (hdiffEK : (cfg.deriveFromD d₀).1 ≠ (cfg.deriveFromD d₁).1)
    {ctBad : CT₁}
    (hrej₀ : ∀ m', cfg.pke.dec (cfg.deriveFromD d₀).2 ctBad = some m' →
      cfg.pke.encDet (cfg.deriveFromD d₀).1 m'
        (cfg.hashG (m', cfg.hashH (cfg.deriveFromD d₀).1)).2 ≠ ctBad)
    (hrej₁ : ∀ m', cfg.pke.dec (cfg.deriveFromD d₁).2 ctBad = some m' →
      cfg.pke.encDet (cfg.deriveFromD d₁).1 m'
        (cfg.hashG (m', cfg.hashH (cfg.deriveFromD d₁).1)).2 ≠ ctBad)
    {ctT : WireElem} {ssT : SS₂} (hDH : groupT.dhSharedSecret ctT dkT = some ssT) :
    let ekT : WireElem := groupT.publicKey dkT
    let ek₀ : HybridPublicKey PK₁ WireElem := ⟨(cfg.deriveFromD d₀).1, ekT⟩
    let ek₁ : HybridPublicKey PK₁ WireElem := ⟨(cfg.deriveFromD d₁).1, ekT⟩
    let sk₀ : HybridSecretKey (MLKEMTransform.DecapsKey PK₁ SK₁ Hk Z) Scalar PK₁ WireElem :=
      ⟨cfg.derivedDecapsKey d₀ z, dkT, (cfg.deriveFromD d₀).1, ekT⟩
    let sk₁ : HybridSecretKey (MLKEMTransform.DecapsKey PK₁ SK₁ Hk Z) Scalar PK₁ WireElem :=
      ⟨cfg.derivedDecapsKey d₁ z, dkT, (cfg.deriveFromD d₀).1, ekT⟩
    let out := kdf (fmt ⟨cfg.hashJ (z, ctBad), ssT, ctBad, ctT, (cfg.deriveFromD d₀).1, ekT, label⟩)
    ek₀ ≠ ek₁ ∧
    sk₀ ≠ sk₁ ∧
    sk₁.skPQ.pk = ek₁.pq ∧
    sk₁.pkPQ = ek₀.pq ∧
    sk₁.publicKey ≠ ek₁ ∧
    ugDecapsExpanded cfg.toComponentKEM groupT fmt label kdf sk₀ ⟨ctBad, ctT⟩ = some out ∧
    ugDecapsExpanded cfg.toComponentKEM groupT fmt label kdf sk₁ ⟨ctBad, ctT⟩ = some out := by
  intro ekT ek₀ ek₁ sk₀ sk₁ out
  exact mismatchedCachedPK_collision_of_decaps
    (ugDecapsExpanded cfg.toComponentKEM groupT fmt label kdf)
    (dkPQ₀ := cfg.derivedDecapsKey d₀ z) (dkPQ₁ := cfg.derivedDecapsKey d₁ z) hdiffEK
    (by
      simp only [ugDecapsExpanded, ugDecapsExpandedOracle, evalPure_queryKDFOption,
        ugDecapsKDFInput_reject cfg groupT fmt label d₀ z dkT _ ekT hrej₀ hDH, Option.map_some, out]
      rfl)
    (by
      simp only [ugDecapsExpanded, ugDecapsExpandedOracle, evalPure_queryKDFOption,
        ugDecapsKDFInput_reject cfg groupT fmt label d₁ z dkT _ ekT hrej₁ hDH, Option.map_some, out]
      rfl)

/-- **Expanded `UK` (`qsfHybridKEM`) unchecked cached-`pkPQ` consistency hazard**: the same
unchecked cached-`pkPQ` mismatch (`sk₁.skPQ.pk = ek₁.pq`, `sk₁.pkPQ = ek₀.pq`,
`sk₁.publicKey ≠ ek₁`) causes `Core.qsfHybridKEM` decapsulation to collide on genuinely distinct
`sk₀ ≠ sk₁` for every combiner `combine`. By `qsfHybridKEM_not_expandedMalBindKPKWin_of_injective`,
this is a cached-key consistency hazard rather than a win of `isExpandedMalBindKPKWin`. -/
theorem qsfHybridKEM_mismatchedCachedPK_collision
    {D Z PK₁ SK₁ M R CT₁ Hk SS₁ PK₂ SK₂ CT₂ SS₂ L K : Type}
    [DecidableEq CT₁]
    (cfg : SeededMLKEMConfig D Z PK₁ SK₁ M R CT₁ Hk SS₁)
    (kemTrad : KEM PK₂ SK₂ CT₂ SS₂)
    (combine : QSFInput SS₁ SS₂ CT₁ CT₂ PK₁ PK₂ L → K) (label : L)
    (d₀ d₁ : D) (z : Z) (dkT : SK₂) (ekT : PK₂)
    (hdiffEK : (cfg.deriveFromD d₀).1 ≠ (cfg.deriveFromD d₁).1)
    {ctBad : CT₁}
    (hrej₀ : ∀ m', cfg.pke.dec (cfg.deriveFromD d₀).2 ctBad = some m' →
      cfg.pke.encDet (cfg.deriveFromD d₀).1 m'
        (cfg.hashG (m', cfg.hashH (cfg.deriveFromD d₀).1)).2 ≠ ctBad)
    (hrej₁ : ∀ m', cfg.pke.dec (cfg.deriveFromD d₁).2 ctBad = some m' →
      cfg.pke.encDet (cfg.deriveFromD d₁).1 m'
        (cfg.hashG (m', cfg.hashH (cfg.deriveFromD d₁).1)).2 ≠ ctBad)
    {ctT : CT₂} {ssT : SS₂} (hTDec : kemTrad.decaps dkT ctT = some ssT) :
    let kemPQ : KEM PK₁ (MLKEMTransform.DecapsKey PK₁ SK₁ Hk Z) CT₁ SS₁ :=
      mlkemTransformKEM cfg.pke cfg.sampleMsg (Prod.snd <$> cfg.sampleSeed)
        cfg.hashG cfg.hashH cfg.hashJ
    let ek₀ : HybridPublicKey PK₁ PK₂ := ⟨(cfg.deriveFromD d₀).1, ekT⟩
    let ek₁ : HybridPublicKey PK₁ PK₂ := ⟨(cfg.deriveFromD d₁).1, ekT⟩
    let sk₀ : HybridSecretKey (MLKEMTransform.DecapsKey PK₁ SK₁ Hk Z) SK₂ PK₁ PK₂ :=
      ⟨cfg.derivedDecapsKey d₀ z, dkT, (cfg.deriveFromD d₀).1, ekT⟩
    let sk₁ : HybridSecretKey (MLKEMTransform.DecapsKey PK₁ SK₁ Hk Z) SK₂ PK₁ PK₂ :=
      ⟨cfg.derivedDecapsKey d₁ z, dkT, (cfg.deriveFromD d₀).1, ekT⟩
    let out := combine ⟨cfg.hashJ (z, ctBad), ssT, ctBad, ctT, (cfg.deriveFromD d₀).1, ekT, label⟩
    ek₀ ≠ ek₁ ∧
    sk₀ ≠ sk₁ ∧
    sk₁.skPQ.pk = ek₁.pq ∧
    sk₁.pkPQ = ek₀.pq ∧
    sk₁.publicKey ≠ ek₁ ∧
    (qsfHybridKEM kemPQ kemTrad combine label).decaps sk₀ ⟨ctBad, ctT⟩ = some out ∧
    (qsfHybridKEM kemPQ kemTrad combine label).decaps sk₁ ⟨ctBad, ctT⟩ = some out := by
  intro kemPQ ek₀ ek₁ sk₀ sk₁ out
  have hdec (d : D)
      (hrej : ∀ m', cfg.pke.dec (cfg.deriveFromD d).2 ctBad = some m' →
        cfg.pke.encDet (cfg.deriveFromD d).1 m'
          (cfg.hashG (m', cfg.hashH (cfg.deriveFromD d).1)).2 ≠ ctBad) :
      (qsfHybridKEM kemPQ kemTrad combine label).decaps
        ⟨cfg.derivedDecapsKey d z, dkT, (cfg.deriveFromD d₀).1, ekT⟩ ⟨ctBad, ctT⟩ = some out := by
    have hdecPQ := MLKEMTransform.decapsWith_of_reencrypt_ne cfg.pke cfg.hashG cfg.hashJ
      (cfg.derivedDecapsKey d z) ctBad hrej
    simp only [qsfHybridKEM, kemPQ, mlkemTransformKEM, hdecPQ, hTDec]
    rfl
  exact mismatchedCachedPK_collision_of_decaps
    (qsfHybridKEM kemPQ kemTrad combine label).decaps
    (dkPQ₀ := cfg.derivedDecapsKey d₀ z) (dkPQ₁ := cfg.derivedDecapsKey d₁ z)
    hdiffEK (hdec d₀ hrej₀) (hdec d₁ hrej₁)

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

private def witnessFOPKE : ExplicitCoinPKE Bool Bool Bool Unit (Fin 3) where
  keyGen := pure (false, false)
  sampleCoins := pure ()
  encDet pk _ _ := if pk then 1 else 0
  dec _ _ := some false

private def witnessMLKEMCfg :
    SeededMLKEMConfig Bool Bool Bool Bool Bool Unit (Fin 3) Bool Bool where
  pke := witnessFOPKE
  deriveFromD d := (d, d)
  hashH pk := pk
  hashG p := (p.1, ())
  hashJ p := p.1 ^^ (p.2 == 2)
  sampleSeed := pure (false, false)
  sampleMsg := pure false

private def witnessUnitGroup : NominalGroup Unit Unit Unit Bool Bool where
  generator := ()
  serializeElement _ := ()
  deserializeElement _ := some ()
  expElem _ _ := ()
  randomScalar _ := some ()
  sampleSeed := pure false
  sampleScalar := pure ()
  elementToSharedSecret _ := some true
  validScalar _ := True

private def witnessBoolTradKEM : ComponentKEM Bool Bool Bool Bool Bool where
  generateKeyPair := pure (some (true, true))
  deriveKeyPair s := some (s, s)
  encaps ek := pure (some (ek, ek))
  decaps _ ct := some ct

private def witnessBoolKEM : KEM Bool Bool Bool Bool where
  keyGen := pure (true, true)
  encaps ek := pure (ek, ek)
  decaps _ ct := some ct

private theorem witnessMLKEMCfg_reject (d : Bool) :
    ∀ m' : Bool, witnessMLKEMCfg.pke.dec d 2 = some m' →
      witnessMLKEMCfg.pke.encDet d m' (witnessMLKEMCfg.hashG (m', d)).2 ≠ 2 := by
  cases d <;> decide

private example :
    let G₁ : PRG.Generator Bool Bool := ⟨id⟩
    let G₂₃ : PRG.Generator Bool (Bool × Bool) := ⟨fun b => (b, b)⟩
    let A : PRG.Adversary ((Bool × Bool) × Bool) := fun p => pure (decide (p.1.2 = p.2))
    let expand : Bool × Bool → Option ((Bool × Bool) × Bool) :=
      fun s => some (prgDagger id (fun b => (b, b)) s)
    -- 1. SeededMLKEMConfig adapter properties: DeriveKeyPairDistEq and ComponentKEM.Correct
    DeriveKeyPairDistEq witnessMLKEMCfg.toComponentKEM witnessMLKEMCfg.sampleSeed ∧
    witnessMLKEMCfg.toComponentKEM.Correct ∧
    -- 2. Finite-PRG 2-step hybrid bound for prgDaggerGen
    (prgDaggerGen G₁ G₂₃).advantage A ≤
      G₁.advantage (prgDaggerLeftRed G₂₃ A) + G₂₃.advantage (prgDaggerRightRed A) ∧
    -- 3. Seeded CG and CK MALSEED-BIND-K-PK breaks via prgDagger (key-bound predicate)
    isMalSeedBindKPKWin (decapsToEncapsG witnessMLKEMCfg.toComponentKEM witnessUnitGroup expand)
      (cgDecapsSharedSeed witnessMLKEMCfg.toComponentKEM witnessUnitGroup id () expand id)
      ⟨⟨false, ()⟩, (false, true), ⟨2, ()⟩, ⟨true, ()⟩, (true, true), ⟨2, ()⟩⟩ = true ∧
    isMalSeedBindKPKWin (decapsToEncapsK witnessMLKEMCfg.toComponentKEM witnessBoolTradKEM expand)
      (ckDecapsSharedSeed witnessMLKEMCfg.toComponentKEM witnessBoolTradKEM id () expand id)
      ⟨⟨false, true⟩, (false, true), ⟨2, true⟩, ⟨true, true⟩, (true, true), ⟨2, true⟩⟩ = true ∧
    -- 4. Expanded CG and CK shared-z MAL-BIND-K-PK breaks (internally consistent 4-tuples)
    isExpandedMalBindKPKWin
      (cgDecapsExpanded witnessMLKEMCfg.toComponentKEM witnessUnitGroup id () id)
      ⟨⟨false, ()⟩, ⟨⟨false, false, false, true⟩, (), false, ()⟩, ⟨2, ()⟩,
       ⟨true, ()⟩, ⟨⟨true, true, true, true⟩, (), true, ()⟩, ⟨2, ()⟩⟩ = true ∧
    isExpandedMalBindKPKWin
      (ckDecapsExpanded witnessMLKEMCfg.toComponentKEM witnessBoolTradKEM id () id)
      ⟨⟨false, true⟩, ⟨⟨false, false, false, true⟩, true, false, true⟩, ⟨2, true⟩,
       ⟨true, true⟩, ⟨⟨true, true, true, true⟩, true, true, true⟩, ⟨2, true⟩⟩ = true := by
  intro G₁ G₂₃ A expand
  have hCorr : witnessMLKEMCfg.toComponentKEM.Correct :=
    witnessMLKEMCfg.toComponentKEM_correct fun d m hm => by
      simp only [witnessMLKEMCfg, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm
      subst hm
      rfl
  obtain ⟨_, _, _, _, _, hCGSeed⟩ := cgSharedSeed_splitSeedPRG_malBindKPK_break id (fun b => (b, b))
    witnessMLKEMCfg witnessUnitGroup id () id false true true (by decide) rfl
    (witnessMLKEMCfg_reject false) (witnessMLKEMCfg_reject true) rfl
  obtain ⟨_, _, _, _, _, hCKSeed⟩ := ckSharedSeed_splitSeedPRG_malBindKPK_break id (fun b => (b, b))
    witnessMLKEMCfg witnessBoolTradKEM id () id false true true (by decide) rfl
    (witnessMLKEMCfg_reject false) (witnessMLKEMCfg_reject true) rfl
  obtain ⟨_, _, _, _, hCGExp⟩ := cgExpanded_sharedZ_malBindKPK_break witnessMLKEMCfg
    witnessUnitGroup id () id false true true () (by decide)
    (witnessMLKEMCfg_reject false) (witnessMLKEMCfg_reject true) rfl
  obtain ⟨_, _, _, _, _, _, hCKExp⟩ := ckExpanded_sharedZ_malBindKPK_break witnessMLKEMCfg
    witnessBoolTradKEM id () id false true true true rfl (by decide)
    (witnessMLKEMCfg_reject false) (witnessMLKEMCfg_reject true) rfl
  exact ⟨rfl, hCorr,
    advantage_prgDaggerGen_le G₁ G₂₃ A, hCGSeed, hCKSeed, hCGExp, hCKExp⟩

private example :
    let expand : Bool × Bool → Option ((Bool × Bool) × Bool) :=
      fun s => some (prgDagger id (fun b => (b, b)) s)
    let kemPQ : KEM Bool (MLKEMTransform.DecapsKey Bool Bool Bool Bool) (Fin 3) Bool :=
      mlkemTransformKEM witnessMLKEMCfg.pke witnessMLKEMCfg.sampleMsg
        (Prod.snd <$> witnessMLKEMCfg.sampleSeed) witnessMLKEMCfg.hashG witnessMLKEMCfg.hashH
        witnessMLKEMCfg.hashJ
    let skUG₀ : HybridSecretKey (MLKEMTransform.DecapsKey Bool Bool Bool Bool) Unit Bool Unit :=
      ⟨⟨false, false, false, true⟩, (), false, ()⟩
    let skUG₁ : HybridSecretKey (MLKEMTransform.DecapsKey Bool Bool Bool Bool) Unit Bool Unit :=
      ⟨⟨true, true, true, true⟩, (), false, ()⟩
    let skUK₀ : HybridSecretKey (MLKEMTransform.DecapsKey Bool Bool Bool Bool) Bool Bool Bool :=
      ⟨⟨false, false, false, true⟩, true, false, true⟩
    let skUK₁ : HybridSecretKey (MLKEMTransform.DecapsKey Bool Bool Bool Bool) Bool Bool Bool :=
      ⟨⟨true, true, true, true⟩, true, false, true⟩
    -- 1. Positive non-vacuity: injective UG/UK make key-bound winning predicates universally false
    (∀ claim, isMalSeedBindKPKWin
      (decapsToEncapsG witnessMLKEMCfg.toComponentKEM witnessUnitGroup expand)
      (ugDecapsSharedSeed witnessMLKEMCfg.toComponentKEM witnessUnitGroup id () expand id)
      claim = false) ∧
    (∀ claim, isExpandedMalBindKPKWin
      (ugDecapsExpanded witnessMLKEMCfg.toComponentKEM witnessUnitGroup id () id) claim = false) ∧
    (∀ claim, isExpandedMalBindKPKWin
      (qsfHybridKEM kemPQ witnessBoolKEM id ()).decaps claim = false) ∧
    -- 2. Expanded UG and UK mismatched cached-pkPQ consistency hazards (`sk₁.publicKey ≠ ek₁`)
    (skUG₀ ≠ skUG₁ ∧ skUG₁.skPQ.pk = true ∧ skUG₁.pkPQ = false ∧
      skUG₁.publicKey ≠ ⟨true, ()⟩ ∧
      (ugDecapsExpanded witnessMLKEMCfg.toComponentKEM witnessUnitGroup id () id
        skUG₀ ⟨2, ()⟩).isSome ∧
      ugDecapsExpanded witnessMLKEMCfg.toComponentKEM witnessUnitGroup id () id skUG₀ ⟨2, ()⟩ =
        ugDecapsExpanded witnessMLKEMCfg.toComponentKEM witnessUnitGroup id () id skUG₁ ⟨2, ()⟩) ∧
    (skUK₀ ≠ skUK₁ ∧ skUK₁.skPQ.pk = true ∧ skUK₁.pkPQ = false ∧
      skUK₁.publicKey ≠ ⟨true, true⟩ ∧
      ((qsfHybridKEM kemPQ witnessBoolKEM id ()).decaps skUK₀ ⟨2, true⟩).isSome ∧
      (qsfHybridKEM kemPQ witnessBoolKEM id ()).decaps skUK₀ ⟨2, true⟩ =
        (qsfHybridKEM kemPQ witnessBoolKEM id ()).decaps skUK₁ ⟨2, true⟩) := by
  intro expand kemPQ skUG₀ skUG₁ skUK₀ skUK₁
  obtain ⟨_, hneUG, hpkUG, hcacheUG, hpubUG, hdUG₀, hdUG₁⟩ :=
    ugExpanded_mismatchedCachedPK_collision witnessMLKEMCfg witnessUnitGroup id () id
      false true true () (by decide)
      (witnessMLKEMCfg_reject false) (witnessMLKEMCfg_reject true) rfl
  obtain ⟨_, hneUK, hpkUK, hcacheUK, hpubUK, hdUK₀, hdUK₁⟩ :=
    qsfHybridKEM_mismatchedCachedPK_collision witnessMLKEMCfg witnessBoolKEM id ()
      false true true true true (ctT := true) (by decide)
      (witnessMLKEMCfg_reject false) (witnessMLKEMCfg_reject true) rfl
  exact ⟨fun c => ugSharedSeed_not_malSeedBindKPKWin_of_injective
      witnessMLKEMCfg.toComponentKEM witnessUnitGroup id () expand id Function.injective_id c,
    fun c => ugExpanded_not_expandedMalBindKPKWin_of_injective
      witnessMLKEMCfg.toComponentKEM witnessUnitGroup id () id Function.injective_id c,
    fun c => qsfHybridKEM_not_expandedMalBindKPKWin_of_injective
      kemPQ witnessBoolKEM id () Function.injective_id c,
    ⟨hneUG, hpkUG, hcacheUG, hpubUG, Option.isSome_iff_exists.mpr ⟨_, hdUG₀⟩,
      hdUG₀.trans hdUG₁.symm⟩,
    ⟨hneUK, hpkUK, hcacheUK, hpubUK, Option.isSome_iff_exists.mpr ⟨_, hdUK₀⟩,
      hdUK₀.trans hdUK₁.symm⟩⟩

end NonVacuity

end Cslib.Crypto.Protocols.KEM.HybridCombiner
