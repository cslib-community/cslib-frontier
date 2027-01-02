/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Binding
public import CslibFrontier.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OptionBind
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Standard-Model `SAMEKEY` (`LEAK-BIND-K-CT`) Impossibility Separation for Seeded `CG` and `CK`

Complements `CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Binding` and `Frameworks` for the
hybrid PQ/T KEM frameworks of [ConnollyBarnesGrubbs2026] (`draft-irtf-cfrg-hybrid-kems`, commit
`7f5e2c605c22` and PR `#130` commit `f66e61012992`, Sections 5.1–5.6, 6.1.4, and 6.4.2).

Explains mathematically why `Binding` proved standard-model shared-seed binding for `UG`
(`ugSharedSeed_leakBindKCT_of_collisionResistant`) but modeled `PRG` as a programmable random oracle
for shared-seed `CG`/`CK` (`cgSharedSeed_prgROM_leakBindKCT`, `ckSharedSeed_prgROM_leakBindKCT`).
Given any byte-level PRG `G` (including any bit-string `Cslib.Crypto.PseudorandomGenerator` adapted
via `bytePRGOfWord`) and any seed-keyed PQ `ByteKEMFamily` `pq` with `8 * m n + n ≤ 8 * nSeedPQ`:
* `prgStarBytes G m n seed := G n (seed.take (m n))` ignores the trailing `k n` bytes of an
  `(m n + k n)`-byte seed, preserving polynomial-time computability
  (`computableInPolyTime_prgStarBytes`), exact output length (`length_prgStarBytes`), exact
  `sampleBytes` output law (`map_prgStarBytes_sampleBytes`), and computational indistinguishability
  from uniform output bytes (`computationallyIndistinguishable_prgStarBytes`).
* `kemPQStarByte` adds a single-PRG-call PPT witness-checking trapdoor branch (`tag = 0x01`) that
  is unreachable off `Im(G₁)` (`kemPQStarByte_trapdoor_none_of_not_mem_image`, image-hit mass
  `≤ 2^(8 * m n) / 2^(8 * nSeed)` via `prob_sampleBytes_mem_image_le`), preserving
  `ComponentKEM.Correct`, `ByteKEMFamily.WellFormed`, `ByteKEMFamily.IsSeedKeyed`,
  `ByteKEMFamily.Efficient`, `ByteKEMFamily.LeakBindKCT`, and `ByteKEMFamily.LeakBindKPK`.
* Yet standard-model shared-seed `CG` and `CK` instantiated with `(prgStarBytes G m, kemPQStarByte)`
  break `SAMEKEY` `LEAK-BIND-K-CT` with probability `1` against an explicit uniform strict-PPT
  adversary for every keyed KDF `H` (including every `CollisionResistant H`), directly on both
  `keyedLeakBindKCTGame` (`cgSharedSeed_standardModel_sameKey_separation`,
  `ckSharedSeed_standardModel_sameKey_separation`) and wire-byte `Frameworks.cgByteKEM` /
  `Frameworks.ckByteKEM`.

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.c2priSharedSeedKeyGen`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.c2priSharedSeedDecKDF`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.cgSharedSeedDecKDF`: standard-model shared-seed `CK`
  key generator and shared-seed `CK`/`CG` decapsulation KDF-input extractors (reusing
  `Binding.ugSharedSeedKeyGen` for `CG` key generation).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.prgStarBytes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.bytePRGOfWord`: byte-level seed-padding PRG transform
  and `PseudorandomGenerator` byte adapter.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.kemPQStarByte`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.kemPQStarToBaseKCT`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.kemPQStarToBaseKPK`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.sameKeyTrapdoorPair`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.sameKeyTrapdoorCGAdv`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.sameKeyTrapdoorCKAdv`: witness-checking trapdoor PQ
  KEM, binding reductions to the base PQ KEM, and uniform strict-PPT `SAMEKEY` attackers.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.computableInPolyTime_prgStarBytes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.length_prgStarBytes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.map_prgStarBytes_sampleBytes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.computationallyIndistinguishable_prgStarBytes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.computableInPolyTime_bytePRGOfWord`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.length_bytePRGOfWord`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.computationallyIndistinguishable_bytePRGOfWord`:
  polynomial-time, exact-length, and PRG-indistinguishability preservation for `prgStarBytes` and
  its bridge from `Cslib.Crypto.PseudorandomGenerator`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.kemPQStarByte_correct`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.kemPQStarByte_wellFormed`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.kemPQStarByte_isSeedKeyed`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.kemPQStarByte_efficient`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.kemPQStarByte_trapdoor_none_of_not_mem_image`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPTOn_kemPQStarToBaseKCT`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPTOn_kemPQStarToBaseKPK`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.succProbability_leakBindKCTGame_kemPQStarByte_le`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.kemPQStarByte_leakBindKCT`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.succProbability_leakBindKPKGame_kemPQStarByte_le`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.kemPQStarByte_leakBindKPK`: full correctness,
  efficiency, off-image unreachability, and `LEAK-BIND-K-CT`/`LEAK-BIND-K-PK` preservation for
  `kemPQStarByte`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.cgByteKEM_sameKey_trapdoor_collision`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckByteKEM_sameKey_trapdoor_collision`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPTOn_sameKeyTrapdoorCGAdv`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.succProbability_cgSharedSeed_sameKey_trapdoor_eq_one`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.not_cgSharedSeed_standardModel_leakBindKCT`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.cgSharedSeed_standardModel_sameKey_separation`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPTOn_sameKeyTrapdoorCKAdv`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.succProbability_ckSharedSeed_sameKey_trapdoor_eq_one`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.not_ckSharedSeed_standardModel_leakBindKCT`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckSharedSeed_standardModel_sameKey_separation`:
  wire-byte collisions, probability-1 `SAMEKEY` breaks, and joint standard-model impossibility
  separations for seeded `CG` and `CK`.

## References

* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 5.1–5.6, 6.1.4, and 6.4.2 (`7f5e2c605c22`,
  PR `#130` `f66e61012992`).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 3.1.
* C. Cremers, A. Dax, N. Medinger, *Keeping Up with the KEMs: Stronger Security Notions for KEMs
  and Automated Analysis of KEM-based Protocols* (ACM CCS 2024).
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: Standard-Model Shared-Seed `CG`/`CK` Combiner Definitions -/

/-- Standard-model shared-seed `CK` key generator sampling a `seedLen n`-byte hybrid seed and
expanding it via a concrete `prg` (counterpart to `ugSharedSeedKeyGen`). -/
@[expose] noncomputable def c2priSharedSeedKeyGen (pq T : ByteKEMFamily)
    (prg : ℕ → List Byte → List Byte) (seedLen : ℕ → ℕ) (n : ℕ) :
    ProbComp (Option (List Byte × List Byte)) := do
  let seed ← sampleBytes (seedLen n)
  return (expandFromPRGBits pq (fun n => (T.sizes n).nSeed) (fun n => (T.kem n).deriveKeyPair) n
    (encByteList (prg n seed))).map fun p => (p.1, seed)

/-- Standard-model shared-seed `CK` KDF-input extraction re-expanding `seed` via `prg` on
decapsulation (counterpart to `ugSharedSeedDecKDF`). -/
@[expose] def c2priSharedSeedDecKDF (pq T : ByteKEMFamily) (prg : ℕ → List Byte → List Byte)
    (label : ℕ → List Byte) (n : ℕ) (seed ct : List Byte) : Option (List Byte) :=
  (expandFromPRGBits pq (fun n => (T.sizes n).nSeed) (fun n => (T.kem n).deriveKeyPair) n
    (encByteList (prg n seed))).bind fun p => c2priExpandedDecKDF pq T label n p.2 ct

/-- Standard-model shared-seed `CG` KDF-input extraction re-expanding `seed` via `prg` on
decapsulation (paired with `Binding.ugSharedSeedKeyGen`). -/
@[expose] def cgSharedSeedDecKDF (pq : ByteKEMFamily) (grp : ByteNominalGroupFamily)
    (prg : ℕ → List Byte → List Byte) (label : ℕ → List Byte) (n : ℕ) (seed ct : List Byte) :
    Option (List Byte) :=
  (expandFromPRGBits pq (fun n => (grp.sizes n).nSeed) grp.deriveKey n
    (encByteList (prg n seed))).bind fun p => cgExpandedDecKDF pq grp label n p.2 ct

/-! ### Section 2: Byte-Level Seed-Padding PRG (`prgStarBytes`) and PRG Bridge -/

/-- Byte-level seed-padding PRG `prgStarBytes G m n seed := G n (seed.take (m n))`, ignoring the
trailing bytes after prefix length `m n`. -/
@[expose] def prgStarBytes (G : ℕ → List Byte → List Byte) (m : ℕ → ℕ) (n : ℕ)
    (seed : List Byte) : List Byte :=
  G n (seed.take (m n))

/-- `prgStarBytes G m` is uniform polynomial-time whenever `G` and the prefix schedule `m` are. -/
theorem computableInPolyTime_prgStarBytes {G : ℕ → List Byte → List Byte} {m : ℕ → ℕ}
    (hG : ComputableInPolyTime (fun p : ℕ × List Byte => G p.1 p.2) encUnaryBytes encByteList)
    (hm : ComputableInPolyTime m encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Byte => prgStarBytes G m p.1 p.2)
      encUnaryBytes encByteList :=
  hG.comp (g := fun p : ℕ × List Byte => (p.1, p.2.take (m p.1))) (by polytime)

/-- `prgStarBytes G m n` preserves exact output length `outLen n` on `(m n + k n)`-byte seeds. -/
theorem length_prgStarBytes {G : ℕ → List Byte → List Byte} {m k outLen : ℕ → ℕ}
    (hLen : ∀ n s, s.length = m n → (G n s).length = outLen n)
    {n : ℕ} {seed : List Byte} (hseed : seed.length = m n + k n) :
    (prgStarBytes G m n seed).length = outLen n :=
  hLen n (seed.take (m n)) (by rw [List.length_take, hseed]; omega)

/-- Evaluating `prgStarBytes G m n` on a uniform `(m n + k n)`-byte seed produces the exact same
output distribution as evaluating `G n` on a uniform `m n`-byte seed. -/
theorem map_prgStarBytes_sampleBytes (G : ℕ → List Byte → List Byte) (m k : ℕ → ℕ) (n : ℕ) :
    (ProbComp.eval (sampleBytes (m n + k n))).map (prgStarBytes G m n) =
      (ProbComp.eval (sampleBytes (m n))).map (G n) := by
  rw [← map_take_sampleBytes (m n) (k n), PMF.map_comp]
  rfl

/-- Ignoring the trailing `k n` bytes of an `(m n + k n)`-byte seed preserves exact computational
indistinguishability from uniform `outLen n`-byte strings with zero advantage loss. -/
theorem computationallyIndistinguishable_prgStarBytes {G : ℕ → List Byte → List Byte}
    {m k outLen : ℕ → ℕ}
    (hG : ComputationallyIndistinguishable
      (fun n => (ProbComp.eval (sampleBytes (m n))).map (encByteList ∘ G n))
      (fun n => BitString.uniformList (8 * outLen n))) :
    ComputationallyIndistinguishable
      (fun n => (ProbComp.eval (sampleBytes (m n + k n))).map
        (encByteList ∘ prgStarBytes G m n))
      (fun n => BitString.uniformList (8 * outLen n)) := by
  have heq : (fun n => (ProbComp.eval (sampleBytes (m n + k n))).map
      (encByteList ∘ prgStarBytes G m n)) =
      (fun n => (ProbComp.eval (sampleBytes (m n))).map (encByteList ∘ G n)) := funext fun n => by
    rw [← PMF.map_comp, map_prgStarBytes_sampleBytes, PMF.map_comp]
  exact heq ▸ hG

/-- Byte-level PRG adapter turning a bit-string generator `G : List Bool → List Bool` into a
byte-list generator via `encByteList` and `Decoder.byteList.decode`. -/
@[expose] def bytePRGOfWord (G : List Bool → List Bool) (_n : ℕ) (seed : List Byte) : List Byte :=
  Decoder.byteList.decode (G (encByteList seed))

/-- `bytePRGOfWord G` is polynomial-time whenever `G` is polynomial-time on `encBits`. -/
theorem computableInPolyTime_bytePRGOfWord {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) :
    ComputableInPolyTime (fun p : ℕ × List Byte => bytePRGOfWord G p.1 p.2)
      encUnaryBytes encByteList := by
  have _ := Decoder.byteList.computableInPolyTime
  polytime [bytePRGOfWord]

/-- `bytePRGOfWord G` produces `outLen n`-byte outputs whenever `G` maps `8 * m n`-bit inputs to
`8 * outLen n`-bit outputs. -/
theorem length_bytePRGOfWord {G : List Bool → List Bool} {length m outLen : ℕ → ℕ}
    (hLen : ∀ w, (G w).length = length w.length)
    (hOut : ∀ n, length (8 * m n) = 8 * outLen n)
    {n : ℕ} {seed : List Byte} (hseed : seed.length = m n) :
    (bytePRGOfWord G n seed).length = outLen n := by
  have hbits : (G (encByteList seed)).length = 8 * outLen n := by
    rw [hLen, length_encByteList, hseed, hOut]
  simp only [bytePRGOfWord, Decoder.byteList, FixedBytes.length_toList, hbits]
  omega

/-- Any uniform `Cslib.Crypto.PseudorandomGenerator` whose output length on `8 * (n + 1)` bits is
`8 * outLen n` induces a byte-level PRG `bytePRGOfWord G` whose encoded output on
`sampleBytes (n + 1)` is computationally indistinguishable from uniform `8 * outLen n`-bit
strings. -/
theorem computationallyIndistinguishable_bytePRGOfWord {G : List Bool → List Bool}
    {length outLen : ℕ → ℕ} (hG : PseudorandomGenerator G length)
    (hOut : ∀ n, length (8 * (n + 1)) = 8 * outLen n) :
    ComputationallyIndistinguishable
      (fun n => (ProbComp.eval (sampleBytes (n + 1))).map (encByteList ∘ bytePRGOfWord G n))
      (fun n => BitString.uniformList (8 * outLen n)) := by
  have hens : ∀ n, (ProbComp.eval (sampleBytes (n + 1))).map (encByteList ∘ bytePRGOfWord G n) =
      generatorEnsemble G (8 * (n + 1)) := fun n => by
    have hmap : (ProbComp.eval (sampleBytes (n + 1))).map (encByteList ∘ bytePRGOfWord G n) =
        ((ProbComp.eval (sampleBytes (n + 1))).map encByteList).map
          (fun w => encByteList (Decoder.byteList.decode (G w))) := by
      rw [PMF.map_comp]
      rfl
    rw [hmap, map_encByteList_sampleBytes]
    refine Probability.PMF.map_congr_on_support _ _ _ fun w hw => ?_
    have hlen : (G w).length = 8 * outLen n := by
      rw [hG.length_eq, BitString.length_of_mem_support_uniformList hw, hOut]
    have hdiv : (G w).length % 8 = 0 := by omega
    exact ((decByteList_eq_some_iff (G w) (Decoder.byteList.decode (G w))).mp
      (by simp only [decByteList, hdiv, ↓reduceIte, Decoder.byteList])).symm
  intro D hD
  let D' : Distinguisher := fun N x => D (N / 8 - 1) x
  have hD' : IsPPT encBool D' := by realize_ppt [D']
  have hNeg : Negligible fun n =>
      Game.advantage (distinguishingGame (generatorEnsemble G (8 * (n + 1))) (D' (8 * (n + 1))))
        (distinguishingGame (BitString.uniformList (length (8 * (n + 1)))) (D' (8 * (n + 1)))) :=
    (hG.indistinguishable D' hD').comp_polynomiallyLowerBounded
      (⟨1, 1, fun n => by simp only [one_mul, pow_one]; omega⟩ :
        PolynomiallyLowerBounded fun n => 8 * (n + 1))
  have hidx : ∀ n, (8 * (n + 1)) / 8 - 1 = n := fun n => by omega
  simpa only [hens, hOut, D', hidx] using hNeg

private theorem toOuterMeasure_sampleBytes_image_le_coe (f : List Byte → List Byte) (m nSeed : ℕ) :
    (ProbComp.eval (sampleBytes nSeed)).toOuterMeasure
        {s | ∃ w : List Byte, w.length = m ∧ f w = s} ≤
      (((2 : ℝ≥0) ^ (8 * m) / (2 : ℝ≥0) ^ (8 * nSeed) : ℝ≥0) : ℝ≥0∞) := by
  have hle1 : (ProbComp.eval (sampleBytes nSeed)).toOuterMeasure
      {s | ∃ w : List Byte, w.length = m ∧ f w = s} ≤ 1 :=
    ((ProbComp.eval (sampleBytes nSeed)).toOuterMeasure.mono (Set.subset_univ _)).trans_eq
      (((ProbComp.eval (sampleBytes nSeed)).toOuterMeasure_apply_eq_one_iff _).mpr
        (Set.subset_univ _))
  rw [← ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle1)]
  exact ENNReal.coe_le_coe.mpr (prob_sampleBytes_mem_image_le f m nSeed)

/-! #### 2B. Witness-Checking Trapdoor PQ KEM (`kemPQStarByte`) -/

/-- Witness-checking trapdoor PQ `ByteKEMFamily` (`KEM_PQ*`) built from a base seed-keyed
`ByteKEMFamily` `pq` and PRG `G` with seed-prefix length `m` and padding length `k`:
* Ciphertexts have length `1 + (m n + k n) + (pq.sizes n).nCT` bytes (`tag ‖ w ‖ ctInner`).
* Branch `0x00` with `w = 0^{m+k}` delegates to `pq` (honest branch).
* Branch `0x01` checks `(prgStarBytes G m n w).take nSeed = dk` in a single PRG call (PPT) and
  returns `some (ssTrap n)` on match, else explicit rejection `none`. -/
@[expose] noncomputable def kemPQStarByte (pq : ByteKEMFamily)
    (G : ℕ → List Byte → List Byte) (m k : ℕ → ℕ) (ssTrap : ℕ → List Byte) : ByteKEMFamily where
  kem n :=
    { generateKeyPair := do
        let s ← sampleBytes (pq.sizes n).nSeed
        return ((pq.kem n).deriveKeyPair s).map fun p => (p.1, s)
      deriveKeyPair s := ((pq.kem n).deriveKeyPair s).map fun p => (p.1, s)
      encaps ek :=
        (fun out? => out?.map fun p =>
          (([0x00] : List Byte) ++ (List.replicate (m n + k n) (0x00 : Byte) ++ p.1), p.2)) <$>
          (pq.kem n).encaps ek
      decaps dk ctBytes :=
        if dk.length = (pq.sizes n).nSeed then
          (splitBytes 1 (m n + k n + (pq.sizes n).nCT) ctBytes).bind fun p₁ =>
            (splitBytes (m n + k n) (pq.sizes n).nCT p₁.2).bind fun p₂ =>
              if p₁.1 = [0x00] then
                if p₂.1 = List.replicate (m n + k n) (0x00 : Byte) then
                  (pq.kem n).decaps dk p₂.2
                else
                  none
              else if p₁.1 = [0x01] then
                if (prgStarBytes G m n p₂.1).take (pq.sizes n).nSeed = dk then
                  some (ssTrap n)
                else
                  none
              else
                none
        else
          none }
  sizes n :=
    ⟨(pq.sizes n).nSeed, (pq.sizes n).nEK, (pq.sizes n).nSeed,
     1 + (m n + k n) + (pq.sizes n).nCT, (pq.sizes n).nSS⟩

/-- `kemPQStarByte` is unconditionally seed-keyed (`IsSeedKeyed`). -/
theorem kemPQStarByte_isSeedKeyed (pq : ByteKEMFamily) (G : ℕ → List Byte → List Byte)
    (m k : ℕ → ℕ) (ssTrap : ℕ → List Byte) :
    (kemPQStarByte pq G m k ssTrap).IsSeedKeyed := by
  refine ⟨fun n => ?_, fun n s ek dk ct h => ?_⟩
  · simp only [kemPQStarByte, ProbComp.eval_bind, ProbComp.eval_pure, Option.map_map,
      Function.comp_def]
  · simp only [kemPQStarByte, Option.map_eq_some_iff] at h
    obtain ⟨_, _, hpair⟩ := h
    obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
    rfl

/-- `kemPQStarByte` preserves conditional exact correctness (`ComponentKEM.Correct`) at every
security parameter `n`. -/
theorem kemPQStarByte_correct {pq : ByteKEMFamily} {G : ℕ → List Byte → List Byte}
    {m k : ℕ → ℕ} {ssTrap : ℕ → List Byte} {n : ℕ}
    (hCorr : (pq.kem n).Correct) (hWF : (pq.kem n).ByteWellFormed (pq.sizes n))
    (hSeed : pq.IsSeedKeyed) :
    ((kemPQStarByte pq G m k ssTrap).kem n).Correct := by
  refine ComponentKEM.Correct.of_derive_eq (sampleSeed := sampleBytes (pq.sizes n).nSeed) ?_ ?_
  · simp only [DeriveKeyPairDistEq, kemPQStarByte, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map, Function.comp_def]
  · intro seed keys hder ct ss hout
    simp only [kemPQStarByte, Option.map_eq_some_iff] at hder
    obtain ⟨⟨ek, dk⟩, hderBase, rfl⟩ := hder
    supp_cases hout [kemPQStarByte] with ⟨out?, hout?, hEq⟩
    cases out? with
    | none => simp only [Option.map_none, reduceCtorEq] at hEq
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hseedLen : seed.length = (pq.sizes n).nSeed := (hWF.derive_lengths seed _ hderBase).1
      have hctLen : p.1.length = (pq.sizes n).nCT := (hWF.encaps_lengths ek p.1 p.2 hout?).2.1
      have hrepLen : (List.replicate (m n + k n) (0x00 : Byte)).length = m n + k n :=
        List.length_replicate
      have hsp₁ : splitBytes 1 (m n + k n + (pq.sizes n).nCT)
          (([0x00] : List Byte) ++ (List.replicate (m n + k n) (0x00 : Byte) ++ p.1)) =
          some ([0x00], List.replicate (m n + k n) (0x00 : Byte) ++ p.1) :=
        splitBytes_append rfl (by simp only [List.length_append, hrepLen, hctLen])
      have hsp₂ : splitBytes (m n + k n) (pq.sizes n).nCT
          (List.replicate (m n + k n) (0x00 : Byte) ++ p.1) =
          some (List.replicate (m n + k n) (0x00 : Byte), p.1) :=
        splitBytes_append hrepLen hctLen
      simp only [kemPQStarByte, hseedLen, ↓reduceIte, hsp₁, Option.bind_some, hsp₂]
      rw [← hSeed.2 n seed ek dk p.1 hderBase]
      exact hCorr.derive_correct seed (ek, dk) hderBase p.1 p.2 hout?

/-- `kemPQStarByte` preserves fixed-width `ByteKEMFamily.WellFormed` whenever `ssTrap n` has byte
length `(pq.sizes n).nSS`. -/
theorem kemPQStarByte_wellFormed {pq : ByteKEMFamily} {G : ℕ → List Byte → List Byte}
    {m k : ℕ → ℕ} {ssTrap : ℕ → List Byte}
    (hWF : pq.WellFormed) (hTrapLen : ∀ n, (ssTrap n).length = (pq.sizes n).nSS) :
    (kemPQStarByte pq G m k ssTrap).WellFormed := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro keys hkeys
    simp only [kemPQStarByte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
    obtain ⟨s, hs, hEq⟩ := hkeys
    obtain ⟨⟨ek, dk⟩, hder, hpair⟩ := Option.map_eq_some_iff.mp hEq.symm
    obtain ⟨hek, hdk⟩ := Prod.mk.inj hpair
    rw [← hek, ← hdk]
    exact ⟨((hWF n).derive_lengths s (ek, dk) hder).2.1, length_of_mem_support_sampleBytes hs⟩
  · intro seed keys hder
    simp only [kemPQStarByte, Option.map_eq_some_iff] at hder
    obtain ⟨⟨ek, dk⟩, hderBase, rfl⟩ := hder
    have hL := (hWF n).derive_lengths seed (ek, dk) hderBase
    exact ⟨hL.1, hL.2.1, hL.1⟩
  · intro ek ct ss hout
    supp_cases hout [kemPQStarByte] with ⟨out?, hout?, hEq⟩
    cases out? with
    | none => simp only [Option.map_none, reduceCtorEq] at hEq
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hL := (hWF n).encaps_lengths ek p.1 p.2 hout?
      exact ⟨hL.1, by simp only [List.length_append, List.length_singleton, List.length_replicate,
        hL.2.1, kemPQStarByte, Nat.add_assoc], hL.2.2⟩
  · intro dk ct ss hdec
    simp only [kemPQStarByte] at hdec
    split_ifs at hdec with hdkLen
    simp only [Option.bind_eq_some_iff] at hdec
    obtain ⟨p₁, hp₁, p₂, hp₂, hbody⟩ := hdec
    have hctLen : ct.length = 1 + (m n + k n) + (pq.sizes n).nCT := by
      obtain ⟨ha, hb, hab⟩ := splitBytes_eq_some_iff.mp hp₁
      rw [← hab, List.length_append, ha, hb]
      omega
    split_ifs at hbody with ht0 hw0 ht1 hhit
    · exact ⟨hdkLen, hctLen, ((hWF n).decaps_lengths dk p₂.2 ss hbody).2.2⟩
    · cases hbody
      exact ⟨hdkLen, hctLen, hTrapLen n⟩

/-- `kemPQStarByte` preserves uniform strict polynomial-time `ByteKEMFamily.Efficient` because its
trapdoor branch performs only a single polytime PRG evaluation. -/
theorem kemPQStarByte_efficient {pq : ByteKEMFamily} {G : ℕ → List Byte → List Byte}
    {m k : ℕ → ℕ} {ssTrap : ℕ → List Byte}
    (hPQ : pq.Efficient)
    (hG : ComputableInPolyTime (fun p : ℕ × List Byte => G p.1 p.2) encUnaryBytes encByteList)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hTrap : ComputableInPolyTime ssTrap encUnary encByteList) :
    (kemPQStarByte pq G m k ssTrap).Efficient := by
  have ⟨_, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ :=
    ⟨hPQ.nSeed_poly, hPQ.nCT_poly, hPQ.deriveKeyPair_poly, hPQ.decaps_poly⟩
  refine ⟨by polytime [kemPQStarByte], by polytime [kemPQStarByte],
    by realize_ppt [kemPQStarByte], by polytime [kemPQStarByte], ?_⟩
  let Arg := ℕ × List Byte × List Byte
  let P1 := Arg × List Byte × List Byte
  let P2 := P1 × List Byte × List Byte
  have hsp₁ : ComputableInPolyTime (fun p : Arg =>
      splitBytes 1 (m p.1 + k p.1 + (pq.sizes p.1).nCT) p.2.2)
      (encCallArg encByteList encByteList) encOptBytePair :=
    computableInPolyTime_splitBytes (.const 1) (by polytime) (by polytime)
  have hsp₂ : ComputableInPolyTime (fun p : P1 =>
      splitBytes (m p.1.1 + k p.1.1) (pq.sizes p.1.1).nCT p.2.2)
      (encProd (encCallArg encByteList encByteList) (encProd encByteList encByteList))
      encOptBytePair :=
    computableInPolyTime_splitBytes (by polytime) (by polytime) (by polytime)
  have hprgTake : ComputableInPolyTime
      (fun p : P2 => (prgStarBytes G m p.1.1.1 p.2.1).take (pq.sizes p.1.1.1).nSeed)
      (encProd (encProd (encCallArg encByteList encByteList) (encProd encByteList encByteList))
        (encProd encByteList encByteList)) encByteList :=
    ComputableInPolyTime.byteList_take'
      ((computableInPolyTime_prgStarBytes hG hm).comp
        (g := fun p : P2 => (p.1.1.1, p.2.1)) (by polytime))
      (by polytime)
  have hbody : ComputableInPolyTime (fun p : P2 =>
      if p.1.2.1 = [0x00] then
        if p.2.1 = List.replicate (m p.1.1.1 + k p.1.1.1) (0x00 : Byte) then
          (pq.kem p.1.1.1).decaps p.1.1.2.1 p.2.2
        else none
      else if p.1.2.1 = [0x01] then
        if (prgStarBytes G m p.1.1.1 p.2.1).take (pq.sizes p.1.1.1).nSeed = p.1.1.2.1 then
          some (ssTrap p.1.1.1)
        else none
      else none)
      (encProd (encProd (encCallArg encByteList encByteList) (encProd encByteList encByteList))
        (encProd encByteList encByteList)) encOptBytes :=
    .ite_decide (.decide_eq' (by polytime) (.const [0x00]))
      (.ite_decide (.decide_eq' (by polytime) (by polytime))
        (hPQ.decaps_poly.comp (g := fun p : P2 => (p.1.1.1, p.1.1.2.1, p.2.2)) (by polytime))
        (.const none))
      (.ite_decide (.decide_eq' (by polytime) (.const [0x01]))
        (.ite_decide (.decide_eq' hprgTake (by polytime))
          ((ComputableInPolyTime.optionSome _).comp (hTrap.comp (by polytime)))
          (.const none))
        (.const none))
  exact .ite_decide (.decide_eq' (.byteList_length' (by polytime)) (by polytime))
    (.optionBindWithInput hsp₁ (.optionBindWithInput hsp₂ hbody))
    (.const none)

private theorem kemPQStarByte_decaps_eq_some_off_image
    {pq : ByteKEMFamily} {G : ℕ → List Byte → List Byte} {m k : ℕ → ℕ}
    {ssTrap : ℕ → List Byte} {n : ℕ} {seedPQ ct ss : List Byte}
    (hoff : ∀ s : List Byte, s.length = m n → (G n s).take (pq.sizes n).nSeed ≠ seedPQ)
    (hdec : ((kemPQStarByte pq G m k ssTrap).kem n).decaps seedPQ ct = some ss) :
    ∃ ctInner,
      ct = ([0x00] : List Byte) ++ (List.replicate (m n + k n) (0x00 : Byte) ++ ctInner) ∧
      ct.drop (1 + (m n + k n)) = ctInner ∧
      (pq.kem n).decaps seedPQ ctInner = some ss := by
  simp only [kemPQStarByte] at hdec
  split_ifs at hdec with hdkLen
  simp only [Option.bind_eq_some_iff] at hdec
  obtain ⟨p₁, hp₁, p₂, hp₂, hbody⟩ := hdec
  obtain ⟨h1, _, hcat₁⟩ := splitBytes_eq_some_iff.mp hp₁
  obtain ⟨hwLen, _, hcat₂⟩ := splitBytes_eq_some_iff.mp hp₂
  split_ifs at hbody with ht0 hw0 ht1 hhit
  · refine ⟨p₂.2, ?_, ?_, hbody⟩
    · rw [← hcat₁, ht0, ← hcat₂, hw0]
    · rw [← hcat₁, ht0, ← hcat₂, hw0, ← List.append_assoc, List.drop_left' (by
        simp only [List.length_append, List.length_singleton, List.length_replicate])]
  · have htakeLen : (p₂.1.take (m n)).length = m n := by
      rw [List.length_take, hwLen]
      omega
    exact absurd hhit (hoff (p₂.1.take (m n)) htakeLen)

/-- Off-image trapdoor unreachability: for any PQ seed `seedPQ` outside the `m n`-byte image of
`w ↦ (G n w).take (pq.sizes n).nSeed`, every Branch-1 (`tag = 0x01`) ciphertext explicitly rejects
with `none` regardless of the witness `w` and inner ciphertext `ctInner`. -/
theorem kemPQStarByte_trapdoor_none_of_not_mem_image
    {pq : ByteKEMFamily} {G : ℕ → List Byte → List Byte} {m k : ℕ → ℕ}
    {ssTrap : ℕ → List Byte} {n : ℕ} {seedPQ w ctInner : List Byte}
    (hoff : ∀ s : List Byte, s.length = m n → (G n s).take (pq.sizes n).nSeed ≠ seedPQ) :
    ((kemPQStarByte pq G m k ssTrap).kem n).decaps seedPQ
      (([0x01] : List Byte) ++ (w ++ ctInner)) = none := by
  cases h : ((kemPQStarByte pq G m k ssTrap).kem n).decaps seedPQ
      (([0x01] : List Byte) ++ (w ++ ctInner)) with
  | none => rfl
  | some ss =>
    obtain ⟨_, hct, _, _⟩ := kemPQStarByte_decaps_eq_some_off_image hoff h
    simp only [List.singleton_append, List.cons.injEq] at hct
    exact absurd hct.1 (by decide)

private theorem poly_drop_trapdoorPrefix {Claim : Type} {eC : Claim ↪ List Bool}
    {m k : ℕ → ℕ} {ct : Claim → List Byte}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hct : ComputableInPolyTime ct eC encByteList) :
    ComputableInPolyTime
      (fun p : LeakBindInput (List Byte) × Claim =>
        (ct p.2).drop (1 + (m p.1.secParam + k p.1.secParam)))
      (encProd (encLeakBindIn (List Byte) encByteList) eC) encByteList :=
  ComputableInPolyTime.byteList_drop'
    (hct.comp (ComputableInPolyTime.snd (encLeakBindIn (List Byte) encByteList) eC)) (by polytime)

/-- Explicit uniform strict-PPT reduction from `leakBindKCTGame (kemPQStarByte ...)` to
`leakBindKCTGame pq`: passes the two leaked keys directly to `A` and strips the
`1 + (m n + k n)`-byte outer prefix from both ciphertexts. -/
@[expose] noncomputable def kemPQStarToBaseKCT (m k : ℕ → ℕ)
    (A : LeakBindInput (List Byte) → ProbComp ByteBindKCTClaim) :
    LeakBindInput (List Byte) → ProbComp ByteBindKCTClaim := fun inp => do
  let claim ← A inp
  let pref := 1 + (m inp.secParam + k inp.secParam)
  return ⟨claim.sameKey, claim.ct₁.drop pref, claim.ct₂.drop pref⟩

/-- Uniform strict-PPT certificate for `kemPQStarToBaseKCT`. -/
theorem isPPTOn_kemPQStarToBaseKCT {m k : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    {A : LeakBindInput (List Byte) → ProbComp ByteBindKCTClaim}
    (hA : IsPPTOn (encLeakBindIn (List Byte) encByteList) encBindKCTClaim A) :
    IsPPTOn (encLeakBindIn (List Byte) encByteList) encBindKCTClaim
      (kemPQStarToBaseKCT m k A) := by
  have _ := poly_drop_trapdoorPrefix hm hk (eC := encBindKCTClaim) (ct := fun c => c.ct₁)
    (by polytime)
  have _ := poly_drop_trapdoorPrefix hm hk (eC := encBindKCTClaim) (ct := fun c => c.ct₂)
    (by polytime)
  realize_ppt [kemPQStarToBaseKCT]

/-- Explicit uniform strict-PPT reduction from `leakBindKPKGame (kemPQStarByte ...)` to
`leakBindKPKGame pq`. -/
@[expose] noncomputable def kemPQStarToBaseKPK (m k : ℕ → ℕ)
    (A : LeakBindInput (List Byte) → ProbComp ByteBindClaim) :
    LeakBindInput (List Byte) → ProbComp ByteBindClaim := fun inp => do
  let claim ← A inp
  let pref := 1 + (m inp.secParam + k inp.secParam)
  return ⟨claim.ct₁.drop pref, claim.ct₂.drop pref⟩

/-- Uniform strict-PPT certificate for `kemPQStarToBaseKPK`. -/
theorem isPPTOn_kemPQStarToBaseKPK {m k : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    {A : LeakBindInput (List Byte) → ProbComp ByteBindClaim}
    (hA : IsPPTOn (encLeakBindIn (List Byte) encByteList) encBindClaim A) :
    IsPPTOn (encLeakBindIn (List Byte) encByteList) encBindClaim
      (kemPQStarToBaseKPK m k A) := by
  have _ := poly_drop_trapdoorPrefix hm hk (eC := encBindClaim) (ct := fun c => c.ct₁)
    (by polytime)
  have _ := poly_drop_trapdoorPrefix hm hk (eC := encBindClaim) (ct := fun c => c.ct₂)
    (by polytime)
  realize_ppt [kemPQStarToBaseKPK]

private def twoKeyInnerStep {Claim : Type} (pq : ByteKEMFamily)
    (w : List Byte → List Byte → List Byte → List Byte → Claim → Bool)
    (A : LeakBindInput (List Byte) → ProbComp Claim) (n : ℕ) (s₁ s₂ : List Byte) : ProbComp Bool :=
  match ((pq.kem n).deriveKeyPair s₁).map fun p => (p.1, s₁),
      ((pq.kem n).deriveKeyPair s₂).map fun p => (p.1, s₂) with
  | some (ek₁, dk₁), some (ek₂, dk₂) => do
    return w ek₁ dk₁ ek₂ dk₂ (← A ⟨n, ek₁, dk₁, ek₂, dk₂⟩)
  | _, _ => return false

private theorem twoKey_offImage_inner_le {Claim : Type} {pq : ByteKEMFamily}
    {G : ℕ → List Byte → List Byte} {m : ℕ → ℕ} {n : ℕ}
    (wStar wBase : List Byte → List Byte → List Byte → List Byte → Claim → Bool)
    (proj : Claim → Claim) (A : LeakBindInput (List Byte) → ProbComp Claim)
    (s₁ : List Byte)
    (hs₁ : s₁ ∉ ({s | ∃ w : List Byte, w.length = m n ∧ (G n w).take (pq.sizes n).nSeed = s} :
      Set (List Byte)))
    (hImpl : ∀ s₁ s₂ ek₁ ek₂ c,
      (∀ s, s.length = m n → (G n s).take (pq.sizes n).nSeed ≠ s₁) →
      (∀ s, s.length = m n → (G n s).take (pq.sizes n).nSeed ≠ s₂) →
      wStar ek₁ s₁ ek₂ s₂ c = true → wBase ek₁ s₁ ek₂ s₂ (proj c) = true) :
    ((ProbComp.eval (sampleBytes (pq.sizes n).nSeed)).bind fun s₂ =>
      ProbComp.eval (twoKeyInnerStep pq wStar A n s₁ s₂)) true ≤
    ((ProbComp.eval (sampleBytes (pq.sizes n).nSeed)).bind fun s₂ =>
      ProbComp.eval (twoKeyInnerStep pq wBase (fun inp => proj <$> A inp) n s₁ s₂)) true +
    (((2 : ℝ≥0) ^ (8 * m n) / (2 : ℝ≥0) ^ (8 * (pq.sizes n).nSeed) : ℝ≥0) : ℝ≥0∞) := by
  let imgSet : Set (List Byte) :=
    {s | ∃ w : List Byte, w.length = m n ∧ (G n w).take (pq.sizes n).nSeed = s}
  have himg := toOuterMeasure_sampleBytes_image_le_coe
    (fun w => (G n w).take (pq.sizes n).nSeed) (m n) (pq.sizes n).nSeed
  rw [← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton]
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_add_of_le
    (ProbComp.eval (sampleBytes (pq.sizes n).nSeed)) _ _ {true} {true} imgSet 0
    fun s₂ _ hs₂ => ?_).trans (by rw [add_zero]; exact add_le_add le_rfl himg)
  simp only [PMF.toOuterMeasure_apply_singleton, add_zero, twoKeyInnerStep]
  cases (pq.kem n).deriveKeyPair s₁ with
  | none => exact le_rfl
  | some p₁ =>
    cases (pq.kem n).deriveKeyPair s₂ with
    | none => exact le_rfl
    | some p₂ =>
      simp only [Option.map_some, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
        PMF.bind_map, Function.comp_def]
      refine PMF.bind_apply_mono_on_support _ true fun c _ => ?_
      cases hval : wStar p₁.1 s₁ p₂.1 s₂ c with
      | false => simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
      | true =>
        rw [hImpl s₁ s₂ p₁.1 p₂.1 c (fun s hlen heq => hs₁ ⟨s, hlen, heq⟩)
          (fun s hlen heq => hs₂ ⟨s, hlen, heq⟩) hval]

private theorem twoKey_offImage_le {Claim : Type} {pq : ByteKEMFamily}
    {G : ℕ → List Byte → List Byte} {m k : ℕ → ℕ} {ssTrap : ℕ → List Byte} {n : ℕ}
    (hSeed : pq.IsSeedKeyed)
    (wStar wBase : List Byte → List Byte → List Byte → List Byte → Claim → Bool)
    (proj : Claim → Claim)
    (A : LeakBindInput (List Byte) → ProbComp Claim)
    (hImpl : ∀ s₁ s₂ ek₁ ek₂ c,
      (∀ s, s.length = m n → (G n s).take (pq.sizes n).nSeed ≠ s₁) →
      (∀ s, s.length = m n → (G n s).take (pq.sizes n).nSeed ≠ s₂) →
      wStar ek₁ s₁ ek₂ s₂ c = true → wBase ek₁ s₁ ek₂ s₂ (proj c) = true) :
    Experiment.succProbability
        (runTwoKeyBind (kemPQStarByte pq G m k ssTrap) wStar A n) ≤
      Experiment.succProbability
        (runTwoKeyBind pq wBase (fun inp => proj <$> A inp) n) +
      2 * ((2 : ℝ≥0) ^ (8 * m n) / (2 : ℝ≥0) ^ (8 * (pq.sizes n).nSeed)) := by
  let imgSet : Set (List Byte) :=
    {s | ∃ w : List Byte, w.length = m n ∧ (G n w).take (pq.sizes n).nSeed = s}
  let ε : ℝ≥0 := (2 : ℝ≥0) ^ (8 * m n) / (2 : ℝ≥0) ^ (8 * (pq.sizes n).nSeed)
  have himg : (ProbComp.eval (sampleBytes (pq.sizes n).nSeed)).toOuterMeasure imgSet ≤
      (ε : ℝ≥0∞) :=
    toOuterMeasure_sampleBytes_image_le_coe (fun w => (G n w).take (pq.sizes n).nSeed)
      (m n) (pq.sizes n).nSeed
  have hbound :
      (ProbComp.eval (runTwoKeyBind (kemPQStarByte pq G m k ssTrap) wStar A n)) true ≤
        (ProbComp.eval (runTwoKeyBind pq wBase (fun inp => proj <$> A inp) n)) true +
        ((2 * ε : ℝ≥0) : ℝ≥0∞) := by
    simp only [runTwoKeyBind, kemPQStarByte, ProbComp.eval_bind, ProbComp.eval_pure,
      hSeed.1 n, PMF.bind_bind, PMF.pure_bind]
    change ((ProbComp.eval (sampleBytes (pq.sizes n).nSeed)).bind fun s₁ =>
        (ProbComp.eval (sampleBytes (pq.sizes n).nSeed)).bind fun s₂ =>
          ProbComp.eval (twoKeyInnerStep pq wStar A n s₁ s₂)) true ≤
      ((ProbComp.eval (sampleBytes (pq.sizes n).nSeed)).bind fun s₁ =>
        (ProbComp.eval (sampleBytes (pq.sizes n).nSeed)).bind fun s₂ =>
          ProbComp.eval (twoKeyInnerStep pq wBase (fun inp => proj <$> A inp) n s₁ s₂)) true +
      ((2 * ε : ℝ≥0) : ℝ≥0∞)
    rw [← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton]
    refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_add_of_le
      (ProbComp.eval (sampleBytes (pq.sizes n).nSeed)) _ _ {true} {true} imgSet (ε : ℝ≥0∞)
      fun s₁ _ hs₁ => by
        simpa only [PMF.toOuterMeasure_apply_singleton, ε] using
          twoKey_offImage_inner_le wStar wBase proj A s₁ hs₁ hImpl).trans ?_
    have h2ε : (ε : ℝ≥0∞) + (ε : ℝ≥0∞) = ((2 * ε : ℝ≥0) : ℝ≥0∞) := by
      rw [two_mul, ENNReal.coe_add]
    rw [add_assoc]
    exact add_le_add le_rfl ((add_le_add le_rfl himg).trans (le_of_eq h2ε))
  ennreal_to_nnreal [Experiment.succProbability, Game.succProbability] using hbound

/-- **Concrete `LEAK-BIND-K-CT` bound for `kemPQStarByte`**: any `LEAK-BIND-K-CT` win against
`kemPQStarByte` either wins against the base `pq` via `kemPQStarToBaseKCT` or lands one of the
two uniform PQ seeds inside `Im(G₁)` (mass `≤ 2 * 2^(8 * m n) / 2^(8 * nSeed)`). -/
theorem succProbability_leakBindKCTGame_kemPQStarByte_le {pq : ByteKEMFamily}
    {G : ℕ → List Byte → List Byte} {m k : ℕ → ℕ} {ssTrap : ℕ → List Byte}
    (hSeed : pq.IsSeedKeyed)
    (A : LeakBindInput (List Byte) → ProbComp ByteBindKCTClaim) (n : ℕ) :
    Experiment.succProbability (leakBindKCTGame (kemPQStarByte pq G m k ssTrap) A n) ≤
      Experiment.succProbability (leakBindKCTGame pq (kemPQStarToBaseKCT m k A) n) +
      2 * ((2 : ℝ≥0) ^ (8 * m n) / (2 : ℝ≥0) ^ (8 * (pq.sizes n).nSeed)) := by
  have hrunEq : runTwoKeyBind pq (fun _ d₁ _ d₂ => isLeakBindKCTWin (pq.kem n) d₁ d₂)
      (fun inp => (fun claim : ByteBindKCTClaim =>
        (⟨claim.sameKey, claim.ct₁.drop (1 + (m n + k n)),
          claim.ct₂.drop (1 + (m n + k n))⟩ : ByteBindKCTClaim)) <$> A inp) n =
      leakBindKCTGame pq (kemPQStarToBaseKCT m k A) n := by
    simp only [runTwoKeyBind, kemPQStarToBaseKCT, map_eq_bind_pure_comp, Function.comp_def,
      bind_assoc, pure_bind]
  rw [← hrunEq]
  refine twoKey_offImage_le hSeed _ _ _ A fun s₁ s₂ _ _ c hoff₁ hoff₂ hwin => ?_
  simp only [isLeakBindKCTWin, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists]
    at hwin ⊢
  obtain ⟨hctNe, ⟨ss, hdec₁⟩, hdecEq⟩ := hwin
  have hdec₂ : ((kemPQStarByte pq G m k ssTrap).kem n).decaps
      (if c.sameKey then s₁ else s₂) c.ct₂ = some ss := hdecEq.symm.trans hdec₁
  obtain ⟨in₁, hct₁Eq, hdrop₁, hbase₁⟩ := kemPQStarByte_decaps_eq_some_off_image hoff₁ hdec₁
  have hoff₂' : ∀ s, s.length = m n →
      (G n s).take (pq.sizes n).nSeed ≠ (if c.sameKey then s₁ else s₂) := by
    cases c.sameKey
    · exact hoff₂
    · exact hoff₁
  obtain ⟨in₂, hct₂Eq, hdrop₂, hbase₂⟩ := kemPQStarByte_decaps_eq_some_off_image hoff₂' hdec₂
  refine ⟨?_, ⟨ss, by rw [hdrop₁]; exact hbase₁⟩, by rw [hdrop₁, hdrop₂, hbase₁, hbase₂]⟩
  intro hinEq
  rw [hdrop₁, hdrop₂] at hinEq
  exact hctNe (hct₁Eq.trans ((congrArg (fun x => ([0x00] : List Byte) ++
    (List.replicate (m n + k n) (0x00 : Byte) ++ x)) hinEq).trans hct₂Eq.symm))

/-- **Concrete `LEAK-BIND-K-PK` bound for `kemPQStarByte`**. -/
theorem succProbability_leakBindKPKGame_kemPQStarByte_le {pq : ByteKEMFamily}
    {G : ℕ → List Byte → List Byte} {m k : ℕ → ℕ} {ssTrap : ℕ → List Byte}
    (hSeed : pq.IsSeedKeyed)
    (A : LeakBindInput (List Byte) → ProbComp ByteBindClaim) (n : ℕ) :
    Experiment.succProbability (leakBindKPKGame (kemPQStarByte pq G m k ssTrap) A n) ≤
      Experiment.succProbability (leakBindKPKGame pq (kemPQStarToBaseKPK m k A) n) +
      2 * ((2 : ℝ≥0) ^ (8 * m n) / (2 : ℝ≥0) ^ (8 * (pq.sizes n).nSeed)) := by
  have hrunEq : runTwoKeyBind pq (fun e₁ d₁ e₂ d₂ => isLeakBindKPKWin (pq.kem n) e₁ e₂ d₁ d₂)
      (fun inp => (fun claim : ByteBindClaim =>
        (⟨claim.ct₁.drop (1 + (m n + k n)),
          claim.ct₂.drop (1 + (m n + k n))⟩ : ByteBindClaim)) <$> A inp) n =
      leakBindKPKGame pq (kemPQStarToBaseKPK m k A) n := by
    simp only [runTwoKeyBind, kemPQStarToBaseKPK, map_eq_bind_pure_comp, Function.comp_def,
      bind_assoc, pure_bind]
  rw [← hrunEq]
  refine twoKey_offImage_le hSeed _ _ _ A fun s₁ s₂ ek₁ ek₂ c hoff₁ hoff₂ hwin => ?_
  simp only [isLeakBindKPKWin, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists]
    at hwin ⊢
  obtain ⟨hekNe, ⟨ss, hdec₁⟩, hdecEq⟩ := hwin
  have hdec₂ : ((kemPQStarByte pq G m k ssTrap).kem n).decaps s₂ c.ct₂ = some ss :=
    hdecEq.symm.trans hdec₁
  obtain ⟨_, _, hdrop₁, hbase₁⟩ := kemPQStarByte_decaps_eq_some_off_image hoff₁ hdec₁
  obtain ⟨_, _, hdrop₂, hbase₂⟩ := kemPQStarByte_decaps_eq_some_off_image hoff₂ hdec₂
  exact ⟨hekNe, ⟨ss, by rw [hdrop₁]; exact hbase₁⟩, by rw [hdrop₁, hdrop₂, hbase₁, hbase₂]⟩

private theorem negligible_two_pow_ratio {a b : ℕ → ℕ} (h : ∀ n, a n + n ≤ b n) :
    Negligible fun n => (2 : ℝ≥0) ^ (a n) / (2 : ℝ≥0) ^ (b n) := by
  refine negligible_of_le (negligible_inv_two_pow_of_le (fun _ => le_rfl)) fun n => ?_
  have hmul : (2 : ℝ≥0) ^ (a n) * (2 : ℝ≥0) ^ n ≤ (2 : ℝ≥0) ^ (b n) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) (h n)
  have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ (b n) := pow_pos (by norm_num) _
  rw [div_le_iff₀ hpos, one_div, inv_mul_eq_div,
    le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ≥0) < 2) n)]
  exact hmul

/-- **Asymptotic `LEAK-BIND-K-CT` preservation for `kemPQStarByte`**: whenever `pq` is seed-keyed
and `LEAK-BIND-K-CT` secure and the PRG prefix leaves `≥ n` spare bits in the PQ seed
(`8 * m n + n ≤ 8 * (pq.sizes n).nSeed`), `kemPQStarByte` remains `LEAK-BIND-K-CT` secure. -/
theorem kemPQStarByte_leakBindKCT {pq : ByteKEMFamily} {G : ℕ → List Byte → List Byte}
    {m k : ℕ → ℕ} {ssTrap : ℕ → List Byte}
    (hSeed : pq.IsSeedKeyed) (hBind : pq.LeakBindKCT)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hGap : ∀ n, 8 * m n + n ≤ 8 * (pq.sizes n).nSeed) :
    (kemPQStarByte pq G m k ssTrap).LeakBindKCT := fun A hA => by
  have _ := hBind _ (isPPTOn_kemPQStarToBaseKCT hm hk hA)
  have _ := negligible_two_pow_ratio hGap
  negligible using succProbability_leakBindKCTGame_kemPQStarByte_le hSeed A

/-- **Asymptotic `LEAK-BIND-K-PK` preservation for `kemPQStarByte`**. -/
theorem kemPQStarByte_leakBindKPK {pq : ByteKEMFamily} {G : ℕ → List Byte → List Byte}
    {m k : ℕ → ℕ} {ssTrap : ℕ → List Byte}
    (hSeed : pq.IsSeedKeyed) (hBind : pq.LeakBindKPK)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hGap : ∀ n, 8 * m n + n ≤ 8 * (pq.sizes n).nSeed) :
    (kemPQStarByte pq G m k ssTrap).LeakBindKPK := fun A hA => by
  have _ := hBind _ (isPPTOn_kemPQStarToBaseKPK hm hk hA)
  have _ := negligible_two_pow_ratio hGap
  negligible using succProbability_leakBindKPKGame_kemPQStarByte_le hSeed A

/-! #### 2C. Standard-Model `SAMEKEY` (`LEAK-BIND-K-CT`) Break on Seeded `CG` and `CK` -/

/-- Construct the two distinct Branch-1 trapdoor ciphertexts `(ct₁, ct₂)` for `sameKey = true`,
embedding the hybrid seed `seed` as witness and sharing traditional ciphertext `ctT`. -/
@[expose] def sameKeyTrapdoorPair (nCTPQ : ℕ) (seed ctT : List Byte) : ByteBindKCTClaim where
  sameKey := true
  ct₁ := (([0x01] : List Byte) ++ (seed ++ List.replicate nCTPQ (0x00 : Byte))) ++ ctT
  ct₂ := (([0x01] : List Byte) ++
    (seed ++ ((0x01 : Byte) :: List.replicate (nCTPQ - 1) (0x00 : Byte)))) ++ ctT

private theorem sameKeyTrapdoorPair_ct_ne {nCTPQ : ℕ} (hpos : 1 ≤ nCTPQ) (seed ctT : List Byte) :
    (sameKeyTrapdoorPair nCTPQ seed ctT).ct₁ ≠ (sameKeyTrapdoorPair nCTPQ seed ctT).ct₂ := by
  intro heq
  simp only [sameKeyTrapdoorPair] at heq
  have h1 := List.append_cancel_right heq
  have h2 := List.append_cancel_left h1
  have h3 := List.append_cancel_left h2
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hpos
  simp only [Nat.add_sub_cancel, List.replicate_succ, List.cons.injEq] at h3
  exact absurd h3.1 (by decide)

private theorem kemPQStarByte_decaps_branch1_hit
    {pq : ByteKEMFamily} {G : ℕ → List Byte → List Byte} {m k : ℕ → ℕ}
    {ssTrap : ℕ → List Byte} {n : ℕ} {seed seedPQ ctInner : List Byte}
    (hseedLen : seed.length = m n + k n)
    (hctLen : ctInner.length = (pq.sizes n).nCT)
    (hseedPQLen : seedPQ.length = (pq.sizes n).nSeed)
    (hhit : (prgStarBytes G m n seed).take (pq.sizes n).nSeed = seedPQ) :
    ((kemPQStarByte pq G m k ssTrap).kem n).decaps seedPQ
      (([0x01] : List Byte) ++ (seed ++ ctInner)) = some (ssTrap n) := by
  have hsp₁ : splitBytes 1 (m n + k n + (pq.sizes n).nCT)
      (([0x01] : List Byte) ++ (seed ++ ctInner)) = some ([0x01], seed ++ ctInner) :=
    splitBytes_append rfl (by simp only [List.length_append, hseedLen, hctLen])
  have hsp₂ : splitBytes (m n + k n) (pq.sizes n).nCT (seed ++ ctInner) = some (seed, ctInner) :=
    splitBytes_append hseedLen hctLen
  have h01 : ([0x01] : List Byte) ≠ [0x00] := by decide
  simp only [kemPQStarByte, hseedPQLen, ↓reduceIte, hsp₁, Option.bind_some, hsp₂, h01, hhit]

private theorem byteKEM_sameKey_trapdoor_collision_aux
    {pq : ByteKEMFamily} {G : ℕ → List Byte → List Byte} {m k : ℕ → ℕ}
    {ssTrap label : ℕ → List Byte} (kdf : List Byte → List Byte) {n : ℕ}
    {nCTT : ℕ} {decT : List Byte → List Byte → Option (List Byte)}
    {seed seedPQ ekPQ ekT dkT ctT ssT : List Byte}
    {hybDecaps : List Byte → List Byte → Option (List Byte)}
    (hCTPos : 1 ≤ (pq.sizes n).nCT)
    (hseedLen : seed.length = m n + k n)
    (hPQLen : seedPQ.length = (pq.sizes n).nSeed)
    (hTake : (prgStarBytes G m n seed).take (pq.sizes n).nSeed = seedPQ)
    (hCTTLen : ctT.length = nCTT)
    (hTDec : decT dkT ctT = some ssT)
    (hBridge : ∀ ctBytes, hybDecaps seed ctBytes =
      (wireDecKDF (kemPQStarByte pq G m k ssTrap) (fun _ => nCTT) (fun _ => decT)
        (fun i sk ct ssP ssT => encodeC2PRIBytes ⟨ssP, ssT, ct.2, sk.pkTrad, label i⟩)
        n ⟨seedPQ, dkT, ekPQ, ekT⟩ ctBytes).map kdf) :
    let claim := sameKeyTrapdoorPair (pq.sizes n).nCT seed ctT
    claim.ct₁ ≠ claim.ct₂ ∧
    hybDecaps seed claim.ct₁ =
      some (kdf (encodeC2PRIBytes ⟨ssTrap n, ssT, ctT, ekT, label n⟩)) ∧
    hybDecaps seed claim.ct₂ =
      some (kdf (encodeC2PRIBytes ⟨ssTrap n, ssT, ctT, ekT, label n⟩)) := by
  have hdecBoth : ∀ (ctInner : List Byte), ctInner.length = (pq.sizes n).nCT →
      hybDecaps seed ((([0x01] : List Byte) ++ (seed ++ ctInner)) ++ ctT) =
        some (kdf (encodeC2PRIBytes ⟨ssTrap n, ssT, ctT, ekT, label n⟩)) := by
    intro ctInner hInnerLen
    rw [hBridge]
    have hctPQLen :
        (([0x01] : List Byte) ++ (seed ++ ctInner)).length =
          ((kemPQStarByte pq G m k ssTrap).sizes n).nCT := by
      simp only [List.length_append, List.length_singleton, hseedLen, hInnerLen, kemPQStarByte,
        Nat.add_assoc]
    simp only [wireDecKDF, splitBytes_append hctPQLen hCTTLen, Option.bind_some,
      kemPQStarByte_decaps_branch1_hit hseedLen hInnerLen hPQLen hTake, hTDec, Option.map_some]
  refine ⟨sameKeyTrapdoorPair_ct_ne hCTPos seed ctT,
    hdecBoth _ List.length_replicate,
    hdecBoth _ (by simp only [List.length_cons, List.length_replicate]; omega)⟩

/-- **Deterministic wire-byte `SAMEKEY` break on `Frameworks.cgByteKEM`**: for every hybrid seed
`seed` of length `m n + k n`, every `kdf` (even injective), and every valid traditional ciphertext
`ctT`, `sameKeyTrapdoorPair` produces `ct₁ ≠ ct₂` that both decapsulate under `seed` to the exact
same shared secret. -/
theorem cgByteKEM_sameKey_trapdoor_collision
    {pq : ByteKEMFamily} {grp : ByteNominalGroupFamily}
    {G : ℕ → List Byte → List Byte} {m k : ℕ → ℕ} {ssTrap label : ℕ → List Byte}
    (kdf : List Byte → List Byte) (sampleSeed : ProbComp (List Byte)) {n : ℕ}
    {seed seedPQ seedT ekPQ dkPQ dkT ctT ssT : List Byte}
    (hCTPos : 1 ≤ (pq.sizes n).nCT)
    (hseedLen : seed.length = m n + k n)
    (hSplit : splitBytes (pq.sizes n).nSeed (grp.sizes n).nSeed (prgStarBytes G m n seed) =
      some (seedPQ, seedT))
    (hPQDer : (pq.kem n).deriveKeyPair seedPQ = some (ekPQ, dkPQ))
    (hGrpDer : (grp.group n).randomScalar seedT = some dkT)
    (hCTTLen : ctT.length = (grp.sizes n).nElem)
    (hDH : (grp.group n).dhSharedSecret ctT dkT = some ssT) :
    let kemStar := kemPQStarByte pq G m k ssTrap
    let claim := sameKeyTrapdoorPair (pq.sizes n).nCT seed ctT
    let hyb := cgByteKEM (kemStar.kem n) (kemStar.sizes n) (grp.group n) (grp.sizes n)
      (m n + k n) (prgStarBytes G m n) kdf (label n) sampleSeed
    claim.ct₁ ≠ claim.ct₂ ∧
    hyb.decaps seed claim.ct₁ =
      some (kdf (encodeC2PRIBytes ⟨ssTrap n, ssT, ctT, (grp.group n).publicKey dkT, label n⟩)) ∧
    hyb.decaps seed claim.ct₂ =
      some (kdf (encodeC2PRIBytes ⟨ssTrap n, ssT, ctT, (grp.group n).publicKey dkT, label n⟩)) := by
  intro kemStar claim hyb
  obtain ⟨hPQLen, _, hPRGEq⟩ := splitBytes_eq_some_iff.mp hSplit
  have hTake : (prgStarBytes G m n seed).take (pq.sizes n).nSeed = seedPQ := by
    rw [← hPRGEq, List.take_left' hPQLen]
  have hExp : expandDecapsKeyG (kemStar.kem n) (grp.group n)
      (prgExpandSeedBytes (m n + k n) (kemStar.sizes n).nSeed (grp.sizes n).nSeed
        (prgStarBytes G m n)) seed =
      some ⟨seedPQ, dkT, ekPQ, (grp.group n).publicKey dkT⟩ :=
    expandDecapsKeyG_eq_some_iff.mpr ⟨seedPQ, seedT, ekPQ, seedPQ, dkT,
      by simp only [prgExpandSeedBytes, hseedLen, ↓reduceIte, kemStar, kemPQStarByte, hSplit],
      by simp only [kemStar, kemPQStarByte, hPQDer, Option.map_some], hGrpDer, rfl⟩
  exact byteKEM_sameKey_trapdoor_collision_aux kdf hCTPos hseedLen hPQLen hTake hCTTLen hDH
    (decT := fun sk ct => (grp.group n).dhSharedSecret ct sk)
    fun ctBytes => by
      rw [cgByteKEM_decaps_eq_eval_cgExpandedDecKDF kemStar grp label, hExp, Option.bind_some]
      rfl

/-- **Deterministic wire-byte `SAMEKEY` break on `Frameworks.ckByteKEM`**: for every hybrid seed
`seed` of length `m n + k n`, every `kdf` (even injective), and every valid traditional ciphertext
`ctT`, `sameKeyTrapdoorPair` produces `ct₁ ≠ ct₂` that both decapsulate under `seed` to the exact
same shared secret. -/
theorem ckByteKEM_sameKey_trapdoor_collision
    {pq T : ByteKEMFamily}
    {G : ℕ → List Byte → List Byte} {m k : ℕ → ℕ} {ssTrap label : ℕ → List Byte}
    (kdf : List Byte → List Byte) (sampleSeed : ProbComp (List Byte)) {n : ℕ}
    {seed seedPQ seedT ekPQ dkPQ ekT dkT ctT ssT : List Byte}
    (hCTPos : 1 ≤ (pq.sizes n).nCT)
    (hseedLen : seed.length = m n + k n)
    (hSplit : splitBytes (pq.sizes n).nSeed (T.sizes n).nSeed (prgStarBytes G m n seed) =
      some (seedPQ, seedT))
    (hPQDer : (pq.kem n).deriveKeyPair seedPQ = some (ekPQ, dkPQ))
    (hTDer : (T.kem n).deriveKeyPair seedT = some (ekT, dkT))
    (hCTTLen : ctT.length = (T.sizes n).nCT)
    (hTDec : (T.kem n).decaps dkT ctT = some ssT) :
    let kemStar := kemPQStarByte pq G m k ssTrap
    let claim := sameKeyTrapdoorPair (pq.sizes n).nCT seed ctT
    let hyb := ckByteKEM (kemStar.kem n) (kemStar.sizes n) (T.kem n) (T.sizes n)
      (m n + k n) (prgStarBytes G m n) kdf (label n) sampleSeed
    claim.ct₁ ≠ claim.ct₂ ∧
    hyb.decaps seed claim.ct₁ =
      some (kdf (encodeC2PRIBytes ⟨ssTrap n, ssT, ctT, ekT, label n⟩)) ∧
    hyb.decaps seed claim.ct₂ =
      some (kdf (encodeC2PRIBytes ⟨ssTrap n, ssT, ctT, ekT, label n⟩)) := by
  intro kemStar claim hyb
  obtain ⟨hPQLen, _, hPRGEq⟩ := splitBytes_eq_some_iff.mp hSplit
  have hTake : (prgStarBytes G m n seed).take (pq.sizes n).nSeed = seedPQ := by
    rw [← hPRGEq, List.take_left' hPQLen]
  have hExp : expandDecapsKeyK (kemStar.kem n) (T.kem n)
      (prgExpandSeedBytes (m n + k n) (kemStar.sizes n).nSeed (T.sizes n).nSeed
        (prgStarBytes G m n)) seed =
      some ⟨seedPQ, dkT, ekPQ, ekT⟩ :=
    expandDecapsKeyK_eq_some_iff.mpr ⟨seedPQ, seedT, ekPQ, seedPQ, ekT, dkT,
      by simp only [prgExpandSeedBytes, hseedLen, ↓reduceIte, kemStar, kemPQStarByte, hSplit],
      by simp only [kemStar, kemPQStarByte, hPQDer, Option.map_some], hTDer, rfl⟩
  exact byteKEM_sameKey_trapdoor_collision_aux kdf hCTPos hseedLen hPQLen hTake hCTTLen hTDec
    (decT := (T.kem n).decaps)
    fun ctBytes => by
      rw [ckByteKEM_decaps_eq_eval_c2priExpandedDecKDF kemStar T label, hExp, Option.bind_some]
      rfl

/-- Explicit uniform strict-PPT `SAMEKEY` (`LEAK-BIND-K-CT`) attacker against standard-model
shared-seed `CG` instantiated with `(prgStarBytes, kemPQStarByte)`. -/
@[expose] noncomputable def sameKeyTrapdoorCGAdv (pq : ByteKEMFamily)
    (grp : ByteNominalGroupFamily) : KeyedKCTAdv (List Byte) := fun ⟨_, inp⟩ => do
  let skE ← (grp.group inp.secParam).sampleScalar
  let ctT := (grp.group inp.secParam).publicKey skE
  return sameKeyTrapdoorPair (pq.sizes inp.secParam).nCT inp.dk₁ ctT

/-- Uniform strict-PPT certificate for `sameKeyTrapdoorCGAdv`. -/
theorem isPPTOn_sameKeyTrapdoorCGAdv {pq : ByteKEMFamily} {grp : ByteNominalGroupFamily}
    (hPQ : pq.Efficient) (hGrp : grp.Efficient) :
    IsPPTOn (encKeyedBindIn encByteList) encBindKCTClaim (sameKeyTrapdoorCGAdv pq grp) := by
  have ⟨_, _, _⟩ : _ ∧ _ ∧ _ := ⟨hPQ.nCT_poly, hGrp.sampleScalar_ppt, hGrp.publicKey_poly⟩
  realize_ppt [sameKeyTrapdoorCGAdv, sameKeyTrapdoorPair]

private theorem expandFromPRGBits_kemPQStarByte_eq_some
    {pq : ByteKEMFamily} {G : ℕ → List Byte → List Byte} {m k : ℕ → ℕ} {ssTrap : ℕ → List Byte}
    (nSeedT : ℕ → ℕ) (deriveT : (i : ℕ) → List Byte → Option (List Byte × List Byte)) {n : ℕ}
    {seed : List Byte} (hseedLen : seed.length = m n + k n)
    (hGLen : ∀ s, s.length = m n → (G n s).length = (pq.sizes n).nSeed + nSeedT n)
    (hPQTotal : ∀ s, s.length = (pq.sizes n).nSeed → ((pq.kem n).deriveKeyPair s).isSome)
    (hTTotal : ∀ s, s.length = nSeedT n → (deriveT n s).isSome) :
    ∃ ekPQ ekT dkT seedPQ seedT,
      expandFromPRGBits (kemPQStarByte pq G m k ssTrap) nSeedT deriveT n
        (encByteList (prgStarBytes G m n seed)) =
        some (encodeHybridPublicKeyBytes ⟨ekPQ, ekT⟩, ⟨seedPQ, dkT, ekPQ, ekT⟩) ∧
      seedPQ.length = (pq.sizes n).nSeed ∧
      (prgStarBytes G m n seed).take (pq.sizes n).nSeed = seedPQ ∧
      ((pq.kem n).deriveKeyPair seedPQ).map Prod.fst = some ekPQ ∧
      deriveT n seedT = some (ekT, dkT) := by
  have htakeLen : (seed.take (m n)).length = m n := by rw [List.length_take, hseedLen]; omega
  have hsp : splitBytes (pq.sizes n).nSeed (nSeedT n) (prgStarBytes G m n seed) =
      some ((prgStarBytes G m n seed).take (pq.sizes n).nSeed,
        (prgStarBytes G m n seed).drop (pq.sizes n).nSeed) := by
    simp only [splitBytes, prgStarBytes, hGLen _ htakeLen, ↓reduceIte]
  obtain ⟨hPQLen, hTLen, _⟩ := splitBytes_eq_some_iff.mp hsp
  obtain ⟨⟨ekPQ, dkPQ⟩, hPQDer⟩ := Option.isSome_iff_exists.mp (hPQTotal _ hPQLen)
  obtain ⟨⟨ekT, dkT⟩, hTDer⟩ := Option.isSome_iff_exists.mp (hTTotal _ hTLen)
  refine ⟨ekPQ, ekT, dkT, (prgStarBytes G m n seed).take (pq.sizes n).nSeed,
    (prgStarBytes G m n seed).drop (pq.sizes n).nSeed, ?_, hPQLen, rfl, by simp [hPQDer], hTDer⟩
  simp only [expandFromPRGBits, Decoder.byteList_decode_enc, kemPQStarByte, hsp,
    Option.bind_some, hPQDer, Option.map_some, hTDer]

private theorem isKDFBindWin_sameKeyTrapdoor_pure {nCT : ℕ} (hCTPos : 1 ≤ nCT)
    (H : List Bool → List Bool → List Bool) (hk : List Bool)
    (decKDF : List Byte → List Byte → Option (List Byte)) (s₁ ctT kdfIn : List Byte)
    {inst : Decidable ((sameKeyTrapdoorPair nCT s₁ ctT).ct₁ ≠
      (sameKeyTrapdoorPair nCT s₁ ctT).ct₂)}
    (hDec : ∀ ctInner : List Byte, ctInner.length = nCT →
      decKDF s₁ ((([0x01] : List Byte) ++ (s₁ ++ ctInner)) ++ ctT) = some kdfIn) :
    PMF.pure (isKDFBindWin H hk
      (@decide ((sameKeyTrapdoorPair nCT s₁ ctT).ct₁ ≠ (sameKeyTrapdoorPair nCT s₁ ctT).ct₂) inst)
      (decKDF s₁ (sameKeyTrapdoorPair nCT s₁ ctT).ct₁)
      (decKDF s₁ (sameKeyTrapdoorPair nCT s₁ ctT).ct₂)) = PMF.pure true := by
  have h1 := hDec (List.replicate nCT (0x00 : Byte)) List.length_replicate
  have h2 := hDec ((0x01 : Byte) :: List.replicate (nCT - 1) (0x00 : Byte))
    (by simp only [List.length_cons, List.length_replicate]; omega)
  simp only [isKDFBindWin, sameKeyTrapdoorPair, h1, h2, Option.isSome_some, decide_true,
    Bool.and_true]
  exact congrArg PMF.pure (@decide_eq_true _ inst (sameKeyTrapdoorPair_ct_ne hCTPos s₁ ctT))

/-- **Probability-1 `SAMEKEY` break on standard-model shared-seed `CG`**: for EVERY keyed KDF `H`
(including every `CollisionResistant H`), `sameKeyTrapdoorCGAdv` wins `keyedLeakBindKCTGame` with
probability `1` whenever key derivation is infallible on valid seed lengths and
`1 ≤ (pq.sizes n).nCT`. -/
theorem succProbability_cgSharedSeed_sameKey_trapdoor_eq_one
    {pq : ByteKEMFamily} {grp : ByteNominalGroupFamily}
    {G : ℕ → List Byte → List Byte} {m k : ℕ → ℕ} {ssTrap label : ℕ → List Byte}
    (H : List Bool → List Bool → List Bool) {n : ℕ}
    (hGrpL : (grp.group n).Lawful) (hGrpWF : (grp.group n).ByteWellFormed (grp.sizes n))
    (hCTPos : 1 ≤ (pq.sizes n).nCT)
    (hGLen : ∀ s, s.length = m n → (G n s).length = (pq.sizes n).nSeed + (grp.sizes n).nSeed)
    (hPQTotal : ∀ s, s.length = (pq.sizes n).nSeed → ((pq.kem n).deriveKeyPair s).isSome)
    (hGrpTotal : ∀ s, s.length = (grp.sizes n).nSeed → ((grp.group n).randomScalar s).isSome) :
    Experiment.succProbability
      (keyedLeakBindKCTGame
        (ugSharedSeedKeyGen (kemPQStarByte pq G m k ssTrap) grp (prgStarBytes G m)
          (fun i => m i + k i))
        (cgSharedSeedDecKDF (kemPQStarByte pq G m k ssTrap) grp (prgStarBytes G m) label)
        H (sameKeyTrapdoorCGAdv pq grp) n) = 1 := by
  let kemStar := kemPQStarByte pq G m k ssTrap
  have hTTot : ∀ s, s.length = (grp.sizes n).nSeed → (grp.deriveKey n s).isSome := fun s hs => by
    obtain ⟨dkT, hdk⟩ := Option.isSome_iff_exists.mp (hGrpTotal s hs)
    simp [ByteNominalGroupFamily.deriveKey, hdk]
  refine Game.succProbability_eq_one_iff.mpr ?_
  simp only [keyedLeakBindKCTGame, runBind, setupRun, setupTwoKeys, ugSharedSeedKeyGen,
    sameKeyTrapdoorCGAdv, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun hk _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun s₁ hs₁ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun s₂ hs₂ => ?_
  have hs₁Len := length_of_mem_support_sampleBytes hs₁
  obtain ⟨ekPQ₁, ekT₁, dkT₁, seedPQ₁, seedT₁, hE₁, hPQ₁Len, hTake₁, _, hTDer₁⟩ :=
    expandFromPRGBits_kemPQStarByte_eq_some (fun i => (grp.sizes i).nSeed) grp.deriveKey hs₁Len
      hGLen hPQTotal hTTot
  obtain ⟨_, _, _, _, _, hE₂, _, _, _, _⟩ :=
    expandFromPRGBits_kemPQStarByte_eq_some (fun i => (grp.sizes i).nSeed) grp.deriveKey
      (length_of_mem_support_sampleBytes hs₂) hGLen hPQTotal hTTot
  simp only [ByteNominalGroupFamily.deriveKey, Option.map_eq_some_iff] at hTDer₁
  obtain ⟨dkT₁', hRand₁, hPair₁⟩ := hTDer₁
  cases hPair₁
  rw [hE₁, hE₂]
  simp only [Option.map_some, Option.bind_some, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun skE hskE => ?_
  have hEValid := hGrpL.sampleScalar_valid skE hskE
  obtain ⟨ssT, hDH⟩ := Option.isSome_iff_exists.mp
    (hGrpL.dhSharedSecret_publicKey_isSome hEValid (hGrpL.randomScalar_valid _ dkT₁ hRand₁))
  have hCTTLen : ((grp.group n).publicKey skE).length = (grp.sizes n).nElem :=
    hGrpWF.length_publicKey hGrpL hEValid
  have hsame : (sameKeyTrapdoorPair (pq.sizes n).nCT s₁ ((grp.group n).publicKey skE)).sameKey =
      true := rfl
  simp only [hsame, ↓reduceIte]
  refine isKDFBindWin_sameKeyTrapdoor_pure hCTPos H hk
    (cgSharedSeedDecKDF (kemPQStarByte pq G m k ssTrap) grp (prgStarBytes G m) label n) s₁
    ((grp.group n).publicKey skE)
    (encodeC2PRIBytes ⟨ssTrap n, ssT, (grp.group n).publicKey skE,
      (grp.group n).publicKey dkT₁, label n⟩)
    fun ctInner hInnerLen => by
      have hctPQLen :
          (([0x01] : List Byte) ++ (s₁ ++ ctInner)).length = (kemStar.sizes n).nCT := by
        simp only [List.length_append, List.length_singleton, hs₁Len, hInnerLen, kemStar,
          kemPQStarByte, Nat.add_assoc]
      simp only [cgSharedSeedDecKDF, hE₁, Option.bind_some, cgExpandedDecKDF, wireDecKDF,
        splitBytes_append hctPQLen hCTTLen, kemStar,
        kemPQStarByte_decaps_branch1_hit hs₁Len hInnerLen hPQ₁Len hTake₁, hDH, Option.map_some]

/-- **Standard-model `SAMEKEY` (`LEAK-BIND-K-CT`) impossibility separation for seeded `CG`**:
even when `H` is `CollisionResistant`, `prgStarBytes` preserves `G`'s distribution, and
`kemPQStarByte` preserves `Correct`, `WellFormed`, `Efficient`, `IsSeedKeyed`, `LeakBindKCT`, and
`LeakBindKPK`, standard-model shared-seed `CG` fails `LEAK-BIND-K-CT`. -/
theorem not_cgSharedSeed_standardModel_leakBindKCT
    {pq : ByteKEMFamily} {grp : ByteNominalGroupFamily}
    {G : ℕ → List Byte → List Byte} {m k : ℕ → ℕ} {ssTrap label : ℕ → List Byte}
    (H : List Bool → List Bool → List Bool)
    (hPQE : pq.Efficient) (hGrpE : grp.Efficient)
    (hGrpL : ∀ n, (grp.group n).Lawful) (hGrpWF : grp.WellFormed)
    (hCTPos : ∀ n, 1 ≤ (pq.sizes n).nCT)
    (hGLen : ∀ n s, s.length = m n → (G n s).length = (pq.sizes n).nSeed + (grp.sizes n).nSeed)
    (hPQTotal : ∀ n s, s.length = (pq.sizes n).nSeed → ((pq.kem n).deriveKeyPair s).isSome)
    (hGrpTotal : ∀ n s, s.length = (grp.sizes n).nSeed → ((grp.group n).randomScalar s).isSome) :
    ¬ ∀ A : KeyedKCTAdv (List Byte),
      IsPPTOn (encKeyedBindIn encByteList) encBindKCTClaim A →
      Negligible fun n => Experiment.succProbability
        (keyedLeakBindKCTGame
          (ugSharedSeedKeyGen (kemPQStarByte pq G m k ssTrap) grp (prgStarBytes G m)
            (fun i => m i + k i))
          (cgSharedSeedDecKDF (kemPQStarByte pq G m k ssTrap) grp (prgStarBytes G m) label)
          H A n) := by
  intro hSec
  have hneg := hSec (sameKeyTrapdoorCGAdv pq grp) (isPPTOn_sameKeyTrapdoorCGAdv hPQE hGrpE)
  have heq : (fun n => Experiment.succProbability
      (keyedLeakBindKCTGame
        (ugSharedSeedKeyGen (kemPQStarByte pq G m k ssTrap) grp (prgStarBytes G m)
          (fun i => m i + k i))
        (cgSharedSeedDecKDF (kemPQStarByte pq G m k ssTrap) grp (prgStarBytes G m) label)
        H (sameKeyTrapdoorCGAdv pq grp) n)) = fun _ => 1 :=
    funext fun n => succProbability_cgSharedSeed_sameKey_trapdoor_eq_one H (hGrpL n) (hGrpWF n)
      (hCTPos n) (hGLen n) (hPQTotal n) (hGrpTotal n)
  rw [heq] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- **Joint standard-model `SAMEKEY` impossibility separation for seeded `CG`**: given any
polytime byte-level PRG `G` on `m n`-byte seeds outputting `(nSeedPQ + nSeedT)` bytes with
`8 * m n + n ≤ 8 * nSeedPQ` and any correct, well-formed, seed-keyed, efficient,
`LEAK-BIND-K-CT`/`LEAK-BIND-K-PK`-secure PQ `ByteKEMFamily` `pq`, simultaneously:
1. `prgStarBytes G m` is a polytime, length-matching PRG computationally indistinguishable from
   uniform `(nSeedPQ + nSeedT)`-byte strings on `(m n + k n)`-byte seeds;
2. `kemPQStarByte pq G m k ssTrap` satisfies `Correct`, `WellFormed`, `IsSeedKeyed`, `Efficient`,
   `LeakBindKCT`, and `LeakBindKPK`;
3. for every keyed KDF `H` (including every `CollisionResistant H`), standard-model shared-seed
   `CG` instantiated with `(prgStarBytes G m, kemPQStarByte pq G m k ssTrap)` fails
   `LEAK-BIND-K-CT`. -/
theorem cgSharedSeed_standardModel_sameKey_separation
    {pq : ByteKEMFamily} {grp : ByteNominalGroupFamily}
    {G : ℕ → List Byte → List Byte} {m k : ℕ → ℕ} {ssTrap label : ℕ → List Byte}
    (H : List Bool → List Bool → List Bool)
    (hGPoly : ComputableInPolyTime (fun p : ℕ × List Byte => G p.1 p.2) encUnaryBytes encByteList)
    (hGLen : ∀ n s, s.length = m n → (G n s).length = (pq.sizes n).nSeed + (grp.sizes n).nSeed)
    (hGInd : ComputationallyIndistinguishable
      (fun n => (ProbComp.eval (sampleBytes (m n))).map (encByteList ∘ G n))
      (fun n => BitString.uniformList (8 * ((pq.sizes n).nSeed + (grp.sizes n).nSeed))))
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hGap : ∀ n, 8 * m n + n ≤ 8 * (pq.sizes n).nSeed)
    (hTrapPoly : ComputableInPolyTime ssTrap encUnary encByteList)
    (hTrapLen : ∀ n, (ssTrap n).length = (pq.sizes n).nSS)
    (hPQCorr : ∀ n, (pq.kem n).Correct) (hPQWF : pq.WellFormed) (hPQSeed : pq.IsSeedKeyed)
    (hPQE : pq.Efficient) (hPQKCT : pq.LeakBindKCT) (hPQKPK : pq.LeakBindKPK)
    (hGrpE : grp.Efficient) (hGrpL : ∀ n, (grp.group n).Lawful) (hGrpWF : grp.WellFormed)
    (hCTPos : ∀ n, 1 ≤ (pq.sizes n).nCT)
    (hPQTotal : ∀ n s, s.length = (pq.sizes n).nSeed → ((pq.kem n).deriveKeyPair s).isSome)
    (hGrpTotal : ∀ n s, s.length = (grp.sizes n).nSeed → ((grp.group n).randomScalar s).isSome) :
    ComputableInPolyTime (fun p : ℕ × List Byte => prgStarBytes G m p.1 p.2)
      encUnaryBytes encByteList ∧
    (∀ n s, s.length = m n + k n →
      (prgStarBytes G m n s).length = (pq.sizes n).nSeed + (grp.sizes n).nSeed) ∧
    ComputationallyIndistinguishable
      (fun n => (ProbComp.eval (sampleBytes (m n + k n))).map
        (encByteList ∘ prgStarBytes G m n))
      (fun n => BitString.uniformList (8 * ((pq.sizes n).nSeed + (grp.sizes n).nSeed))) ∧
    (∀ n, ((kemPQStarByte pq G m k ssTrap).kem n).Correct) ∧
    (kemPQStarByte pq G m k ssTrap).WellFormed ∧
    (kemPQStarByte pq G m k ssTrap).IsSeedKeyed ∧
    (kemPQStarByte pq G m k ssTrap).Efficient ∧
    (kemPQStarByte pq G m k ssTrap).LeakBindKCT ∧
    (kemPQStarByte pq G m k ssTrap).LeakBindKPK ∧
    ¬ ∀ A : KeyedKCTAdv (List Byte),
      IsPPTOn (encKeyedBindIn encByteList) encBindKCTClaim A →
      Negligible fun n => Experiment.succProbability
        (keyedLeakBindKCTGame
          (ugSharedSeedKeyGen (kemPQStarByte pq G m k ssTrap) grp (prgStarBytes G m)
            (fun i => m i + k i))
          (cgSharedSeedDecKDF (kemPQStarByte pq G m k ssTrap) grp (prgStarBytes G m) label)
          H A n) :=
  ⟨computableInPolyTime_prgStarBytes hGPoly hm,
   fun _ _ hs => length_prgStarBytes hGLen hs,
   computationallyIndistinguishable_prgStarBytes hGInd,
   fun n => kemPQStarByte_correct (hPQCorr n) (hPQWF n) hPQSeed,
   kemPQStarByte_wellFormed hPQWF hTrapLen,
   kemPQStarByte_isSeedKeyed pq G m k ssTrap,
   kemPQStarByte_efficient hPQE hGPoly hm hk hTrapPoly,
   kemPQStarByte_leakBindKCT hPQSeed hPQKCT hm hk hGap,
   kemPQStarByte_leakBindKPK hPQSeed hPQKPK hm hk hGap,
   not_cgSharedSeed_standardModel_leakBindKCT H hPQE hGrpE hGrpL hGrpWF hCTPos hGLen hPQTotal
     hGrpTotal⟩

/-- Explicit uniform strict-PPT `SAMEKEY` (`LEAK-BIND-K-CT`) attacker against standard-model
shared-seed `CK` instantiated with `(prgStarBytes, kemPQStarByte)`. -/
@[expose] noncomputable def sameKeyTrapdoorCKAdv (pq T : ByteKEMFamily) :
    KeyedKCTAdv (List Byte) := fun ⟨_, inp⟩ => do
  let ekT := (splitBytes (pq.sizes inp.secParam).nEK (T.sizes inp.secParam).nEK
    inp.ek₁).elim [] Prod.snd
  let out? ← (T.kem inp.secParam).encaps ekT
  return sameKeyTrapdoorPair (pq.sizes inp.secParam).nCT inp.dk₁ (out?.elim [] Prod.fst)

/-- Uniform strict-PPT certificate for `sameKeyTrapdoorCKAdv`. -/
theorem isPPTOn_sameKeyTrapdoorCKAdv {pq T : ByteKEMFamily}
    (hPQ : pq.Efficient)
    (hPQEK : ComputableInPolyTime (fun n => (pq.sizes n).nEK) encUnary encUnary)
    (hTEK : ComputableInPolyTime (fun n => (T.sizes n).nEK) encUnary encUnary)
    (hTEnc : IsPPTOn encUnaryBytes encOptBytePair (fun p => (T.kem p.1).encaps p.2)) :
    IsPPTOn (encKeyedBindIn encByteList) encBindKCTClaim (sameKeyTrapdoorCKAdv pq T) := by
  have _ := hPQ.nCT_poly
  have hsp : ComputableInPolyTime
      (fun p : List Bool × LeakBindInput (List Byte) =>
        (splitBytes (pq.sizes p.2.secParam).nEK (T.sizes p.2.secParam).nEK p.2.ek₁).elim []
          Prod.snd)
      (encKeyedBindIn encByteList) encByteList :=
    (computableInPolyTime_splitBytes (hPQEK.comp (by polytime)) (hTEK.comp (by polytime))
      (by polytime)).optionElimWithInput (body := fun _ x => x.2) (.const []) (by polytime)
  let Dom := (List Bool × LeakBindInput (List Byte)) × Option (List Byte × List Byte)
  have hctT : ComputableInPolyTime
      (fun p : Dom => p.2.elim [] Prod.fst)
      (encProd (encKeyedBindIn encByteList) encOptBytePair) encByteList :=
    (by polytime : ComputableInPolyTime (fun p : Dom => p.2) _ encOptBytePair).optionElimWithInput
      (body := fun _ x => x.1) (.const []) (by polytime)
  have hcall : IsPPTOn (encKeyedBindIn encByteList) encOptBytePair
      (fun p : List Bool × LeakBindInput (List Byte) =>
        (T.kem p.2.secParam).encaps
          ((splitBytes (pq.sizes p.2.secParam).nEK (T.sizes p.2.secParam).nEK p.2.ek₁).elim []
            Prod.snd)) := by
    have hpre : ComputableInPolyTime
        (fun p : List Bool × LeakBindInput (List Byte) =>
          (p.2.secParam,
            (splitBytes (pq.sizes p.2.secParam).nEK (T.sizes p.2.secParam).nEK p.2.ek₁).elim []
              Prod.snd))
        (encKeyedBindIn encByteList) encUnaryBytes :=
      (by polytime : ComputableInPolyTime (fun p : List Bool × LeakBindInput (List Byte) =>
        p.2.secParam) (encKeyedBindIn encByteList) encUnary).prod hsp
    simpa only [pure_bind] using hpre.isPPTOn.bind hTEnc
  have heq : sameKeyTrapdoorCKAdv pq T = fun p =>
      (fun out? => sameKeyTrapdoorPair (pq.sizes p.2.secParam).nCT p.2.dk₁
        (out?.elim [] Prod.fst)) <$>
        (T.kem p.2.secParam).encaps
          ((splitBytes (pq.sizes p.2.secParam).nEK (T.sizes p.2.secParam).nEK p.2.ek₁).elim []
            Prod.snd) := by
    funext ⟨_, _⟩
    simp only [sameKeyTrapdoorCKAdv, map_eq_bind_pure_comp, Function.comp_def]
  rw [heq]
  exact hcall.map_with (by polytime [sameKeyTrapdoorPair])

/-- **Probability-1 `SAMEKEY` break on standard-model shared-seed `CK`**. -/
theorem succProbability_ckSharedSeed_sameKey_trapdoor_eq_one
    {pq T : ByteKEMFamily}
    {G : ℕ → List Byte → List Byte} {m k : ℕ → ℕ} {ssTrap label : ℕ → List Byte}
    (H : List Bool → List Bool → List Bool) {n : ℕ}
    (hPQWF : (pq.kem n).ByteWellFormed (pq.sizes n))
    (hTWF : (T.kem n).ByteWellFormed (T.sizes n))
    (hTCorr : (T.kem n).Correct)
    (hCTPos : 1 ≤ (pq.sizes n).nCT)
    (hGLen : ∀ s, s.length = m n → (G n s).length = (pq.sizes n).nSeed + (T.sizes n).nSeed)
    (hPQTotal : ∀ s, s.length = (pq.sizes n).nSeed → ((pq.kem n).deriveKeyPair s).isSome)
    (hTTotal : ∀ s, s.length = (T.sizes n).nSeed → ((T.kem n).deriveKeyPair s).isSome)
    (hTEncTotal : ∀ ek, ek.length = (T.sizes n).nEK →
      none ∉ (ProbComp.eval ((T.kem n).encaps ek)).support) :
    Experiment.succProbability
      (keyedLeakBindKCTGame
        (c2priSharedSeedKeyGen (kemPQStarByte pq G m k ssTrap) T (prgStarBytes G m)
          (fun i => m i + k i))
        (c2priSharedSeedDecKDF (kemPQStarByte pq G m k ssTrap) T (prgStarBytes G m) label)
        H (sameKeyTrapdoorCKAdv pq T) n) = 1 := by
  let kemStar := kemPQStarByte pq G m k ssTrap
  refine Game.succProbability_eq_one_iff.mpr ?_
  simp only [keyedLeakBindKCTGame, runBind, setupRun, setupTwoKeys, c2priSharedSeedKeyGen,
    sameKeyTrapdoorCKAdv, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun hk _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun s₁ hs₁ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun s₂ hs₂ => ?_
  have hs₁Len := length_of_mem_support_sampleBytes hs₁
  obtain ⟨ekPQ₁, ekT₁, dkT₁, seedPQ₁, seedT₁, hE₁, hPQ₁Len, hTake₁, hPQDer₁, hTDer₁⟩ :=
    expandFromPRGBits_kemPQStarByte_eq_some (fun i => (T.sizes i).nSeed)
      (fun i => (T.kem i).deriveKeyPair) hs₁Len hGLen hPQTotal hTTotal
  obtain ⟨_, _, _, _, _, hE₂, _, _, _, _⟩ :=
    expandFromPRGBits_kemPQStarByte_eq_some (fun i => (T.sizes i).nSeed)
      (fun i => (T.kem i).deriveKeyPair) (length_of_mem_support_sampleBytes hs₂) hGLen hPQTotal
      hTTotal
  obtain ⟨⟨ekPQ₁', dkPQ₁'⟩, hPQDer₁', hEKeq⟩ := Option.map_eq_some_iff.mp hPQDer₁
  have hEKPQ₁ : ekPQ₁.length = (pq.sizes n).nEK := hEKeq ▸ (hPQWF.derive_lengths _ _ hPQDer₁').2.1
  have hEKT₁ : ekT₁.length = (T.sizes n).nEK := (hTWF.derive_lengths _ _ hTDer₁).2.1
  rw [hE₁, hE₂]
  simp only [Option.map_some, Option.bind_some, encodeHybridPublicKeyBytes,
    splitBytes_append hEKPQ₁ hEKT₁, Option.elim_some, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun out? hout? => ?_
  cases out? with
  | none => exact absurd hout? (hTEncTotal ekT₁ hEKT₁)
  | some p =>
    have hCTTLen : p.1.length = (T.sizes n).nCT := (hTWF.encaps_lengths ekT₁ p.1 p.2 hout?).2.1
    have hTDec : (T.kem n).decaps dkT₁ p.1 = some p.2 :=
      hTCorr.derive_correct seedT₁ (ekT₁, dkT₁) hTDer₁ p.1 p.2 hout?
    have hsame : (sameKeyTrapdoorPair (pq.sizes n).nCT s₁ p.1).sameKey = true := rfl
    simp only [Option.elim_some, hsame, ↓reduceIte]
    refine isKDFBindWin_sameKeyTrapdoor_pure hCTPos H hk
      (c2priSharedSeedDecKDF (kemPQStarByte pq G m k ssTrap) T (prgStarBytes G m) label n) s₁ p.1
      (encodeC2PRIBytes ⟨ssTrap n, p.2, p.1, ekT₁, label n⟩)
      fun ctInner hInnerLen => by
        have hctPQLen :
            (([0x01] : List Byte) ++ (s₁ ++ ctInner)).length = (kemStar.sizes n).nCT := by
          simp only [List.length_append, List.length_singleton, hs₁Len, hInnerLen, kemStar,
            kemPQStarByte, Nat.add_assoc]
        simp only [c2priSharedSeedDecKDF, hE₁, Option.bind_some, c2priExpandedDecKDF, wireDecKDF,
          splitBytes_append hctPQLen hCTTLen, kemStar,
          kemPQStarByte_decaps_branch1_hit hs₁Len hInnerLen hPQ₁Len hTake₁, hTDec, Option.map_some]

/-- **Standard-model `SAMEKEY` (`LEAK-BIND-K-CT`) impossibility separation for seeded `CK`**. -/
theorem not_ckSharedSeed_standardModel_leakBindKCT
    {pq T : ByteKEMFamily}
    {G : ℕ → List Byte → List Byte} {m k : ℕ → ℕ} {ssTrap label : ℕ → List Byte}
    (H : List Bool → List Bool → List Bool)
    (hPQE : pq.Efficient) (hPQWF : pq.WellFormed) (hTWF : T.WellFormed)
    (hTCorr : ∀ n, (T.kem n).Correct)
    (hPQEK : ComputableInPolyTime (fun n => (pq.sizes n).nEK) encUnary encUnary)
    (hTEK : ComputableInPolyTime (fun n => (T.sizes n).nEK) encUnary encUnary)
    (hTEnc : IsPPTOn encUnaryBytes encOptBytePair (fun p => (T.kem p.1).encaps p.2))
    (hCTPos : ∀ n, 1 ≤ (pq.sizes n).nCT)
    (hGLen : ∀ n s, s.length = m n → (G n s).length = (pq.sizes n).nSeed + (T.sizes n).nSeed)
    (hPQTotal : ∀ n s, s.length = (pq.sizes n).nSeed → ((pq.kem n).deriveKeyPair s).isSome)
    (hTTotal : ∀ n s, s.length = (T.sizes n).nSeed → ((T.kem n).deriveKeyPair s).isSome)
    (hTEncTotal : ∀ n ek, ek.length = (T.sizes n).nEK →
      none ∉ (ProbComp.eval ((T.kem n).encaps ek)).support) :
    ¬ ∀ A : KeyedKCTAdv (List Byte),
      IsPPTOn (encKeyedBindIn encByteList) encBindKCTClaim A →
      Negligible fun n => Experiment.succProbability
        (keyedLeakBindKCTGame
          (c2priSharedSeedKeyGen (kemPQStarByte pq G m k ssTrap) T (prgStarBytes G m)
            (fun i => m i + k i))
          (c2priSharedSeedDecKDF (kemPQStarByte pq G m k ssTrap) T (prgStarBytes G m) label)
          H A n) := by
  intro hSec
  have hneg := hSec (sameKeyTrapdoorCKAdv pq T)
    (isPPTOn_sameKeyTrapdoorCKAdv hPQE hPQEK hTEK hTEnc)
  have heq : (fun n => Experiment.succProbability
      (keyedLeakBindKCTGame
        (c2priSharedSeedKeyGen (kemPQStarByte pq G m k ssTrap) T (prgStarBytes G m)
          (fun i => m i + k i))
        (c2priSharedSeedDecKDF (kemPQStarByte pq G m k ssTrap) T (prgStarBytes G m) label)
        H (sameKeyTrapdoorCKAdv pq T) n)) = fun _ => 1 :=
    funext fun n => succProbability_ckSharedSeed_sameKey_trapdoor_eq_one H (hPQWF n) (hTWF n)
      (hTCorr n) (hCTPos n) (hGLen n) (hPQTotal n) (hTTotal n) (hTEncTotal n)
  rw [heq] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- **Joint standard-model `SAMEKEY` impossibility separation for seeded `CK`**: simultaneous
PRG-indistinguishability preservation for `prgStarBytes`, full correctness/binding preservation
for `kemPQStarByte`, and probability-1 `LEAK-BIND-K-CT` break on seeded `CK` for every `H`. -/
theorem ckSharedSeed_standardModel_sameKey_separation
    {pq T : ByteKEMFamily}
    {G : ℕ → List Byte → List Byte} {m k : ℕ → ℕ} {ssTrap label : ℕ → List Byte}
    (H : List Bool → List Bool → List Bool)
    (hGPoly : ComputableInPolyTime (fun p : ℕ × List Byte => G p.1 p.2) encUnaryBytes encByteList)
    (hGLen : ∀ n s, s.length = m n → (G n s).length = (pq.sizes n).nSeed + (T.sizes n).nSeed)
    (hGInd : ComputationallyIndistinguishable
      (fun n => (ProbComp.eval (sampleBytes (m n))).map (encByteList ∘ G n))
      (fun n => BitString.uniformList (8 * ((pq.sizes n).nSeed + (T.sizes n).nSeed))))
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hGap : ∀ n, 8 * m n + n ≤ 8 * (pq.sizes n).nSeed)
    (hTrapPoly : ComputableInPolyTime ssTrap encUnary encByteList)
    (hTrapLen : ∀ n, (ssTrap n).length = (pq.sizes n).nSS)
    (hPQCorr : ∀ n, (pq.kem n).Correct) (hPQWF : pq.WellFormed) (hPQSeed : pq.IsSeedKeyed)
    (hPQE : pq.Efficient) (hPQKCT : pq.LeakBindKCT) (hPQKPK : pq.LeakBindKPK)
    (hTWF : T.WellFormed) (hTCorr : ∀ n, (T.kem n).Correct)
    (hPQEK : ComputableInPolyTime (fun n => (pq.sizes n).nEK) encUnary encUnary)
    (hTEK : ComputableInPolyTime (fun n => (T.sizes n).nEK) encUnary encUnary)
    (hTEnc : IsPPTOn encUnaryBytes encOptBytePair (fun p => (T.kem p.1).encaps p.2))
    (hCTPos : ∀ n, 1 ≤ (pq.sizes n).nCT)
    (hPQTotal : ∀ n s, s.length = (pq.sizes n).nSeed → ((pq.kem n).deriveKeyPair s).isSome)
    (hTTotal : ∀ n s, s.length = (T.sizes n).nSeed → ((T.kem n).deriveKeyPair s).isSome)
    (hTEncTotal : ∀ n ek, ek.length = (T.sizes n).nEK →
      none ∉ (ProbComp.eval ((T.kem n).encaps ek)).support) :
    ComputableInPolyTime (fun p : ℕ × List Byte => prgStarBytes G m p.1 p.2)
      encUnaryBytes encByteList ∧
    (∀ n s, s.length = m n + k n →
      (prgStarBytes G m n s).length = (pq.sizes n).nSeed + (T.sizes n).nSeed) ∧
    ComputationallyIndistinguishable
      (fun n => (ProbComp.eval (sampleBytes (m n + k n))).map
        (encByteList ∘ prgStarBytes G m n))
      (fun n => BitString.uniformList (8 * ((pq.sizes n).nSeed + (T.sizes n).nSeed))) ∧
    (∀ n, ((kemPQStarByte pq G m k ssTrap).kem n).Correct) ∧
    (kemPQStarByte pq G m k ssTrap).WellFormed ∧
    (kemPQStarByte pq G m k ssTrap).IsSeedKeyed ∧
    (kemPQStarByte pq G m k ssTrap).Efficient ∧
    (kemPQStarByte pq G m k ssTrap).LeakBindKCT ∧
    (kemPQStarByte pq G m k ssTrap).LeakBindKPK ∧
    ¬ ∀ A : KeyedKCTAdv (List Byte),
      IsPPTOn (encKeyedBindIn encByteList) encBindKCTClaim A →
      Negligible fun n => Experiment.succProbability
        (keyedLeakBindKCTGame
          (c2priSharedSeedKeyGen (kemPQStarByte pq G m k ssTrap) T (prgStarBytes G m)
            (fun i => m i + k i))
          (c2priSharedSeedDecKDF (kemPQStarByte pq G m k ssTrap) T (prgStarBytes G m) label)
          H A n) :=
  ⟨computableInPolyTime_prgStarBytes hGPoly hm,
   fun _ _ hs => length_prgStarBytes hGLen hs,
   computationallyIndistinguishable_prgStarBytes hGInd,
   fun n => kemPQStarByte_correct (hPQCorr n) (hPQWF n) hPQSeed,
   kemPQStarByte_wellFormed hPQWF hTrapLen,
   kemPQStarByte_isSeedKeyed pq G m k ssTrap,
   kemPQStarByte_efficient hPQE hGPoly hm hk hTrapPoly,
   kemPQStarByte_leakBindKCT hPQSeed hPQKCT hm hk hGap,
   kemPQStarByte_leakBindKPK hPQSeed hPQKPK hm hk hGap,
   not_ckSharedSeed_standardModel_leakBindKCT H hPQE hPQWF hTWF hTCorr hPQEK hTEK hTEnc hCTPos
     hGLen hPQTotal hTTotal hTEncTotal⟩

/-! ### Section 3: Scaling Non-Vacuity Witnesses -/

section NonVacuity

/-- Scaling injective-in-`(dk, ct)` `ByteKEMFamily` of width `w n`: satisfies `Correct`,
`WellFormed`, `IsSeedKeyed`, `Efficient`, `LeakBindKCT`, and `LeakBindKPK` unconditionally. -/
private noncomputable def scalingInjectiveKEM (w : ℕ → ℕ) : ByteKEMFamily where
  kem n :=
    { generateKeyPair := (fun s => if s.length = w n then some (s, s) else none) <$>
        sampleBytes (w n)
      deriveKeyPair s := if s.length = w n then some (s, s) else none
      encaps ek :=
        if ek.length = w n then
          (fun ct => some (ct, ek ++ ct)) <$> sampleBytes (w n)
        else
          pure none
      decaps dk ct :=
        if dk.length = w n ∧ ct.length = w n then some (dk ++ ct) else none }
  sizes n := ⟨w n, w n, w n, w n, w n + w n⟩

private theorem scalingInjectiveKEM_correct (w : ℕ → ℕ) (n : ℕ) :
    ((scalingInjectiveKEM w).kem n).Correct := by
  refine ComponentKEM.Correct.of_derive_eq (sampleSeed := sampleBytes (w n)) rfl ?_
  intro seed keys hder ct ss hout
  simp only [scalingInjectiveKEM] at hder hout ⊢
  split_ifs at hder with hseed
  simp only [Option.some.injEq] at hder
  obtain rfl := hder.symm
  simp only [hseed, ↓reduceIte] at hout
  supp_cases hout [] with ⟨ct', hct', hEq⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq
  obtain ⟨rfl, rfl⟩ := hEq
  simp only [hseed, length_of_mem_support_sampleBytes hct', and_self, ↓reduceIte]

private theorem scalingInjectiveKEM_wellFormed (w : ℕ → ℕ) :
    (scalingInjectiveKEM w).WellFormed := fun n => by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro keys hkeys
    supp_cases hkeys [scalingInjectiveKEM] with ⟨s, hs, hEq⟩
    have hsl := length_of_mem_support_sampleBytes hs
    simp only [hsl, ↓reduceIte, Option.some.injEq] at hEq
    exact hEq ▸ ⟨hsl, hsl⟩
  · intro seed keys hder
    simp only [scalingInjectiveKEM] at hder
    split_ifs at hder with hseed
    simp only [Option.some.injEq] at hder
    exact hder ▸ ⟨hseed, hseed, hseed⟩
  · intro ek ct ss hout
    simp only [scalingInjectiveKEM] at hout
    split_ifs at hout with hek
    · supp_cases hout [] with ⟨ct', hct', hEq⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hctl := length_of_mem_support_sampleBytes hct'
      exact ⟨hek, hctl, by simp only [List.length_append, hek, hctl, scalingInjectiveKEM]⟩
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hout
  · intro dk ct ss hdec
    simp only [scalingInjectiveKEM] at hdec
    split_ifs at hdec with h
    simp only [Option.some.injEq] at hdec
    exact ⟨h.1, h.2, by rw [← hdec, List.length_append, h.1, h.2]; rfl⟩

private theorem scalingInjectiveKEM_isSeedKeyed (w : ℕ → ℕ) :
    (scalingInjectiveKEM w).IsSeedKeyed := by
  refine ⟨fun n => ?_, fun n s ek dk ct h => ?_⟩
  · simp only [scalingInjectiveKEM, ProbComp.eval_map, PMF.map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun s hs => ?_
    simp only [length_of_mem_support_sampleBytes hs, ↓reduceIte, Option.map_some]
  · simp only [scalingInjectiveKEM] at h
    split_ifs at h with hseed
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2]

private theorem scalingInjectiveKEM_efficient {w : ℕ → ℕ}
    (hw : ComputableInPolyTime w encUnary encUnary) : (scalingInjectiveKEM w).Efficient := by
  refine ⟨hw, hw, by realize_ppt [scalingInjectiveKEM], by polytime [scalingInjectiveKEM],
    by polytime [scalingInjectiveKEM]⟩

private theorem scalingInjectiveKEM_runTwoKeyBind_zero {Claim : Type} (w : ℕ → ℕ)
    (pred : List Byte → List Byte → List Byte → List Byte → Claim → Bool)
    (A : LeakBindInput (List Byte) → ProbComp Claim) (n : ℕ)
    (hFalse : ∀ s₁ s₂ c, s₁.length = w n → s₂.length = w n → pred s₁ s₁ s₂ s₂ c = false) :
    Experiment.succProbability (runTwoKeyBind (scalingInjectiveKEM w) pred A n) = 0 := by
  have hev : (ProbComp.eval (runTwoKeyBind (scalingInjectiveKEM w) pred A n)) true = 0 := by
    rw [PMF.apply_eq_zero_iff]
    intro hmem
    supp_cases hmem [runTwoKeyBind, scalingInjectiveKEM] with
      ⟨_, ⟨s₁, hs₁, rfl⟩, _, ⟨s₂, hs₂, rfl⟩, hrest⟩
    have h1 := length_of_mem_support_sampleBytes hs₁
    have h2 := length_of_mem_support_sampleBytes hs₂
    simp only [h1, h2, ↓reduceIte] at hrest
    supp_cases hrest [] with ⟨c, _, hc⟩
    exact Bool.false_ne_true ((hFalse s₁ s₂ c h1 h2).symm.trans hc.symm)
  simp only [Experiment.succProbability, Game.succProbability, hev, ENNReal.toNNReal_zero]

private theorem scalingInjectiveKEM_leakBindKCT (w : ℕ → ℕ) :
    (scalingInjectiveKEM w).LeakBindKCT := fun A _ => by
  have hzero : ∀ n, Experiment.succProbability
      (leakBindKCTGame (scalingInjectiveKEM w) A n) = 0 := fun n =>
    scalingInjectiveKEM_runTwoKeyBind_zero w
      (fun _ d₁ _ d₂ => isLeakBindKCTWin ((scalingInjectiveKEM w).kem n) d₁ d₂) A n
      fun s₁ s₂ c _ _ => by
        by_cases hwin : isLeakBindKCTWin ((scalingInjectiveKEM w).kem n) s₁ s₂ c = true
        · simp only [isLeakBindKCTWin, scalingInjectiveKEM, Bool.and_eq_true, decide_eq_true_eq,
            Option.isSome_iff_exists] at hwin
          obtain ⟨hctNe, ⟨ss, h1⟩, h2⟩ := hwin
          have h2' := (decide_eq_true_eq.mp h2).symm.trans h1
          set dk₂ := if c.sameKey = true then s₁ else s₂
          split_ifs at h1 h2' with hlen₁ hlen₂
          simp only [Option.some.injEq] at h1 h2'
          exact absurd
            (List.append_inj_right (h1.trans h2'.symm) (hlen₁.1.trans hlen₂.1.symm)) hctNe
        · exact Bool.eq_false_iff.mpr hwin
  simpa only [hzero] using negligible_zero

private theorem scalingInjectiveKEM_leakBindKPK (w : ℕ → ℕ) :
    (scalingInjectiveKEM w).LeakBindKPK := fun A _ => by
  have hzero : ∀ n, Experiment.succProbability
      (leakBindKPKGame (scalingInjectiveKEM w) A n) = 0 := fun n =>
    scalingInjectiveKEM_runTwoKeyBind_zero w
      (fun e₁ d₁ e₂ d₂ => isLeakBindKPKWin ((scalingInjectiveKEM w).kem n) e₁ e₂ d₁ d₂) A n
      fun s₁ s₂ c _ _ => by
        by_cases hwin : isLeakBindKPKWin ((scalingInjectiveKEM w).kem n) s₁ s₂ s₁ s₂ c = true
        · simp only [isLeakBindKPKWin, scalingInjectiveKEM, Bool.and_eq_true, decide_eq_true_eq,
            Option.isSome_iff_exists] at hwin
          obtain ⟨hekNe, ⟨ss, h1⟩, h2⟩ := hwin
          have h2' := (decide_eq_true_eq.mp h2).symm.trans h1
          split_ifs at h1 h2' with hlen₁ hlen₂
          simp only [Option.some.injEq] at h1 h2'
          exact absurd (List.append_inj_left (h1.trans h2'.symm) (hlen₁.1.trans hlen₂.1.symm)) hekNe
        · exact Bool.eq_false_iff.mpr hwin
  simpa only [hzero] using negligible_zero

private noncomputable def scalingNominalGroupInst (w : ℕ → ℕ) (n : ℕ) :
    NominalGroup (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) where
  generator := List.replicate (w n) (0x00 : Byte)
  serializeElement := id
  deserializeElement bs := if bs.length = w n then some bs else none
  expElem _ _ := List.replicate (w n) (0x00 : Byte)
  randomScalar s := if s.length = w n then some s else none
  sampleSeed := sampleBytes (w n)
  sampleScalar := sampleBytes (w n)
  elementToSharedSecret e := if e.length = w n then some e else none
  validScalar s := s.length = w n
  validElem e := e.length = w n

private theorem scalingNominalGroupInst_lawful (w : ℕ → ℕ) (n : ℕ) :
    (scalingNominalGroupInst w n).Lawful where
  deserialize_serialize e he := by
    simp only [scalingNominalGroupInst, id_eq] at he ⊢
    simp only [he, ↓reduceIte]
  deserializeElement_valid p e h := by
    simp only [scalingNominalGroupInst] at h ⊢
    split_ifs at h with hp
    simp only [Option.some.injEq] at h
    exact h ▸ hp
  expElem_generator_valid _ _ := List.length_replicate
  sampleScalar_valid _ hs := length_of_mem_support_sampleBytes hs
  randomScalar_valid _ _ h := by
    simp only [scalingNominalGroupInst] at h
    split_ifs at h with hs
    simp only [Option.some.injEq] at h
    exact h ▸ hs
  expElem_comm _ _ _ _ := rfl
  elementToSharedSecret_dh_isSome _ _ _ _ := by
    simp only [scalingNominalGroupInst, List.length_replicate, ↓reduceIte, Option.isSome_some]

private theorem scalingNominalGroupInst_wellFormed (w : ℕ → ℕ) (n : ℕ) :
    (scalingNominalGroupInst w n).ByteWellFormed ⟨w n, w n, w n⟩ where
  length_serializeElement _ he := he
  length_of_deserializeElement_eq_some bytes _ h := by
    simp only [scalingNominalGroupInst] at h
    split_ifs at h with hb
    exact hb
  length_of_randomScalar_eq_some seed _ h := by
    simp only [scalingNominalGroupInst] at h
    split_ifs at h with hs
    exact hs
  length_of_elementToSharedSecret_eq_some _ ss h := by
    simp only [scalingNominalGroupInst] at h
    split_ifs at h with he
    simp only [Option.some.injEq] at h
    exact h ▸ he

/-- Scaling byte-level nominal group of width `w n` with constant zero element `0^{w n}`:
satisfies `NominalGroup.Lawful`, `ByteWellFormed`, and `ByteNominalGroupFamily.Efficient`. -/
private noncomputable def scalingNominalGroup (w : ℕ → ℕ) : ByteNominalGroupFamily where
  Elem _ := List Byte
  group := scalingNominalGroupInst w
  sizes n := ⟨w n, w n, w n⟩

private theorem scalingNominalGroup_efficient {w : ℕ → ℕ}
    (hw : ComputableInPolyTime w encUnary encUnary) : (scalingNominalGroup w).Efficient :=
  { nSeed_poly := hw
    nElem_poly := hw
    sampleScalar_ppt := by realize_ppt [scalingNominalGroup, scalingNominalGroupInst]
    publicKey_poly := by
      polytime [scalingNominalGroup, scalingNominalGroupInst, NominalGroup.publicKey]
    randomScalar_poly := by polytime [scalingNominalGroup, scalingNominalGroupInst]
    dhSharedSecret_poly := by
      have h : (fun p : ℕ × List Byte × List Byte =>
          ((scalingNominalGroup w).group p.1).dhSharedSecret p.2.1 p.2.2) =
          fun p => if p.2.1.length = w p.1 then some (List.replicate (w p.1) (0x00 : Byte))
            else none := funext fun ⟨n, e, sk⟩ => by
        simp only [scalingNominalGroup, scalingNominalGroupInst, NominalGroup.dhSharedSecret,
          NominalGroup.expToElem]
        split_ifs <;> simp [List.length_replicate]
      rw [h]
      polytime }

/-- Scaling non-vacuity witness: on `wPQ n = 2 * n + 2`, `wT n = n + 1`, `m n = n + 1`,
`k n = n + 1` (so `8 * m n + n ≤ 8 * wPQ n` and strict stretch `m n + k n < wPQ n + wT n` hold
for every `n`), every component hypothesis of `kemPQStarByte` (`Correct`, `WellFormed`,
`IsSeedKeyed`, `Efficient`, `LeakBindKCT`, `LeakBindKPK`) and both `not_cgSharedSeed` /
`not_ckSharedSeed` breaks are jointly satisfiable unconditionally, and any `PseudorandomGenerator`
stretching `8 * (n + 1)` bits to `8 * (3 * n + 3)` bits directly discharges both joint separation
theorems `cgSharedSeed_standardModel_sameKey_separation` and
`ckSharedSeed_standardModel_sameKey_separation`. -/
private example (G_word : List Bool → List Bool) (length : ℕ → ℕ)
    (hPRG : PseudorandomGenerator G_word length)
    (hOut : ∀ n, length (8 * (n + 1)) = 8 * (3 * n + 3))
    (H : List Bool → List Bool → List Bool) :
    let pq := scalingInjectiveKEM (fun n => 2 * n + 2)
    let grp := scalingNominalGroup (fun n => n + 1)
    let T := scalingInjectiveKEM (fun n => n + 1)
    let G := bytePRGOfWord G_word
    let m : ℕ → ℕ := fun n => n + 1
    let k : ℕ → ℕ := fun n => n + 1
    let ssTrap : ℕ → List Byte := fun n => List.replicate (4 * n + 4) (0x00 : Byte)
    let label : ℕ → List Byte := fun _ => [0x4c]
    (∀ n, m n + k n < (pq.sizes n).nSeed + (grp.sizes n).nSeed) ∧
    (∀ n, ((kemPQStarByte pq G m k ssTrap).kem n).Correct) ∧
    (kemPQStarByte pq G m k ssTrap).LeakBindKCT ∧
    (kemPQStarByte pq G m k ssTrap).LeakBindKPK ∧
    ComputationallyIndistinguishable
      (fun n => (ProbComp.eval (sampleBytes (m n + k n))).map
        (encByteList ∘ prgStarBytes G m n))
      (fun n => BitString.uniformList (8 * ((pq.sizes n).nSeed + (grp.sizes n).nSeed))) ∧
    (¬ ∀ A : KeyedKCTAdv (List Byte),
      IsPPTOn (encKeyedBindIn encByteList) encBindKCTClaim A →
      Negligible fun n => Experiment.succProbability
        (keyedLeakBindKCTGame
          (ugSharedSeedKeyGen (kemPQStarByte pq G m k ssTrap) grp (prgStarBytes G m)
            (fun i => m i + k i))
          (cgSharedSeedDecKDF (kemPQStarByte pq G m k ssTrap) grp (prgStarBytes G m) label)
          H A n)) ∧
    (¬ ∀ A : KeyedKCTAdv (List Byte),
      IsPPTOn (encKeyedBindIn encByteList) encBindKCTClaim A →
      Negligible fun n => Experiment.succProbability
        (keyedLeakBindKCTGame
          (c2priSharedSeedKeyGen (kemPQStarByte pq G m k ssTrap) T (prgStarBytes G m)
            (fun i => m i + k i))
          (c2priSharedSeedDecKDF (kemPQStarByte pq G m k ssTrap) T (prgStarBytes G m) label)
          H A n)) := by
  have hwPQ : ComputableInPolyTime (fun n : ℕ => 2 * n + 2) encUnary encUnary := by polytime
  have hwT : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary := by polytime
  have hOutSum : ∀ n, length (8 * (n + 1)) = 8 * ((2 * n + 2) + (n + 1)) := fun n => by
    have := hOut n; omega
  have hGLen : ∀ n s, s.length = n + 1 →
      (bytePRGOfWord G_word n s).length = (2 * n + 2) + (n + 1) := fun n s hs =>
    length_bytePRGOfWord hPRG.length_eq hOutSum hs
  have hGInd := computationallyIndistinguishable_bytePRGOfWord hPRG hOutSum
  have hTEnc : IsPPTOn encUnaryBytes encOptBytePair
      (fun p : ℕ × List Byte => ((scalingInjectiveKEM (fun n => n + 1)).kem p.1).encaps p.2) := by
    realize_ppt [scalingInjectiveKEM]
  have hCG := cgSharedSeed_standardModel_sameKey_separation
    (pq := scalingInjectiveKEM (fun n => 2 * n + 2))
    (grp := scalingNominalGroup (fun n => n + 1))
    (G := bytePRGOfWord G_word) (m := fun n => n + 1) (k := fun n => n + 1)
    (ssTrap := fun n => List.replicate (4 * n + 4) (0x00 : Byte)) (label := fun _ => [0x4c]) H
    (computableInPolyTime_bytePRGOfWord hPRG.polyTime) hGLen hGInd hwT hwT
    (fun n => by dsimp only [scalingInjectiveKEM]; omega) (by polytime)
    (fun n => by simp only [List.length_replicate, scalingInjectiveKEM]; omega)
    (scalingInjectiveKEM_correct _) (scalingInjectiveKEM_wellFormed _)
    (scalingInjectiveKEM_isSeedKeyed _) (scalingInjectiveKEM_efficient hwPQ)
    (scalingInjectiveKEM_leakBindKCT _) (scalingInjectiveKEM_leakBindKPK _)
    (scalingNominalGroup_efficient hwT) (scalingNominalGroupInst_lawful _)
    (scalingNominalGroupInst_wellFormed _) (fun n => by dsimp only [scalingInjectiveKEM]; omega)
    (fun n s hs => by simp only [scalingInjectiveKEM] at hs ⊢; simp [hs])
    (fun n s hs => by
      simp only [scalingNominalGroup, scalingNominalGroupInst] at hs ⊢
      simp [hs])
  have hCK := ckSharedSeed_standardModel_sameKey_separation
    (pq := scalingInjectiveKEM (fun n => 2 * n + 2))
    (T := scalingInjectiveKEM (fun n => n + 1))
    (G := bytePRGOfWord G_word) (m := fun n => n + 1) (k := fun n => n + 1)
    (ssTrap := fun n => List.replicate (4 * n + 4) (0x00 : Byte)) (label := fun _ => [0x4c]) H
    (computableInPolyTime_bytePRGOfWord hPRG.polyTime) hGLen hGInd hwT hwT
    (fun n => by dsimp only [scalingInjectiveKEM]; omega) (by polytime)
    (fun n => by simp only [List.length_replicate, scalingInjectiveKEM]; omega)
    (scalingInjectiveKEM_correct _) (scalingInjectiveKEM_wellFormed _)
    (scalingInjectiveKEM_isSeedKeyed _) (scalingInjectiveKEM_efficient hwPQ)
    (scalingInjectiveKEM_leakBindKCT _) (scalingInjectiveKEM_leakBindKPK _)
    (scalingInjectiveKEM_wellFormed _) (scalingInjectiveKEM_correct _) hwPQ hwT hTEnc
    (fun n => by dsimp only [scalingInjectiveKEM]; omega)
    (fun n s hs => by simp only [scalingInjectiveKEM] at hs ⊢; simp [hs])
    (fun n s hs => by simp only [scalingInjectiveKEM] at hs ⊢; simp [hs])
    (fun n ek hek hnone => by
      simp only [scalingInjectiveKEM] at hek hnone
      simp only [hek, ↓reduceIte, ProbComp.eval_map, PMF.mem_support_map_iff,
        reduceCtorEq, and_false, exists_false] at hnone)
  exact ⟨fun n => by dsimp only [scalingInjectiveKEM, scalingNominalGroup]; omega,
    hCG.2.2.2.1, hCG.2.2.2.2.2.2.2.1, hCG.2.2.2.2.2.2.2.2.1, hCG.2.2.1,
    hCG.2.2.2.2.2.2.2.2.2, hCK.2.2.2.2.2.2.2.2.2⟩

end NonVacuity

end Cslib.Crypto.Protocols.KEM.HybridCombiner
