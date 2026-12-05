/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CramerShoup
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.FourHop

/-!
# Concrete conditional reduction steps for Cramer–Shoup encryption

This module gives **conditional reduction steps** (not standalone security headlines) toward a
concrete `(t, q, ε)` single-challenge IND-CCA2 (1CCA) bound for Multiplicative Cramer–Shoup
encryption ($\mathcal{E}_{\mathrm{MCS}}$) in the framework of `Game.IndistinguishableWithin`,
adapted from [BonehShoup2023], Exercise 12.27 (printed pp. 521–522) and Theorem 12.9 / equation
(12.19) (printed pp. 488–493).

Boneh–Shoup Theorem 12.9 and equation (12.19) state the hybrid Cramer–Shoup scheme using KDF and
symmetric-encryption terms, while Exercise 12.27 gives the associated-data multiplicative variant
under ordinary DDH and collision resistance. Our formal adaptation specializes to the native
keyed-hash family `F.withKey` (transferring concrete DDH from the base family `F` via
`ddhWithKey_of_ddhWithin` / `ddhSampleKey`), no associated data (`hasAD = false`) in the native
step, the two-run single-bit reduction (`false` and `true`), and `sampleModNat` exponent sampling
loss (`42 / 2 ^ n`, plus `16 / 2 ^ n` for native key generation and encryption).

An adversary is measured by a named resource structure `r : CramerShoupResources`
(`WithinCramerShoupResources`): it makes at most `r.phase1Queries` honest Phase 1 decryption
queries, at most `r.phase2Queries` Phase 2 queries ranging over states and ciphertexts from the
modified Game 3.5 experiment (`HonestPhase2QueryBound`, using the DH-oracle Phase 1 handler), the
DDH reductions `cramerShoupMsgToDDHDistinguisher` constructed from it run within step profile
`r.ddhTime`, and the collision finders `cramerShoupMsgToCollisionFinder` constructed from it run
within step profile `r.collisionTime`, for both challenge bits. Because `WithinCramerShoupResources`
carries running-time certificates directly on the constructed reductions (the library does not yet
extract `ComputesInTimeOn` for simulated oracle interpretation), the theorems below are named
`…_of_reduction_le` and scoped strictly as conditional reduction steps (`manual/workflows/
probabilistic-workflows.md`). Likewise, because `WithinDDHProfile` and `WithinCollisionProfile`
bound halting transitions without bounding finite-control size (`#5285`, `#11120`), no concrete-to-
asymptotic recovery theorem is claimed. Uniform strict-PPT asymptotic security remains
`DDH.cramerShoupMsgIdealINDCCA2` and `DDH.indcca2On_cramerShoup`.

In the native conditional reduction step `indcca2Within_cramerShoup_of_reduction_le`, the extra
scheme-level effectivity hypotheses (`ComputableInPolyTime` for `d`, `H`, and `isElem`, and
polynomially bounded `d` bit-lengths) required for strict PPT of `(cramerShoupKeyGenProb,
cramerShoupEncryptProb, cramerShoupDecryptOpt)` are omitted because the finite conditional step
makes no strict-PPT claim on the scheme itself.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.CramerShoupResources`: named concrete `(ddhTime,
  collisionTime, phase1Queries, phase2Queries)` resource bundle.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinCramerShoupResources`: conditional resource predicate
  on 1CCA adversaries (including constructed-reduction step profiles).

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.cramerShoupConcreteError`: explicit finite concrete 1CCA error
  surface.
* `Cslib.Crypto.PrimeOrderGroupFamily.indcca2Within_cramerShoupMsgCCA2Game_of_reduction_le`:
  conditional reduction step for the ideal-sampling `cramerShoupMsgCCA2Game`.
* `Cslib.Crypto.PrimeOrderGroupFamily.indcca2Within_cramerShoup_of_reduction_le`: conditional
  reduction step for the native `cca2GameOn` scheme, lifting base concrete DDH on `F` to
  `F.withKey` via `ddhWithKey_of_ddhWithin`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 12.5.3
  (Theorem 12.9 and equation (12.19), printed pp. 488–493) and Exercise 12.27 (printed pp. 521–522).
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Encryption Game
open scoped NNReal

variable (F : PrimeOrderGroupFamily)

/-- Named concrete resource bundle for conditional Multiplicative Cramer–Shoup reduction steps:
`ddhTime` and `collisionTime` bound the constructed DDH distinguishers and collision finders, and
`phase1Queries` and `phase2Queries` bound Phase 1 and modified-game Phase 2 decryption queries. -/
structure CramerShoupResources where
  /-- Step profile bounding `cramerShoupMsgToDDHDistinguisher` for both challenge bits. -/
  ddhTime : ℕ → ℕ
  /-- Step profile bounding `cramerShoupMsgToCollisionFinder` for both challenge bits. -/
  collisionTime : ℕ → ℕ
  /-- Honest Phase 1 decryption-query bound (`HonestPhase1QueryBound`). -/
  phase1Queries : ℕ
  /-- Modified-game Phase 2 decryption-query bound (`HonestPhase2QueryBound`). -/
  phase2Queries : ℕ

/-- Conditional concrete resources `r : CramerShoupResources` of a 1CCA adversary against
Multiplicative Cramer–Shoup at parameter `n`: honest Phase 1 decryption-query bound
`r.phase1Queries`, modified-game Phase 2 decryption-query bound `r.phase2Queries` (ranging over
states and ciphertexts of `HonestPhase2QueryBound` under the DH-oracle Phase 1 handler), and step
profiles `r.ddhTime` and `r.collisionTime` on the constructed reductions
`cramerShoupMsgToDDHDistinguisher` and `cramerShoupMsgToCollisionFinder` for both challenge bits.
-/
def WithinCramerShoupResources (hasAD : Bool) {Msg AD : Type}
    (encodeMsg : F.Desc × Msg → List Bool) (encodeAD : F.Desc × AD → List Bool)
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool) (n : ℕ) (r : CramerShoupResources)
    (adversary : ADCCA2AdversaryOf Msg AD) : Prop :=
  F.HonestPhase1QueryBound setup adversary n r.phase1Queries ∧
  F.HonestPhase2QueryBound hasAD encodeAD setup H isElem adversary n r.phase2Queries ∧
  (∀ bit, F.WithinDDHProfile n r.ddhTime
    (F.cramerShoupMsgToDDHDistinguisher hasAD encodeMsg encodeAD H isElem adversary bit)) ∧
  ∀ bit, WithinCollisionProfile F.encDesc n r.collisionTime
    (F.cramerShoupMsgToCollisionFinder hasAD encodeMsg encodeAD H isElem adversary bit)

/-- The explicit finite concrete 1CCA error for resources `r : CramerShoupResources`, DDH error
`εD`, collision error `εC`, and group-order lower bound `m`. -/
noncomputable def cramerShoupConcreteError (εD εC : ℕ → (ℕ → ℕ) → ℝ≥0) (m : ℕ → ℕ) (n : ℕ)
    (r : CramerShoupResources) : ℝ≥0 :=
  2 * εD n r.ddhTime + 2 * εC n r.collisionTime +
    ((2 * r.phase1Queries + 2 * r.phase2Queries + 2 : ℕ) : ℝ≥0) / (m n : ℝ≥0) + 42 / 2 ^ n

/-- **Conditional reduction step toward Multiplicative Cramer–Shoup 1CCA security, not a standalone
security headline** (adapted from [BonehShoup2023], Exercise 12.27, printed pp. 521–522, and
Theorem 12.9 / eq. (12.19), printed pp. 488–493, omitting symmetric/KDF terms and adapting to exact
ideal exponent draws plus `sampleModNat` reduction loss `42 / 2 ^ n`). Because
`WithinCramerShoupResources` assumes step-profile bounds directly on the constructed reductions
`cramerShoupMsgToDDHDistinguisher` and `cramerShoupMsgToCollisionFinder` alongside
`HonestPhase1QueryBound` and the modified-game `HonestPhase2QueryBound`, this lemma acts only as a
conditional transfer step (`DDH.cramerShoupMsgIdealINDCCA2` proves asymptotic strict-PPT security).
-/
theorem indcca2Within_cramerShoupMsgCCA2Game_of_reduction_le (hasAD : Bool) {Msg AD : Type}
    (encodeMsg : F.Desc × Msg → List Bool) (encodeAD : F.Desc × AD → List Bool)
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (hAD : ∀ p, hasAD = true ∨ encodeAD p = [])
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    {εD εC : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHProfile εD)
    (hCR : SuccWithin (collisionGameFor setup (F.cramerShoupHashMod H)
      fun _ => F.isCramerShoupHashInput hasAD isElem) (WithinCollisionProfile F.encDesc) εC) :
    IndistinguishableWithin
      (fun adversary n =>
        F.cramerShoupMsgCCA2Game hasAD encodeMsg encodeAD setup H isElem adversary false n)
      (fun adversary n =>
        F.cramerShoupMsgCCA2Game hasAD encodeMsg encodeAD setup H isElem adversary true n)
      (F.WithinCramerShoupResources hasAD encodeMsg encodeAD setup H isElem)
      (cramerShoupConcreteError εD εC m) := by
  rintro n r adversary ⟨hq₁, hq₂, hD, hC⟩
  refine (F.advantage_cramerShoupMsgCCA2Game_le_ideal_of_honest_bounds hasAD encodeMsg encodeAD
    setup H isElem hmem hAD adversary n r.phase1Queries r.phase2Queries (m n) (hm0 n)
    (hm n) hq₁ hq₂).trans ?_
  have hddh : Game.advantage
      (F.ddhRealGame setup
        (F.cramerShoupMsgToDDHDistinguisher hasAD encodeMsg encodeAD H isElem adversary false) n)
      (F.ddhRandomGame setup
        (F.cramerShoupMsgToDDHDistinguisher hasAD encodeMsg encodeAD H isElem adversary false) n) +
    Game.advantage
      (F.ddhRealGame setup
        (F.cramerShoupMsgToDDHDistinguisher hasAD encodeMsg encodeAD H isElem adversary true) n)
      (F.ddhRandomGame setup
        (F.cramerShoupMsgToDDHDistinguisher hasAD encodeMsg encodeAD H isElem adversary true) n) ≤
      2 * εD n r.ddhTime := by
    rw [two_mul]
    exact add_le_add (hDDH n r.ddhTime _ (hD false)) (hDDH n r.ddhTime _ (hD true))
  have hcr : Game.succProbability
      (collisionGameFor setup (F.cramerShoupHashMod H)
        (fun _ => F.isCramerShoupHashInput hasAD isElem)
        (F.cramerShoupMsgToCollisionFinder hasAD encodeMsg encodeAD H isElem adversary false) n) +
    Game.succProbability
      (collisionGameFor setup (F.cramerShoupHashMod H)
        (fun _ => F.isCramerShoupHashInput hasAD isElem)
        (F.cramerShoupMsgToCollisionFinder hasAD encodeMsg encodeAD H isElem adversary true) n) ≤
      2 * εC n r.collisionTime := by
    rw [two_mul]
    exact add_le_add (hCR n r.collisionTime _ (hC false)) (hCR n r.collisionTime _ (hC true))
  simp only [cramerShoupCCA2Bound, cramerShoupConcreteError]
  calc _ = _ + _ + _ + _ := by ring
    _ ≤ _ := add_le_add (add_le_add (add_le_add hddh hcr) le_rfl) le_rfl

/-- **Conditional reduction step toward native Multiplicative Cramer–Shoup 1CCA security, not a
standalone security headline** (formal adaptation of [BonehShoup2023], Exercise 12.27, printed
pp. 521–522, proved by the method of Theorem 12.9, printed pp. 488–493, specialized to keyed-hash
DDH via `ddhWithKey_of_ddhWithin`, no associated data `hasAD = false`, two-run single-bit reduction,
and `sampleModNat` loss `+ 16 / 2 ^ n`). Given a base concrete DDH bound on `F` for setup
`fun n => PMF.pure (d n)`, polynomial-time `keyLen`, and a keyed collision bound on
`F.withKeySetup`, there exist glue constants `(c, k)` (from `ddhSampleKey`) bounding the native
`cca2GameOn` advantage for every adversary satisfying `F.withKey.WithinCramerShoupResources`.
Because that resource predicate constrains the constructed reductions and modified-game Phase 2
queries, and because the scheme-level effectivity hypotheses for `d`, `H`, and `isElem` are
omitted at this finite step, this theorem does not assert strict PPT or asymptotic security
(`DDH.indcca2On_cramerShoup` supplies the full asymptotic strict-PPT theorem). -/
theorem indcca2Within_cramerShoup_of_reduction_le {H : F.withKey.Desc × List Bool → List Bool}
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    {d : ℕ → F.Desc} {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n)
    (hm : ∀ n, m n ≤ F.order (d n)) {εD εC : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (d n))
      (F.ddhRandomGame fun n => PMF.pure (d n)) F.WithinDDHProfile εD)
    (hCR : SuccWithin (collisionGameFor (F.withKeySetup (fun n => PMF.pure (d n)) keyLen)
      (F.withKey.cramerShoupHashMod H)
      fun _ => F.withKey.isCramerShoupHashInput false (F.isElemWithKey isElem))
      (WithinCollisionProfile F.withKey.encDesc) εC) :
    ∃ c k : ℕ, IndistinguishableWithin
      (fun adversary n => ProbComp.eval
        (cca2GameOn (F.cramerShoupValid isElem d) encBits (F.cramerShoupKeyGenProb d keyLen)
          (F.cramerShoupEncryptProb H d) (F.cramerShoupDecryptOpt H isElem d) adversary false n))
      (fun adversary n => ProbComp.eval
        (cca2GameOn (F.cramerShoupValid isElem d) encBits (F.cramerShoupKeyGenProb d keyLen)
          (F.cramerShoupEncryptProb H d) (F.cramerShoupDecryptOpt H isElem d) adversary true n))
      (fun n r (adversary : WordCCA2Adversary) =>
        F.withKey.WithinCramerShoupResources false Prod.snd (fun _ => [])
          (F.withKeySetup (fun n => PMF.pure (d n)) keyLen) H (F.isElemWithKey isElem) n r
          adversary.toADUnit)
      fun n r =>
        cramerShoupConcreteError (fun n T => εD n (seqTime (gluePoly c k) (stepEnvelope T)))
          εC m n r + 16 / 2 ^ n := by
  obtain ⟨c, k, hDDHKey⟩ := ddhWithKey_of_ddhWithin hkeyLen hDDH
  refine ⟨c, k, fun n r adversary hA => ?_⟩
  have horder : ∀ n, ∀ p ∈ (F.withKeySetup (fun n => PMF.pure (d n)) keyLen n).support,
      m n ≤ F.withKey.order p := fun n p hp => by
    obtain ⟨hd', -⟩ := F.mem_support_withKeySetup (d := p.1) (k := p.2) hp
    simpa only [PrimeOrderGroupFamily.withKey, (PMF.mem_support_pure_iff _ _).mp hd'] using hm n
  have hideal :=
    F.withKey.indcca2Within_cramerShoupMsgCCA2Game_of_reduction_le false Prod.snd (fun _ => [])
      (F.withKeySetup (fun n => PMF.pure (d n)) keyLen) H (F.isElemWithKey isElem)
      (F.isElemWithKey_iff hmem) (fun _ => .inr rfl) hm0 horder hDDHKey hCR n r
      adversary.toADUnit hA
  have h₀ := F.advantage_cca2GameOn_cramerShoupGroupCCA2Game_le H isElem hmem d keyLen adversary
    false n
  have h₁ := F.advantage_cca2GameOn_cramerShoupGroupCCA2Game_le H isElem hmem d keyLen adversary
    true n
  have h16 : (16 : ℝ≥0) / 2 ^ n = 8 / 2 ^ n + 8 / 2 ^ n := by rw [← add_div]; norm_num
  refine (Game.advantage_four_hop_le h₀ h₁).trans ?_
  dsimp only
  rw [h16]
  calc (8 / 2 ^ n : ℝ≥0) + _ + 8 / 2 ^ n = _ + (8 / 2 ^ n + 8 / 2 ^ n) := by ring
    _ ≤ _ := add_le_add hideal le_rfl

end Cslib.Crypto.PrimeOrderGroupFamily
