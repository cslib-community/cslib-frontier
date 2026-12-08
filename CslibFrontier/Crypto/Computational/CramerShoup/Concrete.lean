/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant.Concrete
public import CslibFrontier.Crypto.Computational.CramerShoup
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.FourHop

/-!
# Conditional intermediate reduction steps for Multiplicative Cramer–Shoup

Conditional intermediate concrete 1CCA reduction steps for Multiplicative Cramer–Shoup
(`Cslib.Crypto.PrimeOrderGroupFamily.cramerShoupMsgCCA2Game`—an exact-uniform ideal PMF game—and
the native `Encryption.cca2GameOn` scheme `(cramerShoupValid, cramerShoupKeyGenProb,
cramerShoupEncryptProb, cramerShoupDecryptOpt)`) against `CramerShoupControlResources` (`q1`, `q2`,
`ddh : ControlProfile`, `collision : ControlProfile`) satisfying
`WithinCramerShoupControlResources`.

These theorems are NOT self-contained concrete 1CCA bounds and do not yet match [BonehShoup2023],
Theorem 12.9 / Exercise 12.27: `WithinCramerShoupControlResources` is a type-(iv) caller-supplied
predicate assuming `WithinDDHControl` and `WithinCollisionControl` bounds directly on the proof's
constructed DDH distinguishers and CRHF collision finders rather than deriving them from a control
budget on the 1CCA adversary (`#4088`, `#5285`). Because `WithinDDHControl` and
`WithinCollisionControl` fix work-tape counts and control-state cardinalities independent of `n`
(`#5285`, `#11120`), those assumptions exclude exponential prefix-trie lookup tables and compose
with `ddhWithKey_controlWithin` for key-attached setups (`F.withKey`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.CramerShoupControlResources`: concrete `(q1, q2, ddh,
  collision)` resource bundle with finite-control DDH and CRHF profiles.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinCramerShoupControlResources`: caller-supplied honest
  query and reduction finite-control predicate.
* `Cslib.Crypto.PrimeOrderGroupFamily.cramerShoupMsgConcreteBound`,
  `Cslib.Crypto.PrimeOrderGroupFamily.cramerShoupConcreteBound`: explicit concrete 1CCA error
  surfaces.

## Main results

* `PrimeOrderGroupFamily.indcca2ControlWithin_cramerShoupMsgCCA2Game_ideal_of_reduction_le`:
  conditional intermediate reduction step for the ideal `cramerShoupMsgCCA2Game` (`#4088`, `#5285`).
* `Cslib.Crypto.PrimeOrderGroupFamily.indcca2ControlWithin_cramerShoup_of_reduction_le`:
  conditional intermediate reduction step for native `Encryption.cca2GameOn` under `F.withKey` DDH
  and CRHF reduction assumptions.
* `Cslib.Crypto.PrimeOrderGroupFamily.indcca2ControlWithin_cramerShoup_of_baseDDH_reduction_le`:
  conditional intermediate reduction step lifting `WithinDDHControl F` directly via
  `ddhWithKey_controlWithin`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Encryption Game Turing.MultiTapeTM
open scoped NNReal

variable (F : PrimeOrderGroupFamily)

/-- Concrete 1CCA resource bundle for Multiplicative Cramer–Shoup: phase-1/2 query budgets and
finite-control `ControlProfile`s for the DDH distinguishers and collision finders. -/
structure CramerShoupControlResources where
  /-- Phase-1 decryption query bound before seeing the challenge ciphertext. -/
  q1 : ℕ
  /-- Phase-2 decryption query bound after seeing the challenge ciphertext. -/
  q2 : ℕ
  /-- Finite-control profile for the DDH reduction distinguishers. -/
  ddh : ControlProfile
  /-- Finite-control profile for the hash collision finders. -/
  collision : ControlProfile

/-- Concrete admissibility predicate for a 1CCA adversary relative to explicit reduction
finite-control resources `CramerShoupControlResources`. -/
@[expose] def WithinCramerShoupControlResources
    (hasAD : Bool) {Msg AD : Type} (encodeMsg : F.Desc × Msg → List Bool)
    (encodeAD : F.Desc × AD → List Bool) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (n : ℕ) (r : CramerShoupControlResources) (adversary : ADCCA2AdversaryOf Msg AD) : Prop :=
  F.HonestPhase1QueryBound setup adversary n r.q1 ∧
    F.HonestPhase2QueryBound hasAD encodeAD setup H isElem adversary n r.q2 ∧
    (∀ bit, WithinDDHControl F n r.ddh
      (F.cramerShoupMsgToDDHDistinguisher hasAD encodeMsg encodeAD H isElem adversary bit)) ∧
    (∀ bit, WithinCollisionControl F.encDesc n r.collision
      (F.cramerShoupMsgToCollisionFinder hasAD encodeMsg encodeAD H isElem adversary bit))

/-- Explicit concrete ideal-game 1CCA bound from `εDDH`, `εCR`, order bound `m n`, and query caps
`(r.q1, r.q2)` (after [BonehShoup2023], equation (12.19)). -/
@[expose] noncomputable def cramerShoupMsgConcreteBound (εDDH εCR : ℕ → ControlProfile → ℝ≥0)
    (m : ℕ → ℕ) (n : ℕ) (r : CramerShoupControlResources) : ℝ≥0 :=
  2 * εDDH n r.ddh + 2 * εCR n r.collision +
    ((2 * r.q1 + 2 * r.q2 + 2 : ℕ) : ℝ≥0) / (m n : ℝ≥0) + 42 / 2 ^ n

/-- Explicit concrete native-game 1CCA bound accounting for the `16 / 2 ^ n` key-generation and
encryption sampling loss alongside `cramerShoupMsgConcreteBound`. -/
@[expose] noncomputable def cramerShoupConcreteBound (εDDH εCR : ℕ → ControlProfile → ℝ≥0)
    (m : ℕ → ℕ) (n : ℕ) (r : CramerShoupControlResources) : ℝ≥0 :=
  2 * εDDH n r.ddh + 2 * εCR n r.collision +
    ((2 * r.q1 + 2 * r.q2 + 2 : ℕ) : ℝ≥0) / (m n : ℝ≥0) + 58 / 2 ^ n

/-- Conditional intermediate reduction step for the exact-uniform ideal PMF game
`cramerShoupMsgCCA2Game` (not a standalone concrete 1CCA theorem or [BonehShoup2023],
Theorem 12.9 / Exercise 12.27). Assumes caller-supplied type-(iv)
`WithinCramerShoupControlResources` finite-control bounds directly on the proof's constructed DDH
distinguishers and CRHF collision finders rather than deriving them from a budget on the 1CCA
adversary (`#4088`, `#5285`). -/
theorem indcca2ControlWithin_cramerShoupMsgCCA2Game_ideal_of_reduction_le
    (hasAD : Bool) {Msg AD : Type} (encodeMsg : F.Desc × Msg → List Bool)
    (encodeAD : F.Desc × AD → List Bool) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (hAD : ∀ p, hasAD = true ∨ encodeAD p = [])
    {εDDH εCR : ℕ → ControlProfile → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHControl F) εDDH)
    (hCR : SuccWithin
      (collisionGameFor setup (F.cramerShoupHashMod H)
        fun _ => F.isCramerShoupHashInput hasAD isElem)
      (WithinCollisionControl F.encDesc) εCR)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n)
    (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d) :
    IndistinguishableWithin
      (fun adversary n =>
        F.cramerShoupMsgCCA2Game hasAD encodeMsg encodeAD setup H isElem adversary false n)
      (fun adversary n =>
        F.cramerShoupMsgCCA2Game hasAD encodeMsg encodeAD setup H isElem adversary true n)
      (F.WithinCramerShoupControlResources hasAD encodeMsg encodeAD setup H isElem)
      (cramerShoupMsgConcreteBound εDDH εCR m) := by
  intro n r adversary ⟨hq1, hq2, hddh, hcr⟩
  refine (F.advantage_cramerShoupMsgCCA2Game_le_ideal_of_honest_bounds hasAD encodeMsg encodeAD
    setup H isElem hmem hAD adversary n r.q1 r.q2 (m n) (hm0 n) (hm n) hq1 hq2).trans ?_
  have hd0 := hDDH n r.ddh _ (hddh false)
  have hd1 := hDDH n r.ddh _ (hddh true)
  have hc0 := hCR n r.collision _ (hcr false)
  have hc1 := hCR n r.collision _ (hcr true)
  dsimp only [cramerShoupCCA2Bound, cramerShoupMsgConcreteBound]
  calc
    _ ≤ εDDH n r.ddh + εDDH n r.ddh + εCR n r.collision + εCR n r.collision +
        ((2 * r.q1 + 2 * r.q2 + 2 : ℕ) : ℝ≥0) / (m n : ℝ≥0) + 42 / 2 ^ n := by gcongr
    _ = 2 * εDDH n r.ddh + 2 * εCR n r.collision +
        ((2 * r.q1 + 2 * r.q2 + 2 : ℕ) : ℝ≥0) / (m n : ℝ≥0) + 42 / 2 ^ n := by ring

/-- Conditional intermediate reduction step for native Cramer–Shoup (`cca2GameOn` of
`(cramerShoupValid, cramerShoupKeyGenProb, cramerShoupEncryptProb, cramerShoupDecryptOpt)`),
wrapping `indcca2ControlWithin_cramerShoupMsgCCA2Game_ideal_of_reduction_le` across
`advantage_cca2GameOn_cramerShoupGroupCCA2Game_le`. Not a standalone concrete 1CCA theorem: still
assumes type-(iv) `WithinDDHControl F.withKey` and `WithinCollisionControl F.withKey.encDesc`
bounds on the proof's constructed reductions rather than a budget on the adversary (`#4088`,
`#5285`). -/
theorem indcca2ControlWithin_cramerShoup_of_reduction_le
    {H : F.withKey.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : ℕ → F.Desc) (keyLen : ℕ → ℕ)
    {εDDH εCR : ℕ → ControlProfile → ℝ≥0}
    (hDDH : IndistinguishableWithin
      (F.withKey.ddhRealGame (F.withKeySetup (fun n => PMF.pure (d n)) keyLen))
      (F.withKey.ddhRandomGame (F.withKeySetup (fun n => PMF.pure (d n)) keyLen))
      (WithinDDHControl F.withKey) εDDH)
    (hCR : SuccWithin
      (collisionGameFor (F.withKeySetup (fun n => PMF.pure (d n)) keyLen)
        (F.withKey.cramerShoupHashMod H)
        fun _ => F.withKey.isCramerShoupHashInput false (F.isElemWithKey isElem))
      (WithinCollisionControl F.withKey.encDesc) εCR)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, m n ≤ F.order (d n)) :
    IndistinguishableWithin
      (fun (adversary : WordCCA2Adversary) n =>
        ProbComp.eval (cca2GameOn (F.cramerShoupValid isElem d) encBits
          (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
          (F.cramerShoupDecryptOpt H isElem d) adversary false n))
      (fun (adversary : WordCCA2Adversary) n =>
        ProbComp.eval (cca2GameOn (F.cramerShoupValid isElem d) encBits
          (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
          (F.cramerShoupDecryptOpt H isElem d) adversary true n))
      (fun n r (adversary : WordCCA2Adversary) =>
        F.withKey.WithinCramerShoupControlResources false Prod.snd (fun _ => [])
          (F.withKeySetup (fun n => PMF.pure (d n)) keyLen) H (F.isElemWithKey isElem) n r
          adversary.toADUnit)
      (cramerShoupConcreteBound εDDH εCR m) := by
  intro n r adversary hA
  have hideal := F.withKey.indcca2ControlWithin_cramerShoupMsgCCA2Game_ideal_of_reduction_le false
    Prod.snd (fun _ => []) (F.withKeySetup (fun n => PMF.pure (d n)) keyLen) H
    (F.isElemWithKey isElem) (F.isElemWithKey_iff hmem) (fun _ => .inr rfl)
    hDDH hCR hm0
    (fun k p hp => by
      obtain ⟨hd', -⟩ := F.mem_support_withKeySetup (d := p.1) (k := p.2) hp
      simpa only [PrimeOrderGroupFamily.withKey, (PMF.mem_support_pure_iff _ _).mp hd']
        using hm k)
    n r adversary.toADUnit hA
  have h4 := Game.advantage_four_hop_le
    (F.advantage_cca2GameOn_cramerShoupGroupCCA2Game_le H isElem hmem d keyLen adversary false n)
    (F.advantage_cca2GameOn_cramerShoupGroupCCA2Game_le H isElem hmem d keyLen adversary true n)
  refine (h4.trans (add_le_add (add_le_add le_rfl hideal) le_rfl)).trans_eq ?_
  dsimp only [cramerShoupMsgConcreteBound, cramerShoupConcreteBound]
  ring

/-- Conditional intermediate reduction step for native Cramer–Shoup from base-group `DDH`:
composes `indcca2ControlWithin_cramerShoup_of_reduction_le` with `ddhWithKey_controlWithin` when
`keyLen` is computable in polynomial time, while retaining type-(iv) caller-supplied finite-control
assumptions on the constructed DDH and CRHF reductions (`#4088`, `#5285`). -/
theorem indcca2ControlWithin_cramerShoup_of_baseDDH_reduction_le
    {H : F.withKey.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : ℕ → F.Desc) {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {εDDH εCR : ℕ → ControlProfile → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (d n))
      (F.ddhRandomGame fun n => PMF.pure (d n)) (WithinDDHControl F) εDDH)
    (hCR : SuccWithin
      (collisionGameFor (F.withKeySetup (fun n => PMF.pure (d n)) keyLen)
        (F.withKey.cramerShoupHashMod H)
        fun _ => F.withKey.isCramerShoupHashInput false (F.isElemWithKey isElem))
      (WithinCollisionControl F.withKey.encDesc) εCR)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, m n ≤ F.order (d n)) :
    ∃ kGlue sGlue c dGlue : ℕ, IndistinguishableWithin
      (fun (adversary : WordCCA2Adversary) n =>
        ProbComp.eval (cca2GameOn (F.cramerShoupValid isElem d) encBits
          (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
          (F.cramerShoupDecryptOpt H isElem d) adversary false n))
      (fun (adversary : WordCCA2Adversary) n =>
        ProbComp.eval (cca2GameOn (F.cramerShoupValid isElem d) encBits
          (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
          (F.cramerShoupDecryptOpt H isElem d) adversary true n))
      (fun n r (adversary : WordCCA2Adversary) =>
        F.withKey.WithinCramerShoupControlResources false Prod.snd (fun _ => [])
          (F.withKeySetup (fun n => PMF.pure (d n)) keyLen) H (F.isElemWithKey isElem) n r
          adversary.toADUnit)
      (cramerShoupConcreteBound
        (fun n B => εDDH n (ddhSampleKeyControlProfile kGlue sGlue c dGlue B)) εCR m) := by
  obtain ⟨kGlue, sGlue, c, dGlue, -, -, hwithKey⟩ := ddhWithKey_controlWithin hDDH hkeyLen
  exact ⟨kGlue, sGlue, c, dGlue,
    F.indcca2ControlWithin_cramerShoup_of_reduction_le hmem d keyLen hwithKey hCR hm0 hm⟩

end Cslib.Crypto.PrimeOrderGroupFamily
