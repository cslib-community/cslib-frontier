/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.CollisionResistantToOneWay
public import CslibFrontier.Crypto.Computational.EnhancedTargetCollisionResistant
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.SecondPreimageResistant
public import CslibFrontier.Crypto.Computational.SecondPreimageResistant.Relations
public import CslibFrontier.Crypto.Computational.SecondPreimageResistant.XorTarget
public import CslibFrontier.Crypto.Computational.TargetCollisionResistant
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT

/-!
# Concrete `(t, ε)` security of the cryptographic hash implication hierarchy

This module lifts the complete cryptographic hash hierarchy across
`CslibFrontier.Crypto.Computational.CollisionResistantToOneWay`,
`CslibFrontier.Crypto.Computational.SecondPreimageResistant.Relations`,
`CslibFrontier.Crypto.Computational.SecondPreimageResistant.XorTarget`,
`CslibFrontier.Crypto.Computational.TargetCollisionResistant`, and
`CslibFrontier.Crypto.Computational.EnhancedTargetCollisionResistant` into the concrete
resource-indexed security framework of `CslibFrontier.Crypto.Game.Concrete` (`Game.SuccWithin`):

$$\text{CRHF} \implies \text{SPR} \implies \text{OWF}, \qquad
  \text{CRHF} \implies \text{TCR} \iff \text{ETCR}, \qquad
  \text{SPR} \implies \text{TCR} \; (H(k \oplus m)), \qquad
  \text{TCR}_{\mathrm{comp}} \implies \text{TCR}_{\mathrm{tree}}.$$

Key features:
* **Non-degenerate length bounds (no hardcoded-`0` auxiliary bounds):** collision finders
  (`WithinCollisionTimeUpTo keyLen`), second-preimage finders (`WithinSPRTimeUpTo inLen`),
  inverters (`WithinOWFTimeUpTo imgLen`), two-stage target collision finders
  (`WithinTCRTimeUpTo findMaxLen` with `tcrFindInputLenBound stateLen keyLen`), and enhanced
  target collision finders (`WithinETCRTimeUpTo findMaxLen`) all carry explicit caller-supplied
  input-length schedules.
* **Exact concrete loss accounting across every implication:**
  * `CRHF → SPR` (`keyDigest H` at length `3 * n + r`, `r < 3`): factor `1`, `0` additive loss;
  * `SPR → OWF` (with `outLen n`-bit digests on `n`-bit inputs): factor `1` + exact compression
    slack `2 ^ outLen n / 2 ^ n`;
  * `CRHF → OWF` (`keyDigest H` at length `3 * n + r`, `r < 3`): factor `1` + exact guessing loss
    `(1 / 2) ^ n`;
  * `CRHF → TCR` (`tcrToCollisionFinder`): exact `PMF` equality, factor `1`, `0` loss;
  * `SPR → TCR` (`xorTargetHash H` on `validFixedLengthInput`): factor `1`, `0` loss;
  * `TCR` compression → `uowhfTreeHash`: explicit `dyadicSize ((n + 1) * maxBlocks n)`
    multiplicative loss;
  * `ETCR ↔ TCR` (`toEnhancedFinder` and `appendKeyHash` via `toTargetFinder`): factor `1`, `0`
    loss in both directions.
* **Concrete separations (non-vacuity):** `ignoreHeadBit f` preserves concrete `OneWayOn` with
  `0` loss at `n + 1` while `flipHeadBit` breaks `secondPreimageGameOn` with probability `1`;
  `plantEasyBranch k H` preserves concrete `SecondPreimageResistantOn` with `0` loss while
  `easyBranchInverter k` breaks `inversionGameOn` with probability at least `(1 / 2) ^ k` for
  all `n ≥ k`.
* **Concrete-to-asymptotic recovery:** recovers `CollisionResistantOn`,
  `SecondPreimageResistantOn`, `OneWayOn`, `TargetCollisionResistantOn`,
  `EnhancedTargetCollisionResistantOn`, and the full asymptotic implication chains directly from
  concrete `Game.SuccWithin` bounds.

## Main definitions

* `Cslib.Crypto.HashHierarchy.encHashPair`, `Cslib.Crypto.HashHierarchy.encTCRFindInput`: named
  encodings for hash collision pairs and two-stage TCR finder inputs.
* `Cslib.Crypto.HashHierarchy.WithinCollisionTime`,
  `Cslib.Crypto.HashHierarchy.WithinCollisionTimeUpTo`,
  `Cslib.Crypto.HashHierarchy.WithinSPRTime`,
  `Cslib.Crypto.HashHierarchy.WithinSPRTimeUpTo`,
  `Cslib.Crypto.HashHierarchy.WithinOWFTime`,
  `Cslib.Crypto.HashHierarchy.WithinOWFTimeUpTo`,
  `Cslib.Crypto.HashHierarchy.WithinTCRTime`,
  `Cslib.Crypto.HashHierarchy.WithinTCRTimeUpTo`,
  `Cslib.Crypto.HashHierarchy.WithinETCRTime`,
  `Cslib.Crypto.HashHierarchy.WithinETCRTimeUpTo`: concrete halting-step predicates.
* `Cslib.Crypto.HashHierarchy.tcrFindInputLenBound`: non-degenerate upper bound on
  `(encTCRFindInput (n, state, key)).length`.
* `Cslib.Crypto.HashHierarchy.tcrToCollisionFinder`: certified single-stage `CollisionFinder`
  built from a two-stage `TargetCollisionFinder`.
* `Cslib.Crypto.HashHierarchy.easyBranchInverter`: exposed concrete inverter prepending `k`
  `false` bits to the tail of a `plantEasyBranch k H` digest.

## Main results

* `Cslib.Crypto.HashHierarchy.length_encTCRFindInput_le`: verifies `tcrFindInputLenBound`.
* `Cslib.Crypto.HashHierarchy.isPPT_tcrToCollisionFinder`,
  `Cslib.Crypto.HashHierarchy.eval_targetCollisionGame_eq_collisionGame_tcrToCollisionFinder`:
  certificate and exact `PMF` identity for `CRHF → TCR`.
* `Cslib.Crypto.HashHierarchy.succWithin_secondPreimage_keyDigest_of_collision`,
  `Cslib.Crypto.HashHierarchy.succProbability_secondPreimage_keyDigest_le_of_collisionUpTo`:
  concrete `CRHF → SPR`.
* `Cslib.Crypto.HashHierarchy.succWithin_inversionOn_of_secondPreimageOn`,
  `Cslib.Crypto.HashHierarchy.succProbability_inversionOn_le_of_sprWithinTimeUpTo`:
  concrete `SPR → OWF` with `2 ^ outLen n / 2 ^ n` compression slack.
* `Cslib.Crypto.HashHierarchy.succWithin_inversion_keyDigest_of_collision`,
  `Cslib.Crypto.HashHierarchy.succProbability_inversion_keyDigest_le_of_collisionWithinTimeUpTo`:
  concrete `CRHF → OWF` with `(1 / 2) ^ n` guessing loss.
* `Cslib.Crypto.HashHierarchy.succWithin_targetCollision_of_collision`,
  `Cslib.Crypto.HashHierarchy.succWithin_xorTargetHash_of_secondPreimageOn`,
  `Cslib.Crypto.HashHierarchy.succProbability_uowhfTreeHash_le_of_tcrWithinTimeUpTo`,
  `Cslib.Crypto.HashHierarchy.succWithin_targetCollision_of_enhancedTargetCollision`,
  `Cslib.Crypto.HashHierarchy.succWithin_appendKeyHash_of_targetCollision`:
  concrete `CRHF → TCR`, `SPR → TCR`, tree domain extension, and `ETCR ↔ TCR`.
* `Cslib.Crypto.HashHierarchy.succWithin_inversionOn_ignoreHeadBit_of_oneWayOn`,
  `Cslib.Crypto.HashHierarchy.succProbability_secondPreimageOn_ignoreHeadBit_flipHeadBit`,
  `Cslib.Crypto.HashHierarchy.succWithin_secondPreimageOn_plantEasyBranch_of_secondPreimageOn`,
  `Cslib.Crypto.HashHierarchy.le_succProbability_inversionOn_plantEasyBranch`: concrete
  separations (`OWF ⇏ SPR` and `SPR ⇏ OWF` at bounded compression).
* `Cslib.Crypto.HashHierarchy.collisionResistantOn_of_withinCollisionTimeUpTo`,
  `Cslib.Crypto.HashHierarchy.secondPreimageResistantOn_of_withinSPRTimeUpTo`,
  `Cslib.Crypto.HashHierarchy.oneWayOn_of_withinOWFTimeUpTo`,
  `Cslib.Crypto.HashHierarchy.targetCollisionResistantOn_of_withinTCRTimeUpTo`,
  `Cslib.Crypto.HashHierarchy.enhancedTargetCollisionResistantOn_of_withinETCRTimeUpTo`:
  concrete-to-asymptotic recovery.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 8.11 (Definitions 8.6–8.7, equation (8.17), equation (8.18), Theorem 8.12, pp. 336–340),
  Exercise 8.23 (p. 353), and Exercise 8.27 (p. 354).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Exercise 8.4.
* [M. Naor, M. Yung, *Universal One-Way Hash Functions and their Cryptographic
  Applications*][NaorYung1989], Section 2.
-/

public section

namespace Cslib.Crypto.HashHierarchy

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Named encodings and concrete resource predicates -/

/-- Named encoding for a pair of bitstrings `(m₁, m₂)`. -/
abbrev encHashPair : (List Bool × List Bool) ↪ List Bool :=
  encProd encBits encBits

/-- Named encoding for stage 2 of a two-stage target-collision adversary `(1^n, (state, key))`. -/
abbrev encTCRFindInput : (ℕ × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

/-- Length-schedule halting step predicate on a `CollisionFinder` indexed by `(n, key.length)`. -/
@[expose] def WithinCollisionTime (_n : ℕ) (T : ℕ → ℕ → ℕ) (A : CollisionFinder) : Prop :=
  ComputesInTime encHashPair T A

/-- Scalar halting step predicate on a `CollisionFinder` up to key bit length `keyLen n`
(non-degenerate, supplied by the caller). -/
@[expose] def WithinCollisionTimeUpTo (keyLen : ℕ → ℕ) (n t : ℕ) (A : CollisionFinder) : Prop :=
  Game.WithinTimeUpTo encHashPair keyLen n t A

/-- Length-schedule halting step predicate on a `SecondPreimageFinder` indexed by
`(n, x.length)`. -/
@[expose] def WithinSPRTime (_n : ℕ) (T : ℕ → ℕ → ℕ) (A : SecondPreimageFinder) : Prop :=
  ComputesInTime encBits T A

/-- Scalar halting step predicate on a `SecondPreimageFinder` up to input bit length `inLen n`. -/
@[expose] def WithinSPRTimeUpTo (inLen : ℕ → ℕ) (n t : ℕ) (A : SecondPreimageFinder) : Prop :=
  Game.WithinTimeUpTo encBits inLen n t A

/-- Length-schedule halting step predicate on an `Inverter` indexed by `(n, y.length)`. -/
@[expose] def WithinOWFTime (_n : ℕ) (T : ℕ → ℕ → ℕ) (A : Inverter) : Prop :=
  ComputesInTime encBits T A

/-- Scalar halting step predicate on an `Inverter` up to image bit length `imgLen n`. -/
@[expose] def WithinOWFTimeUpTo (imgLen : ℕ → ℕ) (n t : ℕ) (A : Inverter) : Prop :=
  Game.WithinTimeUpTo encBits imgLen n t A

/-- Length-schedule halting step predicate on a two-stage `TargetCollisionFinder`, tracking stage-1
steps `r.1` on `encUnary` and stage-2 steps `r.2` on `encTCRFindInput`. -/
@[expose] def WithinTCRTime (_n : ℕ) (r : (ℕ → ℕ) × (ℕ → ℕ))
    (A : TargetCollisionFinder) : Prop :=
  ComputesInTimeOn encUnary encHashPair (fun k => r.1 (encUnary k).length) A.choose ∧
    ComputesInTimeOn encTCRFindInput encBits
      (fun input => r.2 (encTCRFindInput input).length)
      (fun ⟨n, state, key⟩ => A.find n state key)

/-- Scalar halting step predicate on a two-stage `TargetCollisionFinder` at stage-1 budget `r.1`
and stage-2 budget `r.2` up to encoded stage-2 input bit length `findMaxLen n`. -/
@[expose] def WithinTCRTimeUpTo (findMaxLen : ℕ → ℕ) (n : ℕ) (r : ℕ × ℕ)
    (A : TargetCollisionFinder) : Prop :=
  ∃ T₁ T₂ : ℕ → ℕ, T₁ n ≤ r.1 ∧ (∀ m ≤ findMaxLen n, T₂ m ≤ r.2) ∧
    WithinTCRTime n (T₁, T₂) A

/-- Length-schedule halting step predicate on a two-stage `EnhancedTargetCollisionFinder`. -/
@[expose] def WithinETCRTime (_n : ℕ) (r : (ℕ → ℕ) × (ℕ → ℕ))
    (A : EnhancedTargetCollisionFinder) : Prop :=
  ComputesInTimeOn encUnary encHashPair (fun k => r.1 (encUnary k).length) A.choose ∧
    ComputesInTimeOn encTCRFindInput encHashPair
      (fun input => r.2 (encTCRFindInput input).length)
      (fun ⟨n, state, key⟩ => A.find n state key)

/-- Scalar halting step predicate on a two-stage `EnhancedTargetCollisionFinder` at stage-1 budget
`r.1` and stage-2 budget `r.2` up to encoded stage-2 input bit length `findMaxLen n`. -/
@[expose] def WithinETCRTimeUpTo (findMaxLen : ℕ → ℕ) (n : ℕ) (r : ℕ × ℕ)
    (A : EnhancedTargetCollisionFinder) : Prop :=
  ∃ T₁ T₂ : ℕ → ℕ, T₁ n ≤ r.1 ∧ (∀ m ≤ findMaxLen n, T₂ m ≤ r.2) ∧
    WithinETCRTime n (T₁, T₂) A

/-- Explicit non-zero upper bound on `(encTCRFindInput (n, state, key)).length` given saved-state
bit-length bound `stateLen n` and key bit-length bound `keyLen n`. -/
@[expose] def tcrFindInputLenBound (stateLen keyLen : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * n + 2 * stateLen n + keyLen n + 2

/-- Every stage-2 TCR input `(n, state, key)` with `state.length ≤ stateLen n` and
`key.length ≤ keyLen n` has encoded length at most `tcrFindInputLenBound stateLen keyLen n`. -/
theorem length_encTCRFindInput_le (stateLen keyLen : ℕ → ℕ) {n : ℕ}
    {state key : List Bool}
    (hstate : state.length ≤ stateLen n) (hkey : key.length ≤ keyLen n) :
    (encTCRFindInput (n, state, key)).length ≤ tcrFindInputLenBound stateLen keyLen n := by
  unfold tcrFindInputLenBound
  simp only [encTCRFindInput, length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
  omega

/-! ### Schedule extraction helpers -/

private theorem exists_monotone_poly_computesInTime {β : Type} {output : β ↪ List Bool}
    {program : ℕ → List Bool → ProbComp β} (h : IsPPT output program) :
    ∃ T : ℕ → ℕ → ℕ, (∀ n, Monotone (T n)) ∧
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      ComputesInTime output T program := by
  obtain ⟨t₀, ht₀, hcomp⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp h
  obtain ⟨c, d, hle⟩ := ht₀.exists_le
  let T : ℕ → ℕ → ℕ := fun n m => c * (n + m + 1) ^ d
  refine ⟨T, fun n m₁ m₂ hm => Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d),
    PolyBounded.of_forall_le c d (fun _ => le_rfl), hcomp.mono fun n m => hle (n, m)⟩

private theorem exists_scalar_withinTimeUpTo {β : Type} {output : β ↪ List Bool}
    (auxLen : ℕ → ℕ) {program : ℕ → List Bool → ProbComp β} (h : IsPPT output program) :
    ∃ B : ℕ → ℕ, (PolynomiallyBounded auxLen → PolynomiallyBounded B) ∧
      ∀ n, Game.WithinTimeUpTo output auxLen n (B n) program := by
  obtain ⟨T, hmono, hpoly, hcomp⟩ := exists_monotone_poly_computesInTime h
  obtain ⟨c, d, hle⟩ := hpoly.exists_le
  let B : ℕ → ℕ := fun n => c * (n + auxLen n + 1) ^ d
  refine ⟨B, fun haux =>
      (PolynomiallyBounded.const c).mul
        (((PolynomiallyBounded.id.add haux).add (.const 1)).pow d),
    fun n => ⟨T, fun m hm => (hmono n hm).trans (hle (n, auxLen n)), hcomp⟩⟩

private theorem exists_twoStage_hash_schedules {β : Type} {out₂ : β ↪ List Bool}
    {choose : ℕ → ProbComp (List Bool × List Bool)}
    {find : ℕ × List Bool × List Bool → ProbComp β}
    (h₁ : IsPPTOn encUnary encHashPair choose)
    (h₂ : IsPPTOn encTCRFindInput out₂ find) :
    ∃ T₁ T₂ : ℕ → ℕ, Monotone T₁ ∧ PolynomiallyBounded T₁ ∧
      Monotone T₂ ∧ PolynomiallyBounded T₂ ∧
      ComputesInTimeOn encUnary encHashPair (fun k => T₁ (encUnary k).length) choose ∧
      ComputesInTimeOn encTCRFindInput out₂
        (fun input => T₂ (encTCRFindInput input).length) find := by
  obtain ⟨t₁, ht₁, hc₁⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp h₁
  obtain ⟨c₁, d₁, hle₁⟩ := ht₁.exists_le
  obtain ⟨t₂, ht₂, hc₂⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp h₂
  obtain ⟨c₂, d₂, hle₂⟩ := ht₂.exists_le
  let T₁ : ℕ → ℕ := fun m => c₁ * (m + 1) ^ d₁
  let T₂ : ℕ → ℕ := fun m => c₂ * (m + 1) ^ d₂
  have hm₁ : Monotone T₁ := fun _ _ hm => Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) d₁)
  have hm₂ : Monotone T₂ := fun _ _ hm => Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by omega) d₂)
  exact ⟨T₁, T₂, hm₁,
    (PolynomiallyBounded.const c₁).mul ((PolynomiallyBounded.id.add (.const 1)).pow d₁),
    hm₂,
    (PolynomiallyBounded.const c₂).mul ((PolynomiallyBounded.id.add (.const 1)).pow d₂),
    hc₁.mono hle₁, hc₂.mono hle₂⟩

private theorem exists_tcr_withinTimeUpTo (findMaxLen : ℕ → ℕ)
    {A : TargetCollisionFinder} (hA : A.IsPPT) :
    ∃ T₁ T₂ : ℕ → ℕ, Monotone T₁ ∧ PolynomiallyBounded T₁ ∧
      Monotone T₂ ∧ PolynomiallyBounded T₂ ∧
      ∀ n, WithinTCRTimeUpTo findMaxLen n (T₁ n, T₂ (findMaxLen n)) A := by
  obtain ⟨T₁, T₂, hm₁, hp₁, hm₂, hp₂, hc₁, hc₂⟩ :=
    exists_twoStage_hash_schedules hA.choose hA.find
  exact ⟨T₁, T₂, hm₁, hp₁, hm₂, hp₂, fun n => ⟨T₁, T₂, le_rfl, fun _ hm => hm₂ hm, hc₁, hc₂⟩⟩

private theorem exists_etcr_withinTimeUpTo (findMaxLen : ℕ → ℕ)
    {A : EnhancedTargetCollisionFinder} (hA : A.IsPPT) :
    ∃ T₁ T₂ : ℕ → ℕ, Monotone T₁ ∧ PolynomiallyBounded T₁ ∧
      Monotone T₂ ∧ PolynomiallyBounded T₂ ∧
      ∀ n, WithinETCRTimeUpTo findMaxLen n (T₁ n, T₂ (findMaxLen n)) A := by
  obtain ⟨T₁, T₂, hm₁, hp₁, hm₂, hp₂, hc₁, hc₂⟩ :=
    exists_twoStage_hash_schedules hA.choose hA.find
  exact ⟨T₁, T₂, hm₁, hp₁, hm₂, hp₂, fun n => ⟨T₁, T₂, le_rfl, fun _ hm => hm₂ hm, hc₁, hc₂⟩⟩

/-! ### Arrow 1: Concrete `CRHF → SPR` (zero loss on `keyDigest H`) -/

/-- Extract a concrete scalar halting schedule for `secondPreimageToCollisionFinder adversary r`
at key length bound `keyLen`. -/
theorem exists_withinCollisionTimeUpTo_secondPreimageToCollisionFinder
    (keyLen : ℕ → ℕ) {adversary : SecondPreimageFinder}
    (hadversary : IsPPT encBits adversary) (r : ℕ) :
    ∃ B : ℕ → ℕ, (PolynomiallyBounded keyLen → PolynomiallyBounded B) ∧
      ∀ n, WithinCollisionTimeUpTo keyLen n (B n)
        (secondPreimageToCollisionFinder adversary r) :=
  exists_scalar_withinTimeUpTo keyLen (isPPT_secondPreimageToCollisionFinder hadversary r)

/-- **Concrete `CRHF → SPR` (`Game.SuccWithin`, zero loss):** for a length-preserving keyed hash
family `H` and residue `r < 3`, concrete `WithinCollisionTimeUpTo keyLen` collision resistance of
`H` at parameter `n` transfers with factor `1` and loss `0` to concrete second-preimage resistance
of `CollisionResistantToOneWay.keyDigest H` at input length `3 * n + r`. -/
theorem succWithin_secondPreimage_keyDigest_of_collision
    {H : List Bool → List Bool → List Bool}
    (hlen : ∀ key message, (H key message).length = key.length)
    (keyLen inLen : ℕ → ℕ) (r : ℕ) (hr : r < 3) {ε_cr : ℕ → ℕ → ℝ≥0}
    (hcr : Game.SuccWithin
      (fun A n => ProbComp.eval (collisionGame H (fun _ _ => true) A n))
      (WithinCollisionTimeUpTo keyLen) ε_cr)
    (redTime : ℕ → ℕ → ℕ) :
    Game.SuccWithin
      (fun A n =>
        ProbComp.eval (secondPreimageGame (CollisionResistantToOneWay.keyDigest H) A (3 * n + r)))
      (fun n t A => WithinSPRTimeUpTo inLen (3 * n + r) t A ∧
        WithinCollisionTimeUpTo keyLen n (redTime n t) (secondPreimageToCollisionFinder A r))
      (fun n t => ε_cr n (redTime n t)) := by
  rintro n t A ⟨_, hred⟩
  exact (succProbability_secondPreimageGame_keyDigest_le hlen A n r hr).trans
    (hcr n (redTime n t) (secondPreimageToCollisionFinder A r) hred)

/-- **Scalar `(t, ε)` `CRHF → SPR` bound for any uniform strict PPT second-preimage finder:**
under `WithinCollisionTimeUpTo keyLen` collision resistance of `H`, every uniform strict PPT
finder `A` admits a polynomially bounded schedule `B` bounding its `secondPreimageGame` success
on `keyDigest H` at length `3 * n + r` by `ε_cr n (B n)`. -/
theorem succProbability_secondPreimage_keyDigest_le_of_collisionUpTo
    {H : List Bool → List Bool → List Bool}
    (hlen : ∀ key message, (H key message).length = key.length)
    (keyLen : ℕ → ℕ) (r : ℕ) (hr : r < 3) {ε_cr : ℕ → ℕ → ℝ≥0}
    (hcr : Game.SuccWithin
      (fun A n => ProbComp.eval (collisionGame H (fun _ _ => true) A n))
      (WithinCollisionTimeUpTo keyLen) ε_cr)
    {A : SecondPreimageFinder} (hA : IsPPT encBits A) :
    ∃ B : ℕ → ℕ, (PolynomiallyBounded keyLen → PolynomiallyBounded B) ∧
      ∀ n, Game.succProbability
          (ProbComp.eval
            (secondPreimageGame (CollisionResistantToOneWay.keyDigest H) A (3 * n + r))) ≤
        ε_cr n (B n) := by
  obtain ⟨B, hBpoly, hBwithin⟩ :=
    exists_withinCollisionTimeUpTo_secondPreimageToCollisionFinder keyLen hA r
  refine ⟨B, hBpoly, fun n => ?_⟩
  exact (succProbability_secondPreimageGame_keyDigest_le hlen A n r hr).trans
    (hcr n (B n) (secondPreimageToCollisionFinder A r) (hBwithin n))

/-! ### Arrow 2: Concrete `SPR → OWF` (with explicit `2 ^ outLen n / 2 ^ n` compression slack) -/

/-- Extract a concrete scalar halting schedule for `inverterToSecondPreimage f adversary` at input
length bound `inLen`. -/
theorem exists_withinSPRTimeUpTo_inverterToSecondPreimage
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    (inLen : ℕ → ℕ) {adversary : Inverter} (hadversary : IsPPT encBits adversary) :
    ∃ B : ℕ → ℕ, (PolynomiallyBounded inLen → PolynomiallyBounded B) ∧
      ∀ n, WithinSPRTimeUpTo inLen n (B n) (inverterToSecondPreimage f adversary) :=
  exists_scalar_withinTimeUpTo inLen (isPPT_inverterToSecondPreimage hf hadversary)

/-- **Concrete `SPR → OWF` (`Game.SuccWithin`):** when `f` maps `n`-bit inputs to `outLen n`-bit
digests, concrete `WithinSPRTimeUpTo inLen` second-preimage resistance on `valid` with bound
`ε_spr` transfers to concrete one-wayness `inversionGameOn f valid` with factor `1` and explicit
compression slack `2 ^ outLen n / 2 ^ n`. -/
theorem succWithin_inversionOn_of_secondPreimageOn
    {f : List Bool → List Bool} {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    (hlen : ∀ n (w : List Bool), w.length = n → (f w).length = outLen n)
    (inLen imgLen : ℕ → ℕ) {ε_spr : ℕ → ℕ → ℝ≥0}
    (hspr : Game.SuccWithin
      (fun A n => ProbComp.eval (secondPreimageGameOn f valid A n))
      (WithinSPRTimeUpTo inLen) ε_spr)
    (redTime : ℕ → ℕ → ℕ) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (inversionGameOn f valid A n))
      (fun n t A => WithinOWFTimeUpTo imgLen n t A ∧
        WithinSPRTimeUpTo inLen n (redTime n t) (inverterToSecondPreimage f A))
      (fun n t => ε_spr n (redTime n t) + (2 : ℝ≥0) ^ outLen n / (2 : ℝ≥0) ^ n) := by
  rintro n t A ⟨_, hred⟩
  exact (succProbability_inversionGameOn_le_secondPreimageGameOn_add (hlen n) A).trans
    (add_le_add (hspr n (redTime n t) (inverterToSecondPreimage f A) hred) le_rfl)

/-- **Scalar `(t, ε)` `SPR → OWF` bound for any uniform strict PPT inverter:** under concrete
`WithinSPRTimeUpTo inLen` second-preimage resistance, every uniform strict PPT inverter `A`
satisfies `succProbability (inversionGameOn f valid A n) ≤ ε_spr n (B n) + 2 ^ outLen n / 2 ^ n`
along a polynomially bounded schedule `B`. -/
theorem succProbability_inversionOn_le_of_sprWithinTimeUpTo
    {f : List Bool → List Bool} {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ n (w : List Bool), w.length = n → (f w).length = outLen n)
    (inLen : ℕ → ℕ) {ε_spr : ℕ → ℕ → ℝ≥0}
    (hspr : Game.SuccWithin
      (fun A n => ProbComp.eval (secondPreimageGameOn f valid A n))
      (WithinSPRTimeUpTo inLen) ε_spr)
    {A : Inverter} (hA : IsPPT encBits A) :
    ∃ B : ℕ → ℕ, (PolynomiallyBounded inLen → PolynomiallyBounded B) ∧
      ∀ n, Game.succProbability (ProbComp.eval (inversionGameOn f valid A n)) ≤
        ε_spr n (B n) + (2 : ℝ≥0) ^ outLen n / (2 : ℝ≥0) ^ n := by
  obtain ⟨B, hBpoly, hBwithin⟩ := exists_withinSPRTimeUpTo_inverterToSecondPreimage hf inLen hA
  refine ⟨B, hBpoly, fun n => ?_⟩
  exact (succProbability_inversionGameOn_le_secondPreimageGameOn_add (hlen n) A).trans
    (add_le_add (hspr n (B n) (inverterToSecondPreimage f A) (hBwithin n)) le_rfl)

/-! ### Arrow 3: Concrete `CRHF → OWF` (with explicit `(1 / 2) ^ n` guessing loss) -/

/-- Extract a concrete scalar halting schedule for `CollisionResistantToOneWay.finder H adversary r`
at key length bound `keyLen`. -/
theorem exists_withinCollisionTimeUpTo_finder
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      encHashPair encBits)
    (keyLen : ℕ → ℕ) {adversary : Inverter} (hadversary : IsPPT encBits adversary) (r : ℕ) :
    ∃ B : ℕ → ℕ, (PolynomiallyBounded keyLen → PolynomiallyBounded B) ∧
      ∀ n, WithinCollisionTimeUpTo keyLen n (B n)
        (CollisionResistantToOneWay.finder H adversary r) :=
  exists_scalar_withinTimeUpTo keyLen (CollisionResistantToOneWay.isPPT_finder hH hadversary r)

/-- **Concrete `CRHF → OWF` (`Game.SuccWithin`, Exercise 8.4):** for a length-preserving keyed
hash family `H` and residue `r < 3`, concrete `WithinCollisionTimeUpTo keyLen` collision
resistance of `H` at parameter `n` implies concrete one-wayness of
`CollisionResistantToOneWay.keyDigest H` at length `3 * n + r` with additive guessing loss
`(1 / 2) ^ n`. -/
theorem succWithin_inversion_keyDigest_of_collision
    {H : List Bool → List Bool → List Bool}
    (hlen : ∀ key message, (H key message).length = key.length)
    (keyLen imgLen : ℕ → ℕ) (r : ℕ) (hr : r < 3) {ε_cr : ℕ → ℕ → ℝ≥0}
    (hcr : Game.SuccWithin
      (fun A n => ProbComp.eval (collisionGame H (fun _ _ => true) A n))
      (WithinCollisionTimeUpTo keyLen) ε_cr)
    (redTime : ℕ → ℕ → ℕ) :
    Game.SuccWithin
      (fun A n =>
        ProbComp.eval (inversionGame (CollisionResistantToOneWay.keyDigest H) A (3 * n + r)))
      (fun n t A => WithinOWFTimeUpTo imgLen (3 * n + r) t A ∧
        WithinCollisionTimeUpTo keyLen n (redTime n t)
          (CollisionResistantToOneWay.finder H A r))
      (fun n t => ε_cr n (redTime n t) + (1 / 2 : ℝ≥0) ^ n) := by
  rintro n t A ⟨_, hred⟩
  exact (CollisionResistantToOneWay.succProbability_inversionGame_le hlen A n r hr).trans
    (add_le_add (hcr n (redTime n t) (CollisionResistantToOneWay.finder H A r) hred) le_rfl)

/-- **Scalar `(t, ε)` `CRHF → OWF` bound for any uniform strict PPT inverter.** -/
theorem succProbability_inversion_keyDigest_le_of_collisionWithinTimeUpTo
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      encHashPair encBits)
    (hlen : ∀ key message, (H key message).length = key.length)
    (keyLen : ℕ → ℕ) (r : ℕ) (hr : r < 3) {ε_cr : ℕ → ℕ → ℝ≥0}
    (hcr : Game.SuccWithin
      (fun A n => ProbComp.eval (collisionGame H (fun _ _ => true) A n))
      (WithinCollisionTimeUpTo keyLen) ε_cr)
    {A : Inverter} (hA : IsPPT encBits A) :
    ∃ B : ℕ → ℕ, (PolynomiallyBounded keyLen → PolynomiallyBounded B) ∧
      ∀ n, Game.succProbability
          (ProbComp.eval
            (inversionGame (CollisionResistantToOneWay.keyDigest H) A (3 * n + r))) ≤
        ε_cr n (B n) + (1 / 2 : ℝ≥0) ^ n := by
  obtain ⟨B, hBpoly, hBwithin⟩ := exists_withinCollisionTimeUpTo_finder hH keyLen hA r
  refine ⟨B, hBpoly, fun n => ?_⟩
  exact (CollisionResistantToOneWay.succProbability_inversionGame_le hlen A n r hr).trans
    (add_le_add (hcr n (B n) (CollisionResistantToOneWay.finder H A r) (hBwithin n)) le_rfl)

/-! ### Arrow 4: Concrete `CRHF → TCR` (exact `PMF` equality, zero loss) -/

/-- Turn a two-stage `TargetCollisionFinder` into a single-stage `CollisionFinder` by running
`adversary.choose n` and `adversary.find n state key` sequentially. -/
@[expose] noncomputable def tcrToCollisionFinder (adversary : TargetCollisionFinder) :
    CollisionFinder := fun n key => do
  let choice ← adversary.choose n
  let m₁ ← adversary.find n choice.2 key
  return (choice.1, m₁)

/-- `tcrToCollisionFinder adversary` is uniform strict PPT whenever `adversary` is PPT. -/
@[program_certificate]
theorem isPPT_tcrToCollisionFinder {adversary : TargetCollisionFinder}
    (ha : adversary.IsPPT) :
    IsPPT encHashPair (tcrToCollisionFinder adversary) := by
  have ⟨hchoose, hfind⟩ := ha
  ppt [tcrToCollisionFinder]

/-- Exact `PMF` identity between `targetCollisionGame` on `adversary` and `collisionGame` on
`tcrToCollisionFinder adversary`. -/
theorem eval_targetCollisionGame_eq_collisionGame_tcrToCollisionFinder
    (H : List Bool → List Bool → List Bool) (valid : ℕ → List Bool → Bool)
    (adversary : TargetCollisionFinder) (n : ℕ) :
    ProbComp.eval (targetCollisionGame id (fun _ k msg => H k msg) valid adversary n) =
      ProbComp.eval (collisionGame H valid (tcrToCollisionFinder adversary) n) := by
  simp only [targetCollisionGame, collisionGame, tcrToCollisionFinder, id_eq, pmf_norm]
  exact PMF.bind_comm _ _ _

/-- Extract a concrete scalar halting schedule for `tcrToCollisionFinder adversary` at key length
bound `keyLen`. -/
theorem exists_withinCollisionTimeUpTo_tcrToCollisionFinder
    (keyLen : ℕ → ℕ) {adversary : TargetCollisionFinder} (ha : adversary.IsPPT) :
    ∃ B : ℕ → ℕ, (PolynomiallyBounded keyLen → PolynomiallyBounded B) ∧
      ∀ n, WithinCollisionTimeUpTo keyLen n (B n) (tcrToCollisionFinder adversary) :=
  exists_scalar_withinTimeUpTo keyLen (isPPT_tcrToCollisionFinder ha)

/-- **Concrete `CRHF → TCR` (`Game.SuccWithin`, zero loss):** concrete `WithinCollisionTimeUpTo
keyLen` collision resistance of `H` on `valid` implies concrete target collision resistance with
factor `1` and loss `0` via `tcrToCollisionFinder`. -/
theorem succWithin_targetCollision_of_collision
    (H : List Bool → List Bool → List Bool) (valid : ℕ → List Bool → Bool)
    (keyLen findMaxLen : ℕ → ℕ) {ε_cr : ℕ → ℕ → ℝ≥0}
    (hcr : Game.SuccWithin
      (fun A n => ProbComp.eval (collisionGame H valid A n))
      (WithinCollisionTimeUpTo keyLen) ε_cr)
    (redTime : ℕ → ℕ × ℕ → ℕ) :
    Game.SuccWithin
      (fun A n =>
        ProbComp.eval (targetCollisionGame id (fun _ k msg => H k msg) valid A n))
      (fun n r A => WithinTCRTimeUpTo findMaxLen n r A ∧
        WithinCollisionTimeUpTo keyLen n (redTime n r) (tcrToCollisionFinder A))
      (fun n r => ε_cr n (redTime n r)) := by
  rintro n r A ⟨_, hred⟩
  dsimp only
  rw [eval_targetCollisionGame_eq_collisionGame_tcrToCollisionFinder]
  exact hcr n (redTime n r) (tcrToCollisionFinder A) hred

/-! ### Arrow 5: Concrete `SPR → TCR` (`xorTargetHash H`, Theorem 8.12, zero loss) -/

/-- Extract a concrete scalar halting schedule for `xorTargetToSecondPreimage adversary` at input
length bound `inLen`. -/
theorem exists_withinSPRTimeUpTo_xorTargetToSecondPreimage
    (inLen : ℕ → ℕ) {adversary : TargetCollisionFinder} (ha : adversary.IsPPT) :
    ∃ B : ℕ → ℕ, (PolynomiallyBounded inLen → PolynomiallyBounded B) ∧
      ∀ n, WithinSPRTimeUpTo inLen n (B n) (xorTargetToSecondPreimage adversary) :=
  exists_scalar_withinTimeUpTo inLen (isPPT_xorTargetToSecondPreimage ha)

/-- **Concrete `SPR → TCR` (`Game.SuccWithin`, Theorem 8.12, zero loss):** concrete
`WithinSPRTimeUpTo inLen` second-preimage resistance of `H` on any domain `valid` accepting all
`n`-bit strings transfers with factor `1` and loss `0` to concrete target collision resistance of
`xorTargetHash H` on `validFixedLengthInput`. -/
theorem succWithin_xorTargetHash_of_secondPreimageOn
    (H : List Bool → List Bool) {valid : ℕ → List Bool → Bool}
    (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true)
    (inLen findMaxLen : ℕ → ℕ) {ε_spr : ℕ → ℕ → ℝ≥0}
    (hspr : Game.SuccWithin
      (fun A n => ProbComp.eval (secondPreimageGameOn H valid A n))
      (WithinSPRTimeUpTo inLen) ε_spr)
    (redTime : ℕ → ℕ × ℕ → ℕ) :
    Game.SuccWithin
      (fun A n =>
        ProbComp.eval (targetCollisionGame id (xorTargetHash H) validFixedLengthInput A n))
      (fun n r A => WithinTCRTimeUpTo findMaxLen n r A ∧
        WithinSPRTimeUpTo inLen n (redTime n r) (xorTargetToSecondPreimage A))
      (fun n r => ε_spr n (redTime n r)) := by
  rintro n r A ⟨_, hred⟩
  exact (succProbability_targetCollisionGame_xorTargetHash_le H (hvalid n) A).trans
    (hspr n (redTime n r) (xorTargetToSecondPreimage A) hred)

/-! ### Arrow 6: Concrete TCR tree domain extension (`uowhfTreeHash`) -/

/-- **Concrete `(t, ε)` TCR tree domain extension:** under concrete `WithinTCRTimeUpTo findMaxLen`
target collision resistance of a `KeyedCompressionFamily` `C`, any uniform strict PPT
`TargetCollisionFinder` `A` whose supported messages at parameter `n ≥ 1` stay within `maxBlocks n`
and `< 2 ^ n` satisfies `succProbability (targetCollisionGame ... uowhfTreeHash ... A n) ≤
dyadicSize ((n + 1) * maxBlocks n) * ε_comp n (T₁ n, T₂ (findMaxLen n))`. -/
theorem succProbability_uowhfTreeHash_le_of_tcrWithinTimeUpTo
    (C : KeyedCompressionFamily) (maxBlocks findMaxLen : ℕ → ℕ)
    (hmaxBlocks : ComputableInPolyTime maxBlocks encUnary encUnary)
    {ε_comp : ℕ → ℕ × ℕ → ℝ≥0}
    (hcomp : Game.SuccWithin
      (fun A n =>
        ProbComp.eval (targetCollisionGame C.keyLen C.eval C.validInput A n))
      (WithinTCRTimeUpTo findMaxLen) ε_comp)
    {A : TargetCollisionFinder} (hA : A.IsPPT) :
    ∃ T₁ T₂ : ℕ → ℕ, Monotone T₁ ∧ PolynomiallyBounded T₁ ∧
      Monotone T₂ ∧ PolynomiallyBounded T₂ ∧
      ∀ n, 1 ≤ n → 1 ≤ maxBlocks n →
        (∀ choice ∈ (ProbComp.eval (A.choose n)).support,
          choice.1.length ≤ maxBlocks n ∧ choice.1.length < 2 ^ n) →
        (∀ choice ∈ (ProbComp.eval (A.choose n)).support,
          ∀ K ∈ (BitString.uniformList ((n + 1) * C.keyLen n)).support,
          ∀ m₁ ∈ (ProbComp.eval (A.find n choice.2 K)).support,
          m₁.length < 2 ^ n) →
        Game.succProbability
            (ProbComp.eval
              (targetCollisionGame (fun m => (m + 1) * C.keyLen m)
                (uowhfTreeHash C.eval C.keyLen C.blockLen) (fun _ _ => true) A n)) ≤
          (dyadicSize ((n + 1) * maxBlocks n) : ℝ≥0) *
            ε_comp n (T₁ n, T₂ (findMaxLen n)) := by
  let red := uowhfTreeAdversary C.eval C.keyLen C.blockLen maxBlocks A
  have hredPPT : red.IsPPT :=
    isPPT_uowhfTreeAdversary C.polyTime C.keyLen_polyTime C.blockLen_polyTime hmaxBlocks hA
  obtain ⟨T₁, T₂, hm₁, hp₁, hm₂, hp₂, hwithin⟩ := exists_tcr_withinTimeUpTo findMaxLen hredPPT
  refine ⟨T₁, T₂, hm₁, hp₁, hm₂, hp₂, fun n hn hB hm₀ hm₁' => ?_⟩
  refine (succProbability_targetCollisionGame_uowhfTreeHash_le A n hn
    (C.le_blockLen n) hB (C.length_eq n) hm₀ hm₁').trans ?_
  exact mul_le_mul_of_nonneg_left (hcomp n (T₁ n, T₂ (findMaxLen n)) red (hwithin n)) zero_le

/-! ### Arrow 7: Concrete `ETCR ↔ TCR` (`appendKeyHash`, Exercise 8.27(d), zero loss) -/

/-- **Concrete `ETCR → TCR` (`Game.SuccWithin`, zero loss):** concrete `WithinETCRTimeUpTo`
enhanced target collision resistance implies concrete target collision resistance via
`TargetCollisionFinder.toEnhancedFinder` with factor `1` and loss `0`. -/
theorem succWithin_targetCollision_of_enhancedTargetCollision
    (keyLen : ℕ → ℕ) (H : ℕ → List Bool → List Bool → List Bool)
    (valid : ℕ → List Bool → Bool) (findMaxLen : ℕ → ℕ)
    {ε_etcr : ℕ → ℕ × ℕ → ℝ≥0}
    (hetcr : Game.SuccWithin
      (fun A n => ProbComp.eval (enhancedTargetCollisionGame keyLen H valid A n))
      (WithinETCRTimeUpTo findMaxLen) ε_etcr)
    (redTime : ℕ → ℕ × ℕ → ℕ × ℕ) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (targetCollisionGame keyLen H valid A n))
      (fun n r A => WithinTCRTimeUpTo findMaxLen n r A ∧
        WithinETCRTimeUpTo findMaxLen n (redTime n r) A.toEnhancedFinder)
      (fun n r => ε_etcr n (redTime n r)) := by
  rintro n r A ⟨_, hred⟩
  dsimp only
  rw [← eval_enhancedTargetCollisionGame_toEnhancedFinder]
  exact hetcr n (redTime n r) A.toEnhancedFinder hred

/-- **Concrete `TCR → ETCR` (`appendKeyHash`, Exercise 8.27(d), zero loss):** concrete
`WithinTCRTimeUpTo` target collision resistance of `H` transfers with factor `1` and loss `0` to
concrete enhanced target collision resistance of `appendKeyHash H` via
`EnhancedTargetCollisionFinder.toTargetFinder`. -/
theorem succWithin_appendKeyHash_of_targetCollision
    (keyLen : ℕ → ℕ) (H : ℕ → List Bool → List Bool → List Bool)
    (valid : ℕ → List Bool → Bool) (findMaxLen : ℕ → ℕ)
    {ε_tcr : ℕ → ℕ × ℕ → ℝ≥0}
    (htcr : Game.SuccWithin
      (fun A n => ProbComp.eval (targetCollisionGame keyLen H valid A n))
      (WithinTCRTimeUpTo findMaxLen) ε_tcr)
    (redTime : ℕ → ℕ × ℕ → ℕ × ℕ) :
    Game.SuccWithin
      (fun A n =>
        ProbComp.eval (enhancedTargetCollisionGame keyLen (appendKeyHash H) valid A n))
      (fun n r A => WithinETCRTimeUpTo findMaxLen n r A ∧
        WithinTCRTimeUpTo findMaxLen n (redTime n r) A.toTargetFinder)
      (fun n r => ε_tcr n (redTime n r)) := by
  rintro n r A ⟨_, hred⟩
  exact (succProbability_enhancedTargetCollisionGame_appendKeyHash_le keyLen H valid A n).trans
    (htcr n (redTime n r) A.toTargetFinder hred)

/-! ### Concrete separations (non-vacuity: `OWF ⇏ SPR` and `SPR ⇏ OWF` at bounded compression) -/

/-- **Concrete `OWF` preservation under `ignoreHeadBit`:** concrete `WithinOWFTimeUpTo imgLen`
one-wayness of `f` at length `n` transfers with factor `1` and loss `0` to `ignoreHeadBit f` at
length `n + 1` via `ignoreHeadBitInverter`. -/
theorem succWithin_inversionOn_ignoreHeadBit_of_oneWayOn
    (f : List Bool → List Bool) {valid : ℕ → List Bool → Bool}
    (hvalid : ∀ n w, valid (n + 1) w = true → valid n w.tail = true)
    (imgLen : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (howf : Game.SuccWithin
      (fun A n => ProbComp.eval (inversionGameOn f valid A n))
      (WithinOWFTimeUpTo imgLen) ε)
    (redTime : ℕ → ℕ → ℕ) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (inversionGameOn (ignoreHeadBit f) valid A (n + 1)))
      (fun n t A => WithinOWFTimeUpTo imgLen (n + 1) t A ∧
        WithinOWFTimeUpTo imgLen n (redTime n t) (ignoreHeadBitInverter A))
      (fun n t => ε n (redTime n t)) := by
  rintro n t A ⟨_, hred⟩
  exact (succProbability_inversionGameOn_ignoreHeadBit_succ_le f (hvalid n) A).trans
    (howf n (redTime n t) (ignoreHeadBitInverter A) hred)

/-- **Concrete `SPR` break for `ignoreHeadBit f`:** `flipHeadBit` wins `secondPreimageGameOn
(ignoreHeadBit f) valid` with exact probability `1` at every length `n` where `valid n` accepts
`flipHeadBit x`. -/
theorem succProbability_secondPreimageOn_ignoreHeadBit_flipHeadBit
    (f : List Bool → List Bool) {valid : ℕ → List Bool → Bool} {n : ℕ}
    (hvalid : ∀ x : List Bool, x.length = n → valid n (flipHeadBit x) = true) :
    Game.succProbability
      (ProbComp.eval
        (secondPreimageGameOn (ignoreHeadBit f) valid (fun _ w => pure (flipHeadBit w)) n)) =
      1 :=
  succProbability_secondPreimageGameOn_pure_eq_one fun x hx =>
    ⟨hvalid x hx, flipHeadBit_ne_self x, rfl⟩

/-- **Concrete `SPR` preservation under `plantEasyBranch k H`:** concrete second-preimage
resistance of `H` transfers with factor `1` and loss `0` directly to `plantEasyBranch k H` on the
same adversary class. -/
theorem succWithin_secondPreimageOn_plantEasyBranch_of_secondPreimageOn {Res : Type*}
    (k : ℕ) (H : List Bool → List Bool) (valid : ℕ → List Bool → Bool)
    {Within : ℕ → Res → SecondPreimageFinder → Prop}
    {ε : ℕ → Res → ℝ≥0}
    (hspr : Game.SuccWithin
      (fun A n => ProbComp.eval (secondPreimageGameOn H valid A n)) Within ε) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (secondPreimageGameOn (plantEasyBranch k H) valid A n))
      Within ε := fun n res A hw =>
  (succProbability_secondPreimageGameOn_plantEasyBranch_le k H valid A n).trans (hspr n res A hw)

/-- Exposed concrete inverter for `plantEasyBranch k H`: prepend `k` `false` bits to the tail of
the digest. -/
@[expose] def easyBranchInverter (k : ℕ) : Inverter :=
  fun _ d => pure (List.replicate k false ++ d.tail)

/-- `easyBranchInverter k` is uniform strict PPT. -/
@[program_certificate]
theorem isPPT_easyBranchInverter (k : ℕ) : IsPPT encBits (easyBranchInverter k) :=
  (by polytime : ComputableInPolyTime (fun d : List Bool => List.replicate k false ++ d.tail)
    encBits encBits).isPPT

/-- **Concrete `OWF` break for `plantEasyBranch k H`:** for every `n ≥ k` where `valid n` admits
all `n`-bit words, `easyBranchInverter k` inverts `plantEasyBranch k H` with probability at least
`(1 / 2) ^ k`. -/
theorem le_succProbability_inversionOn_plantEasyBranch
    (k : ℕ) (H : List Bool → List Bool) {valid : ℕ → List Bool → Bool} {n : ℕ}
    (hn : k ≤ n) (hvalid : ∀ x : List Bool, x.length = n → valid n x = true) :
    ((1 / 2 : ℝ≥0) ^ k : ℝ≥0) ≤
      Game.succProbability
        (ProbComp.eval
          (inversionGameOn (plantEasyBranch k H) valid (easyBranchInverter k) n)) := by
  have hprefix :
      BitString.uniformList k (List.replicate k false) = (((1 / 2 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) := by
    have hrep : List.ofFn (fun _ : Fin k => false) = List.replicate k false := by simp
    rw [BitString.uniformList, PMF.map_apply,
      tsum_eq_single (fun _ : Fin k => false) fun g hg => by
        have hne : List.replicate k false ≠ List.ofFn g := by
          rw [← hrep]
          exact (List.ofFn_injective.ne hg).symm
        simp [hne]]
    simp [hrep, PMF.uniformOfFintype_apply, ENNReal.coe_pow, one_div, ENNReal.inv_pow]
  have henn :
      (((1 / 2 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) ≤
        ProbComp.eval
          (inversionGameOn (plantEasyBranch k H) valid (easyBranchInverter k) n) true := by
    have hsplit : BitString.uniformList n =
        (BitString.uniformList k).bind fun pre =>
          (BitString.uniformList (n - k)).map (pre ++ ·) := by
      rw [← BitString.uniformList_add, Nat.add_sub_of_le hn]
    rw [inversionGameOn, ProbComp.eval_bind, BitString.eval_sampleList, hsplit, PMF.bind_bind,
      PMF.bind_apply]
    let step (pre : List Bool) : ℝ≥0∞ :=
      ((BitString.uniformList (n - k)).map (pre ++ ·)).bind
        (fun x => ProbComp.eval (do
          let x' ← easyBranchInverter k n (plantEasyBranch k H x)
          pure (valid n x' && (plantEasyBranch k H x' == plantEasyBranch k H x)))) true
    have hbranch : step (List.replicate k false) = 1 := by
      dsimp only [step]
      rw [PMF.bind_map,
        PMF.bind_eq_pure_of_forall_mem_support (b := true) fun suf hsuf => ?_,
        PMF.pure_apply_self]
      have hlen : (List.replicate k false ++ suf).length = n := by
        rw [List.length_append, List.length_replicate,
          BitString.length_of_mem_support_uniformList hsuf, Nat.add_sub_of_le hn]
      simp [easyBranchInverter, plantEasyBranch, hvalid _ hlen]
    calc (((1 / 2 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞)
        = BitString.uniformList k (List.replicate k false) * 1 := by rw [hprefix, mul_one]
      _ = BitString.uniformList k (List.replicate k false) * step (List.replicate k false) := by
          rw [hbranch]
      _ ≤ ∑' pre, BitString.uniformList k pre * step pre :=
          le_tsum (fun pre => BitString.uniformList k pre * step pre)
            (List.replicate k false)
  exact (ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) henn).trans_eq' (ENNReal.toNNReal_coe _)

/-! ### Concrete-to-asymptotic recovery -/

/-- Concrete `WithinCollisionTimeUpTo keyLen` security along a polynomially bounded `keyLen`
recovers asymptotic `CollisionResistantOn H valid`. -/
theorem collisionResistantOn_of_withinCollisionTimeUpTo
    {H : List Bool → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {keyLen : ℕ → ℕ} (hkeyLen : PolynomiallyBounded keyLen)
    {ε : ℕ → ℕ → ℝ≥0}
    (hcr : Game.SuccWithin
      (fun A n => ProbComp.eval (collisionGame H valid A n))
      (WithinCollisionTimeUpTo keyLen) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n))) :
    CollisionResistantOn H valid := by
  refine CollisionResistantOn.of_negligible fun A hA => ?_
  obtain ⟨B, hBpoly, hBwithin⟩ := exists_scalar_withinTimeUpTo keyLen hA
  exact negligible_of_le (hneg B (hBpoly hkeyLen)) fun n => hcr n (B n) A (hBwithin n)

/-- Concrete `WithinSPRTimeUpTo inLen` security along a polynomially bounded `inLen` recovers
asymptotic `SecondPreimageResistantOn f valid`. -/
theorem secondPreimageResistantOn_of_withinSPRTimeUpTo
    {f : List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    {inLen : ℕ → ℕ} (hinLen : PolynomiallyBounded inLen)
    {ε : ℕ → ℕ → ℝ≥0}
    (hspr : Game.SuccWithin
      (fun A n => ProbComp.eval (secondPreimageGameOn f valid A n))
      (WithinSPRTimeUpTo inLen) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n))) :
    SecondPreimageResistantOn f valid := by
  refine SecondPreimageResistantOn.of_negligible hf fun A hA => ?_
  obtain ⟨B, hBpoly, hBwithin⟩ := exists_scalar_withinTimeUpTo inLen hA
  exact negligible_of_le (hneg B (hBpoly hinLen)) fun n => hspr n (B n) A (hBwithin n)

/-- Concrete `WithinOWFTimeUpTo imgLen` security along a polynomially bounded `imgLen` recovers
asymptotic `OneWayOn f valid`. -/
theorem oneWayOn_of_withinOWFTimeUpTo
    {f : List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    {imgLen : ℕ → ℕ} (himgLen : PolynomiallyBounded imgLen)
    {ε : ℕ → ℕ → ℝ≥0}
    (howf : Game.SuccWithin
      (fun A n => ProbComp.eval (inversionGameOn f valid A n))
      (WithinOWFTimeUpTo imgLen) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n))) :
    OneWayOn f valid := by
  refine OneWayOn.of_negligible hf fun A hA => ?_
  obtain ⟨B, hBpoly, hBwithin⟩ := exists_scalar_withinTimeUpTo imgLen hA
  exact negligible_of_le (hneg B (hBpoly himgLen)) fun n => howf n (B n) A (hBwithin n)

/-- Concrete `WithinTCRTimeUpTo findMaxLen` security along a polynomially bounded `findMaxLen`
recovers asymptotic `TargetCollisionResistantOn keyLen H valid`. -/
theorem targetCollisionResistantOn_of_withinTCRTimeUpTo
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool}
    {findMaxLen : ℕ → ℕ} (hmax : PolynomiallyBounded findMaxLen)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (htcr : Game.SuccWithin
      (fun A n => ProbComp.eval (targetCollisionGame keyLen H valid A n))
      (WithinTCRTimeUpTo findMaxLen) ε)
    (hneg : ∀ T₁ T₂ : ℕ → ℕ, PolynomiallyBounded T₁ → PolynomiallyBounded T₂ →
      Negligible (fun n => ε n (T₁ n, T₂ n))) :
    TargetCollisionResistantOn keyLen H valid := by
  refine TargetCollisionResistantOn.of_negligible fun A hA => ?_
  obtain ⟨T₁, T₂, _, hp₁, _, hp₂, hwithin⟩ := exists_tcr_withinTimeUpTo findMaxLen hA
  exact negligible_of_le (hneg T₁ (fun n => T₂ (findMaxLen n)) hp₁ (hp₂.comp hmax)) fun n =>
    htcr n (T₁ n, T₂ (findMaxLen n)) A (hwithin n)

/-- Concrete `WithinETCRTimeUpTo findMaxLen` security along a polynomially bounded `findMaxLen`
recovers asymptotic `EnhancedTargetCollisionResistantOn keyLen H valid`. -/
theorem enhancedTargetCollisionResistantOn_of_withinETCRTimeUpTo
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool}
    {findMaxLen : ℕ → ℕ} (hmax : PolynomiallyBounded findMaxLen)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hetcr : Game.SuccWithin
      (fun A n => ProbComp.eval (enhancedTargetCollisionGame keyLen H valid A n))
      (WithinETCRTimeUpTo findMaxLen) ε)
    (hneg : ∀ T₁ T₂ : ℕ → ℕ, PolynomiallyBounded T₁ → PolynomiallyBounded T₂ →
      Negligible (fun n => ε n (T₁ n, T₂ n))) :
    EnhancedTargetCollisionResistantOn keyLen H valid := by
  refine EnhancedTargetCollisionResistantOn.of_negligible fun A hA => ?_
  obtain ⟨T₁, T₂, _, hp₁, _, hp₂, hwithin⟩ := exists_etcr_withinTimeUpTo findMaxLen hA
  exact negligible_of_le (hneg T₁ (fun n => T₂ (findMaxLen n)) hp₁ (hp₂.comp hmax)) fun n =>
    hetcr n (T₁ n, T₂ (findMaxLen n)) A (hwithin n)

/-- Concrete collision resistance recovers asymptotic `SecondPreimageResistant (keyDigest H)` and
`OneWay (keyDigest H)` together with `TargetCollisionResistantOn`. -/
theorem hashFamily_asymptotic_of_withinCollisionTimeUpTo
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      encHashPair encBits)
    (hlen : ∀ key message, (H key message).length = key.length)
    {keyLen : ℕ → ℕ} (hkeyLen : PolynomiallyBounded keyLen)
    {ε : ℕ → ℕ → ℝ≥0}
    (hcr : Game.SuccWithin
      (fun A n => ProbComp.eval (collisionGame H (fun _ _ => true) A n))
      (WithinCollisionTimeUpTo keyLen) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n))) :
    SecondPreimageResistant (CollisionResistantToOneWay.keyDigest H) ∧
      OneWay (CollisionResistantToOneWay.keyDigest H) ∧
      TargetCollisionResistant id (fun _ k msg => H k msg) := by
  have hCR : CollisionResistant H :=
    collisionResistantOn_of_withinCollisionTimeUpTo hkeyLen hcr hneg
  let hFam : HashFamily H := ⟨hH, hlen, hCR⟩
  exact ⟨hFam.secondPreimageResistant_keyDigest, hFam.oneWay_keyDigest,
    hCR.targetCollisionResistantOn⟩

end Cslib.Crypto.HashHierarchy
