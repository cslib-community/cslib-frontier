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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Tactic.EncLen

/-!
# Concrete conditional `(t, ε)` steps for the cryptographic hash hierarchy

This module packages the certified reductions across
`CslibFrontier/Crypto/Computational/CollisionResistantToOneWay.lean`,
`CslibFrontier/Crypto/Computational/SecondPreimageResistant/Relations.lean`,
`CslibFrontier/Crypto/Computational/SecondPreimageResistant/XorTarget.lean`,
`CslibFrontier/Crypto/Computational/TargetCollisionResistant.lean`, and
`CslibFrontier/Crypto/Computational/EnhancedTargetCollisionResistant.lean` into conditional
`Game.SuccWithin` steps (`Game.SuccWithin.of_reduction`):

$$\text{CRHF} \implies \text{SPR} \implies \text{OWF}, \qquad
  \text{CRHF} \implies \text{TCR} \iff \text{ETCR}, \qquad
  \text{SPR} \implies \text{TCR} \; (H(k \oplus m)), \qquad
  \text{TCR}_{\mathrm{comp}} \implies \text{TCR}_{\mathrm{tree}}.$$

Resource model, counting obstructions, and source conventions:
* **No asymptotic recovery from halting steps alone (`#5285`):** `WithinCollisionTimeUpTo`,
  `WithinSPRTimeUpTo`, `WithinOWFTimeUpTo`, `WithinTCRTimeUpTo`, and `WithinETCRTimeUpTo`
  (via `Game.WithinTimeUpTo`, `Game.WithinTimeOnUpTo`, and `TwoStageHashBudget`) bound halting
  transitions without bounding finite-control table size. All reductions below are therefore
  conditional steps (`…_of_reduction_le`), while uniform strict-PPT asymptotic security stays on
  `CollisionResistantOn`, `SecondPreimageResistantOn`, `OneWayOn`, `TargetCollisionResistantOn`,
  and `EnhancedTargetCollisionResistantOn`.
* **Fixed-length compression counting and unrestricted witnesses:** For unrestricted collision
  resistance on keyed hashes whose inputs outnumber digests, short witnesses exist per key (and
  fixed first messages exist by averaging over keys in the target game); for fixed-length
  compressing functions when all `n`-bit strings are valid, second-preimage search succeeds with
  probability at least `1 - 2 ^ (outLen n - n)`. Concrete predicates must be instantiated with
  per-scheme domain and table checks.
* **Boneh–Shoup Exercise 8.23(b) and `uowhfTreeHash` vs. Boneh–Shoup / Naor–Yung §2:**
  `succWithin_inversionOn_of_secondPreimageOn_of_reduction_le` lifts the native factor-`1`
  inequality `(8.22)` (`+ 2 ^ outLen n / 2 ^ n`, tightening Boneh–Shoup Exercise 8.23(b) for this
  model). `succWithin_uowhfTreeHash_of_tcr_of_reduction_le` lifts `uowhfTreeHash`, whose dyadic
  level-keyed binary tree differs from Boneh–Shoup Section 8.11.3's logarithmic-key chain and
  Naor–Yung Section 2.3's fixed-length composition.

## Main definitions

* `Cslib.Crypto.HashHierarchy.encHashPair`, `Cslib.Crypto.HashHierarchy.encTCRFindInput`: named
  encodings for hash collision pairs and two-stage TCR finder inputs.
* `Cslib.Crypto.HashHierarchy.TwoStageHashBudget`: named halting-step budget `(chooseSteps,
  findSteps)` for two-stage target collision adversaries.
* `Cslib.Crypto.HashHierarchy.WithinCollisionTimeUpTo`,
  `Cslib.Crypto.HashHierarchy.WithinSPRTimeUpTo`,
  `Cslib.Crypto.HashHierarchy.WithinOWFTimeUpTo`,
  `Cslib.Crypto.HashHierarchy.WithinTCRTimeUpTo`,
  `Cslib.Crypto.HashHierarchy.WithinETCRTimeUpTo`: scalar halting-step predicates on `encBits` and
  `encHashPair`.
* `Cslib.Crypto.HashHierarchy.tcrFindInputLenBound`: explicit upper bound on
  `(encTCRFindInput (n, state, key)).length`.

## Main results

* `Cslib.Crypto.HashHierarchy.length_encTCRFindInput_le`,
  `Cslib.Crypto.HashHierarchy.tcrFindInputLenBound_mem_support_le`: explicit stage-2 encoded input
  bounds covering saved stage-1 state and sampled keys.
* `Cslib.Crypto.HashHierarchy.succWithin_secondPreimage_keyDigest_of_collision_of_reduction_le`,
  `Cslib.Crypto.HashHierarchy.succWithin_inversionOn_of_secondPreimageOn_of_reduction_le`,
  `Cslib.Crypto.HashHierarchy.succWithin_inversion_keyDigest_of_collision_of_reduction_le`,
  `Cslib.Crypto.HashHierarchy.succWithin_targetCollision_of_collision_of_reduction_le`,
  `Cslib.Crypto.HashHierarchy.succWithin_xorTargetHash_of_secondPreimageOn_of_reduction_le`,
  `Cslib.Crypto.HashHierarchy.succWithin_uowhfTreeHash_of_tcr_of_reduction_le`,
* `Cslib.Crypto.HashHierarchy.succWithin_targetCollision_of_enhancedTargetCollision_of_reduction_le`
* `Cslib.Crypto.HashHierarchy.succWithin_appendKeyHash_of_targetCollision_of_reduction_le`:
  conditional concrete steps for every implication in the hash hierarchy.
* `Cslib.Crypto.HashHierarchy.succWithin_inversionOn_ignoreHeadBit_of_oneWayOn_of_reduction_le`,
  `Cslib.Crypto.HashHierarchy.succProbability_secondPreimageOn_ignoreHeadBit_flipHeadBit`,
  `Cslib.Crypto.HashHierarchy.succWithin_secondPreimageOn_plantEasyBranch_of_secondPreimageOn`:
  concrete separations (`OWF ⇏ SPR` and `SPR ⇏ OWF` at bounded compression, together with
  `Cslib.Crypto.le_succProbability_inversionOn_plantEasyBranch` in `Relations.lean`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 8.11 (Definitions 8.6–8.7, equations (8.17)–(8.18), Theorem 8.12, pp. 336–340), Exercise
  8.23 (p. 353), and Exercise 8.27 (p. 354).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Exercise 8.4.
* [M. Naor, M. Yung, *Universal One-Way Hash Functions and their Cryptographic Applications*,
  1995 revision][NaorYung1989], Section 2.
-/

public section

namespace Cslib.Crypto.HashHierarchy

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Named encodings, two-stage budget, and halting-step predicates -/

/-- Named encoding for a pair of bitstrings `(m₁, m₂)`. -/
abbrev encHashPair : (List Bool × List Bool) ↪ List Bool :=
  encProd encBits encBits

/-- Named encoding for stage 2 of a two-stage target-collision adversary `(1^n, (state, key))`. -/
abbrev encTCRFindInput : (ℕ × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

/-- Resource budget for two-stage hash adversaries (`TargetCollisionFinder` and
`EnhancedTargetCollisionFinder`): halting step limit `chooseSteps` for stage 1 on `encUnary n`,
and halting step limit `findSteps` for stage 2 on `encTCRFindInput`. -/
structure TwoStageHashBudget where
  /-- Halting step budget for stage 1 (`choose`) on `encUnary n`. -/
  chooseSteps : ℕ
  /-- Halting step budget for stage 2 (`find`) on `(1^n, state, key)`. -/
  findSteps : ℕ

/-- Scalar halting step predicate on a `CollisionFinder` up to key bit length `keyLen n`.
Bounds transitions only, without bounding finite-control code size (`#5285`). -/
abbrev WithinCollisionTimeUpTo (keyLen : ℕ → ℕ) (n t : ℕ) (A : CollisionFinder) : Prop :=
  Game.WithinTimeUpTo encHashPair keyLen n t A

/-- Scalar halting step predicate on a `SecondPreimageFinder` up to input bit length `inLen n`.
Bounds transitions only (`#5285`). -/
abbrev WithinSPRTimeUpTo (inLen : ℕ → ℕ) (n t : ℕ) (A : SecondPreimageFinder) : Prop :=
  Game.WithinTimeUpTo encBits inLen n t A

/-- Scalar halting step predicate on an `Inverter` up to image bit length `imgLen n`.
Bounds transitions only (`#5285`). -/
abbrev WithinOWFTimeUpTo (imgLen : ℕ → ℕ) (n t : ℕ) (A : Inverter) : Prop :=
  Game.WithinTimeUpTo encBits imgLen n t A

/-- Scalar halting step predicate on a two-stage `TargetCollisionFinder` at budget
`budget : TwoStageHashBudget` up to encoded stage-2 input length `findMaxLen n`. Stage 1 uses
`Game.WithinTimeOnUpTo encUnary encHashPair id n budget.chooseSteps` so every supported stage-1
output `(m₀, state)` has encoded length at most `budget.chooseSteps`. Bounds transitions only
(`#5285`). -/
abbrev WithinTCRTimeUpTo (findMaxLen : ℕ → ℕ) (n : ℕ) (budget : TwoStageHashBudget)
    (A : TargetCollisionFinder) : Prop :=
  Game.WithinTimeOnUpTo encUnary encHashPair id n budget.chooseSteps A.choose ∧
    Game.WithinTimeOnUpTo encTCRFindInput encBits findMaxLen n budget.findSteps
      (fun ⟨m, state, key⟩ => A.find m state key)

/-- Scalar halting step predicate on a two-stage `EnhancedTargetCollisionFinder` at budget
`budget : TwoStageHashBudget` up to encoded stage-2 input length `findMaxLen n`. Bounds transitions
only (`#5285`). -/
abbrev WithinETCRTimeUpTo (findMaxLen : ℕ → ℕ) (n : ℕ) (budget : TwoStageHashBudget)
    (A : EnhancedTargetCollisionFinder) : Prop :=
  Game.WithinTimeOnUpTo encUnary encHashPair id n budget.chooseSteps A.choose ∧
    Game.WithinTimeOnUpTo encTCRFindInput encHashPair findMaxLen n budget.findSteps
      (fun ⟨m, state, key⟩ => A.find m state key)

/-- Explicit non-zero upper bound on `(encTCRFindInput (n, state, key)).length` given saved-state
bit-length bound `stateLen n` and key bit-length bound `keyLen n`. -/
@[expose] def tcrFindInputLenBound (stateLen keyLen : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * n + 2 * stateLen n + keyLen n + 2

/-- Every stage-2 TCR input `(n, state, key)` with `state.length ≤ stateLen n` and
`key.length ≤ keyLen n` has encoded length at most `tcrFindInputLenBound stateLen keyLen n`. -/
theorem length_encTCRFindInput_le (stateLen keyLen : ℕ → ℕ) {n : ℕ} {state key : List Bool}
    (hstate : state.length ≤ stateLen n) (hkey : key.length ≤ keyLen n) :
    (encTCRFindInput (n, state, key)).length ≤ tcrFindInputLenBound stateLen keyLen n := by
  unfold tcrFindInputLenBound
  simp only [encTCRFindInput, length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
  omega

/-- Every supported stage-1 choice `choice ∈ (ProbComp.eval (choose n)).support` and uniform
`keyLen n`-bit key satisfies `(encTCRFindInput (n, choice.2, key)).length ≤
tcrFindInputLenBound (fun _ => chooseSteps) keyLen n` whenever stage 1 satisfies
`Game.WithinTimeOnUpTo encUnary encHashPair id n chooseSteps choose`. -/
theorem tcrFindInputLenBound_mem_support_le
    (choose : ℕ → ProbComp (List Bool × List Bool)) (keyLen : ℕ → ℕ) {n chooseSteps : ℕ}
    (hchoose : Game.WithinTimeOnUpTo encUnary encHashPair id n chooseSteps choose)
    {choice : List Bool × List Bool} (hchoice_mem : choice ∈ (ProbComp.eval (choose n)).support)
    {key : List Bool} (hkey_mem : key ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support) :
    (encTCRFindInput (n, choice.2, key)).length ≤
      tcrFindInputLenBound (fun _ => chooseSteps) keyLen n := by
  obtain ⟨T₁, hT₁, hcomp⟩ := hchoose
  have hlen_pair : (encHashPair choice).length ≤ T₁ (encUnary n).length :=
    hcomp.length_le n hchoice_mem
  have hlen_n : (encUnary n).length ≤ id n := by
    simp only [encUnary_apply, List.length_replicate, id_eq, le_refl]
  have hlen_steps : (encHashPair choice).length ≤ chooseSteps :=
    hlen_pair.trans (hT₁ _ hlen_n)
  have hstate : choice.2.length ≤ chooseSteps := by
    have henc : choice.2.length ≤ (encHashPair choice).length := by
      simp only [encHashPair, length_encProd, encBits_apply]
      omega
    exact henc.trans hlen_steps
  have hkey : key.length ≤ keyLen n := by
    rw [BitString.eval_sampleList] at hkey_mem
    exact (BitString.length_of_mem_support_uniformList hkey_mem).le
  exact length_encTCRFindInput_le (fun _ => chooseSteps) keyLen hstate hkey

/-! ### Conditional steps 1–3: `CRHF → SPR → OWF` and `CRHF → OWF` -/

/-- **Conditional `CRHF → SPR` (zero loss on `keyDigest H`):** transfers concrete collision
resistance of `H` at parameter `n` along `secondPreimageToCollisionFinder A r` to second-preimage
resistance of `CollisionResistantToOneWay.keyDigest H` at input length `3 * n + r` (`r < 3`). -/
theorem succWithin_secondPreimage_keyDigest_of_collision_of_reduction_le
    {Res ResCR : Type*} {H : List Bool → List Bool → List Bool}
    (hlen : ∀ key message, (H key message).length = key.length)
    (WithinCR : ℕ → ResCR → CollisionFinder → Prop)
    {ε_cr : ℕ → ResCR → ℝ≥0}
    (hcr : Game.SuccWithin
      (fun A n => ProbComp.eval (collisionGame H (fun _ _ => true) A n)) WithinCR ε_cr)
    (r : ℕ) (hr : r < 3)
    (rCR : ℕ → Res → ResCR)
    (WithinTarget : ℕ → Res → SecondPreimageFinder → Prop)
    (hred : ∀ n res A, WithinTarget n res A →
      WithinCR n (rCR n res) (secondPreimageToCollisionFinder A r)) :
    Game.SuccWithin
      (fun A n =>
        ProbComp.eval (secondPreimageGame (CollisionResistantToOneWay.keyDigest H) A (3 * n + r)))
      WithinTarget (fun n res => ε_cr n (rCR n res)) := by
  simpa only [one_mul, add_zero] using Game.SuccWithin.of_reduction hcr
    (fun A => secondPreimageToCollisionFinder A r) rCR (fun _ _ => 1) (fun _ _ => 0) hred
    (fun n _ A _ => by
      simpa only [one_mul, add_zero] using
        succProbability_secondPreimageGame_keyDigest_le hlen A n r hr)

/-- **Conditional `SPR → OWF` (Exercise 8.23(b) in native factor-1 form):** transfers concrete
second-preimage resistance of `f` on `valid` along `inverterToSecondPreimage f A` with compression
slack `2 ^ outLen n / 2 ^ n`. -/
theorem succWithin_inversionOn_of_secondPreimageOn_of_reduction_le
    {Res ResSPR : Type*} {f : List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {outLen : ℕ → ℕ} (hlen : ∀ n (w : List Bool), w.length = n → (f w).length = outLen n)
    (WithinSPR : ℕ → ResSPR → SecondPreimageFinder → Prop)
    {ε_spr : ℕ → ResSPR → ℝ≥0}
    (hspr : Game.SuccWithin
      (fun A n => ProbComp.eval (secondPreimageGameOn f valid A n)) WithinSPR ε_spr)
    (rSPR : ℕ → Res → ResSPR)
    (WithinTarget : ℕ → Res → Inverter → Prop)
    (hred : ∀ n res A, WithinTarget n res A →
      WithinSPR n (rSPR n res) (inverterToSecondPreimage f A)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (inversionGameOn f valid A n))
      WithinTarget (fun n res => ε_spr n (rSPR n res) + (2 : ℝ≥0) ^ outLen n / (2 : ℝ≥0) ^ n) := by
  simpa only [one_mul] using Game.SuccWithin.of_reduction hspr
    (inverterToSecondPreimage f) rSPR (fun _ _ => 1)
    (fun n _ => (2 : ℝ≥0) ^ outLen n / (2 : ℝ≥0) ^ n) hred
    (fun n _ A _ => by
      simpa only [one_mul] using
        succProbability_inversionGameOn_le_secondPreimageGameOn_add (hlen n) A)

/-- **Conditional `CRHF → OWF` (Katz–Lindell Exercise 8.4):** transfers concrete collision
resistance of `H` at parameter `n` along `CollisionResistantToOneWay.finder H A r` to concrete
one-wayness of `keyDigest H` at input length `3 * n + r` (`r < 3`) with guessing loss
`(1 / 2) ^ n`. -/
theorem succWithin_inversion_keyDigest_of_collision_of_reduction_le
    {Res ResCR : Type*} {H : List Bool → List Bool → List Bool}
    (hlen : ∀ key message, (H key message).length = key.length)
    (WithinCR : ℕ → ResCR → CollisionFinder → Prop)
    {ε_cr : ℕ → ResCR → ℝ≥0}
    (hcr : Game.SuccWithin
      (fun A n => ProbComp.eval (collisionGame H (fun _ _ => true) A n)) WithinCR ε_cr)
    (r : ℕ) (hr : r < 3)
    (rCR : ℕ → Res → ResCR)
    (WithinTarget : ℕ → Res → Inverter → Prop)
    (hred : ∀ n res A, WithinTarget n res A →
      WithinCR n (rCR n res) (CollisionResistantToOneWay.finder H A r)) :
    Game.SuccWithin
      (fun A n =>
        ProbComp.eval (inversionGame (CollisionResistantToOneWay.keyDigest H) A (3 * n + r)))
      WithinTarget (fun n res => ε_cr n (rCR n res) + (1 / 2 : ℝ≥0) ^ n) := by
  simpa only [one_mul] using Game.SuccWithin.of_reduction hcr
    (fun A => CollisionResistantToOneWay.finder H A r) rCR (fun _ _ => 1)
    (fun n _ => (1 / 2 : ℝ≥0) ^ n) hred
    (fun n _ A _ => by
      simpa only [one_mul] using
        CollisionResistantToOneWay.succProbability_inversionGame_le hlen A n r hr)

/-! ### Conditional steps 4–7: `CRHF → TCR`, `SPR → TCR`, `uowhfTreeHash`, and `ETCR ↔ TCR` -/

/-- **Conditional `CRHF → TCR` (zero loss):** transfers concrete collision resistance of `H` on
`valid` along `Cslib.Crypto.tcrToCollisionFinder` using
`Cslib.Crypto.eval_targetCollisionGame_eq_collisionGame_tcrToCollisionFinder`. -/
theorem succWithin_targetCollision_of_collision_of_reduction_le
    {Res ResCR : Type*} (H : List Bool → List Bool → List Bool)
    (valid : ℕ → List Bool → Bool)
    (WithinCR : ℕ → ResCR → CollisionFinder → Prop)
    {ε_cr : ℕ → ResCR → ℝ≥0}
    (hcr : Game.SuccWithin
      (fun A n => ProbComp.eval (collisionGame H valid A n)) WithinCR ε_cr)
    (rCR : ℕ → Res → ResCR)
    (WithinTarget : ℕ → Res → TargetCollisionFinder → Prop)
    (hred : ∀ n res A, WithinTarget n res A →
      WithinCR n (rCR n res) (tcrToCollisionFinder A)) :
    Game.SuccWithin
      (fun A n =>
        ProbComp.eval (targetCollisionGame id (fun _ k msg => H k msg) valid A n))
      WithinTarget (fun n res => ε_cr n (rCR n res)) := by
  simpa only [one_mul, add_zero] using Game.SuccWithin.of_reduction hcr tcrToCollisionFinder rCR
    (fun _ _ => 1) (fun _ _ => 0) hred (fun n _ A _ => by
      rw [eval_targetCollisionGame_eq_collisionGame_tcrToCollisionFinder]
      simp)

/-- **Conditional `SPR → TCR` (`xorTargetHash H`, Theorem 8.12, zero loss):** transfers concrete
second-preimage resistance of `H` on `valid` accepting `n`-bit inputs along
`xorTargetToSecondPreimage`. -/
theorem succWithin_xorTargetHash_of_secondPreimageOn_of_reduction_le
    {Res ResSPR : Type*} (H : List Bool → List Bool) {valid : ℕ → List Bool → Bool}
    (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true)
    (WithinSPR : ℕ → ResSPR → SecondPreimageFinder → Prop)
    {ε_spr : ℕ → ResSPR → ℝ≥0}
    (hspr : Game.SuccWithin
      (fun A n => ProbComp.eval (secondPreimageGameOn H valid A n)) WithinSPR ε_spr)
    (rSPR : ℕ → Res → ResSPR)
    (WithinTarget : ℕ → Res → TargetCollisionFinder → Prop)
    (hred : ∀ n res A, WithinTarget n res A →
      WithinSPR n (rSPR n res) (xorTargetToSecondPreimage A)) :
    Game.SuccWithin
      (fun A n =>
        ProbComp.eval (targetCollisionGame id (xorTargetHash H) validFixedLengthInput A n))
      WithinTarget (fun n res => ε_spr n (rSPR n res)) := by
  simpa only [one_mul, add_zero] using Game.SuccWithin.of_reduction hspr xorTargetToSecondPreimage
    rSPR (fun _ _ => 1) (fun _ _ => 0) hred
    (fun n _ A _ => by
      simpa only [one_mul, add_zero] using
        succProbability_targetCollisionGame_xorTargetHash_le H (hvalid n) A)

/-- **Conditional TCR tree domain extension (`uowhfTreeHash`):** transfers concrete target
collision resistance of a `KeyedCompressionFamily` `C` along `uowhfTreeAdversary` with loss
`dyadicSize ((n + 1) * maxBlocks n)` whenever target adversaries satisfy the injective-tree length
bounds `< 2 ^ n` and `≤ maxBlocks n`. -/
theorem succWithin_uowhfTreeHash_of_tcr_of_reduction_le
    {Res ResComp : Type*} (C : KeyedCompressionFamily) (maxBlocks : ℕ → ℕ)
    (WithinComp : ℕ → ResComp → TargetCollisionFinder → Prop)
    {ε_comp : ℕ → ResComp → ℝ≥0}
    (hcomp : Game.SuccWithin
      (fun A n => ProbComp.eval (targetCollisionGame C.keyLen C.eval C.validInput A n))
      WithinComp ε_comp)
    (rComp : ℕ → Res → ResComp)
    (WithinTarget : ℕ → Res → TargetCollisionFinder → Prop)
    (hlen : ∀ n res A, WithinTarget n res A →
      1 ≤ n ∧ 1 ≤ maxBlocks n ∧
      (∀ choice ∈ (ProbComp.eval (A.choose n)).support,
        choice.1.length ≤ maxBlocks n ∧ choice.1.length < 2 ^ n) ∧
      (∀ choice ∈ (ProbComp.eval (A.choose n)).support,
        ∀ K ∈ (BitString.uniformList ((n + 1) * C.keyLen n)).support,
        ∀ m₁ ∈ (ProbComp.eval (A.find n choice.2 K)).support,
        m₁.length < 2 ^ n))
    (hred : ∀ n res A, WithinTarget n res A →
      WithinComp n (rComp n res)
        (uowhfTreeAdversary C.eval C.keyLen C.blockLen maxBlocks A)) :
    Game.SuccWithin
      (fun A n =>
        ProbComp.eval
          (targetCollisionGame (fun m => (m + 1) * C.keyLen m)
            (uowhfTreeHash C.eval C.keyLen C.blockLen) (fun _ _ => true) A n))
      WithinTarget
      (fun n res => (dyadicSize ((n + 1) * maxBlocks n) : ℝ≥0) * ε_comp n (rComp n res)) := by
  simpa only [add_zero] using Game.SuccWithin.of_reduction hcomp
    (uowhfTreeAdversary C.eval C.keyLen C.blockLen maxBlocks) rComp
    (fun n _ => (dyadicSize ((n + 1) * maxBlocks n) : ℝ≥0)) (fun _ _ => 0) hred
    (fun n res A hw => by
      obtain ⟨hn, hB, hm₀, hm₁⟩ := hlen n res A hw
      unfold KeyedCompressionFamily.validInput
      simpa only [add_zero] using succProbability_targetCollisionGame_uowhfTreeHash_le
        A n hn (C.le_blockLen n) hB (C.length_eq n) hm₀ hm₁)

/-- **Conditional `ETCR → TCR` (zero loss):** transfers concrete enhanced target collision
resistance along `TargetCollisionFinder.toEnhancedFinder`. -/
theorem succWithin_targetCollision_of_enhancedTargetCollision_of_reduction_le
    {Res ResETCR : Type*} (keyLen : ℕ → ℕ)
    (H : ℕ → List Bool → List Bool → List Bool) (valid : ℕ → List Bool → Bool)
    (WithinETCR : ℕ → ResETCR → EnhancedTargetCollisionFinder → Prop)
    {ε_etcr : ℕ → ResETCR → ℝ≥0}
    (hetcr : Game.SuccWithin
      (fun A n => ProbComp.eval (enhancedTargetCollisionGame keyLen H valid A n))
      WithinETCR ε_etcr)
    (rETCR : ℕ → Res → ResETCR)
    (WithinTarget : ℕ → Res → TargetCollisionFinder → Prop)
    (hred : ∀ n res A, WithinTarget n res A →
      WithinETCR n (rETCR n res) A.toEnhancedFinder) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (targetCollisionGame keyLen H valid A n))
      WithinTarget (fun n res => ε_etcr n (rETCR n res)) := by
  simpa only [one_mul, add_zero] using Game.SuccWithin.of_reduction hetcr
    TargetCollisionFinder.toEnhancedFinder rETCR (fun _ _ => 1) (fun _ _ => 0) hred
    (fun n _ A _ => by
      rw [← eval_enhancedTargetCollisionGame_toEnhancedFinder]
      simp)

/-- **Conditional `TCR → ETCR` (`appendKeyHash`, Exercise 8.27(d), zero loss):** transfers concrete
target collision resistance along `EnhancedTargetCollisionFinder.toTargetFinder`. -/
theorem succWithin_appendKeyHash_of_targetCollision_of_reduction_le
    {Res ResTCR : Type*} (keyLen : ℕ → ℕ)
    (H : ℕ → List Bool → List Bool → List Bool) (valid : ℕ → List Bool → Bool)
    (WithinTCR : ℕ → ResTCR → TargetCollisionFinder → Prop)
    {ε_tcr : ℕ → ResTCR → ℝ≥0}
    (htcr : Game.SuccWithin
      (fun A n => ProbComp.eval (targetCollisionGame keyLen H valid A n))
      WithinTCR ε_tcr)
    (rTCR : ℕ → Res → ResTCR)
    (WithinTarget : ℕ → Res → EnhancedTargetCollisionFinder → Prop)
    (hred : ∀ n res A, WithinTarget n res A →
      WithinTCR n (rTCR n res) A.toTargetFinder) :
    Game.SuccWithin
      (fun A n =>
        ProbComp.eval (enhancedTargetCollisionGame keyLen (appendKeyHash H) valid A n))
      WithinTarget (fun n res => ε_tcr n (rTCR n res)) := by
  simpa only [one_mul, add_zero] using Game.SuccWithin.of_reduction htcr
    EnhancedTargetCollisionFinder.toTargetFinder rTCR (fun _ _ => 1) (fun _ _ => 0) hred
    (fun n _ A _ => by
      simpa only [one_mul, add_zero] using
        succProbability_enhancedTargetCollisionGame_appendKeyHash_le keyLen H valid A n)

/-! ### Conditional separations (`OWF ⇏ SPR` and `SPR ⇏ OWF` at bounded compression) -/

/-- **Conditional `OWF` preservation under `ignoreHeadBit`:** transfers concrete one-wayness of
`f` at length `n` along `ignoreHeadBitInverter` to `ignoreHeadBit f` at length `n + 1`. -/
theorem succWithin_inversionOn_ignoreHeadBit_of_oneWayOn_of_reduction_le
    {Res ResOWF : Type*} (f : List Bool → List Bool) {valid : ℕ → List Bool → Bool}
    (hvalid : ∀ n w, valid (n + 1) w = true → valid n w.tail = true)
    (WithinOWF : ℕ → ResOWF → Inverter → Prop)
    {ε : ℕ → ResOWF → ℝ≥0}
    (howf : Game.SuccWithin
      (fun A n => ProbComp.eval (inversionGameOn f valid A n)) WithinOWF ε)
    (rOWF : ℕ → Res → ResOWF)
    (WithinTarget : ℕ → Res → Inverter → Prop)
    (hred : ∀ n res A, WithinTarget n res A →
      WithinOWF n (rOWF n res) (ignoreHeadBitInverter A)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (inversionGameOn (ignoreHeadBit f) valid A (n + 1)))
      WithinTarget (fun n res => ε n (rOWF n res)) := by
  simpa only [one_mul, add_zero] using Game.SuccWithin.of_reduction howf ignoreHeadBitInverter
    rOWF (fun _ _ => 1) (fun _ _ => 0) hred
    (fun n _ A _ => by
      simpa only [one_mul, add_zero] using
        succProbability_inversionGameOn_ignoreHeadBit_succ_le f (hvalid n) A)

/-- **Concrete `SPR` break for `ignoreHeadBit f`:** `flipHeadBit` wins
`secondPreimageGameOn (ignoreHeadBit f) valid` with probability `1` whenever `valid n` accepts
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

/-- **Concrete `SPR` preservation under `plantEasyBranch k H`:** running the same second-preimage
finder in both games transfers concrete second-preimage resistance with factor `1` and loss `0`. -/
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

end Cslib.Crypto.HashHierarchy
