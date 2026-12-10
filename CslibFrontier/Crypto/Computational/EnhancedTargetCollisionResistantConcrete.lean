/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.EnhancedTargetCollisionResistant
public import CslibFrontier.Crypto.Computational.FlipHeadBit
public import CslibFrontier.Crypto.Computational.TargetCollisionResistant.Concrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete security of enhanced target collision resistance

Provides domain-monotonicity, `KeyedHashFamily`, `Game.IndistinguishableWithin`, and
concrete-to-asymptotic bounds over
`CslibFrontier.Crypto.Computational.EnhancedTargetCollisionResistant` (complementing the core
unbundled `succWithin_targetCollisionGame_of_enhanced_of_reduction` and
`succWithin_enhancedTargetCollisionGame_appendKeyHash_of_reduction` steps in
`CslibFrontier/Crypto/Computational/TargetCollisionResistant/Concrete.lean`), together with sharp
concrete separations and omitting-key sharpness counterexamples.

## Cost models and scope

* **Conditional transfer steps (`..._of_reduction`, `#4088`, `#5285`):** Every `..._of_reduction`
  theorem below is a **conditional concrete transfer step**, not a self-contained concrete security
  reduction: each takes a caller-supplied resource map `mapRes` and admissibility assumption
  (`hwithin`) rather than deriving concrete machine runtimes and encoded program sizes. Asymptotic
  uniform strict-PPT certificates reside in
  `CslibFrontier/Crypto/Computational/EnhancedTargetCollisionResistant.lean`. Subject to
  `#5285`, do not instantiate `Within` predicates with asymptotic `IsPPT` / `IsOraclePPT` or with
  unbounded-control predicates (such as `Game.WithinTime` / `ComputesInTime`, which omit control-
  state count, work-tape count, and transition-table size and thus permit per-parameter lookup
  tables); computational instantiations must restrict encoded machine/circuit descriptions.
* **Negated refutations:** Rather than bundling per-attack negated wrappers alone, each exact
  probability-`1` attack combines with `Game.SuccWithin.not_of_lt` in
  `CslibFrontier/Crypto/Game/Concrete.lean` to refute every `(Within, ε)` admitting the attack
  adversary with `ε n r < 1`.
* **Shared helpers:** `succWithin_targetCollisionGame_of_enhanced_of_reduction` and
  `succWithin_enhancedTargetCollisionGame_appendKeyHash_of_reduction` live in
  `CslibFrontier/Crypto/Computational/TargetCollisionResistant/Concrete.lean`; `flipHeadBit`
  lemmas (`flipHeadBit_ne_self`, `length_flipHeadBit_of_ne_nil`, `computableInPolyTime_flipHeadBit`)
  live in `CslibFrontier/Crypto/Computational/FlipHeadBit.lean`.

## Main definitions

* `Cslib.Crypto.appendTailKeyHash`: partial key-append construction `H n k msg ++ k.tail`
  dropping only the leading bit of `k`, sharpening Exercise 8.27(d) (`++ k`).
* `Cslib.Crypto.keyFlipEnhancedAdversary`: uniform strict-PPT two-stage enhanced target-collision
  adversary committing to target `m₀` and flipping the first bit of the sampled key via
  `flipHeadBit`.
* `Cslib.Crypto.fixedRowKeyedHashFamily`: explicit key-ignoring `KeyedHashFamily` mapping
  `(k, msg)` to the fixed-width prefix `BitString.listRow (n + 1) 0 msg`.

## Main results

* `Cslib.Crypto.succProbability_enhancedTargetCollisionGame_mono`,
  `Cslib.Crypto.succWithin_enhancedTargetCollisionGame_mono`,
  `Cslib.Crypto.EnhancedTargetCollisionResistantOn.mono`: domain monotonicity for
  `enhancedTargetCollisionGame` and `EnhancedTargetCollisionResistantOn`.
* `Cslib.Crypto.succWithin_enhancedTargetCollisionGame_keyedAppendKeyHash_of_reduction`:
  conditional `KeyedHashFamily.appendKeyHash` `Game.SuccWithin` transfer step via
  `succProbability_enhancedTargetCollisionGame_appendKeyHash_le` (`#4088`, `#5285`).
* `Cslib.Crypto.succWithin_targetCollisionGame_keyed_of_enhanced_of_reduction`: conditional
  `KeyedHashFamily` transfer from enhanced TCR to (domain-restricted) TCR (`#4088`, `#5285`).
* `Cslib.Crypto.indistinguishableWithin_enhancedTargetCollisionGame_appendKeyHash_of_reduction`:
  `Game.IndistinguishableWithin` transfer step for `appendKeyHash` (`#4088`, `#5285`).
* `Cslib.Crypto.EnhancedTargetCollisionResistantOn.of_succWithin`,
  `Cslib.Crypto.KeyedHashFamily.EnhancedTargetCollisionResistant.of_succWithin`:
  concrete-to-asymptotic recovery bridges.
* `Cslib.Crypto.succProbability_targetCollisionGame_eq_zero_of_inj`,
  `Cslib.Crypto.succWithin_targetCollisionGame_eq_zero_of_inj`: exact `0`-error plain TCR for any
  keywise-injective hash.
* `Cslib.Crypto.isPPT_keyFlipEnhancedAdversary`,
  `Cslib.Crypto.succProbability_enhancedTargetCollisionGame_keyFlip_eq_one_of_eq`,
  `Cslib.Crypto.not_succWithin_enhancedTargetCollisionGame_keyFlip_of_eq`: uniform strict-PPT
  probability-`1` break whenever `H n (flipHeadBit k) m₀ = H n k m₀`.
* `Cslib.Crypto.succWithin_targetCollisionGame_keyIndependent`,
  `Cslib.Crypto.succWithin_enhancedTargetCollisionGame_appendKeyHash_keyIndependent`,
  `Cslib.Crypto.succProbability_enhancedTargetCollisionGame_keyIndependent_eq_one`,
  `Cslib.Crypto.not_succWithin_enhancedTargetCollisionGame_keyIndependent`: unconditional `0`-error
  TCR and `appendKeyHash` eTCR vs. exact `= 1` eTCR break when `++ k` is omitted.
* `Cslib.Crypto.succWithin_targetCollisionGame_appendTailKeyHash_keyIndependent`,
  `Cslib.Crypto.succProbability_enhancedTargetCollisionGame_appendTailKeyHash_eq_one`,
  `Cslib.Crypto.not_succWithin_enhancedTargetCollisionGame_appendTailKeyHash`: exact `0`-error
  TCR yet `= 1` eTCR break when appending `k.tail` instead of full `k`.
* `Cslib.Crypto.succWithin_targetCollisionGame_fixedRowKeyedHashFamily`,
  `Cslib.Crypto.succWithin_enhancedTargetCollisionGame_fixedRowKeyedHashFamily_appendKeyHash`,
  `Cslib.Crypto.succProbability_enhancedTargetCollisionGame_fixedRowKeyedHashFamily_eq_one`,
  `Cslib.Crypto.not_succWithin_enhancedTargetCollisionGame_fixedRowKeyedHashFamily`: bundled
  `KeyedHashFamily` separation on `(n + 1)`-bit messages before vs. after `.appendKeyHash`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Sections 8.11.2–8.11.3 and Exercise 8.27(d), p. 354.
-/

public section

namespace Cslib.Crypto

open ProbComp Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Domain monotonicity, `KeyedHashFamily` reductions, and asymptotic recovery -/

/-- Narrowing the message validity predicate from `valid₂` to `valid₁` cannot increase winning
probability in `enhancedTargetCollisionGame`. -/
theorem succProbability_enhancedTargetCollisionGame_mono
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid₁ valid₂ : ℕ → List Bool → Bool} (adversary : EnhancedTargetCollisionFinder) (n : ℕ)
    (hsub : ∀ m, valid₁ n m = true → valid₂ n m = true) :
    Game.succProbability
        (ProbComp.eval (enhancedTargetCollisionGame keyLen H valid₁ adversary n)) ≤
      Game.succProbability
        (ProbComp.eval (enhancedTargetCollisionGame keyLen H valid₂ adversary n)) := by
  have hle :
      (ProbComp.eval (enhancedTargetCollisionGame keyLen H valid₁ adversary n)) true ≤
        (ProbComp.eval (enhancedTargetCollisionGame keyLen H valid₂ adversary n)) true := by
    simp only [enhancedTargetCollisionGame, ProbComp.eval_bind, ProbComp.eval_pure]
    apply PMF.bind_apply_mono_on_support; intro choice _
    apply PMF.bind_apply_mono_on_support; intro k _
    apply PMF.bind_apply_mono_on_support; intro ans _
    cases hcol : isEnhancedTargetCollision keyLen H valid₁ n k choice.1 ans.1 ans.2
    · simp
    · obtain ⟨hm₀, hm', hk', hne, heq⟩ := isEnhancedTargetCollision_eq_true_iff.mp hcol
      rw [isEnhancedTargetCollision_eq_true_iff.mpr
        ⟨hsub choice.1 hm₀, hsub ans.2 hm', hk', hne, heq⟩]
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hle

/-- **Concrete domain monotonicity for `enhancedTargetCollisionGame`**: transfers a
`Game.SuccWithin` bound from `valid₂` to `valid₁` whenever `valid₁` implies `valid₂` and `Within₁`
refines `Within₂` via `mapRes` (`#4088`, `#5285`). -/
theorem succWithin_enhancedTargetCollisionGame_mono
    {Resource₁ Resource₂ : Type*}
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid₁ valid₂ : ℕ → List Bool → Bool}
    (hsub : ∀ n m, valid₁ n m = true → valid₂ n m = true)
    {Within₁ : ℕ → Resource₁ → EnhancedTargetCollisionFinder → Prop}
    {Within₂ : ℕ → Resource₂ → EnhancedTargetCollisionFinder → Prop}
    {ε : ℕ → Resource₂ → ℝ≥0}
    (hETCR : Game.SuccWithin
      (fun E n => ProbComp.eval (enhancedTargetCollisionGame keyLen H valid₂ E n)) Within₂ ε)
    (mapRes : ℕ → Resource₁ → Resource₂)
    (hwithin : ∀ n r E, Within₁ n r E → Within₂ n (mapRes n r) E) :
    Game.SuccWithin
      (fun E n => ProbComp.eval (enhancedTargetCollisionGame keyLen H valid₁ E n))
      Within₁ (fun n r => ε n (mapRes n r)) := by
  intro n r E hw
  exact (succProbability_enhancedTargetCollisionGame_mono E n (hsub n)).trans
    (hETCR n (mapRes n r) E (hwithin n r E hw))

/-- Restricting the valid input domain preserves `EnhancedTargetCollisionResistantOn`. -/
theorem EnhancedTargetCollisionResistantOn.mono
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid₁ valid₂ : ℕ → List Bool → Bool}
    (hETCR : EnhancedTargetCollisionResistantOn keyLen H valid₂)
    (hsub : ∀ᶠ n in Filter.atTop, ∀ m, valid₁ n m = true → valid₂ n m = true) :
    EnhancedTargetCollisionResistantOn keyLen H valid₁ := by
  apply EnhancedTargetCollisionResistantOn.of_negligible
  intro E hE
  refine negligible_of_eventually_le (hETCR.negligible E hE) ?_
  filter_upwards [hsub] with n hn
  exact succProbability_enhancedTargetCollisionGame_mono E n hn

/-- **Conditional concrete `KeyedHashFamily.appendKeyHash` transfer step ([BonehShoup2023],
Exercise 8.27(d); `#4088`, `#5285`)**: transfers a `Game.SuccWithin` bound on `targetCollisionGame`
for `H` to `enhancedTargetCollisionGame` for `H.appendKeyHash` with loss `1` and error `0`, assuming
the caller-supplied `mapRes` and `hwithin` embedding `E.toTargetFinder` via
`succProbability_enhancedTargetCollisionGame_appendKeyHash_le`. Computational callers must use
`Within` predicates that bound encoded machine descriptions rather than unbounded-control step
predicates or asymptotic `IsPPT`. -/
theorem succWithin_enhancedTargetCollisionGame_keyedAppendKeyHash_of_reduction
    {SourceResource TargetResource : Type*} (H : KeyedHashFamily)
    {SourceWithin : ℕ → SourceResource → TargetCollisionFinder → Prop}
    {TargetWithin : ℕ → TargetResource → EnhancedTargetCollisionFinder → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hTCR : Game.SuccWithin
      (fun T n => ProbComp.eval (targetCollisionGame H.keyLen H.eval (fun _ _ => true) T n))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r E, TargetWithin n r E → SourceWithin n (mapRes n r) E.toTargetFinder) :
    Game.SuccWithin
      (fun E n => ProbComp.eval
        (enhancedTargetCollisionGame H.appendKeyHash.keyLen H.appendKeyHash.eval
          (fun _ _ => true) E n))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  intro n r E hw
  exact (succProbability_enhancedTargetCollisionGame_appendKeyHash_le
      H.keyLen H.eval (fun _ _ => true) E n).trans
    (hTCR n (mapRes n r) E.toTargetFinder (hwithin n r E hw))

/-- **Conditional concrete `KeyedHashFamily` transfer from enhanced TCR to (domain-restricted) TCR
(`#4088`, `#5285`)**: lifts a `Game.SuccWithin` bound on `enhancedTargetCollisionGame` for `H` on
unrestricted inputs (`fun _ _ => true`) to `targetCollisionGame` for `H` on any predicate `valid`,
assuming the caller-supplied `mapRes` and `hwithin` embedding `A.toEnhancedFinder`. -/
theorem succWithin_targetCollisionGame_keyed_of_enhanced_of_reduction
    {SourceResource TargetResource : Type*} (H : KeyedHashFamily)
    (valid : ℕ → List Bool → Bool)
    {SourceWithin : ℕ → SourceResource → EnhancedTargetCollisionFinder → Prop}
    {TargetWithin : ℕ → TargetResource → TargetCollisionFinder → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hETCR : Game.SuccWithin
      (fun E n => ProbComp.eval
        (enhancedTargetCollisionGame H.keyLen H.eval (fun _ _ => true) E n))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) A.toEnhancedFinder) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (targetCollisionGame H.keyLen H.eval valid A n))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  have hvalid := succWithin_enhancedTargetCollisionGame_mono (keyLen := H.keyLen) (H := H.eval)
    (valid₁ := valid) (valid₂ := fun _ _ => true) (fun _ _ _ => rfl) hETCR
    (fun _ r => r) (fun _ _ _ hw => hw)
  exact succWithin_targetCollisionGame_of_enhanced_of_reduction hvalid mapRes hwithin

/-- **`Game.IndistinguishableWithin` transfer step for `appendKeyHash` ([BonehShoup2023],
Exercise 8.27(d); `#4088`, `#5285`)**: lifts concrete indistinguishability from `PMF.pure false`
in `targetCollisionGame` for `H` to `enhancedTargetCollisionGame` for `appendKeyHash H` along
`mapRes` and `hwithin` for `E.toTargetFinder`. -/
theorem indistinguishableWithin_enhancedTargetCollisionGame_appendKeyHash_of_reduction
    {SourceResource TargetResource : Type*}
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool}
    {SourceWithin : ℕ → SourceResource → TargetCollisionFinder → Prop}
    {TargetWithin : ℕ → TargetResource → EnhancedTargetCollisionFinder → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hTCR : Game.IndistinguishableWithin
      (fun T n => ProbComp.eval (targetCollisionGame keyLen H valid T n))
      (fun _ _ => PMF.pure false) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r E, TargetWithin n r E →
      SourceWithin n (mapRes n r) E.toTargetFinder) :
    Game.IndistinguishableWithin
      (fun E n => ProbComp.eval (enhancedTargetCollisionGame keyLen (appendKeyHash H) valid E n))
      (fun _ _ => PMF.pure false) TargetWithin (fun n r => ε n (mapRes n r)) :=
  (Game.indistinguishableWithin_pure_false_iff _ _ _).mpr <|
    succWithin_enhancedTargetCollisionGame_appendKeyHash_of_reduction
      ((Game.indistinguishableWithin_pure_false_iff _ _ _).mp hTCR) mapRes hwithin

/-- **Concrete-to-asymptotic recovery for `EnhancedTargetCollisionResistantOn`**: if every strict
PPT `EnhancedTargetCollisionFinder` eventually lies in `Within n (r n)` for some `PolyResource`
schedule `r` along which `ε n (r n)` is negligible, then `H` is asymptotically
`EnhancedTargetCollisionResistantOn`. -/
theorem EnhancedTargetCollisionResistantOn.of_succWithin {Resource : Type*}
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool}
    {Within : ℕ → Resource → EnhancedTargetCollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (h : Game.SuccWithin
      (fun E n => ProbComp.eval (enhancedTargetCollisionGame keyLen H valid E n)) Within ε)
    (hsched : ∀ adversary : EnhancedTargetCollisionFinder, adversary.IsPPT →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ᶠ n in Filter.atTop, Within n (r n) adversary)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    EnhancedTargetCollisionResistantOn keyLen H valid :=
  Game.IndistinguishableWithin.indistinguishable PolyResource
    ((Game.indistinguishableWithin_pure_false_iff _ _ _).mpr h) hsched hneg

/-- **Concrete-to-asymptotic recovery for `KeyedHashFamily.EnhancedTargetCollisionResistant`**. -/
theorem KeyedHashFamily.EnhancedTargetCollisionResistant.of_succWithin {Resource : Type*}
    (H : KeyedHashFamily)
    {Within : ℕ → Resource → EnhancedTargetCollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (h : Game.SuccWithin
      (fun E n => ProbComp.eval
        (enhancedTargetCollisionGame H.keyLen H.eval (fun _ _ => true) E n)) Within ε)
    (hsched : ∀ adversary : EnhancedTargetCollisionFinder, adversary.IsPPT →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ᶠ n in Filter.atTop, Within n (r n) adversary)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    H.EnhancedTargetCollisionResistant :=
  EnhancedTargetCollisionResistantOn.of_succWithin PolyResource h hsched hneg

/-! ### Sharp concrete separations and omitting-`++ k` counterexamples -/

/-- Partial key-append construction `H(k, m) ++ k.tail` that omits only the leading bit of `k`,
contrasting with Exercise 8.27(d)'s full `appendKeyHash` (`H(k, m) ++ k`). -/
@[expose]
def appendTailKeyHash (H : ℕ → List Bool → List Bool → List Bool)
    (n : ℕ) (k msg : List Bool) : List Bool :=
  H n k msg ++ k.tail

/-- Explicit two-stage strict-PPT enhanced target-collision adversary targeting fixed message `m₀`:
Stage 1 outputs `(m₀, [])`, and Stage 2 flips the first bit of the challenged key via `flipHeadBit`,
returning `(flipHeadBit k, m₀)`. -/
def keyFlipEnhancedAdversary (m₀ : List Bool) : EnhancedTargetCollisionFinder where
  choose _ := pure (m₀, [])
  find _ _ key := pure (flipHeadBit key, m₀)

/-- For every fixed `m₀ : List Bool`, `keyFlipEnhancedAdversary m₀` is uniformly strict PPT in both
stages. -/
theorem isPPT_keyFlipEnhancedAdversary (m₀ : List Bool) :
    (keyFlipEnhancedAdversary m₀).IsPPT where
  choose :=
    (by polytime : ComputableInPolyTime (fun _ : ℕ => (m₀, []))
      encUnary (encProd encBits encBits)).isPPTOn
  find :=
    (by polytime : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      (flipHeadBit p.2.2, m₀)) (encProd encUnary (encProd encBits encBits))
      (encProd encBits encBits)).isPPTOn

/-- **Exact `0`-error plain TCR for any keywise-injective hash**: if `H n k` is injective on valid
messages at `n` for every `keyLen n`-bit key `k`, every `TargetCollisionFinder` wins
`targetCollisionGame` with probability `0`. -/
theorem succProbability_targetCollisionGame_eq_zero_of_inj
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} (adversary : TargetCollisionFinder) (n : ℕ)
    (hinj : ∀ k m₀ m₁, k.length = keyLen n → valid n m₀ = true → valid n m₁ = true →
      H n k m₀ = H n k m₁ → m₀ = m₁) :
    Game.succProbability
      (ProbComp.eval (targetCollisionGame keyLen H valid adversary n)) = 0 := by
  have heval :
      ProbComp.eval (targetCollisionGame keyLen H valid adversary n) = PMF.pure false := by
    simp only [targetCollisionGame, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList]
    trans (ProbComp.eval (adversary.choose n)).bind fun _ => PMF.pure false
    · apply PMF.bind_congr_on_support; intro choice _
      trans (BitString.uniformList (keyLen n)).bind fun _ => PMF.pure false
      · apply PMF.bind_congr_on_support; intro k hk
        have hk_len : k.length = keyLen n := BitString.length_of_mem_support_uniformList hk
        trans (ProbComp.eval (adversary.find n choice.2 k)).bind fun _ => PMF.pure false
        · apply PMF.bind_congr_on_support; intro m₁ _
          congr 1
          exact Bool.eq_false_iff.mpr fun hcol => by
            obtain ⟨hm₀, hm₁, hne, heq⟩ := isCollision_eq_true_iff.mp hcol
            exact hne (hinj k choice.1 m₁ hk_len hm₀ hm₁ heq)
        · simp [PMF.bind_const]
      · simp [PMF.bind_const]
    · simp [PMF.bind_const]
  simp [Game.succProbability, heval]

/-- **Unconditional `Game.SuccWithin` zero-error TCR security for any keywise-injective hash**
over arbitrary `{Resource} {Within}`. -/
theorem succWithin_targetCollisionGame_eq_zero_of_inj
    {Resource : Type*} (Within : ℕ → Resource → TargetCollisionFinder → Prop)
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool}
    (hinj : ∀ n k m₀ m₁, k.length = keyLen n → valid n m₀ = true → valid n m₁ = true →
      H n k m₀ = H n k m₁ → m₀ = m₁) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (targetCollisionGame keyLen H valid A n))
      Within (fun _ _ => 0) := by
  intro n _ A _
  rw [succProbability_targetCollisionGame_eq_zero_of_inj A n (hinj n)]

/-- **Exact probability-`1` enhanced target-collision break via `keyFlipEnhancedAdversary`**: at any
`n` with `1 ≤ keyLen n`, valid `m₀`, and invariance `H n (flipHeadBit k) m₀ = H n k m₀`,
`keyFlipEnhancedAdversary m₀` wins `enhancedTargetCollisionGame` with probability `1`. -/
theorem succProbability_enhancedTargetCollisionGame_keyFlip_eq_one_of_eq
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} {n : ℕ} {m₀ : List Bool}
    (hkey : 1 ≤ keyLen n) (hm₀ : valid n m₀ = true)
    (heq : ∀ k, k.length = keyLen n → H n (flipHeadBit k) m₀ = H n k m₀) :
    Game.succProbability
      (ProbComp.eval
        (enhancedTargetCollisionGame keyLen H valid (keyFlipEnhancedAdversary m₀) n)) = 1 := by
  have heval :
      ProbComp.eval
          (enhancedTargetCollisionGame keyLen H valid (keyFlipEnhancedAdversary m₀) n) =
        PMF.pure true := by
    simp only [enhancedTargetCollisionGame, keyFlipEnhancedAdversary, ProbComp.eval_bind,
      ProbComp.eval_pure, pure_bind, BitString.eval_sampleList]
    trans (BitString.uniformList (keyLen n)).bind fun _ => PMF.pure true
    · apply PMF.bind_congr_on_support; intro k hk
      have hk_len : k.length = keyLen n := BitString.length_of_mem_support_uniformList hk
      have hk_ne : k ≠ [] := List.ne_nil_of_length_pos (by omega)
      congr 1
      rw [isEnhancedTargetCollision_eq_true_iff]
      exact ⟨hm₀, hm₀, (length_flipHeadBit_of_ne_nil hk_ne).trans hk_len,
        fun hpair => flipHeadBit_ne_self k (Prod.mk.inj hpair).1, heq k hk_len⟩
    · simp [PMF.bind_const]
  simp [Game.succProbability, heval]

/-- Refute any `Game.SuccWithin` bound strictly below `1` admitting `keyFlipEnhancedAdversary m₀`
when `1 ≤ keyLen n`, `valid n m₀ = true`, and `H n (flipHeadBit k) m₀ = H n k m₀`. -/
theorem not_succWithin_enhancedTargetCollisionGame_keyFlip_of_eq
    {Resource : Type*} {Within : ℕ → Resource → EnhancedTargetCollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} {n : ℕ} {r : Resource} {m₀ : List Bool}
    (hkey : 1 ≤ keyLen n) (hm₀ : valid n m₀ = true)
    (heq : ∀ k, k.length = keyLen n → H n (flipHeadBit k) m₀ = H n k m₀)
    (hw : Within n r (keyFlipEnhancedAdversary m₀)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun E m => ProbComp.eval (enhancedTargetCollisionGame keyLen H valid E m)) Within ε :=
  Game.SuccWithin.not_of_lt n r (keyFlipEnhancedAdversary m₀) hw <| by
    simpa only [succProbability_enhancedTargetCollisionGame_keyFlip_eq_one_of_eq hkey hm₀ heq]
      using hε

/-- **Exact `0`-error plain TCR for any key-independent injective hash** `H n k m := f n m` over
arbitrary `{Resource} {Within}` (covering unrestricted `List Bool` via `f := fun _ m => m`). -/
theorem succWithin_targetCollisionGame_keyIndependent
    {Resource : Type*} (Within : ℕ → Resource → TargetCollisionFinder → Prop)
    (keyLen : ℕ → ℕ) (f : ℕ → List Bool → List Bool) (valid : ℕ → List Bool → Bool)
    (hinj : ∀ n m₀ m₁, valid n m₀ = true → valid n m₁ = true → f n m₀ = f n m₁ → m₀ = m₁) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (targetCollisionGame keyLen (fun n _ m => f n m) valid A n))
      Within (fun _ _ => 0) :=
  succWithin_targetCollisionGame_eq_zero_of_inj Within fun n _ m₀ m₁ _ => hinj n m₀ m₁

/-- **Appending the full key restores exact `0`-error eTCR** for any key-independent hash `f n m`
that is injective on `valid n`. -/
theorem succWithin_enhancedTargetCollisionGame_appendKeyHash_keyIndependent
    {Resource : Type*} (Within : ℕ → Resource → EnhancedTargetCollisionFinder → Prop)
    (keyLen : ℕ → ℕ) (f : ℕ → List Bool → List Bool) (valid : ℕ → List Bool → Bool)
    (hinj : ∀ n m₀ m₁, valid n m₀ = true → valid n m₁ = true → f n m₀ = f n m₁ → m₀ = m₁) :
    Game.SuccWithin
      (fun E n => ProbComp.eval
        (enhancedTargetCollisionGame keyLen (appendKeyHash (fun n _ m => f n m)) valid E n))
      Within (fun _ _ => 0) :=
  succWithin_enhancedTargetCollisionGame_appendKeyHash_of_reduction
    (succWithin_targetCollisionGame_keyIndependent (fun _ (_ : Unit) _ => True)
      keyLen f valid hinj)
    (fun _ _ => ()) (fun _ _ _ _ => trivial)

/-- **Omitting `++ k` completely breaks eTCR (`= 1`)**: every key-independent function `f n m`
(even when unconditionally `0`-error TCR on all `List Bool`, as `f := fun _ m => m`) loses
`enhancedTargetCollisionGame` with probability `1` whenever `1 ≤ keyLen n` and `valid n m₀`. -/
theorem succProbability_enhancedTargetCollisionGame_keyIndependent_eq_one
    {keyLen : ℕ → ℕ} {f : ℕ → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {n : ℕ} {m₀ : List Bool} (hkey : 1 ≤ keyLen n) (hm₀ : valid n m₀ = true) :
    Game.succProbability
      (ProbComp.eval
        (enhancedTargetCollisionGame keyLen (fun n _ m => f n m) valid
          (keyFlipEnhancedAdversary m₀) n)) = 1 :=
  succProbability_enhancedTargetCollisionGame_keyFlip_eq_one_of_eq hkey hm₀ fun _ _ => rfl

/-- Refute any `Game.SuccWithin` eTCR bound strictly below `1` for key-independent
`fun n _ m => f n m` when `Within n r (keyFlipEnhancedAdversary m₀)`. -/
theorem not_succWithin_enhancedTargetCollisionGame_keyIndependent
    {Resource : Type*} {Within : ℕ → Resource → EnhancedTargetCollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    {keyLen : ℕ → ℕ} {f : ℕ → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {n : ℕ} {r : Resource} {m₀ : List Bool}
    (hkey : 1 ≤ keyLen n) (hm₀ : valid n m₀ = true)
    (hw : Within n r (keyFlipEnhancedAdversary m₀)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun E m => ProbComp.eval (enhancedTargetCollisionGame keyLen (fun n _ m => f n m) valid E m))
      Within ε :=
  not_succWithin_enhancedTargetCollisionGame_keyFlip_of_eq hkey hm₀ (fun _ _ => rfl) hw hε

/-- **Exact `0`-error plain TCR for `appendTailKeyHash (fun n _ m => f n m)`**: fixing `k` fixes
`k.tail`, so `m ↦ f n m ++ k.tail` inherits injectivity on `valid n`. -/
theorem succWithin_targetCollisionGame_appendTailKeyHash_keyIndependent
    {Resource : Type*} (Within : ℕ → Resource → TargetCollisionFinder → Prop)
    (keyLen : ℕ → ℕ) (f : ℕ → List Bool → List Bool) (valid : ℕ → List Bool → Bool)
    (hinj : ∀ n m₀ m₁, valid n m₀ = true → valid n m₁ = true → f n m₀ = f n m₁ → m₀ = m₁) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame keyLen (appendTailKeyHash (fun n _ m => f n m)) valid A n))
      Within (fun _ _ => 0) :=
  succWithin_targetCollisionGame_eq_zero_of_inj Within fun n _ m₀ m₁ _ hm₀ hm₁ heq =>
    hinj n m₀ m₁ hm₀ hm₁ (List.append_cancel_right heq)

/-- **Omitting even 1 bit of `++ k` (`appendTailKeyHash`) breaks eTCR with probability `1`**: since
`(flipHeadBit k).tail = k.tail` for `k ≠ []`, `keyFlipEnhancedAdversary m₀` wins with probability
`1` whenever `1 ≤ keyLen n` and `valid n m₀ = true`. -/
theorem succProbability_enhancedTargetCollisionGame_appendTailKeyHash_eq_one
    {keyLen : ℕ → ℕ} {f : ℕ → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {n : ℕ} {m₀ : List Bool} (hkey : 1 ≤ keyLen n) (hm₀ : valid n m₀ = true) :
    Game.succProbability
      (ProbComp.eval
        (enhancedTargetCollisionGame keyLen (appendTailKeyHash (fun n _ m => f n m)) valid
          (keyFlipEnhancedAdversary m₀) n)) = 1 :=
  succProbability_enhancedTargetCollisionGame_keyFlip_eq_one_of_eq hkey hm₀ fun k hk => by
    cases k with
    | nil => simp at hk; omega
    | cons _ _ => rfl

/-- Refute any `Game.SuccWithin` eTCR bound strictly below `1` for
`appendTailKeyHash (fun n _ m => f n m)` when `Within n r (keyFlipEnhancedAdversary m₀)`. -/
theorem not_succWithin_enhancedTargetCollisionGame_appendTailKeyHash
    {Resource : Type*} {Within : ℕ → Resource → EnhancedTargetCollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    {keyLen : ℕ → ℕ} {f : ℕ → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {n : ℕ} {r : Resource} {m₀ : List Bool}
    (hkey : 1 ≤ keyLen n) (hm₀ : valid n m₀ = true)
    (hw : Within n r (keyFlipEnhancedAdversary m₀)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun E m => ProbComp.eval
        (enhancedTargetCollisionGame keyLen (appendTailKeyHash (fun n _ m => f n m)) valid E m))
      Within ε :=
  not_succWithin_enhancedTargetCollisionGame_keyFlip_of_eq hkey hm₀
    (fun k hk => by
      cases k with
      | nil => simp at hk; omega
      | cons _ _ => rfl)
    hw hε

/-! ### Bundled `KeyedHashFamily` sharpness witness (`fixedRowKeyedHashFamily`) -/

/-- Explicit key-ignoring `KeyedHashFamily` (`keyLen n = digestLen n = n + 1`,
`eval n _ msg := BitString.listRow (n + 1) 0 msg`). On fixed-length `(n + 1)`-bit inputs,
`fixedRowKeyedHashFamily` is unconditionally `0`-error target collision-resistant and
`fixedRowKeyedHashFamily.appendKeyHash` is unconditionally `0`-error enhanced target
collision-resistant, while `fixedRowKeyedHashFamily` itself fails `enhancedTargetCollisionGame`
with probability `1`. -/
@[expose]
def fixedRowKeyedHashFamily : KeyedHashFamily where
  keyLen n := n + 1
  digestLen n := n + 1
  eval n _ msg := BitString.listRow (n + 1) 0 msg
  keyLen_polyTime := by polytime
  digestLen_polyTime := by polytime
  polyTime := by polytime
  le_digestLen := fun _ => Nat.le_succ _
  length_eq n _ msg _ := BitString.length_listRow (n + 1) 0 msg

/-- On `(n + 1)`-bit messages, `fixedRowKeyedHashFamily` satisfies exact `0`-error plain TCR
(`Game.SuccWithin`) over every resource predicate `Within`. -/
theorem succWithin_targetCollisionGame_fixedRowKeyedHashFamily
    {Resource : Type*} (Within : ℕ → Resource → TargetCollisionFinder → Prop) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame fixedRowKeyedHashFamily.keyLen fixedRowKeyedHashFamily.eval
          (fun m x => x.length == m + 1) A n))
      Within (fun _ _ => 0) := by
  simpa only [fixedRowKeyedHashFamily] using
    succWithin_targetCollisionGame_keyIndependent Within (fun n => n + 1)
      (fun n msg => BitString.listRow (n + 1) 0 msg) (fun m x => x.length == m + 1)
      fun n m₀ m₁ hm₀ hm₁ heq => by
        have h0 : BitString.listRow (n + 1) 0 m₀ = m₀ := by
          rw [BitString.listRow_zero, BitString.ofFn_ofList (beq_iff_eq.mp hm₀)]
        have h1 : BitString.listRow (n + 1) 0 m₁ = m₁ := by
          rw [BitString.listRow_zero, BitString.ofFn_ofList (beq_iff_eq.mp hm₁)]
        exact h0.symm.trans (heq.trans h1)

/-- Wrapping `fixedRowKeyedHashFamily` with `KeyedHashFamily.appendKeyHash` yields exact `0`-error
enhanced TCR on `(n + 1)`-bit messages over every resource predicate `Within`. -/
theorem succWithin_enhancedTargetCollisionGame_fixedRowKeyedHashFamily_appendKeyHash
    {Resource : Type*} (Within : ℕ → Resource → EnhancedTargetCollisionFinder → Prop) :
    Game.SuccWithin
      (fun E n => ProbComp.eval
        (enhancedTargetCollisionGame fixedRowKeyedHashFamily.appendKeyHash.keyLen
          fixedRowKeyedHashFamily.appendKeyHash.eval (fun m x => x.length == m + 1) E n))
      Within (fun _ _ => 0) :=
  succWithin_enhancedTargetCollisionGame_appendKeyHash_of_reduction
    (succWithin_targetCollisionGame_fixedRowKeyedHashFamily (fun _ (_ : Unit) _ => True))
    (fun _ _ => ()) (fun _ _ _ _ => trivial)

/-- Before applying `KeyedHashFamily.appendKeyHash`, `fixedRowKeyedHashFamily` loses
`enhancedTargetCollisionGame` with probability `1` at any parameter `n : ℕ`, even restricted to
`(n + 1)`-bit messages (`m₀ = List.replicate (n + 1) false`). -/
theorem succProbability_enhancedTargetCollisionGame_fixedRowKeyedHashFamily_eq_one (n : ℕ) :
    Game.succProbability
      (ProbComp.eval
        (enhancedTargetCollisionGame fixedRowKeyedHashFamily.keyLen fixedRowKeyedHashFamily.eval
          (fun m x => x.length == m + 1)
          (keyFlipEnhancedAdversary (List.replicate (n + 1) false)) n)) = 1 := by
  simpa only [fixedRowKeyedHashFamily] using
    succProbability_enhancedTargetCollisionGame_keyIndependent_eq_one
      (keyLen := fun n => n + 1) (f := fun n msg => BitString.listRow (n + 1) 0 msg)
      (valid := fun m x => x.length == m + 1) (Nat.le_add_left 1 n)
      (beq_iff_eq.mpr List.length_replicate)

/-- Refute any `Game.SuccWithin` eTCR bound strictly below `1` for `fixedRowKeyedHashFamily` on
`(n + 1)`-bit messages when `keyFlipEnhancedAdversary (List.replicate (n + 1) false)` is
admitted. -/
theorem not_succWithin_enhancedTargetCollisionGame_fixedRowKeyedHashFamily
    {Resource : Type*} {Within : ℕ → Resource → EnhancedTargetCollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (keyFlipEnhancedAdversary (List.replicate (n + 1) false))) (hε : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun E m => ProbComp.eval
        (enhancedTargetCollisionGame fixedRowKeyedHashFamily.keyLen fixedRowKeyedHashFamily.eval
          (fun m x => x.length == m + 1) E m))
      Within ε :=
  Game.SuccWithin.not_of_lt n r _ hw <| by
    simpa only [succProbability_enhancedTargetCollisionGame_fixedRowKeyedHashFamily_eq_one n]
      using hε

end Cslib.Crypto
