/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.EnhancedTargetCollisionResistant
public import CslibFrontier.Crypto.Computational.FlipHeadBit
public import CslibFrontier.Crypto.Computational.SecondPreimageResistant.XorTarget
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Concrete security of target collision resistance, enhanced TCR, and tree UOWHF

Provides conditional resource-indexed (`Game.SuccWithin`) concrete transfer steps and sharp
finite-parameter counterexamples over
`CslibFrontier.Crypto.Computational.TargetCollisionResistant` and
`CslibFrontier.Crypto.Computational.EnhancedTargetCollisionResistant`.

## Cost models and scope

* **Conditional transfer steps (`..._of_reduction`, `#4088`, `#5285`):** Every `..._of_reduction`
  theorem in this module is a **conditional concrete transfer step**, not a self-contained concrete
  security reduction: each accepts a caller-supplied resource map `mapRes` and admissibility
  assumption (`hwithin` / `hTarget`) rather than deriving concrete machine runtimes and encoded
  program sizes. Asymptotic uniform strict-PPT certificates reside in the base modules. Subject to
  `#5285`, do not instantiate `Within` predicates with asymptotic `IsPPT` / `IsOraclePPT` or with
  unbounded-control predicates (such as `Game.WithinTime` / `ComputesInTime`, which omit control-
  state count, work-tape count, and transition-table size and thus permit per-parameter lookup
  tables); computational instantiations must restrict encoded machine/circuit descriptions.
* **Negated refutations:** Rather than bundling per-attack negated wrappers, combine the exact
  success-probability equalities below with the generic `Game.SuccWithin.not_of_lt` lemma in
  `CslibFrontier/Crypto/Game/Concrete.lean`.
* **Shared helpers:** `tcrToCollisionFinder` and its exact game equality live in
  `CslibFrontier/Crypto/Computational/TargetCollisionResistant.lean`; `length_flipHeadBit_of_ne_nil`
  and `flipHeadBit_involutive` live in `CslibFrontier/Crypto/Computational/FlipHeadBit.lean`; the
  XOR-masked hash separating TCR from eTCR reuses `xorTargetHash id` from
  `CslibFrontier/Crypto/Computational/SecondPreimageResistant/XorTarget.lean`.

## Main definitions

* `Cslib.Crypto.TargetCollisionFinder.WithinMsgLen`: support-level input-length predicate for
  two-stage target-collision finders.
* `Cslib.Crypto.treeOverflowFinder`: explicit `2 ^ n + 1`-bit overflow finder breaking
  `uowhfTreeHash` beyond its `< 2 ^ n` capacity at every `n`.
* `Cslib.Crypto.fixedTreeOverflowFinder`: uniform strict-PPT constant-length overflow finder
  targeting an arbitrary fixed security parameter `n₀`.
* `Cslib.Crypto.targetedPairHash`: keyed hash with a single collapsing pair `{k, flipHeadBit k}`
  per key `k`, separating collision resistance from target collision resistance on `n`-bit inputs.
* `Cslib.Crypto.targetedPairCollisionFinder`: uniform strict-PPT collision finder breaking
  `targetedPairHash` in `collisionGame`.
* `Cslib.Crypto.flipPairEnhancedAdversary`: uniform strict-PPT adversary breaking `xorTargetHash id`
  in `enhancedTargetCollisionGame`.
* `Cslib.Crypto.appendTailKeyHash`: partial key-append construction `H n k msg ++ k.tail`
  dropping only the leading bit of `k`, sharpening Exercise 8.27(d) (`++ k`).
* `Cslib.Crypto.keyFlipEnhancedAdversary`: uniform strict-PPT two-stage enhanced target-collision
  adversary committing to target `m₀` and flipping the first bit of the sampled key via
  `flipHeadBit`.

## Main results

* `Cslib.Crypto.succWithin_targetCollisionGame_of_collision_of_reduction`: conditional CR-to-TCR
  concrete transfer step (`#4088`, `#5285`).
* `Cslib.Crypto.succWithin_targetCollisionGame_of_enhanced_of_reduction`: conditional eTCR-to-TCR
  concrete transfer step (`#4088`, `#5285`).
* `Cslib.Crypto.succWithin_enhancedTargetCollisionGame_appendKeyHash_of_reduction`: conditional
  TCR-to-eTCR concrete transfer step adapted from [BonehShoup2023], Exercise 8.27(d) (`#4088`,
  `#5285`).
* `Cslib.Crypto.isPPT_keyFlipEnhancedAdversary`,
  `Cslib.Crypto.succProbability_enhancedTargetCollisionGame_keyFlip_eq_one_of_eq`,
  `Cslib.Crypto.succWithin_targetCollisionGame_appendTailKeyHash`,
  `Cslib.Crypto.succProbability_enhancedTargetCollisionGame_appendTailKeyHash_eq_one`: Exercise
  8.27(d) sharpness showing that omitting even 1 bit of `++ k` (`appendTailKeyHash`) preserves exact
  `0`-error plain TCR while breaking eTCR with probability `1`.
* `Cslib.Crypto.succWithin_targetCollisionGame_uowhfTreeHash_of_reduction`: conditional
  domain-extension transfer step for `uowhfTreeHash` inside the `< 2 ^ n` capacity regime (`#4088`,
  `#5285`).
* `Cslib.Crypto.uowhfTreeHash_overflow_eq`,
  `Cslib.Crypto.succProbability_targetCollisionGame_uowhfTreeHash_overflow_eq_one`,
  `Cslib.Crypto.isPPT_fixedTreeOverflowFinder`,
  `Cslib.Crypto.succProbability_targetCollisionGame_uowhfTreeHash_fixedOverflow_eq_one`: sharp
  `> 2 ^ n` overflow collisions and probability-`1` attacks for every compression function `h`.
* `Cslib.Crypto.length_targetedPairHash`, `Cslib.Crypto.targetedPairHash_self_eq_flipHeadBit`,
  `Cslib.Crypto.succProbability_targetCollisionGame_targetedPairHash_le`,
  `Cslib.Crypto.succWithin_targetCollisionGame_targetedPairHash`,
  `Cslib.Crypto.isPPT_targetedPairCollisionFinder`,
  `Cslib.Crypto.succProbability_collisionGame_targetedPairHash_eq_one`: unconditional concrete CR
  vs. TCR separation on `n`-bit words.
* `Cslib.Crypto.succProbability_targetCollisionGame_xorTargetHash_id_eq_zero`,
  `Cslib.Crypto.succWithin_targetCollisionGame_xorTargetHash_id`,
  `Cslib.Crypto.isPPT_flipPairEnhancedAdversary`,
  `Cslib.Crypto.succProbability_enhancedTargetCollisionGame_xorTargetHash_id_eq_one`: unconditional
  concrete TCR vs. eTCR separation on `n`-bit words reusing `xorTargetHash id`.

## References

* [M. Naor, M. Yung, *Universal One-Way Hash Functions and their Cryptographic
  Applications*][NaorYung1989], Sections 2–3.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 8.11.2–8.11.3 and Exercise 8.27, p. 354.
-/

public section

namespace Cslib.Crypto

open ProbComp Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Conditional concrete `Game.SuccWithin` transfers (`..._of_reduction`) -/

/-- **Conditional concrete transfer step (not a self-contained concrete reduction; `#4088`,
`#5285`)**: transfers a `Game.SuccWithin` bound on `collisionGame` to `targetCollisionGame` with
loss `1` and error `0`, assuming the caller-supplied resource map `mapRes` and admissibility premise
`hwithin` for `tcrToCollisionFinder A`. Computational callers must use `Within` predicates that
bound encoded machine descriptions rather than unbounded-control step predicates or asymptotic
`IsPPT`. -/
theorem succWithin_targetCollisionGame_of_collision_of_reduction
    {SourceResource TargetResource : Type*}
    {H : List Bool → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {SourceWithin : ℕ → SourceResource → CollisionFinder → Prop}
    {TargetWithin : ℕ → TargetResource → TargetCollisionFinder → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hCR : Game.SuccWithin (fun C n => ProbComp.eval (collisionGame H valid C n))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (tcrToCollisionFinder A)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (targetCollisionGame id (fun _ k msg => H k msg) valid A n))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  intro n r A hw
  dsimp only
  rw [eval_targetCollisionGame_eq_collisionGame_tcrToCollisionFinder]
  exact hCR n (mapRes n r) (tcrToCollisionFinder A) (hwithin n r A hw)

/-- **Conditional concrete transfer step (not a self-contained concrete reduction; `#4088`,
`#5285`)**: transfers a `Game.SuccWithin` bound on `enhancedTargetCollisionGame` to
`targetCollisionGame` with loss `1` and error `0`, assuming the caller-supplied resource map
`mapRes` and admissibility premise `hwithin` for `A.toEnhancedFinder`. Computational callers must
use `Within` predicates that bound encoded machine descriptions rather than unbounded-control step
predicates or asymptotic `IsPPT`. -/
theorem succWithin_targetCollisionGame_of_enhanced_of_reduction
    {SourceResource TargetResource : Type*}
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool}
    {SourceWithin : ℕ → SourceResource → EnhancedTargetCollisionFinder → Prop}
    {TargetWithin : ℕ → TargetResource → TargetCollisionFinder → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hETCR : Game.SuccWithin
      (fun E n => ProbComp.eval (enhancedTargetCollisionGame keyLen H valid E n))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) A.toEnhancedFinder) :
    Game.SuccWithin (fun A n => ProbComp.eval (targetCollisionGame keyLen H valid A n))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  intro n r A hw
  dsimp only
  rw [← eval_enhancedTargetCollisionGame_toEnhancedFinder]
  exact hETCR n (mapRes n r) A.toEnhancedFinder (hwithin n r A hw)

/-- **Conditional concrete transfer step (not the cited self-contained concrete security statement
of [BonehShoup2023], Exercise 8.27(d); `#4088`, `#5285`)**: transfers a `Game.SuccWithin` bound on
`targetCollisionGame` for `H` to `enhancedTargetCollisionGame` for `appendKeyHash H` with loss `1`
and error `0`, assuming the caller-supplied resource map `mapRes` and admissibility premise
`hwithin` for `E.toTargetFinder`. Computational callers must use `Within` predicates that bound
encoded machine descriptions rather than unbounded-control step predicates or asymptotic `IsPPT`. -/
theorem succWithin_enhancedTargetCollisionGame_appendKeyHash_of_reduction
    {SourceResource TargetResource : Type*}
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool}
    {SourceWithin : ℕ → SourceResource → TargetCollisionFinder → Prop}
    {TargetWithin : ℕ → TargetResource → EnhancedTargetCollisionFinder → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hTCR : Game.SuccWithin
      (fun T n => ProbComp.eval (targetCollisionGame keyLen H valid T n)) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r E, TargetWithin n r E →
      SourceWithin n (mapRes n r) E.toTargetFinder) :
    Game.SuccWithin
      (fun E n => ProbComp.eval (enhancedTargetCollisionGame keyLen (appendKeyHash H) valid E n))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  intro n r E hw
  exact (succProbability_enhancedTargetCollisionGame_appendKeyHash_le keyLen H valid E n).trans
    (hTCR n (mapRes n r) E.toTargetFinder (hwithin n r E hw))

/-! ### Exercise 8.27(d) sharpness: omitting the leading key bit (`appendTailKeyHash`) -/

/-- Partial key-append construction `H n k msg ++ k.tail` that omits only the leading bit of `k`,
sharpening [BonehShoup2023], Exercise 8.27(d)'s full `appendKeyHash` (`H n k msg ++ k`). -/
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
  choose := (ComputableInPolyTime.const (m₀, [])).isPPTOn
  find := ((computableInPolyTime_flipHeadBit.comp
      ((ComputableInPolyTime.snd encBits encBits).comp
        (ComputableInPolyTime.snd encUnary (encProd encBits encBits)))).prod
    (ComputableInPolyTime.const m₀)).isPPTOn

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
    · apply PMF.bind_congr_on_support
      intro k hk
      have hk_len : k.length = keyLen n := BitString.length_of_mem_support_uniformList hk
      have hk_ne : k ≠ [] := List.ne_nil_of_length_pos (by omega)
      congr 1
      rw [isEnhancedTargetCollision_eq_true_iff]
      exact ⟨hm₀, hm₀, (length_flipHeadBit_of_ne_nil hk_ne).trans hk_len,
        fun hpair => flipHeadBit_ne_self k (Prod.mk.inj hpair).1, heq k hk_len⟩
    · rw [PMF.bind_const]
  simp only [Game.succProbability, heval, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- **Exact `0`-error plain TCR for `appendTailKeyHash (fun n _ m => f n m)`**: fixing `k` fixes
`k.tail`, so `m ↦ f n m ++ k.tail` inherits injectivity on `valid n` (covering unrestricted
`List Bool` via `f := fun _ m => m`). -/
theorem succWithin_targetCollisionGame_appendTailKeyHash
    {Resource : Type*} (Within : ℕ → Resource → TargetCollisionFinder → Prop)
    (keyLen : ℕ → ℕ) (f : ℕ → List Bool → List Bool) (valid : ℕ → List Bool → Bool)
    (hinj : ∀ n m₀ m₁, valid n m₀ = true → valid n m₁ = true → f n m₀ = f n m₁ → m₀ = m₁) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame keyLen (appendTailKeyHash (fun n _ m => f n m)) valid A n))
      Within (fun _ _ => 0) := by
  intro n _ A _
  have heval :
      ProbComp.eval
          (targetCollisionGame keyLen (appendTailKeyHash (fun n _ m => f n m)) valid A n) =
        PMF.pure false := by
    simp only [targetCollisionGame, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList]
    trans (ProbComp.eval (A.choose n)).bind fun _ => PMF.pure false
    · apply PMF.bind_congr_on_support
      intro choice _
      trans (BitString.uniformList (keyLen n)).bind fun _ => PMF.pure false
      · apply PMF.bind_congr_on_support
        intro k _
        trans (ProbComp.eval (A.find n choice.2 k)).bind fun _ => PMF.pure false
        · apply PMF.bind_congr_on_support
          intro m₁ _
          congr 1
          exact Bool.eq_false_iff.mpr fun hcol => by
            obtain ⟨hm₀, hm₁, hne, heq⟩ := isCollision_eq_true_iff.mp hcol
            exact hne (hinj n choice.1 m₁ hm₀ hm₁ (List.append_cancel_right heq))
        · rw [PMF.bind_const]
      · rw [PMF.bind_const]
    · rw [PMF.bind_const]
  simp only [Game.succProbability, heval, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
    ENNReal.toNNReal_zero, le_rfl]

/-- **Omitting even 1 bit of `++ k` (`appendTailKeyHash`) breaks eTCR with probability `1`**: since
`(flipHeadBit k).tail = k.tail` for `k ≠ []`, `keyFlipEnhancedAdversary m₀` wins with probability
`1` whenever `1 ≤ keyLen n` and `valid n m₀ = true`. Combine with `Game.SuccWithin.not_of_lt` to
refute any admitting `(Within, ε)` with `ε n r < 1`. -/
theorem succProbability_enhancedTargetCollisionGame_appendTailKeyHash_eq_one
    {keyLen : ℕ → ℕ} {f : ℕ → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {n : ℕ} {m₀ : List Bool} (hkey : 1 ≤ keyLen n) (hm₀ : valid n m₀ = true) :
    Game.succProbability
      (ProbComp.eval
        (enhancedTargetCollisionGame keyLen (appendTailKeyHash (fun n _ m => f n m)) valid
          (keyFlipEnhancedAdversary m₀) n)) = 1 :=
  succProbability_enhancedTargetCollisionGame_keyFlip_eq_one_of_eq hkey hm₀ fun k hk => by
    cases k with
    | nil =>
      simp only [List.length_nil] at hk
      omega
    | cons _ _ => rfl

/-! ### Domain-extended tree UOWHF (`uowhfTreeHash`): concrete transfer and capacity boundary -/

/-- Concrete output-length predicate for `TargetCollisionFinder` at security parameter `n`:
every supported stage-1 target `choice.1` has length at most `bound.1`, and every supported stage-2
response `m₁` against `keyLen n`-bit keys has length at most `bound.2`. -/
@[expose]
def TargetCollisionFinder.WithinMsgLen (keyLen : ℕ → ℕ)
    (n : ℕ) (bound : ℕ × ℕ) (adversary : TargetCollisionFinder) : Prop :=
  (∀ choice ∈ (ProbComp.eval (adversary.choose n)).support, choice.1.length ≤ bound.1) ∧
  (∀ choice ∈ (ProbComp.eval (adversary.choose n)).support,
    ∀ K ∈ (BitString.uniformList (keyLen n)).support,
    ∀ m₁ ∈ (ProbComp.eval (adversary.find n choice.2 K)).support,
    m₁.length ≤ bound.2)

/-- **Conditional concrete transfer step (not a self-contained concrete domain-extension reduction;
`#4088`, `#5285`)**: at security parameters `n ≥ 1` where `n ≤ blockLen n`, `1 ≤ maxBlocks n`, and
`maxBlocks n < 2 ^ n`, transfers a `Game.SuccWithin` bound `(CompWithin, ε)` on the compression
function `h` to `uowhfTreeHash h keyLen blockLen` with multiplicative loss
`dyadicSize ((n + 1) * maxBlocks n)`, assuming `hTarget` keeps message lengths strictly within the
`< 2 ^ n` tree capacity and embeds `uowhfTreeAdversary` into `CompWithin`. Computational callers
must use `Within` predicates that bound encoded machine descriptions rather than unbounded-control
step predicates or asymptotic `IsPPT`. -/
theorem succWithin_targetCollisionGame_uowhfTreeHash_of_reduction
    {CompResource TargetResource : Type*}
    {h : ℕ → List Bool → List Bool → List Bool}
    {keyLen blockLen maxBlocks : ℕ → ℕ}
    (hlen_h : ∀ n k x, k.length = keyLen n → x.length = 2 * blockLen n →
      (h n k x).length = blockLen n)
    (hge1 : ∀ n, 1 ≤ n → n ≤ blockLen n ∧ 1 ≤ maxBlocks n ∧ maxBlocks n < 2 ^ n)
    {CompWithin : ℕ → CompResource → TargetCollisionFinder → Prop}
    {TargetWithin : ℕ → TargetResource → TargetCollisionFinder → Prop}
    {ε : ℕ → CompResource → ℝ≥0}
    (hComp : Game.SuccWithin
      (fun C n => ProbComp.eval
        (targetCollisionGame keyLen h (fun m x => x.length == 2 * blockLen m) C n))
      CompWithin ε)
    (mapRes : ℕ → TargetResource → CompResource)
    (hTarget : ∀ n r A, TargetWithin n r A →
      1 ≤ n ∧
      A.WithinMsgLen (fun m => (m + 1) * keyLen m) n (maxBlocks n, 2 ^ n - 1) ∧
      CompWithin n (mapRes n r) (uowhfTreeAdversary h keyLen blockLen maxBlocks A)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame (fun m => (m + 1) * keyLen m)
          (uowhfTreeHash h keyLen blockLen) (fun _ _ => true) A n))
      TargetWithin
      (fun n r => (dyadicSize ((n + 1) * maxBlocks n) : ℝ≥0) * ε n (mapRes n r)) := by
  intro n r A hw
  obtain ⟨hn, ⟨hm₀, hm₁⟩, hcomp⟩ := hTarget n r A hw
  obtain ⟨hM_ge, hB, hmax_lt⟩ := hge1 n hn
  have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  refine (succProbability_targetCollisionGame_uowhfTreeHash_le A n hn hM_ge hB (hlen_h n)
    (fun choice hc => ⟨hm₀ choice hc, (hm₀ choice hc).trans_lt hmax_lt⟩)
    (fun choice hc K hK m₁ hm => (hm₁ choice hc K hK m₁ hm).trans_lt (by omega))).trans ?_
  exact mul_le_mul_of_nonneg_left
    (hComp n (mapRes n r) (uowhfTreeAdversary h keyLen blockLen maxBlocks A) hcomp) zero_le

private theorem uowhfTreeStep_take_eq (h : ℕ → List Bool → List Bool → List Bool)
    (n κ M r : ℕ) (key : List Bool) {l₁ l₂ : List (List Bool)}
    (hlen : l₁.length = l₂.length) (hpow : 2 ^ (r + 1) ≤ l₁.length)
    (htake : l₁.take (2 ^ (r + 1)) = l₂.take (2 ^ (r + 1))) :
    (uowhfTreeStep h n κ M key l₁).take (2 ^ r) =
      (uowhfTreeStep h n κ M key l₂).take (2 ^ r) := by
  have hgt1 : ¬ l₁.length ≤ 1 := by
    have h2 : 2 ≤ 2 ^ (r + 1) := by
      rw [Nat.pow_succ]
      exact Nat.le_mul_of_pos_left 2 Nat.one_le_two_pow
    omega
  have hgt2 : ¬ l₂.length ≤ 1 := hlen ▸ hgt1
  simp only [uowhfTreeStep, hgt1, ↓reduceIte, ← hlen]
  refine List.ext_getElem (by simp) fun j hj₁ _ => ?_
  have hj_lt : j < 2 ^ r := by
    simp only [List.length_take, List.length_map, List.length_range] at hj₁
    omega
  have hpair : uowhfPairInput M l₁ j = uowhfPairInput M l₂ j := by
    have h2j : 2 * j + 1 < 2 ^ (r + 1) := by
      rw [Nat.pow_succ]
      omega
    have hget (idx : ℕ) (hidx : idx < 2 ^ (r + 1)) : l₁.getD idx [] = l₂.getD idx [] := by
      have hidx_eq : l₁[idx]? = l₂[idx]? := by
        have h1 := congrArg (fun l => l[idx]?) htake
        simpa only [List.getElem?_take, hidx, ↓reduceIte] using h1
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hidx_eq]
    simp only [uowhfPairInput, hget (2 * j) (by omega), hget (2 * j + 1) h2j]
  simp only [List.getElem_take, List.getElem_map, List.getElem_range, hpair]

private theorem uowhfTreeLevels_headD_eq_of_take_two_pow
    (h : ℕ → List Bool → List Bool → List Bool) (n κ M : ℕ) (keys : List (List Bool))
    {l₁ l₂ : List (List Bool)} (hlen : l₁.length = l₂.length) (hpow : 2 ^ keys.length ≤ l₁.length)
    (htake : l₁.take (2 ^ keys.length) = l₂.take (2 ^ keys.length)) :
    (uowhfTreeLevels h n κ M keys l₁).headD [] =
      (uowhfTreeLevels h n κ M keys l₂).headD [] := by
  induction keys generalizing l₁ l₂ with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero] at htake
    have h0 : l₁[0]? = l₂[0]? := by
      have h1 := congrArg (fun l => l[0]?) htake
      simpa only [List.getElem?_take, Nat.zero_lt_one, ↓reduceIte] using h1
    simp only [uowhfTreeLevels_nil, List.headD_eq_head?_getD, List.head?_eq_getElem?, h0]
  | cons key ks ih =>
    have htake' := uowhfTreeStep_take_eq h n κ M ks.length key hlen
      (by simpa only [List.length_cons] using hpow)
      (by simpa only [List.length_cons] using htake)
    have hlen' : (uowhfTreeStep h n κ M key l₁).length =
        (uowhfTreeStep h n κ M key l₂).length := by
      rw [length_uowhfTreeStep, length_uowhfTreeStep, hlen]
    have hpow' : 2 ^ ks.length ≤ (uowhfTreeStep h n κ M key l₁).length := by
      rw [length_uowhfTreeStep]
      simp only [List.length_cons, Nat.pow_succ] at hpow
      split_ifs with hle1
      · exfalso
        have : 1 ≤ 2 ^ ks.length := Nat.one_le_two_pow
        omega
      · omega
    exact ih hlen' hpow' htake'

/-- **Exact tree-capacity overflow collision (`> 2 ^ n` bits)**: for every compression function
`h`, key schedule `keyLen`, block schedule `blockLen`, security parameter `n : ℕ`, and key `K`,
`List.replicate (2 ^ n + 1) false` and `List.replicate (2 ^ n) false ++ [true]` have equal length
`2 ^ n + 1` and agree on the first `2 ^ n` leaf blocks, so `uowhfTreeHash` maps both to the exact
same digest (`top.headD []` discards the extra root). -/
theorem uowhfTreeHash_overflow_eq (h : ℕ → List Bool → List Bool → List Bool)
    (keyLen blockLen : ℕ → ℕ) (n : ℕ) (K : List Bool) :
    uowhfTreeHash h keyLen blockLen n K (List.replicate (2 ^ n + 1) false) =
      uowhfTreeHash h keyLen blockLen n K (List.replicate (2 ^ n) false ++ [true]) := by
  let m₀ := List.replicate (2 ^ n + 1) false
  let m₁ := List.replicate (2 ^ n) false ++ [true]
  let M := blockLen n
  let κ := keyLen n
  have hm_len : m₀.length = m₁.length := by simp [m₀, m₁]
  have hm₀_len : m₀.length = 2 ^ n + 1 := by simp [m₀]
  have hm₁_len : m₁.length = 2 ^ n + 1 := by simp [m₁]
  have hleaves_len : (uowhfLeaves M m₀).length = (uowhfLeaves M m₁).length := by
    simp only [length_uowhfLeaves, hm_len]
  have hleaves_take :
      (uowhfLeaves M m₀).take (2 ^ (BitString.listRows n κ K).length) =
        (uowhfLeaves M m₁).take (2 ^ (BitString.listRows n κ K).length) := by
    rw [BitString.length_listRows]
    refine List.ext_getElem ?_ fun idx h₀ _ => ?_
    · simp only [List.length_take, length_uowhfLeaves, hm_len]
    · have hidx_lt : idx < 2 ^ n := by
        simp only [List.length_take, length_uowhfLeaves, hm₀_len] at h₀
        omega
      have hm₀_ne : m₀.isEmpty = false := by simp [m₀]
      have hm₁_ne : m₁.isEmpty = false := by simp [m₁]
      have hb₀ : m₀.getD idx false = false := by
        simp [m₀, List.getD_eq_getElem?_getD, hidx_lt.trans (Nat.lt_succ_self _)]
      have hb₁ : m₁.getD idx false = false := by
        simp only [m₁, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp [hidx_lt]), List.getElem?_replicate]
        simp [hidx_lt]
      simp only [List.getElem_take, uowhfLeaves, hm₀_ne, hm₁_ne, ↓reduceIte,
        Bool.false_eq_true, List.getElem_map, List.getElem_range, hb₀, hb₁]
  have hpow : 2 ^ (BitString.listRows n κ K).length ≤ (uowhfLeaves M m₀).length := by
    rw [BitString.length_listRows, length_uowhfLeaves, hm₀_len]
    omega
  have hhead := uowhfTreeLevels_headD_eq_of_take_two_pow h n κ M (BitString.listRows n κ K)
    hleaves_len hpow hleaves_take
  change padOrTake M (h n (BitString.listRow κ n K)
      (padOrTake M ((uowhfTreeLevels h n κ M (BitString.listRows n κ K)
        (uowhfLeaves M m₀)).headD []) ++ BitString.lowBits M m₀.length)) =
    padOrTake M (h n (BitString.listRow κ n K)
      (padOrTake M ((uowhfTreeLevels h n κ M (BitString.listRows n κ K)
        (uowhfLeaves M m₁)).headD []) ++ BitString.lowBits M m₁.length))
  rw [hhead, hm_len]

/-- Explicit two-stage overflow finder outputting `0^{2^n + 1}` and `0^{2^n} ++ [true]` at
parameter `n`, exercising the `> 2 ^ n` tree-capacity boundary of `uowhfTreeHash` for arbitrary
compression functions `h`. -/
def treeOverflowFinder : TargetCollisionFinder where
  choose n := pure (List.replicate (2 ^ n + 1) false, [])
  find n _ _ := pure (List.replicate (2 ^ n) false ++ [true])

private theorem succProbability_uniformList_bind_eq_one {n : ℕ} (f : List Bool → PMF Bool)
    (hf : ∀ k ∈ (BitString.uniformList n).support, f k = PMF.pure true) :
    Game.succProbability ((BitString.uniformList n).bind f) = 1 := by
  have heq : (BitString.uniformList n).bind f = PMF.pure true :=
    (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) hf).trans (PMF.bind_const _ _)
  simp [Game.succProbability, heq]

/-- `treeOverflowFinder` wins `targetCollisionGame` against `uowhfTreeHash` with probability `1`
at every security parameter `n : ℕ` and for every compression function `h`, showing that bounding
message lengths below `2 ^ n` in `succWithin_targetCollisionGame_uowhfTreeHash_of_reduction` is
sharp. Combine with `Game.SuccWithin.not_of_lt` to refute any admitting `(Within, ε)` with
`ε n r < 1`. -/
theorem succProbability_targetCollisionGame_uowhfTreeHash_overflow_eq_one
    (h : ℕ → List Bool → List Bool → List Bool) (keyLen blockLen : ℕ → ℕ) (n : ℕ) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (fun m => (m + 1) * keyLen m)
          (uowhfTreeHash h keyLen blockLen) (fun _ _ => true) treeOverflowFinder n)) = 1 := by
  have hne : List.replicate (2 ^ n + 1) false ≠ List.replicate (2 ^ n) false ++ [true] := by
    intro heq
    have hget := congrArg (fun l => l.getD (2 ^ n) true) heq
    rw [List.getD_eq_getElem?_getD] at hget
    simp only [List.getElem?_replicate, Nat.lt_succ_self, ↓reduceIte, Option.getD_some] at hget
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
      List.length_replicate, Nat.sub_self] at hget
    exact Bool.false_ne_true hget
  simp only [targetCollisionGame, treeOverflowFinder, ProbComp.eval_bind, ProbComp.eval_pure,
    pure_bind, BitString.eval_sampleList]
  refine succProbability_uniformList_bind_eq_one _ fun K _ => congrArg PMF.pure ?_
  rw [isCollision_eq_true_iff]
  exact ⟨rfl, rfl, hne, uowhfTreeHash_overflow_eq h keyLen blockLen n K⟩

/-- Constant-length uniform strict-PPT overflow finder targeting an arbitrary fixed parameter `n₀`
(`2 ^ n₀ + 1` bits): outputs `0^{2^n₀ + 1}` and `0^{2^n₀} ++ [true]`, demonstrating that at every
fixed `n₀` even a uniform strict-PPT adversary breaks `uowhfTreeHash` with probability `1` beyond
the `2 ^ n₀`-bit capacity. -/
def fixedTreeOverflowFinder (n₀ : ℕ) : TargetCollisionFinder where
  choose _ := pure (List.replicate (2 ^ n₀ + 1) false, [])
  find _ _ _ := pure (List.replicate (2 ^ n₀) false ++ [true])

/-- For every fixed `n₀ : ℕ`, `fixedTreeOverflowFinder n₀` is uniformly strict PPT in both
stages. -/
theorem isPPT_fixedTreeOverflowFinder (n₀ : ℕ) : (fixedTreeOverflowFinder n₀).IsPPT where
  choose := by
    dsimp only [fixedTreeOverflowFinder]
    exact (ComputableInPolyTime.const _).isPPTOn
  find := by
    dsimp only [fixedTreeOverflowFinder]
    exact (ComputableInPolyTime.const _).isPPTOn

/-- `fixedTreeOverflowFinder n₀` wins `targetCollisionGame` against `uowhfTreeHash` with
probability `1` at `n = n₀` for every compression function `h`. Combine with
`Game.SuccWithin.not_of_lt` to refute any admitting `(Within, ε)` with `ε n₀ r < 1`. -/
theorem succProbability_targetCollisionGame_uowhfTreeHash_fixedOverflow_eq_one
    (h : ℕ → List Bool → List Bool → List Bool) (keyLen blockLen : ℕ → ℕ) (n₀ : ℕ) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (fun m => (m + 1) * keyLen m)
          (uowhfTreeHash h keyLen blockLen) (fun _ _ => true)
          (fixedTreeOverflowFinder n₀) n₀)) = 1 :=
  succProbability_targetCollisionGame_uowhfTreeHash_overflow_eq_one h keyLen blockLen n₀

/-! ### Unconditional concrete CR vs. TCR separation (`targetedPairHash`) -/

/-- Separating keyed hash mapping `(k, m)` on `k.length`-bit inputs to `k` when `m = flipHeadBit k`
and to `m` otherwise (`BitString.listRow k.length 0 m`). Every key `k` has a colliding pair
`{k, flipHeadBit k}` (`collisionGame` is broken with probability `1` for `1 ≤ n`), whereas a
two-stage `TargetCollisionFinder` committing `m₀` before seeing `k` hits `{k, flipHeadBit k}` with
probability at most `2 / 2 ^ n` (and `0` at `n = 0`). -/
@[expose]
def targetedPairHash (k m : List Bool) : List Bool :=
  let mn := BitString.listRow k.length 0 m
  if mn == flipHeadBit k then k else mn

@[simp]
theorem length_targetedPairHash (k m : List Bool) :
    (targetedPairHash k m).length = k.length := by
  unfold targetedPairHash
  dsimp only
  split_ifs
  · rfl
  · exact BitString.length_listRow k.length 0 m

/-- Every key `k` collides on `(k, flipHeadBit k)` under `targetedPairHash` (including `k = []`,
where both inputs truncate to `[]`). -/
theorem targetedPairHash_self_eq_flipHeadBit (k : List Bool) :
    targetedPairHash k k = targetedPairHash k (flipHeadBit k) := by
  cases k with
  | nil => simp [targetedPairHash, flipHeadBit, BitString.listRow_zero]
  | cons b bs =>
    have hk_ne : b :: bs ≠ [] := List.cons_ne_nil b bs
    have hrow_k : BitString.listRow (b :: bs).length 0 (b :: bs) = b :: bs := by
      rw [BitString.listRow_zero, BitString.ofFn_ofList rfl]
    have hrow_flip :
        BitString.listRow (b :: bs).length 0 (flipHeadBit (b :: bs)) = flipHeadBit (b :: bs) := by
      rw [BitString.listRow_zero, BitString.ofFn_ofList (length_flipHeadBit_of_ne_nil hk_ne)]
    have hne : b :: bs ≠ flipHeadBit (b :: bs) := (flipHeadBit_ne_self (b :: bs)).symm
    simp only [targetedPairHash, hrow_k, hrow_flip, beq_false_of_ne hne, Bool.false_eq_true,
      ↓reduceIte, beq_self_eq_true]

private theorem targetedPairHash_collision_mem {n : ℕ}
    {k m₀ m₁ : List Bool} (hk : k.length = n) (hm₀ : m₀.length = n) (hm₁ : m₁.length = n)
    (hne : m₀ ≠ m₁) (hcol : targetedPairHash k m₀ = targetedPairHash k m₁) :
    k = m₀ ∨ k = flipHeadBit m₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd ((List.eq_nil_of_length_eq_zero hm₀).trans
      (List.eq_nil_of_length_eq_zero hm₁).symm) hne
  have hk_ne : k ≠ [] := List.ne_nil_of_length_pos (hk.symm ▸ hn)
  have hrow₀ : BitString.listRow k.length 0 m₀ = m₀ := by
    rw [BitString.listRow_zero, BitString.ofFn_ofList (hm₀.trans hk.symm)]
  have hrow₁ : BitString.listRow k.length 0 m₁ = m₁ := by
    rw [BitString.listRow_zero, BitString.ofFn_ofList (hm₁.trans hk.symm)]
  simp only [targetedPairHash, hrow₀, hrow₁] at hcol
  split_ifs at hcol with h₀ h₁
  · exact absurd ((beq_iff_eq.mp h₀).trans (beq_iff_eq.mp h₁).symm) hne
  · right
    have heq : m₀ = flipHeadBit k := beq_iff_eq.mp h₀
    rw [heq, flipHeadBit_involutive hk_ne]
  · exact Or.inl hcol.symm
  · exact absurd hcol hne

private theorem targetedPairHash_hit_prob_le {n : ℕ} (m₀ : List Bool) :
    ((BitString.uniformList n).bind fun k =>
        PMF.pure (decide (k = m₀ ∨ k = flipHeadBit m₀))) true ≤
      (2 : ℝ≥0∞) / (2 ^ n : ℝ≥0∞) := by
  let S : Finset (List Bool) := {m₀, flipHeadBit m₀}
  have hsum :
      ((BitString.uniformList n).bind fun k =>
          PMF.pure (decide (k = m₀ ∨ k = flipHeadBit m₀))) true =
        ∑ k ∈ S, BitString.uniformList n k *
          (PMF.pure (decide (k = m₀ ∨ k = flipHeadBit m₀))) true := by
    rw [PMF.bind_apply]
    refine tsum_eq_sum fun k hkS => ?_
    have hfalse : decide (k = m₀ ∨ k = flipHeadBit m₀) = false := by simpa [S] using hkS
    simp [hfalse]
  rw [hsum]
  have hle_sum :
      ∑ k ∈ S, BitString.uniformList n k *
          (PMF.pure (decide (k = m₀ ∨ k = flipHeadBit m₀))) true ≤
        ∑ k ∈ S, (1 : ℝ≥0∞) / 2 ^ n :=
    Finset.sum_le_sum fun k _ =>
      (mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)).trans
        (BitString.uniformList_apply_le n k)
  refine hle_sum.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.card : ℝ≥0∞) ≤ 2 := by
    exact_mod_cast (Finset.card_le_two : ({m₀, flipHeadBit m₀} : Finset (List Bool)).card ≤ 2)
  calc (S.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n)
      ≤ 2 * ((1 : ℝ≥0∞) / 2 ^ n) := mul_le_mul_of_nonneg_right hcard zero_le
    _ = (2 : ℝ≥0∞) / 2 ^ n := by rw [← mul_div_assoc, mul_one]

private theorem eval_targetCollisionGame_eq_pure_false {H : ℕ → List Bool → List Bool → List Bool}
    (adversary : TargetCollisionFinder) (n : ℕ)
    (hno : ∀ k m₀ m₁, isCollision (H n) (fun m x => x.length == m) n k m₀ m₁ = false) :
    ProbComp.eval (targetCollisionGame id H (fun m x => x.length == m) adversary n) =
      PMF.pure false := by
  simp only [targetCollisionGame, id_eq, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, hno, PMF.bind_const]

/-- **Unconditional concrete TCR security of `targetedPairHash`**: for every
`TargetCollisionFinder` (with no computational restriction) and every `n : ℕ`, the target collision
probability on `n`-bit inputs is at most `2 / 2 ^ n` (see
`succWithin_targetCollisionGame_targetedPairHash` for exact `0` at `n = 0`). -/
theorem succProbability_targetCollisionGame_targetedPairHash_le
    (adversary : TargetCollisionFinder) (n : ℕ) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame id (fun _ => targetedPairHash) (fun m x => x.length == m)
          adversary n)) ≤
      (2 : ℝ≥0) / (2 ^ n : ℝ≥0) := by
  let hit (m₀ k : List Bool) : Bool := decide (k = m₀ ∨ k = flipHeadBit m₀)
  have hgame :
      (ProbComp.eval
        (targetCollisionGame id (fun _ => targetedPairHash) (fun m x => x.length == m)
          adversary n)) true ≤
        ((ProbComp.eval (adversary.choose n)).bind fun choice =>
          (BitString.uniformList n).bind fun k => PMF.pure (hit choice.1 k)) true := by
    simp only [targetCollisionGame, id_eq, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList]
    refine PMF.bind_apply_mono_on_support _ _ fun choice _ => ?_
    refine PMF.bind_apply_mono_on_support _ _ fun k hk => ?_
    have hk_len : k.length = n := BitString.length_of_mem_support_uniformList hk
    calc ((ProbComp.eval (adversary.find n choice.2 k)).bind fun m₁ =>
            PMF.pure (isCollision targetedPairHash (fun m x => x.length == m) n k choice.1 m₁))
            true
        ≤ ((ProbComp.eval (adversary.find n choice.2 k)).bind fun _ =>
            PMF.pure (hit choice.1 k)) true := by
          refine PMF.bind_apply_mono_on_support _ _ fun m₁ _ => ?_
          cases hcol : isCollision targetedPairHash (fun m x => x.length == m) n k choice.1 m₁
          · simp
          · obtain ⟨hm₀, hm₁, hne, heq⟩ := isCollision_eq_true_iff.mp hcol
            have hhit : hit choice.1 k = true := by
              rw [decide_eq_true_iff]
              exact targetedPairHash_collision_mem hk_len (beq_iff_eq.mp hm₀)
                (beq_iff_eq.mp hm₁) hne heq
            simp [hhit]
      _ = (PMF.pure (hit choice.1 k)) true := by rw [PMF.bind_const]
  have hbind :
      ((ProbComp.eval (adversary.choose n)).bind fun choice =>
        (BitString.uniformList n).bind fun k => PMF.pure (hit choice.1 k)) true ≤
        (2 : ℝ≥0∞) / (2 ^ n : ℝ≥0∞) := by
    rw [PMF.bind_apply]
    calc ∑' choice, (ProbComp.eval (adversary.choose n)) choice *
            ((BitString.uniformList n).bind fun k => PMF.pure (hit choice.1 k)) true
        ≤ ∑' choice : List Bool × List Bool,
            (ProbComp.eval (adversary.choose n)) choice * ((2 : ℝ≥0∞) / (2 ^ n : ℝ≥0∞)) :=
          tsum_le_tsum fun choice : List Bool × List Bool =>
            mul_le_mul_of_nonneg_left (targetedPairHash_hit_prob_le choice.1) zero_le
      _ = (2 : ℝ≥0∞) / (2 ^ n : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hle_enn :
      (ProbComp.eval
        (targetCollisionGame id (fun _ => targetedPairHash) (fun m x => x.length == m)
          adversary n)) true ≤ (((2 : ℝ≥0) / (2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    refine (hgame.trans hbind).trans ?_
    rw [ENNReal.coe_div (pow_ne_zero n (by norm_num))]
    simp
  unfold Game.succProbability
  exact (ENNReal.toNNReal_mono (by finiteness) hle_enn).trans_eq (ENNReal.toNNReal_coe _)

/-- **Unconditional concrete `Game.SuccWithin` TCR security for `targetedPairHash`**: holds against
every resource predicate `Within` with bound `if n = 0 then 0 else 2 / 2 ^ n` (exact `0` at `n = 0`
since `[]` is the unique `0`-bit word). -/
theorem succWithin_targetCollisionGame_targetedPairHash
    {Resource : Type*} (Within : ℕ → Resource → TargetCollisionFinder → Prop) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame id (fun _ => targetedPairHash) (fun m x => x.length == m) A n))
      Within (fun n _ => if n = 0 then 0 else (2 : ℝ≥0) / (2 ^ n : ℝ≥0)) := by
  intro n _ A _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero := eval_targetCollisionGame_eq_pure_false (H := fun _ => targetedPairHash) A 0
      fun k m₀ m₁ => Bool.eq_false_iff.mpr fun hcol => by
        obtain ⟨hm₀, hm₁, hne, _⟩ := isCollision_eq_true_iff.mp hcol
        exact hne ((List.eq_nil_of_length_eq_zero (beq_iff_eq.mp hm₀)).trans
          (List.eq_nil_of_length_eq_zero (beq_iff_eq.mp hm₁)).symm)
    simp [Game.succProbability, hzero]
  · simp only [hn.ne', ↓reduceIte]
    exact succProbability_targetCollisionGame_targetedPairHash_le A n

/-- Explicit uniform strict-PPT collision finder breaking `targetedPairHash` in `collisionGame`:
on key `k`, return `(k, flipHeadBit k)`. -/
def targetedPairCollisionFinder : CollisionFinder :=
  fun _ k => pure (k, flipHeadBit k)

/-- `targetedPairCollisionFinder` is uniformly strict PPT. -/
theorem isPPT_targetedPairCollisionFinder :
    Probability.IsPPT (encProd encBits encBits) targetedPairCollisionFinder := by
  ppt [targetedPairCollisionFinder]

/-- `targetedPairCollisionFinder` wins `collisionGame` against `targetedPairHash` with
probability `1` at every `n ≥ 1`. Combine with `Game.SuccWithin.not_of_lt` to refute any admitting
`(Within, ε)` with `ε n r < 1`. -/
theorem succProbability_collisionGame_targetedPairHash_eq_one {n : ℕ} (hn : 1 ≤ n) :
    Game.succProbability
      (ProbComp.eval
        (collisionGame targetedPairHash (fun m x => x.length == m)
          targetedPairCollisionFinder n)) = 1 := by
  simp only [collisionGame, targetedPairCollisionFinder, ProbComp.eval_bind, ProbComp.eval_pure,
    pure_bind, BitString.eval_sampleList]
  refine succProbability_uniformList_bind_eq_one _ fun k hk => congrArg PMF.pure ?_
  have hk_len : k.length = n := BitString.length_of_mem_support_uniformList hk
  have hk_ne : k ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [isCollision_eq_true_iff]
  exact ⟨beq_iff_eq.mpr hk_len,
    beq_iff_eq.mpr ((length_flipHeadBit_of_ne_nil hk_ne).trans hk_len),
    (flipHeadBit_ne_self k).symm, targetedPairHash_self_eq_flipHeadBit k⟩

/-! ### Unconditional concrete TCR vs. eTCR separation (`xorTargetHash id`) -/

/-- **Unconditional exact zero-error TCR security of `xorTargetHash id`**: for every
`TargetCollisionFinder` and every `n : ℕ`, `targetCollisionGame` against `xorTargetHash id` on
`n`-bit words has success probability `0` because `m ↦ k ⊕ m` is injective on `n`-bit words for
every fixed key `k`. -/
theorem succProbability_targetCollisionGame_xorTargetHash_id_eq_zero
    (adversary : TargetCollisionFinder) (n : ℕ) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame id (xorTargetHash id)
          (fun m x => x.length == m) adversary n)) = 0 := by
  have heval := eval_targetCollisionGame_eq_pure_false (H := xorTargetHash id) adversary n
    fun k m₀ m₁ => Bool.eq_false_iff.mpr fun hcol => by
      obtain ⟨hm₀, hm₁, hne, heq⟩ := isCollision_eq_true_iff.mp hcol
      simp only [xorTargetHash_apply, id_eq] at heq
      rw [BitString.listXor_pair_comm n k m₀, BitString.listXor_pair_comm n k m₁] at heq
      exact hne ((BitString.listXor_pair_left_inj (beq_iff_eq.mp hm₀)
        (beq_iff_eq.mp hm₁) k).mp heq)
  simp [Game.succProbability, heval]

/-- **Unconditional `Game.SuccWithin` zero-error TCR security for `xorTargetHash id`** against every
resource predicate `Within`. -/
theorem succWithin_targetCollisionGame_xorTargetHash_id
    {Resource : Type*} (Within : ℕ → Resource → TargetCollisionFinder → Prop) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame id (xorTargetHash id) (fun m x => x.length == m) A n))
      Within (fun _ _ => 0) := by
  intro n _ A _
  rw [succProbability_targetCollisionGame_xorTargetHash_id_eq_zero]

/-- Explicit two-stage strict-PPT adversary refuting eTCR for `xorTargetHash id`: Stage 1 commits to
`0^n`, and Stage 2 outputs `(flipHeadBit k, flipHeadBit (0^n))`. -/
def flipPairEnhancedAdversary : EnhancedTargetCollisionFinder where
  choose n := pure (List.replicate n false, [])
  find n _ k := pure (flipHeadBit k, flipHeadBit (List.replicate n false))

/-- `flipPairEnhancedAdversary` is uniformly strict PPT in both stages. -/
theorem isPPT_flipPairEnhancedAdversary : flipPairEnhancedAdversary.IsPPT where
  choose := by ppt [flipPairEnhancedAdversary]
  find := by ppt [flipPairEnhancedAdversary]

private theorem listXor_flipHeadBit_both {n : ℕ} (hn : 1 ≤ n) {u v : List Bool}
    (hu : u.length = n) (hv : v.length = n) :
    BitString.listXor n [flipHeadBit u, flipHeadBit v] = BitString.listXor n [u, v] := by
  obtain ⟨bu, us, rfl⟩ := List.exists_cons_of_length_eq_add_one (show u.length = n - 1 + 1 by omega)
  obtain ⟨bv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (show v.length = n - 1 + 1 by omega)
  refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
  have hin : i < n := by simpa only [BitString.length_listXor] using hi₁
  rw [List.getElem_eq_getD, List.getElem_eq_getD]
  rw [BitString.getD_listXor_pair n _ _ i hin, BitString.getD_listXor_pair n _ _ i hin]
  cases i with
  | zero => simp [flipHeadBit]
  | succ i' =>
    simp only [flipHeadBit, List.headD_cons, List.tail_cons, List.getD_cons_succ]

/-- `flipPairEnhancedAdversary` wins `enhancedTargetCollisionGame` against `xorTargetHash id` with
probability `1` at every `n ≥ 1`. Combine with `Game.SuccWithin.not_of_lt` to refute any admitting
`(Within, ε)` with `ε n r < 1`. -/
theorem succProbability_enhancedTargetCollisionGame_xorTargetHash_id_eq_one
    {n : ℕ} (hn : 1 ≤ n) :
    Game.succProbability
      (ProbComp.eval
        (enhancedTargetCollisionGame id (xorTargetHash id) (fun m x => x.length == m)
          flipPairEnhancedAdversary n)) = 1 := by
  simp only [enhancedTargetCollisionGame, flipPairEnhancedAdversary, id_eq, ProbComp.eval_bind,
    ProbComp.eval_pure, pure_bind, BitString.eval_sampleList]
  refine succProbability_uniformList_bind_eq_one _ fun k hk => congrArg PMF.pure ?_
  have hk_len : k.length = n := BitString.length_of_mem_support_uniformList hk
  have hz_len : (List.replicate n false).length = n := List.length_replicate
  rw [isEnhancedTargetCollision_eq_true_iff]
  exact ⟨beq_iff_eq.mpr hz_len,
    beq_iff_eq.mpr ((length_flipHeadBit_of_ne_nil (List.ne_nil_of_length_pos (by omega))).trans
      hz_len),
    (length_flipHeadBit_of_ne_nil (List.ne_nil_of_length_pos (by omega))).trans hk_len,
    fun heq => flipHeadBit_ne_self k (Prod.mk.inj heq).1, listXor_flipHeadBit_both hn hk_len hz_len⟩

end Cslib.Crypto
