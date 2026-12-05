/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.EnhancedTargetCollisionResistant
public import CslibFrontier.Crypto.Computational.FlipHeadBit
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Card

/-!
# Concrete security of target collision resistance, enhanced TCR, and tree UOWHF

Provides resource-indexed (`Game.SuccWithin`) security transfers and sharp counterexamples over
`CslibFrontier.Crypto.Computational.TargetCollisionResistant` and
`CslibFrontier.Crypto.Computational.EnhancedTargetCollisionResistant`:

1. **Concrete transfers (`..._of_reduction`)**:
   * `Cslib.Crypto.TargetCollisionFinder.toCollisionFinder` and
     `Cslib.Crypto.succWithin_targetCollisionGame_of_collision_of_reduction`: zero-loss transfer
     from concrete collision resistance to target collision resistance.
   * `Cslib.Crypto.succWithin_targetCollisionGame_of_enhanced_of_reduction` and
     `Cslib.Crypto.succWithin_enhancedTargetCollisionGame_appendKeyHash_of_reduction`: zero-loss
     equivalence between target collision resistance and enhanced target collision resistance
     ([BonehShoup2023], Exercise 8.27(d), `H'(k, m) := H(k, m) ++ k`).
   * `Cslib.Crypto.TargetCollisionFinder.WithinMsgLen` and
     `Cslib.Crypto.succWithin_targetCollisionGame_uowhfTreeHash_of_reduction`: length-bounded
     concrete transfer for `uowhfTreeHash` with explicit loss `dyadicSize ((n + 1) * maxBlocks n)`
     when messages stay strictly below the `< 2 ^ n` tree capacity.
   * These transfer helpers take an explicit reduction-admission premise mapping target adversaries
     into the source resource class `SourceWithin` rather than synthesizing concrete machine
     runtimes; asymptotic PPT certificates are proved separately in the base modules.
2. **Sharp finite-parameter boundary for `uowhfTreeHash`**:
   * `Cslib.Crypto.treeOverflowFinder` (`2 ^ n + 1` bits) and
     `Cslib.Crypto.fixedTreeOverflowFinder` (3 bits, strict PPT): collide under `uowhfTreeHash` for
     **every** compression function `h`, winning `targetCollisionGame` with probability `1`
     (`not_succWithin_targetCollisionGame_uowhfTreeHash_of_overflow`,
     `not_succWithin_targetCollisionGame_uowhfTreeHash_fixedOverflow`).
3. **Unconditional concrete separations**:
   * `Cslib.Crypto.targetedPairHash` separates collision resistance from target collision
     resistance on `n`-bit inputs: every `TargetCollisionFinder` (under arbitrary `Within`) has
     success probability at most `2 / 2 ^ n`, while `targetedPairCollisionFinder` wins
     `collisionGame` with probability `1` (`not_succWithin_collisionGame_targetedPairHash`).
   * `Cslib.Crypto.xorMaskHash` separates target collision resistance from enhanced target collision
     resistance on `n`-bit inputs: every `TargetCollisionFinder` has success probability `0`, while
     `flipPairEnhancedAdversary` wins `enhancedTargetCollisionGame` with probability `1` at `n ≥ 1`
     (`not_succWithin_enhancedTargetCollisionGame_xorMaskHash`).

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

/-! ### Concrete `Game.SuccWithin` transfers (`..._of_reduction`) -/

/-- Package a two-stage `TargetCollisionFinder` into a single-stage `CollisionFinder` by running
`choose n` before seeing `k` and then passing `(choice.2, k)` to `find`. -/
@[expose]
noncomputable def TargetCollisionFinder.toCollisionFinder
    (adversary : TargetCollisionFinder) : CollisionFinder :=
  fun n k => do
    let choice ← adversary.choose n
    let m₁ ← adversary.find n choice.2 k
    return (choice.1, m₁)

/-- `TargetCollisionFinder.toCollisionFinder` is uniformly strict PPT whenever both stages of
`adversary` are strict PPT. -/
theorem TargetCollisionFinder.IsPPT.toCollisionFinder
    {adversary : TargetCollisionFinder} (ha : adversary.IsPPT) :
    Probability.IsPPT (encProd encBits encBits) adversary.toCollisionFinder := by
  have ⟨hchoose, hfind⟩ := ha
  ppt [TargetCollisionFinder.toCollisionFinder]

/-- Running `adversary.toCollisionFinder` in `collisionGame` produces the exact same Boolean
distribution as running `adversary` in `targetCollisionGame` with `keyLen = id`. -/
theorem eval_targetCollisionGame_toCollisionFinder_eq
    (H : List Bool → List Bool → List Bool) (valid : ℕ → List Bool → Bool)
    (adversary : TargetCollisionFinder) (n : ℕ) :
    ProbComp.eval (targetCollisionGame id (fun _ k msg => H k msg) valid adversary n) =
      ProbComp.eval (collisionGame H valid adversary.toCollisionFinder n) := by
  simp only [targetCollisionGame, collisionGame, TargetCollisionFinder.toCollisionFinder, id_eq,
    ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, bind_assoc, pure_bind]
  exact PMF.bind_comm _ _ _

/-- **Concrete CR-to-TCR transfer helper**: transfers any `Game.SuccWithin` bound on
`collisionGame` to `targetCollisionGame` with loss `1` and error `0`, along any explicit
resource map embedding `A.toCollisionFinder` into `SourceWithin`. This is a resource-transfer
helper assuming `hwithin` rather than proving a concrete machine clock bound for
`toCollisionFinder`. -/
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
      SourceWithin n (mapRes n r) A.toCollisionFinder) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (targetCollisionGame id (fun _ k msg => H k msg) valid A n))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  intro n r A hw
  dsimp only
  rw [eval_targetCollisionGame_toCollisionFinder_eq]
  exact hCR n (mapRes n r) A.toCollisionFinder (hwithin n r A hw)

/-- **Concrete eTCR-to-TCR transfer helper**: transfers any `Game.SuccWithin` bound on
`enhancedTargetCollisionGame` to `targetCollisionGame` with loss `1` and error `0`, along any
explicit resource map embedding `A.toEnhancedFinder` into `SourceWithin`. -/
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

/-- **Boneh–Shoup Exercise 8.27(d) concrete TCR-to-eTCR transfer helper**: transfers any
`Game.SuccWithin` bound on `targetCollisionGame` for `H` to `enhancedTargetCollisionGame` for
`appendKeyHash H` with loss `1` and error `0`, along any explicit resource map embedding
`E.toTargetFinder` into `SourceWithin`. -/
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

/-- **Concrete domain-extension transfer helper for `uowhfTreeHash`**: at security parameters
`n ≥ 1` where `n ≤ blockLen n`, `1 ≤ maxBlocks n`, and `maxBlocks n < 2 ^ n`, any
`Game.SuccWithin` bound `(CompWithin, ε)` on the compression function `h` transfers to
`uowhfTreeHash h keyLen blockLen` with multiplicative loss `dyadicSize ((n + 1) * maxBlocks n)`
whenever `TargetWithin` keeps message lengths strictly within the `< 2 ^ n` tree capacity and
maps `uowhfTreeAdversary` into `CompWithin`. -/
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
      rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left 2 Nat.one_le_two_pow
    omega
  have hgt2 : ¬ l₂.length ≤ 1 := hlen ▸ hgt1
  simp only [uowhfTreeStep, hgt1, ↓reduceIte, ← hlen]
  refine List.ext_getElem (by simp) fun j hj₁ _ => ?_
  have hj_lt : j < 2 ^ r := by
    simp only [List.length_take, List.length_map, List.length_range] at hj₁; omega
  have hpair : uowhfPairInput M l₁ j = uowhfPairInput M l₂ j := by
    have h2j : 2 * j + 1 < 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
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

/-- **Exact tree-capacity overflow collision (`> 2 ^ n` bits)**: for EVERY compression function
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
        simp only [List.length_take, length_uowhfLeaves, hm₀_len] at h₀; omega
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
    rw [BitString.length_listRows, length_uowhfLeaves, hm₀_len]; omega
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
@[expose]
def treeOverflowFinder : TargetCollisionFinder where
  choose n := pure (List.replicate (2 ^ n + 1) false, [])
  find n _ _ := pure (List.replicate (2 ^ n) false ++ [true])

/-- `treeOverflowFinder` wins `targetCollisionGame` against `uowhfTreeHash` with probability `1`
at **every** security parameter `n : ℕ` and for **every** compression function `h`, showing that
bounding message lengths below `2 ^ n` in
`succWithin_targetCollisionGame_uowhfTreeHash_of_reduction` is sharp. -/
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
  have heval :
      ProbComp.eval
        (targetCollisionGame (fun m => (m + 1) * keyLen m)
          (uowhfTreeHash h keyLen blockLen) (fun _ _ => true) treeOverflowFinder n) =
        PMF.pure true := by
    simp only [targetCollisionGame, treeOverflowFinder, ProbComp.eval_bind, ProbComp.eval_pure,
      pure_bind, BitString.eval_sampleList]
    trans (BitString.uniformList ((n + 1) * keyLen n)).bind fun _ => PMF.pure true
    · refine PMF.bind_congr_on_support _ _ _ fun K _ => ?_
      congr 1
      rw [isCollision_eq_true_iff]
      exact ⟨rfl, rfl, hne, uowhfTreeHash_overflow_eq h keyLen blockLen n K⟩
    · exact PMF.bind_const _ _
  simp [Game.succProbability, heval]

/-- **Sharpness of `< 2 ^ n` tree capacity against any `Within`**: any `Within` predicate
admitting `treeOverflowFinder` at `(n, r)` cannot achieve `Game.SuccWithin ... Within ε` against
`uowhfTreeHash` whenever `ε n r < 1` (for **every** `h`, `keyLen`, `blockLen`). -/
theorem not_succWithin_targetCollisionGame_uowhfTreeHash_of_overflow
    {Resource : Type*} {Within : ℕ → Resource → TargetCollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (h : ℕ → List Bool → List Bool → List Bool) (keyLen blockLen : ℕ → ℕ)
    (n : ℕ) (r : Resource) (hA : Within n r treeOverflowFinder) (hε : ε n r < 1) :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          (targetCollisionGame (fun j => (j + 1) * keyLen j)
            (uowhfTreeHash h keyLen blockLen) (fun _ _ => true) A m))
        Within ε := by
  intro hsec
  have hle := hsec n r treeOverflowFinder hA
  rw [succProbability_targetCollisionGame_uowhfTreeHash_overflow_eq_one] at hle
  exact not_lt_of_ge hle hε

/-- Constant-length uniform strict PPT overflow finder targeting `n = 1` (`2 ^ 1 + 1 = 3` bits):
outputs `0^3` and `0^2 ++ [true]`, demonstrating that at fixed `n = 1` even strict PPT adversaries
break `uowhfTreeHash` with probability `1` beyond the `2 ^ 1`-bit capacity. -/
@[expose]
def fixedTreeOverflowFinder : TargetCollisionFinder where
  choose _ := pure ([false, false, false], [])
  find _ _ _ := pure [false, false, true]

/-- `fixedTreeOverflowFinder` is uniformly strict PPT in both stages. -/
theorem isPPT_fixedTreeOverflowFinder : fixedTreeOverflowFinder.IsPPT where
  choose := by
    dsimp only [fixedTreeOverflowFinder]
    ppt
  find := by
    dsimp only [fixedTreeOverflowFinder]
    ppt

/-- `fixedTreeOverflowFinder` wins `targetCollisionGame` against `uowhfTreeHash` with probability
`1` at `n = 1` for **every** compression function `h`. -/
theorem succProbability_targetCollisionGame_uowhfTreeHash_fixedOverflow_eq_one
    (h : ℕ → List Bool → List Bool → List Bool) (keyLen blockLen : ℕ → ℕ) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (fun m => (m + 1) * keyLen m)
          (uowhfTreeHash h keyLen blockLen) (fun _ _ => true) fixedTreeOverflowFinder 1)) = 1 := by
  have h0 : ([false, false, false] : List Bool) = List.replicate (2 ^ 1 + 1) false := rfl
  have h1 : ([false, false, true] : List Bool) = List.replicate (2 ^ 1) false ++ [true] := rfl
  have heval :
      ProbComp.eval
        (targetCollisionGame (fun m => (m + 1) * keyLen m)
          (uowhfTreeHash h keyLen blockLen) (fun _ _ => true) fixedTreeOverflowFinder 1) =
        PMF.pure true := by
    simp only [targetCollisionGame, fixedTreeOverflowFinder, ProbComp.eval_bind, ProbComp.eval_pure,
      pure_bind, BitString.eval_sampleList]
    trans (BitString.uniformList ((1 + 1) * keyLen 1)).bind fun _ => PMF.pure true
    · refine PMF.bind_congr_on_support _ _ _ fun K _ => ?_
      congr 1
      rw [isCollision_eq_true_iff]
      refine ⟨rfl, rfl, by decide, ?_⟩
      simpa only [h0, h1] using uowhfTreeHash_overflow_eq h keyLen blockLen 1 K
    · exact PMF.bind_const _ _
  simp [Game.succProbability, heval]

/-- **Fixed-parameter PPT sharpness of `< 2 ^ n` tree capacity**: any `Within` predicate
admitting the strict PPT adversary `fixedTreeOverflowFinder` at `(1, r)` with `ε 1 r < 1` fails
to hold against `uowhfTreeHash` for **every** `h`. -/
theorem not_succWithin_targetCollisionGame_uowhfTreeHash_fixedOverflow
    {Resource : Type*} {Within : ℕ → Resource → TargetCollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (h : ℕ → List Bool → List Bool → List Bool) (keyLen blockLen : ℕ → ℕ)
    (r : Resource) (hA : Within 1 r fixedTreeOverflowFinder) (hε : ε 1 r < 1) :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          (targetCollisionGame (fun j => (j + 1) * keyLen j)
            (uowhfTreeHash h keyLen blockLen) (fun _ _ => true) A m))
        Within ε := by
  intro hsec
  have hle := hsec 1 r fixedTreeOverflowFinder hA
  rw [succProbability_targetCollisionGame_uowhfTreeHash_fixedOverflow_eq_one] at hle
  exact not_lt_of_ge hle hε

/-! ### Unconditional concrete CR vs TCR separation (`targetedPairHash`) -/

/-- Separating keyed hash mapping `(k, m)` on `k.length`-bit inputs to `k` when `m = flipHeadBit k`
and to `m` otherwise (`BitString.listRow k.length 0 m`). Every key `k` has a single collapsing
pair `{k, flipHeadBit k}` (`collisionGame` is broken with probability `1`), whereas a two-stage
`TargetCollisionFinder` committing `m₀` before seeing `k` hits `{k, flipHeadBit k}` with
probability at most `2 / 2 ^ n`. -/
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

private theorem flipHeadBit_involutive {w : List Bool} (hne : w ≠ []) :
    flipHeadBit (flipHeadBit w) = w := by
  cases w with
  | nil => exact absurd rfl hne
  | cons b bs => simp [flipHeadBit]

private theorem length_flipHeadBit_of_ne_nil {w : List Bool} (hne : w ≠ []) :
    (flipHeadBit w).length = w.length := by
  cases w with
  | nil => exact absurd rfl hne
  | cons b bs => simp [flipHeadBit]

private theorem targetedPairHash_collision_mem {n : ℕ} (hn : 1 ≤ n)
    {k m₀ m₁ : List Bool} (hk : k.length = n) (hm₀ : m₀.length = n) (hm₁ : m₁.length = n)
    (hne : m₀ ≠ m₁) (hcol : targetedPairHash k m₀ = targetedPairHash k m₁) :
    k = m₀ ∨ k = flipHeadBit m₀ := by
  have hk_ne : k ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hrow₀ : BitString.listRow k.length 0 m₀ = m₀ := by
    rw [BitString.listRow_zero, BitString.ofFn_ofList (hm₀.trans hk.symm)]
  have hrow₁ : BitString.listRow k.length 0 m₁ = m₁ := by
    rw [BitString.listRow_zero, BitString.ofFn_ofList (hm₁.trans hk.symm)]
  simp only [targetedPairHash, hrow₀, hrow₁] at hcol
  split_ifs at hcol with h₀ h₁
  · exfalso; exact hne ((beq_iff_eq.mp h₀).trans (beq_iff_eq.mp h₁).symm)
  · right
    have heq : m₀ = flipHeadBit k := beq_iff_eq.mp h₀
    rw [heq, flipHeadBit_involutive hk_ne]
  · left; exact hcol.symm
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

/-- **Unconditional concrete TCR security of `targetedPairHash`**: for **every**
`TargetCollisionFinder` (with no computational restriction) and **every** `n ≥ 1`, the target
collision probability on `n`-bit inputs is at most `2 / 2 ^ n`. -/
theorem succProbability_targetCollisionGame_targetedPairHash_le
    (adversary : TargetCollisionFinder) {n : ℕ} (hn : 1 ≤ n) :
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
              exact targetedPairHash_collision_mem hn hk_len (beq_iff_eq.mp hm₀)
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
**every** resource predicate `Within` with bound `if n = 0 then 1 else 2 / 2 ^ n`. -/
theorem succWithin_targetCollisionGame_targetedPairHash
    {Resource : Type*} (Within : ℕ → Resource → TargetCollisionFinder → Prop) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame id (fun _ => targetedPairHash) (fun m x => x.length == m) A n))
      Within (fun n _ => if n = 0 then 1 else (2 : ℝ≥0) / (2 ^ n : ℝ≥0)) := by
  intro n _ A _
  by_cases hn0 : n = 0
  · subst hn0; simp only [↓reduceIte, Game.succProbability_le_one]
  · simp only [hn0, ↓reduceIte]
    exact succProbability_targetCollisionGame_targetedPairHash_le A (Nat.one_le_iff_ne_zero.mpr hn0)

/-- Explicit uniform strict PPT collision finder breaking `targetedPairHash` in `collisionGame`:
on key `k`, return `(k, flipHeadBit k)`. -/
@[expose]
def targetedPairCollisionFinder : CollisionFinder :=
  fun _ k => pure (k, flipHeadBit k)

/-- `targetedPairCollisionFinder` is uniformly strict PPT. -/
theorem isPPT_targetedPairCollisionFinder :
    Probability.IsPPT (encProd encBits encBits) targetedPairCollisionFinder := by
  have hf := computableInPolyTime_flipHeadBit
  ppt [targetedPairCollisionFinder]

/-- `targetedPairCollisionFinder` wins `collisionGame` against `targetedPairHash` with
probability `1` at every `n ≥ 1`. -/
theorem succProbability_collisionGame_targetedPairHash_eq_one {n : ℕ} (hn : 1 ≤ n) :
    Game.succProbability
      (ProbComp.eval
        (collisionGame targetedPairHash (fun m x => x.length == m)
          targetedPairCollisionFinder n)) = 1 := by
  have heval :
      ProbComp.eval
        (collisionGame targetedPairHash (fun m x => x.length == m)
          targetedPairCollisionFinder n) = PMF.pure true := by
    simp only [collisionGame, targetedPairCollisionFinder, ProbComp.eval_bind, ProbComp.eval_pure,
      pure_bind, BitString.eval_sampleList]
    trans (BitString.uniformList n).bind fun _ => PMF.pure true
    · refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
      have hk_len : k.length = n := BitString.length_of_mem_support_uniformList hk
      have hk_ne : k ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hrow_k : BitString.listRow k.length 0 k = k := by
        rw [BitString.listRow_zero, BitString.ofFn_ofList rfl]
      have hrow_flip : BitString.listRow k.length 0 (flipHeadBit k) = flipHeadBit k := by
        rw [BitString.listRow_zero, BitString.ofFn_ofList (length_flipHeadBit_of_ne_nil hk_ne)]
      have hne_flip : k ≠ flipHeadBit k := (flipHeadBit_ne_self k).symm
      have hhash : targetedPairHash k k = targetedPairHash k (flipHeadBit k) := by
        simp only [targetedPairHash, hrow_k, hrow_flip, beq_self_eq_true, ↓reduceIte,
          beq_false_of_ne hne_flip, Bool.false_eq_true]
      congr 1
      rw [isCollision_eq_true_iff]
      exact ⟨beq_iff_eq.mpr hk_len,
        beq_iff_eq.mpr ((length_flipHeadBit_of_ne_nil hk_ne).trans hk_len), hne_flip, hhash⟩
    · exact PMF.bind_const _ _
  simp [Game.succProbability, heval]

/-- **Concrete CR vs TCR separation over arbitrary `Within`**: any resource predicate `Within`
admitting `targetedPairCollisionFinder` at `(n, r)` (`n ≥ 1`) cannot achieve `ε n r < 1` in
`collisionGame targetedPairHash`, even though `targetedPairHash` satisfies
`succWithin_targetCollisionGame_targetedPairHash` (`≤ 2 / 2 ^ n`) unconditionally. -/
theorem not_succWithin_collisionGame_targetedPairHash
    {Resource : Type*} {Within : ℕ → Resource → CollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} (hn : 1 ≤ n) (r : Resource)
    (hA : Within n r targetedPairCollisionFinder) (hε : ε n r < 1) :
    ¬ Game.SuccWithin
        (fun C m => ProbComp.eval
          (collisionGame targetedPairHash (fun j x => x.length == j) C m))
        Within ε := by
  intro hCR
  have hle := hCR n r targetedPairCollisionFinder hA
  rw [succProbability_collisionGame_targetedPairHash_eq_one hn] at hle
  exact not_lt_of_ge hle hε

/-! ### Unconditional concrete TCR vs eTCR separation (`xorMaskHash`) -/

/-- One-time mask keyed hash `xorMaskHash n k m := BitString.listXor n [k, m]` on `n`-bit inputs.
For every fixed key `k`, `m ↦ k ⊕ m` is injective on `n`-bit words, making `targetCollisionGame`
have exact success probability `0`; yet in `enhancedTargetCollisionGame` an adversary may flip the
head bit of both `k` and `m₀` simultaneously to collide with probability `1` (`n ≥ 1`). -/
@[expose]
def xorMaskHash (n : ℕ) (k m : List Bool) : List Bool :=
  BitString.listXor n [k, m]

@[simp]
theorem length_xorMaskHash (n : ℕ) (k m : List Bool) :
    (xorMaskHash n k m).length = n :=
  BitString.length_listXor n [k, m]

/-- **Unconditional exact zero-error TCR security of `xorMaskHash`**: for **every**
`TargetCollisionFinder` and **every** `n : ℕ`, `targetCollisionGame` against `xorMaskHash` on
`n`-bit words has success probability `0`. -/
theorem succProbability_targetCollisionGame_xorMaskHash_eq_zero
    (adversary : TargetCollisionFinder) (n : ℕ) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame id xorMaskHash (fun m x => x.length == m) adversary n)) = 0 := by
  have heval :
      ProbComp.eval
        (targetCollisionGame id xorMaskHash (fun m x => x.length == m) adversary n) =
        PMF.pure false := by
    simp only [targetCollisionGame, id_eq, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList]
    trans (ProbComp.eval (adversary.choose n)).bind fun _ => PMF.pure false
    · refine PMF.bind_congr_on_support _ _ _ fun choice _ => ?_
      trans (BitString.uniformList n).bind fun _ => PMF.pure false
      · refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
        trans (ProbComp.eval (adversary.find n choice.2 k)).bind fun _ => PMF.pure false
        · refine PMF.bind_congr_on_support _ _ _ fun m₁ _ => ?_
          congr 1
          rw [Bool.eq_false_iff]
          intro hcol
          obtain ⟨hm₀, hm₁, hne, heq⟩ := isCollision_eq_true_iff.mp hcol
          rw [xorMaskHash, xorMaskHash, BitString.listXor_pair_comm n k choice.1,
            BitString.listXor_pair_comm n k m₁] at heq
          exact hne ((BitString.listXor_pair_left_inj (beq_iff_eq.mp hm₀)
            (beq_iff_eq.mp hm₁) k).mp heq)
        · exact PMF.bind_const _ _
      · exact PMF.bind_const _ _
    · exact PMF.bind_const _ _
  simp [Game.succProbability, heval]

/-- **Unconditional `Game.SuccWithin` zero-error TCR security for `xorMaskHash`** against **every**
resource predicate `Within`. -/
theorem succWithin_targetCollisionGame_xorMaskHash
    {Resource : Type*} (Within : ℕ → Resource → TargetCollisionFinder → Prop) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame id xorMaskHash (fun m x => x.length == m) A n))
      Within (fun _ _ => 0) := by
  intro n _ A _
  rw [succProbability_targetCollisionGame_xorMaskHash_eq_zero]

/-- Explicit two-stage strict PPT adversary refuting eTCR for `xorMaskHash`: Stage 1 commits to
`0^n`, and Stage 2 outputs `(flipHeadBit k, flipHeadBit (0^n))`. -/
@[expose]
def flipPairEnhancedAdversary : EnhancedTargetCollisionFinder where
  choose n := pure (List.replicate n false, [])
  find n _ k := pure (flipHeadBit k, flipHeadBit (List.replicate n false))

/-- `flipPairEnhancedAdversary` is uniformly strict PPT in both stages. -/
theorem isPPT_flipPairEnhancedAdversary : flipPairEnhancedAdversary.IsPPT where
  choose := by
    dsimp only [flipPairEnhancedAdversary]
    ppt
  find := by
    let E := encProd encUnary (encProd encBits encBits)
    have hn : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1) E encUnary :=
      .fst _ _
    have hk : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2) E encBits := by
      polytime
    have hrep := (ComputableInPolyTime.bitsReplicate false).comp hn
    exact ((computableInPolyTime_flipHeadBit.comp hk).prod
      (computableInPolyTime_flipHeadBit.comp hrep)).isPPTOn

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

/-- `flipPairEnhancedAdversary` wins `enhancedTargetCollisionGame` against `xorMaskHash` with
probability `1` at every `n ≥ 1`. -/
theorem succProbability_enhancedTargetCollisionGame_xorMaskHash_eq_one
    {n : ℕ} (hn : 1 ≤ n) :
    Game.succProbability
      (ProbComp.eval
        (enhancedTargetCollisionGame id xorMaskHash (fun m x => x.length == m)
          flipPairEnhancedAdversary n)) = 1 := by
  have heval :
      ProbComp.eval
        (enhancedTargetCollisionGame id xorMaskHash (fun m x => x.length == m)
          flipPairEnhancedAdversary n) = PMF.pure true := by
    simp only [enhancedTargetCollisionGame, flipPairEnhancedAdversary, id_eq, ProbComp.eval_bind,
      ProbComp.eval_pure, pure_bind, BitString.eval_sampleList]
    trans (BitString.uniformList n).bind fun _ => PMF.pure true
    · refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
      have hk_len : k.length = n := BitString.length_of_mem_support_uniformList hk
      have hk_ne : k ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hz_len : (List.replicate n false).length = n := List.length_replicate
      have hz_ne : List.replicate n false ≠ [] := List.ne_nil_of_length_pos (by omega)
      congr 1
      rw [isEnhancedTargetCollision_eq_true_iff]
      refine ⟨beq_iff_eq.mpr hz_len,
        beq_iff_eq.mpr ((length_flipHeadBit_of_ne_nil hz_ne).trans hz_len),
        (length_flipHeadBit_of_ne_nil hk_ne).trans hk_len,
        fun heq => flipHeadBit_ne_self k (Prod.mk.inj heq).1, ?_⟩
      exact listXor_flipHeadBit_both hn hk_len hz_len
    · exact PMF.bind_const _ _
  simp [Game.succProbability, heval]

/-- **Concrete TCR vs eTCR separation over arbitrary `Within`**: any `Within` admitting
`flipPairEnhancedAdversary` at `(n, r)` (`n ≥ 1`) fails `Game.SuccWithin` against
`enhancedTargetCollisionGame id xorMaskHash` whenever `ε n r < 1`, even though `xorMaskHash` is
unconditionally `0`-error TCR (`succWithin_targetCollisionGame_xorMaskHash`). -/
theorem not_succWithin_enhancedTargetCollisionGame_xorMaskHash
    {Resource : Type*} {Within : ℕ → Resource → EnhancedTargetCollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} (hn : 1 ≤ n) (r : Resource)
    (hA : Within n r flipPairEnhancedAdversary) (hε : ε n r < 1) :
    ¬ Game.SuccWithin
        (fun E m => ProbComp.eval
          (enhancedTargetCollisionGame id xorMaskHash (fun j x => x.length == j) E m))
        Within ε := by
  intro hETCR
  have hle := hETCR n r flipPairEnhancedAdversary hA
  rw [succProbability_enhancedTargetCollisionGame_xorMaskHash_eq_one hn] at hle
  exact not_lt_of_ge hle hε

end Cslib.Crypto
