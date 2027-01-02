/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.InteractiveCoding.ConstAlphabetSim
public import CslibFrontier.Computability.Communication.InteractiveCoding.Model
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Foundations.Data.Code.TreeCode.Existence
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity

/-!
# Braverman-Rao Theorem 2: binary-alphabet `(1/8 - ε)`-resilient simulation

This module formalizes bit-level unrolling of block-alphabet noisy protocols and Braverman and
Rao's binary-alphabet `(1/8 - ε)`-resilient interactive coding theorem [BravermanRao2014,
Section 7, Theorem 2].

Given any `R`-round block protocol `P : NoisyProtocol X Y (Fin b → γ) Z R`,
`NoisyProtocol.unrollBlocks P : NoisyProtocol X Y γ Z (R * b)` transmits each block coordinatewise
over `b` consecutive single-symbol rounds `finProdFinEquiv (r, c)` (`r : Fin R`, `c : Fin b`).
Any symbol-level causal adversary `ch : CausalChannel γ (R * b)` induces a valid block-level
causal adversary `ch.foldBlocks : CausalChannel (Fin b → γ) R` whose execution matches the
unrolled run coordinatewise (`unrollBlocks_run_sent`, `unrollBlocks_run_received`), preserves
both local outputs (`unrollBlocks_run_aliceOut`, `unrollBlocks_run_bobOut`), and preserves exact
total coordinate corruptions (`corruptions_run_unrollBlocks`,
`corruptions_run_unrollBlocks_two_mul`).

Instantiating the parametric Section 5 simulation engine (`constAlphabetBlockProtocol_correct` from
`ConstAlphabetSim`) with Braverman and Rao's infinite binary block tree codes
(`exists_binaryBlockTreeCode`, [BravermanRao2014, Theorem 11]) at block distance `δ = 1/2 - 2ε`
and overhead parameter `η = 4ε` yields `exists_binary_interactiveCoding`: for every
`ε ∈ (0, 1/8)`, there is a universal constant `C = O_ε(1)` (independent of structural depth and
input/output types) such that every `p : Cslib.Communication.Protocol X Y Z` compiles to a binary
`NoisyProtocol X Y Bool Z (C * (p.depth + 1))` resilient to `⌊(1/8 - ε) * (C * (p.depth + 1))⌋`
adversarial bit flips.

Three formal-setting scope conventions relative to the preprint match `ConstAlphabetSim`:

* **Explicit quantitative constant (bound in structural depth):** where
  [BravermanRao2014, Theorem 2] states asymptotic `O_ε(|π|)` binary length,
  `exists_binary_interactiveCoding` proves an explicit universal constant
  `C ≤ ((6 + 8 * Real.log (4 / ε)) / ε + 8) *`
  `(4 * Real.log 2 / (Real.log 2 - Real.binEntropy (1 / 2 - 2 * ε)) + 1)`
  with `C * (p.depth + 1)` binary rounds resilient to
  `Nat.floor ((1 / 8 - ε) * (C * (p.depth + 1)))` adversarial bit flips (and non-constructive
  binary block tree codes / nearest-codeword decoding; no polynomial-time claim).
* **Transcript vs. leaf label (output convention):** [BravermanRao2014, Section 1.1 and Theorem 2]
  recover the transcript `π(x, y)`. Lean recovers `p.run x y`, the reached leaf's label in
  `Protocol X Y Z`; transcript recovery follows immediately by specializing the leaf-label type `Z`
  to root-to-leaf paths (labeling each leaf with its transcript).
* **Maximum actual communication `|π|` vs. structural depth `p.depth`:**
  [BravermanRao2014, Section 1.1 and Theorem 2] measure `|π|` as the maximum communication over
  actual inputs `(x, y)`. Lean measures rounds against structural tree depth `p.depth`, which may
  count branches unreachable by any input pair `(x, y)`, so `C * (p.depth + 1)` is explicitly a
  bound in structural depth.

## Main definitions

* `Cslib.Communication.InteractiveCoding.CausalChannel.foldBlocks`: fold a flat `(R * b)`-round
  causal channel into an `R`-round block-length-`b` causal channel.
* `Cslib.Communication.InteractiveCoding.NoisyProtocol.unrollBlocks`: unroll an `R`-round
  block-length-`b` protocol over `Fin b → γ` into an `(R * b)`-round protocol over `γ`.

## Main results

* `Cslib.Communication.InteractiveCoding.NoisyProtocol.unrollBlocks_run_sent`,
  `unrollBlocks_run_received`, `unrollBlocks_run_aliceOut`, `unrollBlocks_run_bobOut`:
  coordinatewise transcript and output correspondence between `unrollBlocks P` and `P`.
* `Cslib.Communication.InteractiveCoding.NoisyProtocol.corruptions_run_unrollBlocks`,
  `corruptions_run_unrollBlocks_two_mul`: exact total corruption preservation under unrolling.
* `Cslib.Communication.InteractiveCoding.binaryBlockProtocol_resilientTo`: unrolled Section 5
  block simulation resilience for any binary block tree code.
* `Cslib.Communication.InteractiveCoding.exists_binary_interactiveCoding`: Braverman-Rao
  Theorem 2 binary-alphabet `(1/8 - ε)`-resilient interactive coding [BravermanRao2014, Theorem 2].

## References

* [M. Braverman, A. Rao, *Toward Coding for Maximum Errors in Interactive Communication*]
  [BravermanRao2014], Section 7, Theorems 2 and 11 (pp. 2, 10).
* [R. Gelles, *Coding for Interactive Communication: A Survey*][Gelles2017], Section 2.1
  (v1.3, pp. 12-16).
* In-repo dependencies built upon:
  `CslibFrontier.Computability.Communication.InteractiveCoding.Model`,
  `CslibFrontier.Computability.Communication.InteractiveCoding.ConstAlphabetSim`,
  `CslibFrontier.Foundations.Data.Code.TreeCode.Existence`, and
  `CslibFrontier.Tactic.LinarithCast` (Samuel Schlesinger).
-/

public section

namespace Cslib.Communication.InteractiveCoding

open Finset Cslib.Code Cslib.Code.TreeCode

/-! ### Block-level folding of causal channels and bit-level protocol unrolling -/

private theorem finProdFinEquiv_val_eq {R b : ℕ} (r : Fin R) (c : Fin b) :
    (finProdFinEquiv (r, c)).val = b * r.val + c.val := by
  simp [finProdFinEquiv, Nat.add_comm]

private theorem finProdFinEquiv_lt_of_fst_lt {R b : ℕ} {r : Fin R} {t : Fin (R * b)}
    (hr : r < (finProdFinEquiv.symm t).1) (d : Fin b) :
    finProdFinEquiv (r, d) < t := by
  change (finProdFinEquiv (r, d)).val < t.val
  have ht : t = finProdFinEquiv (finProdFinEquiv.symm t) :=
    (finProdFinEquiv.apply_symm_apply t).symm
  conv_rhs => rw [ht]
  rw [finProdFinEquiv_val_eq, finProdFinEquiv_val_eq]
  have hr' : r.val + 1 ≤ (finProdFinEquiv.symm t).1.val := hr
  calc
    b * r.val + d.val < b * r.val + b := Nat.add_lt_add_left d.isLt _
    _ = b * (r.val + 1) := by rw [Nat.mul_succ]
    _ ≤ b * (finProdFinEquiv.symm t).1.val := Nat.mul_le_mul_left b hr'
    _ ≤ b * (finProdFinEquiv.symm t).1.val + (finProdFinEquiv.symm t).2.val := Nat.le_add_right _ _

private theorem finProdFinEquiv_symm_fst_lt {R b : ℕ} {r : Fin R} {c : Fin b}
    {i : Fin ((finProdFinEquiv (r, c)).val + 1)} :
    (finProdFinEquiv.symm ⟨i.val, Nat.lt_of_lt_of_le i.isLt
      (Nat.succ_le_of_lt (finProdFinEquiv (r, c)).isLt)⟩).1.val < r.val + 1 := by
  set p := finProdFinEquiv.symm ⟨i.val, Nat.lt_of_lt_of_le i.isLt
    (Nat.succ_le_of_lt (finProdFinEquiv (r, c)).isLt)⟩
  have hp : b * p.1.val + p.2.val = i.val := by
    rw [← finProdFinEquiv_val_eq, finProdFinEquiv.apply_symm_apply]
  have hi : i.val ≤ b * r.val + c.val := by
    rw [← finProdFinEquiv_val_eq]
    exact Nat.le_of_lt_succ i.isLt
  have hlt : b * p.1.val < b * (r.val + 1) := by
    calc
      b * p.1.val ≤ b * p.1.val + p.2.val := Nat.le_add_right _ _
      _ = i.val := hp
      _ ≤ b * r.val + c.val := hi
      _ < b * r.val + b := Nat.add_lt_add_left c.isLt _
      _ = b * (r.val + 1) := by rw [Nat.mul_succ]
  exact Nat.lt_of_mul_lt_mul_left hlt

namespace CausalChannel

variable {γ : Type*} {R b : ℕ}

/-- Fold a flat `(R * b)`-round causal channel into an `R`-round block causal channel on
`Fin b → γ`, evaluating flat round `finProdFinEquiv (r, c)` on the unrolled prefix of blocks
`0 .. r`. -/
def foldBlocks (ch : CausalChannel γ (R * b)) : CausalChannel (Fin b → γ) R where
  corrupt r pref c :=
    ch.corrupt (finProdFinEquiv (r, c)) fun i =>
      let p := finProdFinEquiv.symm ⟨i.val, Nat.lt_of_lt_of_le i.isLt
        (Nat.succ_le_of_lt (finProdFinEquiv (r, c)).isLt)⟩
      pref ⟨p.1.val, finProdFinEquiv_symm_fst_lt⟩ p.2

/-- Explicit coordinate formula for `CausalChannel.foldBlocks`. -/
@[scoped grind =]
theorem foldBlocks_corrupt (ch : CausalChannel γ (R * b)) (r : Fin R)
    (pref : Fin (r.val + 1) → Fin b → γ) (c : Fin b) :
    ch.foldBlocks.corrupt r pref c =
      ch.corrupt (finProdFinEquiv (r, c)) fun i =>
        let p := finProdFinEquiv.symm ⟨i.val, Nat.lt_of_lt_of_le i.isLt
          (Nat.succ_le_of_lt (finProdFinEquiv (r, c)).isLt)⟩
        pref ⟨p.1.val, by
          have hp : b * p.1.val + p.2.val = i.val := by
            rw [← finProdFinEquiv_val_eq, finProdFinEquiv.apply_symm_apply]
          have hi : i.val ≤ b * r.val + c.val := by
            rw [← finProdFinEquiv_val_eq]
            exact Nat.le_of_lt_succ i.isLt
          exact Nat.lt_of_mul_lt_mul_left (show b * p.1.val < b * (r.val + 1) by
            calc
              b * p.1.val ≤ b * p.1.val + p.2.val := Nat.le_add_right _ _
              _ = i.val := hp
              _ ≤ b * r.val + c.val := hi
              _ < b * r.val + b := Nat.add_lt_add_left c.isLt _
              _ = b * (r.val + 1) := by rw [Nat.mul_succ])⟩ p.2 := by
  rfl

/-- Folding the identity channel yields the block identity channel. -/
@[simp, scoped grind =]
theorem foldBlocks_id :
    (CausalChannel.id : CausalChannel γ (R * b)).foldBlocks = CausalChannel.id := by
  ext r pref c
  simp only [foldBlocks_corrupt, id_corrupt, Fin.val_last, Fin.eta,
    finProdFinEquiv.symm_apply_apply]
  rfl

/-- Folding an oblivious symbol channel acts coordinatewise on each block. -/
@[simp, scoped grind =]
theorem foldBlocks_ofOblivious (f : Fin (R * b) → γ → γ) :
    (CausalChannel.ofOblivious f).foldBlocks =
      CausalChannel.ofOblivious fun r v c => f (finProdFinEquiv (r, c)) (v c) := by
  ext r pref c
  simp only [foldBlocks_corrupt, ofOblivious_corrupt, Fin.val_last, Fin.eta,
    finProdFinEquiv.symm_apply_apply]
  rfl

end CausalChannel

namespace NoisyProtocol

variable {X Y γ Z : Type*} {R b : ℕ}

/-- Unroll an `R`-round block protocol over `Fin b → γ` into an `(R * b)`-round protocol over `γ`,
sending block `r` coordinatewise in flat rounds `finProdFinEquiv (r, c)` (`c : Fin b`). -/
def unrollBlocks (P : NoisyProtocol X Y (Fin b → γ) Z R) : NoisyProtocol X Y γ Z (R * b) where
  speaker t := P.speaker (finProdFinEquiv.symm t).1
  aliceSend t x view :=
    P.aliceSend (finProdFinEquiv.symm t).1 x (fun j d =>
      view ⟨finProdFinEquiv (j.val, d), finProdFinEquiv_lt_of_fst_lt j.property.1 d, by
        simpa only [finProdFinEquiv.symm_apply_apply] using j.property.2⟩)
      (finProdFinEquiv.symm t).2
  bobSend t y view :=
    P.bobSend (finProdFinEquiv.symm t).1 y (fun j d =>
      view ⟨finProdFinEquiv (j.val, d), finProdFinEquiv_lt_of_fst_lt j.property.1 d, by
        simpa only [finProdFinEquiv.symm_apply_apply] using j.property.2⟩)
      (finProdFinEquiv.symm t).2
  aliceOutput x view :=
    P.aliceOutput x fun j d =>
      view ⟨finProdFinEquiv (j.val, d), by
        simpa only [finProdFinEquiv.symm_apply_apply] using j.property⟩
  bobOutput y view :=
    P.bobOutput y fun j d =>
      view ⟨finProdFinEquiv (j.val, d), by
        simpa only [finProdFinEquiv.symm_apply_apply] using j.property⟩

/-- During flat round `t`, the active speaker of `P.unrollBlocks` is the speaker of block
`(finProdFinEquiv.symm t).1`. -/
@[simp, scoped grind =]
theorem unrollBlocks_speaker (P : NoisyProtocol X Y (Fin b → γ) Z R) (t : Fin (R * b)) :
    P.unrollBlocks.speaker t = P.speaker (finProdFinEquiv.symm t).1 := by
  rfl

private theorem unrollBlocks_run_transcripts (P : NoisyProtocol X Y (Fin b → γ) Z R)
    (ch : CausalChannel γ (R * b)) (x : X) (y : Y) :
    (P.unrollBlocks.run ch x y).sent =
      (fun t : Fin (R * b) =>
        (P.run ch.foldBlocks x y).sent (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) ∧
    (P.unrollBlocks.run ch x y).received =
      (fun t : Fin (R * b) =>
        (P.run ch.foldBlocks x y).received (finProdFinEquiv.symm t).1
          (finProdFinEquiv.symm t).2) := by
  set exB := P.run ch.foldBlocks x y
  let sent : Fin (R * b) → γ := fun t =>
    exB.sent (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  let recv : Fin (R * b) → γ := fun t =>
    exB.received (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  refine NoisyProtocol.run_eq_of_eq P.unrollBlocks ch x y (sent := sent) (received := recv)
    (fun t => ?_) (fun t => ?_)
  · set r := (finProdFinEquiv.symm t).1
    set c := (finProdFinEquiv.symm t).2
    have hs := congrFun (NoisyProtocol.run_sent_apply P ch.foldBlocks x y r) c
    change exB.sent r c = _
    rw [hs, unrollBlocks_speaker]
    by_cases hsp : P.speaker r = true
    · rw [ite_eq_left hsp, ite_eq_left hsp]
      exact congrFun (congrArg (P.aliceSend r x) (funext fun j => funext fun d => by
        dsimp only [recv]
        rw [finProdFinEquiv.symm_apply_apply])) c
    · rw [ite_eq_right hsp, ite_eq_right hsp]
      exact congrFun (congrArg (P.bobSend r y) (funext fun j => funext fun d => by
        dsimp only [recv]
        rw [finProdFinEquiv.symm_apply_apply])) c
  · set r := (finProdFinEquiv.symm t).1
    set c := (finProdFinEquiv.symm t).2
    have hr := congrFun (NoisyProtocol.run_received_apply P ch.foldBlocks x y r) c
    have ht_eq : finProdFinEquiv (r, c) = t := finProdFinEquiv.apply_symm_apply t
    have hcorrupt_congr :
        ∀ {t₁ t₂ : Fin (R * b)} (ht : t₁ = t₂)
          (f₁ : Fin (t₁.val + 1) → γ) (f₂ : Fin (t₂.val + 1) → γ),
          (∀ (k : ℕ) (hk₁ : k < t₁.val + 1) (hk₂ : k < t₂.val + 1), f₁ ⟨k, hk₁⟩ = f₂ ⟨k, hk₂⟩) →
          ch.corrupt t₁ f₁ = ch.corrupt t₂ f₂ := by
      intro t₁ t₂ ht f₁ f₂ hfg
      subst ht
      exact congrArg (ch.corrupt t₁) (funext fun i => hfg i.val i.isLt i.isLt)
    change exB.received r c = _
    rw [hr, CausalChannel.foldBlocks_corrupt]
    exact hcorrupt_congr ht_eq _ _ fun _ _ _ => rfl

/-- At flat round `t`, `P.unrollBlocks` transmits coordinate `(finProdFinEquiv.symm t).2` of block
`(finProdFinEquiv.symm t).1` from `P.run ch.foldBlocks x y`. -/
@[scoped grind =]
theorem unrollBlocks_run_sent (P : NoisyProtocol X Y (Fin b → γ) Z R)
    (ch : CausalChannel γ (R * b)) (x : X) (y : Y) (t : Fin (R * b)) :
    (P.unrollBlocks.run ch x y).sent t =
      (P.run ch.foldBlocks x y).sent (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 :=
  congrFun (unrollBlocks_run_transcripts P ch x y).1 t

/-- At flat round `t`, `P.unrollBlocks` delivers coordinate `(finProdFinEquiv.symm t).2` of block
`(finProdFinEquiv.symm t).1` from `P.run ch.foldBlocks x y`. -/
@[scoped grind =]
theorem unrollBlocks_run_received (P : NoisyProtocol X Y (Fin b → γ) Z R)
    (ch : CausalChannel γ (R * b)) (x : X) (y : Y) (t : Fin (R * b)) :
    (P.unrollBlocks.run ch x y).received t =
      (P.run ch.foldBlocks x y).received (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 :=
  congrFun (unrollBlocks_run_transcripts P ch x y).2 t

/-- At block-coordinate round `finProdFinEquiv (r, c)`, `P.unrollBlocks` transmits coordinate `c`
of block `r`. -/
@[simp, scoped grind =]
theorem unrollBlocks_run_sent_pair (P : NoisyProtocol X Y (Fin b → γ) Z R)
    (ch : CausalChannel γ (R * b)) (x : X) (y : Y) (r : Fin R) (c : Fin b) :
    (P.unrollBlocks.run ch x y).sent (finProdFinEquiv (r, c)) =
      (P.run ch.foldBlocks x y).sent r c := by
  rw [unrollBlocks_run_sent, finProdFinEquiv.symm_apply_apply]

/-- At block-coordinate round `finProdFinEquiv (r, c)`, `P.unrollBlocks` delivers coordinate `c`
of block `r`. -/
@[simp, scoped grind =]
theorem unrollBlocks_run_received_pair (P : NoisyProtocol X Y (Fin b → γ) Z R)
    (ch : CausalChannel γ (R * b)) (x : X) (y : Y) (r : Fin R) (c : Fin b) :
    (P.unrollBlocks.run ch x y).received (finProdFinEquiv (r, c)) =
      (P.run ch.foldBlocks x y).received r c := by
  rw [unrollBlocks_run_received, finProdFinEquiv.symm_apply_apply]

/-- Alice's final output in `P.unrollBlocks.run ch x y` equals her output in
`P.run ch.foldBlocks x y`. -/
@[simp, scoped grind =]
theorem unrollBlocks_run_aliceOut (P : NoisyProtocol X Y (Fin b → γ) Z R)
    (ch : CausalChannel γ (R * b)) (x : X) (y : Y) :
    (P.unrollBlocks.run ch x y).aliceOut = (P.run ch.foldBlocks x y).aliceOut := by
  rw [run_aliceOut, run_aliceOut]
  exact congrArg (P.aliceOutput x) (funext fun j => funext fun d =>
    unrollBlocks_run_received_pair P ch x y j.val d)

/-- Bob's final output in `P.unrollBlocks.run ch x y` equals his output in
`P.run ch.foldBlocks x y`. -/
@[simp, scoped grind =]
theorem unrollBlocks_run_bobOut (P : NoisyProtocol X Y (Fin b → γ) Z R)
    (ch : CausalChannel γ (R * b)) (x : X) (y : Y) :
    (P.unrollBlocks.run ch x y).bobOut = (P.run ch.foldBlocks x y).bobOut := by
  rw [run_bobOut, run_bobOut]
  exact congrArg (P.bobOutput y) (funext fun j => funext fun d =>
    unrollBlocks_run_received_pair P ch x y j.val d)

/-- Total symbol corruptions in `P.unrollBlocks.run ch x y` equal the sum of per-block Hamming
distances in `P.run ch.foldBlocks x y`. -/
@[scoped grind =]
theorem corruptions_run_unrollBlocks [DecidableEq γ] (P : NoisyProtocol X Y (Fin b → γ) Z R)
    (ch : CausalChannel γ (R * b)) (x : X) (y : Y) :
    (P.unrollBlocks.run ch x y).corruptions =
      ∑ r : Fin R, hammingDist ((P.run ch.foldBlocks x y).sent r)
        ((P.run ch.foldBlocks x y).received r) := by
  rw [Execution.corruptions_eq, hammingDist, Finset.card_filter]
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun rc : Fin R × Fin b =>
      if (P.unrollBlocks.run ch x y).sent (finProdFinEquiv rc) ≠
          (P.unrollBlocks.run ch x y).received (finProdFinEquiv rc) then 1 else 0)
    (fun t : Fin (R * b) =>
      if (P.unrollBlocks.run ch x y).sent t ≠ (P.unrollBlocks.run ch x y).received t then 1 else 0)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hammingDist, Finset.card_filter]
  exact Finset.sum_congr rfl fun c _ => by
    rw [unrollBlocks_run_sent_pair, unrollBlocks_run_received_pair]

/-- For a `2 * R`-round block protocol, total symbol corruptions of `P.unrollBlocks` equal
`blockCorruptions` of the folded block execution. -/
@[simp, scoped grind =]
theorem corruptions_run_unrollBlocks_two_mul [DecidableEq γ]
    (P : NoisyProtocol X Y (Fin b → γ) Z (2 * R)) (ch : CausalChannel γ (2 * R * b))
    (x : X) (y : Y) :
    (P.unrollBlocks.run ch x y).corruptions = blockCorruptions (P.run ch.foldBlocks x y) := by
  rw [corruptions_run_unrollBlocks, blockCorruptions_eq]

end NoisyProtocol

/-! ### Binary block protocol resilience and Braverman-Rao Theorem 2 -/

private theorem resilientTo_cast {X Y σ Z : Type*} [DecidableEq σ] {R₁ R₂ : ℕ}
    (h : R₁ = R₂) {P : NoisyProtocol X Y σ Z R₁} {f : X → Y → Z} {b₁ b₂ : ℕ} (hb : b₁ = b₂)
    (hres : P.ResilientTo f b₁) : (h ▸ P).ResilientTo f b₂ := by
  subst h
  subst hb
  exact hres

/-- **Unrolled binary block simulation resilience**: unrolling `constAlphabetBlockProtocol` over a
binary block tree code `TC : TreeCode DelimSym (Fin b → Bool)` yields a binary `NoisyProtocol`
resilient to any corruption budget strictly below `(δ * b / 2) * (1 - η) * R`. -/
theorem binaryBlockProtocol_resilientTo {X Y Z : Type*} (p : Protocol X Y Z) {R b : ℕ}
    {TC : TreeCode DelimSym (Fin b → Bool)} {δ η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hR : constAlphabetOverhead η * (2 * p.depth) ≤ R) (hT : TC.HasBlockDistanceUpTo δ R)
    {D : ∀ n, (Fin n × Fin b → Bool) → (Fin n → DelimSym)}
    (hD : ∀ n, Cslib.BitString.IsNearestDecoder
      (fun u => Function.uncurry (TC.encodeVec (n := n) u)) (D n))
    {budget : ℕ} (hbud : (budget : ℝ) < (δ * (b : ℝ) / 2) * (1 - η) * (R : ℝ)) :
    (constAlphabetBlockProtocol p R TC D).toNoisyProtocol.unrollBlocks.ResilientTo p.run
      budget := by
  intro x y ch hcor
  rw [NoisyProtocol.unrollBlocks_run_aliceOut, NoisyProtocol.unrollBlocks_run_bobOut]
  have hcorB : (blockCorruptions
      ((constAlphabetBlockProtocol p R TC D).toNoisyProtocol.run ch.foldBlocks x y) : ℝ) <
      (δ * (Fintype.card (Fin b) : ℝ) / 2) * (1 - η) * (R : ℝ) := by
    rw [Fintype.card_fin, ← NoisyProtocol.corruptions_run_unrollBlocks_two_mul]
    exact lt_of_le_of_lt (Nat.cast_le.mpr hcor) hbud
  exact constAlphabetBlockProtocol_correct p hη0 hη1 hR hT hD ch.foldBlocks x y hcorB

/-- **Braverman-Rao Theorem 2: binary-alphabet `(1/8 - ε)`-resilient interactive coding**
[BravermanRao2014, Section 1.1 and Section 7, Theorem 2]: for every `ε ∈ (0, 1/8)`, there exists an
explicit universal constant `C = O_ε(1)` (independent of structural depth `p.depth` and
input/output types `X, Y, Z`) such that every deterministic protocol `p : Protocol X Y Z` compiles
to a binary `NoisyProtocol` of `C * (p.depth + 1)` bits resilient to
`Nat.floor ((1 / 8 - ε) * (C * (p.depth + 1)))` adversarial bit flips.

* **Transcript vs. leaf label (output convention):** [BravermanRao2014, Section 1.1 and Theorem 2]
  recover the transcript `π(x, y)`. Lean recovers `p.run x y`, the reached leaf's label in
  `Protocol X Y Z`; transcript recovery follows immediately by specializing `Z` to root-to-leaf
  paths.
* **Maximum actual communication `|π|` vs. structural depth `p.depth`:**
  [BravermanRao2014, Section 1.1 and Theorem 2] measure `|π|` as the maximum communication over
  actual inputs `(x, y)`. Lean measures rounds against structural tree depth `p.depth`, which may
  count branches unreachable by any input pair `(x, y)`, so `C * (p.depth + 1)` is explicitly a
  bound in **structural depth**.
* **Non-constructive components:** binary block tree codes (`exists_binaryBlockTreeCode`) and
  nearest-codeword decoding (`Cslib.BitString.exists_isNearestDecoder`) are non-constructive (no
  polynomial-time claim). -/
theorem exists_binary_interactiveCoding {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε < 1 / 8) :
    ∃ C : ℕ, 0 < C ∧
      (C : ℝ) ≤ ((6 + 8 * Real.log (4 / ε)) / ε + 8) *
        (4 * Real.log 2 / (Real.log 2 - Real.binEntropy (1 / 2 - 2 * ε)) + 1) ∧
      ∀ {X Y Z : Type*} (p : Protocol X Y Z),
        ∃ P : NoisyProtocol X Y Bool Z (C * (p.depth + 1)),
          P.ResilientTo p.run
            (Nat.floor ((1 / 8 - ε) * ((C * (p.depth + 1) : ℕ) : ℝ))) := by
  obtain ⟨b, TC, hb0, hbub, hTC⟩ :=
    exists_binaryBlockTreeCode (α := DelimSym) (δ := 1 / 2 - 2 * ε) (by linarith) (by linarith)
  choose D hD using fun n =>
    Cslib.BitString.exists_isNearestDecoder (fun u : Fin n → DelimSym =>
      Function.uncurry (TC.encodeVec u))
  let M : ℕ := constAlphabetOverhead (4 * ε)
  have hMpos : 0 < M := constAlphabetOverhead_pos (4 * ε)
  refine ⟨4 * M * b, Nat.mul_pos (Nat.mul_pos (by decide) hMpos) hb0, ?_, ?_⟩
  · have hMub := constAlphabetOverhead_le (η := 4 * ε) (by linarith) (by linarith)
    have h4M : ((4 * M : ℕ) : ℝ) ≤ (6 + 8 * Real.log (4 / ε)) / ε + 8 := by
      have h16 : 16 / (4 * ε) = 4 / ε := by
        field_simp
        ring
      rw [h16] at hMub
      have hmul : 4 * ((6 + 8 * Real.log (4 / ε)) / (4 * ε) + 2) =
          (6 + 8 * Real.log (4 / ε)) / ε + 8 := by
        field_simp
        ring
      cast_linarith [hMub, hmul]
    have hclog5 : Nat.clog 2 (Fintype.card DelimSym) + 1 = 4 := by
      rw [DelimSym.card_delimSym]
      decide
    rw [hclog5, Nat.cast_ofNat] at hbub
    have hMnn : (0 : ℝ) ≤ ((4 * M : ℕ) : ℝ) := Nat.cast_nonneg _
    simpa only [Nat.cast_mul] using
      mul_le_mul h4M hbub (Nat.cast_nonneg b) (hMnn.trans h4M)
  · intro X Y Z p
    let R : ℕ := 2 * M * (p.depth + 1)
    have hrounds : 2 * R * b = 4 * M * b * (p.depth + 1) := by
      dsimp only [R]
      ring
    have hR : M * (2 * p.depth) ≤ R := by
      dsimp only [R]
      nlinarith
    have hRpos : (0 : ℝ) < (R : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide) hMpos) (Nat.succ_pos _))
    have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb0
    have hbud : ((Nat.floor ((1 / 8 - ε) * ((2 * R * b : ℕ) : ℝ)) : ℕ) : ℝ) <
        ((1 / 2 - 2 * ε) * (b : ℝ) / 2) * (1 - 4 * ε) * (R : ℝ) := by
      have hfl : ((Nat.floor ((1 / 8 - ε) * ((2 * R * b : ℕ) : ℝ)) : ℕ) : ℝ) ≤
          (1 / 8 - ε) * ((2 * R * b : ℕ) : ℝ) := Nat.floor_le (by positivity)
      have hstrict : (1 / 8 - ε) * ((2 * R * b : ℕ) : ℝ) <
          ((1 / 2 - 2 * ε) * (b : ℝ) / 2) * (1 - 4 * ε) * (R : ℝ) := by
        have hpos : 0 < ε * ε * (b : ℝ) * (R : ℝ) := by positivity
        cast_nlinarith
      exact lt_of_le_of_lt hfl hstrict
    refine ⟨hrounds ▸ (constAlphabetBlockProtocol p R TC D).toNoisyProtocol.unrollBlocks,
      resilientTo_cast hrounds (by rw [hrounds])
        (binaryBlockProtocol_resilientTo p (by linarith) (by linarith) hR
          (hTC.hasBlockDistanceUpTo R) hD hbud)⟩

/-! ### Inline positive and boundary witnesses -/

-- Witness 1 (boundary `d = 0` at `ε = 1 / 16`): depth-0 constant protocol compiles to a `C`-bit
-- binary protocol resilient to `⌊C / 16⌋` adversarial bit flips.
private example :
    ∃ C : ℕ, 0 < C ∧
      ∃ P : NoisyProtocol Bool Bool Bool Bool C,
        P.ResilientTo (Protocol.output true : Protocol Bool Bool Bool).run
          (Nat.floor ((1 / 16 : ℝ) * (C : ℝ))) := by
  obtain ⟨C, hC0, -, hsim⟩ :=
    exists_binary_interactiveCoding (ε := 1 / 16) (by norm_num) (by norm_num)
  obtain ⟨P, hres⟩ := hsim (Protocol.output true : Protocol Bool Bool Bool)
  have h1 : C * ((Protocol.output true : Protocol Bool Bool Bool).depth + 1) = C := by
    rw [show (Protocol.output true : Protocol Bool Bool Bool).depth = 0 from rfl]
    simp
  refine ⟨C, hC0, h1 ▸ P, resilientTo_cast h1 ?_ hres⟩
  rw [h1, show (1 / 8 - (1 / 16 : ℝ)) = 1 / 16 by norm_num]

-- Witness 2 (concrete non-vacuity at `ε = 1 / 16`, `d = 15`): a depth-15 non-constant protocol
-- compiles to `16 * C` bits with a manifestly positive adversarial flip budget `≥ 1`.
private example :
    let base : Protocol Bool Bool Bool :=
      .alice id (.bob id (.output false) (.output true)) (.bob id (.output true) (.output false))
    let p : Protocol Bool Bool Bool :=
      Nat.rec base (fun _ q => Protocol.alice (fun _ => false) q (.output false)) 13
    ∃ C : ℕ, 0 < C ∧
      1 ≤ Nat.floor ((1 / 16 : ℝ) * ((16 * C : ℕ) : ℝ)) ∧
      ∃ P : NoisyProtocol Bool Bool Bool Bool (16 * C),
        P.ResilientTo p.run (Nat.floor ((1 / 16 : ℝ) * ((16 * C : ℕ) : ℝ))) := by
  intro base p
  obtain ⟨C, hC0, -, hsim⟩ :=
    exists_binary_interactiveCoding (ε := 1 / 16) (by norm_num) (by norm_num)
  obtain ⟨P, hres⟩ := hsim p
  have hdepth : p.depth = 15 := rfl
  have h1 : C * (p.depth + 1) = 16 * C := by
    rw [hdepth]
    ring
  have hbud : 1 ≤ Nat.floor ((1 / 16 : ℝ) * ((16 * C : ℕ) : ℝ)) :=
    Nat.le_floor (by
      have hC1 : (1 : ℝ) ≤ (C : ℝ) := Nat.one_le_cast.mpr hC0
      push_cast
      linarith)
  refine ⟨C, hC0, hbud, h1 ▸ P, resilientTo_cast h1 ?_ hres⟩
  rw [h1, show (1 / 8 - (1 / 16 : ℝ)) = 1 / 16 by norm_num]

-- Witness 3 (bit-level unrolling fidelity on `R = 1, b = 2`): flipping 1 bit of a 2-bit block
-- produces exact corruption count `1` and matches `foldBlocks` on outputs.
private example :
    let P : NoisyProtocol Bool Bool (Fin 2 → Bool) Bool 1 :=
      { speaker := fun _ => true
        aliceSend := fun _ x _ _ => x
        bobSend := fun _ _ _ _ => false
        aliceOutput := fun x _ => x
        bobOutput := fun _ view => view ⟨0, rfl⟩ 0 }
    let flip0 : CausalChannel Bool (1 * 2) :=
      CausalChannel.ofOblivious fun t s => if t.val = 0 then !s else s
    (P.unrollBlocks.run flip0 true false).corruptions = 1 ∧
      (P.unrollBlocks.run flip0 true false).bobOut = false := by
  intro P flip0
  have hs (ch : CausalChannel (Fin 2 → Bool) 1) : (P.run ch true false).sent 0 = fun _ => true := by
    rw [NoisyProtocol.run_sent_apply]
    rfl
  have hr : (P.run flip0.foldBlocks true false).received 0 =
      fun c : Fin 2 => if c.val = 0 then false else true := by
    rw [NoisyProtocol.run_received_eq_apply, CausalChannel.foldBlocks_ofOblivious,
      CausalChannel.apply_ofOblivious, hs]
    funext c
    fin_cases c <;> decide
  constructor
  · rw [NoisyProtocol.corruptions_run_unrollBlocks]
    simp only [Fin.sum_univ_one, hammingDist, Finset.card_filter, Fin.sum_univ_two, hs, hr]
    decide
  · rw [NoisyProtocol.unrollBlocks_run_bobOut, NoisyProtocol.run_bobOut]
    exact congrFun hr 0

end Cslib.Communication.InteractiveCoding
