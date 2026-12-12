/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Weight

/-!
# Deterministic avoidance of a list of Hamming balls

Choose a bit minimizing the total number of forbidden completions in the remaining
cube. Count overlaps with multiplicity. The two totals sum to the old total by Pascal's
identity, so a strict volume deficit survives every choice. The centers can be read
column by column. They may repeat and their radii can differ.

## Main definitions

* `Cslib.BitString.avoidBalls`: selects a bit string coordinate by coordinate to stay outside
  the indexed family of closed Hamming balls.

## Main results

* `Cslib.BitString.hammingDist_avoidBalls`: proves that `Cslib.BitString.avoidBalls`
  misses every closed ball if the sum of their sizes is smaller than the cube.
-/

public section

namespace Cslib.BitString

open Finset

variable {κ : Type*} [Fintype κ] {n : ℕ}

-- The budget is the number of disagreements still needed. Zero removes a
-- center from consideration, even in the empty cube.
private def volume (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => ballSize n r

private def residual (p : κ → BitString (n + 1)) (d : κ → ℕ) (b : Bool) (i : κ) : ℕ :=
  if b = p i 0 then d i else d i - 1

private def nextBit (p : κ → BitString (n + 1)) (d : κ → ℕ) : Bool :=
  decide ((∑ i, volume n (residual p d true i)) < ∑ i, volume n (residual p d false i))

private theorem deficit (p : κ → BitString (n + 1)) (d : κ → ℕ)
    (h : (∑ i, volume (n + 1) (d i)) < 2 ^ (n + 1)) :
    (∑ i, volume n (residual p d (nextBit p d) i)) < 2 ^ n := by
  have split (i : κ) : volume (n + 1) (d i) =
      volume n (residual p d false i) + volume n (residual p d true i) := by
    unfold residual
    rcases d i with _ | (_ | r) <;> cases p i 0 <;>
      simp [volume, ballSize_succ_succ, add_comm]
  rw [sum_congr rfl (fun i _ => split i), sum_add_distrib, pow_succ] at h
  cases hb : nextBit p d with
  | false =>
    unfold nextBit at hb
    have := of_decide_eq_false hb
    omega
  | true =>
    unfold nextBit at hb
    have := of_decide_eq_true hb
    omega

private def escape : {n : ℕ} → (κ → BitString n) → (κ → ℕ) → BitString n
  | 0, _, _ => Fin.elim0
  | n + 1, p, d =>
    let b := nextBit p d
    Fin.cons b (escape (n := n) (fun i j => p i j.succ) (residual p d b))

private theorem escape_spec (p : κ → BitString n) (d : κ → ℕ)
    (h : (∑ i, volume n (d i)) < 2 ^ n) (i : κ) :
    d i ≤ hammingDist (escape p d) (p i) := by
  induction n generalizing d with
  | zero =>
    have hi := (single_le_sum (f := fun j => volume 0 (d j))
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_lt h
    cases hd : d i with
    | zero => exact Nat.zero_le _
    | succ r => simp [hd, volume] at hi
  | succ n ih =>
    have ht := ih (fun j k => p j k.succ) (residual p d (nextBit p d)) (deficit p d h)
    rw [escape, hammingDist_eq_weight_add, weight_cons_succ]
    rw [hammingDist_eq_weight_add] at ht
    simp only [Pi.add_apply, Fin.cons_zero, Fin.cons_succ] at ht ⊢
    have step {a b : Bool} {u v : ℕ} (h : (if a = b then u else u - 1) ≤ v) :
        u ≤ (a + b).toNat + v := by
      have he : (a + b).toNat = if a = b then 0 else 1 := by cases a <;> cases b <;> rfl
      rw [he]
      split_ifs at h ⊢ <;> omega
    exact step (a := nextBit p d) (b := p i 0) ht

/-- Choose a word bit by bit, minimizing the number of forbidden completions with
multiplicity. Ties go to false. The radii are inclusive. -/
def avoidBalls (p : κ → BitString n) (r : κ → ℕ) : BitString n :=
  escape p (fun i => r i + 1)

/-- The selected word escapes all the listed closed balls under the volume bound. -/
theorem hammingDist_avoidBalls (p : κ → BitString n) (r : κ → ℕ)
    (h : (∑ i, ballSize n (r i)) < 2 ^ n) (i : κ) :
    r i < hammingDist (avoidBalls p r) (p i) :=
  escape_spec p (fun j => r j + 1) h i

end Cslib.BitString
