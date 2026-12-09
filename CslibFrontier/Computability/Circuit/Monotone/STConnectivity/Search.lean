/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
public import Mathlib.Data.Nat.Log

import CslibFrontier.Computability.Communication.Discrepancy
import CslibFrontier.Computability.Communication.Lifting.BitStringLifting
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Binary-search query lower bound and inner-product discrepancy lifting

This module provides the query-to-communication ingredients for the Karchmer–Wigderson `Ω(log² N)`
monotone depth and `N ^ Ω(log N)` monotone formula leaf-size lower bounds for `s-t` connectivity:

1. **1D Sperner / transition-finding search problem (`paddedBit`, `FindChange`):**
   Given `z : Fin l → Bool` padded with `false` at index `0` and `true` at index `l + 1`, the
   relation `FindChange l z i` asks for an index `i : Fin (l + 1)` where adjacent padded bits
   differ (`paddedBit z i.castSucc ≠ paddedBit z i.succ`). An adversary maintaining a halving
   interval `[lo, hi]` with `false` at `≤ lo` and `true` at `≥ hi` forces every decision tree
   solving `FindChange l` to have depth at least `Nat.clog 2 (l + 1)`
   (`clog_le_depth_of_solves_findChange`).
2. **Discrepancy lifting with the `b`-bit inner-product gadget
   (`clog_mul_bits_le_depth_of_solves_findChange_dotProduct`):**
   Combining the `2 ^ (-b / 2)` uniform discrepancy bound of `BitString` inner product
   (`Cslib.Communication.discrepancy_dotProduct_sq_mul_two_pow_le`) with bit-string discrepancy
   lifting (`Cslib.Communication.Lifting.exists_decisionTree_bitString`) yields
   `Nat.clog 2 (l + 1) * b ≤ 768 * p.depth` whenever `2 ≤ l` and `l ^ 2048 ≤ 2 ^ b`.

(Monotone Spira balancing lives canonically in
`CslibFrontier/Computability/Circuit/Monotone/Spira.lean` as
`Cslib.Circuits.Monotone.eformulaDepth_le_four_mul_clog`.)

## Main definitions

* `Cslib.Circuits.Monotone.paddedBit`: pads `z : Fin l → Bool` with `false` at `0` and `true` at
  `l + 1`.
* `Cslib.Circuits.Monotone.FindChange`: 1D Sperner / transition-finding relation on `Fin l → Bool`.

## Main results

* `Cslib.Circuits.Monotone.clog_le_depth_of_solves_findChange`: exact `⌈log₂ (l + 1)⌉`
  decision-tree depth lower bound for `FindChange l`.
* `Cslib.Circuits.Monotone.clog_mul_bits_le_depth_of_solves_findChange_dotProduct`: lifted
  `Nat.clog 2 (l + 1) * b ≤ 768 * p.depth` communication lower bound for `FindChange l ∘ IP_b`.

## References

* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Circuits.Monotone

open Cslib.Communication

/-! ### Part 1: 1D Sperner (`FindChange`) and binary-search decision-tree lower bound -/

/-- Endpoint-padded bit on `Fin (l + 2)`: `false` at `0`, `z ⟨k - 1, _⟩` for `1 ≤ k ≤ l`,
and `true` at `l + 1`. -/
@[expose] def paddedBit {l : ℕ} (z : Fin l → Bool) (k : Fin (l + 2)) : Bool :=
  if h0 : k.val = 0 then false
  else if hl : k.val ≤ l then z ⟨k.val - 1, by omega⟩
  else true

/-- 1D Sperner / transition-finding search problem on `l` bits: find `i : Fin (l + 1)`
where adjacent padded bits differ (`paddedBit z i.castSucc ≠ paddedBit z i.succ`). -/
@[expose] def FindChange (l : ℕ) (z : Fin l → Bool) (i : Fin (l + 1)) : Prop :=
  paddedBit z i.castSucc ≠ paddedBit z i.succ

/-- Agreement with an adversary interval `[lo, hi]`: all internal positions `≤ lo` are `false`
and all internal positions `≥ hi` are `true`. -/
private def AgreeInterval {l : ℕ} (lo hi : ℕ) (z : Fin l → Bool) : Prop :=
  ∀ i : Fin l, (i.val + 1 ≤ lo → z i = false) ∧ (hi ≤ i.val + 1 → z i = true)

private theorem paddedBit_decide_ge {l : ℕ} {hi : ℕ} (hhi0 : 0 < hi) (hhi : hi ≤ l + 1)
    (k : Fin (l + 2)) :
    paddedBit (fun i : Fin l => decide (hi ≤ i.val + 1)) k = decide (hi ≤ k.val) := by
  unfold paddedBit
  split_ifs with h0 hl
  · rw [h0]; simp [Nat.not_le.2 hhi0]
  · simp only [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
  · have hk : k.val = l + 1 := by omega
    rw [hk]; simp [hhi]

private theorem paddedBit_decide_gt {l : ℕ} {lo : ℕ} (hlo : lo < l + 1) (k : Fin (l + 2)) :
    paddedBit (fun i : Fin l => decide (lo < i.val + 1)) k = decide (lo < k.val) := by
  unfold paddedBit
  split_ifs with h0 hl
  · rw [h0]; simp
  · simp only [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
  · have hk : k.val = l + 1 := by omega
    rw [hk]; simp [hlo]

private theorem interval_le_two_pow_depth {l : ℕ} :
    ∀ (t : DecisionTree (Fin l) (Fin (l + 1))) (lo hi : ℕ),
      lo < hi → hi ≤ l + 1 →
      (∀ z : Fin l → Bool, AgreeInterval lo hi z → FindChange l z (t.eval z)) →
      hi - lo ≤ 2 ^ t.depth
  | .leaf j, lo, hi, hlo, hhi, ht => by
    let zLo : Fin l → Bool := fun i => decide (hi ≤ i.val + 1)
    let zHi : Fin l → Bool := fun i => decide (lo < i.val + 1)
    have hAgreeLo : AgreeInterval lo hi zLo := fun i =>
      ⟨fun h => by dsimp only [zLo]; exact decide_eq_false (by omega),
       fun h => by dsimp only [zLo]; exact decide_eq_true h⟩
    have hAgreeHi : AgreeInterval lo hi zHi := fun i =>
      ⟨fun h => by dsimp only [zHi]; exact decide_eq_false (by omega),
       fun h => by dsimp only [zHi]; exact decide_eq_true (by omega)⟩
    have hLo := ht zLo hAgreeLo
    have hHi := ht zHi hAgreeHi
    simp only [DecisionTree.eval_leaf, FindChange] at hLo hHi
    rw [paddedBit_decide_ge (by omega) hhi, paddedBit_decide_ge (by omega) hhi] at hLo
    rw [paddedBit_decide_gt (by omega), paddedBit_decide_gt (by omega)] at hHi
    simp only [Fin.val_castSucc, Fin.val_succ] at hLo hHi
    have hjHi : j.val + 1 = hi := by
      by_contra hne
      have hiff : (hi ≤ j.val) ↔ (hi ≤ j.val + 1) := by omega
      exact hLo (by simp [hiff])
    have hjLo : j.val = lo := by
      by_contra hne
      have hiff : (lo < j.val) ↔ (lo < j.val + 1) := by omega
      exact hHi (by simp [hiff])
    simp only [DecisionTree.depth_leaf, pow_zero]
    omega
  | .node i t₀ t₁, lo, hi, hlo, hhi, ht => by
    simp only [DecisionTree.depth_node]
    by_cases hle : i.val + 1 ≤ lo
    · have ht₀ : ∀ z, AgreeInterval lo hi z → FindChange l z (t₀.eval z) := fun z hz => by
        have hzi : z i = false := (hz i).1 hle
        simpa [DecisionTree.eval_node, hzi] using ht z hz
      exact (interval_le_two_pow_depth t₀ lo hi hlo hhi ht₀).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    · by_cases hge : hi ≤ i.val + 1
      · have ht₁ : ∀ z, AgreeInterval lo hi z → FindChange l z (t₁.eval z) := fun z hz => by
          have hzi : z i = true := (hz i).2 hge
          simpa [DecisionTree.eval_node, hzi] using ht z hz
        exact (interval_le_two_pow_depth t₁ lo hi hlo hhi ht₁).trans
          (Nat.pow_le_pow_right (by decide) (by omega))
      · by_cases hmid : hi - (i.val + 1) ≤ (i.val + 1) - lo
        · have ht₁ : ∀ z, AgreeInterval lo (i.val + 1) z → FindChange l z (t₁.eval z) :=
            fun z hz => by
              have hz' : AgreeInterval lo hi z := fun k =>
                ⟨(hz k).1, fun hk => (hz k).2 (by omega)⟩
              have hzi : z i = true := (hz i).2 le_rfl
              simpa [DecisionTree.eval_node, hzi] using ht z hz'
          have hsub := interval_le_two_pow_depth t₁ lo (i.val + 1) (by omega) (by omega) ht₁
          have hpow : 2 * 2 ^ t₁.depth ≤ 2 ^ (max t₀.depth t₁.depth + 1) := by
            rw [pow_succ']
            exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
          omega
        · have ht₀ : ∀ z, AgreeInterval (i.val + 1) hi z → FindChange l z (t₀.eval z) :=
            fun z hz => by
              have hz' : AgreeInterval lo hi z := fun k =>
                ⟨fun hk => (hz k).1 (by omega), (hz k).2⟩
              have hzi : z i = false := (hz i).1 le_rfl
              simpa [DecisionTree.eval_node, hzi] using ht z hz'
          have hsub := interval_le_two_pow_depth t₀ (i.val + 1) hi (by omega) hhi ht₀
          have hpow : 2 * 2 ^ t₀.depth ≤ 2 ^ (max t₀.depth t₁.depth + 1) := by
            rw [pow_succ']
            exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
          omega

/-- Any decision tree solving `FindChange l` has depth at least `⌈log₂ (l + 1)⌉`. -/
theorem clog_le_depth_of_solves_findChange (l : ℕ)
    (t : DecisionTree (Fin l) (Fin (l + 1)))
    (ht : ∀ z : Fin l → Bool, FindChange l z (t.eval z)) :
    Nat.clog 2 (l + 1) ≤ t.depth := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have h := interval_le_two_pow_depth t 0 (l + 1) (Nat.succ_pos l) le_rfl (fun z _ => ht z)
  simpa using h

/-! ### Part 2: Discrepancy lifting for `FindChange l ∘ IP_b` -/

private theorem discrepancy_dotProduct_le_rpow (b : ℕ) :
    discrepancy (Cslib.Probability.PMF.uniformOfFintype (BitString b × BitString b))
      (fun x y : BitString b => x ⬝ᵥ y) ≤ ((2 : ℝ) ^ b) ^ (-(1 / 2 : ℝ)) := by
  have hsq := discrepancy_dotProduct_sq_mul_two_pow_le b
  have hd0 : 0 ≤ discrepancy
      (Cslib.Probability.PMF.uniformOfFintype (BitString b × BitString b))
      (fun x y : BitString b => x ⬝ᵥ y) := discrepancy_nonneg
  have hrhs0 : 0 ≤ ((2 : ℝ) ^ b) ^ (-(1 / 2 : ℝ)) := by positivity
  have hrhs_sq : (((2 : ℝ) ^ b) ^ (-(1 / 2 : ℝ))) ^ 2 = ((2 : ℝ) ^ b)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg_one]
  refine (sq_le_sq₀ hd0 hrhs0).1 ?_
  rw [hrhs_sq, ← one_div, le_div_iff₀ (by positivity)]
  exact hsq

/-- Any deterministic protocol solving `FindChange l` composed with the `b`-bit inner-product
gadget satisfies `Nat.clog 2 (l + 1) * b ≤ 768 * p.depth`, provided `2 ≤ l` and
`l ^ 2048 ≤ 2 ^ b`. -/
theorem clog_mul_bits_le_depth_of_solves_findChange_dotProduct {l b : ℕ}
    (hl : 2 ≤ l) (hb : l ^ 2048 ≤ 2 ^ b)
    (p : Communication.Protocol (Fin l → BitString b) (Fin l → BitString b) (Fin (l + 1)))
    (hp : ∀ x y, FindChange l (fun i => x i ⬝ᵥ y i) (p.run x y)) :
    Nat.clog 2 (l + 1) * b ≤ 768 * p.depth := by
  obtain ⟨t, ht, hcost⟩ := Lifting.exists_decisionTree_bitString
    (k := 1) (η := 1 / 2) le_rfl (by norm_num) hl (by simpa using hb)
    (fun x y : BitString b => x ⬝ᵥ y) (discrepancy_dotProduct_le_rpow b)
    (FindChange l) p hp
  have hdt := clog_le_depth_of_solves_findChange l t ht
  have hmul : Nat.clog 2 (l + 1) * b ≤ t.depth * b := Nat.mul_le_mul_right b hdt
  simpa using hmul.trans hcost

end Cslib.Circuits.Monotone
