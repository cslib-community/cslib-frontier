/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Reader.Cert.Residue
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.GetD
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# The weights of table entries within linear work space

The weight `Cslib.TreeEval.Reader.weight p ℓ k x y`, the product of `x j` or `1 - x j` over the low
bits of `k` and the same over its high bits for `y`, is computable within work space
linear in the lengths of its encoded arguments and in `ℓ`. Its products are taken over a counter
rather than a list of indices, and they stay short: below `p`, or, for `p = 0`, no longer than the
registers together.

## Main results

* `Cslib.TreeEval.Reader.weight_inSpace`: the weight.
-/

@[expose] public section

namespace Cslib.TreeEval

namespace Reader

open Turing MultiTapeTM ComputableInSpace

/-! ### Half of a weight, over a counter -/

/-- A factor of half of a weight, on `((p, k, o), x)` and the counter and product `(j, a)`. -/
private def halfStep (s : ((ℕ × ℕ × ℕ) × List ℕ) × ℕ × ℕ) : ((ℕ × ℕ × ℕ) × List ℕ) × ℕ × ℕ :=
  (s.1, s.2.1 + 1, mulMod s.1.1.1 s.2.2
    (chi s.1.1.1 (s.1.1.2.1.testBit (s.1.1.2.2 + s.2.1)) (s.1.2.getD s.2.1 0)))

private theorem iterate_halfStep (p k o : ℕ) (x : List ℕ) (a : ℕ) (n : ℕ) :
    halfStep^[n] (((p, k, o), x), 0, a) = (((p, k, o), x), n, (List.range n).foldl
      (fun a j => mulMod p a (chi p (k.testBit (o + j)) (x.getD j 0))) a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, List.range_succ, List.foldl_append]
    rfl

private theorem length_chi_le (p : ℕ) (b : Bool) (x : ℕ) :
    (encNat (chi p b x)).length ≤ (encNat p).length + (encNat x).length + 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · cases b <;> simp [chi, addMod, negMod]
  · have := length_encNat_mono
      (show chi p b x ≤ p by cases b <;> exact (Nat.mod_lt _ hp).le)
    omega

private theorem sum_length_getD_le (x : List ℕ) (j : ℕ) :
    ∑ i ∈ Finset.range j, (encNat (x.getD i 0)).length ≤ (encList encNat x).length := by
  induction x generalizing j with
  | nil => simp
  | cons a x ih =>
    rcases j with _ | j
    · simp
    · have := ih j
      simp only [Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero,
        length_encList, List.map_cons, List.sum_cons] at this ⊢
      omega

/-- For `p = 0`, the products of half of a weight are no longer than their factors together. -/
private theorem length_halfStep_zero_le (k o : ℕ) (x : List ℕ) (j : ℕ) :
    (encNat (halfStep^[j] (((0, k, o), x), 0, 1 % 0)).2.2).length ≤
      ∑ i ∈ Finset.range j, ((encNat (x.getD i 0)).length + 1) + 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Finset.sum_range_succ]
    have h₁ := length_encNat_mul_le (halfStep^[j] (((0, k, o), x), 0, 1 % 0)).2.2
      (chi 0 (k.testBit (o + j)) (x.getD j 0))
    have h₂ := length_chi_le 0 (k.testBit (o + j)) (x.getD j 0)
    rw [iterate_halfStep] at ih h₁ ⊢
    simp only [halfStep, mulMod, Nat.mod_zero] at ih h₁ ⊢
    have h₀ : (encNat 0).length = 0 := rfl
    omega

/-- **The products of half of a weight** are no longer than the prime, the register and the
counter together. -/
private theorem length_halfStep_le (p k o : ℕ) (x : List ℕ) (j : ℕ) :
    (encNat (halfStep^[j] (((p, k, o), x), 0, 1 % p)).2.2).length ≤
      (encNat p).length + (encList encNat x).length + j + 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have h₁ := length_halfStep_zero_le k o x j
    have h₂ := sum_length_getD_le x j
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h₁
    omega
  · rcases j with _ | j
    · have := length_encNat_mono (Nat.mod_le 1 p)
      simp only [Function.iterate_zero, id_eq]
      have h₁ : (encNat 1).length = 1 := rfl
      omega
    · have := length_encNat_mono
        (show (halfStep^[j + 1] (((p, k, o), x), 0, 1 % p)).2.2 ≤ p by
          rw [Function.iterate_succ_apply', iterate_halfStep]
          simp only [halfStep, mulMod]
          exact (Nat.mod_lt _ hp).le)
      omega

/-- The encoding of the states of `halfStep`. -/
private abbrev encHalf : ((ℕ × ℕ × ℕ) × List ℕ) × ℕ × ℕ ↪ List Bool :=
  encProd (encProd encNat3 (encList encNat)) (encProd encNat encNat)

private theorem halfStep_inSpace :
    ComputableInSpace halfStep encHalf encHalf fun s => (encHalf s).length + 1 := by
  have : (fun s => (encHalf s).length) ≼ fun s => (encHalf s).length + 1 :=
    .of_le fun _ => by omega
  space [halfStep, mulMod, chi, addMod, negMod]

/-- The encoding of the arguments of half of a weight. -/
private abbrev encHalfIn : ((ℕ × ℕ × ℕ) × List ℕ) × ℕ ↪ List Bool :=
  encProd (encProd encNat3 (encList encNat)) encNat

/-- **Half of a weight**, from `(((p, k, o), x), n)`. -/
private theorem half_inSpace :
    ComputableInSpace
      (fun h : ((ℕ × ℕ × ℕ) × List ℕ) × ℕ => (halfStep^[h.2] (h.1, 0, 1 % h.1.1.1)).2.2)
      encHalfIn encNat fun h => 256 * ((encHalfIn h).length + h.2 + 1) := by
  have : (fun h => (encHalfIn h).length) ≼ fun h => 64 * ((encHalfIn h).length + h.2 + 1) :=
    .of_le fun _ => by omega
  have hinit : ComputableInSpace (fun h : ((ℕ × ℕ × ℕ) × List ℕ) × ℕ => (h.1, 0, 1 % h.1.1.1))
      encHalfIn encHalf fun h => 64 * ((encHalfIn h).length + h.2 + 1) := by space
  have hlen (h : ((ℕ × ℕ × ℕ) × List ℕ) × ℕ) (j : ℕ) (hj : j ≤ h.2) :
      (encHalf (halfStep^[j] (h.1, 0, 1 % h.1.1.1))).length ≤
        4 * ((encHalfIn h).length + h.2 + 1) := by
    obtain ⟨⟨⟨p, k, o⟩, x⟩, n⟩ := h
    have h₁ := length_halfStep_le p k o x j
    have h₂ : (encNat j).length ≤ n := (length_encNat_le_self j).trans hj
    rw [iterate_halfStep] at h₁ ⊢
    enc_len at h₁ h₂ ⊢
  have h := iterate (n := fun h : ((ℕ × ℕ × ℕ) × List ℕ) × ℕ => h.2) (by space) hinit
    halfStep_inSpace (Q := fun h => 4 * ((encHalfIn h).length + h.2 + 1) + 1)
    (B := fun h => 4 * ((encHalfIn h).length + h.2 + 1))
    (fun h j hj => by have := hlen h j hj; omega) (fun h j hj => hlen h j hj)
  refine (snd' (snd' h)).mono_le fun h => ?_
  enc_len at *

/-- The encoding of the arguments of a weight. -/
abbrev encWeightIn : (ℕ × ℕ × ℕ) × List ℕ × List ℕ ↪ List Bool :=
  encProd encNat3 (encProd (encList encNat) (encList encNat))

/-- **The weight**, `weight p ℓ k x y` from `((p, ℓ, k), x, y)`. -/
theorem weight_inSpace :
    ComputableInSpace (fun w : (ℕ × ℕ × ℕ) × List ℕ × List ℕ =>
        weight w.1.1 w.1.2.1 w.1.2.2 w.2.1 w.2.2)
      encWeightIn encNat fun w => 64 * ((encWeightIn w).length + w.1.2.1 + 1) := by
  have : (fun w => (encWeightIn w).length) ≼ fun w => 64 *
      ((encWeightIn w).length + w.1.2.1 + 1) :=
    .of_le fun _ => by omega
  have hℓle : (fun w : (ℕ × ℕ × ℕ) × List ℕ × List ℕ => w.1.2.1) ≼
      fun w => 64 * ((encWeightIn w).length + w.1.2.1 + 1) := .of_le fun _ => by omega
  have hlo₀ : ComputableInSpace
      (fun w : (ℕ × ℕ × ℕ) × List ℕ × List ℕ => (((w.1.1, w.1.2.2, 0), w.2.1), w.1.2.1))
      encWeightIn encHalfIn fun w => 64 * ((encWeightIn w).length + w.1.2.1 + 1) := by space
  have hhi₀ : ComputableInSpace
      (fun w : (ℕ × ℕ × ℕ) × List ℕ × List ℕ => (((w.1.1, w.1.2.2, w.1.2.1), w.2.2), w.1.2.1))
      encWeightIn encHalfIn fun w => 64 * ((encWeightIn w).length + w.1.2.1 + 1) := by space
  have := budget_comp half_inSpace hlo₀
    (.const_mul 256 (((length_le hlo₀).add hℓle).add (.const 1 _)))
  have := budget_comp half_inSpace hhi₀
    (.const_mul 256 (((length_le hhi₀).add hℓle).add (.const 1 _)))
  exact (by space [mulMod] : ComputableInSpace (fun w : (ℕ × ℕ × ℕ) × List ℕ × List ℕ =>
      mulMod w.1.1 (halfStep^[w.1.2.1] (((w.1.1, w.1.2.2, 0), w.2.1), 0, 1 % w.1.1)).2.2
        (halfStep^[w.1.2.1] (((w.1.1, w.1.2.2, w.1.2.1), w.2.2), 0, 1 % w.1.1)).2.2)
      encWeightIn encNat _).of_enc_eq fun w => by simp only [weight, iterate_halfStep, zero_add]

end Reader

end Cslib.TreeEval
