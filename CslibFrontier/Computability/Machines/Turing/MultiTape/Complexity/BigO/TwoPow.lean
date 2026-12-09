/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Exponential
import CslibFrontier.Tactic.NatBound

/-!
# Exponentials of polynomial-time exponents

For an exponent `L x` computable in unary in polynomial time, `2 ^ L x` is computable in unary
within time `O(2 ^ |x| + 4 ^ L x)` and space `O(2 ^ |x| + 2 ^ L x)`
(`Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO_unary_two_pow`): compute `L x`,
then double `L x` times (`Turing.MultiTapeTM.ComputableInO.unary_two_pow`). The polynomial cost
of computing the exponent is absorbed by `2 ^ |x|`
(`Turing.MultiTapeTM.PolyBounded.exists_le_mul_two_pow`).

*Padding.* If `f` is polynomial-time on pairs `(a, N)` with `N` in unary, then
`a ↦ f (a, 2 ^ ν a)` is computable within time and space `C 2 ^ (D ν a) (|a| + 1) ^ D`, for an
exponent `ν` computable in unary in polynomial time
(`Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO_pad`). This turns a polynomial-time
algorithm on padded inputs into a `2 ^ O(ν a)`-time algorithm on the original input.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO_unary_two_pow`: `2 ^ L x` in
  unary within exponential time and space.
* `Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO_pad`: polynomial time on inputs
  padded by `2 ^ ν a` gives time and space `2 ^ O(ν a)` times a polynomial in `|a|`.
-/

public section

namespace Turing.MultiTapeTM

/-- **`2 ^ L x` in unary**, for an exponent `L x` computable in unary in polynomial time, within
time `O(2 ^ |x| + 4 ^ L x)` and space `O(2 ^ |x| + 2 ^ L x)`. -/
theorem ComputableInPolyTime.exists_computableInO_unary_two_pow {α : Type} {enc : α ↪ List Bool}
    {L : α → ℕ} (hL : ComputableInPolyTime L enc encUnary) :
    ∃ C, ComputableInO (fun x => 2 ^ L x) enc encUnary
      (fun x => C * 2 ^ (enc x).length + 4 ^ L x) (fun x => C * 2 ^ (enc x).length + 2 ^ L x) := by
  obtain ⟨T, S, hT, hS, h⟩ := hL.exists_computableInO
  obtain ⟨C₁, hC₁⟩ := hT.exists_le_mul_two_pow
  obtain ⟨C₂, hC₂⟩ := hS.exists_le_mul_two_pow
  refine ⟨C₁ + C₂, (ComputableInO.unary_two_pow.comp h).mono_le (fun x => ?_) fun x => ?_⟩
  · have := hC₁ x
    have : (L x + 1) * 2 ^ L x ≤ 4 ^ L x := by
      nat_bound [Nat.succ_le_of_lt (L x).lt_two_pow_self]
    rw [Nat.add_mul C₁ C₂]
    omega
  · have := hC₂ x
    rw [Nat.add_mul C₁ C₂]
    omega

/-- The arithmetic of padding: with `P = 2 ^ n * (L + 1)`, the cost of writing the padding and of
two computations within `c₁ (L + 1) ^ d₁` and `c₂ (|padded| + 1) ^ d₂` is `O(P ^ D)`. -/
private theorem pad_bound_le {L n t₁ e t₂ c₁ d₁ c₂ d₂ D : ℕ}
    (ht₁ : t₁ ≤ c₁ * (L + 1) ^ d₁) (he : e ≤ (n + 1) * 2 ^ n)
    (ht₂ : t₂ ≤ c₂ * (2 * L + 1 + 2 ^ n + 1) ^ d₂) (hd₁ : d₁ ≤ D) (hd₂ : d₂ ≤ D)
    (hD : 2 ≤ D) :
    L + (t₁ + e) + t₂ ≤ (2 + c₁ + c₂ * 4 ^ D) * 2 ^ (D * n) * (L + 1) ^ D := by
  have hL : L ≤ 2 ^ (D * n) * (L + 1) ^ D := by nat_bound
  have he' : e ≤ 2 ^ (D * n) * (L + 1) ^ D := by
    have hn : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt n.lt_two_pow_self
    nat_bound
  have ht₁' : t₁ ≤ c₁ * (2 ^ (D * n) * (L + 1) ^ D) := by nat_bound
  have hpad : 2 * L + 1 + 2 ^ n + 1 ≤ 4 * (2 ^ n * (L + 1)) := by
    have h1 : L + 1 ≤ 2 ^ n * (L + 1) := by nat_bound
    have h2 : 2 ^ n ≤ 2 ^ n * (L + 1) := by nat_bound
    omega
  have ht₂' : t₂ ≤ c₂ * 4 ^ D * (2 ^ (D * n) * (L + 1) ^ D) := by nat_bound
  have hsum : L + (t₁ + e) + t₂ ≤ (2 + c₁ + c₂ * 4 ^ D) * (2 ^ (D * n) * (L + 1) ^ D) := by
    nat_bound
  exact hsum.trans_eq (Nat.mul_assoc ..).symm

/-- **Polynomial time on padded inputs.** If `f` is polynomial-time on pairs `(a, N)` with `N` in
unary, then `a ↦ f (a, 2 ^ ν a)` is computable within time and space `C 2 ^ (D ν a) (|a| + 1) ^ D`,
for an exponent `ν` computable in unary in polynomial time: write the padding `2 ^ ν a` in unary,
then run `f`. -/
theorem ComputableInPolyTime.exists_computableInO_pad {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α × ℕ → β} {ν : α → ℕ}
    (hf : ComputableInPolyTime f (encProd encIn encUnary) encOut)
    (hν : ComputableInPolyTime ν encIn encUnary) :
    ∃ C D : ℕ, ComputableInO (fun a => f (a, 2 ^ ν a)) encIn encOut
      (fun a => C * 2 ^ (D * ν a) * ((encIn a).length + 1) ^ D)
      (fun a => C * 2 ^ (D * ν a) * ((encIn a).length + 1) ^ D) := by
  obtain ⟨Tν, Sν, hTν, hSν, hνO⟩ := hν.exists_computableInO
  obtain ⟨Tf, Sf, hTf, hSf, hfO⟩ := hf.exists_computableInO
  obtain ⟨c₁, d₁, h₁⟩ := hTν.exists_le
  obtain ⟨c₁', d₁', h₁'⟩ := hSν.exists_le
  obtain ⟨c₂, d₂, h₂⟩ := hTf.exists_le
  obtain ⟨c₂', d₂', h₂'⟩ := hSf.exists_le
  have hpad := (ComputableInO.of_eq (f := fun a : α => a) (encMid := encIn) fun _ => rfl).prod
    (ComputableInO.unary_two_pow.comp hνO)
  have hcomp := hfO.comp hpad
  set D := d₁ + d₁' + d₂ + d₂' + 2
  have hlen (a : α) : (encProd encIn encUnary (a, 2 ^ ν a)).length + 1 =
      2 * (encIn a).length + 1 + 2 ^ ν a + 1 := by
    simp only [length_encProd, encUnary_apply, List.length_replicate]
  refine ⟨(2 + c₁ + c₂ * 4 ^ D) + (2 + c₁' + c₂' * 4 ^ D), D,
    hcomp.mono_le (fun a => ?_) fun a => ?_⟩
  · have := pad_bound_le (L := (encIn a).length) (n := ν a) (D := D) (e := (ν a + 1) * 2 ^ ν a)
      (h₁ a) le_rfl (hlen a ▸ h₂ (a, 2 ^ ν a)) (by omega) (by omega) (by omega)
    exact this.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  · have := pad_bound_le (L := (encIn a).length) (n := ν a) (D := D) (e := 2 ^ ν a)
      (h₁' a) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (hlen a ▸ h₂' (a, 2 ^ ν a))
      (by omega) (by omega) (by omega)
    exact this.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))

end Turing.MultiTapeTM
