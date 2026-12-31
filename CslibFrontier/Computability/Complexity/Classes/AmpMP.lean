/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ParityP
public import CslibFrontier.Computability.Complexity.Classes.SharpP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Toda.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Amplified middle-bit polynomial time

One counting function and one polynomial-time offset work on pairs of a language input and a
unary padding parameter `m`. For every positive `m`, the membership bit in the count is surrounded
by `m` zero slots on either side. The offset need not place the decision bit at the literal middle
of the binary numeral.

Toda's counting test with `R = 0` has one random string, the empty word. With `K = m + 1`, its
count is already `1` on parity members and `0` on nonmembers modulo `2 ^ (m + 1)`. The manuscript's
proof of Proposition 4.2 instead starts with residues `0` and `-1`, respectively, and adds `1`
before shifting. Here multiplying by `2 ^ m` alone supplies the lower zero slots.

## Main definitions

* `Cslib.Complexity.AmpMP`: the arithmetic form of Definition 4.1.

## Main results

* `Cslib.Complexity.ParityP_subset_AmpMP`: the parity-P half of Proposition 4.2.

## References

* [F. Green, J. Köbler, K. W. Regan, T. Schwentick, J. Torán,
  *The Power of the Middle Bit of a #P Function*][GreenKoblerReganSchwentickToran1995],
  author-hosted manuscript, §4, pp. 9–10.
* [S. Toda, *PP is as hard as the polynomial-time hierarchy*][Toda1991]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

open scoped Classical in
/-- **AmpMP, Definition 4.1 of [Green et al.][GreenKoblerReganSchwentickToran1995].** A single
`#P` function `f` and a single binary-output `FP` offset `u` read `(x, m)` encoded with unary `m`.
For every `m > 0`, bit `u (x, m) + m` is the membership bit. The `m` slots on either side are
zero, the higher block `a` is unrestricted, and the low block `b` fits in `u (x, m)` bits. -/
@[expose] def AmpMP (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ f ∈ SharpP (encProd enc encUnary), ∃ u : α × ℕ → ℕ,
    ComputableInPolyTime u (encProd enc encUnary) encNat ∧
      ∀ x m, 0 < m → ∃ a b : ℕ, b < 2 ^ u (x, m) ∧
        f (x, m) = a * 2 ^ (u (x, m) + 2 * m + 1) +
          (if x ∈ L then 1 else 0) * 2 ^ (u (x, m) + m) + b}

/-- **`⊕P ⊆ AmpMP`**, the parity-P inclusion of Proposition 4.2 in
[Green et al.][GreenKoblerReganSchwentickToran1995]. Apply Toda's counting test with no random
bits, then multiply its count by `2 ^ m`. The offset is zero. -/
theorem ParityP_subset_AmpMP : ParityP enc ⊆ AmpMP enc := by
  classical
  intro L hL
  obtain ⟨p, V, hV, hpar⟩ := mem_ParityP.mp hL
  let Z (x : α) := p.eval (enc x).length
  let W : (α × ℕ) × List Bool → Bool := Function.uncurry fun a w =>
    Toda.countingTest (fun _ z => V (a.1, z)) (a.2 + 1) 0 (Z a.1) w
  let width (a : α × ℕ) := (a.2 + 1) + ((a.2 + 1) + (0 + (a.2 + 1) * Z a.1))
  let F (a : α × ℕ) := acceptCount W a (width a)
  have hW : ComputableInPolyTime W (encProd (encProd enc encUnary) encBits) encBool := by
    have hV' : ComputableInPolyTime (fun a : (α × List Bool) × List Bool => V (a.1.1, a.2))
        (encProd (encProd enc encBits) encBits) encBool := by fun_prop
    refine Toda.computableInPolyTime_countingTest (input := encProd (encProd enc encUnary) encBits)
      (a := fun a => a.1.1)
      (K := fun a => a.1.2 + 1) (R := fun _ => 0) (Z := fun a => Z a.1.1)
      (w := Prod.snd) hV' (by fun_prop) (by fun_prop) (by fun_prop) ?_ (by fun_prop)
    dsimp only [Z]
    fun_prop
  have hF : F ∈ SharpP (encProd enc encUnary) :=
    mem_SharpP_of_polyTime_length (r := width) hW (by
      dsimp only [width, Z]
      fun_prop)
  have hshift : (fun a : α × ℕ => 2 ^ a.2) ∈ SharpP (encProd enc encUnary) :=
    mem_SharpP_of_polyTime (ComputableInPolyTime.binary_two_pow.comp (.snd enc encUnary))
  refine ⟨F * (fun a => 2 ^ a.2), SharpP.mul_mem hF hshift, fun _ => 0, by fun_prop,
    fun x m _ => ?_⟩
  have hmod : F (x, m) % 2 ^ (m + 1) = if x ∈ L then 1 else 0 := by
    have h := Toda.cast_card_filter_countingTest (fun _ z => V (x, z)) (m + 1) 0 (Z x)
    change (F (x, m) : ZMod (2 ^ (m + 1))) =
      ((Finset.univ.filter fun _ : Fin 0 → Bool => Odd (acceptCount V x (Z x))).card : ZMod _) at h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast] at hval
    have hone : (1 : ℕ) < 2 ^ (m + 1) := one_lt_pow₀ (by decide) (Nat.succ_ne_zero m)
    by_cases hx : x ∈ L
    · have hodd : Odd (acceptCount V x (Z x)) := (hpar x).mp hx
      simpa [hx, hodd, Nat.mod_eq_of_lt hone] using hval
    · have heven : ¬ Odd (acceptCount V x (Z x)) := mt (hpar x).mpr hx
      simpa [hx, heven] using hval
  refine ⟨F (x, m) / 2 ^ (m + 1), 0, Nat.zero_lt_one, ?_⟩
  simp only [Pi.mul_apply, Nat.zero_add, Nat.add_zero]
  rw [show 2 * m + 1 = m + 1 + m by omega, pow_add 2 (m + 1) m,
    ← Nat.mul_assoc (F (x, m) / 2 ^ (m + 1)), ← add_mul, ← hmod, Nat.div_add_mod']

-- With offset one, both the high and low blocks can be nonzero for both decisions.
private example : {x : Bool | x = true} ∈ AmpMP encBool := by
  let f (a : Bool × ℕ) := 2 ^ (1 + 2 * a.2 + 1) + a.1.toNat * 2 ^ (1 + a.2) + 1
  have hbit : ComputableInPolyTime Bool.toNat encBool encNat := .of_finite _
  have hf : ComputableInPolyTime f (encProd encBool encUnary) encNat := by
    dsimp only [f]
    fun_prop
  refine ⟨f, mem_SharpP_of_polyTime hf, fun _ => 1, by fun_prop,
    fun x m _ => ⟨1, 1, Nat.lt_succ_self 1, ?_⟩⟩
  cases x <;> simp [f]

end Cslib.Complexity
