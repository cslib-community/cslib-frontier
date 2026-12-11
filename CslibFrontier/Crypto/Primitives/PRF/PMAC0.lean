/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.UHF.XorHash
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Probability.HashFamily.Polynomial

/-!
# PMAC0 and its single-block update

[BonehShoup2023], v0.6, §6.11 and Figure 6.9, printed pp. 243–245. PMAC0 applies an inner
function to each masked block, XORs the replies, and applies an outer function. The mask adds
`(j + 1) * k` at zero-based index `j` modulo `p`. Messages are bounded lists of residues.
The construction and update identity apply to any modulus, with the source using a prime.

## Main definitions

* `Cslib.Crypto.PRF.PMAC0Key`: the mask and the two function keys.
* `Cslib.Crypto.PRF.pmac0MaskedBlock`: affine mask on a position-tagged block.
* `Cslib.Crypto.PRF.pmac0`: the tag computed from a bounded message.
* `Cslib.Crypto.PRF.pmac0Update`: the new tag from the old tag and one replacement block.

## Main results

* `Cslib.Crypto.PRF.isUniversalHash_pmac0MaskedBlock`: the affine prehash has collision
  bound `1/p` when the position cap is at most the prime modulus.
* `Cslib.Crypto.PRF.pmac0Update_eq`: the single-block update recovers the tag of the edited
  message when the outer function has a left inverse.
-/

public section

namespace Cslib.Crypto.PRF

/-- PMAC0 key material, with one residue for the positional mask and a key for each function. -/
structure PMAC0Key (p : ℕ) (K₁ K₂ : Type) where
  /-- The mask increment, in the block ring. -/
  mask : ZMod p
  /-- The key for the masked-block function. -/
  inner : K₁
  /-- The key for the digest function. -/
  outer : K₂

variable {p ℓ n : ℕ} {K₁ K₂ Z : Type}

/-- PMAC0's affine prehash from [BonehShoup2023], v0.6, §7.3.3, printed p. 266. The pair
holds a residue and its zero-based position. -/
@[expose] def pmac0MaskedBlock (mask : ZMod p) (block : ZMod p × Fin ℓ) : ZMod p :=
  block.1 + ((block.2.val + 1 : ℕ) : ZMod p) * mask

open Cslib.Probability
open scoped ENNReal

/-- The affine prehash collision bound of [BonehShoup2023], v0.6, §7.3.3, printed p. 266.
When the cap is at most the prime `p`, the one-based position residues are distinct.
The uniform mask is the evaluation point of a two-coefficient polynomial. -/
theorem isUniversalHash_pmac0MaskedBlock {p ℓ : ℕ} [Fact p.Prime] (hcap : ℓ ≤ p) :
    IsUniversalHash (PMF.uniformOfFintype (ZMod p)) (pmac0MaskedBlock (ℓ := ℓ))
      (1 / (p : ℝ≥0∞)) := by
  let encode (block : ZMod p × Fin ℓ) : Fin 2 → ZMod p :=
    Fin.cons (((block.2.val + 1 : ℕ) : ZMod p)) (fun _ : Fin 1 => block.1)
  have hEncode : Function.Injective encode := by
    intro u v h
    have hBlock : u.1 = v.1 := by
      simpa [encode] using congrFun h (1 : Fin 2)
    have hCast : (u.2.val : ZMod p) = (v.2.val : ZMod p) := by
      have hSlope : ((u.2.val + 1 : ℕ) : ZMod p) = ((v.2.val + 1 : ℕ) : ZMod p) := by
        simpa only [encode, Fin.cons_zero] using congrFun h 0
      exact add_right_cancel (by simpa only [Nat.cast_add, Nat.cast_one] using hSlope)
    have hPos : u.2 = v.2 := Fin.ext (by
      simpa only [ZMod.val_cast_of_lt (u.2.isLt.trans_le hcap),
        ZMod.val_cast_of_lt (v.2.isLt.trans_le hcap)] using congrArg ZMod.val hCast)
    exact Prod.ext hBlock hPos
  have hEval : (fun (mask : ZMod p) block => coeffPolyHash mask (encode block)) =
      pmac0MaskedBlock := by
    funext mask block
    simp [coeffPolyHash_two, encode, pmac0MaskedBlock, add_comm]
  have h := (isUniversalHash_coeffPolyHash (F := ZMod p) 2).precompose hEncode
  simpa [hEval, ZMod.card] using h

/-- With a positive query budget and a block cap greater than the positive modulus,
the unordered-pair term for the affine mask is at least one. -/
theorem one_le_pmac0MaskPairTerm_of_modulus_lt_cap {p ℓ Q : ℕ}
    (hp : 0 < p) (hcap : p < ℓ) (hQ : 0 < Q) :
    (1 : ℝ≥0∞) ≤ ((Q * ℓ).choose 2 : ℕ) / p := by
  have hlarge : p + 1 ≤ Q * ℓ :=
    (Nat.succ_le_of_lt hcap).trans (Nat.le_mul_of_pos_left ℓ hQ)
  have hchoose : p ≤ (Q * ℓ).choose 2 := by
    refine le_trans ?_ (Nat.choose_le_choose 2 hlarge)
    rw [Nat.choose_succ_succ' p 1, Nat.choose_one_right]
    exact Nat.le_add_right _ _
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hp.ne')) (Or.inl (by simp)), one_mul]
  exact_mod_cast hchoose

/-- The PMAC0 construction of [BonehShoup2023], v0.6, §6.11 and Figure 6.9. The inner
function evaluates each block plus its one-based mask, and the outer function receives the XOR
of the resulting strings. -/
@[expose] def pmac0 (F₁ : K₁ → ZMod p → BitString n) (F₂ : K₂ → BitString n → Z)
    (key : PMAC0Key p K₁ K₂) (m : {xs : List (ZMod p) // xs.length ≤ ℓ}) : Z :=
  F₂ key.outer (UHF.xorHash (fun block => F₁ key.inner (pmac0MaskedBlock key.mask block)) m)

/-- Update a PMAC0 tag by undoing the outer function, XORing out the old contribution and
XORing in the new one before applying the outer function again. The update uses only the two
blocks at the edited position, the old tag, and the key. -/
@[expose] def pmac0Update (F₁ : K₁ → ZMod p → BitString n) (F₂ : K₂ → BitString n → Z)
    (D : K₂ → Z → BitString n) (key : PMAC0Key p K₁ K₂) (tag : Z)
    (i : Fin ℓ) (oldBlock newBlock : ZMod p) : Z :=
  F₂ key.outer (D key.outer tag + F₁ key.inner (pmac0MaskedBlock key.mask (oldBlock, i)) +
    F₁ key.inner (pmac0MaskedBlock key.mask (newBlock, i)))

/-- The single-block update from [BonehShoup2023], v0.6, §6.11, printed p. 245. If `D` undoes
the outer function under the chosen key, updating a tag equals evaluating PMAC0 on the edited
message. -/
theorem pmac0Update_eq (F₁ : K₁ → ZMod p → BitString n) (F₂ : K₂ → BitString n → Z)
    (D : K₂ → Z → BitString n) (key : PMAC0Key p K₁ K₂)
    (hD : Function.LeftInverse (D key.outer) (F₂ key.outer))
    (m : {xs : List (ZMod p) // xs.length ≤ ℓ}) (i : Fin m.val.length) (newBlock : ZMod p) :
    pmac0Update F₁ F₂ D key (pmac0 F₁ F₂ key m) (i.castLE m.property) m.val[i] newBlock =
      pmac0 (ℓ := ℓ) F₁ F₂ key
        ⟨m.val.set i newBlock, by simpa only [List.length_set] using m.property⟩ := by
  unfold pmac0Update pmac0
  rw [hD, UHF.xorHash_set, BitString.sub_eq_add]
  rfl

end Cslib.Crypto.PRF
