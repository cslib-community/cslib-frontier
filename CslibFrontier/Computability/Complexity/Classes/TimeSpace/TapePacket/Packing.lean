/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.TapePacket.Register
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand

/-!
# Loading a tape packet one bit at a time

A packet may have several slots for the same physical cell. Each slot gets a distinct
digit and bit-position pair. The loader calls a translation for each slot, targeting
its digit with the corresponding place weight. Its specification permits arbitrary
initial contents in all three registers.

## Main definitions

* `Layout` specifies the grid embedding and the contribution of each bit.
* `Layout.prime` uses ordinary binary place values in a prime field.
* `pack` gives the zero-padded grid word for an arbitrary assignment of slots.

## Main results

* `exists_prime_nodes` bounds the modulus needed for the digit grid and unmasking nodes.
* `load_adds` proves that the sequence of bit translations adds the packed word
  and restores both scratch registers.
-/

public section

namespace Cslib.TapePacket

variable {F I : Type*} [Field F] {m w : ℕ}

/-- Field-valued encoding of one binary digit, linear in its individual bit values. -/
structure Layout (F : Type*) [Field F] (w : ℕ) where
  /-- Distinct digit values have distinct field encodings. -/
  grid : (Fin w → Bool) ↪ F
  /-- Scalar for inserting one bit into its digit. -/
  weight : Fin w → F
  /-- Summing contributions recovers the encoding, including the all-zero digit. -/
  expand : ∀ a, grid a = ∑ l, weight l * (if a l then 1 else 0)

/-- Least-significant bit first, with no modular wraparound on the grid. -/
@[expose] def Layout.prime {p : ℕ} [Fact p.Prime] (hp : 2 ^ w ≤ p) : Layout (ZMod p) w where
  grid :=
    { toFun := fun a => ((BitString.equivFin w a).val : ZMod p)
      inj' := by
        intro a b h
        have he := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt ((BitString.equivFin w a).isLt.trans_le hp),
          ZMod.val_natCast_of_lt ((BitString.equivFin w b).isLt.trans_le hp)] at he
        exact (BitString.equivFin w).injective (Fin.ext he) }
  weight l := 2 ^ l.val
  expand a := by
    simp only [Function.Embedding.coeFn_mk, BitString.val_equivFin_eq_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    cases a l <;> simp

/-- A prime field fits the binary grid with more distinct nonzero nodes than
the degree bound for the extension in `m` digits. This also covers zero digits and width zero. -/
theorem exists_prime_nodes (m w : ℕ) :
    ∃ p : ℕ, Fact p.Prime ∧ 2 ^ w ≤ p ∧ p ≤ 2 * (m + 2) * 2 ^ w ∧
      Nonempty (Fin (m * (2 ^ w - 1) + 1) ↪ (ZMod p)ˣ) := by
  have hw := Nat.two_pow_pos w
  have hn : 2 ^ w ≤ (m + 2) * 2 ^ w := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul ((m + 2) * 2 ^ w)
    (hw.trans_le hn).ne'
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, this, hn.trans hlo.le, ?_, Function.Embedding.nonempty_of_card_le ?_⟩
  · rwa [Nat.mul_assoc]
  · rw [Fintype.card_fin, Fintype.card_units, ZMod.card]
    rw [Nat.add_mul] at hlo
    have := Nat.mul_le_mul_left m (Nat.sub_le (2 ^ w) 1)
    omega

/-- Flatten the destination, history and packet in that order. Each field element is stored
by its canonical representative in `v` bits, least significant bit first. -/
@[expose] def Bank.bits {m p v : ℕ} [NeZero p] (hp : p ≤ 2 ^ v) :
    Bank (ZMod p) m ↪ (Fin (3 * m * v) → Bool) :=
  let rows : Bank (ZMod p) m ↪ (Fin 3 → Fin m → ZMod p) :=
    ⟨fun r i => if i = 0 then r.dst else if i = 1 then r.hist else r.pkt, by
      rintro ⟨a, b, c⟩ ⟨x, y, z⟩ h
      have ha : a = x := congrFun h 0
      have hb : b = y := congrFun h 1
      have hc : c = z := congrFun h 2
      rw [ha, hb, hc]⟩
  let residue : ZMod p ↪ Fin (2 ^ v) :=
    ⟨fun x => ⟨x.val, x.val_lt.trans_le hp⟩,
      fun _ _ h => ZMod.val_injective p (congrArg Fin.val h)⟩
  let digit := residue.trans (BitString.equivFin v).symm.toEmbedding
  rows.trans <| (Equiv.curry _ _ _).symm.toEmbedding.trans <|
    (Equiv.piCongrLeft' (fun _ => ZMod p) finProdFinEquiv).toEmbedding.trans <|
    digit.arrowCongrRight.trans <| (Equiv.curry _ _ _).symm.toEmbedding.trans <|
    (Equiv.piCongrLeft' (fun _ => Bool) finProdFinEquiv).toEmbedding

/-- Write a bit into a single digit, with zero contribution elsewhere. -/
@[expose] def bitAt (j : Fin m) (b : Bool) : Fin m → F :=
  fun i => if i = j then (if b then 1 else 0) else 0

/-- Place the packet bits in the assigned positions and pad unassigned positions with zero. -/
noncomputable def pack (slot : I ↪ Fin m × Fin w) (x : I → Bool) : Fin m → Fin w → Bool :=
  fun j l => Function.extend slot x (fun _ => false) (j, l)

@[simp] theorem pack_apply (slot : I ↪ Fin m × Fin w) (x : I → Bool) (i : I) :
    pack slot x (slot i).1 (slot i).2 = x i :=
  slot.injective.extend_apply x (fun _ => false) i

variable [Fintype I]

private theorem sum_slot (L : Layout F w) (slot : I ↪ Fin m × Fin w)
    (x : I → Bool) (j : Fin m) :
    ∑ i, L.weight (slot i).2 * bitAt (slot i).1 (x i) j = L.grid (pack slot x j) := by
  let g := fun p : Fin m × Fin w =>
    L.weight p.2 * bitAt p.1 (pack slot x p.1 p.2) j
  refine (Fintype.sum_of_injective slot slot.injective _ g ?_ ?_).trans ?_
  · intro p hp
    simp [g, bitAt, pack, Function.extend_apply' x (fun _ => false) p hp]
  · intro i
    simp only [g, pack_apply]
  · rw [L.expand, Fintype.sum_prod_type_right]
    simp only [g, bitAt, mul_ite, mul_zero, Fintype.sum_ite_eq]

/-- Run the cell translations successively, passing each its destination digit and
the scalar multiplied by its bit weight. -/
noncomputable def load (L : Layout F w) (slot : I ↪ Fin m × Fin w)
    (cell : I → Fin m → F → Bank F m → Bank F m) : F → Bank F m → Bank F m :=
  accumulate fun i c => cell i (slot i).1 (c * L.weight (slot i).2)

/-- Loading a packet adds its packed encoding to the target, preserving both other
registers. Bit translations are invoked separately even when two slots read the same site. -/
theorem load_adds (L : Layout F w) (slot : I ↪ Fin m × Fin w)
    {cell : I → Fin m → F → Bank F m → Bank F m} {x : I → Bool}
    (hc : ∀ i, Adds (cell i (slot i).1) (bitAt (slot i).1 (x i))) :
    Adds (load L slot cell) (fun j => L.grid (pack slot x j)) := by
  simp only [← sum_slot L slot x]
  refine Adds.fold (v := fun i j => L.weight (slot i).2 * bitAt (slot i).1 (x i) j) ?_
  exact fun i => (hc i).scale (L.weight (slot i).2)

end Cslib.TapePacket
