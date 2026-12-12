/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Occupation
public import CslibFrontier.Computability.QueryComplexity.Quantum.XorOracle

/-!
# XOR queries to a table are local

A coherent query to a table `T : (x : X) → V x` is the XOR oracle gate `|s, y⟩ ↦ |s, y ⊕ f T s⟩`
(`Cslib.Quantum.xorGate`) of a function `f T : {0,1}^a → {0,1}^b` read off the table. Usually the
query string `s` is first decoded to an address `addr s : Option X`, and the answer depends on the
table only through the value at that address: `f T s` depends on `T` only through `T x` when
`addr s = some x`, and not at all when `addr s = none`.

Such a query is a local Kraus family (`Cslib.Quantum.PurifiedOracle.IsLocalKraus`) with a single
Kraus element, the gate itself, and with the address projectors `addrProj addr o`, the diagonal
projectors onto the basis strings whose query part decodes to `o` (`isLocalKraus_xorGate`). The
gate is a permutation matrix, so it is unitary, and it commutes with the address projectors since
it does not change the query part of a basis string.

The common case is a decoder `dec`, an encoder `enc x : V x → {0,1}^b` and a default `d` for the
strings that code no address: `f T s = enc x (T x)` if `dec s = some x`, and `d s` otherwise
(`isLocalKraus_xorGate_decode`).

This is locality at the level of the gate, on its own `a + b` wires. Placing the gate on wires of a
larger register is a separate step.

## Main definitions

* `Cslib.Quantum.PurifiedOracle.addrProj`: the projector onto the basis strings whose query part
  decodes to a given address.

## Main results

* `Cslib.Quantum.PurifiedOracle.isLocalKraus_xorGate`: an XOR query that reads only the decoded
  address is a local Kraus family.
* `Cslib.Quantum.PurifiedOracle.isLocalKraus_xorGate_decode`: the case of a decoder and an encoder.
-/

@[expose] public section

namespace Cslib.Quantum.PurifiedOracle

open Matrix Finset Function TableRegister

variable {X : Type} {V : X → Type} {a b : ℕ}

/-! ### Address projectors -/

section AddrProj

variable [DecidableEq X]

/-- The **address projector**: the diagonal projector on `a + b` wires onto the basis strings `z`
whose query part decodes to `o`, `addr (BitString.fstBits z) = o`. -/
def addrProj (addr : (Fin a → Bool) → Option X) (o : Option X) :
    Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ :=
  diagonal fun z => if addr (BitString.fstBits z) = o then 1 else 0

variable (addr : (Fin a → Bool) → Option X)

theorem addrProj_apply (o : Option X) (y z : Fin (a + b) → Bool) :
    addrProj (b := b) addr o y z =
      if y = z then (if addr (BitString.fstBits y) = o then 1 else 0) else 0 :=
  by rw [addrProj, diagonal_apply]

theorem isHermitian_addrProj (o : Option X) : (addrProj (b := b) addr o).IsHermitian := by
  refine isHermitian_diagonal_of_self_adjoint _ ?_
  rw [IsSelfAdjoint]
  funext z
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem addrProj_mul_self (o : Option X) :
    addrProj (b := b) addr o * addrProj addr o = addrProj addr o := by
  rw [addrProj, diagonal_mul_diagonal]
  congr 1
  funext z
  split_ifs <;> simp

theorem addrProj_mul_of_ne {o o' : Option X} (h : o ≠ o') :
    addrProj (b := b) addr o * addrProj addr o' = 0 := by
  rw [addrProj, addrProj, diagonal_mul_diagonal, ← diagonal_zero]
  congr 1
  funext z
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) h
  all_goals simp

theorem sum_addrProj [Fintype X] : ∑ o, addrProj (b := b) addr o = 1 := by
  ext y z
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [addrProj_apply]
  split_ifs
  · rw [Finset.sum_ite_eq]
    simp
  · simp

/-- **The XOR gate commutes with the address projectors**: it does not change the query part. -/
theorem xorGate_commute_addrProj (f : (Fin a → Bool) → Fin b → Bool) (o : Option X) :
    Commute (xorGate f : Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ)
      (addrProj addr o) := by
  rw [Commute, SemiconjBy]
  ext y z
  rw [addrProj, mul_diagonal, diagonal_mul, xorGate_apply]
  by_cases h : y = xorPerm f z
  · subst h
    rw [fstBits_xorPerm]
    simp
  · simp [h]

/-- On the strings whose query part decodes to `o`, the XOR gate depends on `f` only through its
values there. -/
theorem xorGate_mul_addrProj_eq {f g : (Fin a → Bool) → Fin b → Bool} (o : Option X)
    (h : ∀ s, addr s = o → f s = g s) :
    (xorGate f : Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ) * addrProj addr o =
      (xorGate g : Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ) * addrProj addr o := by
  ext y z
  rw [addrProj, mul_diagonal, mul_diagonal]
  split_ifs with hz
  · rw [xorGate_apply, xorGate_apply, xorPerm_eq_of_eq (h _ hz)]
  · simp

end AddrProj

/-! ### Locality of XOR queries -/

variable [Fintype X] [DecidableEq X]

/-- **An XOR query that reads only the decoded address is local.** If `f T s` depends on the table
only through `T x` when `addr s = some x`, and not at all when `addr s = none`, then the XOR gate of
`f T` is a local Kraus family, with the address projectors of `addr`. -/
theorem isLocalKraus_xorGate (addr : (Fin a → Bool) → Option X)
    (f : Table V → (Fin a → Bool) → Fin b → Bool)
    (hf : ∀ s T T', (∀ x, addr s = some x → T x = T' x) → f T s = f T' s) :
    IsLocalKraus (fun (_ : Unit) T => (xorGate (f T) : Matrix (Fin (a + b) → Bool) _ ℂ))
      (addrProj (b := b) addr) where
  complete T := by
    rw [Fintype.sum_unique, ← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem (xorGate (f T)).property
  isHermitian := isHermitian_addrProj addr
  mul_self := addrProj_mul_self addr
  mul_of_ne _ _ h := addrProj_mul_of_ne addr h
  sum_eq_one := sum_addrProj addr
  commute _ T := xorGate_commute_addrProj addr (f T)
  local_some _ x T T' hT := xorGate_mul_addrProj_eq addr (some x) fun s hs =>
    hf s T T' fun x' hx' => (Option.some_injective _ (hs.symm.trans hx')) ▸ hT
  local_none _ T T' := xorGate_mul_addrProj_eq addr none fun s hs =>
    hf s T T' fun x' hx' => by rw [hs] at hx'; cases hx'

/-- **An XOR query through a decoder and an encoder is local**: if `f T s` is `enc x (T x)` when
`dec s = some x`, and `d s` when `dec s = none`, the XOR gate of `f T` is a local Kraus family, with
the address projectors of `dec`. -/
theorem isLocalKraus_xorGate_decode (dec : (Fin a → Bool) → Option X)
    (enc : (x : X) → V x → Fin b → Bool) (d : (Fin a → Bool) → Fin b → Bool)
    (f : Table V → (Fin a → Bool) → Fin b → Bool)
    (hf : ∀ T s, f T s = match dec s with
      | some x => enc x (T x)
      | none => d s) :
    IsLocalKraus (fun (_ : Unit) T => (xorGate (f T) : Matrix (Fin (a + b) → Bool) _ ℂ))
      (addrProj (b := b) dec) :=
  isLocalKraus_xorGate dec f fun s T T' h => by
    rw [hf, hf]
    cases hs : dec s with
    | none => rfl
    | some x => simp only [h x hs]

end Cslib.Quantum.PurifiedOracle
