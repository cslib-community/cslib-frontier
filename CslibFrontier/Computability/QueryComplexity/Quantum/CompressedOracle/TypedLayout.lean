/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.DenseLayout
public import CslibFrontier.Computability.QueryComplexity.Quantum.XorOracle

/-!
# The compressed database with typed values on qubit wires

`DenseLayout.lean` places the compressed oracle of [Zhandry2019] on qubit wires for the values
`Fin n → Bool`. This file does the same for **typed values**: register `x` holds `Option (V x)`
for a finite nonempty type `V x`, which an injective encoding `enc x : V x ↪ (Fin w → Bool)`
writes into `w` wires. The encoding need not be surjective, so the register's `F` is the one of
`V x` (uniform over `V x`), not the one of `Fin w → Bool`; the abstract database of
`Database.lean` and `Compressed.lean` is already typed, and only the wires are new here.

* **The register layout.** One register is `w + 1` wires, a flag and `w` value wires:
  `typedRegEmbed e` sends `⊥` to `|0…0⟩` and `some v` to the flag `1` followed by `e v`, the bit
  layout `regEmbed w` after `Option.map e`. The database wires `DenseWires X w` carry one register
  per address (`typedDbEmbed enc`).
* **The query.** The value `some v` of register `x` XORs `enc x v` into the `w` output wires, `⊥`
  does nothing, and a control with no address does nothing (`typedXorCtrl`, `typedXorQuery`, an
  instance of `Cslib.Quantum.CompressedOracle.query`). On wires it is `embedOp` of it
  (`typedDenseQuery`), the identity as soon as one register is not in the range of the layout, and
  as a gate on `a + w + |X| (w + 1)` wires it is `typedQueryGate`, in the wire order of
  `queryWiresEquiv`. The table side is the XOR oracle gate of `typedTableAnswer enc addr T`.
* **The read.** A read of register `x` is the compressed query of that register into `w` scratch
  wires, XOR of `e v` for `some v` and nothing for `⊥` (`typedScratchXor`, `typedReadReg`), as the
  gate `typedReadGate e` on `w + (w + 1)` wires in the order of `readWiresEquiv`. A scratch outcome
  is decoded to a value by `typedDecode e`, the left inverse of `e`.
* **XOR gates compose**: `xorGate f * xorGate g = xorGate (f + g)` (`Cslib.Quantum.xorGate_mul`).

## Main definitions

* `Cslib.Quantum.CompressedOracle.typedRegEmbed`, `Cslib.Quantum.CompressedOracle.typedDbEmbed`,
  `Cslib.Quantum.CompressedOracle.typedCtrlDbEmbed`: the layout of a typed register and database.
* `Cslib.Quantum.CompressedOracle.typedXorCtrl`, `Cslib.Quantum.CompressedOracle.typedXorQuery`,
  `Cslib.Quantum.CompressedOracle.typedDenseQuery`, `Cslib.Quantum.CompressedOracle.typedQueryGate`:
  the typed query, abstract, on wires and as a gate.
* `Cslib.Quantum.CompressedOracle.typedTableAnswer`: the answers of a typed table.
* `Cslib.Quantum.CompressedOracle.typedScratchXor`, `Cslib.Quantum.CompressedOracle.typedReadEmbed`,
  `Cslib.Quantum.CompressedOracle.typedReadReg`, `Cslib.Quantum.CompressedOracle.typedReadGate`,
  `Cslib.Quantum.CompressedOracle.typedDecode`: the typed read.

## Main results

* `Cslib.Quantum.xorMap_xorMap`, `Cslib.Quantum.xorGate_mul`: XOR gates compose by the pointwise XOR
  of their functions.
* `Cslib.Quantum.CompressedOracle.typedDenseQuery_mem_unitaryGroup`,
  `Cslib.Quantum.CompressedOracle.typedReadReg_mem_unitaryGroup`: the gates are unitary.
* `Cslib.Quantum.CompressedOracle.typedDenseQuery_toEuclideanLin_embedVec`: on the valid wires,
  the dense query is the typed query.
* `Cslib.Quantum.CompressedOracle.typedDecode_apply`: decoding inverts the encoding.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019]
* [J. Don, S. Fehr, C. Majenz, C. Schaffner, *Online-Extractability in the Quantum Random-Oracle
  Model*][DonFehrMajenzSchaffner2022]
-/

@[expose] public section

/-! ### XOR gates compose -/

namespace Cslib.Quantum

variable {a b : ℕ}

/-- **Two XOR permutations compose** to the XOR permutation of the pointwise XOR. -/
theorem xorMap_xorMap (f g : (Fin a → Bool) → Fin b → Bool) (z : Fin (a + b) → Bool) :
    xorMap f (xorMap g z) = xorMap (f + g) z := by
  rw [xorMap, xorInput_xorMap, xorOutput_xorMap, xorMap]
  congr 1
  funext j
  simp only [Pi.add_apply]
  cases xorOutput z j <;> cases f (xorInput z) j <;> cases g (xorInput z) j <;> rfl

/-- **Two XOR oracle gates compose** to the XOR oracle gate of the pointwise XOR of their
functions: `O_f O_g = O_{f ⊕ g}`. -/
theorem xorGate_mul (f g : (Fin a → Bool) → Fin b → Bool) :
    xorGate f * xorGate g = xorGate (f + g) := by
  apply Subtype.ext
  ext y z
  change ((xorGate f : Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ) *
    (xorGate g : Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ)) y z = _
  simp only [Matrix.mul_apply, xorGate_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, xorMap_xorMap]

end Cslib.Quantum

namespace Cslib.Quantum.CompressedOracle

open Matrix
open scoped Kronecker

/-! ### The layout of a typed register -/

section Layout

variable {W : Type*} {w : ℕ}

/-- **The layout of a typed register** `Option W ↪ (Fin (w + 1) → Bool)`, for an encoding
`e : W ↪ (Fin w → Bool)` of the values: `⊥` is `|0…0⟩`, and `some v` is the flag `1` followed by
`e v`. It is the bit layout `regEmbed w` after `Option.map e`. -/
def typedRegEmbed (e : W ↪ (Fin w → Bool)) : Option W ↪ (Fin (w + 1) → Bool) :=
  (Function.Embedding.optionMap e).trans (regEmbed w)

@[simp] theorem typedRegEmbed_none (e : W ↪ (Fin w → Bool)) :
    typedRegEmbed e none = fun _ => false :=
  rfl

theorem typedRegEmbed_some (e : W ↪ (Fin w → Bool)) (v : W) :
    typedRegEmbed e (some v) = regEmbed w (some (e v)) :=
  rfl

/-- The decoding of a value: the left inverse of the encoding, a fixed value off its range. -/
noncomputable def typedDecode [Nonempty W] (e : W ↪ (Fin w → Bool)) (h : Fin w → Bool) : W :=
  Function.invFun e h

@[simp] theorem typedDecode_apply [Nonempty W] (e : W ↪ (Fin w → Bool)) (v : W) :
    typedDecode e (e v) = v :=
  Function.leftInverse_invFun e.injective v

end Layout

section DB

variable {X : Type*} {V : X → Type*} {w : ℕ}

/-- **The layout of a typed database**, one typed register layout per address: `|X| (w + 1)`
wires. -/
def typedDbEmbed (enc : (x : X) → V x ↪ (Fin w → Bool)) : Database V ↪ DenseWires X w :=
  piEmbed fun x => typedRegEmbed (enc x)

@[simp] theorem typedDbEmbed_apply (enc : (x : X) → V x ↪ (Fin w → Bool)) (b : Database V)
    (x : X) : typedDbEmbed enc b x = typedRegEmbed (enc x) (b x) :=
  rfl

variable (D Ctrl : Type*)

/-- The typed database layout, next to a control `Ctrl` and a device `D` that are not touched. -/
def typedCtrlDbEmbed (enc : (x : X) → V x ↪ (Fin w → Bool)) :
    Ctrl × (D × Database V) ↪ Ctrl × (D × DenseWires X w) :=
  (Function.Embedding.refl Ctrl).prodMap
    ((Function.Embedding.refl D).prodMap (typedDbEmbed enc))

@[simp] theorem typedCtrlDbEmbed_apply (enc : (x : X) → V x ↪ (Fin w → Bool))
    (b : Ctrl × (D × Database V)) :
    typedCtrlDbEmbed D Ctrl enc b = (b.1, queryDevice b, typedDbEmbed enc (queryDatabase b)) :=
  rfl

end DB

/-! ### The typed query -/

section Query

variable (R : Type*) [Fintype R] [DecidableEq R] {w : ℕ}

/-- The controlled operator of the typed XOR oracle on the device `(Fin w → Bool) × R`: the value
`some v` XORs `e v` into the `w` output wires, and `⊥` does nothing. -/
noncomputable def typedXorCtrl {W : Type*} (e : W ↪ (Fin w → Bool)) (o : Option W) :
    Matrix ((Fin w → Bool) × R) ((Fin w → Bool) × R) ℂ :=
  o.elim 1 fun v => xorMat (e v) ⊗ₖ (1 : Matrix R R ℂ)

theorem typedXorCtrl_mem_unitaryGroup {W : Type*} (e : W ↪ (Fin w → Bool)) (o : Option W) :
    typedXorCtrl R e o ∈ unitaryGroup ((Fin w → Bool) × R) ℂ := by
  cases o with
  | none => exact one_mem _
  | some v => exact kronecker_mem_unitary (xorMat_mem_unitaryGroup (e v)) (one_mem _)

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {Ctrl : Type*} [Fintype Ctrl] [DecidableEq Ctrl]
  (enc : (x : X) → V x ↪ (Fin w → Bool))

/-- **The typed XOR compressed query** on `Ctrl × (Dev × Database V)`, with
`Dev = (Fin w → Bool) × R` the output wires and every other non-database wire: `query addr C C₀`
with `C c x = typedXorCtrl R (enc x)` and `C₀ c = 1`. -/
noncomputable def typedXorQuery (addr : Ctrl → Option X) :
    Matrix (Ctrl × (((Fin w → Bool) × R) × Database V))
      (Ctrl × (((Fin w → Bool) × R) × Database V)) ℂ :=
  query addr (fun _ x => typedXorCtrl R (enc x)) fun _ => 1

/-- **The typed query on wires**: the typed XOR compressed query on the valid wires, the identity
as soon as one register is not in the range of the layout. -/
noncomputable def typedDenseQuery (addr : Ctrl → Option X) :
    Matrix (Ctrl × (((Fin w → Bool) × R) × DenseWires X w))
      (Ctrl × (((Fin w → Bool) × R) × DenseWires X w)) ℂ :=
  embedOp (typedCtrlDbEmbed ((Fin w → Bool) × R) Ctrl enc) (typedXorQuery R enc addr)

/-- On the valid wires, the typed dense query is the typed XOR compressed query. -/
theorem typedDenseQuery_toEuclideanLin_embedVec (addr : Ctrl → Option X)
    (ψ : EuclideanSpace ℂ (Ctrl × (((Fin w → Bool) × R) × Database V))) :
    (typedDenseQuery R enc addr).toEuclideanLin
        (embedVec (typedCtrlDbEmbed ((Fin w → Bool) × R) Ctrl enc) ψ) =
      embedVec (typedCtrlDbEmbed ((Fin w → Bool) × R) Ctrl enc)
        ((typedXorQuery R enc addr).toEuclideanLin ψ) :=
  blockEmbed_toEuclideanLin_embedVec _ _ ψ

variable [∀ x, Nonempty (V x)]

theorem typedXorQuery_mem_unitaryGroup (addr : Ctrl → Option X) :
    typedXorQuery R enc addr ∈ unitaryGroup (Ctrl × (((Fin w → Bool) × R) × Database V)) ℂ :=
  query_mem_unitaryGroup addr (fun _ x o => typedXorCtrl_mem_unitaryGroup R (enc x) o)
    fun _ => one_mem _

theorem typedDenseQuery_mem_unitaryGroup (addr : Ctrl → Option X) :
    typedDenseQuery R enc addr ∈
      unitaryGroup (Ctrl × (((Fin w → Bool) × R) × DenseWires X w)) ℂ :=
  embedOp_mem_unitaryGroup (typedXorQuery_mem_unitaryGroup R enc addr)

end Query

/-! ### The typed query gate and the table's answers -/

section Gate

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] [∀ x, Nonempty (V x)] {a w : ℕ}

/-- **The typed query gate** on the `a + w + |X| (w + 1)` wires of the address, the output and the
database, in the wire order of `queryWiresEquiv`. -/
noncomputable def typedQueryGate (enc : (x : X) → V x ↪ (Fin w → Bool))
    (addr : (Fin a → Bool) → Option X) : Gate (a + w + Fintype.card X * (w + 1)) :=
  ⟨(typedDenseQuery Unit enc addr).submatrix (queryWiresEquiv X a w) (queryWiresEquiv X a w),
    submatrix_equiv_mem_unitary.mpr (typedDenseQuery_mem_unitaryGroup Unit enc addr)⟩

/-- The typed query gate's matrix is the typed dense query under `queryWiresEquiv`. -/
theorem typedQueryGate_coe (enc : (x : X) → V x ↪ (Fin w → Bool))
    (addr : (Fin a → Bool) → Option X) :
    (typedQueryGate enc addr : Matrix _ _ ℂ) =
      (typedDenseQuery Unit enc addr).submatrix (queryWiresEquiv X a w) (queryWiresEquiv X a w) :=
  rfl

omit [Fintype X] [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]
  [∀ x, Nonempty (V x)] in
/-- **The answers of a typed table** `T` to the address strings: the encoding `enc x (T x)` when
`addr s = some x`, and `0` when there is no address. Its XOR oracle gate is the table's query. -/
def typedTableAnswer (enc : (x : X) → V x ↪ (Fin w → Bool)) (addr : (Fin a → Bool) → Option X)
    (T : (x : X) → V x) : (Fin a → Bool) → Fin w → Bool :=
  fun s => match addr s with
    | some x => enc x (T x)
    | none => fun _ => false

end Gate

/-! ### The typed read -/

section Read

variable {W : Type*} {w : ℕ} (e : W ↪ (Fin w → Bool))

/-- The controlled operator of a typed read on `w` scratch wires: the value `some v` XORs `e v`
into the scratch, and `⊥` writes nothing. -/
noncomputable def typedScratchXor (o : Option W) : Matrix (Fin w → Bool) (Fin w → Bool) ℂ :=
  o.elim 1 fun v => xorMat (e v)

theorem typedScratchXor_mem_unitaryGroup (o : Option W) :
    typedScratchXor e o ∈ unitaryGroup (Fin w → Bool) ℂ := by
  cases o with
  | none => exact one_mem _
  | some v => exact xorMat_mem_unitaryGroup (e v)

/-- The typed read embedding: `w` scratch wires untouched, next to one typed register. -/
def typedReadEmbed : (Fin w → Bool) × Option W ↪ (Fin w → Bool) × (Fin (w + 1) → Bool) :=
  (Function.Embedding.refl _).prodMap (typedRegEmbed e)

variable [Fintype W] [DecidableEq W]

/-- **The typed read gate's operator** on the `w` scratch wires and the `w + 1` wires of one
register: the compressed query of the register into the scratch, the identity off the layout. -/
noncomputable def typedReadReg :
    Matrix ((Fin w → Bool) × (Fin (w + 1) → Bool)) ((Fin w → Bool) × (Fin (w + 1) → Bool)) ℂ :=
  embedOp (typedReadEmbed e) (compressedQuery W (typedScratchXor e))

variable [Nonempty W]

theorem typedReadReg_mem_unitaryGroup :
    typedReadReg e ∈ unitaryGroup ((Fin w → Bool) × (Fin (w + 1) → Bool)) ℂ :=
  embedOp_mem_unitaryGroup (compressedQuery_mem_unitaryGroup (typedScratchXor_mem_unitaryGroup e))

/-- **The typed read gate** on the `w + (w + 1)` wires of the scratch and one register, in the
order of `readWiresEquiv`. -/
noncomputable def typedReadGate : Gate (w + (w + 1)) :=
  ⟨(typedReadReg e).submatrix (readWiresEquiv w) (readWiresEquiv w),
    submatrix_equiv_mem_unitary.mpr (typedReadReg_mem_unitaryGroup e)⟩

/-- The typed read gate's matrix is `typedReadReg` under `readWiresEquiv`. -/
theorem typedReadGate_coe :
    (typedReadGate e : Matrix _ _ ℂ) =
      (typedReadReg e).submatrix (readWiresEquiv w) (readWiresEquiv w) :=
  rfl

end Read

end Cslib.Quantum.CompressedOracle
