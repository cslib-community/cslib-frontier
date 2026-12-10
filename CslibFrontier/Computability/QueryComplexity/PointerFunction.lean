/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Cslib.Computability.QueryComplexity.Measures
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The pointer function and quadratic separations against unambiguous and two-sided certificates

This module defines a total Boolean **pointer function** `pointerFn m` on an `m × (m + 1)` grid of
cells, following the pointer-function framework of Göös, Pitassi, and Watson
[GoosPitassiWatson2018] (ECCC TR15-050, Theorem 5 and Section 2.1) and Ambainis, Balodis, Belovs,
Lee, Santha, and Smotrovs [AmbainisBalodisBelovsLeeSanthaSmotrovs2017] (Section 1.2), and proves:

1. **Quadratic deterministic query lower bound (`m * (m + 3) / 2 ≤ D(pointerFn m)`):**
   Every deterministic decision tree computing `pointerFn m` has depth at least `m * (m + 3) / 2`
   (`Cslib.QueryComplexity.le_complexity_pointerFn`). An adversary maintains a set of alive columns
   and, on the first bit queried in cell `(i, a)` of an alive column `a`, commits the cell to
   `val = true` pointing to a fresh previously eliminated column's `0`-cell while fewer than `k`
   rows of `a` have been touched (where `k` columns have been eliminated so far), and eliminates
   `a` by committing `val = false` only on the `(k + 1)`-th touched row. Thus eliminating `m`
   columns costs `∑_{t=0}^{m-1} (t + 1) = m * (m + 1) / 2` distinct cells, and certifying the last
   surviving column costs `m` more.
2. **Near-linear unambiguous 1-certificate upper bound (`UP₁(pointerFn m) ≤ m * cellBits m + m`):**
   Every `1`-input has a unique valid column (`Cslib.QueryComplexity.isValidCol_unique`), so fixing
   that column's `m` cells and its `m` pointed `0`-bits partitions `pointerFn m ⁻¹(true)` into
   pairwise disjoint subcubes of width at most `m * cellBits m + m`
   (`Cslib.QueryComplexity.unambiguousCertificateComplexityFor_pointerFn_true_le`).
3. **Near-linear two-sided certificate upper bound (`C(pointerFn m) ≤ 2 * (m + 1) * cellBits m`):**
   Every `1`-input is certified by revealing the unique valid column and its `m` pointed `0`-bits;
   every `0`-input is certified by refuting each of the `m + 1` columns in at most `2` cells
   (`Cslib.QueryComplexity.certificateComplexity_pointerFn_le`).
4. **Tight quadratic separations `D = Ω̃(UP₁²)` and `D = Ω̃(C²)`:**
   For every exponent `α > 1 / 2`, there exists `m` with
   `(UP₁(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α`
   (`Cslib.QueryComplexity.exists_unambiguousCertificateComplexityFor_lt_complexity_rpow`,
   [GoosPitassiWatson2018], Theorem 5) and
   `(C(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α`
   (`Cslib.QueryComplexity.exists_certificateComplexity_lt_complexity_rpow`), matching the
   Blum–Impagliazzo / Tardos upper bound `D(f) ≤ C(f)²`.

Unlike the sequential pointer-chain variant of [GoosPitassiWatson2018], Section 2.1 (on a `k × k`
grid with a single special cell in the valid column starting a length-`k - 1` pointer path),
`pointerFn m` uses a direct-pointer (fan-out) variant on an `m × (m + 1)` grid in which the `m`
cells of a valid column point directly to `0`-cells in the `m` distinct other columns. Both variants
have `UP₁ = O(m log m)` and `D = Ω(m²)`, establishing the same asymptotic Theorem 5 separation.

## Main definitions

* `Cslib.QueryComplexity.IsUnambiguousCertificateCover`,
  `Cslib.QueryComplexity.unambiguousCertificateComplexityFor`: unambiguous `b`-certificate covers
  (subcube partitions of `f⁻¹(b)`) and unambiguous `b`-certificate complexity `UP_b(f)`.
* `Cslib.QueryComplexity.cellBits`, `Cslib.QueryComplexity.pointerBits`,
  `Cslib.QueryComplexity.pointerIndexEquiv`: bit-level layout of the `m × (m + 1)` pointer grid.
* `Cslib.QueryComplexity.cellVal`, `Cslib.QueryComplexity.cellRowPtr`,
  `Cslib.QueryComplexity.cellColPtr`: cell value and little-endian pointer decoders.
* `Cslib.QueryComplexity.IsValidCol`, `Cslib.QueryComplexity.pointerFn`: the direct-pointer grid
  Boolean function.

## Main results

* `Cslib.QueryComplexity.certificateComplexityAt_le_unambiguousCertificateComplexityFor`:
  `C(f, x) ≤ UP_{f x}(f)`.
* `Cslib.QueryComplexity.isValidCol_unique`: at most one column can be valid on any input.
* `Cslib.QueryComplexity.le_complexity_pointerFn`: `m * (m + 3) / 2 ≤ D(pointerFn m)`.
* `Cslib.QueryComplexity.unambiguousCertificateComplexityFor_pointerFn_true_le`:
  `UP₁(pointerFn m) ≤ m * cellBits m + m`.
* `Cslib.QueryComplexity.certificateComplexity_pointerFn_le`:
  `C(pointerFn m) ≤ 2 * (m + 1) * cellBits m`.
* `Cslib.QueryComplexity.exists_unambiguousCertificateComplexityFor_lt_complexity_rpow`:
  `∀ α > 1 / 2, ∃ m, (UP₁(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α`.
* `Cslib.QueryComplexity.exists_certificateComplexity_lt_complexity_rpow`:
  `∀ α > 1 / 2, ∃ m, (C(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α`.

## References

* [M. Göös, T. Pitassi, T. Watson, *Deterministic communication vs. partition
  number*][GoosPitassiWatson2018]
* [A. Ambainis, K. Balodis, A. Belovs, T. Lee, M. Santha, J. Smotrovs, *Separations in query
  complexity based on pointer functions*][AmbainisBalodisBelovsLeeSanthaSmotrovs2017]
-/

public section

namespace Cslib.QueryComplexity

open Finset BitString DecisionTree

/-! ### Unambiguous certificate complexity -/

/-- A finite family `𝒞` of partial assignments is an **unambiguous `b`-certificate cover** of `f`
of width at most `w` (a partition of `f⁻¹(b)` into pairwise disjoint subcubes of codimension at
most `w`, as in [GoosPitassiWatson2018], Section 1, and
[AmbainisBalodisBelovsLeeSanthaSmotrovs2017], Section 1.2) when every `C ∈ 𝒞` fixes at most `w`
coordinates and forces `f = b`, and every input `x` with `f x = b` agrees with a unique `C ∈ 𝒞`. -/
@[expose] def IsUnambiguousCertificateCover {n : ℕ} (f : BooleanFunction n) (b : Bool) (w : ℕ)
    (𝒞 : Finset (PartialAssignment n)) : Prop :=
  (∀ C ∈ 𝒞, size C ≤ w ∧ Forces f C b) ∧
  ∀ x : BitString n, f x = b → ∃! C ∈ 𝒞, Agrees C x

/-- Every Boolean function admits a trivial unambiguous `b`-certificate cover of width `n`,
consisting of the singleton subcubes `{ofBitString x | f x = b}`. -/
private theorem exists_isUnambiguousCertificateCover {n : ℕ} (f : BooleanFunction n) (b : Bool) :
    ∃ w : ℕ, ∃ 𝒞 : Finset (PartialAssignment n), IsUnambiguousCertificateCover f b w 𝒞 := by
  classical
  refine ⟨n, (Finset.univ.filter fun x : BitString n => f x = b).image ofBitString, ?_, ?_⟩
  · intro C hC
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hC
    have hfx : f x = b := (Finset.mem_filter.1 hx).2
    refine ⟨?_, fun y hy => by rw [agrees_ofBitString_iff.1 hy, hfx]⟩
    simp [size, support, ofBitString]
  · intro x hx
    refine ⟨ofBitString x, ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩),
      agrees_ofBitString_iff.2 rfl⟩, ?_⟩
    rintro C ⟨hC, hA⟩
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hC
    rw [agrees_ofBitString_iff.1 hA]

/-- **Unambiguous `b`-certificate complexity** `UP_b(f)` (denoted `UPdt(f)` for `b = true` and
`coUPdt(f)` for `b = false` in [GoosPitassiWatson2018]): the minimum width `w` of an unambiguous
`b`-certificate cover of `f`. -/
noncomputable def unambiguousCertificateComplexityFor {n : ℕ} (f : BooleanFunction n)
    (b : Bool) : ℕ :=
  sInf {w : ℕ | ∃ 𝒞 : Finset (PartialAssignment n), IsUnambiguousCertificateCover f b w 𝒞}

/-- Upper-bound rule for `UP_b(f)`: exhibit one unambiguous `b`-certificate cover of width `w`. -/
theorem unambiguousCertificateComplexityFor_le {n : ℕ} {f : BooleanFunction n} {b : Bool} {w : ℕ}
    {𝒞 : Finset (PartialAssignment n)} (h : IsUnambiguousCertificateCover f b w 𝒞) :
    unambiguousCertificateComplexityFor f b ≤ w :=
  Nat.sInf_le ⟨𝒞, h⟩

/-- Every Boolean function achieves its unambiguous `b`-certificate complexity via some
unambiguous `b`-certificate cover. -/
theorem exists_isUnambiguousCertificateCover_eq {n : ℕ} (f : BooleanFunction n) (b : Bool) :
    ∃ 𝒞 : Finset (PartialAssignment n),
      IsUnambiguousCertificateCover f b (unambiguousCertificateComplexityFor f b) 𝒞 :=
  Nat.sInf_mem (s := {w : ℕ | ∃ 𝒞, IsUnambiguousCertificateCover f b w 𝒞})
    (exists_isUnambiguousCertificateCover f b)

/-- Unambiguous `b`-certificate complexity upper-bounds pointwise certificate complexity on every
`b`-input: `C(f, x) ≤ UP_{f x}(f)`. -/
theorem certificateComplexityAt_le_unambiguousCertificateComplexityFor {n : ℕ}
    (f : BooleanFunction n) {b : Bool} {x : BitString n} (hx : f x = b) :
    certificateComplexityAt f x ≤ unambiguousCertificateComplexityFor f b := by
  obtain ⟨𝒞, hcov, huniq⟩ := exists_isUnambiguousCertificateCover_eq f b
  obtain ⟨C, ⟨hC, hA⟩, -⟩ := huniq x hx
  have hcert : IsCertificate f x (support C) :=
    (forces_iff_isCertificate_support hA).1 (hx.symm ▸ (hcov C hC).2)
  exact (certificateComplexityAt_le hcert).trans (hcov C hC).1

/-! ### Grid layout and cell accessors -/

/-- Number of input bits stored in each cell of the `m × (m + 1)` pointer grid:
`1` value bit, `⌈log₂ m⌉` row-pointer bits, and `⌈log₂ (m + 1)⌉` column-pointer bits. -/
@[expose] def cellBits (m : ℕ) : ℕ :=
  1 + Nat.clog 2 m + Nat.clog 2 (m + 1)

/-- Total number of input bits of `pointerFn m`: `m * (m + 1) * cellBits m`. -/
@[expose] def pointerBits (m : ℕ) : ℕ :=
  m * (m + 1) * cellBits m

/-- Explicit bijection between `((row, col), bitOffset)` and `Fin (pointerBits m)`.

Layout of each cell `(i, j)` (in row-major order via `finProdFinEquiv`):
* offset `0`: the Boolean value bit (`cellVal`),
* offsets `1 .. Nat.clog 2 m`: little-endian binary bits of the row pointer (`cellRowPtr`),
* offsets `1 + Nat.clog 2 m .. cellBits m - 1`: little-endian binary bits of the column pointer
  (`cellColPtr`).

Out-of-range pointer bit patterns are reduced modulo `m` and `m + 1`, respectively, so
`pointerFn m` is a total Boolean function on `BitString (pointerBits m)`. -/
@[expose] def pointerIndexEquiv (m : ℕ) :
    (Fin m × Fin (m + 1)) × Fin (cellBits m) ≃ Fin (pointerBits m) :=
  ((finProdFinEquiv (m := m) (n := m + 1)).prodCongr (Equiv.refl _)).trans
    (finProdFinEquiv (m := m * (m + 1)) (n := cellBits m))

/-- The value-bit index of cell `(i, j)`. -/
private def valBit (m : ℕ) (i : Fin m) (j : Fin (m + 1)) : Fin (pointerBits m) :=
  pointerIndexEquiv m ((i, j), ⟨0, by unfold cellBits; omega⟩)

/-- The finite set of all `cellBits m` input-bit indices belonging to cell `(i, j)`. -/
private def cellBitSet (m : ℕ) (i : Fin m) (j : Fin (m + 1)) : Finset (Fin (pointerBits m)) :=
  Finset.univ.image fun b : Fin (cellBits m) => pointerIndexEquiv m ((i, j), b)

/-- The grid cell owning input bit `idx`. -/
private def cellOfBit (m : ℕ) (idx : Fin (pointerBits m)) : Fin m × Fin (m + 1) :=
  ((pointerIndexEquiv m).symm idx).1

/-- Each cell occupies exactly `cellBits m` input bits. -/
private theorem card_cellBitSet (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    (cellBitSet m i j).card = cellBits m := by
  unfold cellBitSet
  rw [Finset.card_image_of_injective _ fun a b h =>
    (Prod.mk.inj ((pointerIndexEquiv m).injective h)).2]
  simp

/-- A bit `idx` lies in `cellBitSet m i j` iff its owning cell is `(i, j)`. -/
private theorem mem_cellBitSet_iff {m : ℕ} {i : Fin m} {j : Fin (m + 1)}
    {idx : Fin (pointerBits m)} :
    idx ∈ cellBitSet m i j ↔ cellOfBit m idx = (i, j) := by
  simp only [cellBitSet, cellOfBit, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩
    simp
  · intro h
    refine ⟨((pointerIndexEquiv m).symm idx).2, ?_⟩
    rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]

/-- The value bit of cell `(i, j)` belongs to `cellBitSet m i j`. -/
private theorem valBit_mem_cellBitSet (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    valBit m i j ∈ cellBitSet m i j :=
  mem_cellBitSet_iff.2 (by simp [valBit, cellOfBit])

/-- The Boolean value stored in cell `(i, j)`. -/
@[expose] def cellVal {m : ℕ} (x : BitString (pointerBits m))
    (i : Fin m) (j : Fin (m + 1)) : Bool :=
  x (pointerIndexEquiv m ((i, j), ⟨0, by unfold cellBits; omega⟩))

/-- The row pointer stored in cell `(i, j)` (little-endian `BitString.equivFin`, modulo `m`). -/
@[expose] def cellRowPtr {m : ℕ} (x : BitString (pointerBits m))
    (i : Fin m) (j : Fin (m + 1)) : Fin m :=
  ⟨(BitString.equivFin (Nat.clog 2 m) fun t =>
      x (pointerIndexEquiv m ((i, j), ⟨1 + t.val, by unfold cellBits; omega⟩))).val % m,
    Nat.mod_lt _ (Fin.pos i)⟩

/-- The column pointer stored in cell `(i, j)` (little-endian `BitString.equivFin`, modulo
`m + 1`). -/
@[expose] def cellColPtr {m : ℕ} (x : BitString (pointerBits m))
    (i : Fin m) (j : Fin (m + 1)) : Fin (m + 1) :=
  ⟨(BitString.equivFin (Nat.clog 2 (m + 1)) fun t =>
      x (pointerIndexEquiv m ((i, j), ⟨1 + Nat.clog 2 m + t.val, by unfold cellBits; omega⟩))).val %
      (m + 1),
    Nat.mod_lt _ (Nat.succ_pos m)⟩

/-- Agreement on `cellBitSet m i j` determines `cellVal`, `cellRowPtr`, and `cellColPtr`. -/
private theorem cellVal_eq_of_eqOn_cellBitSet {m : ℕ} {x y : BitString (pointerBits m)}
    {i : Fin m} {j : Fin (m + 1)} (h : ∀ idx ∈ cellBitSet m i j, x idx = y idx) :
    cellVal x i j = cellVal y i j :=
  h _ (valBit_mem_cellBitSet m i j)

private theorem cellRowPtr_eq_of_eqOn_cellBitSet {m : ℕ} {x y : BitString (pointerBits m)}
    {i : Fin m} {j : Fin (m + 1)} (h : ∀ idx ∈ cellBitSet m i j, x idx = y idx) :
    cellRowPtr x i j = cellRowPtr y i j := by
  apply Fin.ext
  dsimp only [cellRowPtr]
  congr 3
  funext t
  exact h _ (mem_cellBitSet_iff.2 (by simp [cellOfBit]))

private theorem cellColPtr_eq_of_eqOn_cellBitSet {m : ℕ} {x y : BitString (pointerBits m)}
    {i : Fin m} {j : Fin (m + 1)} (h : ∀ idx ∈ cellBitSet m i j, x idx = y idx) :
    cellColPtr x i j = cellColPtr y i j := by
  apply Fin.ext
  dsimp only [cellColPtr]
  congr 3
  funext t
  exact h _ (mem_cellBitSet_iff.2 (by simp [cellOfBit]))

/-- Encode a cell `(b, r, c)` into its `cellBits m` bits using `BitString.indexBits`. -/
private def encodeCell {m : ℕ} (b : Bool) (r : Fin m) (c : Fin (m + 1)) :
    Fin (cellBits m) → Bool := fun off =>
  if h0 : off.val = 0 then b
  else if h : off.val < 1 + Nat.clog 2 m then
    BitString.indexBits r ⟨off.val - 1, by omega⟩
  else
    BitString.indexBits c ⟨off.val - (1 + Nat.clog 2 m), by
      have := off.isLt; unfold cellBits at this; omega⟩

/-- Build a full input `BitString (pointerBits m)` from grid functions `(v, r, c)`. -/
private def mkGridInput {m : ℕ} (v : Fin m → Fin (m + 1) → Bool)
    (r : Fin m → Fin (m + 1) → Fin m) (c : Fin m → Fin (m + 1) → Fin (m + 1)) :
    BitString (pointerBits m) := fun idx =>
  let ((i, j), off) := (pointerIndexEquiv m).symm idx
  encodeCell (v i j) (r i j) (c i j) off

@[simp] private theorem mkGridInput_apply {m : ℕ} (v : Fin m → Fin (m + 1) → Bool)
    (r : Fin m → Fin (m + 1) → Fin m) (c : Fin m → Fin (m + 1) → Fin (m + 1))
    (i : Fin m) (j : Fin (m + 1)) (off : Fin (cellBits m)) :
    mkGridInput v r c (pointerIndexEquiv m ((i, j), off)) =
      encodeCell (v i j) (r i j) (c i j) off := by
  simp [mkGridInput]

private theorem encodeCell_rowBit {m : ℕ} (b : Bool) (r : Fin m) (c : Fin (m + 1))
    (t : Fin (Nat.clog 2 m)) (ht : 1 + t.val < cellBits m) :
    encodeCell b r c ⟨1 + t.val, ht⟩ = BitString.indexBits r t := by
  have hne0 : (1 + t.val) ≠ 0 := by omega
  have hlt : 1 + t.val < 1 + Nat.clog 2 m := by omega
  simp only [encodeCell, hne0, ↓reduceDIte, hlt]
  congr 1
  exact Fin.ext (by simp)

private theorem encodeCell_colBit {m : ℕ} (b : Bool) (r : Fin m) (c : Fin (m + 1))
    (t : Fin (Nat.clog 2 (m + 1))) (ht : 1 + Nat.clog 2 m + t.val < cellBits m) :
    encodeCell b r c ⟨1 + Nat.clog 2 m + t.val, ht⟩ = BitString.indexBits c t := by
  have hne0 : (1 + Nat.clog 2 m + t.val) ≠ 0 := by omega
  have hnotlt : ¬ (1 + Nat.clog 2 m + t.val < 1 + Nat.clog 2 m) := by omega
  simp only [encodeCell, hne0, ↓reduceDIte, hnotlt]
  congr 1
  exact Fin.ext (by simp)

@[simp] private theorem cellVal_mkGridInput {m : ℕ} (v : Fin m → Fin (m + 1) → Bool)
    (r : Fin m → Fin (m + 1) → Fin m) (c : Fin m → Fin (m + 1) → Fin (m + 1))
    (i : Fin m) (j : Fin (m + 1)) :
    cellVal (mkGridInput v r c) i j = v i j := by
  simp [cellVal, encodeCell]

@[simp] private theorem cellRowPtr_mkGridInput {m : ℕ} (v : Fin m → Fin (m + 1) → Bool)
    (r : Fin m → Fin (m + 1) → Fin m) (c : Fin m → Fin (m + 1) → Fin (m + 1))
    (i : Fin m) (j : Fin (m + 1)) :
    cellRowPtr (mkGridInput v r c) i j = r i j := by
  apply Fin.ext
  dsimp only [cellRowPtr]
  simp only [mkGridInput_apply, encodeCell_rowBit, BitString.indexBits,
    Equiv.apply_symm_apply, Fin.val_castLE, Nat.mod_eq_of_lt (r i j).isLt]

@[simp] private theorem cellColPtr_mkGridInput {m : ℕ} (v : Fin m → Fin (m + 1) → Bool)
    (r : Fin m → Fin (m + 1) → Fin m) (c : Fin m → Fin (m + 1) → Fin (m + 1))
    (i : Fin m) (j : Fin (m + 1)) :
    cellColPtr (mkGridInput v r c) i j = c i j := by
  apply Fin.ext
  dsimp only [cellColPtr]
  simp only [mkGridInput_apply, encodeCell_colBit, BitString.indexBits,
    Equiv.apply_symm_apply, Fin.val_castLE, Nat.mod_eq_of_lt (c i j).isLt]

/-! ### The pointer function `pointerFn m` -/

/-- Column `j` is **valid** on input `x` if every cell in column `j` has value `true`, and the
`m` pointers of column `j` target the `m` distinct other columns `j' ≠ j`, landing on a `false`
cell in each one. -/
@[expose] def IsValidCol {m : ℕ} (x : BitString (pointerBits m)) (j : Fin (m + 1)) : Prop :=
  (∀ i : Fin m, cellVal x i j = true) ∧
  (∀ i : Fin m, cellColPtr x i j ≠ j) ∧
  Function.Injective (fun i : Fin m => cellColPtr x i j) ∧
  (∀ i : Fin m, cellVal x (cellRowPtr x i j) (cellColPtr x i j) = false)

instance instDecidableIsValidCol {m : ℕ} (x : BitString (pointerBits m))
    (j : Fin (m + 1)) : Decidable (IsValidCol x j) :=
  decidable_of_iff
    ((∀ i : Fin m, cellVal x i j = true) ∧
      (∀ i : Fin m, cellColPtr x i j ≠ j) ∧
      (∀ i₁ i₂ : Fin m, cellColPtr x i₁ j = cellColPtr x i₂ j → i₁ = i₂) ∧
      (∀ i : Fin m, cellVal x (cellRowPtr x i j) (cellColPtr x i j) = false))
    Iff.rfl

/-- **The direct-pointer grid function** on `pointerBits m` input bits: evaluates to `true` iff
some column `j : Fin (m + 1)` is valid. -/
@[expose] def pointerFn (m : ℕ) : BooleanFunction (pointerBits m) :=
  fun x => decide (∃ j : Fin (m + 1), IsValidCol x j)

/-- Characterization of `pointerFn m x = true`. -/
theorem pointerFn_eq_true_iff {m : ℕ} (x : BitString (pointerBits m)) :
    pointerFn m x = true ↔ ∃ j : Fin (m + 1), IsValidCol x j := by
  simp [pointerFn]

/-- Characterization of `pointerFn m x = false`. -/
theorem pointerFn_eq_false_iff {m : ℕ} (x : BitString (pointerBits m)) :
    pointerFn m x = false ↔ ∀ j : Fin (m + 1), ¬ IsValidCol x j := by
  simp [pointerFn]

/-- **Uniqueness of the valid column**: at most one column can satisfy `IsValidCol x`. -/
theorem isValidCol_unique {m : ℕ} {x : BitString (pointerBits m)} {j₁ j₂ : Fin (m + 1)}
    (h₁ : IsValidCol x j₁) (h₂ : IsValidCol x j₂) : j₁ = j₂ := by
  by_contra hne
  have himg_sub : (Finset.univ.image fun i : Fin m => cellColPtr x i j₁) ⊆ Finset.univ.erase j₁ :=
    Finset.image_subset_iff.2 fun i _ => Finset.mem_erase.2 ⟨h₁.2.1 i, Finset.mem_univ _⟩
  have hcard : (Finset.univ.image fun i : Fin m => cellColPtr x i j₁).card =
      (Finset.univ.erase j₁).card := by
    rw [Finset.card_image_of_injective _ h₁.2.2.1, Finset.card_erase_of_mem (Finset.mem_univ j₁)]
    simp
  have himg_eq := Finset.eq_of_subset_of_card_le himg_sub hcard.ge
  have hj₂_mem : j₂ ∈ Finset.univ.image fun i : Fin m => cellColPtr x i j₁ := by
    rw [himg_eq]
    exact Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hj₂_mem
  have hfalse := h₁.2.2.2 i
  rw [hi] at hfalse
  exact Bool.noConfusion (hfalse.symm.trans (h₂.1 (cellRowPtr x i j₁)))

/-! ### Quadratic deterministic query lower bound (`D(pointerFn m) ≥ m * (m + 3) / 2`) -/

section DeterministicLowerBound

variable {m : ℕ}

/-- State of the deterministic adversary for `pointerFn m`. -/
private structure AdvState (m : ℕ) where
  elim : List (Fin (m + 1))
  zeroRow : Fin (m + 1) → Fin m
  touched : Fin (m + 1) → Finset (Fin m)
  val : Fin m → Fin (m + 1) → Bool
  rowPtr : Fin m → Fin (m + 1) → Fin m
  colPtr : Fin m → Fin (m + 1) → Fin (m + 1)

/-- Invariant maintained by the deterministic adversary. -/
private structure AdvValid (st : AdvState m) : Prop where
  nodup : st.elim.Nodup
  elim_len : st.elim.length ≤ m
  elim_zero : ∀ c ∈ st.elim, st.zeroRow c ∈ st.touched c ∧ st.val (st.zeroRow c) c = false
  alive_val : ∀ a ∉ st.elim, ∀ i ∈ st.touched a, st.val i a = true
  alive_col : ∀ a ∉ st.elim, ∀ i ∈ st.touched a, st.colPtr i a ∈ st.elim
  alive_row : ∀ a ∉ st.elim, ∀ i ∈ st.touched a, st.rowPtr i a = st.zeroRow (st.colPtr i a)
  alive_inj : ∀ a ∉ st.elim, Set.InjOn (fun i => st.colPtr i a) (st.touched a)
  elim_sum : st.elim.length * (st.elim.length + 1) / 2 ≤
    ∑ c ∈ st.elim.toFinset, (st.touched c).card

/-- Total number of touched cells in `st`. -/
private def AdvState.totalTouched (st : AdvState m) : ℕ :=
  ∑ a : Fin (m + 1), (st.touched a).card

/-- Input `x` agrees with `st` on every bit of every touched cell. -/
private def AdvState.Agrees (st : AdvState m) (x : BitString (pointerBits m)) : Prop :=
  ∀ i j, i ∈ st.touched j →
    ∀ off : Fin (cellBits m),
      x (pointerIndexEquiv m ((i, j), off)) =
        encodeCell (st.val i j) (st.rowPtr i j) (st.colPtr i j) off

/-- Every `mkGridInput` matching `st` on touched cells satisfies `st.Agrees`. -/
private theorem agrees_mkGridInput {st : AdvState m}
    {v : Fin m → Fin (m + 1) → Bool} {r : Fin m → Fin (m + 1) → Fin m}
    {c : Fin m → Fin (m + 1) → Fin (m + 1)}
    (hv : ∀ i j, i ∈ st.touched j → v i j = st.val i j)
    (hr : ∀ i j, i ∈ st.touched j → r i j = st.rowPtr i j)
    (hc : ∀ i j, i ∈ st.touched j → c i j = st.colPtr i j) :
    st.Agrees (mkGridInput v r c) := by
  intro i j hij off
  rw [mkGridInput_apply, hv i j hij, hr i j hij, hc i j hij]

/-- Every alive column has at most `st.elim.length` touched rows. -/
private theorem AdvValid.card_touched_alive_le {st : AdvState m} (h : AdvValid st)
    {a : Fin (m + 1)} (ha : a ∉ st.elim) : (st.touched a).card ≤ st.elim.length := by
  have himg_sub : (st.touched a).image (fun i => st.colPtr i a) ⊆ st.elim.toFinset :=
    Finset.image_subset_iff.2 fun i hi => List.mem_toFinset.2 (h.alive_col a ha i hi)
  calc (st.touched a).card
      = ((st.touched a).image (fun i => st.colPtr i a)).card :=
        (Finset.card_image_of_injOn (h.alive_inj a ha)).symm
    _ ≤ st.elim.toFinset.card := Finset.card_le_card himg_sub
    _ = st.elim.length := List.toFinset_card_of_nodup h.nodup

/-- Every valid adversary state has at least one alive column (`j ∉ st.elim`). -/
private theorem AdvValid.exists_alive {st : AdvState m} (h : AdvValid st) :
    ∃ j : Fin (m + 1), j ∉ st.elim := by
  classical
  have hnodup := List.toFinset_card_of_nodup h.nodup
  have hlen := h.elim_len
  by_contra! hall
  have hsub : (Finset.univ : Finset (Fin (m + 1))) ⊆ st.elim.toFinset :=
    fun j _ => List.mem_toFinset.2 (hall j)
  finset_card

/-- If two distinct columns `c ≠ jstar` are both alive, then `c` still has an untouched row. -/
private theorem AdvValid.exists_untouched_row_of_ne {st : AdvState m} (h : AdvValid st)
    {jstar c : Fin (m + 1)} (hjstar : jstar ∉ st.elim) (hc : c ∉ st.elim) (hne : c ≠ jstar) :
    ∃ i : Fin m, i ∉ st.touched c := by
  classical
  have hcard_elim : st.elim.length < m := by
    have hnodup := List.toFinset_card_of_nodup h.nodup
    have hj : jstar ∉ st.elim.toFinset := by simpa using hjstar
    have hc' : c ∉ st.elim.toFinset := by simpa using hc
    finset_card
  have htc : (st.touched c).card < m := (h.card_touched_alive_le hc).trans_lt hcard_elim
  by_contra! hall
  have hsub : (Finset.univ : Finset (Fin m)) ⊆ st.touched c := fun i _ => hall i
  finset_card

/-- Every valid adversary state admits a consistent completion where `pointerFn m` is `true`. -/
private theorem AdvValid.exists_true_completion (hm : 1 ≤ m) {st : AdvState m} (h : AdvValid st) :
    ∃ x : BitString (pointerBits m), st.Agrees x ∧ pointerFn m x = true := by
  classical
  obtain ⟨jstar, hjstar⟩ := h.exists_alive
  have hfree : ∀ c : Fin (m + 1), c ∉ st.elim → c ≠ jstar → ∃ i : Fin m, i ∉ st.touched c :=
    fun c hc hne => h.exists_untouched_row_of_ne hjstar hc hne
  let zRow : Fin (m + 1) → Fin m := fun c =>
    if hc : c ∈ st.elim then st.zeroRow c
    else if hne : c = jstar then ⟨0, hm⟩
    else (hfree c hc hne).choose
  have hzRow_spec : ∀ c : Fin (m + 1), c ≠ jstar →
      (c ∈ st.elim ∧ zRow c = st.zeroRow c) ∨ (c ∉ st.elim ∧ zRow c ∉ st.touched c) := by
    intro c hne
    by_cases hc : c ∈ st.elim
    · exact Or.inl ⟨hc, by simp [zRow, hc]⟩
    · refine Or.inr ⟨hc, ?_⟩
      simp only [zRow, hc, ↓reduceDIte, hne]
      exact (hfree c hc hne).choose_spec
  let U : Finset (Fin m) := Finset.univ \ st.touched jstar
  let usedCols : Finset (Fin (m + 1)) := (st.touched jstar).image (fun i => st.colPtr i jstar)
  let R : Finset (Fin (m + 1)) := (Finset.univ.erase jstar) \ usedCols
  have hused_sub : usedCols ⊆ Finset.univ.erase jstar := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
    exact Finset.mem_erase.2 ⟨fun heq => hjstar (heq ▸ h.alive_col jstar hjstar i hi),
      Finset.mem_univ _⟩
  have hcard_UR : U.card = R.card := by
    have h2 : usedCols.card = (st.touched jstar).card :=
      Finset.card_image_of_injOn (h.alive_inj jstar hjstar)
    finset_card
  let e : U ≃ R := Finset.equivOfCardEq hcard_UR
  let v : Fin m → Fin (m + 1) → Bool := fun i j =>
    if i ∈ st.touched j then st.val i j
    else if j = jstar then true
    else false
  let cPtr : Fin m → Fin (m + 1) → Fin (m + 1) := fun i j =>
    if hi : i ∈ st.touched j then st.colPtr i j
    else if hj : j = jstar then
      (e ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hj ▸ hi⟩⟩).val
    else st.colPtr i j
  let rPtr : Fin m → Fin (m + 1) → Fin m := fun i j =>
    if hi : i ∈ st.touched j then st.rowPtr i j
    else if j = jstar then zRow (cPtr i j)
    else st.rowPtr i j
  let x := mkGridInput v rPtr cPtr
  refine ⟨x, agrees_mkGridInput (fun i j hij => by simp [v, hij])
    (fun i j hij => by simp [rPtr, hij]) (fun i j hij => by simp [cPtr, hij]), ?_⟩
  rw [pointerFn_eq_true_iff]
  refine ⟨jstar, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [cellVal_mkGridInput]
    by_cases hi : i ∈ st.touched jstar
    · simp only [v, hi, ↓reduceIte]; exact h.alive_val jstar hjstar i hi
    · simp [v, hi]
  · intro i
    rw [cellColPtr_mkGridInput]
    by_cases hi : i ∈ st.touched jstar
    · simp only [cPtr, hi, ↓reduceDIte]
      exact fun heq => hjstar (heq ▸ h.alive_col jstar hjstar i hi)
    · simp only [cPtr, hi, ↓reduceDIte]
      have hmemR := (e ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩⟩).property
      exact (Finset.mem_erase.1 (Finset.mem_sdiff.1 hmemR).1).1
  · intro i₁ i₂ heq
    dsimp only at heq
    rw [cellColPtr_mkGridInput, cellColPtr_mkGridInput] at heq
    dsimp only [cPtr] at heq
    by_cases h₁ : i₁ ∈ st.touched jstar <;> by_cases h₂ : i₂ ∈ st.touched jstar <;>
      simp only [h₁, h₂, ↓reduceDIte] at heq
    · exact h.alive_inj jstar hjstar h₁ h₂ heq
    · have hmemR := (e ⟨i₂, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h₂⟩⟩).property
      exact absurd (heq ▸ Finset.mem_image_of_mem _ h₁) (Finset.mem_sdiff.1 hmemR).2
    · have hmemR := (e ⟨i₁, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h₁⟩⟩).property
      exact absurd (heq.symm ▸ Finset.mem_image_of_mem _ h₂) (Finset.mem_sdiff.1 hmemR).2
    · exact congrArg Subtype.val (e.injective (Subtype.ext heq))
  · intro i
    rw [cellRowPtr_mkGridInput, cellColPtr_mkGridInput, cellVal_mkGridInput]
    by_cases hi : i ∈ st.touched jstar
    · simp only [cPtr, rPtr, hi, ↓reduceDIte]
      rw [h.alive_row jstar hjstar i hi]
      have hz := h.elim_zero (st.colPtr i jstar) (h.alive_col jstar hjstar i hi)
      simp [v, hz.1, hz.2]
    · have hc_ne : cPtr i jstar ≠ jstar := by
        have hmemR := (e ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩⟩).property
        simp only [cPtr, hi, ↓reduceDIte]
        exact (Finset.mem_erase.1 (Finset.mem_sdiff.1 hmemR).1).1
      simp only [rPtr, hi, ↓reduceDIte]
      rcases hzRow_spec (cPtr i jstar) hc_ne with ⟨hc_elim, hz_eq⟩ | ⟨_, hz_not⟩
      · have hz := h.elim_zero (cPtr i jstar) hc_elim
        rw [hz_eq]; simp [v, hz.1, hz.2]
      · simp [v, hz_not, hc_ne]

/-- Whenever `totalTouched st < m * (m + 3) / 2`, there is a consistent completion where
`pointerFn m` is `false`. -/
private theorem AdvValid.exists_false_completion {st : AdvState m} (h : AdvValid st)
    (hlt : st.totalTouched < m * (m + 3) / 2) :
    ∃ x : BitString (pointerBits m), st.Agrees x ∧ pointerFn m x = false := by
  classical
  have halive_lt : ∀ a : Fin (m + 1), a ∉ st.elim → (st.touched a).card < m := by
    intro a ha
    have hle := h.card_touched_alive_le ha
    by_contra hge
    have heq_m : (st.touched a).card = m := by
      have := Finset.card_le_univ (st.touched a)
      simp only [Fintype.card_fin] at this
      omega
    have helim_m : st.elim.length = m := by have := h.elim_len; omega
    have ha_not : a ∉ st.elim.toFinset := fun hmem => ha (List.mem_toFinset.1 hmem)
    have htot : (st.touched a).card + ∑ c ∈ st.elim.toFinset, (st.touched c).card ≤
        st.totalTouched := by
      calc (st.touched a).card + ∑ c ∈ st.elim.toFinset, (st.touched c).card
          = ∑ c ∈ insert a st.elim.toFinset, (st.touched c).card :=
            (Finset.sum_insert (f := fun c => (st.touched c).card) ha_not).symm
        _ ≤ ∑ c : Fin (m + 1), (st.touched c).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hsum := h.elim_sum
    rw [helim_m] at hsum
    have harith : m * (m + 3) / 2 = m + m * (m + 1) / 2 := by
      rw [show m * (m + 3) = 2 * m + m * (m + 1) by ring, Nat.mul_add_div (by omega)]
    omega
  let v : Fin m → Fin (m + 1) → Bool := fun i j =>
    if i ∈ st.touched j then st.val i j else false
  let x := mkGridInput v st.rowPtr st.colPtr
  refine ⟨x, agrees_mkGridInput (fun i j hij => by simp [v, hij])
    (fun _ _ _ => rfl) (fun _ _ _ => rfl), ?_⟩
  rw [pointerFn_eq_false_iff]
  intro j hj
  by_cases hje : j ∈ st.elim
  · have hz := h.elim_zero j hje
    have htrue := hj.1 (st.zeroRow j)
    rw [cellVal_mkGridInput] at htrue
    simp [v, hz.1, hz.2] at htrue
  · have hltm := halive_lt j hje
    have hex : ∃ i : Fin m, i ∉ st.touched j := by
      by_contra! hall
      have := Finset.card_le_card (fun i (_ : i ∈ Finset.univ) => hall i)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨i, hi⟩ := hex
    have htrue := hj.1 i
    rw [cellVal_mkGridInput] at htrue
    simp [v, hi] at htrue

/-- Updating column `a`'s touched set by inserting an untouched row `i` increments `totalTouched`
by `1`. -/
private theorem sum_card_update_insert {touched : Fin (m + 1) → Finset (Fin m)}
    {a : Fin (m + 1)} {i : Fin m} (hi : i ∉ touched a) :
    ∑ c : Fin (m + 1), (Function.update touched a (insert i (touched a)) c).card =
      (∑ c : Fin (m + 1), (touched c).card) + 1 := by
  classical
  have hsplit : ∀ f : Fin (m + 1) → ℕ,
      ∑ c : Fin (m + 1), f c = f a + ∑ c ∈ Finset.univ.erase a, f c :=
    fun f => (Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)).symm
  rw [hsplit (fun c => (Function.update touched a (insert i (touched a)) c).card),
    hsplit (fun c => (touched c).card)]
  have hrest : ∑ c ∈ Finset.univ.erase a,
      (Function.update touched a (insert i (touched a)) c).card =
      ∑ c ∈ Finset.univ.erase a, (touched c).card :=
    Finset.sum_congr rfl fun c hc => by
      simp [Function.update_of_ne (Finset.mem_erase.1 hc).1]
  rw [hrest, Function.update_self, Finset.card_insert_of_notMem hi]
  omega

/-- Adding an untouched cell `(i, a)` without altering any previously touched cell's value or
pointers preserves agreement backwards: any input agreeing with `st'` agrees with `st`. -/
private theorem AdvState.agrees_of_step_untouched {st st' : AdvState m}
    {i : Fin m} {a : Fin (m + 1)} (hi : i ∉ st.touched a)
    (htouched : st'.touched = Function.update st.touched a (insert i (st.touched a)))
    (hval : ∀ r c, ¬ (r = i ∧ c = a) → st'.val r c = st.val r c)
    (hrow : ∀ r c, ¬ (r = i ∧ c = a) → st'.rowPtr r c = st.rowPtr r c)
    (hcol : ∀ r c, ¬ (r = i ∧ c = a) → st'.colPtr r c = st.colPtr r c)
    {x : BitString (pointerBits m)} (hx : st'.Agrees x) : st.Agrees x := by
  intro r c hrc off
  have hmem' : r ∈ st'.touched c := by
    rw [htouched]
    by_cases hca : c = a
    · subst hca; simp [hrc]
    · simp [Function.update_of_ne hca, hrc]
  have hne : ¬ (r = i ∧ c = a) := fun ⟨hr, hc⟩ => hi (hr ▸ hc ▸ hrc)
  simpa only [hval r c hne, hrow r c hne, hcol r c hne] using hx r c hmem' off

/-- Adversary move on an untouched cell `(i, a)` of an already-eliminated column `a ∈ st.elim`:
commit `(i, a)` to `val = true`. -/
private theorem AdvValid.step_untouched_elim {st : AdvState m} (h : AdvValid st)
    {i : Fin m} {a : Fin (m + 1)} (hi : i ∉ st.touched a) (ha : a ∈ st.elim) :
    ∃ st' : AdvState m, AdvValid st' ∧
      st'.totalTouched = st.totalTouched + 1 ∧
      i ∈ st'.touched a ∧
      (∀ x, st'.Agrees x → st.Agrees x) := by
  classical
  let st' : AdvState m :=
    { elim := st.elim
      zeroRow := st.zeroRow
      touched := Function.update st.touched a (insert i (st.touched a))
      val := fun r c => if r = i ∧ c = a then true else st.val r c
      rowPtr := st.rowPtr
      colPtr := st.colPtr }
  refine ⟨st', ?_, sum_card_update_insert hi, by simp [st'], fun _ hx =>
    AdvState.agrees_of_step_untouched (st' := st') hi rfl (fun _ _ hne => by simp [st', hne])
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) hx⟩
  refine ⟨h.nodup, h.elim_len, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have hz := h.elim_zero c hc
    by_cases hca : c = a
    · subst hca
      have hne : st.zeroRow c ≠ i := fun heq => hi (heq ▸ hz.1)
      simp [st', hz.1, hz.2, hne]
    · simp [st', hz.1, hz.2, hca]
  · intro b hb r hr
    have hba : b ≠ a := fun heq => hb (heq ▸ ha)
    simp only [st', Function.update_of_ne hba] at hr ⊢
    simp [hba, h.alive_val b hb r hr]
  · intro b hb r hr
    have hba : b ≠ a := fun heq => hb (heq ▸ ha)
    simp only [st', Function.update_of_ne hba] at hr ⊢
    exact h.alive_col b hb r hr
  · intro b hb r hr
    have hba : b ≠ a := fun heq => hb (heq ▸ ha)
    simp only [st', Function.update_of_ne hba] at hr ⊢
    exact h.alive_row b hb r hr
  · intro b hb
    have hba : b ≠ a := fun heq => hb (heq ▸ ha)
    simp only [st', Function.update_of_ne hba]
    exact h.alive_inj b hb
  · refine h.elim_sum.trans (Finset.sum_le_sum fun c _ => ?_)
    by_cases hca : c = a
    · subst hca; simp [st', Finset.card_insert_of_notMem hi]
    · simp [st', Function.update_of_ne hca]

/-- Adversary move on an untouched cell `(i, a)` of an alive column `a ∉ st.elim` with fewer than
`st.elim.length` touched rows: commit `(i, a)` to `val = true` pointing to a fresh eliminated
column's zero-row. -/
private theorem AdvValid.step_untouched_alive_true {st : AdvState m} (h : AdvValid st)
    {i : Fin m} {a : Fin (m + 1)} (hi : i ∉ st.touched a) (ha : a ∉ st.elim)
    (hlt : (st.touched a).card < st.elim.length) :
    ∃ st' : AdvState m, AdvValid st' ∧
      st'.totalTouched = st.totalTouched + 1 ∧
      i ∈ st'.touched a ∧
      (∀ x, st'.Agrees x → st.Agrees x) := by
  classical
  have hex_c : ∃ c ∈ st.elim, c ∉ (st.touched a).image (fun r => st.colPtr r a) := by
    by_contra! hall
    have hsub : st.elim.toFinset ⊆ (st.touched a).image (fun r => st.colPtr r a) :=
      fun c hc => hall c (List.mem_toFinset.1 hc)
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [List.toFinset_card_of_nodup h.nodup] at hle
    omega
  obtain ⟨cstar, hcstar_elim, hcstar_fresh⟩ := hex_c
  let st' : AdvState m :=
    { elim := st.elim
      zeroRow := st.zeroRow
      touched := Function.update st.touched a (insert i (st.touched a))
      val := fun r c => if r = i ∧ c = a then true else st.val r c
      rowPtr := fun r c => if r = i ∧ c = a then st.zeroRow cstar else st.rowPtr r c
      colPtr := fun r c => if r = i ∧ c = a then cstar else st.colPtr r c }
  refine ⟨st', ?_, sum_card_update_insert hi, by simp [st'], fun _ hx =>
    AdvState.agrees_of_step_untouched hi rfl (fun _ _ hne => by simp [st', hne])
      (fun _ _ hne => by simp [st', hne]) (fun _ _ hne => by simp [st', hne]) hx⟩
  refine ⟨h.nodup, h.elim_len, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have hca : c ≠ a := fun heq => ha (heq ▸ hc)
    have hz := h.elim_zero c hc
    simp [st', hca, hz.1, hz.2]
  · intro b hb r hr
    by_cases hba : b = a
    · subst hba
      simp only [st', Function.update_self, Finset.mem_insert] at hr ⊢
      rcases hr with rfl | hr
      · simp
      · have hne : r ≠ i := fun heq => hi (heq ▸ hr)
        simp [hne, h.alive_val b hb r hr]
    · simp only [st', Function.update_of_ne hba] at hr ⊢
      simp [hba, h.alive_val b hb r hr]
  · intro b hb r hr
    by_cases hba : b = a
    · subst hba
      simp only [st', Function.update_self, Finset.mem_insert] at hr ⊢
      rcases hr with rfl | hr
      · simp [hcstar_elim]
      · have hne : r ≠ i := fun heq => hi (heq ▸ hr)
        simp [hne, h.alive_col b hb r hr]
    · simp only [st', Function.update_of_ne hba] at hr ⊢
      simp [hba, h.alive_col b hb r hr]
  · intro b hb r hr
    by_cases hba : b = a
    · subst hba
      simp only [st', Function.update_self, Finset.mem_insert] at hr ⊢
      rcases hr with rfl | hr
      · simp
      · have hne : r ≠ i := fun heq => hi (heq ▸ hr)
        simp [hne, h.alive_row b hb r hr]
    · simp only [st', Function.update_of_ne hba] at hr ⊢
      simp [hba, h.alive_row b hb r hr]
  · intro b hb r₁ hr₁ r₂ hr₂ heq
    by_cases hba : b = a
    · subst hba
      simp only [st', Function.update_self, Finset.mem_coe, Finset.mem_insert] at hr₁ hr₂ heq
      rcases hr₁ with hr₁_eq | hr₁ <;> rcases hr₂ with hr₂_eq | hr₂
      · exact hr₁_eq.trans hr₂_eq.symm
      · have hne : r₂ ≠ i := fun h' => hi (h' ▸ hr₂)
        simp only [hr₁_eq, and_self, ↓reduceIte, hne, false_and] at heq
        exact absurd (heq ▸ Finset.mem_image_of_mem _ hr₂) hcstar_fresh
      · have hne : r₁ ≠ i := fun h' => hi (h' ▸ hr₁)
        simp only [hr₂_eq, hne, false_and, ↓reduceIte, and_self] at heq
        exact absurd (heq.symm ▸ Finset.mem_image_of_mem _ hr₁) hcstar_fresh
      · have hne₁ : r₁ ≠ i := fun h' => hi (h' ▸ hr₁)
        have hne₂ : r₂ ≠ i := fun h' => hi (h' ▸ hr₂)
        simp only [hne₁, hne₂, false_and, ↓reduceIte] at heq
        exact h.alive_inj b hb hr₁ hr₂ heq
    · simp only [st', Function.update_of_ne hba, Finset.mem_coe] at hr₁ hr₂ heq
      simp only [hba, and_false, ↓reduceIte] at heq
      exact h.alive_inj b hb hr₁ hr₂ heq
  · refine h.elim_sum.trans (le_of_eq (Finset.sum_congr rfl fun c hc => ?_))
    have hca : c ≠ a := fun heq => ha (heq ▸ List.mem_toFinset.1 hc)
    simp [st', Function.update_of_ne hca]

/-- Adversary move eliminating an alive column `a ∉ st.elim` once
`(st.touched a).card = st.elim.length`: commit `(i, a)` to `val = false` and push `a` onto
`elim`. -/
private theorem AdvValid.step_untouched_eliminate {st : AdvState m} (h : AdvValid st)
    {i : Fin m} {a : Fin (m + 1)} (hi : i ∉ st.touched a) (ha : a ∉ st.elim)
    (hge : ¬ (st.touched a).card < st.elim.length) :
    ∃ st' : AdvState m, AdvValid st' ∧
      st'.totalTouched = st.totalTouched + 1 ∧
      i ∈ st'.touched a ∧
      (∀ x, st'.Agrees x → st.Agrees x) := by
  classical
  have heq_len : (st.touched a).card = st.elim.length :=
    le_antisymm (h.card_touched_alive_le ha) (Nat.not_lt.1 hge)
  have hlt_m : st.elim.length < m := by
    by_contra hge_m
    have hcard_m : (st.touched a).card = m := by have := h.elim_len; omega
    have hfull : st.touched a = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard_m)
    exact hi (hfull ▸ Finset.mem_univ i)
  let st' : AdvState m :=
    { elim := a :: st.elim
      zeroRow := Function.update st.zeroRow a i
      touched := Function.update st.touched a (insert i (st.touched a))
      val := fun r c => if r = i ∧ c = a then false else st.val r c
      rowPtr := st.rowPtr
      colPtr := st.colPtr }
  refine ⟨st', ?_, sum_card_update_insert hi, by simp [st'], fun _ hx =>
    AdvState.agrees_of_step_untouched (st' := st') hi rfl (fun _ _ hne => by simp [st', hne])
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) hx⟩
  refine ⟨List.nodup_cons.2 ⟨ha, h.nodup⟩, by simp [st']; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · simp [st']
    · have hca : c ≠ a := fun heq => ha (heq ▸ hc)
      have hz := h.elim_zero c hc
      simp [st', hca, hz.1, hz.2]
  · intro b hb r hr
    have hba : b ≠ a := fun heq => hb (heq ▸ List.mem_cons_self)
    have hb' : b ∉ st.elim := fun hmem => hb (List.mem_cons_of_mem _ hmem)
    simp only [st', Function.update_of_ne hba] at hr ⊢
    simp [hba, h.alive_val b hb' r hr]
  · intro b hb r hr
    have hba : b ≠ a := fun heq => hb (heq ▸ List.mem_cons_self)
    have hb' : b ∉ st.elim := fun hmem => hb (List.mem_cons_of_mem _ hmem)
    simp only [st', Function.update_of_ne hba] at hr ⊢
    exact List.mem_cons_of_mem _ (h.alive_col b hb' r hr)
  · intro b hb r hr
    have hba : b ≠ a := fun heq => hb (heq ▸ List.mem_cons_self)
    have hb' : b ∉ st.elim := fun hmem => hb (List.mem_cons_of_mem _ hmem)
    simp only [st', Function.update_of_ne hba] at hr ⊢
    have hc_ne : st.colPtr r b ≠ a := fun heq => ha (heq ▸ h.alive_col b hb' r hr)
    rw [Function.update_of_ne hc_ne]
    exact h.alive_row b hb' r hr
  · intro b hb
    have hba : b ≠ a := fun heq => hb (heq ▸ List.mem_cons_self)
    have hb' : b ∉ st.elim := fun hmem => hb (List.mem_cons_of_mem _ hmem)
    simp only [st', Function.update_of_ne hba]
    exact h.alive_inj b hb'
  · have ha_not : a ∉ st.elim.toFinset := fun hmem => ha (List.mem_toFinset.1 hmem)
    simp only [st', List.length_cons, List.toFinset_cons]
    rw [Finset.sum_insert ha_not, Function.update_self, Finset.card_insert_of_notMem hi, heq_len]
    have hrest : ∑ c ∈ st.elim.toFinset,
        (Function.update st.touched a (insert i (st.touched a)) c).card =
        ∑ c ∈ st.elim.toFinset, (st.touched c).card :=
      Finset.sum_congr rfl fun c hc => by
        have hca : c ≠ a := fun heq => ha (heq ▸ List.mem_toFinset.1 hc)
        simp [Function.update_of_ne hca]
    rw [hrest]
    have hsum := h.elim_sum
    set k := st.elim.length
    have htri : (k + 1) * (k + 1 + 1) / 2 = (k + 1) + k * (k + 1) / 2 := by
      rw [show (k + 1) * (k + 1 + 1) = 2 * (k + 1) + k * (k + 1) by ring,
        Nat.mul_add_div (by omega)]
    omega

/-- One adversary step on an untouched cell `(i, a)`: advances to a valid state `st'` with
`st'.totalTouched = st.totalTouched + 1` and `st'.Agrees x → st.Agrees x`. -/
private theorem AdvValid.step_untouched {st : AdvState m} (h : AdvValid st)
    {i : Fin m} {a : Fin (m + 1)} (hi : i ∉ st.touched a) :
    ∃ st' : AdvState m, AdvValid st' ∧
      st'.totalTouched = st.totalTouched + 1 ∧
      i ∈ st'.touched a ∧
      (∀ x, st'.Agrees x → st.Agrees x) := by
  by_cases ha : a ∈ st.elim
  · exact h.step_untouched_elim hi ha
  · by_cases hlt : (st.touched a).card < st.elim.length
    · exact h.step_untouched_alive_true hi ha hlt
    · exact h.step_untouched_eliminate hi ha hlt

/-- Core induction: any subtree computing `pointerFn m` on all inputs agreeing with a valid
adversary state `st` satisfies `m * (m + 3) / 2 ≤ t.depth + st.totalTouched`. -/
private theorem adv_depth_add_touched (hm : 1 ≤ m) :
    ∀ (t : DecisionTree (Fin (pointerBits m)) Bool) (st : AdvState m),
      AdvValid st →
      (∀ x, st.Agrees x → t.eval x = pointerFn m x) →
      m * (m + 3) / 2 ≤ t.depth + st.totalTouched
  | .leaf b, st, hvalid, heval => by
    simp only [depth, zero_add]
    by_contra hlt
    push Not at hlt
    obtain ⟨xT, hAT, hT⟩ := hvalid.exists_true_completion hm
    obtain ⟨xF, hAF, hF⟩ := hvalid.exists_false_completion hlt
    have h1 := (heval xT hAT).trans hT
    have h2 := (heval xF hAF).trans hF
    simp only [eval_leaf] at h1 h2
    exact Bool.noConfusion (h1.symm.trans h2)
  | .node idx t₀ t₁, st, hvalid, heval => by
    let p := (pointerIndexEquiv m).symm idx
    have hidx : idx = pointerIndexEquiv m p := (Equiv.apply_symm_apply _ _).symm
    have hstep : ∃ st' : AdvState m, AdvValid st' ∧
        st'.totalTouched ≤ st.totalTouched + 1 ∧
        p.1.1 ∈ st'.touched p.1.2 ∧
        (∀ x, st'.Agrees x → st.Agrees x) := by
      by_cases hmem : p.1.1 ∈ st.touched p.1.2
      · exact ⟨st, hvalid, Nat.le_succ _, hmem, fun _ hx => hx⟩
      · obtain ⟨st', hvalid', htot', hmem', hagree⟩ := hvalid.step_untouched hmem
        exact ⟨st', hvalid', htot'.le, hmem', hagree⟩
    obtain ⟨st', hvalid', htot', hmem', hagree⟩ := hstep
    let bit := encodeCell (st'.val p.1.1 p.1.2) (st'.rowPtr p.1.1 p.1.2)
      (st'.colPtr p.1.1 p.1.2) p.2
    have ih : m * (m + 3) / 2 ≤ (cond bit t₁ t₀).depth + st'.totalTouched := by
      cases hbit : bit
      · exact adv_depth_add_touched hm t₀ st' hvalid' fun x hx => by
          have hxi : x idx = false := by rw [hidx, ← hbit]; exact hx p.1.1 p.1.2 hmem' p.2
          simpa [eval, hxi] using heval x (hagree x hx)
      · exact adv_depth_add_touched hm t₁ st' hvalid' fun x hx => by
          have hxi : x idx = true := by rw [hidx, ← hbit]; exact hx p.1.1 p.1.2 hmem' p.2
          simpa [eval, hxi] using heval x (hagree x hx)
    have hdepth : (cond bit t₁ t₀).depth + 1 ≤ (DecisionTree.node idx t₀ t₁).depth := by
      cases bit <;> simp [depth]
    omega

/-- **Deterministic query lower bound for `pointerFn m`**: for every `m : ℕ`,
`m * (m + 3) / 2 ≤ D(pointerFn m)`. -/
theorem le_complexity_pointerFn (m : ℕ) :
    m * (m + 3) / 2 ≤ DecisionTree.complexity (pointerFn m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [DecisionTree.le_complexity_iff]
    intro t ht
    let st₀ : AdvState m :=
      { elim := []
        zeroRow := fun _ => ⟨0, hm⟩
        touched := fun _ => ∅
        val := fun _ _ => false
        rowPtr := fun _ _ => ⟨0, hm⟩
        colPtr := fun _ _ => 0 }
    have hvalid₀ : AdvValid st₀ :=
      ⟨List.nodup_nil, by simp [st₀], by simp [st₀], by simp [st₀], by simp [st₀],
        by simp [st₀], by simp [st₀], by simp [st₀]⟩
    have h := adv_depth_add_touched hm t st₀ hvalid₀ (fun x _ => ht x)
    have htot₀ : st₀.totalTouched = 0 := by simp [AdvState.totalTouched, st₀]
    omega

end DeterministicLowerBound

/-! ### Unambiguous 1-certificate and two-sided certificate upper bounds -/

/-- Canonical `1`-certificate bit set for a valid column `j` on input `x`: all bits of column `j`,
plus the `m` value bits pointed to by column `j`. -/
private def oneCertSet {m : ℕ} (x : BitString (pointerBits m)) (j : Fin (m + 1)) :
    Finset (Fin (pointerBits m)) :=
  (Finset.univ.biUnion fun i : Fin m => cellBitSet m i j) ∪
    (Finset.univ.image fun i : Fin m => valBit m (cellRowPtr x i j) (cellColPtr x i j))

/-- Agreement with `x` on `oneCertSet x j` preserves validity of column `j`. -/
private theorem isValidCol_of_eqOn_oneCertSet {m : ℕ} {x y : BitString (pointerBits m)}
    {j : Fin (m + 1)} (hj : IsValidCol x j)
    (hy : ∀ idx ∈ oneCertSet x j, y idx = x idx) : IsValidCol y j := by
  have hcell : ∀ i : Fin m, ∀ idx ∈ cellBitSet m i j, y idx = x idx := fun i idx hidx =>
    hy idx (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hidx⟩))
  refine ⟨fun i => (cellVal_eq_of_eqOn_cellBitSet (hcell i)).trans (hj.1 i),
    fun i => by rw [cellColPtr_eq_of_eqOn_cellBitSet (hcell i)]; exact hj.2.1 i,
    fun i₁ i₂ heq => by
      dsimp only at heq
      rw [cellColPtr_eq_of_eqOn_cellBitSet (hcell i₁),
        cellColPtr_eq_of_eqOn_cellBitSet (hcell i₂)] at heq
      exact hj.2.2.1 heq,
    fun i => by
      rw [cellRowPtr_eq_of_eqOn_cellBitSet (hcell i), cellColPtr_eq_of_eqOn_cellBitSet (hcell i)]
      have hv : cellVal y (cellRowPtr x i j) (cellColPtr x i j) =
          cellVal x (cellRowPtr x i j) (cellColPtr x i j) :=
        hy _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      exact hv.trans (hj.2.2.2 i)⟩

/-- Cardinality bound `(oneCertSet x j).card ≤ m * cellBits m + m`. -/
private theorem card_oneCertSet_le {m : ℕ} (x : BitString (pointerBits m)) (j : Fin (m + 1)) :
    (oneCertSet x j).card ≤ m * cellBits m + m := by
  have h1 : (Finset.univ.biUnion fun i : Fin m => cellBitSet m i j).card ≤ m * cellBits m :=
    Finset.card_biUnion_le.trans (by simp [card_cellBitSet])
  have h2 : (Finset.univ.image fun i : Fin m =>
      valBit m (cellRowPtr x i j) (cellColPtr x i j)).card ≤ m :=
    Finset.card_image_le.trans (by simp)
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)

/-- **Near-linear unambiguous 1-certificate upper bound**: for every `m : ℕ`,
`UP₁(pointerFn m) ≤ m * cellBits m + m = O(m log m)`. -/
theorem unambiguousCertificateComplexityFor_pointerFn_true_le (m : ℕ) :
    unambiguousCertificateComplexityFor (pointerFn m) true ≤ m * cellBits m + m := by
  classical
  let oneCert : BitString (pointerBits m) → PartialAssignment (pointerBits m) := fun x =>
    if h : ∃ j : Fin (m + 1), IsValidCol x j then restrict x (oneCertSet x h.choose)
    else ofBitString x
  let 𝒞 := (Finset.univ.filter fun x : BitString (pointerBits m) => pointerFn m x = true).image
    oneCert
  refine unambiguousCertificateComplexityFor_le (𝒞 := 𝒞) ⟨?_, ?_⟩
  · intro C hC
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hC
    have hfx : pointerFn m x = true := (Finset.mem_filter.1 hx).2
    have hex : ∃ j : Fin (m + 1), IsValidCol x j := (pointerFn_eq_true_iff x).1 hfx
    simp only [oneCert, hex, ↓reduceDIte]
    refine ⟨by simpa [size] using card_oneCertSet_le x hex.choose, ?_⟩
    rw [← hfx, ← isCertificate_iff_forces_restrict]
    intro y hy
    rw [hfx, pointerFn_eq_true_iff]
    exact ⟨hex.choose, isValidCol_of_eqOn_oneCertSet hex.choose_spec hy⟩
  · intro y hy
    have hey : ∃ j : Fin (m + 1), IsValidCol y j := (pointerFn_eq_true_iff y).1 hy
    refine ⟨oneCert y, ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩),
      ?_⟩, ?_⟩
    · simp only [oneCert, hey, ↓reduceDIte]
      exact agrees_restrict_iff.2 fun _ _ => rfl
    · rintro C ⟨hC, hA⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hC
      have hex : ∃ j : Fin (m + 1), IsValidCol x j :=
        (pointerFn_eq_true_iff x).1 (Finset.mem_filter.1 hx).2
      simp only [oneCert, hex, hey, ↓reduceDIte] at hA ⊢
      have hyx : ∀ idx ∈ oneCertSet x hex.choose, y idx = x idx := agrees_restrict_iff.1 hA
      have hj_eq : hex.choose = hey.choose :=
        isValidCol_unique (isValidCol_of_eqOn_oneCertSet hex.choose_spec hyx) hey.choose_spec
      have hset_eq : oneCertSet x hex.choose = oneCertSet y hey.choose := by
        rw [← hj_eq]
        have hcell : ∀ i : Fin m, ∀ idx ∈ cellBitSet m i hex.choose, y idx = x idx :=
          fun i idx hidx =>
            hyx idx (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hidx⟩))
        unfold oneCertSet
        congr 1
        refine Finset.image_congr fun i _ => ?_
        rw [cellRowPtr_eq_of_eqOn_cellBitSet (hcell i), cellColPtr_eq_of_eqOn_cellBitSet (hcell i)]
      funext idx
      by_cases hidx : idx ∈ oneCertSet x hex.choose
      · have hidx' : idx ∈ oneCertSet y hey.choose := hset_eq ▸ hidx
        simp [restrict, hidx, hidx', hyx idx hidx]
      · have hidx' : idx ∉ oneCertSet y hey.choose := hset_eq ▸ hidx
        simp [restrict, hidx, hidx']

/-- Every `0`-input column `j` with `¬ IsValidCol x j` is refuted by a bit set of size at most
`2 * cellBits m`. -/
private theorem exists_col_refutation {m : ℕ} (x : BitString (pointerBits m)) (j : Fin (m + 1))
    (hnv : ¬ IsValidCol x j) :
    ∃ T : Finset (Fin (pointerBits m)), T.card ≤ 2 * cellBits m ∧
      ∀ y : BitString (pointerBits m), (∀ idx ∈ T, y idx = x idx) → ¬ IsValidCol y j := by
  classical
  by_cases h1 : ∀ i : Fin m, cellVal x i j = true
  · by_cases h2 : ∀ i : Fin m, cellColPtr x i j ≠ j
    · by_cases h3 : Function.Injective (fun i : Fin m => cellColPtr x i j)
      · have h4 : ∃ i : Fin m, cellVal x (cellRowPtr x i j) (cellColPtr x i j) = true := by
          by_contra! hall
          exact hnv ⟨h1, h2, h3, fun i => Bool.eq_false_iff.2 (hall i)⟩
        obtain ⟨i, hi⟩ := h4
        let T := cellBitSet m i j ∪ {valBit m (cellRowPtr x i j) (cellColPtr x i j)}
        refine ⟨T, ?_, fun y hy hyj => ?_⟩
        · have hle := (Finset.card_union_le (cellBitSet m i j)
              {valBit m (cellRowPtr x i j) (cellColPtr x i j)}).trans
            (Nat.add_le_add_left (Finset.card_singleton _).le _)
          rw [card_cellBitSet] at hle
          have hpos : 1 ≤ cellBits m := by unfold cellBits; omega
          dsimp only [T]
          omega
        · have hcell : ∀ idx ∈ cellBitSet m i j, y idx = x idx :=
            fun idx hidx => hy idx (Finset.mem_union_left _ hidx)
          have hr := cellRowPtr_eq_of_eqOn_cellBitSet hcell
          have hc := cellColPtr_eq_of_eqOn_cellBitSet hcell
          have hv : y (valBit m (cellRowPtr x i j) (cellColPtr x i j)) =
              x (valBit m (cellRowPtr x i j) (cellColPtr x i j)) :=
            hy _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
          have hfalse := hyj.2.2.2 i
          rw [hr, hc] at hfalse
          change y (valBit m (cellRowPtr x i j) (cellColPtr x i j)) = false at hfalse
          rw [hv] at hfalse
          exact Bool.noConfusion (hfalse.symm.trans hi)
      · unfold Function.Injective at h3
        push Not at h3
        obtain ⟨i₁, i₂, heq, hne⟩ := h3
        let T := cellBitSet m i₁ j ∪ cellBitSet m i₂ j
        refine ⟨T, ?_, fun y hy hyj => ?_⟩
        · have hle := Finset.card_union_le (cellBitSet m i₁ j) (cellBitSet m i₂ j)
          rw [card_cellBitSet, card_cellBitSet] at hle
          dsimp only [T]
          omega
        · have hc₁ := cellColPtr_eq_of_eqOn_cellBitSet
            (fun idx hidx => hy idx (Finset.mem_union_left _ hidx))
          have hc₂ := cellColPtr_eq_of_eqOn_cellBitSet
            (fun idx hidx => hy idx (Finset.mem_union_right _ hidx))
          exact hne (hyj.2.2.1 (hc₁.trans (heq.trans hc₂.symm)))
    · push Not at h2
      obtain ⟨i, hi⟩ := h2
      refine ⟨cellBitSet m i j, by rw [card_cellBitSet]; omega, fun y hy hyj => ?_⟩
      exact hyj.2.1 i ((cellColPtr_eq_of_eqOn_cellBitSet hy).trans hi)
  · push Not at h1
    obtain ⟨i, hi⟩ := h1
    have hfalse : cellVal x i j = false := Bool.eq_false_iff.2 hi
    refine ⟨{valBit m i j}, ?_, fun y hy hyj => ?_⟩
    · have hpos : 1 ≤ cellBits m := by unfold cellBits; omega
      simp only [Finset.card_singleton]
      omega
    · have hv : cellVal y i j = cellVal x i j := hy _ (Finset.mem_singleton_self _)
      exact Bool.noConfusion ((hyj.1 i).symm.trans (hv.trans hfalse))

/-- **Near-linear certificate complexity upper bound**: for every `m : ℕ`,
`C(pointerFn m) ≤ 2 * (m + 1) * cellBits m = O(m log m)`. -/
theorem certificateComplexity_pointerFn_le (m : ℕ) :
    certificateComplexity (pointerFn m) ≤ 2 * (m + 1) * cellBits m := by
  classical
  refine Finset.sup_le fun x _ => ?_
  by_cases hval : pointerFn m x = true
  · obtain ⟨jstar, hjstar⟩ := (pointerFn_eq_true_iff x).1 hval
    have hcert : IsCertificate (pointerFn m) x (oneCertSet x jstar) := fun y hy => by
      rw [hval, pointerFn_eq_true_iff]
      exact ⟨jstar, isValidCol_of_eqOn_oneCertSet hjstar hy⟩
    have hpos : 1 ≤ cellBits m := by unfold cellBits; omega
    have hcard := card_oneCertSet_le x jstar
    have hle := certificateComplexityAt_le hcert
    nlinarith
  · have hfalse : pointerFn m x = false := Bool.eq_false_iff.2 hval
    have hnv : ∀ j : Fin (m + 1), ¬ IsValidCol x j := (pointerFn_eq_false_iff x).1 hfalse
    choose T hTcard hTref using fun j => exists_col_refutation x j (hnv j)
    have hcert : IsCertificate (pointerFn m) x (Finset.univ.biUnion T) := fun y hy => by
      rw [hfalse, pointerFn_eq_false_iff]
      intro j
      exact hTref j y fun idx hidx =>
        hy idx (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hidx⟩)
    refine (certificateComplexityAt_le hcert).trans ?_
    calc (Finset.univ.biUnion T).card
        ≤ ∑ j : Fin (m + 1), (T j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin (m + 1), (2 * cellBits m) := Finset.sum_le_sum fun j _ => hTcard j
      _ = 2 * (m + 1) * cellBits m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring

/-! ### Tight quadratic `D = Ω̃(UP₁²)` and `D = Ω̃(C²)` separations -/

/-- Upper bound `cellBits m ≤ 3 + 2 * Nat.log 2 (m + 1)` for all `m : ℕ`. -/
private theorem cellBits_le_three_add_two_mul_log (m : ℕ) :
    cellBits m ≤ 3 + 2 * Nat.log 2 (m + 1) := by
  have h1 : Nat.clog 2 m ≤ Nat.clog 2 (m + 1) := Nat.clog_mono_right 2 (Nat.le_succ m)
  have h2 : Nat.clog 2 (m + 1) ≤ Nat.log 2 (m + 1) + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by omega) (m + 1)).le
  unfold cellBits
  omega

/-- Shared asymptotic comparison: for every `α > 1 / 2`, some `m` satisfies
`2 * (m + 1) * cellBits m < D(pointerFn m) ^ α`. -/
private theorem exists_bound_lt_complexity_rpow {α : ℝ} (hα : 1 / 2 < α) :
    ∃ m : ℕ, ((2 * (m + 1) * cellBits m : ℕ) : ℝ) <
      (DecisionTree.complexity (pointerFn m) : ℝ) ^ α := by
  set α₀ : ℝ := min α 1
  have hα₀_gt : 1 / 2 < α₀ := lt_min hα (by norm_num)
  have hα₀_le1 : α₀ ≤ 1 := min_le_right α 1
  have hα₀_le : α₀ ≤ α := min_le_left α 1
  have hlim : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (2 * α₀ - 1))
      Filter.atTop (nhds 0) :=
    isLittleO_log_rpow_atTop (by linarith : (0 : ℝ) < 2 * α₀ - 1) |>.tendsto_div_nhds_zero
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 200)))
  let m : ℕ := max 16 (Nat.ceil M)
  have hm16 : (16 : ℝ) ≤ m := by exact_mod_cast le_max_left 16 (Nat.ceil M)
  have hmM : M ≤ m := (Nat.le_ceil M).trans (by exact_mod_cast le_max_right 16 (Nat.ceil M))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlog_mul : 200 * Real.log (m : ℝ) < (m : ℝ) ^ (2 * α₀ - 1) := by
    have hlog_bd := hM m hmM
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos hm_pos _)] at hlog_bd
    linarith
  have hlog2 : (Nat.log 2 (m + 1) : ℝ) ≤ Real.log ((m : ℝ) + 1) / Real.log 2 := by
    have hpow : (2 : ℝ) ^ Nat.log 2 (m + 1) ≤ (m : ℝ) + 1 := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : m + 1 ≠ 0)
    have hlog_le := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog_le
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 hlog_le
  have hlog_m1 : Real.log ((m : ℝ) + 1) ≤ 2 * Real.log (m : ℝ) := by
    have h2 := Real.log_le_log (by positivity) (by nlinarith : (m : ℝ) + 1 ≤ (m : ℝ) ^ 2)
    rw [Real.log_pow] at h2
    simpa using h2
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    have h2 := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ m)
    rwa [Real.log_exp] at h2
  have hlog2_le : (Nat.log 2 (m + 1) : ℝ) ≤ 4 * Real.log (m : ℝ) := by
    calc (Nat.log 2 (m + 1) : ℝ)
        ≤ Real.log ((m : ℝ) + 1) / Real.log 2 := hlog2
      _ ≤ (2 * Real.log (m : ℝ)) / (1 / 2) :=
          div_le_div₀ (by positivity) hlog_m1 (by positivity) (by linarith [Real.log_two_gt_d9])
      _ = 4 * Real.log (m : ℝ) := by ring
  have hC_real : ((2 * (m + 1) * cellBits m : ℕ) : ℝ) ≤ 44 * (m : ℝ) * Real.log (m : ℝ) := by
    have hcb_nat := cellBits_le_three_add_two_mul_log m
    have hm1 : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
    have hcb : 3 + 2 * (Nat.log 2 (m + 1) : ℝ) ≤ 11 * Real.log (m : ℝ) := by linarith
    cast_nlinarith [hcb_nat]
  have hD_nat : m * m ≤ 2 * DecisionTree.complexity (pointerFn m) := by
    have hD := le_complexity_pointerFn m
    have hm3 : m * (m + 3) = m * m + 3 * m := by ring
    omega
  have hD_real : (m : ℝ) ^ 2 / 2 ≤ (DecisionTree.complexity (pointerFn m) : ℝ) := by
    cast_nlinarith [hD_nat]
  have hD_ge1 : (1 : ℝ) ≤ (DecisionTree.complexity (pointerFn m) : ℝ) := by nlinarith
  have hsplit : ((m : ℝ) ^ 2 / 2) ^ α₀ = (m : ℝ) ^ (2 * α₀) / (2 : ℝ) ^ α₀ := by
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (m : ℝ) 2,
      ← Real.rpow_mul hm_pos.le]
    norm_num
  have h2le : (2 : ℝ) ^ α₀ ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα₀_le1).trans_eq (Real.rpow_one 2)
  have hm2α : (m : ℝ) ^ (2 * α₀) = (m : ℝ) * (m : ℝ) ^ (2 * α₀ - 1) := by
    rw [← Real.rpow_one_add' hm_pos.le (by linarith : 1 + (2 * α₀ - 1) ≠ 0)]
    congr 1; ring
  have hlow : (m : ℝ) * (m : ℝ) ^ (2 * α₀ - 1) / 2 ≤
      (DecisionTree.complexity (pointerFn m) : ℝ) ^ α :=
    calc (m : ℝ) * (m : ℝ) ^ (2 * α₀ - 1) / 2
        = (m : ℝ) ^ (2 * α₀) / 2 := by rw [hm2α]
      _ ≤ (m : ℝ) ^ (2 * α₀) / (2 : ℝ) ^ α₀ :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h2le
      _ = ((m : ℝ) ^ 2 / 2) ^ α₀ := hsplit.symm
      _ ≤ (DecisionTree.complexity (pointerFn m) : ℝ) ^ α₀ :=
          Real.rpow_le_rpow (by positivity) hD_real (by linarith)
      _ ≤ (DecisionTree.complexity (pointerFn m) : ℝ) ^ α :=
          Real.rpow_le_rpow_of_exponent_le hD_ge1 hα₀_le
  exact ⟨m, by nlinarith⟩

/-- **Tight quadratic separation between deterministic query complexity and unambiguous
1-certificate complexity** ([GoosPitassiWatson2018], Theorem 5;
[AmbainisBalodisBelovsLeeSanthaSmotrovs2017], Section 1.2): for every exponent `α > 1 / 2`,
there exists `m` such that `(UP₁(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α`. -/
theorem exists_unambiguousCertificateComplexityFor_lt_complexity_rpow {α : ℝ} (hα : 1 / 2 < α) :
    ∃ m : ℕ, (unambiguousCertificateComplexityFor (pointerFn m) true : ℝ) <
      (DecisionTree.complexity (pointerFn m) : ℝ) ^ α := by
  obtain ⟨m, hm⟩ := exists_bound_lt_complexity_rpow hα
  have hle : unambiguousCertificateComplexityFor (pointerFn m) true ≤ 2 * (m + 1) * cellBits m := by
    have hpos : 1 ≤ cellBits m := by unfold cellBits; omega
    have hup := unambiguousCertificateComplexityFor_pointerFn_true_le m
    nlinarith
  exact ⟨m, lt_of_le_of_lt (Nat.cast_le.2 hle) hm⟩

/-- **Tight quadratic separation between deterministic query complexity and two-sided certificate
complexity**: for every exponent `α > 1 / 2`, there exists `m` such that
`(C(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α`. -/
theorem exists_certificateComplexity_lt_complexity_rpow {α : ℝ} (hα : 1 / 2 < α) :
    ∃ m : ℕ, (certificateComplexity (pointerFn m) : ℝ) <
      (DecisionTree.complexity (pointerFn m) : ℝ) ^ α := by
  obtain ⟨m, hm⟩ := exists_bound_lt_complexity_rpow hα
  exact ⟨m, lt_of_le_of_lt (Nat.cast_le.2 (certificateComplexity_pointerFn_le m)) hm⟩

end Cslib.QueryComplexity
