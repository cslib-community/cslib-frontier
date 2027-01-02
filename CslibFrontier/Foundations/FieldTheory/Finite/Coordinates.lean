/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Foundations.Data.BitString.List.Dot
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD

/-!
# Binary-field arithmetic in coordinates

A basis over `ZMod 2` identifies field elements with bit coordinates. A multiplication table
lists the products of basis vectors; `fieldMul` uses it to multiply arbitrary coordinate lists.
These operations are shared by affine dispersers, hardness encodings and small-bias spaces.

## Main definitions

* `Cslib.BinaryField.basisEquivBits`, the additive equivalence with binary basis coordinates.
* `Cslib.BinaryField.fieldBits`: fixed-width words of basis coordinates.
* `Cslib.BinaryField.ofBits`, `Cslib.BinaryField.fieldOfBits`: elements with given coordinates.
* `Cslib.BinaryField.IsMulTable`: the specification of a multiplication table.
* `Cslib.BinaryField.fieldMul`: multiplication using that table.
* `Cslib.BinaryField.traceVector`: basis trace bits from a multiplication table.

## Main results

* `Cslib.BinaryField.fieldOfBits_listRow_zero`, `Cslib.BinaryField.fieldOfBits_zipWith_xor`:
  row-zero extraction and pointwise XOR of coordinate words.
* `Cslib.BinaryField.fieldOfBits_fieldMul`: correctness of multiplication.
* `Cslib.BinaryField.fieldOfBits_foldl_fieldMul`: products computed by a fold.
* `Cslib.BinaryField.listDot_traceVector`: the field trace from the multiplication table.
-/

@[expose] public section

namespace Cslib.BinaryField

open Module Cslib.BitString

section Coordinates

variable {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
  {ι : Type*} [Fintype ι] {n : ℕ}

/-- The additive equivalence from a binary module to its coordinates in a finite basis. -/
noncomputable def basisEquivBits (b : Basis ι (ZMod 2) M) : M ≃+ (ι → Bool) :=
  b.equivFun.toAddEquiv.trans (AddEquiv.piCongrRight fun _ => bitEquiv.toAddEquiv)

/-- Encode an element as its `n` coordinate bits in basis order. -/
noncomputable def fieldBits (B : Basis (Fin n) (ZMod 2) M) : M ↪ List Bool :=
  (basisEquivBits B).toEquiv.toEmbedding.trans ⟨List.ofFn, List.ofFn_injective⟩

/-- The coordinate word has exactly the basis width. -/
theorem length_fieldBits (B : Basis (Fin n) (ZMod 2) M) (x : M) :
    (fieldBits B x).length = n := List.length_ofFn

/-- The element of a binary module whose coordinates in `b` are the bits `v j`. -/
noncomputable def ofBits (b : Basis ι (ZMod 2) M) (v : ι → Bool) : M :=
  ∑ j, bitEquiv.symm (v j) • b j

/-- The inverse of the basis encoding combines the vectors selected by the bits. -/
theorem basisEquivBits_symm_apply (b : Basis ι (ZMod 2) M) (v : ι → Bool) :
    (basisEquivBits b).symm v = ofBits b v := by
  simp [basisEquivBits, ofBits, Basis.equivFun_symm_apply]

/-- The element whose coordinates in the basis `B` are the first `n` bits of `a`; missing
bits are zero. -/
noncomputable def fieldOfBits (B : Basis (Fin n) (ZMod 2) M) (a : List Bool) : M :=
  ofBits B fun u => a.getD u false

/-- The decoder uses only the prefix of the basis width. -/
theorem fieldOfBits_take (B : Basis (Fin n) (ZMod 2) M) (a : List Bool) :
    fieldOfBits B (a.take n) = fieldOfBits B a :=
  congrArg (ofBits B) (BitString.ofList_take n a)

/-- Decoding a full list of coordinates gives the inverse basis encoding. -/
theorem fieldOfBits_ofFn_eq_basisEquivBits_symm (B : Basis (Fin n) (ZMod 2) M)
    (v : Fin n → Bool) : fieldOfBits B (List.ofFn v) = (basisEquivBits B).symm v := by
  rw [fieldOfBits, basisEquivBits_symm_apply]
  exact congrArg (ofBits B) (funext fun i => List.getD_ofFn v i false)

/-- Extracting row zero of the basis width does not change the decoded element. -/
@[scoped grind =]
theorem fieldOfBits_listRow_zero (B : Basis (Fin n) (ZMod 2) M) (a : List Bool) :
    fieldOfBits B (listRow n 0 a) = fieldOfBits B a := by
  rw [listRow_zero, fieldOfBits_ofFn_eq_basisEquivBits_symm, basisEquivBits_symm_apply]
  rfl

/-- Decoding the fixed-width coordinate word recovers the original element. -/
theorem fieldOfBits_fieldBits (B : Basis (Fin n) (ZMod 2) M) (x : M) :
    fieldOfBits B (fieldBits B x) = x :=
  (fieldOfBits_ofFn_eq_basisEquivBits_symm B _).trans ((basisEquivBits B).symm_apply_apply x)

theorem repr_fieldOfBits (B : Basis (Fin n) (ZMod 2) M) (a : List Bool) (u : Fin n) :
    B.repr (fieldOfBits B a) u = bitEquiv.symm (a.getD u false) := by
  rw [fieldOfBits, ofBits, Basis.repr_sum_self]

@[simp]
theorem fieldOfBits_nil (B : Basis (Fin n) (ZMod 2) M) : fieldOfBits B [] = 0 := by
  simp [fieldOfBits, ofBits]

/-- Two words of the basis width are equal exactly when they decode to the same element. -/
theorem fieldOfBits_eq_iff_of_length (B : Basis (Fin n) (ZMod 2) M)
    {a b : List Bool} (ha : a.length = n) (hb : b.length = n) :
    fieldOfBits B a = fieldOfBits B b ↔ a = b := by
  rw [← BitString.ofFn_ofList ha, ← BitString.ofFn_ofList hb,
    fieldOfBits_ofFn_eq_basisEquivBits_symm, fieldOfBits_ofFn_eq_basisEquivBits_symm,
    (basisEquivBits B).symm.injective.eq_iff, List.ofFn_injective.eq_iff]

/-- Re-encoding a decoded word of the basis width recovers the original word. -/
theorem fieldBits_fieldOfBits_of_length (B : Basis (Fin n) (ZMod 2) M)
    {word : List Bool} (h : word.length = n) :
    fieldBits B (fieldOfBits B word) = word :=
  (fieldOfBits_eq_iff_of_length B (length_fieldBits B _) h).mp (fieldOfBits_fieldBits B _)

/-- Pointwise XOR of two equal-length coordinate words adds the decoded elements. -/
theorem fieldOfBits_zipWith_xor (B : Basis (Fin n) (ZMod 2) M)
    {a b : List Bool} (h : a.length = b.length) :
    fieldOfBits B (a.zipWith xor b) = fieldOfBits B a + fieldOfBits B b := by
  simp only [fieldOfBits, ofBits, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  by_cases hu : u.val < a.length
  · rw [List.getElem?_eq_getElem hu, List.getElem?_eq_getElem (h ▸ hu)]
    cases a[u.val] <;> cases b[u.val] <;> rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hu),
      List.getElem?_eq_none (h ▸ Nat.le_of_not_lt hu)]
    simp

/-- The coordinates of a sum: `listXor` adds coordinate words. -/
theorem fieldOfBits_listXor (B : Basis (Fin n) (ZMod 2) M) (words : List (List Bool)) :
    fieldOfBits B (listXor n words) = (words.map (fieldOfBits B)).sum := by
  have hget (u : Fin n) : (listXor n words).getD u false =
      (words.map fun w => w.getD u false).foldl xor false := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp [listXor, List.getD_eq_getElem?_getD]
  simp only [fieldOfBits, ofBits, hget, bitEquiv_symm_foldl_xor, List.map_map]
  clear hget
  induction words with
  | nil => simp
  | cons w words ih =>
    simp only [List.map_cons, List.sum_cons, add_smul, Finset.sum_add_distrib, ← ih,
      Function.comp_apply]
    rfl

/-- XORing the ambient coordinate words selected by a basis mask encodes the corresponding
element of the submodule. -/
theorem listXorSelected_basisEquivBits {k : ℕ} (B : Basis (Fin n) (ZMod 2) M)
    {S : Submodule (ZMod 2) M} (b : Basis (Fin k) (ZMod 2) S) (mask : BitString k) :
    listXorSelected n (List.ofFn mask)
        (List.ofFn fun i => List.ofFn (basisEquivBits B (b i).val)) =
      List.ofFn (basisEquivBits B ((basisEquivBits b).symm mask).val) := by
  rw [listXorSelected_eq_ofFn_sum, basisEquivBits_symm_apply, ofBits]
  congr 1
  change (∑ i, if mask i then basisEquivBits B (b i).val else 0) =
    basisEquivBits B (S.subtype (∑ i, bitEquiv.symm (mask i) • b i))
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases mask i <;> simp [bitEquiv_symm_false, bitEquiv_symm_true]

end Coordinates

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}

/-- The coordinates of the product `B u * B w` in the multiplication table `tab`. -/
def tableEntry (tab : List (List (List Bool))) (u w : ℕ) : List Bool :=
  (tab.getD u []).getD w []

/-- **Multiplication in coordinates**: the coordinates of the product of the elements with
coordinates `a` and `b`, the sum of the products `B u * B w` read from the multiplication table
`tab` of the basis, for the bits `a u = b w = 1`. -/
def fieldMul (tab : List (List (List Bool))) (a b : List Bool) : List Bool :=
  listXor tab.length ((List.range tab.length).flatMap fun u => (List.range tab.length).map fun w =>
    if a.getD u false && b.getD w false then tableEntry tab u w else [])

/-- A multiplication table of the basis `B`: `tab` lists, for `u, w < n`, the coordinates of the
product `B u * B w`. -/
def IsMulTable (B : Basis (Fin n) (ZMod 2) F) (tab : List (List (List Bool))) : Prop :=
  tab.length = n ∧ ∀ u w : Fin n, B u * B w = fieldOfBits B (tableEntry tab u w)

/-- With a multiplication table of the basis `B`, `fieldMul` multiplies: the element with
coordinates `fieldMul tab a b` is the product of those with coordinates `a` and `b`. -/
theorem fieldOfBits_fieldMul {B : Basis (Fin n) (ZMod 2) F} {tab : List (List (List Bool))}
    (htab : IsMulTable B tab) (a b : List Bool) :
    fieldOfBits B (fieldMul tab a b) = fieldOfBits B a * fieldOfBits B b := by
  rw [fieldMul, htab.1, fieldOfBits_listXor, List.sum_map_flatMap, List.sum_map_range]
  simp_rw [List.map_map, Function.comp_def, List.sum_map_range]
  rw [fieldOfBits, fieldOfBits, ofBits, ofBits, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  rw [smul_mul_smul_comm, htab.2 u w]
  cases a.getD u false <;> cases b.getD w false <;>
    simp

/-- A fold of products in coordinates, skipping the elements with `c x`, multiplies the selected
factors. -/
theorem fieldOfBits_foldl_ite {B : Basis (Fin n) (ZMod 2) F} {tab : List (List (List Bool))}
    (htab : IsMulTable B tab) {X : Type*} (c : X → Prop) [DecidablePred c]
    (f : X → List Bool) (l : List X) (init : List Bool) :
    fieldOfBits B (l.foldl (fun acc x => if c x then acc else fieldMul tab acc (f x)) init) =
      fieldOfBits B init *
        ((l.filter fun x => !decide (c x)).map fun x => fieldOfBits B (f x)).prod := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, List.filter_cons]
    by_cases hx : c x
    · simp [hx]
    · simp only [hx, ↓reduceIte, decide_false, Bool.not_false, List.map_cons, List.prod_cons,
        fieldOfBits_fieldMul htab]
      ring

/-- A fold of products in coordinates multiplies all the factors. -/
theorem fieldOfBits_foldl_fieldMul {B : Basis (Fin n) (ZMod 2) F}
    {tab : List (List (List Bool))} (htab : IsMulTable B tab) {X : Type*} (f : X → List Bool)
    (l : List X) (init : List Bool) :
    fieldOfBits B (l.foldl (fun acc x => fieldMul tab acc (f x)) init) =
      fieldOfBits B init * (l.map fun x => fieldOfBits B (f x)).prod := by
  simpa using fieldOfBits_foldl_ite htab (fun _ : X => False) f l init

/-- The traces of the basis elements, as bits: the trace of `B u` is the sum over `v` of the
coordinate `v` of `B u * B v`. -/
def traceVector (tab : List (List (List Bool))) : List Bool :=
  (List.range tab.length).map fun u =>
    ((List.range tab.length).map fun v => (tableEntry tab u v).getD v false).foldl xor false

/-- **The trace as a bit**: with a multiplication table of the basis `B`,
`listDot (traceVector tab) a` is the trace over `ZMod 2` of the element with coordinates `a`. -/
theorem listDot_traceVector {B : Basis (Fin n) (ZMod 2) F} {tab : List (List (List Bool))}
    (htab : IsMulTable B tab) (a : List Bool) :
    listDot (traceVector tab) a = bitEquiv (Algebra.trace (ZMod 2) F (fieldOfBits B a)) := by
  have hτ (u : Fin n) : bitEquiv.symm ((traceVector tab).getD u false) =
      Algebra.trace (ZMod 2) F (B u) := by
    rw [Algebra.trace_eq_matrix_trace B, Matrix.trace,
      List.getD_eq_getElem _ _ (by simp [traceVector, htab.1])]
    simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul,
      traceVector, List.getElem_map, List.getElem_range, htab.1,
      bitEquiv_symm_foldl_xor, List.map_map, Function.comp_def, List.sum_map_range]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [htab.2 u v, repr_fieldOfBits]
  have hlen : (traceVector tab).length = n := by simp [traceVector, htab.1]
  apply bitEquiv.symm.injective
  rw [RingEquiv.symm_apply_apply, listDot_eq_sum_getD, hlen, map_sum, fieldOfBits, ofBits, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, map_smul, smul_eq_mul, ← hτ u, mul_comm]

end Cslib.BinaryField
