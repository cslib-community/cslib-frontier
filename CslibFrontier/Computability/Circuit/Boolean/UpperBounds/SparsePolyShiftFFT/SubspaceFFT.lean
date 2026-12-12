/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT.Basic
public import CslibFrontier.Foundations.FieldTheory.Finite.LinearizedPolynomial
import CslibFrontier.Computability.Circuit.ReplicationDepth
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Ring

/-!
# Binary-tree subspace-vanishing additive FFT and interpolation in `B₂` over `BinaryField w`

Constructs pure-XOR Boolean circuits over `B₂` (`Cslib.Circuits.fullSignature 2 Bool`,
`Cslib.Circuits.fullInterpretation`) for univariate multipoint evaluation and exact inverse
interpolation over `Cslib.BinaryField w` (`𝔽_{2^w}`, `w ≠ 0`) in the normalized subspace-vanishing
polynomial basis:

* **Subspace-vanishing basis (`normSubspacePoly`, `subspaceBasisPoly`, `subspacePoint`):** for
  any `𝔽₂`-linearly independent `β : Fin k → BinaryField w` and affine coset shift `ω`, defines
  `s̄_j(X) = s_j(X) / s_j(β_j)` via `Cslib.subspacePoly`, the degree-`< 2 ^ k` basis
  `B_i(X) = ∏_{bit_j(i) = 1} s̄_j(X)`, and the `2 ^ k` evaluation points `ω + span β`.
* **Forward additive FFT (`subspaceAdditiveFftB2`) and inverse IFFT (`subspaceAdditiveIfftB2`):**
  binary-tree butterfly circuits using purely binary XOR gates (`binaryB2Cost = size`), with size
  `≤ w * (w + 1) * (k * 2 ^ (k - 1))` and depth `≤ k * (Nat.clog 2 w + 2)`, forming exact
  two-sided inverses.
* **Full-field specialization (`fullFieldAdditiveFftB2`):** evaluates on all `2 ^ w` points of
  `BinaryField w` in canonical `BinaryField.equivFin` order using `BinaryField.basis hw`.

## Main definitions

* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.basisPrefix`: prefix `β₀, …, β_{j-1}` of a basis
  family.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.normSubspacePoly`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.subspaceBasisPoly`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.subspacePoint`: normalized subspace-vanishing basis
  and affine evaluation domain in `BinaryField w`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.subspaceAdditiveFftB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.subspaceAdditiveIfftB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.fullFieldAdditiveFftB2`: forward additive FFT, exact
  inverse interpolation, and full-field `B₂` circuits.

## Main results

* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.subspacePoint_injective`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_normSubspacePoly_self`: injectivity of the
  affine evaluation domain and normalization `s̄_j(β_j) = 1`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_subspaceAdditiveFftB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.size_subspaceAdditiveFftB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.depth_subspaceAdditiveFftB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cost_binaryB2Cost_subspaceAdditiveFftB2`:
  correctness, size bound, depth bound, and pure-XOR cost of `subspaceAdditiveFftB2`
  ([GaoMateer2010], [LinChungHan2014]).
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_subspaceAdditiveIfftB2_fft`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_subspaceAdditiveFftB2_ifft`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.size_subspaceAdditiveIfftB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.depth_subspaceAdditiveIfftB2_le`: exact two-sided
  inverses and matching complexity bounds ([LinChungHan2014]).
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_fullFieldAdditiveFftB2`: full-field multipoint
  evaluation on all `2 ^ w` points of `BinaryField w`.

## Implementation notes

* Scalar multiplication by a nonzero `lam : BinaryField w` has full rank over `𝔽₂`, so every row
  of its `w × w` matrix in `BinaryField.basis hw` is nonzero and compiles directly through
  `xorLinearMapCircuit` with `≤ w * (w - 1)` XOR gates and depth `≤ Nat.clog 2 w`.
* When `lam = 0`, both `singleButterflyB2` and `singleInvButterflyB2` degenerate to a single
  `w`-gate XOR layer (`butterflyXorRightB2`), keeping all gates strictly pure binary XORs without
  constant-zero gadgets.
* The butterfly primitives (`constMulBinaryFieldB2`, `singleButterflyB2`, `singleInvButterflyB2`,
  `pairLayerB2`) stay `private` to this module so the public API exposes only the subspace basis
  and FFT/IFFT circuits.

## References

* [GaoMateer2010]
* [LinChungHan2014]
-/

public section

namespace Cslib.Circuits.Boolean.SparsePolyShiftFFT

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean.SemiCircuit
open Polynomial Finset

/-! ### 1. Normalized subspace-vanishing basis and affine coset points -/

section SubspaceBasis

variable {w k : ℕ}

/-- Prefix `β₀, …, β_{j-1}` of a basis family `β : Fin k → BinaryField w`. -/
abbrev basisPrefix (β : Fin k → BinaryField w) (j : Fin k) : Fin j.val → BinaryField w :=
  fun r => β ⟨r.val, lt_trans r.isLt j.isLt⟩

/-- Normalized subspace-vanishing polynomial `s̄_j(X) = s_j(X) / s_j(β_j)` over `BinaryField w`,
reusing `Cslib.subspacePoly`. When `β` is `𝔽₂`-linearly independent, `s̄_j` is linearized,
vanishes on `span (β₀, …, β_{j-1})`, and satisfies `s̄_j(β_j) = 1`. -/
@[expose] noncomputable def normSubspacePoly (β : Fin k → BinaryField w) (j : Fin k) :
    (BinaryField w)[X] :=
  let P := subspacePoly (basisPrefix β j)
  Polynomial.C ((P.eval (β j))⁻¹) * P

/-- The subspace-vanishing polynomial basis
`B_i(X) = ∏_{j < k, bit_j(i) = 1} normSubspacePoly β j` of degree `< 2 ^ k` over
`BinaryField w`. -/
@[expose] noncomputable def subspaceBasisPoly (β : Fin k → BinaryField w)
    (i : Fin (2 ^ k)) : (BinaryField w)[X] :=
  ∏ j : Fin k, if i.val.testBit j.val then normSubspacePoly β j else 1

/-- The `u`-th point of the affine `𝔽₂`-subspace `ω + span (β₀, …, β_{k-1})` in `BinaryField w`. -/
@[expose] noncomputable def subspacePoint (β : Fin k → BinaryField w)
    (ω : BinaryField w) (u : Fin (2 ^ k)) : BinaryField w :=
  ω + ∑ j : Fin k, if u.val.testBit j.val then β j else 0

/-- When `β : Fin k → BinaryField w` is `𝔽₂`-linearly independent, `subspacePoint β ω`
injectively enumerates the `2 ^ k` points of the affine coset `ω + span β`. -/
theorem subspacePoint_injective {β : Fin k → BinaryField w}
    (hβ : LinearIndependent (ZMod 2) β) (ω : BinaryField w) :
    Function.Injective (subspacePoint β ω) := by
  intro u₁ u₂ h
  have hsum :
      (∑ j : Fin k, if u₁.val.testBit j.val then β j else 0) =
        ∑ j : Fin k, if u₂.val.testBit j.val then β j else 0 :=
    add_left_cancel h
  have hsmul : ∀ (u : Fin (2 ^ k)) (j : Fin k),
      (if u.val.testBit j.val then β j else 0) =
        bitEquiv.symm (u.val.testBit j.val) • β j := by
    intro u j
    cases u.val.testBit j.val <;> simp
  simp_rw [hsmul] at hsum
  have hzero :
      ∑ j : Fin k,
        (bitEquiv.symm (u₁.val.testBit j.val) -
          bitEquiv.symm (u₂.val.testBit j.val)) • β j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hsum, sub_self]
  have hcoeff := Fintype.linearIndependent_iff.mp hβ _ hzero
  apply (BitString.equivFin k).symm.injective
  funext j
  rw [BitString.equivFin_symm_apply, BitString.equivFin_symm_apply]
  exact bitEquiv.symm.injective (sub_eq_zero.mp (hcoeff j))

private theorem isLinearized_normSubspacePoly (β : Fin k → BinaryField w) (j : Fin k) :
    IsLinearized (normSubspacePoly β j) :=
  (isLinearized_subspacePoly (basisPrefix β j)).C_mul _

private theorem eval_subspacePoly_basisPrefix_ne_zero (β : Fin k → BinaryField w)
    (hβ : LinearIndependent (ZMod 2) β) (j : Fin k) :
    (subspacePoly (basisPrefix β j)).eval (β j) ≠ 0 := by
  rw [ne_eq, eval_subspacePoly_eq_zero_iff]
  intro hmem
  have hsub : Set.range (basisPrefix β j) ⊆ β '' ({j}ᶜ : Set (Fin k)) := by
    rintro _ ⟨r, rfl⟩
    refine ⟨⟨r.val, lt_trans r.isLt j.isLt⟩, ?_, rfl⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff]
    exact ne_of_lt r.isLt
  have hmem' : β j ∈ Submodule.span (ZMod 2) (β '' ({j}ᶜ : Set (Fin k))) :=
    Submodule.span_mono hsub hmem
  exact hβ.notMem_span_image (by simp) hmem'

/-- For any `𝔽₂`-linearly independent family `β`, the normalized subspace-vanishing polynomial
`normSubspacePoly β j` evaluates to `1` at `β j`. -/
theorem eval_normSubspacePoly_self (β : Fin k → BinaryField w)
    (hβ : LinearIndependent (ZMod 2) β) (j : Fin k) :
    (normSubspacePoly β j).eval (β j) = 1 := by
  simp only [normSubspacePoly, Polynomial.eval_mul, Polynomial.eval_C]
  exact inv_mul_cancel₀ (eval_subspacePoly_basisPrefix_ne_zero β hβ j)

private theorem eval_normSubspacePoly_of_lt (β : Fin k → BinaryField w)
    (j r : Fin k) (hr : r.val < j.val) :
    (normSubspacePoly β j).eval (β r) = 0 := by
  simp only [normSubspacePoly, Polynomial.eval_mul, Polynomial.eval_C]
  have hzero : (subspacePoly (basisPrefix β j)).eval (β r) = 0 := by
    rw [eval_subspacePoly_eq_zero_iff]
    exact Submodule.subset_span ⟨⟨r.val, hr⟩, rfl⟩
  rw [hzero, mul_zero]

private theorem subspaceBasisPoly_succ_lo (β : Fin (k + 1) → BinaryField w) (i : Fin (2 ^ k)) :
    subspaceBasisPoly β (finLo i) = subspaceBasisPoly (Fin.init β) i := by
  simp only [subspaceBasisPoly, Fin.prod_univ_castSucc, Fin.val_last, testBit_self_of_lt i.isLt]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  rfl

private theorem subspaceBasisPoly_succ_hi (β : Fin (k + 1) → BinaryField w) (i : Fin (2 ^ k)) :
    subspaceBasisPoly β (finHi i) =
      subspaceBasisPoly (Fin.init β) i * normSubspacePoly β (Fin.last k) := by
  simp only [subspaceBasisPoly, Fin.prod_univ_castSucc, Fin.val_last,
    testBit_self_two_pow_add i.isLt, ↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.val_castSucc, testBit_two_pow_add j.isLt]
  rfl

private theorem subspacePoint_succ_lo (β : Fin (k + 1) → BinaryField w)
    (ω : BinaryField w) (u : Fin (2 ^ k)) :
    subspacePoint β ω (finLo u) = subspacePoint (Fin.init β) ω u := by
  simp only [subspacePoint, Fin.sum_univ_castSucc, Fin.val_last, testBit_self_of_lt u.isLt]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  rfl

private theorem subspacePoint_succ_hi (β : Fin (k + 1) → BinaryField w)
    (ω : BinaryField w) (u : Fin (2 ^ k)) :
    subspacePoint β ω (finHi u) = subspacePoint (Fin.init β) (ω + β (Fin.last k)) u := by
  simp only [subspacePoint, Fin.sum_univ_castSucc, Fin.val_last,
    testBit_self_two_pow_add u.isLt, ↓reduceIte]
  have hsum :
      (∑ j : Fin k, if (2 ^ k + u.val).testBit j.castSucc.val = true then β j.castSucc else 0) =
        ∑ j : Fin k, if u.val.testBit j.val = true then Fin.init β j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_castSucc, testBit_two_pow_add j.isLt, Fin.init_def]
  rw [hsum]
  ring

private theorem eval_normSubspacePoly_last_subspacePoint
    (β : Fin (k + 1) → BinaryField w) (ω : BinaryField w) (u : Fin (2 ^ k)) :
    (normSubspacePoly β (Fin.last k)).eval (subspacePoint (Fin.init β) ω u) =
      (normSubspacePoly β (Fin.last k)).eval ω := by
  have hlin := isLinearized_normSubspacePoly β (Fin.last k)
  rw [subspacePoint, hlin.eval_add]
  have hsum0 : (normSubspacePoly β (Fin.last k)).eval
      (∑ j : Fin k, if u.val.testBit j.val = true then Fin.init β j else 0) = 0 := by
    have hmap := map_sum hlin.toLinearMap
      (fun j : Fin k => if u.val.testBit j.val = true then Fin.init β j else 0) Finset.univ
    change hlin.toLinearMap _ = 0
    rw [hmap]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs
    · exact eval_normSubspacePoly_of_lt β (Fin.last k) j.castSucc j.isLt
    · exact hlin.eval_zero
  rw [hsum0, add_zero]

private theorem subspaceBasisPoly_sum_split (β : Fin (k + 1) → BinaryField w)
    (c : Fin (2 ^ (k + 1)) → BinaryField w) :
    (∑ i : Fin (2 ^ (k + 1)), Polynomial.C (c i) * subspaceBasisPoly β i) =
      (∑ i : Fin (2 ^ k), Polynomial.C (c (finLo i)) * subspaceBasisPoly (Fin.init β) i) +
      (∑ i : Fin (2 ^ k), Polynomial.C (c (finHi i)) * subspaceBasisPoly (Fin.init β) i) *
        normSubspacePoly β (Fin.last k) := by
  have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := (two_pow_succ_eq k).symm
  rw [← Fin.sum_congr' _ h2, Fin.sum_univ_add, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    change Polynomial.C (c (finLo i)) * subspaceBasisPoly β (finLo i) = _
    rw [subspaceBasisPoly_succ_lo]
  · refine Finset.sum_congr rfl fun i _ => ?_
    change Polynomial.C (c (finHi i)) * subspaceBasisPoly β (finHi i) = _
    rw [subspaceBasisPoly_succ_hi, mul_assoc]

end SubspaceBasis

/-! ### 2. Pure-XOR `BinaryField w` scalar multiplication and butterfly gadgets -/

section FieldButterfly

variable {w : ℕ}

/-- Boolean `w × w` matrix representing left multiplication by `lam : BinaryField w` in the power
basis `BinaryField.basis hw`. -/
private noncomputable def mulMatrixBinaryField (hw : w ≠ 0) (lam : BinaryField w) :
    Fin w → Fin w → Bool :=
  fun j i => BinaryField.equivBits hw (lam * BinaryField.basis hw i) j

private theorem equivBits_sum_smul (hw : w ≠ 0) {ι : Type*} (s : Finset ι)
    (c : ι → ZMod 2) (v : ι → BinaryField w) (j : Fin w) :
    BinaryField.equivBits hw (∑ i ∈ s, c i • v i) j =
      bitEquiv (∑ i ∈ s, if BinaryField.equivBits hw (v i) j then c i else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Bool.zero_eq_false]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, Pi.add_apply, ih, map_add,
      Bool.add_eq_xor]
    congr 1
    have hc : c a = 0 ∨ c a = 1 :=
      (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (c a)
    rcases hc with h0 | h1
    · rw [h0, zero_smul, map_zero]
      split_ifs <;> rfl
    · rw [h1, one_smul]
      cases hb : BinaryField.equivBits hw (v a) j
      · simp [Bool.zero_eq_false]
      · simp [Bool.one_eq_true]

private theorem mulMatrixBinaryField_row_nonempty (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) (j : Fin w) :
    ∃ i : Fin w, mulMatrixBinaryField hw lam j i = true := by
  by_contra hall
  push Not at hall
  have hfalse : ∀ i : Fin w, mulMatrixBinaryField hw lam j i = false := fun i =>
    Bool.eq_false_iff.mpr (hall i)
  -- Since `lam ≠ 0`, `y = lam⁻¹ * e_j` maps to `e_j`, which has bit `j` equal to `true`.
  let y : BinaryField w := lam⁻¹ * BinaryField.basis hw j
  have hy : lam * y = BinaryField.basis hw j := by
    simp only [y, ← mul_assoc, mul_inv_cancel₀ hlam, one_mul]
  have h1 : BinaryField.equivBits hw (lam * y) j = true := by
    rw [hy, BinaryField.equivBits_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    rfl
  -- Expanding `lam * y` in the basis shows row `j` being all-false forces bit `j` to be `false`.
  have hexp : lam * y =
      ∑ i : Fin w,
        bitEquiv.symm (BinaryField.equivBits hw y i) • (lam * BinaryField.basis hw i) := by
    conv_lhs =>
      rw [← (BinaryField.equivBits hw).symm_apply_apply y, BinaryField.equivBits_symm_apply,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.mul_smul_comm]
  have h2 : BinaryField.equivBits hw (lam * y) j = false := by
    rw [hexp, equivBits_sum_smul]
    have hsum0 : (∑ i : Fin w,
        if BinaryField.equivBits hw (lam * BinaryField.basis hw i) j = true then
          bitEquiv.symm (BinaryField.equivBits hw y i)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      change (if mulMatrixBinaryField hw lam j i = true then _ else 0) = 0
      rw [hfalse i]
      simp
    rw [hsum0]
    rfl
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- Pure-XOR `B₂` circuit for scalar multiplication `x ↦ lam * x` (`lam ≠ 0`) in `BinaryField w`,
using at most `w * (w - 1)` XOR gates and depth at most `Nat.clog 2 w`. -/
private noncomputable def constMulBinaryFieldB2 (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) : Circuit (fullSignature 2 Bool) w w :=
  xorLinearMapCircuit (mulMatrixBinaryField hw lam) (mulMatrixBinaryField_row_nonempty hw hlam)

private theorem eval_constMulBinaryFieldB2 (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) (v : BinaryField w) :
    (constMulBinaryFieldB2 hw hlam).eval fullInterpretation (BinaryField.equivBits hw v) =
      BinaryField.equivBits hw (lam * v) := by
  funext j
  rw [constMulBinaryFieldB2, eval_xorLinearMapCircuit]
  have hexp : lam * v =
      ∑ i : Fin w,
        bitEquiv.symm (BinaryField.equivBits hw v i) • (lam * BinaryField.basis hw i) := by
    conv_lhs =>
      rw [← (BinaryField.equivBits hw).symm_apply_apply v, BinaryField.equivBits_symm_apply,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.mul_smul_comm]
  rw [hexp, equivBits_sum_smul]
  rfl

/-- Shared butterfly stage `(u, v) ↦ (u, u ⊕ v)`. -/
private def butterflyXorRightB2 (w : ℕ) : Circuit (fullSignature 2 Bool) (w + w) (w + w) :=
  (Circuit.wiring (fullSignature 2 Bool) (Fin.castAdd w)).append
    (Circuit.pi fun j : Fin w => xorGate (Fin.castAdd w j) (Fin.natAdd w j))

/-- Shared butterfly stage `(u, v) ↦ ((u, lam * v), v)`. -/
private noncomputable def butterflyMulStageB2 (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) : Circuit (fullSignature 2 Bool) (w + w) ((w + w) + w) :=
  let copyLeft := Circuit.wiring (fullSignature 2 Bool) (Fin.castAdd w)
  let copyRight := Circuit.wiring (fullSignature 2 Bool) (Fin.natAdd w)
  (copyLeft.append ((constMulBinaryFieldB2 hw hlam).comp copyRight)).append copyRight

/-- Shared butterfly stage `((u, z), v) ↦ (u ⊕ z, v)`. -/
private def butterflyXorLeftB2 (w : ℕ) : Circuit (fullSignature 2 Bool) ((w + w) + w) (w + w) :=
  (Circuit.pi fun j : Fin w =>
    xorGate (Fin.castAdd w (Fin.castAdd w j)) (Fin.castAdd w (Fin.natAdd w j))).append
    (Circuit.wiring (fullSignature 2 Bool) (Fin.natAdd (w + w)))

/-- Single `BinaryField w` additive-FFT butterfly `(u, v) ↦ (u + lam * v, u + lam * v + v)` in
pure XOR `B₂` gates (`size ≤ w * (w + 1)`, `depth ≤ Nat.clog 2 w + 2`). -/
private noncomputable def singleButterflyB2 (hw : w ≠ 0) (lam : BinaryField w) :
    Circuit (fullSignature 2 Bool) (w + w) (w + w) :=
  if hlam : lam = 0 then
    butterflyXorRightB2 w
  else
    (butterflyXorRightB2 w).comp ((butterflyXorLeftB2 w).comp (butterflyMulStageB2 hw hlam))

/-- Single `BinaryField w` inverse additive-FFT butterfly
`(h₀, h₁) ↦ (h₀ + lam * (h₀ + h₁), h₀ + h₁)` in pure XOR `B₂` gates
(`size ≤ w * (w + 1)`, `depth ≤ Nat.clog 2 w + 2`). -/
private noncomputable def singleInvButterflyB2 (hw : w ≠ 0) (lam : BinaryField w) :
    Circuit (fullSignature 2 Bool) (w + w) (w + w) :=
  if hlam : lam = 0 then
    butterflyXorRightB2 w
  else
    (butterflyXorLeftB2 w).comp ((butterflyMulStageB2 hw hlam).comp (butterflyXorRightB2 w))

private theorem equivBits_add_apply (hw : w ≠ 0) (u v : BinaryField w) (j : Fin w) :
    BinaryField.equivBits hw (u + v) j =
      (BinaryField.equivBits hw u j ^^ BinaryField.equivBits hw v j) := by
  rw [map_add, Pi.add_apply, Bool.add_eq_xor]

private theorem eval_butterflyXorRightB2 (hw : w ≠ 0) (u v : BinaryField w) :
    (butterflyXorRightB2 w).eval fullInterpretation
      (Fin.append (BinaryField.equivBits hw u) (BinaryField.equivBits hw v)) =
      Fin.append (BinaryField.equivBits hw u) (BinaryField.equivBits hw (u + v)) := by
  funext p
  induction p using Fin.addCases with
  | left j => simp only [butterflyXorRightB2, circuit_simps]
  | right j => simp only [butterflyXorRightB2, circuit_simps, eval_xorGate, equivBits_add_apply]

private theorem eval_butterflyXorLeft_mulStageB2 (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) (u v : BinaryField w) :
    ((butterflyXorLeftB2 w).comp (butterflyMulStageB2 hw hlam)).eval fullInterpretation
      (Fin.append (BinaryField.equivBits hw u) (BinaryField.equivBits hw v)) =
      Fin.append (BinaryField.equivBits hw (u + lam * v)) (BinaryField.equivBits hw v) := by
  have hcomp_v :
      ((constMulBinaryFieldB2 hw hlam).comp
        (Circuit.wiring (fullSignature 2 Bool) (Fin.natAdd w))).eval fullInterpretation
        (Fin.append (BinaryField.equivBits hw u) (BinaryField.equivBits hw v)) =
        BinaryField.equivBits hw (lam * v) := by
    simp only [circuit_simps, Fin.append_comp_natAdd, eval_constMulBinaryFieldB2]
  funext p
  induction p using Fin.addCases with
  | left j =>
    simp only [butterflyXorLeftB2, butterflyMulStageB2, circuit_simps, eval_xorGate, hcomp_v,
      equivBits_add_apply]
  | right j =>
    simp only [butterflyXorLeftB2, butterflyMulStageB2, circuit_simps]

private theorem eval_singleButterflyB2 (hw : w ≠ 0) (lam u v : BinaryField w) :
    (singleButterflyB2 hw lam).eval fullInterpretation
      (Fin.append (BinaryField.equivBits hw u) (BinaryField.equivBits hw v)) =
      Fin.append (BinaryField.equivBits hw (u + lam * v))
        (BinaryField.equivBits hw (u + lam * v + v)) := by
  fun_cases singleButterflyB2 hw lam with
  | case1 hlam =>
    subst hlam
    simpa only [zero_mul, add_zero] using eval_butterflyXorRightB2 hw u v
  | case2 hlam =>
    rw [Circuit.eval_comp, eval_butterflyXorLeft_mulStageB2 hw hlam u v,
      eval_butterflyXorRightB2 hw (u + lam * v) v]

private theorem eval_singleInvButterflyB2 (hw : w ≠ 0) (lam h0 h1 : BinaryField w) :
    (singleInvButterflyB2 hw lam).eval fullInterpretation
      (Fin.append (BinaryField.equivBits hw h0) (BinaryField.equivBits hw h1)) =
      Fin.append (BinaryField.equivBits hw (h0 + lam * (h0 + h1)))
        (BinaryField.equivBits hw (h0 + h1)) := by
  fun_cases singleInvButterflyB2 hw lam with
  | case1 hlam =>
    subst hlam
    simpa only [zero_mul, add_zero] using eval_butterflyXorRightB2 hw h0 h1
  | case2 hlam =>
    rw [Circuit.eval_comp, Circuit.eval_comp, eval_butterflyXorRightB2 hw h0 h1,
      ← Circuit.eval_comp, eval_butterflyXorLeft_mulStageB2 hw hlam h0 (h0 + h1)]

private theorem size_butterflyXorRightB2 (w : ℕ) : (butterflyXorRightB2 w).size = w := by
  simp [butterflyXorRightB2, circuit_simps]

private theorem size_butterflyXorLeftB2 (w : ℕ) : (butterflyXorLeftB2 w).size = w := by
  simp [butterflyXorLeftB2, circuit_simps]

private theorem size_butterflyMulStageB2_le (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) : (butterflyMulStageB2 hw hlam).size ≤ w * (w - 1) := by
  simp only [butterflyMulStageB2, circuit_simps, Nat.zero_add, Nat.add_zero]
  exact size_xorLinearMapCircuit_le _ _

private theorem depth_butterflyXorRightB2_le (w : ℕ) : (butterflyXorRightB2 w).depth ≤ 1 := by
  circuit_bound [butterflyXorRightB2, depth_xorGate]

private theorem depth_butterflyXorLeftB2_le (w : ℕ) : (butterflyXorLeftB2 w).depth ≤ 1 := by
  circuit_bound [butterflyXorLeftB2, depth_xorGate]

private theorem depth_butterflyMulStageB2_le (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) : (butterflyMulStageB2 hw hlam).depth ≤ Nat.clog 2 w := by
  have : (constMulBinaryFieldB2 hw hlam).depth ≤ Nat.clog 2 w := depth_xorLinearMapCircuit_le _ _
  circuit_bound [butterflyMulStageB2]

private theorem nat_butterfly_stage_size_le (hw : w ≠ 0) {m : ℕ} (hm : m ≤ w * (w - 1)) :
    m + w + w ≤ w * (w + 1) := by
  rcases w with _ | w'
  · exact absurd rfl hw
  · simp only [Nat.add_sub_cancel] at hm
    nlinarith

private theorem size_singleButterflyB2_le (hw : w ≠ 0) (lam : BinaryField w) :
    (singleButterflyB2 hw lam).size ≤ w * (w + 1) := by
  fun_cases singleButterflyB2 hw lam with
  | case1 =>
    rw [size_butterflyXorRightB2]
    nlinarith
  | case2 hlam =>
    simp only [circuit_simps, size_butterflyXorRightB2, size_butterflyXorLeftB2]
    exact nat_butterfly_stage_size_le hw (size_butterflyMulStageB2_le hw hlam)

private theorem size_singleInvButterflyB2_le (hw : w ≠ 0) (lam : BinaryField w) :
    (singleInvButterflyB2 hw lam).size ≤ w * (w + 1) := by
  fun_cases singleInvButterflyB2 hw lam with
  | case1 =>
    rw [size_butterflyXorRightB2]
    nlinarith
  | case2 hlam =>
    simp only [circuit_simps, size_butterflyXorRightB2, size_butterflyXorLeftB2]
    have h := nat_butterfly_stage_size_le hw (size_butterflyMulStageB2_le hw hlam)
    omega

private theorem depth_singleButterflyB2_le (hw : w ≠ 0) (lam : BinaryField w) :
    (singleButterflyB2 hw lam).depth ≤ Nat.clog 2 w + 2 := by
  fun_cases singleButterflyB2 hw lam with
  | case1 => exact (depth_butterflyXorRightB2_le w).trans (by omega)
  | case2 hlam =>
    have := depth_butterflyXorRightB2_le w
    have := depth_butterflyXorLeftB2_le w
    have := depth_butterflyMulStageB2_le hw hlam
    circuit_bound

private theorem depth_singleInvButterflyB2_le (hw : w ≠ 0) (lam : BinaryField w) :
    (singleInvButterflyB2 hw lam).depth ≤ Nat.clog 2 w + 2 := by
  fun_cases singleInvButterflyB2 hw lam with
  | case1 => exact (depth_butterflyXorRightB2_le w).trans (by omega)
  | case2 hlam =>
    have := depth_butterflyXorLeftB2_le w
    have := depth_butterflyMulStageB2_le hw hlam
    have := depth_butterflyXorRightB2_le w
    circuit_bound

private theorem cost_binaryB2Cost_singleButterflyB2 (hw : w ≠ 0) (lam : BinaryField w) :
    (singleButterflyB2 hw lam).program.cost binaryB2Cost = (singleButterflyB2 hw lam).size := by
  fun_cases singleButterflyB2 hw lam
  · simp only [butterflyXorRightB2, circuit_simps]
    simp_rw [cost_binaryB2Cost_xorGate, size_xorGate]
  · simp only [butterflyXorRightB2, butterflyXorLeftB2, butterflyMulStageB2, constMulBinaryFieldB2]
    simp only [circuit_simps, cost_binaryB2Cost_xorLinearMapCircuit]
    simp_rw [cost_binaryB2Cost_xorGate, size_xorGate]

private theorem bitString_eq_append_equivBits (hw : w ≠ 0) (x : BitString (w + w)) :
    x = Fin.append (BinaryField.equivBits hw ((BinaryField.equivBits hw).symm (x ∘ Fin.castAdd w)))
      (BinaryField.equivBits hw ((BinaryField.equivBits hw).symm (x ∘ Fin.natAdd w))) := by
  funext p
  induction p using Fin.addCases with
  | left j => simp only [Fin.append_left, AddEquiv.apply_symm_apply, Function.comp_apply]
  | right j => simp only [Fin.append_right, AddEquiv.apply_symm_apply, Function.comp_apply]

private theorem eval_singleInvButterflyB2_butterfly (hw : w ≠ 0) (lam : BinaryField w)
    (x : BitString (w + w)) :
    (singleInvButterflyB2 hw lam).eval fullInterpretation
      ((singleButterflyB2 hw lam).eval fullInterpretation x) = x := by
  set u := (BinaryField.equivBits hw).symm (x ∘ Fin.castAdd w)
  set v := (BinaryField.equivBits hw).symm (x ∘ Fin.natAdd w)
  rw [bitString_eq_append_equivBits hw x, eval_singleButterflyB2, eval_singleInvButterflyB2]
  have h1 : u + lam * v + (u + lam * v + v) = v := by
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have h2 : u + lam * v + lam * v = u := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [h1, h2]

private theorem eval_singleButterflyB2_invButterfly (hw : w ≠ 0) (lam : BinaryField w)
    (x : BitString (w + w)) :
    (singleButterflyB2 hw lam).eval fullInterpretation
      ((singleInvButterflyB2 hw lam).eval fullInterpretation x) = x := by
  set h0 := (BinaryField.equivBits hw).symm (x ∘ Fin.castAdd w)
  set h1 := (BinaryField.equivBits hw).symm (x ∘ Fin.natAdd w)
  rw [bitString_eq_append_equivBits hw x, eval_singleInvButterflyB2, eval_singleButterflyB2]
  have ha : h0 + lam * (h0 + h1) + lam * (h0 + h1) = h0 := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hb : h0 + (h0 + h1) = h1 := by
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rw [ha, hb]

end FieldButterfly

/-! ### 3. Replicated pair-butterfly layer across `2 ^ k` field-element pairs -/

section PairLayer

variable {w : ℕ}

/-- Input-packing index map for `pairLayerB2`: pairs coordinates `i` and `2 ^ k + i`. -/
private def packInIdx (k : ℕ) (p : Fin (2 ^ k * (w + w))) : Fin (2 ^ (k + 1) * w) :=
  let iq := finProdFinEquiv.symm p
  if hq : iq.2.val < w then
    finProdFinEquiv (finLo iq.1, ⟨iq.2.val, hq⟩)
  else
    finProdFinEquiv (finHi iq.1, ⟨iq.2.val - w, by omega⟩)

/-- Apply a two-element `BinaryField w` butterfly across `2 ^ k` pairs of `w`-bit blocks. -/
private def pairLayerB2 (k : ℕ)
    (bf : Circuit (fullSignature 2 Bool) (w + w) (w + w)) :
    Circuit (fullSignature 2 Bool) (2 ^ (k + 1) * w) (2 ^ (k + 1) * w) :=
  let packIn : Circuit (fullSignature 2 Bool) (2 ^ (k + 1) * w) (2 ^ k * (w + w)) :=
    Circuit.wiring (fullSignature 2 Bool) (packInIdx k)
  let unpackOut : Circuit (fullSignature 2 Bool) (2 ^ k * (w + w)) (2 ^ (k + 1) * w) :=
    Circuit.wiring (fullSignature 2 Bool) fun p : Fin (2 ^ (k + 1) * w) =>
      let ij := finProdFinEquiv.symm p
      let i : Fin (2 ^ (k + 1)) := ij.1
      let j : Fin w := ij.2
      if hi : i.val < 2 ^ k then
        finProdFinEquiv (⟨i.val, hi⟩, Fin.castAdd w j)
      else
        finProdFinEquiv
          (⟨i.val - 2 ^ k, by
            have := i.isLt
            have := two_pow_succ_eq k
            omega⟩,
            Fin.natAdd w j)
  unpackOut.comp ((bf.replicate (2 ^ k)).comp packIn)

private theorem size_pairLayerB2 (k : ℕ)
    (bf : Circuit (fullSignature 2 Bool) (w + w) (w + w)) :
    (pairLayerB2 k bf).size = 2 ^ k * bf.size := by
  simp only [pairLayerB2, circuit_simps, Circuit.size_replicate, Nat.zero_add, Nat.add_zero]

private theorem depth_pairLayerB2_le (k : ℕ)
    (bf : Circuit (fullSignature 2 Bool) (w + w) (w + w)) :
    (pairLayerB2 k bf).depth ≤ bf.depth := by
  circuit_bound [pairLayerB2]

private theorem cost_binaryB2Cost_pairLayerB2 (k : ℕ)
    (bf : Circuit (fullSignature 2 Bool) (w + w) (w + w)) :
    (pairLayerB2 k bf).program.cost binaryB2Cost = 2 ^ k * bf.program.cost binaryB2Cost := by
  simp only [pairLayerB2, circuit_simps, Circuit.cost_program_replicate, Nat.zero_add,
    Nat.add_zero]

private abbrev pairBlock {k : ℕ} (x : BitString (2 ^ (k + 1) * w)) (i : Fin (2 ^ k)) :
    BitString (w + w) :=
  Fin.append
    (fun b : Fin w => x (finProdFinEquiv (finLo i, b)))
    (fun b : Fin w => x (finProdFinEquiv (finHi i, b)))

private theorem packIn_block_eq (k : ℕ) (x : BitString (2 ^ (k + 1) * w)) (i : Fin (2 ^ k)) :
    BitString.block (x ∘ packInIdx k) i = pairBlock x i := by
  funext q
  simp only [BitString.block_apply, Function.comp_apply, packInIdx, Equiv.symm_apply_apply]
  induction q using Fin.addCases with
  | left b =>
    simp only [Fin.val_castAdd, b.isLt, ↓reduceDIte, pairBlock, Fin.append_left]
  | right b =>
    have hge : ¬ (Fin.natAdd w b).val < w := by simp
    simp only [hge, ↓reduceDIte, pairBlock, Fin.append_right]
    have hsub : (⟨(Fin.natAdd w b).val - w, by omega⟩ : Fin w) = b := by
      apply Fin.ext
      change (Fin.natAdd w b).val - w = b.val
      rw [Fin.val_natAdd, Nat.add_sub_cancel_left]
    rw [hsub]

private theorem eval_pairLayerB2_lo (k : ℕ)
    (bf : Circuit (fullSignature 2 Bool) (w + w) (w + w))
    (x : BitString (2 ^ (k + 1) * w)) (i : Fin (2 ^ k)) (j : Fin w) :
    (pairLayerB2 k bf).eval fullInterpretation x (finProdFinEquiv (finLo i, j)) =
      bf.eval fullInterpretation (pairBlock x i) (Fin.castAdd w j) := by
  simp only [pairLayerB2, circuit_simps, Equiv.symm_apply_apply, i.isLt, ↓reduceDIte]
  rw [Circuit.eval_replicate_apply, packIn_block_eq]

private theorem eval_pairLayerB2_hi (k : ℕ)
    (bf : Circuit (fullSignature 2 Bool) (w + w) (w + w))
    (x : BitString (2 ^ (k + 1) * w)) (i : Fin (2 ^ k)) (j : Fin w) :
    (pairLayerB2 k bf).eval fullInterpretation x (finProdFinEquiv (finHi i, j)) =
      bf.eval fullInterpretation (pairBlock x i) (Fin.natAdd w j) := by
  have hge : ¬ 2 ^ k + i.val < 2 ^ k := by omega
  simp only [pairLayerB2, circuit_simps, Equiv.symm_apply_apply, hge, ↓reduceDIte]
  have hi_sub : (⟨2 ^ k + i.val - 2 ^ k, by
      have := i.isLt
      have := two_pow_succ_eq k
      omega⟩ : Fin (2 ^ k)) = i :=
    Fin.ext (Nat.add_sub_cancel_left (2 ^ k) i.val)
  rw [hi_sub, Circuit.eval_replicate_apply, packIn_block_eq]

private theorem eval_pairLayerB2_ext (k : ℕ)
    (bf : Circuit (fullSignature 2 Bool) (w + w) (w + w))
    (x y : BitString (2 ^ (k + 1) * w))
    (hlo : ∀ (i' : Fin (2 ^ k)) (j : Fin w),
      (pairLayerB2 k bf).eval fullInterpretation x (finProdFinEquiv (finLo i', j)) =
        y (finProdFinEquiv (finLo i', j)))
    (hhi : ∀ (i' : Fin (2 ^ k)) (j : Fin w),
      (pairLayerB2 k bf).eval fullInterpretation x (finProdFinEquiv (finHi i', j)) =
        y (finProdFinEquiv (finHi i', j))) :
    (pairLayerB2 k bf).eval fullInterpretation x = y := by
  have h2 := two_pow_succ_eq k
  funext p
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  by_cases hi : i.val < 2 ^ k
  · exact hlo ⟨i.val, hi⟩ j
  · have hi_eq : i = finHi ⟨i.val - 2 ^ k, by omega⟩ :=
      Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hi)).symm
    rw [hi_eq]
    exact hhi ⟨i.val - 2 ^ k, by omega⟩ j

private theorem eval_pairLayerB2_inv (k : ℕ)
    (bf bfInv : Circuit (fullSignature 2 Bool) (w + w) (w + w))
    (hinv : ∀ y, bfInv.eval fullInterpretation (bf.eval fullInterpretation y) = y)
    (x : BitString (2 ^ (k + 1) * w)) :
    (pairLayerB2 k bfInv).eval fullInterpretation
      ((pairLayerB2 k bf).eval fullInterpretation x) = x := by
  have hpair : ∀ i' : Fin (2 ^ k),
      pairBlock ((pairLayerB2 k bf).eval fullInterpretation x) i' =
        bf.eval fullInterpretation (pairBlock x i') := by
    intro i'
    funext q
    induction q using Fin.addCases with
    | left b =>
      rw [pairBlock, Fin.append_left]
      exact eval_pairLayerB2_lo k bf x i' b
    | right b =>
      rw [pairBlock, Fin.append_right]
      exact eval_pairLayerB2_hi k bf x i' b
  refine eval_pairLayerB2_ext k bfInv _ x (fun i' j => ?_) (fun i' j => ?_)
  · rw [eval_pairLayerB2_lo, hpair i', hinv, pairBlock, Fin.append_left]
  · rw [eval_pairLayerB2_hi, hpair i', hinv, pairBlock, Fin.append_right]

end PairLayer

/-! ### 4. Forward and inverse binary-tree subspace-vanishing additive FFT circuits -/

/-- Binary-tree subspace-vanishing multipoint evaluation (additive FFT) `B₂` circuit over
`BinaryField w`: evaluates `∑_{i < 2^k} c_i * subspaceBasisPoly β i` at all `2 ^ k` points of
`ω + span β`, using purely XOR `B₂` gates. -/
noncomputable def subspaceAdditiveFftB2 {w : ℕ} (hw : w ≠ 0) :
    {k : ℕ} → (β : Fin k → BinaryField w) → BinaryField w →
      Circuit (fullSignature 2 Bool) (2 ^ k * w) (2 ^ k * w)
  | 0, _, _ => Circuit.wiring (fullSignature 2 Bool) id
  | k + 1, β, ω =>
    have hsplit : 2 ^ k * w + 2 ^ k * w = 2 ^ (k + 1) * w := by ring
    let lam := (normSubspacePoly β (Fin.last k)).eval ω
    let layer := pairLayerB2 k (singleButterflyB2 hw lam)
    let leftRec := subspaceAdditiveFftB2 hw (Fin.init β) ω
    let rightRec := subspaceAdditiveFftB2 hw (Fin.init β) (ω + β (Fin.last k))
    let splitIn := Circuit.wiring (fullSignature 2 Bool) (Fin.cast hsplit)
    let mergeOut := Circuit.wiring (fullSignature 2 Bool) (Fin.cast hsplit.symm)
    mergeOut.comp (((leftRec.parallel rightRec).comp splitIn).comp layer)

/-- Binary-tree subspace-vanishing interpolation (inverse additive FFT) `B₂` circuit over
`BinaryField w`: exact two-sided inverse of `subspaceAdditiveFftB2 hw β ω`. -/
noncomputable def subspaceAdditiveIfftB2 {w : ℕ} (hw : w ≠ 0) :
    {k : ℕ} → (β : Fin k → BinaryField w) → BinaryField w →
      Circuit (fullSignature 2 Bool) (2 ^ k * w) (2 ^ k * w)
  | 0, _, _ => Circuit.wiring (fullSignature 2 Bool) id
  | k + 1, β, ω =>
    have hsplit : 2 ^ k * w + 2 ^ k * w = 2 ^ (k + 1) * w := by ring
    let lam := (normSubspacePoly β (Fin.last k)).eval ω
    let invLayer := pairLayerB2 k (singleInvButterflyB2 hw lam)
    let leftRec := subspaceAdditiveIfftB2 hw (Fin.init β) ω
    let rightRec := subspaceAdditiveIfftB2 hw (Fin.init β) (ω + β (Fin.last k))
    let splitIn := Circuit.wiring (fullSignature 2 Bool) (Fin.cast hsplit)
    let mergeOut := Circuit.wiring (fullSignature 2 Bool) (Fin.cast hsplit.symm)
    invLayer.comp (mergeOut.comp ((leftRec.parallel rightRec).comp splitIn))

/-- Canonical full-field additive FFT `B₂` circuit evaluating a polynomial in the
subspace-vanishing basis of `BinaryField.basis hw` at all `2 ^ w` points of `BinaryField w`. -/
@[expose] noncomputable def fullFieldAdditiveFftB2 {w : ℕ} (hw : w ≠ 0) :
    Circuit (fullSignature 2 Bool) (2 ^ w * w) (2 ^ w * w) :=
  subspaceAdditiveFftB2 hw (BinaryField.basis hw) 0

section AdditiveFftProofs

variable {w k : ℕ}

private theorem encodeFieldVec_split (hw : w ≠ 0) (c : Fin (2 ^ (k + 1)) → BinaryField w)
    (hsplit : 2 ^ k * w + 2 ^ k * w = 2 ^ (k + 1) * w) :
    (encodeFieldVec hw c) ∘ Fin.cast hsplit =
      Fin.append (encodeFieldVec hw (c ∘ finLo)) (encodeFieldVec hw (c ∘ finHi)) := by
  funext p
  induction p using Fin.addCases with
  | left q =>
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [Function.comp_apply, Fin.append_left, encodeFieldVec, Equiv.symm_apply_apply]
    have heq : Fin.cast hsplit (Fin.castAdd (2 ^ k * w) (finProdFinEquiv (i, j))) =
        finProdFinEquiv (finLo i, j) := by
      apply Fin.ext
      simp [finProdFinEquiv]
    rw [heq, Equiv.symm_apply_apply]
  | right q =>
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [Function.comp_apply, Fin.append_right, encodeFieldVec, Equiv.symm_apply_apply]
    have heq : Fin.cast hsplit (Fin.natAdd (2 ^ k * w) (finProdFinEquiv (i, j))) =
        finProdFinEquiv (finHi i, j) := by
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_natAdd, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
      ring
    rw [heq, Equiv.symm_apply_apply]

/-- Post-butterfly coefficient vector for one additive-FFT stage with twist scalar `lam`. -/
private noncomputable def butterflyVec (lam : BinaryField w)
    (c : Fin (2 ^ (k + 1)) → BinaryField w) : Fin (2 ^ (k + 1)) → BinaryField w := fun i =>
  if hi : i.val < 2 ^ k then
    c (finLo ⟨i.val, hi⟩) + lam * c (finHi ⟨i.val, hi⟩)
  else
    let i' : Fin (2 ^ k) := ⟨i.val - 2 ^ k, by
      have := i.isLt
      have := two_pow_succ_eq k
      omega⟩
    c (finLo i') + lam * c (finHi i') + c (finHi i')

private theorem butterflyVec_finLo (lam : BinaryField w)
    (c : Fin (2 ^ (k + 1)) → BinaryField w) (i : Fin (2 ^ k)) :
    butterflyVec lam c (finLo i) = c (finLo i) + lam * c (finHi i) := by
  simp only [butterflyVec, i.isLt, ↓reduceDIte]

private theorem butterflyVec_finHi (lam : BinaryField w)
    (c : Fin (2 ^ (k + 1)) → BinaryField w) (i : Fin (2 ^ k)) :
    butterflyVec lam c (finHi i) = c (finLo i) + lam * c (finHi i) + c (finHi i) := by
  have hge : ¬ 2 ^ k + i.val < 2 ^ k := by omega
  have hi_sub : (⟨2 ^ k + i.val - 2 ^ k, by
      have := i.isLt
      have := two_pow_succ_eq k
      omega⟩ : Fin (2 ^ k)) = i :=
    Fin.ext (Nat.add_sub_cancel_left (2 ^ k) i.val)
  simp only [butterflyVec, hge, ↓reduceDIte, hi_sub]

private theorem eval_pairLayerB2_singleButterfly (hw : w ≠ 0) (lam : BinaryField w)
    (c : Fin (2 ^ (k + 1)) → BinaryField w) :
    (pairLayerB2 k (singleButterflyB2 hw lam)).eval fullInterpretation (encodeFieldVec hw c) =
      encodeFieldVec hw (butterflyVec lam c) := by
  have harg : ∀ i' : Fin (2 ^ k),
      pairBlock (encodeFieldVec hw c) i' =
        Fin.append (BinaryField.equivBits hw (c (finLo i')))
          (BinaryField.equivBits hw (c (finHi i'))) := by
    intro i'
    funext q
    induction q using Fin.addCases with
    | left b => simp only [pairBlock, Fin.append_left, encodeFieldVec, Equiv.symm_apply_apply]
    | right b => simp only [pairBlock, Fin.append_right, encodeFieldVec, Equiv.symm_apply_apply]
  refine eval_pairLayerB2_ext k _ _ _ (fun i' j => ?_) (fun i' j => ?_)
  · rw [eval_pairLayerB2_lo, harg i', eval_singleButterflyB2, Fin.append_left]
    simp only [encodeFieldVec, Equiv.symm_apply_apply, butterflyVec_finLo]
  · rw [eval_pairLayerB2_hi, harg i', eval_singleButterflyB2, Fin.append_right]
    simp only [encodeFieldVec, Equiv.symm_apply_apply, butterflyVec_finHi]

private theorem decodeFieldVec_subspaceAdditiveFftB2_succ_lo (hw : w ≠ 0)
    (β : Fin (k + 1) → BinaryField w) (ω : BinaryField w)
    (c : Fin (2 ^ (k + 1)) → BinaryField w) (u' : Fin (2 ^ k)) :
    decodeFieldVec hw
      ((subspaceAdditiveFftB2 hw β ω).eval fullInterpretation (encodeFieldVec hw c)) (finLo u') =
      decodeFieldVec hw
        ((subspaceAdditiveFftB2 hw (Fin.init β) ω).eval fullInterpretation
          (encodeFieldVec hw fun i =>
            c (finLo i) + (normSubspacePoly β (Fin.last k)).eval ω * c (finHi i))) u' := by
  have hsplit : 2 ^ k * w + 2 ^ k * w = 2 ^ (k + 1) * w := by ring
  let lam := (normSubspacePoly β (Fin.last k)).eval ω
  have hlayer := eval_pairLayerB2_singleButterfly hw lam c
  have hsplit_hVec := encodeFieldVec_split hw (butterflyVec lam c) hsplit
  have hVec_lo : butterflyVec lam c ∘ finLo = fun i => c (finLo i) + lam * c (finHi i) :=
    funext fun i => butterflyVec_finLo lam c i
  simp only [decodeFieldVec]
  congr 1
  funext j
  simp only [subspaceAdditiveFftB2, circuit_simps, Circuit.eval_parallel]
  have hcast : Fin.cast hsplit.symm (finProdFinEquiv (finLo u', j)) =
      Fin.castAdd (2 ^ k * w) (finProdFinEquiv (u', j)) := by
    apply Fin.ext
    simp [finProdFinEquiv]
  rw [hcast, Fin.append_left]
  change (subspaceAdditiveFftB2 hw (Fin.init β) ω).eval fullInterpretation
    (((pairLayerB2 k (singleButterflyB2 hw lam)).eval fullInterpretation
      (encodeFieldVec hw c) ∘ Fin.cast hsplit) ∘ Fin.castAdd (2 ^ k * w))
    (finProdFinEquiv (u', j)) = _
  rw [hlayer, hsplit_hVec, Fin.append_comp_castAdd, hVec_lo]

private theorem decodeFieldVec_subspaceAdditiveFftB2_succ_hi (hw : w ≠ 0)
    (β : Fin (k + 1) → BinaryField w) (ω : BinaryField w)
    (c : Fin (2 ^ (k + 1)) → BinaryField w) (u' : Fin (2 ^ k)) :
    decodeFieldVec hw
      ((subspaceAdditiveFftB2 hw β ω).eval fullInterpretation (encodeFieldVec hw c)) (finHi u') =
      decodeFieldVec hw
        ((subspaceAdditiveFftB2 hw (Fin.init β) (ω + β (Fin.last k))).eval fullInterpretation
          (encodeFieldVec hw fun i =>
            c (finLo i) + (normSubspacePoly β (Fin.last k)).eval ω * c (finHi i) +
              c (finHi i))) u' := by
  have hsplit : 2 ^ k * w + 2 ^ k * w = 2 ^ (k + 1) * w := by ring
  let lam := (normSubspacePoly β (Fin.last k)).eval ω
  have hlayer := eval_pairLayerB2_singleButterfly hw lam c
  have hsplit_hVec := encodeFieldVec_split hw (butterflyVec lam c) hsplit
  have hVec_hi : butterflyVec lam c ∘ finHi =
      fun i => c (finLo i) + lam * c (finHi i) + c (finHi i) :=
    funext fun i => butterflyVec_finHi lam c i
  simp only [decodeFieldVec]
  congr 1
  funext j
  simp only [subspaceAdditiveFftB2, circuit_simps, Circuit.eval_parallel]
  have hcast : Fin.cast hsplit.symm (finProdFinEquiv (finHi u', j)) =
      Fin.natAdd (2 ^ k * w) (finProdFinEquiv (u', j)) := by
    apply Fin.ext
    simp only [Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_natAdd]
    ring
  rw [hcast, Fin.append_right]
  change (subspaceAdditiveFftB2 hw (Fin.init β) (ω + β (Fin.last k))).eval fullInterpretation
    (((pairLayerB2 k (singleButterflyB2 hw lam)).eval fullInterpretation
      (encodeFieldVec hw c) ∘ Fin.cast hsplit) ∘ Fin.natAdd (2 ^ k * w))
    (finProdFinEquiv (u', j)) = _
  rw [hlayer, hsplit_hVec, Fin.append_comp_natAdd, hVec_hi]

/-- **Correctness of `subspaceAdditiveFftB2`:** for every `𝔽₂`-linearly independent subspace basis
`β : Fin k → BinaryField w` and coset shift `ω`, `subspaceAdditiveFftB2 hw β ω` evaluates
`∑ i, C (c i) * subspaceBasisPoly β i` at all `2 ^ k` points `subspacePoint β ω u`
([GaoMateer2010], [LinChungHan2014]). -/
theorem eval_subspaceAdditiveFftB2 (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (hβ : LinearIndependent (ZMod 2) β) (ω : BinaryField w)
    (c : Fin (2 ^ k) → BinaryField w) (u : Fin (2 ^ k)) :
    decodeFieldVec hw
      ((subspaceAdditiveFftB2 hw β ω).eval fullInterpretation (encodeFieldVec hw c)) u =
      (∑ i : Fin (2 ^ k), Polynomial.C (c i) * subspaceBasisPoly β i).eval
        (subspacePoint β ω u) := by
  induction k generalizing ω with
  | zero =>
    obtain rfl : u = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp u.isLt)
    simp [subspaceAdditiveFftB2, subspaceBasisPoly]
  | succ k ih =>
    let lam := (normSubspacePoly β (Fin.last k)).eval ω
    have hpoly_split := subspaceBasisPoly_sum_split β c
    have hβ' := hβ.comp Fin.castSucc (Fin.castSucc_injective k)
    have hlin_comb : ∀ (t : BinaryField w),
        (∑ i : Fin (2 ^ k),
            Polynomial.C (c (finLo i) + t * c (finHi i)) * subspaceBasisPoly (Fin.init β) i) =
          (∑ i : Fin (2 ^ k), Polynomial.C (c (finLo i)) * subspaceBasisPoly (Fin.init β) i) +
            Polynomial.C t *
              (∑ i : Fin (2 ^ k),
                Polynomial.C (c (finHi i)) * subspaceBasisPoly (Fin.init β) i) :=
      fun t => by sum_ring [map_add, map_mul]
    by_cases hu : u.val < 2 ^ k
    · -- Lower coset (`bit_k(u) = 0`): `s̄_k` is constant with value `lam`.
      let u' : Fin (2 ^ k) := ⟨u.val, hu⟩
      have hu_eq : u = finLo u' := Fin.ext rfl
      rw [hu_eq, decodeFieldVec_subspaceAdditiveFftB2_succ_lo, ih (Fin.init β) hβ' ω _ u',
        hlin_comb lam, subspacePoint_succ_lo, hpoly_split, Polynomial.eval_add,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
        eval_normSubspacePoly_last_subspacePoint]
      ring
    · -- Upper coset (`bit_k(u) = 1`): `s̄_k` shifts by `s̄_k(β_k) = 1` to `lam + 1`.
      have h2 := two_pow_succ_eq k
      let u' : Fin (2 ^ k) := ⟨u.val - 2 ^ k, by omega⟩
      have hu_eq : u = finHi u' := Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hu)).symm
      have hfn : (fun i : Fin (2 ^ k) => c (finLo i) + lam * c (finHi i) + c (finHi i)) =
          fun i => c (finLo i) + (lam + 1) * c (finHi i) := funext fun i => by ring
      have heval_s :
          (normSubspacePoly β (Fin.last k)).eval
            (subspacePoint (Fin.init β) (ω + β (Fin.last k)) u') = lam + 1 := by
        rw [eval_normSubspacePoly_last_subspacePoint,
          (isLinearized_normSubspacePoly β (Fin.last k)).eval_add,
          eval_normSubspacePoly_self β hβ (Fin.last k)]
      rw [hu_eq, decodeFieldVec_subspaceAdditiveFftB2_succ_hi, hfn,
        ih (Fin.init β) hβ' (ω + β (Fin.last k)) _ u', hlin_comb (lam + 1),
        subspacePoint_succ_hi, hpoly_split, Polynomial.eval_add, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, heval_s]
      ring

private theorem nat_fft_size_step (w k bfSize lSize rSize : ℕ)
    (hbf : bfSize ≤ w * (w + 1))
    (hL : lSize ≤ w * (w + 1) * (k * 2 ^ (k - 1)))
    (hR : rSize ≤ w * (w + 1) * (k * 2 ^ (k - 1))) :
    2 ^ k * bfSize + (lSize + rSize) ≤ w * (w + 1) * ((k + 1) * 2 ^ k) := by
  have hstep : 2 ^ k * bfSize ≤ 2 ^ k * (w * (w + 1)) := Nat.mul_le_mul_left _ hbf
  cases k with
  | zero =>
    simp only [pow_zero, one_mul, zero_mul, mul_zero] at hL hR hstep ⊢
    omega
  | succ k' =>
    simp only [Nat.add_sub_cancel] at hL hR ⊢
    have hcomb : 2 ^ (k' + 1) * (w * (w + 1)) +
        (w * (w + 1) * ((k' + 1) * 2 ^ k') + w * (w + 1) * ((k' + 1) * 2 ^ k')) =
        w * (w + 1) * ((k' + 1 + 1) * 2 ^ (k' + 1)) := by ring
    omega

/-- **Gate count of `subspaceAdditiveFftB2`:** at most `w * (w + 1) * (k * 2 ^ (k - 1))` XOR
gates. -/
theorem size_subspaceAdditiveFftB2_le (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (ω : BinaryField w) :
    (subspaceAdditiveFftB2 hw β ω).size ≤ w * (w + 1) * (k * 2 ^ (k - 1)) := by
  fun_induction subspaceAdditiveFftB2 hw β ω with
  | case1 => simp
  | case2 k _ _ splitIn mergeOut _ _ layer leftRec rightRec ihL ihR =>
    simp only [layer, leftRec, rightRec, splitIn, mergeOut, circuit_simps, Circuit.size_parallel]
    rw [size_pairLayerB2, Nat.add_zero, Nat.zero_add, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    exact nat_fft_size_step w k _ _ _ (size_singleButterflyB2_le hw _) ihL ihR

/-- **Depth bound of `subspaceAdditiveFftB2`:** at most `k * (Nat.clog 2 w + 2)`. -/
theorem depth_subspaceAdditiveFftB2_le (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (ω : BinaryField w) :
    (subspaceAdditiveFftB2 hw β ω).depth ≤ k * (Nat.clog 2 w + 2) := by
  fun_induction subspaceAdditiveFftB2 hw β ω with
  | case1 => simp
  | case2 k _ _ _ _ _ lam _ _ _ ihL ihR =>
    have hlay := (depth_pairLayerB2_le k _).trans (depth_singleButterflyB2_le hw lam)
    refine (depth_wiring_parallel_wiring_comp_le _ _ _ _ _ ihL ihR hlay).trans ?_
    have hrhs : k * (Nat.clog 2 w + 2) + (Nat.clog 2 w + 2) =
        k.succ * (Nat.clog 2 w + 2) := by
      rw [Nat.succ_eq_add_one]
      ring
    exact le_of_eq hrhs

/-- **Pure binary-XOR cost of `subspaceAdditiveFftB2`:** every gate has `binaryB2Cost = 1`. -/
theorem cost_binaryB2Cost_subspaceAdditiveFftB2 (hw : w ≠ 0)
    (β : Fin k → BinaryField w) (ω : BinaryField w) :
    (subspaceAdditiveFftB2 hw β ω).program.cost binaryB2Cost =
      (subspaceAdditiveFftB2 hw β ω).size := by
  fun_induction subspaceAdditiveFftB2 hw β ω with
  | case1 => simp [circuit_simps]
  | case2 k _ _ splitIn mergeOut _ _ layer leftRec rightRec ihL ihR =>
    simp only [layer, leftRec, rightRec, splitIn, mergeOut, circuit_simps]
    rw [Circuit.cost_program_parallel, Circuit.size_parallel, cost_binaryB2Cost_pairLayerB2,
      cost_binaryB2Cost_singleButterflyB2, size_pairLayerB2, ihL, ihR, Nat.zero_add, Nat.add_zero]

private theorem eval_parallel_cast_inv {σ : Signature} {U : Type*} {I : Interpretation σ U}
    {m n : ℕ} (h : m + m = n) (c₁ d₁ c₂ d₂ : Circuit σ m m)
    (h1 : ∀ z, c₁.eval I (d₁.eval I z) = z)
    (h2 : ∀ z, c₂.eval I (d₂.eval I z) = z) (y : Fin n → U) :
    (Circuit.wiring σ (Fin.cast h.symm)).eval I
      ((c₁.parallel c₂).eval I ((Circuit.wiring σ (Fin.cast h)).eval I
        ((Circuit.wiring σ (Fin.cast h.symm)).eval I
          ((d₁.parallel d₂).eval I ((Circuit.wiring σ (Fin.cast h)).eval I y))))) = y := by
  have hcast : ∀ q : Fin (m + m), Fin.cast h.symm (Fin.cast h q) = q := fun _ => Fin.ext rfl
  funext p
  simp only [circuit_simps, Circuit.eval_parallel]
  -- Cancel the inner wiring casts on the left and right parallel halves.
  have hL : (((Fin.append (d₁.eval I ((y ∘ Fin.cast h) ∘ Fin.castAdd m))
        (d₂.eval I ((y ∘ Fin.cast h) ∘ Fin.natAdd m)) ∘ Fin.cast h.symm) ∘ Fin.cast h) ∘
        Fin.castAdd m) =
      d₁.eval I ((y ∘ Fin.cast h) ∘ Fin.castAdd m) :=
    funext fun q => by simp only [Function.comp_apply, hcast, Fin.append_left]
  have hR : (((Fin.append (d₁.eval I ((y ∘ Fin.cast h) ∘ Fin.castAdd m))
        (d₂.eval I ((y ∘ Fin.cast h) ∘ Fin.natAdd m)) ∘ Fin.cast h.symm) ∘ Fin.cast h) ∘
        Fin.natAdd m) =
      d₂.eval I ((y ∘ Fin.cast h) ∘ Fin.natAdd m) :=
    funext fun q => by simp only [Function.comp_apply, hcast, Fin.append_right]
  rw [hL, hR, h1, h2]
  generalize hq : Fin.cast h.symm p = q
  have hp : p = Fin.cast h q := by
    rw [← hq]
    exact Fin.ext rfl
  rw [hp]
  induction q using Fin.addCases with
  | left a => simp only [Fin.append_left, Function.comp_apply]
  | right a => simp only [Fin.append_right, Function.comp_apply]

private theorem eval_subspaceAdditive_both_inv (hw : w ≠ 0)
    (β : Fin k → BinaryField w) (ω : BinaryField w) :
    (∀ x, (subspaceAdditiveIfftB2 hw β ω).eval fullInterpretation
        ((subspaceAdditiveFftB2 hw β ω).eval fullInterpretation x) = x) ∧
      (∀ x, (subspaceAdditiveFftB2 hw β ω).eval fullInterpretation
        ((subspaceAdditiveIfftB2 hw β ω).eval fullInterpretation x) = x) := by
  fun_induction subspaceAdditiveFftB2 hw β ω with
  | case1 => simp [subspaceAdditiveIfftB2]
  | case2 k _ hsplit _ _ _ lam _ _ _ ihL ihR =>
    refine ⟨fun x => ?_, fun x => ?_⟩
    · simp only [subspaceAdditiveIfftB2, Circuit.eval_comp]
      rw [eval_parallel_cast_inv hsplit _ _ _ _ ihL.1 ihR.1]
      exact eval_pairLayerB2_inv k _ _ (eval_singleInvButterflyB2_butterfly hw lam) x
    · simp only [subspaceAdditiveIfftB2, Circuit.eval_comp]
      rw [eval_pairLayerB2_inv k _ _ (eval_singleButterflyB2_invButterfly hw lam)]
      exact eval_parallel_cast_inv hsplit _ _ _ _ ihL.2 ihR.2 x

/-- **Left inverse (interpolation):** `subspaceAdditiveIfftB2` recovers the coefficients from the
evaluation vector of `subspaceAdditiveFftB2` ([LinChungHan2014]). -/
theorem eval_subspaceAdditiveIfftB2_fft (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (ω : BinaryField w) (x : BitString (2 ^ k * w)) :
    (subspaceAdditiveIfftB2 hw β ω).eval fullInterpretation
      ((subspaceAdditiveFftB2 hw β ω).eval fullInterpretation x) = x :=
  (eval_subspaceAdditive_both_inv hw β ω).1 x

/-- **Right inverse:** `subspaceAdditiveFftB2` evaluates the interpolated coefficients back to the
given values ([LinChungHan2014]). -/
theorem eval_subspaceAdditiveFftB2_ifft (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (ω : BinaryField w) (x : BitString (2 ^ k * w)) :
    (subspaceAdditiveFftB2 hw β ω).eval fullInterpretation
      ((subspaceAdditiveIfftB2 hw β ω).eval fullInterpretation x) = x :=
  (eval_subspaceAdditive_both_inv hw β ω).2 x

/-- **Gate count of `subspaceAdditiveIfftB2`:** at most `w * (w + 1) * (k * 2 ^ (k - 1))`. -/
theorem size_subspaceAdditiveIfftB2_le (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (ω : BinaryField w) :
    (subspaceAdditiveIfftB2 hw β ω).size ≤ w * (w + 1) * (k * 2 ^ (k - 1)) := by
  fun_induction subspaceAdditiveIfftB2 hw β ω with
  | case1 => simp
  | case2 k _ _ splitIn mergeOut _ lam invLayer leftRec rightRec ihL ihR =>
    simp only [invLayer, leftRec, rightRec, splitIn, mergeOut, circuit_simps, Circuit.size_parallel]
    rw [size_pairLayerB2, Nat.add_zero, Nat.zero_add, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have h := nat_fft_size_step w k _ _ _ (size_singleInvButterflyB2_le hw lam) ihL ihR
    omega

/-- **Depth bound of `subspaceAdditiveIfftB2`:** at most `k * (Nat.clog 2 w + 2)`. -/
theorem depth_subspaceAdditiveIfftB2_le (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (ω : BinaryField w) :
    (subspaceAdditiveIfftB2 hw β ω).depth ≤ k * (Nat.clog 2 w + 2) := by
  fun_induction subspaceAdditiveIfftB2 hw β ω with
  | case1 => simp
  | case2 k _ _ splitIn mergeOut _ lam _ _ _ ihL ihR =>
    have hlay := (depth_pairLayerB2_le k _).trans (depth_singleInvButterflyB2_le hw lam)
    circuit_bound [Circuit.parallel, splitIn, mergeOut]

/-- **Full-field additive FFT correctness:** `fullFieldAdditiveFftB2 hw` evaluates at every element
`(BinaryField.equivFin hw).symm u` of `BinaryField w`. -/
theorem eval_fullFieldAdditiveFftB2 (hw : w ≠ 0)
    (c : Fin (2 ^ w) → BinaryField w) (u : Fin (2 ^ w)) :
    decodeFieldVec hw
      ((fullFieldAdditiveFftB2 hw).eval fullInterpretation (encodeFieldVec hw c)) u =
      (∑ i : Fin (2 ^ w), Polynomial.C (c i) * subspaceBasisPoly (BinaryField.basis hw) i).eval
        ((BinaryField.equivFin hw).symm u) := by
  have hpt : subspacePoint (BinaryField.basis hw) 0 u = (BinaryField.equivFin hw).symm u := by
    change 0 + ∑ j : Fin w, (if u.val.testBit j.val = true then BinaryField.basis hw j else 0) =
      (BinaryField.equivBits hw).symm ((BitString.equivFin w).symm u)
    rw [zero_add, BinaryField.equivBits_symm_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [BitString.equivFin_symm_apply]
    cases u.val.testBit j.val <;> simp
  rw [← hpt]
  exact eval_subspaceAdditiveFftB2 hw (BinaryField.basis hw)
    (BinaryField.basis hw).linearIndependent 0 c u

end AdditiveFftProofs

end Cslib.Circuits.Boolean.SparsePolyShiftFFT
