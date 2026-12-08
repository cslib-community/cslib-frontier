/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.UnitExponent
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Flattening

/-!
# Matrix multiplication as three wires

The left input sees the row and shared indices, the right input the shared and column indices,
and the output the row and column indices. Thus the three wires have dimensions `p`, `q`, `r`
on the pairs output–left, left–right, right–output. A decomposition of `Tensor.mm p q r`
with `s` terms supplies those wires from a common label of size `s`.
A spectral point therefore bounds their product by the value of the shared label.

## References

* [OpenAI, *The matrix multiplication exponent is nine
  fourths*][OpenAI2026MatrixExponentNineFourths],
  §1.3, Figure 1 and the displayed perimeter inequality. The figure pairs the output with a
  matrix indexed by `(k, i)`. `Tensor.mm` indexes the product itself by `(i, k)`. The
  rectangular comparison uses the same coefficient identity with independent dimensions.
-/

public section

namespace Cslib.PartyTensor

private abbrev source : Fin 3 → Fin 3 := ![0, 0, 1]
private abbrev target : Fin 3 → Fin 3 := ![2, 1, 2]

section

variable (K : Type*) [CommSemiring K] (p q r : ℕ)

private abbrev triangle := wires K source target (![p, q, r] : Fin 3 → ℕ)

private def leftIndex (x : (triangle K p q r).Index 0) : Fin p × Fin q :=
  (x 0 ⟨0, by decide⟩, x 1 ⟨0, by decide⟩)

private def rightIndex (x : (triangle K p q r).Index 1) : Fin q × Fin r :=
  (x 1 ⟨1, by decide⟩, x 2 ⟨0, by decide⟩)

private def outputIndex (x : (triangle K p q r).Index 2) : Fin p × Fin r :=
  (x 0 ⟨1, by decide⟩, x 2 ⟨1, by decide⟩)

private theorem triangle_entry (x : ∀ i, (triangle K p q r).Index i) :
    (triangle K p q r).entry x =
      (Tensor.mm p q r : Tensor K _ _ _) (leftIndex K p q r (x 0))
        (rightIndex K p q r (x 1)) (outputIndex K p q r (x 2)) := by
  let dim : Fin 3 → ℕ := ![p, q, r]
  let z (e : Fin 3) (j : Fin 2) : Fin (dim e) :=
    x ((![source e, target e] : Fin 2 → Fin 3) j) e ⟨j, rfl⟩
  change (∏ e : Fin 3, (unit K (Fin 2) (dim e)).entry (z e)) = _
  simp only [Fin.prod_univ_three, unit_two_entry, Tensor.mm_apply]
  let a := leftIndex K p q r (x 0)
  let b := rightIndex K p q r (x 1)
  let c := outputIndex K p q r (x 2)
  change (if a.1 = c.1 then (1 : K) else 0) * (if a.2 = b.1 then 1 else 0) *
    (if b.2 = c.2 then 1 else 0) = if a.1 = c.1 ∧ a.2 = b.1 ∧ b.2 = c.2 then 1 else 0
  simp only [ite_mul, one_mul, zero_mul, ite_and]

variable {K p q r} in
/-- The three wires carrying the row, shared and column indices of matrix multiplication are
a restriction of a single diagonal label with one value per rank term. This also applies
when a matrix dimension or the rank bound is zero. -/
theorem wires_le_unit_of_rank_mm {s : ℕ} (h : Tensor.Rank s (Tensor.mm p q r : Tensor K _ _ _)) :
    wires K ![0, 0, 1] ![2, 1, 2] ![p, q, r] ≤ unit K (Fin 3) s := by
  obtain ⟨a, b, c, habc⟩ := h
  let u (l : Fin s) : (i : Fin 3) → (triangle K p q r).Index i → K :=
    Fin.cons (fun x => a l (leftIndex K p q r x)) (Fin.cons (fun y => b l (rightIndex K p q r y))
      (Fin.cons (fun z => c (outputIndex K p q r z) l) (fun i => Fin.elim0 i)))
  refine le_unit_iff.mpr ⟨u, fun x => ?_⟩
  rw [triangle_entry]
  have hxyz := congr($(habc) (leftIndex K p q r (x 0)) (rightIndex K p q r (x 1))
    (outputIndex K p q r (x 2)))
  simpa only [Tensor.restrict_unit, Fin.prod_univ_three] using! hxyz.symm

end

namespace SpectralPoint

variable {K : Type*} {I : Type} [Field K] [Fintype I] [DecidableEq I] (F : SpectralPoint K I)

/-- A spectral point prices the three wires of rectangular matrix multiplication at most as
highly as the shared label of a rank decomposition. The three sites may coincide. -/
theorem wireProduct_le_of_rank_mm (a b c : I) {p q r s : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (h : Tensor.Rank s (Tensor.mm p q r : Tensor K _ _ _)) :
    (p : ℝ) ^ F.wireExponent a c * (q : ℝ) ^ F.wireExponent a b *
      (r : ℝ) ^ F.wireExponent b c ≤ (s : ℝ) ^ F.unitExponent ![a, b, c] := by
  let G := F.pull ![a, b, c]
  have H := G.monotone (wires_le_unit_of_rank_mm h)
  have hd : ∀ i : Fin 3, 1 ≤ (![p, q, r] : Fin 3 → ℕ) i := by
    intro i
    fin_cases i <;> assumption
  have hs := (Nat.mul_pos hp hr).trans_le (Tensor.mul_le_of_rank_mm hq h)
  rw [G.apply_wires source target hd, Fin.prod_univ_three,
    ← G.congr (antisymmRel_push_id (unit K (Fin 3) s)), G.apply_push_unit id hs] at H
  simpa [G, source, target] using H

/-- The perimeter inequality of [OpenAI2026MatrixExponentNineFourths], §1.3. The triangle's
perimeter times the width in bits of a matrix index is at most the shared-label exponent
times the width in bits of the rank label. -/
theorem perimeter_mul_logb_le_of_rank_mm (a b c : I) {n s : ℕ} (hn : 0 < n)
    (h : Tensor.Rank s (Tensor.mm n n n : Tensor K _ _ _)) :
    (F.wireExponent a c + F.wireExponent a b + F.wireExponent b c) * Real.logb 2 n ≤
      F.unitExponent ![a, b, c] * Real.logb 2 s := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs' : 0 < (s : ℝ) := by
    exact_mod_cast (Nat.mul_pos hn hn).trans_le (Tensor.mul_self_le_of_rank_mm h)
  rw [← Real.logb_rpow_eq_mul_logb_of_pos hn', ← Real.logb_rpow_eq_mul_logb_of_pos hs']
  apply Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos hn' _)
  simpa only [Real.rpow_add hn'] using F.wireProduct_le_of_rank_mm a b c hn hn hn h

end SpectralPoint

end Cslib.PartyTensor
