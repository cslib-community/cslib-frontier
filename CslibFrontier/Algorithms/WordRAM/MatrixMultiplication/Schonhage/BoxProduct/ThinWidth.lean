/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct.Bounds
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.ThinEnvelopes
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Linarith

/-!
# Original-data logarithmic width for routed box products

At level `21*m`, the thin-dimension condition bounds every actual address and signed
magnitude by a polynomial in original dimensions, occurrence count and entry bound.
The threshold may be any original integer at most `m`. Neither intermediate-state
fits nor a space/runtime certificate is assumed.

## Main results

* `BoxProduct.thin_envelopes`: polynomial magnitude, address and allocation envelopes.
* `BoxProduct.thin_admissionWidth_le`: a fixed logarithmic width suffices.
-/

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct
open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- Polynomial magnitude/address envelopes at total depth21m. -/
public theorem thin_envelopes (m t N Q A : ℕ) (ht : t ≤ m) (hN : D m ^ 18 ≤ N) :
    magnitudeBound (21 * m) A + wordBudget (21 * m) m t N Q + 1 ≤
      2 ^ 60 * (N + Q + A + 2) ^ 12 ∧
    memoryEnd (21 * m) m t N Q ≤ 256 * (N + Q + A + 2) ^ 4 := by
  obtain ⟨hz, hN0, hQ0, hA0, h10, h7, hL⟩ :=
    QueriedProduct.thin_base_bounds (Q := Q) (A := A) le_rfl hN
  set Z := (N + Q + A + 2) ^ 2
  have h0 : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ hz
  have h1 : Z ≤ Z ^ 2 := Nat.le_self_pow (by decide) _
  have h5 : Z ^ 5 ≤ Z ^ 6 := Nat.pow_le_pow_right hz (by decide)
  have h2 : Z ^ 2 ≤ Z ^ 6 := Nat.pow_le_pow_right hz (by decide)
  have hOld := QueriedProduct.thin_envelopes_of_le (21 * m) m N Q A (by omega) le_rfl hN
  have hOldTotal : QueriedProduct.magnitudeBound (21 * m) A +
      QueriedProduct.wordBudget (21 * m) m N Q + 1 ≤ 2 ^ 40 * Z ^ 5 := by
    simpa only [Z, ← pow_mul, Nat.reduceMul] using hOld.1
  have hOldEnd : QueriedProduct.memoryEnd (21 * m) m N Q ≤ 128 * Z ^ 2 := by
    simpa only [Z, ← pow_mul, Nat.reduceMul] using hOld.2
  have hSlot : (m - t + 1) * 10 ^ (21 * m) ≤ (Z + 1) * Z := Nat.mul_le_mul (by omega) h10
  have hLC : (21 * m + 1) * 10 ^ (21 * m) ≤ (Z + 1) * Z := Nat.mul_le_mul (by omega) h10
  have hK := Nat.count_le (BoxTable.Eligible (21 * m) (m - t))
    (n := (m - t + 1) * 10 ^ (21 * m))
  rw [BoxTable.count_eligible_eq_card_boxes] at hK
  have hDir : directoryBase (21 * m) m N Q ≤ 128 * Z ^ 2 := hOldEnd
  have hRec : recordBase (21 * m) m t N Q ≤ 128 * Z ^ 2 + (Z + 1) * Z := Nat.add_le_add hDir hSlot
  have hVal : valueBase (21 * m) m t N Q ≤ 128 * Z ^ 2 + 4 * ((Z + 1) * Z) := by
    unfold valueBase
    nlinarith only [hRec, hK.trans hSlot]
  have hEnd : memoryEnd (21 * m) m t N Q ≤ 256 * Z ^ 2 := by
    unfold memoryEnd resultBase stackBase BoxQuery.stackCapacity
    nlinarith only [hVal, hK.trans hSlot, hLC, hQ0, h0, h1]
  have hBudget : wordBudget (21 * m) m t N Q ≤
      10000 * (QueriedProduct.wordBudget (21 * m) m N Q + 1024 * Z ^ 2) := by
    unfold wordBudget
    nlinarith only [hEnd, hDir, hRec, hVal, hSlot, hLC, hL, ht, hN0, hQ0, h0, h1]
  have hEnc : encodedBound (21 * m) A ≤ Z * Z := Nat.mul_le_mul h7 hA0
  have h10twice : 10 ^ (2 * (21 * m)) ≤ Z * Z := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul h10 h10
  have hMag : magnitudeBound (21 * m) A ≤
      QueriedProduct.magnitudeBound (21 * m) A + 2 * Z ^ 2 + Z ^ 6 := by
    have hBox : BoxQuery.magnitudeBound (21 * m) (encodedBound (21 * m) A)
        (encodedBound (21 * m) A) ≤ Z * Z + Z * Z + (Z * Z) * ((Z * Z) * (Z * Z)) :=
      Nat.add_le_add (Nat.add_le_add hEnc hEnc) (Nat.mul_le_mul h10twice (Nat.mul_le_mul hEnc hEnc))
    unfold magnitudeBound
    nlinarith only [hBox]
  refine ⟨?_, by simpa only [Z, ← pow_mul, Nat.reduceMul] using hEnd⟩
  have hTotal : magnitudeBound (21 * m) A + wordBudget (21 * m) m t N Q + 1 ≤ 2 ^ 60 * Z ^ 6 := by
    nlinarith only [hOldTotal, hMag, hBudget, h5, h2]
  simpa only [Z, ← pow_mul, Nat.reduceMul] using hTotal

/-- Original-data logarithmic width suffices in the `21*m` box-product regime. -/
public theorem thin_admissionWidth_le (m t N Q A : ℕ) (ht : t ≤ m)
    (hN : D m ^ 18 ≤ N) :
    admissionWidth (21 * m) m t N Q A ≤ 128 * Nat.clog 2 (N + Q + A + 2) := by
  have hl : 1 ≤ Nat.clog 2 (N + Q + A + 2) := by nat_log
  have he := (thin_envelopes m t N Q A ht hN).1
  have hc : Nat.clog 2 (magnitudeBound (21 * m) A + wordBudget (21 * m) m t N Q + 1) ≤
      60 + 12 * Nat.clog 2 (N + Q + A + 2) := by nat_log
  unfold admissionWidth
  omega
end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct
