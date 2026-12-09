/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.CyclicConvolution.Term
public import CslibFrontier.Computability.WordRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# A complete native cyclic-convolution coefficient

The actual inner loop starts its accumulator and counter at zero. Its operand and partial-sum
fits follow from a numerical envelope of the original coefficient magnitudes. After all p
products it performs one store and advances the coefficient counter. No partial sum, arithmetic
answer, execution or running-time certificate is an argument of the program.
-/

public section

namespace Cslib.Algorithms.WordRAM.CyclicConvolution

open Cslib.WordRAM Cslib.WordRAM.Signed Cslib.CyclicIntRing

/-- A natural envelope for both input coefficients, products and every partial accumulator. -/
@[expose] def magnitudeBound (p A B : ℕ) : ℕ := A + B + (p + 1) * (A * B) + 1

/-- The envelope bounds the first input magnitude. -/
theorem le_magnitudeBound_left (p A B : ℕ) : A ≤ magnitudeBound p A B := by
  unfold magnitudeBound; omega

/-- The envelope bounds the second input magnitude. -/
theorem le_magnitudeBound_right (p A B : ℕ) : B ≤ magnitudeBound p A B := by
  unfold magnitudeBound; omega

private theorem product_le_bound (p A B : ℕ) : A * B ≤ magnitudeBound p A B := by
  have := Nat.le_mul_of_pos_left (A * B) (by omega : 0 < p + 1)
  unfold magnitudeBound; omega

private theorem partial_le_bound {p r k A B : ℕ} {u v : ℕ → ℤ}
    (hr : r < p) (hk : k ≤ p)
    (hu : ∀ i < p, (u i).natAbs ≤ A) (hv : ∀ i < p, (v i).natAbs ≤ B) :
    (partialConvolution p u v r k).natAbs ≤ magnitudeBound p A B := by
  have h := partialConvolution_natAbs_le hr hk hu hv
  have := Nat.mul_le_mul_right (A * B) (by omega : k ≤ p + 1)
  unfold magnitudeBound; omega

/-- Compute the entire coefficient from the actual signed arrays. The bound includes the
initialization, every indexed product/addition, all loop control and the final store/increment.
The output may alias an input for this single coefficient: the store follows every read. -/
theorem exec_coefficient {w p r A B : ℕ} (x : Data 32) (u v : ℕ → ℤ)
    (hlen : x.regs Reg.length = p) (hrow : x.regs Reg.coefficient = r) (hr : r < p)
    (hone : x.regs Reg.one = 1)
    (hbound : GenericRAM.Signed.Fits w (magnitudeBound p A B : ℤ))
    (hu : ∀ i < p, (u i).natAbs ≤ A) (hv : ∀ i < p, (v i).natAbs ≤ B)
    (hA : ∀ i < p, x.mem (x.regs Reg.inputA + i) = encode (u i))
    (hB : ∀ i < p, x.mem (x.regs Reg.inputB + i) = encode (v i))
    (h2p : Fits (w + 2) (2 * p))
    (ha : Fits (w + 2) (x.regs Reg.inputA + p))
    (hb : Fits (w + 2) (x.regs Reg.inputB + p))
    (hout : Fits (w + 2) (x.regs Reg.output + r)) :
    ∃ y, ExecWithin (w + 2) coefficient x y (42 * p + 7) ∧
      y.regs Reg.coefficient = r + 1 ∧
      y.mem = Function.update x.mem (x.regs Reg.output + r) (encode (convolution p u v r)) ∧
      ∀ i, 9 ≤ i.val ∧ (i.val ≤ 12 ∨ 18 ≤ i.val) → y.regs i = x.regs i := by
  wram_exec [coefficient]
  wram_loop_count
    (fun j y => y.regs Reg.accumulator = encode (partialConvolution p u v r j) ∧ y.mem = x.mem)
    limit p cost 40 [hlen]
  · simp [encode]
  · intro i hlt vr m hi ⟨hacc, hmem⟩
    let j := subIndex p r i
    have hj : j < p := subIndex_lt hr hlt
    have huf : GenericRAM.Signed.Fits w (u i) :=
      hbound.of_natAbs_le ((hu i hlt).trans (le_magnitudeBound_left p A B))
    have hvf : GenericRAM.Signed.Fits w (v j) :=
      hbound.of_natAbs_le ((hv j hj).trans (le_magnitudeBound_right p A B))
    have hpf : GenericRAM.Signed.Fits w (u i * v j) := hbound.of_natAbs_le (by
      rw [Int.natAbs_mul]
      exact (Nat.mul_le_mul (hu i hlt) (hv j hj)).trans (product_le_bound p A B))
    have hsf : GenericRAM.Signed.Fits w (partialConvolution p u v r i) :=
      hbound.of_natAbs_le (partial_le_bound hr hlt.le hu hv)
    wram_call (exec_term _ (u i) (v j) (partialConvolution p u v r i) huf hvf hpf hsf
        (by
          wram_simp [hlen]
          fits)
        (by
          wram_simp [hi]
          exact ha.of_le (by omega))
        (by
          wram_simp [hlen, hrow, hi]
          exact hb.of_le (by dsimp only [j] at hj; omega))
        (by
          wram_simp [hlen]
          exact h2p.of_le (by omega))
        (by wram_simp [hi, hmem, hA i hlt])
        (by wram_simp [hlen, hrow, hi, hmem, j, hB j hj])
        (by wram_simp [hacc]) (by wram_simp [hone]))
      with z ⟨hzacc, hzi, hzmem, _⟩
    exact ⟨le_rfl, by wram_simp [hzi, hi], partialConvolution_succ .. ▸ hzacc,
      by wram_simp [hzmem, hmem]⟩
  · intro vr m _ ⟨hacc, hmem⟩
    have hza : vr Reg.accumulator = encode (convolution p u v r) := by
      simpa only [convolution] using hacc
    wram_exec * [hrow, hone, hza, hout]
    refine ⟨by wram_simp, by wram_simp [hmem], fun i hi => ?_⟩
    have hp : term.Preserves i := by
      revert i hi
      decide +kernel
    have hne : i ≠ Reg.index ∧ i ≠ Reg.accumulator ∧ i ≠ Reg.address ∧ i ≠ Reg.coefficient := by
      revert i hi
      decide +kernel
    wram_simp [Data.havoc_regs_of_preserves hp, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]

end Cslib.Algorithms.WordRAM.CyclicConvolution
