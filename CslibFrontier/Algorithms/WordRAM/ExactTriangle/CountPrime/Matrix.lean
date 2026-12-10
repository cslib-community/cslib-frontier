/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CountPrime.MatrixCell
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.StrideOmega

/-!
# Complete native padded monomial matrix construction

The actual cell loop visits row-major coordinates, derives each distinct Morton block from
the computed spread table, and writes all p coefficients. The loop invariant protects prior
blocks using injectivity of the existing Morton projections. Original source/table words
are protected below the destination, which may start dirty. Every padding store is charged.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.CountPrime

open Cslib.WordRAM

private def cellPosition (N j : ℕ) : ℕ := Nat.Morton.index (j / N) (j % N)

private def cellKey (transpose : Bool) (n p N source : ℕ) (m : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j / N < n ∧ j % N < n then m (source +
    if transpose then j % N * n + j / N else j / N * n + j % N) else p

private theorem cellPosition_injective (N : ℕ) : Function.Injective (cellPosition N) := by
  intro i j he
  exact (Nat.ext_div_mod_iff N i j).mpr ⟨
    by simpa only [cellPosition, Nat.Morton.row_index] using congrArg Nat.Morton.row he,
    by simpa only [cellPosition, Nat.Morton.column_index] using congrArg Nat.Morton.column he⟩

private theorem cellPosition_lt {k j : ℕ} (hj : j < 4 ^ k) : cellPosition (2 ^ k) j < 4 ^ k := by
  have hN : 0 < 2 ^ k := by positivity
  have hsq : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← mul_pow]; rfl
  exact Nat.Morton.index_lt ((Nat.div_lt_iff_lt_mul hN).mpr (by simpa only [hsq] using hj))
    (Nat.mod_lt _ hN)

/-- Build every padded matrix cell using the actual loop and computed Morton table.
The raw source is read only at admitted original coordinates, with actual BC transposition.
The numerical source/table separation is derived from the counter's real layout in composition. -/
theorem exec_matrix {w n p k source destination table : ℕ} (src dst : Fin 128)
    (transpose : Bool) (x : Data 128) (hdstReg : dst ≠ Reg.residueSource)
    (hn : x.regs Reg.side = n) (hp : x.regs Reg.modulus = p)
    (hN : x.regs Reg.paddedSide = 2 ^ k) (harea : x.regs Reg.paddedCells = 4 ^ k)
    (hsrc : x.regs src = source) (hdst : x.regs dst = destination) (ht : x.regs Reg.spread = table)
    (h0 : x.regs Reg.zero = 0) (h1 : x.regs Reg.one = 1) (h2 : x.regs Reg.two = 2)
    (hsourceBefore : source + n * n ≤ destination) (htableBefore : table + 2 ^ k ≤ destination)
    (htable : ∀ j < 2 ^ k, x.mem (table + j) = Nat.Morton.spread j)
    (hw : Fits w (destination + 4 ^ k * p + table + 4 ^ k + 2 ^ k +
      source + n * n + p + 16)) :
    ∃ y, ExecWithin w (matrix src dst transpose) x y ((7 * p + 24) * 4 ^ k + 5) ∧
      (∀ j < 4 ^ k, ∀ r < p,
        y.mem (destination + Nat.Morton.index (j / 2 ^ k) (j % 2 ^ k) * p + r) =
          if r = (if j / 2 ^ k < n ∧ j % 2 ^ k < n then x.mem (source +
            if transpose then j % 2 ^ k * n + j / 2 ^ k else j / 2 ^ k * n + j % 2 ^ k)
            else p) then 2 else 0) ∧
      (∀ d, d < destination ∨ destination + 4 ^ k * p ≤ d → y.mem d = x.mem d) ∧
      ∀ r, ¬MatrixLocal r → r ≠ Reg.residueSource → r ≠ Reg.destination → y.regs r = x.regs r := by
  let N := 2 ^ k
  let key := cellKey transpose n p N source
  have hpres (r : Fin 128) (hnr : ¬MatrixLocal r) : (matrixStep transpose).Preserves r := by
    cases transpose <;> revert r hnr <;> decide +kernel
  cases transpose
  all_goals
    wram_exec [matrix, hsrc, hdst, hdstReg]
    wram_loop_count
      (fun idx y =>
        (∀ j < idx, ∀ r < p,
          y.mem (destination + cellPosition N j * p + r) =
            if r = key x.mem j then 2 else 0) ∧
        ∀ d, d < destination ∨ destination + 4 ^ k * p ≤ d → y.mem d = x.mem d)
      limit (4 ^ k) cost (7 * p + 22) [harea]
    · intro idx hlt v m hidx ⟨values, memory⟩
      wram_call (exec_matrixStep _ _
          (by wram_simp [hn]) (by wram_simp [hp]) (by wram_simp [hN]) (by wram_simp [hidx]) hlt
          (by wram_simp) (by wram_simp) (by wram_simp [ht])
          (by wram_simp [h0]) (by wram_simp [h1]) (by wram_simp [h2])
          (fun j hj => by
            wram_simp [ht]
            exact (memory _ (Or.inl (by omega))).trans (htable j hj)) hw)
        with z ⟨zi, newValues, cellFrame, _⟩
      wram_simp at newValues cellFrame
      have keyFrame : key m idx = key x.mem idx := by
        unfold key cellKey
        split
        · rename_i hguard
          have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := n) hguard.1
          have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := n) hguard.2
          apply memory
          simp only [Bool.false_eq_true, ite_false, ite_true]
          omega
        · rfl
      refine ⟨le_rfl, zi, fun j hj r hrp => ?_, fun d hd => ?_⟩
      · by_cases hjnew : j = idx
        · subst j
          rw [← keyFrame]
          exact newValues r hrp
        · have hne : cellPosition N j ≠ Nat.Morton.index (idx / 2 ^ k) (idx % 2 ^ k) :=
            fun h => hjnew (cellPosition_injective N h)
          rcases Nat.lt_or_gt_of_ne hne with h | h <;>
            have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := p) h <;>
            exact (cellFrame _ (by omega)).trans (values j (by omega) r hrp)
      · have hm : Nat.Morton.index (idx / 2 ^ k) (idx % 2 ^ k) < 4 ^ k := cellPosition_lt hlt
        have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := p) hm
        exact (cellFrame _ (by omega)).trans (memory d hd)
    · intro v m _ ⟨values, memory⟩
      refine ⟨by nlinarith,
        by simpa only [key, cellPosition, cellKey, N, ite_true, ite_false] using values, memory,
        fun r hnr hs hd => ?_⟩
      have hni : r ≠ Reg.index := by
        intro he
        subst r
        exact hnr (by decide)
      wram_simp [Data.havoc_regs_of_preserves (hpres r hnr), hs, hd, hni]

end Cslib.Algorithms.WordRAM.ExactTriangle.CountPrime
