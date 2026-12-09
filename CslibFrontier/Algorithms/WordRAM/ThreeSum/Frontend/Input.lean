/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Frontend.Bounds
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame

/-!
# Exact native frontend from initialized signed input

The header is the unsigned length; payload cell one starts the canonical signed encoding.
The parameter program computes the magnitude and explicit radix bit count. The radix program
preserves full multiplicities; the complete descriptor program enumerates the existing inputs.

## Main results

* `exec_input`: complete initialized-input execution, exact descriptors and full multiplicities.
* `construct_preserves_parameters`: computed parameters remain available to the traversal caller.

Execution uses a positive logarithmic physical width and fixed code per exponent.
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Frontend

open Cslib.WordRAM

attribute [local wram_arith] width ChanHe.Parameters.Math.budget
  Layout.endpoint Layout.pointer Layout.payloads Layout.descriptors

theorem parameterRegisters_injective : Function.Injective parameterRegisters :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg (Fin.val : Fin 128 → ℕ) h))

theorem radixRegisters_injective : Function.Injective radixRegisters :=
  fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 128 → ℕ) h)

theorem arrayRegisters_injective : Function.Injective arrayRegisters :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg (Fin.val : Fin 128 → ℕ) h))

/-- Parameter outputs remain available to the parent traversal without recomputation. -/
theorem construct_preserves_parameters (i : Fin 24) :
    construct.Preserves (parameterRegisters i) := by
  fin_cases i <;> decide

/-- Complete initialized-input native construction, with no supplied algorithm or fit advice. -/
theorem exec_input {κ w : ℕ} (input : List ℤ) (hw : width κ input.length ≤ w)
    (hvalues : ∀ z ∈ input, |z| ≤ ((input.length + 2) ^ κ : ℕ)) :
    ∃ (y : Data 128) (rs : List (ℕ × ℕ)),
      ExecWithin w (program κ) (Data.init (input.map Signed.encode)) y (cost κ input.length - 1) ∧
      Output (layout κ input.length) ((input.length + 2) ^ κ) rs y.mem ∧
      y.regs descriptorBase = (layout κ input.length).descriptors ∧
      y.regs descriptorCount = (layout κ input.length).count ∧
      y.regs heapEnd = (layout κ input.length).endpoint ∧
      (rs.map Prod.fst).Nodup ∧ (rs.map Prod.fst).Pairwise (· < ·) ∧
      (∀ k, k ∈ rs.map Prod.fst ↔ k ∈ input.map Signed.encode) ∧
      (∀ p ∈ rs, 0 < p.2 ∧ (input.map Signed.encode).count p.1 = p.2) ∧
      Block.HoldsList (1 + 2 * input.length) (rs.map Prod.fst) y.mem ∧
      Block.HoldsList (1 + 3 * input.length) (rs.map Prod.snd) y.mem ∧
      ChanHe.Parameters.Output input.length ((input.length + 2) ^ κ)
        (y.comap parameterRegisters) ∧
      Modifies (Block.mk 1 ((layout κ input.length).endpoint - 1)).footprint
        (Data.init (input.map Signed.encode) : Data 128).mem y.mem := by
  let n := input.length
  let U := (n + 2) ^ κ
  let l := layout κ n
  let x : Data 128 := Data.init (input.map Signed.encode)
  have hparam : ChanHe.Parameters.width κ n ≤ w := by wram_omega
  have hp := ChanHe.Parameters.budget_fits hparam
  have hfront := array_budget_fits hw
  have hB : Fits w l.digits := by
    dsimp only [l, layout, Cslib.Algorithms.ThreeSum.labelBits]
    wram_omega [Nat.log_le_self 2 (2 * (2 * U))]
  have hU : 1 ≤ U := Nat.one_le_pow _ _ (by omega)
  suffices h : WP w (program κ) x fun y t =>
      t ≤ cost κ n - 1 ∧
      ∃ rs : List (ℕ × ℕ), Output l U rs y.mem ∧
        y.regs descriptorBase = l.descriptors ∧ y.regs descriptorCount = l.count ∧
        y.regs heapEnd = l.endpoint ∧
        (rs.map Prod.fst).Nodup ∧ (rs.map Prod.fst).Pairwise (· < ·) ∧
        (∀ k, k ∈ rs.map Prod.fst ↔ k ∈ input.map Signed.encode) ∧
        (∀ p ∈ rs, 0 < p.2 ∧ (input.map Signed.encode).count p.1 = p.2) ∧
        Block.HoldsList (1 + 2 * n) (rs.map Prod.fst) y.mem ∧
        Block.HoldsList (1 + 3 * n) (rs.map Prod.snd) y.mem ∧
        ChanHe.Parameters.Output n U (y.comap parameterRegisters) ∧
        Modifies (Block.mk 1 (l.endpoint - 1)).footprint x.mem y.mem by
    obtain ⟨y, t, he, ht, rs, hrest⟩ := h
    exact ⟨y, rs, he.mono ht, hrest⟩
  unfold program construct
  wram_call (ChanHe.Parameters.exec κ (x.comap parameterRegisters)
      (by simpa only [Data.comap_mem, x, Data.init_mem_zero, List.length_map] using hp))
    canonical parameterRegisters_injective with a ⟨hop, ham⟩
  simp only [x, Data.init_mem_zero, List.length_map] at hop ham
  wram_exec * [radixSetup, hop.len, hop.digits]
  refine WP.name fun b hb => ?_
  have hmem : Block.HoldsList 1 (input.map Signed.encode) (b.comap radixRegisters).mem :=
    fun i => by
      simp [Block.read, hb, ham, x, Data.comap_mem, Data.set_mem, Data.extend_mem, Nat.add_comm,
        Data.init_mem_succ, List.getD, List.getElem?_eq_getElem i.isLt]
  obtain ⟨q, rs, heq, hqout, hqkeys, hqcounts, hnodup, horder, hset, hcounts, hframe⟩ :=
    RadixSort.deduplicate_exec (input.map Signed.encode) (b.comap radixRegisters)
      (by subst hb; wram_simp [List.length_map]) (by subst hb; wram_simp)
      (by subst hb; wram_simp; simp only [List.length_map]; omega)
      (by subst hb; wram_simp [l, layout, U, n]) hmem
      (fun u hu => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu; exact key_lt_two_pow hU (hvalues z hz))
      (input_fits input hw hvalues).2
      (by wram_omega [List.length_map (as := input) (f := Signed.encode)]) hB (by wram_omega)
  have hrlen : rs.length ≤ n := by
    simpa only [List.length_map] using hnodup.length_le_of_subset fun k hk => (hset k).mp hk
  wram_call heq canonical radixRegisters_injective
  have hrawkeys : ∀ v ∈ rs, v.1 ≤ 2 * U + 1 ∧ v.1 / 2 ≤ U := fun v hv => by
    obtain ⟨z, hz, he⟩ := List.mem_map.mp ((hset v.1).mp (List.mem_map.mpr ⟨v, hv, rfl⟩))
    rw [← he]
    exact ⟨(Math.key_bounds (hvalues z hz)).1, by
      rw [Signed.encode_div_two]
      exact_mod_cast (show (z.natAbs : ℤ) ≤ U by
        simpa only [Int.natCast_natAbs] using hvalues z hz)⟩
  subst hb
  wram_exec * [arraySetup, hop.len, hop.magnitude, hop.digits]
  wram_call (Arrays.exec l rs _
      (by wram_simp [U, n]) (by wram_simp [l, layout, n]) (by wram_simp [l, layout, U, n])
      (by wram_simp [l, layout, n]; omega) (by wram_simp [l, layout, n]; omega)
      (by wram_simp) (by wram_simp [Layout.descriptors, l, layout, n]; omega)
      hrlen (by wram_simp [l, layout, n]; simpa only [List.length_map] using hqkeys)
      (by wram_simp [l, layout, n]; simpa only [List.length_map] using hqcounts)
      hrawkeys hfront)
    canonical arrayRegisters_injective with e ⟨hor, hregs, _, hrkeys, hrcounts, hrframe⟩
  wram_exec * [finish, hregs.descriptors, hregs.triples, hregs.heapEnd]
  have hmul := Nat.mul_le_mul_left l.arrays (show 43 * rs.length + 32 ≤ 43 * n + 32 by omega)
  refine ⟨by
      simp only [x, Data.init_mem_zero, List.length_map, cost, l, layout, n] at hmul ⊢
      omega,
    rs, hor, by wram_simp, by wram_simp, by wram_simp, hnodup, horder, hset, hcounts,
    hrkeys, hrcounts, ?_, ?_⟩
  · struct_frame hop
  · intro baddr hbaddr
    have hnot (s k : ℕ) (hs : 1 ≤ s) (he : s + k ≤ l.endpoint) :
        baddr ∉ (Block.mk s k).footprint := fun hba => hbaddr (by
      simp only [Block.mem_footprint, Block.Owns] at hba ⊢; omega)
    have hdesc : 1 ≤ l.descriptors ∧ l.descriptors ≤ l.endpoint ∧ 1 + 4 * n ≤ l.endpoint := by
      dsimp only [l, layout]
      wram_omega
    wram_simp [hrframe baddr (hnot _ _ hdesc.1 (by omega)),
      hframe baddr (by simpa only [List.length_map, n] using hnot 1 (4 * n) le_rfl hdesc.2.2),
      ham, x]

end Cslib.Algorithms.WordRAM.ThreeSum.Frontend
