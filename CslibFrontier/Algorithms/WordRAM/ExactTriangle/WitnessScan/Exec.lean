/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.WitnessScan.Cell
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.WitnessScan.Setup
public import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Tactic.StrideOmega

/-!
# Complete native original-weight interval verification

Every interval vertex is tested by actual charged code. The returned flag characterizes
existence of an original zero sum, and a successful run returns an original-coordinate witness.
Arguments and all memory are preserved. The magnitude and address bounds here are numerical
component premises; the producer/product consumer derives them from its original input.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.WitnessScan

open Cslib.WordRAM

/-- Read and verify the original signed arrays, preserving the argument bank and all memory.
The bound excludes only a final halt. The success flag is raw unsigned 0/1; the witness is an
original vertex, not a middle-label or modular candidate. -/
theorem exec {w U : ℕ} (A : Args) (AB BC AC : ℕ → ℕ → ℤ) (x : Data 32)
    (hx : A.InRegisters x) (ha : A.a < A.n) (hb : A.b < A.n)
    (hc : A.first + A.length ≤ A.n)
    (hmem : ∀ i < A.n, ∀ j < A.n,
      x.mem (A.ab + (i * A.n + j)) = Signed.encode (AB i j) ∧
      x.mem (A.bc + (i * A.n + j)) = Signed.encode (BC i j) ∧
      x.mem (A.ac + (i * A.n + j)) = Signed.encode (AC i j))
    (hmag : ∀ i < A.n, ∀ j < A.n,
      (AB i j).natAbs ≤ U ∧ (BC i j).natAbs ≤ U ∧ (AC i j).natAbs ≤ U)
    (hU : GenericRAM.Signed.Fits w (2 * U : ℕ))
    (hfit : Fits (w + 2) A.addressBound) :
    ∃ y, ExecWithin (w + 2) program x y (42 * A.length + 17) ∧
      A.InRegisters y ∧ y.mem = x.mem ∧ (y.regs Reg.found = 0 ∨ y.regs Reg.found = 1) ∧
      (y.regs Reg.found = 1 ↔ ∃ c, A.first ≤ c ∧ c < A.first + A.length ∧
        AB A.a A.b + BC A.b c + AC A.a c = 0) ∧
      (y.regs Reg.found = 1 → A.first ≤ y.regs Reg.witness ∧
        y.regs Reg.witness < A.first + A.length ∧
        AB A.a A.b + BC A.b (y.regs Reg.witness) + AC A.a (y.regs Reg.witness) = 0) := by
  let total (c : ℕ) := AB A.a A.b + BC A.b c + AC A.a c
  have hrowB : A.b * A.n + A.first ≤ A.n * A.n := by stride_omega
  have hrowA : A.a * A.n + A.first ≤ A.n * A.n := by stride_omega
  have hU2 : U ≤ 2 * U := Nat.le_mul_of_pos_left U Nat.zero_lt_two
  dsimp only [Args.addressBound] at hfit
  refine WP.exists_execWithin ?_
  unfold program
  wram_call (exec_setup A x (AB A.a A.b) hx ha hb hc (hmem A.a ha A.b hb).1 hfit)
    with s ⟨sargs, smem, sone, szero, sfound, sindex, srowB, srowA, swab⟩
  wram_fold (fun rest y =>
      y.regs Reg.index + rest.length = A.length ∧ y.mem = x.mem ∧
      (y.regs Reg.found = 0 ∨ y.regs Reg.found = 1) ∧
      (y.regs Reg.found = 1 ↔ ∃ j < y.regs Reg.index, total (A.first + j) = 0) ∧
      (y.regs Reg.found = 1 → A.first ≤ y.regs Reg.witness ∧
        y.regs Reg.witness < A.first + y.regs Reg.index ∧ total (y.regs Reg.witness) = 0))
    over (List.replicate A.length ()) cost (fun _ => 40)
  case init =>
    exact ⟨by simp [sindex], smem, Or.inl sfound,
      ⟨fun _ => by omega, fun ⟨_, _, _⟩ => by omega⟩, fun _ => by omega⟩
  case exit => rintro v m ⟨hk, -⟩; rw [sargs.2.2.2.2.2.2.2]; omega
  case step =>
    rintro _ as v m ⟨hk, ym, yflag, yiff, ywit⟩
    have hcur : A.first + v Reg.index < A.n := by omega
    have hreadB : m (A.bc + A.b * A.n + A.first + v Reg.index) =
        Signed.encode (BC A.b (A.first + v Reg.index)) := by
      rw [ym]; simpa only [Nat.add_assoc] using (hmem A.b hb (A.first + v Reg.index) hcur).2.1
    have hreadA : m (A.ac + A.a * A.n + A.first + v Reg.index) =
        Signed.encode (AC A.a (A.first + v Reg.index)) := by
      rw [ym]; simpa only [Nat.add_assoc] using (hmem A.a ha (A.first + v Reg.index) hcur).2.2
    have hsumfit := hU.of_natAbs_le
      ((Int.natAbs_add_le (AB A.a A.b) (BC A.b (A.first + v Reg.index))).trans
        (Nat.add_le_add (hmag A.a ha A.b hb).1 (hmag A.b hb _ hcur).2.1 |>.trans (by omega)))
    refine ⟨by rw [sargs.2.2.2.2.2.2.2]; omega, ?_⟩
    unfold step
    refine WP.seq ?_
    wram_call (exec_testVertex (rb := A.bc + A.b * A.n + A.first)
      (ra := A.ac + A.a * A.n + A.first) (c := v Reg.index) _
      (by wram_simp [srowB]) (by wram_simp [srowA]) (by wram_simp)
      (by wram_simp [swab]) (by wram_simp [hreadB]) (by wram_simp [hreadA]) (hfit.of_le (by omega))
      (hU.of_natAbs_le ((hmag A.a ha A.b hb).1.trans hU2))
      (hU.of_natAbs_le ((hmag A.b hb _ hcur).2.1.trans hU2))
      (hU.of_natAbs_le ((hmag A.a ha _ hcur).2.2.trans hU2)) hsumfit)
      framed with v₂ m₂ ⟨bsum, bmem, -⟩
    wram_exec [finishVertex, bsum, szero, sone, sargs.2.2.2.2.2.2.1]
    · have htot : total (A.first + v Reg.index) = 0 := Signed.encode_injective hc
      wram_simp
      exact ⟨by omega, bmem.trans ym, Or.inr trivial,
        ⟨fun _ => ⟨v Reg.index, by omega, htot⟩, fun _ => trivial⟩,
        fun _ => ⟨by omega, by omega, htot⟩⟩
    · have htot : total (A.first + v Reg.index) ≠ 0 :=
        fun h => hc (by dsimp only [total] at h; rw [h]; rfl)
      wram_simp
      refine ⟨by omega, bmem.trans ym, yflag, ?_, ?_⟩
      · rw [yiff]
        exact ⟨fun ⟨j, hj, hz⟩ => ⟨j, by omega, hz⟩,
          fun ⟨j, hj, hz⟩ => ⟨j, by have : j ≠ v Reg.index := fun he => htot (he ▸ hz); omega, hz⟩⟩
      · intro hf; obtain ⟨hlo, hhi, hz⟩ := ywit hf
        exact ⟨hlo, by omega, hz⟩
  case post =>
    rintro v m ⟨hk, ym, yflag, yiff, ywit⟩
    have yend : v Reg.index = A.length := by omega
    rw [yend] at yiff ywit
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := sargs
    refine ⟨by simp [List.sum_replicate]; omega,
      by unfold Args.InRegisters; wram_simp [h1, h2, h3, h4, h5, h6, h7, h8],
      ym, yflag, ⟨fun hf => let ⟨j, hj, hz⟩ := yiff.mp hf; ⟨A.first + j, by omega, by omega, hz⟩,
        fun ⟨c, hlo, hhi, hz⟩ => yiff.mpr ⟨c - A.first, Nat.sub_lt_left_of_lt_add hlo hhi,
          (Nat.add_sub_of_le hlo).symm ▸ hz⟩⟩, ywit⟩

end Cslib.Algorithms.WordRAM.ExactTriangle.WitnessScan
