/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ExactTriangle.Witnesses
public import CslibFrontier.Computability.WordRAM.Signed.Arithmetic
import CslibFrontier.Algorithms.ExactTriangle.PieceBounds
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Tactic.StrideOmega

/-!
# Native original-weight interval verification

The fixed native verifier reads the original canonical-signed A–B, B–C and A–C arrays, tests each
vertex in the supplied interval using two actual signed-addition kernels, and returns a raw flag
together with an original vertex witnessing a zero sum. It writes no memory and preserves all
arguments.

## Main definitions

* `Args`: ordinary runtime scalar/pointer arguments of the original-weight interval verifier.
* `program`: fixed native interval verifier loop, independent of dimensions and physical width.

## Main results

* `program_fixed`: `program` has at most 160 slots and does not inspect physical width.
* `exec_testVertex`: charged two-addition original-weight zero-sum test on one candidate vertex.
* `exec_setup`: fifteen-instruction header caching the A–B weight and computing both row pointers.
* `exec`: complete charged interval verification characterizing existence of an original zero sum,
  returning a verified original witness while preserving arguments and all memory.
* `fails_iff_scanPiece_eq_none`: native interval exhaustion agrees with failure of `scanPiece`.

## References

The interval scan follows the pinned `Scan.lean` procedure in the proof of Theorem 17
at `anthropics/formal-math@16a5ce41304fcdaea4e0be7c132e1c361dc26da5`. The native code,
register layout and charged constants are rebuilt against the existing WordRAM APIs.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.WitnessScan

open Cslib.WordRAM

namespace Reg

/-- Original canonical-signed A–B array pointer. -/
abbrev ab : Fin 32 := 9
/-- Original canonical-signed B–C array pointer. -/
abbrev bc : Fin 32 := 10
/-- Original canonical-signed A–C array pointer. -/
abbrev ac : Fin 32 := 11
/-- Outer matrix dimension. -/
abbrev size : Fin 32 := 12
/-- Original first query coordinate. -/
abbrev a : Fin 32 := 13
/-- Original second query coordinate. -/
abbrev b : Fin 32 := 14
/-- First original vertex of the scanned interval. -/
abbrev first : Fin 32 := 15
/-- Number of vertices in the interval. -/
abbrev length : Fin 32 := 16
/-- B–C row pointer at the first interval vertex. -/
abbrev rowB : Fin 32 := 17
/-- A–C row pointer at the first interval vertex. -/
abbrev rowA : Fin 32 := 18
/-- Cached canonical-signed A–B weight. -/
abbrev wab : Fin 32 := 19
/-- Number of interval vertices already tested. -/
abbrev index : Fin 32 := 20
/-- Unsigned success flag. -/
abbrev found : Fin 32 := 21
/-- Original vertex of the most recently verified zero sum. -/
abbrev witness : Fin 32 := 22
/-- Constant one. -/
abbrev one : Fin 32 := 23
/-- Actual load-address temporary. -/
abbrev address : Fin 32 := 24
/-- Constant zero, preserved by the signed arithmetic bank. -/
abbrev zero : Fin 32 := 25

end Reg

/-- Ordinary runtime arguments of the original-weight interval verifier. This stores no
execution, fit, witness or time certificate. -/
structure Args where
  /-- Original canonical-signed A–B array base. -/
  ab : ℕ
  /-- Original canonical-signed B–C array base. -/
  bc : ℕ
  /-- Original canonical-signed A–C array base. -/
  ac : ℕ
  /-- Matrix dimension. -/
  n : ℕ
  /-- First query coordinate. -/
  a : ℕ
  /-- Second query coordinate. -/
  b : ℕ
  /-- First interval vertex. -/
  first : ℕ
  /-- Number of interval vertices. -/
  length : ℕ

/-- The eight scalar arguments occupy their actual native registers. -/
@[expose] def Args.InRegisters (A : Args) (x : Data 32) : Prop :=
  x.regs Reg.ab = A.ab ∧ x.regs Reg.bc = A.bc ∧ x.regs Reg.ac = A.ac ∧
    x.regs Reg.size = A.n ∧ x.regs Reg.a = A.a ∧ x.regs Reg.b = A.b ∧
    x.regs Reg.first = A.first ∧ x.regs Reg.length = A.length

/-- A concrete numerical envelope for all address/index arithmetic in this verifier. -/
@[expose] def Args.addressBound (A : Args) : ℕ :=
  A.ab + A.bc + A.ac + 3 * (A.n * A.n) + A.n + A.first + A.length + 8

open Reg in
/-- Load the fixed A–B weight and compute the two row pointers with actual instructions. -/
@[expose] def setup : Code .standard 32 := ram[
  one ← #1; zero ← #0; found ← #0; index ← #0; witness ← first;
  address ← a * size; address ← address + b; address ← address + ab; wab ← *address;
  rowB ← b * size; rowB ← rowB + first; rowB ← rowB + bc;
  rowA ← a * size; rowA ← rowA + first; rowA ← rowA + ac ]

open Reg in
/-- First two original signed weights, read from the original memory. -/
@[expose] def loadBC : Code .standard 32 := ram[
  Signed.left ← wab; address ← rowB + index; Signed.right ← *address ]

open Reg in
/-- The true partial sum and the original A–C weight. -/
@[expose] def loadAC : Code .standard 32 := ram[
  Signed.left ← Signed.result; address ← rowA + index; Signed.right ← *address ]

/-- Two charged standard-native signed additions, with no extra machine operation. -/
@[expose] def testVertex : Code .standard 32 :=
  .seq loadBC (.seq Signed.add (.seq loadAC Signed.add))

open Reg in
/-- Remember a genuine zero-sum vertex, then advance the interval counter. -/
@[expose] def finishVertex : Code .standard 32 := ram[
  if Signed.result = zero then [ found ← one; witness ← first + index ]
  else [ witness ← witness ]; index ← index + one ]

/-- One complete verification step. -/
@[expose] def step : Code .standard 32 := .seq testVertex finishVertex

/-- Fixed native interval verifier; only the actual loop count depends on input. -/
@[expose] def program : Code .standard 32 :=
  .seq setup (.loop (.lt Reg.index Reg.length) step)

/-- Fixed instruction graph, independent of dimensions and physical width. -/
theorem program_fixed : program.size ≤ 160 ∧ ¬program.ReadsWidth := by decide

/-- Actual signed verification of one original candidate vertex, with every address and
arithmetic instruction charged. The first partial sum must fit the next kernel's signed
source range; the complete initialized caller derives this from the original weight bound. -/
theorem exec_testVertex {w rb ra c : ℕ} {ab bc ac : ℤ} (x : Data 32)
    (hrowB : x.regs Reg.rowB = rb) (hrowA : x.regs Reg.rowA = ra)
    (hindex : x.regs Reg.index = c) (hwab : x.regs Reg.wab = Signed.encode ab)
    (hBC : x.mem (rb + c) = Signed.encode bc)
    (hAC : x.mem (ra + c) = Signed.encode ac)
    (haddr : Fits (w + 2) (rb + ra + c + 1))
    (hab : GenericRAM.Signed.Fits w ab) (hbc : GenericRAM.Signed.Fits w bc)
    (hac : GenericRAM.Signed.Fits w ac) (hpartial : GenericRAM.Signed.Fits w (ab + bc)) :
    ∃ y, ExecWithin (w + 2) testVertex x y 36 ∧
      y.regs Signed.result = Signed.encode (ab + bc + ac) ∧ y.mem = x.mem ∧
      ∀ i : Fin 32, 9 ≤ i.val → i ≠ Reg.address → y.regs i = x.regs i := by
  unfold testVertex loadBC loadAC
  wram_exec [hrowB, hindex, hwab, hBC]
  wram_call (Signed.exec_add hab hbc _ (by wram_simp) (by wram_simp))
    with b ⟨bsum, bmem, bframe⟩
  change b.regs Signed.result = Signed.encode (ab + bc) at bsum
  wram_simp at bmem
  have bra : b.regs Reg.rowA = ra :=
    (bframe _ (Or.inr (by decide))).trans (by wram_simp [hrowA])
  have bindex : b.regs Reg.index = c :=
    (bframe _ (Or.inr (by decide))).trans (by wram_simp [hindex])
  wram_exec [bsum, bra, bindex, bmem ▸ hAC]
  wram_call (Signed.exec_add hpartial hac _ (by wram_simp) (by wram_simp))
    with y ⟨ysum, ymem, yframe⟩
  wram_simp at ymem
  refine ⟨by decide, ysum, ymem.trans bmem, fun i hi hne => ?_⟩
  have h1 : i ≠ Signed.left := fun h => absurd (h ▸ hi) (by decide)
  have h2 : i ≠ Signed.right := fun h => absurd (h ▸ hi) (by decide)
  refine (yframe i (Or.inr hi)).trans ((by wram_simp [h1, h2, hne] : _ = b.regs i).trans
    ((bframe i (Or.inr hi)).trans ?_))
  wram_simp [h1, h2, hne]

/-- Initialize the actual verifier in fifteen instructions, preserving the original arguments
and memory. In particular the weight is loaded from the original A–B array, not supplied as
an accepted modular candidate. -/
theorem exec_setup {W : ℕ} (A : Args) (x : Data 32) (v : ℤ)
    (hx : A.InRegisters x) (ha : A.a < A.n) (hb : A.b < A.n)
    (hc : A.first + A.length ≤ A.n)
    (hread : x.mem (A.ab + (A.a * A.n + A.b)) = Signed.encode v)
    (hfit : Fits W A.addressBound) :
    ∃ y, ExecWithin W setup x y 15 ∧ A.InRegisters y ∧ y.mem = x.mem ∧
      y.regs Reg.one = 1 ∧ y.regs Reg.zero = 0 ∧ y.regs Reg.found = 0 ∧
      y.regs Reg.index = 0 ∧ y.regs Reg.rowB = A.bc + A.b * A.n + A.first ∧
      y.regs Reg.rowA = A.ac + A.a * A.n + A.first ∧
      y.regs Reg.wab = Signed.encode v := by
  obtain ⟨hab, hbc, hac, hn, ha', hb', hf, hl⟩ := hx
  have hiab : A.a * A.n + A.b < A.n * A.n := by stride_omega
  have hrowB : A.b * A.n + A.first ≤ A.n * A.n := by stride_omega
  have hrowA : A.a * A.n + A.first ≤ A.n * A.n := by stride_omega
  have hread' : x.mem (A.a * A.n + A.b + A.ab) = Signed.encode v := by
    simpa only [Nat.add_comm] using hread
  dsimp only [Args.addressBound] at hfit
  wram_exec [setup, hab, hbc, hac, hn, ha', hb', hf, hl, hread']
  unfold Args.InRegisters
  wram_simp [hab, hbc, hac, hn, ha', hb', hf, hl]
  exact ⟨by omega, by omega⟩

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
    wram_call (exec_testVertex (rb := A.bc + A.b * A.n + A.first)
      (ra := A.ac + A.a * A.n + A.first) (c := v Reg.index) _
      (by wram_simp [srowB]) (by wram_simp [srowA]) (by wram_simp)
      (by wram_simp [swab]) (by wram_simp [hreadB]) (by wram_simp [hreadA]) (by fits)
      (hU.of_natAbs_le ((hmag A.a ha A.b hb).1.trans hU2))
      (hU.of_natAbs_le ((hmag A.b hb _ hcur).2.1.trans hU2))
      (hU.of_natAbs_le ((hmag A.a ha _ hcur).2.2.trans hU2)) hsumfit)
      framed with v₂ m₂ ⟨bsum, bmem, -⟩
    wram_exec * [finishVertex, sargs.2.2.2.2.2.2.1]
    · have htot : total (A.first + v Reg.index) = 0 := Signed.encode_injective (bsum.symm.trans hc)
      wram_simp
      exact ⟨by omega, bmem.trans ym, Or.inr trivial,
        ⟨fun _ => ⟨v Reg.index, by omega, htot⟩, fun _ => trivial⟩,
        fun _ => ⟨by omega, by omega, htot⟩⟩
    · have htot : total (A.first + v Reg.index) ≠ 0 :=
        fun h => hc (bsum.trans (by dsimp only [total] at h; rw [h]; rfl))
      wram_simp
      refine ⟨by omega, bmem.trans ym, yflag, ?_, ?_⟩
      · rw [yiff]
        exact ⟨fun ⟨j, hj, hz⟩ => ⟨j, by omega, hz⟩,
          fun ⟨j, hj, hz⟩ => ⟨j, by have : j ≠ v Reg.index := fun he => htot (he ▸ hz); omega, hz⟩⟩
      · exact fun hf => let ⟨hlo, hhi, hz⟩ := ywit hf; ⟨hlo, by omega, hz⟩
  case post =>
    rintro v m ⟨hk, ym, yflag, yiff, ywit⟩
    rw [show v Reg.index = A.length by omega] at yiff ywit
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := sargs
    refine ⟨by simp [List.sum_replicate]; omega,
      by unfold Args.InRegisters; wram_simp [h1, h2, h3, h4, h5, h6, h7, h8],
      ym, yflag, ⟨fun hf => let ⟨j, hj, hz⟩ := yiff.mp hf; ⟨A.first + j, by omega, by omega, hz⟩,
        fun ⟨c, hlo, hhi, hz⟩ => yiff.mpr ⟨c - A.first, Nat.sub_lt_left_of_lt_add hlo hhi,
          (Nat.add_sub_of_le hlo).symm ▸ hz⟩⟩, ywit⟩

section FiniteBridge

open Cslib.Algorithms.ExactTriangle

/-- Native interval exhaustion is exactly failure of the existing finite piece scan. The
array equations describe the same original integer weights; no witness routine is assumed. -/
theorem fails_iff_scanPiece_eq_none {n D g k : ℕ}
    (AB BC AC : ℕ → ℕ → ℤ) (wAB wBC wAC : Fin n → Fin n → ℤ)
    (hD : 16 ≤ D) (hg : 1 ≤ g)
    (hAB : ∀ u v : Fin n, AB u.val v.val = wAB u v)
    (hBC : ∀ u v : Fin n, BC u.val v.val = wBC u v)
    (hAC : ∀ u v : Fin n, AC u.val v.val = wAC u v)
    (a b : Fin n) :
    let first := k * pieceSize D g
    let length := min (pieceSize D g) (n - first)
    (∀ c : Fin length, AB a.val b.val + BC b.val (first + c.val) +
      AC a.val (first + c.val) ≠ 0) ↔ scanPiece wAB wBC wAC D g k a b = none := by
  let first := k * pieceSize D g
  let length := min (pieceSize D g) (n - first)
  have heq (c : Fin n) : AB a.val b.val + BC b.val c.val + AC a.val c.val =
      weightSum wAB wBC wAC a b c := by rw [hAB, hBC, hAC]; rfl
  rw [scanPiece_eq_none_iff]
  constructor
  · intro hfail c hc
    have hinterval : first ≤ c.val ∧ c.val < first + length :=
      (mem_piece_iff_interval hD hg c).mp hc
    simpa only [show k * pieceSize D g + (c.val - first) = c.val by omega, heq] using
      hfail ⟨c.val - first, by omega⟩
  · intro hfail j
    have hj : j.val < length := j.isLt
    have hl := min_le_right (pieceSize D g) (n - first)
    let c : Fin n := ⟨first + j.val, by omega⟩
    simpa only [← heq c] using hfail c ((mem_piece_iff_interval hD hg c).mpr
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩)

end FiniteBridge

end Cslib.Algorithms.WordRAM.ExactTriangle.WitnessScan
