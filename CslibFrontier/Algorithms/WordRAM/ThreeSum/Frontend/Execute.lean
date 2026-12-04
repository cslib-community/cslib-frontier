/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Frontend.Arrays
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop

/-!
# Complete descriptor-table execution

The invariant retains every completed descriptor and compact payload, both full radix arrays,
and all memory outside the allocated frontend region.

## Main results

The enumeration loop charges each native array scan, descriptor store and allocation advance.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Frontend.Arrays

open Cslib.WordRAM Select Scan

/-- Immutable registers of the complete enumeration loop. -/
structure Registers (l : Layout) (U k : ℕ) (x : Data 48) : Prop where
  /-- Original magnitude promise. -/
  magnitude : x.regs Select.magnitude = U
  /-- Original input length and explicit bit budget. -/
  inputLen : x.regs Arrays.inputLen = l.n
  digits : x.regs Arrays.digits = l.digits
  /-- Exact radix key/count pointers and distinct-key length. -/
  keys : x.regs Scan.keys = 1 + 2 * l.n
  counts : x.regs Scan.counts = 1 + 3 * l.n
  len : x.regs Scan.len = k
  /-- Computed layout values. -/
  splits : x.regs Arrays.splits = l.splits
  triples : x.regs Arrays.triples = l.count
  arrays : x.regs Arrays.arrays = l.arrays
  capacity : x.regs Arrays.capacity = l.capacity
  descriptors : x.regs Arrays.descriptors = l.descriptors
  heapEnd : x.regs Arrays.heapEnd = l.endpoint
  /-- All small constants are real native registers. -/
  constants : x.regs zero = 0 ∧ x.regs one = 1 ∧ x.regs two = 2 ∧
    x.regs three = 3 ∧ x.regs four = 4 ∧ x.regs five = 5

/-- The body preserves every immutable layout and source register. -/
theorem Registers.transfer {l : Layout} {U k : ℕ} {x y : Data 48}
    (h : Registers l U k x) (hr : ∀ i, body.Preserves i → y.regs i = x.regs i) :
    Registers l U k y := by
  regs_frame

/-- Every layout scalar and partial allocation is below the explicit arithmetic budget. -/
theorem layout_bounds (l : Layout) (U : ℕ) :
    l.n + 1 ≤ budget l U ∧ l.digits * l.digits ≤ budget l U ∧
    l.splits ≤ budget l U ∧ l.count ≤ budget l U ∧ l.arrays ≤ budget l U ∧
    2 * l.arrays ≤ budget l U ∧ l.payloads ≤ budget l U ∧
    l.arrays * l.capacity ≤ budget l U ∧ l.endpoint ≤ budget l U ∧
    4 * U + 2 ≤ budget l U ∧ 5 ≤ budget l U := by
  have hmul : l.arrays * l.capacity = l.capacity * l.arrays := Nat.mul_comm _ _
  have hsq : l.digits * l.digits = l.digits ^ 2 := (pow_two _).symm
  dsimp only [budget, Layout.endpoint, Layout.pointer, Layout.payloads, Layout.descriptors,
    Layout.splits, Layout.count, Layout.arrays] at hmul ⊢
  omega

/-- Setup computes all constants and addresses with actual instructions, preserving all memory. -/
theorem setup_exec {w U : ℕ} (l : Layout) (k : ℕ) (x : Data 48)
    (hU : x.regs Select.magnitude = U) (hn : x.regs inputLen = l.n)
    (hΛ : x.regs digits = l.digits) (hk : x.regs Scan.keys = 1 + 2 * l.n)
    (hc : x.regs Scan.counts = 1 + 3 * l.n) (hlen : x.regs len = k)
    (hd : x.regs descriptors = l.descriptors) (hfit : Fits w (budget l U)) :
    ∃ y, ExecWithin w setup x y 19 ∧ Registers l U k y ∧
      y.regs current = 0 ∧ y.regs heap = l.pointer 0 ∧ y.mem = x.mem := by
  have hf (v : ℕ) (hv : v ≤ budget l U) : Fits w v := hfit.of_le hv
  refine WP.exists_execWithin ?_
  wram_exec (disch := (
    try dsimp only [budget, Layout.endpoint, Layout.pointer, Layout.payloads,
      Layout.descriptors, Layout.capacity, Layout.arrays, Layout.count, Layout.splits]
    try ring_nf
    omega)) [setup, hn, hΛ, hd, hf]
  wram_simp
  refine ⟨?_, ?_⟩
  · constructor
    all_goals wram_simp
    all_goals
      first
      | assumption
      | trivial
      | (dsimp only [Layout.splits, Layout.count, Layout.arrays,
          Layout.capacity, Layout.endpoint, Layout.pointer, Layout.payloads]; ring)
  · dsimp only [Layout.pointer, Layout.payloads, Layout.arrays, Layout.count, Layout.splits]
    ring

/-- All compact arrays and six-word descriptors are produced by the complete native loop. -/
theorem loop_exec {w U : ℕ} (l : Layout) (rs : List (ℕ × ℕ)) (x : Data 48)
    (hr : Registers l U rs.length x) (hidx : x.regs current = 0)
    (hheap : x.regs heap = l.pointer 0) (hlen : rs.length ≤ l.n)
    (hk : Block.HoldsList (1 + 2 * l.n) (rs.map Prod.fst) x.mem)
    (hc : Block.HoldsList (1 + 3 * l.n) (rs.map Prod.snd) x.mem)
    (hkeys : ∀ p ∈ rs, p.1 ≤ 2 * U + 1 ∧ p.1 / 2 ≤ U)
    (hfit : Fits w (budget l U)) :
    ∃ y, ExecWithin w (.loop (.lt current arrays) body) x y
        (l.arrays * (43 * rs.length + 32) + 2) ∧
      Output l U rs y.mem ∧ y.regs current = l.arrays ∧ y.regs heap = l.endpoint ∧
      Registers l U rs.length y ∧
      Block.HoldsList (1 + 2 * l.n) (rs.map Prod.fst) y.mem ∧
      Block.HoldsList (1 + 3 * l.n) (rs.map Prod.snd) y.mem ∧
      Modifies (Block.mk l.descriptors (l.endpoint - l.descriptors)).footprint x.mem y.mem := by
  obtain ⟨-, -, -, -, ha_bd, -, -, -, he, hlabel, hsmall⟩ := layout_bounds l U
  have hbase : l.descriptors ≤ l.pointer 0 := by dsimp [Layout.pointer, Layout.payloads]; omega
  have hN : 1 + 4 * l.n ≤ l.endpoint := by
    dsimp only [Layout.endpoint, Layout.pointer, Layout.payloads, Layout.descriptors]; omega
  have hlow {m : ℕ → ℕ}
      (hm : Modifies (Block.mk l.descriptors (l.endpoint - l.descriptors)).footprint x.mem m)
      {b : ℕ} {vs : List ℕ} (hb : b + vs.length ≤ l.descriptors) (h : Block.HoldsList b vs x.mem) :
      Block.HoldsList b vs m := fun i =>
    (hm _ (by simp only [Block.mem_footprint, Block.Owns]; omega)).trans (h i)
  refine WP.exists_execWithin ?_
  wram_fold (fun rest y =>
      y.regs current + rest.length = l.arrays ∧
      y.regs heap = l.pointer (y.regs current) ∧
      (∀ i < y.regs current,
        y.mem (l.descriptors + 2 * i) = (Math.array U l.digits rs i).length ∧
        y.mem (l.descriptors + 2 * i + 1) = l.pointer i ∧
        Block.HoldsList (l.pointer i) (Math.array U l.digits rs i) y.mem) ∧
      Modifies (Block.mk l.descriptors (l.endpoint - l.descriptors)).footprint x.mem y.mem)
    over (List.replicate l.arrays ()) cost (fun _ => 43 * rs.length + 30)
  case init =>
    exact ⟨by simp [hidx], hidx ▸ hheap, fun _ hi => absurd hi (by omega), Modifies.refl _ _⟩
  case exit => rintro v m ⟨hc', -⟩; rw [hr.arrays]; omega
  case step =>
    rintro _ as v m ⟨hcur, hyheap, hyout, hyframe⟩
    have hj : v current < l.arrays := by omega
    refine ⟨by rw [hr.arrays]; omega, ?_⟩
    have hyr : Registers l U rs.length (x.havoc body v m) :=
      hr.transfer fun i hi => Data.havoc_regs_of_preserves hi ..
    have hnext : l.pointer (v current + 1) ≤ l.endpoint := l.pointer_mono (by omega)
    have hcur_le : l.pointer (v current) ≤ l.endpoint := l.pointer_mono (by omega)
    have hsource : 1 + 4 * l.n ≤ l.pointer (v current) :=
      hbase.trans (l.pointer_mono (Nat.zero_le _))
    have hnext_cap : l.pointer (v current) + (l.n + 1) ≤ l.endpoint := by
      simpa only [Layout.pointer_succ, Layout.capacity] using hnext
    have hykeys := hlow hyframe (by dsimp [Layout.descriptors]; simp; omega) hk
    have hycounts := hlow hyframe (by dsimp [Layout.descriptors]; simp; omega) hc
    have hready : ScanReady w rs ((x.havoc body v m).set dst ((x.havoc body v m).regs heap)) :=
      ⟨by wram_simp [hyr.len], by wram_simp [hyr.constants],
       by wram_simp [hyr.keys]; exact hykeys, by wram_simp [hyr.counts]; exact hycounts,
       fun p hp => by fits [(hkeys p hp).1, hlabel],
       fun p hp => by wram_simp [hyr.magnitude]; exact (hkeys p hp).2.trans (by omega),
       fun p hp => by fits [(hkeys p hp).1, hlabel],
       by wram_simp [hyr.magnitude]; fits, by fits,
       by wram_simp [hyr.keys]; fits, by wram_simp [hyr.counts]; fits,
       by wram_simp [hyheap]; fits, by wram_simp [hyr.keys, hyheap]; omega,
       by wram_simp [hyr.counts, hyheap]; omega⟩
    have hdesc_lt := l.descriptor_before hj (v current)
    have hdesc_le : l.descriptors + 2 * v current + 2 ≤ l.endpoint :=
      hdesc_lt.trans (l.pointer_mono (by omega))
    wram_call (body_exec (j := v current) (x.havoc body v m) rs hready ..)
        [hr.magnitude, hr.digits, hr.splits, hr.capacity, hr.descriptors, Layout.splits,
          Layout.capacity, Layout.pointer_succ, hyheap, hdesc_lt, hdesc_le, hnext, he]
      with z ⟨hzi, hzh, hzd0, hzd1, hzp, hzf⟩
    wram_simp [hr.descriptors, hyheap, hr.capacity] at hzi hzh hzd0 hzd1 hzp hzf
    have hf (b : ℕ) (ho : b < l.pointer (v current) ∨ l.pointer (v current + 1) ≤ b)
        (hb0 : b ≠ l.descriptors + 2 * v current) (hb1 : b ≠ l.descriptors + 2 * v current + 1) :
        z.mem b = m b := hzf b (by simpa only [Layout.pointer_succ] using ho) hb0 hb1
    have hview : Set.EqOn z.mem m {b | (b < l.pointer (v current) ∨ l.pointer (v current + 1) ≤ b) ∧
        b ≠ l.descriptors + 2 * v current ∧ b ≠ l.descriptors + 2 * v current + 1} :=
      fun {_} hb => hf _ hb.1 hb.2.1 hb.2.2
    refine ⟨le_rfl, by omega, by rw [hzi, Layout.pointer_succ]; exact hzh, fun i hi => ?_, ?_⟩
    · obtain rfl | hij := eq_or_ne i (v current)
      · exact ⟨hzd0, hzd1, hzp⟩
      · have hi' : i < v current := by omega
        obtain ⟨h0, h1, hp⟩ := hyout i hi'
        have hbefore := l.descriptor_before (hi'.trans hj) (v current)
        have hlen' := (Math.length_array_le U l.digits rs i).trans
          (show rs.length + 1 ≤ l.capacity by dsimp [Layout.capacity]; omega)
        have hptr := l.pointer_mono (show i + 1 ≤ v current by omega)
        rw [Layout.pointer_succ] at hptr
        have htable := l.descriptor_before hj i
        exact ⟨(hf _ (.inl (by omega)) (by omega) (by omega)).trans h0,
          (hf _ (.inl (by omega)) (by omega) (by omega)).trans h1, by ram_keep hp using hview⟩
    · intro b hnot
      have hb : b < l.descriptors ∨ l.endpoint ≤ b := by
        simp only [Block.mem_footprint, Block.Owns] at hnot; omega
      exact (hf b (by rcases hb with hb | hb <;> omega) (by omega) (by omega)).trans
        (hyframe b hnot)
  case post =>
    rintro v m ⟨hcur, hyheap, hyout, hyframe⟩
    have hyr : Registers l U rs.length (x.havoc body v m) :=
      hr.transfer fun i hi => Data.havoc_regs_of_preserves hi ..
    refine ⟨by simp only [List.map_const', List.sum_replicate, List.length_replicate,
        Nat.nsmul_eq_mul, Nat.add_assoc, Nat.reduceAdd]; omega,
      fun j hj => hyout j (by omega), hcur, by simpa only [hcur, Layout.endpoint] using hyheap,
      hyr, hlow hyframe (by dsimp [Layout.descriptors]; simp; omega) hk,
      hlow hyframe (by dsimp [Layout.descriptors]; simp; omega) hc, hyframe⟩

/-- Complete array/descriptor construction, including all native constant and layout setup. -/
theorem exec {w U : ℕ} (l : Layout) (rs : List (ℕ × ℕ)) (x : Data 48)
    (hU : x.regs Select.magnitude = U) (hn : x.regs inputLen = l.n)
    (hΛ : x.regs digits = l.digits) (hkreg : x.regs Scan.keys = 1 + 2 * l.n)
    (hcreg : x.regs Scan.counts = 1 + 3 * l.n) (hlenreg : x.regs len = rs.length)
    (hd : x.regs descriptors = l.descriptors) (hlen : rs.length ≤ l.n)
    (hk : Block.HoldsList (1 + 2 * l.n) (rs.map Prod.fst) x.mem)
    (hc : Block.HoldsList (1 + 3 * l.n) (rs.map Prod.snd) x.mem)
    (hkeys : ∀ p ∈ rs, p.1 ≤ 2 * U + 1 ∧ p.1 / 2 ≤ U)
    (hfit : Fits w (budget l U)) :
    ∃ y, ExecWithin w program x y (l.arrays * (43 * rs.length + 32) + 21) ∧
      Output l U rs y.mem ∧ Registers l U rs.length y ∧ y.regs heap = l.endpoint ∧
      Block.HoldsList (1 + 2 * l.n) (rs.map Prod.fst) y.mem ∧
      Block.HoldsList (1 + 3 * l.n) (rs.map Prod.snd) y.mem ∧
      Modifies (Block.mk l.descriptors (l.endpoint - l.descriptors)).footprint x.mem y.mem := by
  refine WP.exists_execWithin ?_
  unfold program
  wram_call (setup_exec l rs.length x hU hn hΛ hkreg hcreg hlenreg hd hfit)
    with a ⟨har, hai, hah, ham⟩
  wram_call (loop_exec l rs a har hai hah hlen (ham ▸ hk) (ham ▸ hc) hkeys hfit)
    with y ⟨hout, _, hyh, hyr, hykeys, hycounts, hyframe⟩
  exact ⟨by omega, hout, hyr, hyh, hykeys, hycounts, ham ▸ hyframe⟩

end Cslib.Algorithms.WordRAM.ThreeSum.Frontend.Arrays
