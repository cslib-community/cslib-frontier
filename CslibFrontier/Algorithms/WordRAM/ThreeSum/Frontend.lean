/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Frontend.Program
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Computability.WordRAM.Width

/-!
# Complete native distinct-position 3SUM frontend

One finite 128-register program per fixed exponent starts from ordinary native initialized
signed input. It computes `(n + 2)^κ`, sorts with an explicit magnitude-derived bit count,
retains full multiplicities, and writes six-word descriptors of compact injective arrays.
Reading the descriptors gives exactly the existing `ThreeSum.inputs`, in its existing order,
including empty arrays and the two multiplicity triples at lengths zero, one, and two.

The mathematical definitions are reused from the frontend adaptation of
`anthropics/formal-math@16a5ce41304fcdaea4e0be7c132e1c361dc26da5`,
`PaperStatements.lean` lines 1358–1376. In particular `twiceSet` contains positive `2 * a`.
Native programs, layout, and charged proofs here are original; no source machine is imported.
This is the frontend component, not complete Chan–He preprocessing or a subquadratic solver.

## Main definitions

* `Arrays.Registers`: immutable registers of the complete enumeration loop.
* `layout`: six-word descriptors followed by disjoint capacity-`n + 1` payload blocks.
* `width`, `cost`, `costCoefficient`: derived positive logarithmic width and charged instructions.

## Main results

* `Arrays.exec`: complete array/descriptor construction with layout setup and memory frame.
* `exec_input`: initialized-input execution, exact slots/frame, and full multiplicities.
* `construct_preserves_parameters`: computed parameters remain available to the traversal caller.
* `runs_input`: exact existing-root readback and complete native halting execution.
* `cost_bound`: explicit uniform logarithmic-square instruction bound.
* `intermediates_polynomial`: polynomial bound on all intermediate words across every run prefix.
-/

@[expose] public section

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Frontend.Arrays

open Cslib.WordRAM Select Scan

attribute [local wram_arith] budget Layout.endpoint Layout.pointer Layout.payloads
  Layout.descriptors Layout.splits Layout.count Layout.arrays Layout.capacity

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
  wram_omega [Nat.mul_comm l.arrays l.capacity, (pow_two l.digits).symm]

/-- Setup computes all constants and addresses with actual instructions, preserving all memory. -/
theorem setup_exec {w U : ℕ} (l : Layout) (k : ℕ) (x : Data 48)
    (hU : x.regs Select.magnitude = U) (hn : x.regs inputLen = l.n)
    (hΛ : x.regs digits = l.digits) (hk : x.regs Scan.keys = 1 + 2 * l.n)
    (hc : x.regs Scan.counts = 1 + 3 * l.n) (hlen : x.regs len = k)
    (hd : x.regs descriptors = l.descriptors) (hfit : Fits w (budget l U)) :
    ∃ y, ExecWithin w setup x y 19 ∧ Registers l U k y ∧
      y.regs current = 0 ∧ y.regs heap = l.pointer 0 ∧ y.mem = x.mem := by
  have hf (v : ℕ) (hv : v ≤ budget l U) : Fits w v := hfit.of_le hv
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
  have hbase : l.descriptors ≤ l.pointer 0 := by wram_omega
  have hN : 1 + 4 * l.n ≤ l.endpoint := by wram_omega
  have hlow {m : ℕ → ℕ}
      (hm : Modifies (Block.mk l.descriptors (l.endpoint - l.descriptors)).footprint x.mem m)
      {b : ℕ} {vs : List ℕ} (hb : b + vs.length ≤ l.descriptors) (h : Block.HoldsList b vs x.mem) :
      Block.HoldsList b vs m := fun i =>
    (hm _ (by simp only [Block.mem_footprint]; wram_omega)).trans (h i)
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
    have hykeys := hlow hyframe (by simp only [List.length_map]; wram_omega) hk
    have hycounts := hlow hyframe (by simp only [List.length_map]; wram_omega) hc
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
          (show rs.length + 1 ≤ l.capacity by wram_omega)
        have hptr := l.pointer_mono (show i + 1 ≤ v current by omega)
        rw [Layout.pointer_succ] at hptr
        have htable := l.descriptor_before hj i
        exact ⟨(hf _ (.inl (by omega)) (by omega) (by omega)).trans h0,
          (hf _ (.inl (by omega)) (by omega) (by omega)).trans h1, by ram_keep hp using hview⟩
    · intro b hnot
      have hb : b < l.descriptors ∨ l.endpoint ≤ b := by
        simp only [Block.mem_footprint] at hnot; wram_omega
      exact (hf b (by rcases hb with hb | hb <;> omega) (by omega) (by omega)).trans
        (hyframe b hnot)
  case post =>
    rintro v m ⟨hcur, hyheap, hyout, hyframe⟩
    have hyr : Registers l U rs.length (x.havoc body v m) :=
      hr.transfer fun i hi => Data.havoc_regs_of_preserves hi ..
    refine ⟨by simp only [List.map_const', List.sum_replicate, List.length_replicate,
        Nat.nsmul_eq_mul, Nat.add_assoc, Nat.reduceAdd]; omega,
      fun j hj => hyout j (by omega), hcur, by simpa only [hcur, Layout.endpoint] using hyheap,
      hyr, hlow hyframe (by simp only [List.length_map]; wram_omega) hk,
      hlow hyframe (by simp only [List.length_map]; wram_omega) hc, hyframe⟩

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

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Frontend

open Cslib.WordRAM

/-- Layout computed from the actual unsigned input-length header and polynomial promise. -/
def layout (κ n : ℕ) : Layout :=
  ⟨n, Cslib.Algorithms.ThreeSum.labelBits (2 * (n + 2) ^ κ)⟩

/-- Physical unsigned width, including the two bits reserved when composing signed kernels. -/
def width (κ n : ℕ) : ℕ := 4 * ChanHe.Parameters.width κ n

/-- Concrete charged instruction bound, including the final halt. -/
def cost (κ n : ℕ) : ℕ :=
  let U := (n + 2) ^ κ
  let Λ := Cslib.Algorithms.ThreeSum.labelBits (2 * U)
  ChanHe.Parameters.time κ n U + RadixSort.deduplicateTime n Λ +
    (layout κ n).arrays * (43 * n + 32) + 38

/-- The width coefficient is positive, including exponent zero and empty input. -/
theorem width_pos (κ n : ℕ) : 0 < width κ n := by
  exact Nat.mul_pos (by decide) (ChanHe.Parameters.width_pos κ n)

/-- The physical width is explicitly `Cκ * clog₂(n+2)` with a positive coefficient. -/
theorem width_eq (κ n : ℕ) :
    width κ n = (80 * κ + 484) * Nat.clog 2 (n + 2) := by
  dsimp only [width, ChanHe.Parameters.width]
  ring

/-- All frontend arithmetic is bounded by the fourth power of the existing parameter budget. -/
theorem array_budget_le (n U : ℕ) :
    Arrays.budget ⟨n, Cslib.Algorithms.ThreeSum.labelBits (2 * U)⟩ U ≤
      ChanHe.Parameters.Math.budget n U ^ 4 := by
  let P := ChanHe.Parameters.Math.budget n U
  let Λ := Cslib.Algorithms.ThreeSum.labelBits (2 * U)
  let A := 3 * (2 * Λ ^ 2 + 2)
  have hP : 8 * U + 4 * n + 64 ≤ P := by dsimp [P, ChanHe.Parameters.Math.budget]; omega
  have h64 : 64 ≤ P := by omega
  have hn : n + 3 ≤ P := by omega
  have hΛ : Λ ≤ P := by
    have hlog := Nat.log_le_self 2 (4 * U)
    dsimp only [Λ, Cslib.Algorithms.ThreeSum.labelBits]
    rw [show 2 * (2 * U) = 4 * U by omega]
    omega
  have hsq : Λ ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hΛ 2
  have hA : A ≤ 12 * P ^ 2 := by dsimp only [A]; nlinarith
  have hm := Nat.mul_le_mul hn hA
  have hbudget : Arrays.budget ⟨n, Λ⟩ U = 1 + 4 * n + (n + 3) * A + 8 * U + 8 * Λ + 64 := by
    dsimp only [Arrays.budget, Layout.endpoint, Layout.pointer, Layout.payloads,
      Layout.descriptors, Layout.capacity, Layout.arrays, Layout.count, Layout.splits, A]
    ring
  have hP3 : P ≤ P ^ 3 := by nlinarith
  have hP4 : 64 * P ^ 3 ≤ P ^ 4 := by
    have := Nat.mul_le_mul_right (P ^ 3) h64
    nlinarith
  change Arrays.budget ⟨n, Λ⟩ U ≤ P ^ 4
  rw [hbudget]
  nlinarith

/-- The derived physical width discharges the complete native frontend budget. -/
theorem array_budget_fits {κ n w : ℕ} (hw : width κ n ≤ w) :
    Fits w (Arrays.budget (layout κ n) ((n + 2) ^ κ)) := by
  have hf : Fits (width κ n) (ChanHe.Parameters.Math.budget n ((n + 2) ^ κ) ^ 4) := by
    simpa only [Fits, width, ← pow_mul, Nat.mul_comm] using
      Nat.pow_lt_pow_left (ChanHe.Parameters.budget_fits (κ := κ) (n := n) le_rfl) (by decide)
  exact (hf.of_le (array_budget_le n ((n + 2) ^ κ))).mono hw

/-- Input/header fitting follows from the same global magnitude and width promises. -/
theorem input_fits {κ w : ℕ} (input : List ℤ) (hw : width κ input.length ≤ w)
    (hvalues : ∀ z ∈ input, |z| ≤ ((input.length + 2) ^ κ : ℕ)) :
    InputFits w (input.map Signed.encode) := by
  exact ChanHe.Parameters.inputFits input
    ((Nat.le_mul_of_pos_left _ (by decide)).trans hw) hvalues

/-- The lower-level radix bit bound includes the largest signed key, even when `κ=0`. -/
theorem key_lt_two_pow {U : ℕ} (hU : 1 ≤ U) {z : ℤ} (hz : |z| ≤ (U : ℤ)) :
    Signed.encode z < 2 ^ Cslib.Algorithms.ThreeSum.labelBits (2 * U) := by
  have hk := (Math.key_bounds hz).1
  have hp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4 * U)
  change Signed.encode z < 2 ^ (Nat.log 2 (2 * (2 * U)) + 1)
  rw [show 2 * (2 * U) = 4 * U by omega]
  exact lt_of_le_of_lt (show Signed.encode z ≤ 4 * U by omega) hp

/-- The explicit radix bit count has a logarithmic bound independent of admitted physical width. -/
theorem digits_bound (κ n : ℕ) :
    (layout κ n).digits ≤ (20 * κ + 121) * Nat.clog 2 (n + 2) := by
  let E := 20 * κ + 120
  let L := Nat.clog 2 (n + 2)
  let U := (n + 2) ^ κ
  have hL : 1 ≤ L := Nat.clog_pos (by decide) (show 1 < n + 2 by omega)
  have hp : ChanHe.Parameters.Math.budget n U ≤ 2 ^ (E * L) := by
    calc
      _ ≤ (n + 2) ^ E := ChanHe.Parameters.Math.budget_polynomial κ n
      _ ≤ (2 ^ L) ^ E := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have h4 : 4 * U ≤ ChanHe.Parameters.Math.budget n U := by
    dsimp only [ChanHe.Parameters.Math.budget]
    omega
  have hlog : Nat.log 2 (4 * U) ≤ E * L := by
    calc
      _ ≤ Nat.log 2 (2 ^ (E * L)) := Nat.log_mono_right (h4.trans hp)
      _ = _ := Nat.log_pow (by decide) _
  change Cslib.Algorithms.ThreeSum.labelBits (2 * U) ≤ _
  dsimp only [Cslib.Algorithms.ThreeSum.labelBits]
  rw [show 2 * (2 * U) = 4 * U by omega]
  dsimp only [E, L] at *
  nlinarith

/-- The entire allocated region and arithmetic budget are polynomial in actual input length. -/
theorem array_budget_polynomial (κ n : ℕ) :
    Arrays.budget (layout κ n) ((n + 2) ^ κ) ≤ (n + 2) ^ (80 * κ + 480) := by
  calc
    _ ≤ ChanHe.Parameters.Math.budget n ((n + 2) ^ κ) ^ 4 := array_budget_le _ _
    _ ≤ ((n + 2) ^ (20 * κ + 120)) ^ 4 :=
      Nat.pow_le_pow_left (ChanHe.Parameters.Math.budget_polynomial κ n) 4
    _ = _ := by rw [← pow_mul]; congr 1; omega

/-- Every compact output integer fits the parent's signed kernel width `physicalWidth-2`.
Thus the parent's native signed arithmetic compiler runs at exactly the physical width here. -/
theorem signed_output_fits {κ n w : ℕ} (hw : width κ n ≤ w) {z : ℤ}
    (hz : |z| ≤ (2 * (n + 2) ^ κ : ℕ)) : GenericRAM.Signed.Fits (w - 2) z := by
  have hP := ChanHe.Parameters.budget_fits (κ := κ) (n := n) (w := ChanHe.Parameters.width κ n)
    le_rfl
  have hpos := ChanHe.Parameters.width_pos κ n
  have hW : ChanHe.Parameters.width κ n + 3 ≤ w := by dsimp only [width] at hw; omega
  have hfit : 2 * (n + 2) ^ κ < 2 ^ (w - 3) := by
    have hmag : 2 * (n + 2) ^ κ ≤ ChanHe.Parameters.Math.budget n ((n + 2) ^ κ) := by
      dsimp only [ChanHe.Parameters.Math.budget]; omega
    exact (hmag.trans_lt hP).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have habs := abs_le.mp hz
  have hfi : ((2 * (n + 2) ^ κ : ℕ) : ℤ) < (2 : ℤ) ^ (w - 3) := by exact_mod_cast hfit
  refine ⟨by omega, ?_, ?_⟩
  all_goals rw [show w - 2 - 1 = w - 3 by omega]
  all_goals omega

/-- A word at the canonical physical width has polynomial magnitude: the fourth power of
`ChanHe.Parameters.two_pow_width_le`. -/
theorem two_pow_width_le (κ n : ℕ) : 2 ^ width κ n ≤ (n + 2) ^ (160 * κ + 968) := by
  calc
    _ = (2 ^ ChanHe.Parameters.width κ n) ^ 4 := by rw [width, ← pow_mul, Nat.mul_comm]
    _ ≤ ((n + 2) ^ (40 * κ + 242)) ^ 4 :=
      Nat.pow_le_pow_left (ChanHe.Parameters.two_pow_width_le κ n) 4
    _ = _ := by
      rw [← pow_mul]
      exact congrArg (fun e : ℕ => (n + 2) ^ e) (by omega)

end Cslib.Algorithms.WordRAM.ThreeSum.Frontend

end

section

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

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Frontend

/-- Explicit uniform coefficient; deliberately coarse and independent of physical word width. -/
def costCoefficient (κ : ℕ) : ℕ := 2000 * (20 * κ + 121) ^ 2 + 400 * κ + 4000

/-- Concrete derivation from the actual charged instruction formula to logarithmic-square cost. -/
theorem cost_bound (κ n : ℕ) :
    cost κ n ≤ costCoefficient κ * (n + 1) * Nat.clog 2 (n + 2) ^ 2 := by
  let L := Nat.clog 2 (n + 2)
  let K := 20 * κ + 121
  let Λ := (layout κ n).digits
  let A := (layout κ n).arrays
  have hL : 1 ≤ L := Nat.clog_pos (by decide) (by omega)
  have hK : 1 ≤ K := by dsimp [K]; omega
  have hΛ : Λ ≤ K * L := digits_bound κ n
  have hKL : 1 ≤ K * L := by nlinarith
  have hAs : A ≤ 12 * (K * L) ^ 2 := by
    have := Nat.pow_le_pow_left hΛ 2
    dsimp only [A, Layout.arrays, Layout.count, Layout.splits, Λ]; nlinarith
  have hR := (show RadixSort.deduplicateTime n Λ ≤ (37 * Λ + 43) * (n + 1) by
    dsimp only [RadixSort.deduplicateTime]; nlinarith).trans
    (Nat.mul_le_mul_right (n + 1) (show 37 * Λ + 43 ≤ 80 * (K * L) ^ 2 by nlinarith))
  have hA := Nat.mul_le_mul hAs (show 43 * n + 32 ≤ 75 * (n + 1) by omega)
  have hParams := ChanHe.Parameters.time_bound κ n
  have hsqrt := Nat.sqrt_le_self n
  have hN : n + 1 ≤ (n + 1) * L ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hC := Nat.mul_le_mul_left (400 * κ + 3000)
    ((Nat.le_self_pow (n := 2) (by decide) L).trans (Nat.le_mul_of_pos_left (L ^ 2) n.succ_pos))
  change ChanHe.Parameters.time κ n ((n + 2) ^ κ) + RadixSort.deduplicateTime n Λ +
    A * (43 * n + 32) + 38 ≤ _
  dsimp only [costCoefficient, K, L] at *
  nlinarith

end Cslib.Algorithms.WordRAM.ThreeSum.Frontend

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Frontend

open Cslib.WordRAM

/-- Physical word width is never read, so it never determines the radix iteration count. -/
theorem not_readsWidth (κ : ℕ) : ¬(program κ).ReadsWidth := by
  have hp := (Code.readsWidth_rename parameterRegisters (ChanHe.Parameters.program κ)).not.mpr
    (ChanHe.Parameters.not_readsWidth κ)
  exact not_or.mpr ⟨hp, by decide⟩

/-- Code size depends only on the fixed exponent; the assembled final halt adds one. -/
theorem size_program (κ : ℕ) : (program κ).size = κ + 71 + construct.size := by
  exact congrArg (· + construct.size)
    ((Code.size_rename parameterRegisters _).trans (ChanHe.Parameters.size_program κ))

/-- The complete finite program halts with its descriptor count, and following its descriptors
gives exactly the existing frontend list. The memory witness is the actual native state just
before the final halt. No slot, bit budget, sorting result or fit is advice. -/
theorem runs_input {κ w : ℕ} (input : List ℤ) (hw : width κ input.length ≤ w)
    (hvalues : ∀ z ∈ input, |z| ≤ ((input.length + 2) ^ κ : ℕ)) :
    ∃ (y : Data 128) (steps : ℕ),
      Executes w ((program κ).program descriptorCount) (State.init (input.map Signed.encode))
        (layout κ input.length).count steps ∧
      Runs w ((program κ).program descriptorCount) (State.init (input.map Signed.encode))
        ⟨(program κ).size, y⟩ (steps - 1) ∧ steps ≤ cost κ input.length ∧
      readRoots (layout κ input.length) y.mem =
        Cslib.Algorithms.ThreeSum.inputs ((input.length + 2) ^ κ)
          (fun i : Fin input.length => input[i]) ∧
      y.regs descriptorBase = (layout κ input.length).descriptors ∧
      y.regs descriptorCount = (layout κ input.length).count ∧
      y.regs heapEnd = (layout κ input.length).endpoint ∧ y.Bounded w := by
  obtain ⟨y, rs, he, ho, hbase, hcount, hend, _, _, hkeys, hcounts, _, _, _, _⟩ :=
    exec_input input hw hvalues
  obtain ⟨steps, hsteps, hexec⟩ := he
  have hpos : 0 < cost κ input.length := by dsimp only [cost]; omega
  refine ⟨y, steps + 1, ?_, ?_, by omega, ?_, hbase, hcount, hend, ?_⟩
  · simpa only [hcount, State.init] using hexec.executes descriptorCount
  · simpa only [State.init, Nat.zero_add, Nat.add_sub_cancel] using
      hexec.runs (pc := 0) (p := (program κ).program descriptorCount)
        (Program.Contains.self _).append_left
  · exact ho.readback hkeys (fun p hp => (hcounts p hp).2) hvalues
  · exact hexec.bounded (Data.Bounded.init (input_fits input hw hvalues))

/-- Every run prefix at every admitted width uses polynomially bounded words. This includes
all memory words and registers, rather than merely the final output or a pair-count metric. -/
theorem intermediates_polynomial {κ w : ℕ} (input : List ℤ)
    (hw : width κ input.length ≤ w)
    (hvalues : ∀ z ∈ input, |z| ≤ ((input.length + 2) ^ κ : ℕ))
    {s : State 128} {steps : ℕ}
    (hr : Runs w ((program κ).program descriptorCount)
      (State.init (input.map Signed.encode)) s steps) :
    (∀ i, s.data.regs i < (input.length + 2) ^ (160 * κ + 968)) ∧
      ∀ a, s.data.mem a < (input.length + 2) ^ (160 * κ + 968) := by
  obtain ⟨_, _, he, _, _, _, _, _, _, _⟩ := runs_input input le_rfl hvalues
  obtain ⟨regs, mem, -⟩ := hr.prefix_bounds_init
    (Code.not_readsWidth_program (not_readsWidth κ) descriptorCount) hw
    (input_fits input le_rfl hvalues) he (two_pow_width_le κ input.length)
  exact ⟨regs, mem⟩

end Cslib.Algorithms.WordRAM.ThreeSum.Frontend

end
