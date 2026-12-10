/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.NodeSpec
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.TraversalStack
import CslibFrontier.Algorithms.ThreeSum.ChanHe.SelectorBounds
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.Sequence
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Tactic.UpdateSimp

/-!
# Complete charged native visit at one live Chan–He traversal entry

This module verifies argument delivery to the 64-register modulus and node kernels
(`prepareModulus_exec`, `prepareNode_exec`, `callModulus_exec`, `callNode_exec`), combined
pre-publication node construction (`construct_exec`), both local and catalogue-publishing
delivery blocks (`deliverLocal_exec`, `deliver_exec`), and their complete single-node visit
composition (`visit_exec`).

## Main definitions

* `modulusState`, `nodeState`, `recordLayout`: states and layout for native kernel calls.
* `construct`: both complete native kernels and argument setup before output publication.
* `deliverLocal`, `localVisit`, `localDeliveryState`: local delivery without a table store.
* `deliveryState`: exact state after all 24 catalogue-publishing delivery instructions.

## Main results

* `prepareModulus_exec`, `prepareNode_exec`, `callModulus_exec`, `callNode_exec`: charged
  argument delivery and renamed kernel calls preserving traversal and stack registers.
* `construct_exec`: charged modulus and node construction before publication.
* `deliverLocal_exec`, `localDeliveryState_mem`: charged local metadata delivery.
* `deliver_exec`, `delivery_output`: charged catalogue delivery and output readback.
* `visit_exec`: complete charged native live-node visit.

These calling-convention and native composition proofs are original.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

open Cslib.WordRAM

/-! ### Native argument delivery and kernel calls -/

/-- The exact state after the fourteen-instruction modulus argument block. -/
def modulusState (x : Data 128) : Data 128 :=
  (((((((((((((x.set (kernel (CountCall.source 0)) (x.regs (slot 1))).set
    (kernel (CountCall.length 0)) (x.regs (slot 2))).set
    (kernel (CountCall.source 1)) (x.regs (slot 3))).set
    (kernel (CountCall.length 1)) (x.regs (slot 4))).set
    (kernel (CountCall.source 2)) (x.regs (slot 5))).set
    (kernel (CountCall.length 2)) (x.regs (slot 6))).set
    (kernel CountCall.scratch) (x.regs heap)).set
    (kernel CountCall.histogram) (x.regs heap + x.regs (slot 2))).set
    (kernel CountCall.histogram) (x.regs heap + x.regs (slot 2) + x.regs (slot 4))).set
    (kernel CountCall.histogram)
      (x.regs heap + x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6))).set
    (kernel Search.limit) (x.regs limit)).set (kernel Search.primes) (x.regs bitmap)).set
    (kernel CollisionTest.card) (x.regs primeCount)).set (kernel Modulus.digits) (x.regs digits)

/-- The exact state after the ten-instruction node argument block. -/
def nodeState (x : Data 128) : Data 128 :=
  (((((((((x.set (kernel (NodePacking.source 0)) (x.regs (slot 1))).set
    (kernel (NodePacking.length 0)) (x.regs (slot 2))).set
    (kernel (NodePacking.source 1)) (x.regs (slot 3))).set
    (kernel (NodePacking.length 1)) (x.regs (slot 4))).set
    (kernel (NodePacking.source 2)) (x.regs (slot 5))).set
    (kernel (NodePacking.length 2)) (x.regs (slot 6))).set
    (kernel NodePacking.base) (x.regs heap)).set
    (kernel NodePacking.groups) (x.regs groups)).set
    (kernel NodePacking.magnitude) (x.regs magnitude)).set
    (kernel NodePacking.modulus) (x.regs selected)

/-- The existing node layout instantiated by the traversal record and one computed modulus. -/
def recordLayout (x : Data 128) (M : ℕ) : NodePacking.Layout :=
  ⟨x.regs heap, fun j => x.regs (arrayLength j), x.regs groups, M, x.regs magnitude⟩

/-- The delivered node ABI has exactly the current record's layout. -/
theorem nodeState_layout (x : Data 128) :
    NodePacking.layout ((nodeState x).comap kernel) = recordLayout x (x.regs selected) := by
  unfold NodePacking.layout recordLayout
  congr 1 with j : 1
  fin_cases j <;> rfl

/-- The layout reads only persistent record/controller fields outside the selected-modulus word. -/
theorem recordLayout_congr (x y : Data 128) (M : ℕ)
    (h : ∀ i, 64 ≤ i.val → i ≠ selected → y.regs i = x.regs i) :
    recordLayout y M = recordLayout x M := by
  unfold recordLayout
  congr 1 <;> try exact h _ (by decide) (by decide)
  funext j; fin_cases j <;> exact h _ (by decide) (by decide)

/-- The final endpoint formula expressed entirely in the persistent traversal ABI. -/
theorem recordLayout_endpoint (x : Data 128) (M : ℕ) :
    (recordLayout x M).endpoint = x.regs heap + 3 + 2 *
      (x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6)) + 4 * x.regs groups + M := by
  rw [NodePacking.Layout.endpoint_eq]; rfl

private theorem kernel_ne {i : Fin 128} (hi : 64 ≤ i.val) (j : Fin 64) : i ≠ kernel j :=
  fun h => by have := congrArg Fin.val h; dsimp [kernel] at this; omega

private theorem set_kernel_regs (i : Fin 128) (hi : 64 ≤ i.val)
    (x : Data 128) (j : Fin 64) (v : ℕ) :
    (x.set (kernel j) v).regs i = x.regs i := Function.update_of_ne (kernel_ne hi j) ..

/-- Modulus argument delivery preserves every traversal and stack register. -/
theorem modulusState_preserves (x : Data 128) (i : Fin 128) (hi : 64 ≤ i.val) :
    (modulusState x).regs i = x.regs i := by
  simp only [modulusState, set_kernel_regs i hi]

/-- Node argument delivery preserves every traversal and stack register. -/
theorem nodeState_preserves (x : Data 128) (i : Fin 128) (hi : 64 ≤ i.val) :
    (nodeState x).regs i = x.regs i := by
  simp only [nodeState, set_kernel_regs i hi]

/-- Native modulus argument delivery charges the three histogram-base additions too.
A fit for their largest value derives all intermediate address fits. -/
theorem prepareModulus_exec {w : ℕ} (x : Data 128)
    (h : Fits w (x.regs heap + x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6))) :
    Exec w prepareModulus x (modulusState x) 14 := by
  unfold prepareModulus modulusState
  wram_exec

/-- Complete node argument delivery is ten native copies; no address arithmetic is hidden. -/
theorem prepareNode_exec {w : ℕ} (x : Data 128) :
    Exec w prepareNode x (nodeState x) 10 := by
  unfold prepareNode nodeState
  wram_exec

private theorem kernel_injective : Function.Injective kernel :=
  fun _ _ h => Fin.ext (congrArg (fun i : Fin 128 => i.val) h)

/-- Actual argument delivery and complete two-prime computation inside the traversal's fixed
register file. The mathematical filters may fail; their default-one selections are still bounded.
The bitmap/count are the outputs of the separate native prime-table routine. -/
theorem callModulus_exec {w : ℕ} (x : Data 128) (values : Fin 3 → ℕ → ℤ)
    (hm : 2 ≤ x.regs limit)
    (hmod : GenericRAM.Signed.Fits w ((x.regs limit ^ 2 : ℕ) : ℤ))
    (hbudget : Fits (w + 2) (Modulus.budget ((modulusState x).comap kernel)))
    (hcard : x.regs primeCount = (Nat.primesLE (x.regs limit)).card)
    (hbefore : x.regs bitmap + x.regs limit < x.regs heap)
    (hbitmap : ∀ q ≤ x.regs limit,
      x.mem (x.regs bitmap + q) = if q.Prime then 1 else 0)
    (hvalues : ∀ j i, i < x.regs (arrayLength j) → GenericRAM.Signed.Fits w (values j i))
    (hsrc : ∀ j, x.regs (arraySource j) + x.regs (arrayLength j) ≤ x.regs heap)
    (hinput : ∀ j i, i < x.regs (arrayLength j) →
      x.mem (x.regs (arraySource j) + i) = Signed.encode (values j i))
    (hinj : ∀ j, Set.InjOn (values j)
      (↑(Finset.range (x.regs (arrayLength j))) : Set ℕ)) :
    ∃ y, ExecWithin (w + 2) (.seq prepareModulus (Modulus.program.rename kernel)) x y
        (14 + Modulus.cost ((modulusState x).comap kernel)) ∧
      (∀ i, 64 ≤ i.val → y.regs i = x.regs i) ∧
      (∀ a < x.regs heap, y.mem a = x.mem a) ∧
      y.regs (kernel Modulus.output) = Cslib.Algorithms.ThreeSum.ChanHe.modulus
        (Nat.primesLE (x.regs limit)) (x.regs digits)
        ((Finset.range (x.regs (arrayLength 0))).image (values 0))
        ((Finset.range (x.regs (arrayLength 1))).image (values 1))
        ((Finset.range (x.regs (arrayLength 2))).image (values 2)) ∧
      1 ≤ y.regs (kernel Modulus.output) ∧ y.regs (kernel Modulus.output) ≤ x.regs limit ^ 2 := by
  let a := modulusState x
  let z := a.comap kernel
  have hn (j : Fin 3) : z.regs (CountCall.length j) = x.regs (arrayLength j) := by
    fin_cases j <;> rfl
  have hs (j : Fin 3) : z.regs (CountCall.source j) = x.regs (arraySource j) := by
    fin_cases j <;> rfl
  have hzm : z.regs Search.limit = x.regs limit := rfl
  have hzd : z.regs Modulus.digits = x.regs digits := rfl
  have hhist : Fits (w + 2)
      (x.regs heap + x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6)) := by
    change Fits (w + 2) (z.regs CountCall.histogram)
    have hbz : Fits (w + 2) (Modulus.budget z) := hbudget
    exact hbz.of_le (by dsimp only [Modulus.budget]; omega)
  have ha := prepareModulus_exec x hhist
  obtain ⟨y, hb, ⟨_, hprefix, _, hout⟩, hframe⟩ := ExecWithin.rename_post kernel_injective
    (Modulus.exec z values hm hmod hbudget hcard hbefore
    hbitmap
    (by intro j i hi; exact hvalues j i ((hn j) ▸ hi))
    (by intro j; change z.regs (CountCall.source j) + z.regs (CountCall.length j) ≤ x.regs heap
        rw [hs j, hn j]; exact hsrc j)
    (by
      intro j
      change x.regs heap + z.regs (CountCall.length j) ≤
        x.regs heap + x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6)
      rw [hn j]
      fin_cases j
      · change x.regs heap + x.regs (slot 2) ≤ _; omega
      · change x.regs heap + x.regs (slot 4) ≤ _; omega
      · change x.regs heap + x.regs (slot 6) ≤ _; omega)
    (by intro j i hi; change x.mem (z.regs (CountCall.source j) + i) = _
        rw [hs j]; exact hinput j i ((hn j) ▸ hi))
    (by intro j; simpa only [hn j] using hinj j))
  have hout' : y.regs (kernel Modulus.output) = Cslib.Algorithms.ThreeSum.ChanHe.modulus
      (Nat.primesLE (x.regs limit)) (x.regs digits)
      ((Finset.range (x.regs (arrayLength 0))).image (values 0))
      ((Finset.range (x.regs (arrayLength 1))).image (values 1))
      ((Finset.range (x.regs (arrayLength 2))).image (values 2)) := by
    simpa only [Data.comap_regs, hn, hzm, hzd] using hout
  refine ⟨y, ha.within.seq hb,
    fun i hi => (hframe i (fun j => (kernel_ne hi j).symm)).trans (modulusState_preserves x i hi),
    hprefix, hout', ?_⟩
  rw [hout']
  exact Cslib.Algorithms.ThreeSum.ChanHe.modulus_bounds_of_candidates (by omega)
    (fun q hq => (Nat.prime_of_mem_primesLE hq).two_le.trans' (by decide))
    (fun _ hq => Nat.le_of_mem_primesLE hq) _ _ _ _

/-- Ten actual argument copies followed by the complete native heavy/packed-node program.
The existing exact semantic output and the full allocation frame survive register renaming. -/
theorem callNode_exec {w : ℕ} (x : Data 128) (values : Fin 3 → ℕ → ℤ)
    (hM : 0 < x.regs selected) (hN : 2 * x.regs selected ≤ x.regs groups)
    (hwidth : GenericRAM.Signed.Fits w
      ((NodePacking.layout ((nodeState x).comap kernel)).budget : ℤ))
    (hsrc : ∀ j, x.regs (arraySource j) + x.regs (arrayLength j) ≤ x.regs heap)
    (hbdd : ∀ j i, i < x.regs (arrayLength j) → (values j i).natAbs ≤ x.regs magnitude)
    (hinput : ∀ j i, i < x.regs (arrayLength j) →
      x.mem (x.regs (arraySource j) + i) = Signed.encode (values j i))
    (hinj : ∀ j, Set.InjOn (values j)
      (↑(Finset.range (x.regs (arrayLength j))) : Set ℕ)) :
    let L := NodePacking.layout ((nodeState x).comap kernel)
    ∃ y, ExecWithin (w + 2) (.seq prepareNode (NodePacking.program.rename kernel)) x y
        (10 + 66 * L.total + 15 * L.M + 12 * L.N + 228) ∧
      NodePacking.Output L values x.mem y.mem ∧
      ∀ i, 64 ≤ i.val → y.regs i = x.regs i := by
  let a := nodeState x
  let z := a.comap kernel
  let L := NodePacking.layout z
  have hn (j : Fin 3) : L.n j = x.regs (arrayLength j) := by fin_cases j <;> rfl
  have hs (j : Fin 3) : z.regs (NodePacking.source j) = x.regs (arraySource j) := by
    fin_cases j <;> rfl
  have hinj' (j : Fin 3) : Set.InjOn (values j) (↑(Finset.range (L.n j)) : Set ℕ) := by
    simpa only [hn] using hinj j
  obtain ⟨b, hb, ⟨hmem, _⟩, hframe⟩ := ExecWithin.rename_post kernel_injective
    (NodePacking.exec z values hM hN hwidth
    (by intro j; rw [hs j]; change x.regs (arraySource j) + L.n j ≤ x.regs heap
        rw [hn j]; exact hsrc j)
    (by intro j i hi; exact hbdd j i ((hn j) ▸ hi))
    (by intro j i hi; change x.mem (z.regs (NodePacking.source j) + i) = _
        rw [hs j]; exact hinput j i ((hn j) ▸ hi)) hinj')
  refine ⟨b, by simpa only [Nat.add_assoc] using (prepareNode_exec (w := w + 2) x).within.seq hb,
    ?_, fun i hi => (hframe i (fun j => (kernel_ne hi j).symm)).trans
      (nodeState_preserves x i hi)⟩
  simp only [Data.comap_mem] at hmem
  rw [hmem]; exact NodePacking.memory_output L values z.mem hM hN hinj'

/-! ### Charged node construction before publication -/

/-- Both complete native kernels and every argument instruction, before output publication.
The final state retains actual heavy/packed readback and can instead enter a solver callback. -/
def construct : Code .standard 128 :=
  .seq (.seq prepareModulus (Modulus.program.rename kernel))
    (.seq (.op (.copy selected (kernel Modulus.output)))
      (.seq prepareNode (NodePacking.program.rename kernel)))

/-- Execute the complete modulus and node builders without publishing a catalogue pointer.
Both intermediate states are reached by charged native instructions. -/
theorem construct_exec {w : ℕ} (x : Data 128) (values : Fin 3 → ℕ → ℤ)
    (hm : 2 ≤ x.regs limit)
    (hmod : GenericRAM.Signed.Fits w ((x.regs limit ^ 2 : ℕ) : ℤ))
    (hbudget : Fits (w + 2) (Modulus.budget ((modulusState x).comap kernel)))
    (hnode : ∀ M, 1 ≤ M → M ≤ x.regs limit ^ 2 →
      GenericRAM.Signed.Fits w ((recordLayout x M).budget : ℤ))
    (hN : 2 * x.regs limit ^ 2 ≤ x.regs groups)
    (hcard : x.regs primeCount = (Nat.primesLE (x.regs limit)).card)
    (hbefore : x.regs bitmap + x.regs limit < x.regs heap)
    (hbitmap : ∀ q ≤ x.regs limit,
      x.mem (x.regs bitmap + q) = if q.Prime then 1 else 0)
    (hvalues : ∀ j i, i < x.regs (arrayLength j) → GenericRAM.Signed.Fits w (values j i))
    (hbdd : ∀ j i, i < x.regs (arrayLength j) → (values j i).natAbs ≤ x.regs magnitude)
    (hsrc : ∀ j, x.regs (arraySource j) + x.regs (arrayLength j) ≤ x.regs heap)
    (hinput : ∀ j i, i < x.regs (arrayLength j) →
      x.mem (x.regs (arraySource j) + i) = Signed.encode (values j i))
    (hinj : ∀ j, Set.InjOn (values j)
      (↑(Finset.range (x.regs (arrayLength j))) : Set ℕ)) :
    ∃ (M : ℕ) (u b : Data 128),
      ExecWithin (w + 2) construct x b
        (Modulus.cost ((modulusState x).comap kernel) +
          66 * (recordLayout x M).total + 15 * M + 12 * x.regs groups + 253) ∧
      (∀ i, 64 ≤ i.val → i ≠ selected → u.regs i = x.regs i) ∧ u.regs selected = M ∧
      (∀ p < x.regs heap, u.mem p = x.mem p) ∧
      NodePacking.Output (recordLayout x M) values u.mem b.mem ∧
      (∀ i, 64 ≤ i.val → b.regs i = u.regs i) ∧
      1 ≤ M ∧ M ≤ x.regs limit ^ 2 ∧
      M = Cslib.Algorithms.ThreeSum.ChanHe.modulus
        (Nat.primesLE (x.regs limit)) (x.regs digits)
        ((Finset.range (x.regs (arrayLength 0))).image (values 0))
        ((Finset.range (x.regs (arrayLength 1))).image (values 1))
        ((Finset.range (x.regs (arrayLength 2))).image (values 2)) := by
  obtain ⟨a, ha, hpa, hprefix, hM, hMpos, hMle⟩ :=
    callModulus_exec x values hm hmod hbudget hcard hbefore hbitmap hvalues hsrc hinput hinj
  let M := a.regs (kernel Modulus.output)
  let u := a.set selected M
  have hcopy : Exec (B := .standard) (w + 2)
      (.op (.copy selected (kernel Modulus.output))) a u 1 := Exec.copy
  have hu (i : Fin 128) (hi : 64 ≤ i.val) (hne : i ≠ selected) :
      u.regs i = x.regs i := by
    simp only [u, Data.set_regs, Function.update_of_ne hne, hpa i hi]
  have hus : u.regs selected = M := rfl
  have huSource (j : Fin 3) : u.regs (arraySource j) = x.regs (arraySource j) := by
    fin_cases j <;> exact hu _ (by decide) (by decide)
  have huLength (j : Fin 3) : u.regs (arrayLength j) = x.regs (arrayLength j) := by
    fin_cases j <;> exact hu _ (by decide) (by decide)
  have huHeap : u.regs heap = x.regs heap := hu _ (by decide) (by decide)
  have huGroups : u.regs groups = x.regs groups := hu _ (by decide) (by decide)
  have huMagnitude : u.regs magnitude = x.regs magnitude := hu _ (by decide) (by decide)
  have hL : NodePacking.layout ((nodeState u).comap kernel) = recordLayout x M :=
    (nodeState_layout u).trans (hus ▸ recordLayout_congr x u M hu)
  have hwidth : GenericRAM.Signed.Fits w
      ((NodePacking.layout ((nodeState u).comap kernel)).budget : ℤ) :=
    hL ▸ hnode M hMpos hMle
  obtain ⟨b, hb, hout, hpb⟩ := callNode_exec u values (by omega)
    (by rw [hus, huGroups]; omega) hwidth
    (fun j => by simpa only [huSource j, huLength j, huHeap] using hsrc j)
    (fun j i hi => huMagnitude ▸ hbdd j i (huLength j ▸ hi))
    (fun j i hi => by
      have hi' : i < x.regs (arrayLength j) := huLength j ▸ hi
      have hs := hsrc j
      exact huSource j ▸ (hprefix _ (by omega)).trans (hinput j i hi'))
    (fun j => huLength j ▸ hinj j)
  rw [hL] at hb hout
  refine ⟨M, u, b, ?_, hu, hus, hprefix, hout, hpb, hMpos, hMle, hM⟩
  exact (ha.seq (hcopy.within.seq hb)).mono (by dsimp only [recordLayout]; omega)

/-! ### Local delivery without catalogue publication -/

/-- Read actual node metadata and advance the frontier without publishing a table entry. -/
def deliverLocal : Code .standard 128 :=
  let n₀ := slot 2
  let n₁ := slot 4
  let n₂ := slot 6
  let h₀ := heavyBase 0
  let h₁ := heavyBase 1
  let h₂ := heavyBase 2
  let c₀ := heavyLength 0
  let c₁ := heavyLength 1
  let c₂ := heavyLength 2
  ram[ packed ← #3; packed ← heap + packed; packed ← packed + n₀;
    packed ← packed + n₁; packed ← packed + n₂;
    c₀ ← *heap; h₀ ← heap + one;
    temporary ← h₀ + n₀; c₁ ← *temporary; h₁ ← temporary + one;
    temporary ← h₁ + n₁; c₂ ← *temporary; h₂ ← temporary + one;
    endpoint ← groups + groups; endpoint ← endpoint + endpoint;
    endpoint ← packed + endpoint; endpoint ← endpoint + n₀; endpoint ← endpoint + n₁;
    endpoint ← endpoint + n₂; endpoint ← endpoint + selected; heap ← endpoint ]

/-- Both complete native kernels followed by local metadata delivery, with no table store. -/
def localVisit : Code .standard 128 := .seq construct deliverLocal

/-- Exact state after the 21 local-delivery instructions. -/
def localDeliveryState (x : Data 128) : Data 128 :=
  let b := x.regs heap
  let n₀ := x.regs (slot 2)
  let n₁ := x.regs (slot 4)
  let n₂ := x.regs (slot 6)
  let N := x.regs groups
  let M := x.regs selected
  let p := b + 3 + n₀ + n₁ + n₂
  let d₁ := b + 1 + n₀
  let d₂ := d₁ + 1 + n₁
  let a := ((((x.set packed 3).set packed (b + 3)).set packed (b + 3 + n₀)).set
    packed (b + 3 + n₀ + n₁)).set packed p
  let a := a.set (heavyLength 0) (x.mem b)
  let a := (((a.set (heavyBase 0) (b + 1)).set temporary d₁).set
    (heavyLength 1) (x.mem d₁)).set (heavyBase 1) (d₁ + 1)
  let a := (((a.set temporary d₂).set (heavyLength 2) (x.mem d₂)).set
    (heavyBase 2) (d₂ + 1)).set endpoint (N + N)
  let a := ((((((a.set endpoint (N + N + (N + N))).set endpoint (p + 4 * N)).set
    endpoint (p + 4 * N + n₀)).set endpoint (p + 4 * N + n₀ + n₁)).set
    endpoint (p + 4 * N + n₀ + n₁ + n₂)).set endpoint (p + 4 * N + n₀ + n₁ + n₂ + M)).set
    heap (p + 4 * N + n₀ + n₁ + n₂ + M)
  a

/-- Local delivery performs no memory store. -/
theorem localDeliveryState_mem (x : Data 128) : (localDeliveryState x).mem = x.mem := rfl

/-- The delivered pointer is the existing node layout's packed base. -/
theorem localDeliveryState_packed (x : Data 128) : (localDeliveryState x).regs packed =
    (NodePacking.layout ((nodeState x).comap kernel)).packed := by
  change x.regs heap + 3 + x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6) =
    x.regs heap + 3 + (x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6))
  omega

/-- All allocated node output, residues and histogram lie below the new fresh heap. -/
theorem localDeliveryState_heap (x : Data 128) : (localDeliveryState x).regs heap =
    (NodePacking.layout ((nodeState x).comap kernel)).endpoint := by
  change x.regs heap + 3 + x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6) +
      4 * x.regs groups + x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6) + x.regs selected =
    x.regs heap + 3 + (x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6)) +
      4 * x.regs groups + (x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6)) + x.regs selected
  omega

/-- The unused catalogue output counter is preserved. -/
theorem localDeliveryState_count (x : Data 128) :
    (localDeliveryState x).regs outputCount = x.regs outputCount := rfl

/-- Each delivered count was read from its actual count-prefixed heavy array. -/
theorem localDeliveryState_heavy_length (x : Data 128) (j : Fin 3) :
    (localDeliveryState x).regs (heavyLength j) =
      x.mem ((NodePacking.layout ((nodeState x).comap kernel)).descriptor j) := by
  match j with
  | 0 | 1 => rfl
  | 2 =>
    change x.mem (x.regs heap + 1 + x.regs (slot 2) + 1 + x.regs (slot 4)) =
      x.mem (x.regs heap + 2 + (x.regs (slot 2) + x.regs (slot 4)))
    congr 1
    omega

/-- Each delivered data pointer is the existing heavy-array base. -/
theorem localDeliveryState_heavy_base (x : Data 128) (j : Fin 3) :
    (localDeliveryState x).regs (heavyBase j) =
      (NodePacking.layout ((nodeState x).comap kernel)).heavy j := by
  match j with
  | 0 | 1 => rfl
  | 2 =>
    change x.regs heap + 1 + x.regs (slot 2) + 1 + x.regs (slot 4) + 1 =
      x.regs heap + 2 + (x.regs (slot 2) + x.regs (slot 4)) + 1
    omega

/-- The explicit delivered state retains every non-output controller and stack register. -/
theorem localDeliveryState_preserves (x : Data 128) (i : Fin 128)
    (hh : i ≠ heap) (ht : i ≠ temporary)
    (hi : i.val < 88 ∨ 96 ≤ i.val) : (localDeliveryState x).regs i = x.regs i := by
  update_simp [localDeliveryState, packed, endpoint, heavyLength, heavyBase]

/-- Every arithmetic result fits below the actual allocation endpoint. -/
theorem deliverLocal_exec {w : ℕ} (x : Data 128)
    (hone : x.regs one = 1)
    (hfit : Fits w (x.regs heap + 3 + 2 *
      (x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6)) +
      4 * x.regs groups + x.regs selected)) :
    Exec w deliverLocal x (localDeliveryState x) 21 := by
  unfold deliverLocal localDeliveryState
  wram_exec [hone]
  simp only [show x.regs groups + x.regs groups + (x.regs groups + x.regs groups) =
    4 * x.regs groups by omega]

/-! ### Charged output delivery for catalogue publication -/

/-- All arithmetic results of the native delivery block, including its sole memory store. -/
def deliveryState (x : Data 128) : Data 128 :=
  let b := x.regs heap
  let n₀ := x.regs (slot 2)
  let n₁ := x.regs (slot 4)
  let n₂ := x.regs (slot 6)
  let N := x.regs groups
  let M := x.regs selected
  let p := b + 3 + n₀ + n₁ + n₂
  let o := x.regs outputs + x.regs outputCount
  let d₁ := b + 1 + n₀
  let d₂ := d₁ + 1 + n₁
  let a := ((((x.set packed 3).set packed (b + 3)).set packed (b + 3 + n₀)).set
    packed (b + 3 + n₀ + n₁)).set packed p
  let a := (((a.set temporary o).write o p).set outputCount (x.regs outputCount + 1)).set
    (heavyLength 0) (x.mem b)
  let a := (((a.set (heavyBase 0) (b + 1)).set temporary d₁).set
    (heavyLength 1) (x.mem d₁)).set (heavyBase 1) (d₁ + 1)
  let a := (((a.set temporary d₂).set (heavyLength 2) (x.mem d₂)).set
    (heavyBase 2) (d₂ + 1)).set endpoint (N + N)
  let a := ((((((a.set endpoint (N + N + (N + N))).set endpoint (p + 4 * N)).set
    endpoint (p + 4 * N + n₀)).set endpoint (p + 4 * N + n₀ + n₁)).set
    endpoint (p + 4 * N + n₀ + n₁ + n₂)).set endpoint (p + 4 * N + n₀ + n₁ + n₂ + M)).set
    heap (p + 4 * N + n₀ + n₁ + n₂ + M)
  a

/-- Delivery writes exactly one output-pointer cell; all other memory retains the node output. -/
theorem deliveryState_mem (x : Data 128) : (deliveryState x).mem =
    Function.update x.mem (x.regs outputs + x.regs outputCount)
      (x.regs heap + 3 + x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6)) := rfl

/-- Publication differs from local delivery only in the output counter and the table store. -/
private theorem deliveryState_regs_eq_local (x : Data 128) (i : Fin 128) (hc : i ≠ outputCount) :
    (deliveryState x).regs i = (localDeliveryState x).regs i := by
  simp only [deliveryState, localDeliveryState, Data.set_regs, Data.write_regs,
    Function.update_apply, hc, ↓reduceIte]
  by_cases ht : i = temporary <;> simp only [ht, ↓reduceIte]

/-- The appended pointer is the existing node layout's packed base. -/
theorem deliveryState_packed (x : Data 128) : (deliveryState x).regs packed =
    (NodePacking.layout ((nodeState x).comap kernel)).packed :=
  (deliveryState_regs_eq_local x _ (by decide)).trans (localDeliveryState_packed x)

/-- All allocated node output, residues and histogram lie below the new fresh heap. -/
theorem deliveryState_heap (x : Data 128) : (deliveryState x).regs heap =
    (NodePacking.layout ((nodeState x).comap kernel)).endpoint :=
  (deliveryState_regs_eq_local x _ (by decide)).trans (localDeliveryState_heap x)

/-- Exactly one node is appended to the output table. -/
theorem deliveryState_count (x : Data 128) :
    (deliveryState x).regs outputCount = x.regs outputCount + 1 := rfl

/-- Each delivered count was read from its actual count-prefixed heavy array. -/
theorem deliveryState_heavy_length (x : Data 128) (j : Fin 3) :
    (deliveryState x).regs (heavyLength j) =
      x.mem ((NodePacking.layout ((nodeState x).comap kernel)).descriptor j) :=
  (deliveryState_regs_eq_local x _ (by fin_cases j <;> decide)).trans
    (localDeliveryState_heavy_length x j)

/-- Each delivered data pointer is the existing heavy-array base. -/
theorem deliveryState_heavy_base (x : Data 128) (j : Fin 3) :
    (deliveryState x).regs (heavyBase j) =
      (NodePacking.layout ((nodeState x).comap kernel)).heavy j :=
  (deliveryState_regs_eq_local x _ (by fin_cases j <;> decide)).trans
    (localDeliveryState_heavy_base x j)

/-- Output delivery preserves the node builder's exact heavy/packed readback and allocation
frame. The sole external output-pointer store is recorded explicitly in the before-memory. -/
theorem delivery_output (x : Data 128) (values : Fin 3 → ℕ → ℤ) (before : ℕ → ℕ)
    (h : NodePacking.Output (NodePacking.layout ((nodeState x).comap kernel)) values
      before x.mem)
    (htable : x.regs outputs + x.regs outputCount < x.regs heap) :
    let L := NodePacking.layout ((nodeState x).comap kernel)
    NodePacking.Output L values
      (Function.update before (x.regs outputs + x.regs outputCount) L.packed)
      (deliveryState x).mem := by
  intro L
  set o := x.regs outputs + x.regs outputCount
  have hm : (deliveryState x).mem = Function.update x.mem o L.packed := by
    rw [← deliveryState_packed]
    exact deliveryState_mem x
  have ho : o < L.base := htable
  have hkeep (a : ℕ) (ha : L.base ≤ a) : (deliveryState x).mem a = x.mem a := by
    rw [hm, Function.update_of_ne (by omega)]
  refine ⟨fun j => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨zs, hnd, hs, hc, hd⟩ := h.heavy j
    have hb := L.base_le_descriptor j
    exact ⟨zs, hnd, hs, (hkeep _ hb).trans hc, fun k hk =>
      (hkeep _ (by dsimp only [NodePacking.Layout.heavy]; omega)).trans (hd k hk)⟩
  · exact (hkeep _ (by dsimp only [NodePacking.Layout.packed]; omega)).trans (h.packed a ha)
  · rw [hm]
    by_cases he : a = o
    · subst he
      simp
    · simpa only [Function.update_of_ne he] using h.frame a ha

/-- The delivered register is the existing heavy-set cardinality, not a capacity or pair count. -/
theorem delivery_heavy_card (x : Data 128) (values : Fin 3 → ℕ → ℤ) (before : ℕ → ℕ)
    (h : NodePacking.Output (NodePacking.layout ((nodeState x).comap kernel)) values
      before x.mem) (j : Fin 3) :
    (deliveryState x).regs (heavyLength j) =
      (Cslib.Algorithms.ThreeSum.ChanHe.heavy
        ((Finset.range ((NodePacking.layout ((nodeState x).comap kernel)).n j)).image (values j))
        (NodePacking.layout ((nodeState x).comap kernel)).M).card :=
  deliveryState_heavy_length x j ▸ h.heavy_card j

/-- All non-output controller parameters and the entire stack workspace survive delivery. -/
theorem deliver_preserves : ∀ i : Fin 128, i ≠ heap → i ≠ outputCount → i ≠ temporary →
    (i.val < 88 ∨ 96 ≤ i.val) → deliver.Preserves i := by decide +kernel

/-- The explicit delivered state retains every non-output controller and stack register. -/
theorem deliveryState_preserves (x : Data 128) (i : Fin 128)
    (hh : i ≠ heap) (hc : i ≠ outputCount) (ht : i ≠ temporary)
    (hi : i.val < 88 ∨ 96 ≤ i.val) : (deliveryState x).regs i = x.regs i :=
  (deliveryState_regs_eq_local x i hc).trans (localDeliveryState_preserves x i hh ht hi)

/-- Every intermediate address and the output-count increment fit once the final endpoint fits.
The output table precedes the fresh allocation, so its store cannot change a heavy-count load. -/
theorem deliver_exec {w : ℕ} (x : Data 128)
    (hone : x.regs one = 1)
    (htable : x.regs outputs + x.regs outputCount < x.regs heap)
    (hfit : Fits w (x.regs heap + 3 + 2 *
      (x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6)) +
      4 * x.regs groups + x.regs selected)) :
    Exec w deliver x (deliveryState x) 24 := by
  unfold deliver deliveryState
  wram_exec [hone]
  simp only [show x.regs groups + x.regs groups + (x.regs groups + x.regs groups) =
    4 * x.regs groups by omega]

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

end

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

open Cslib.WordRAM

/-! ### Complete charged native live-node visit -/

/-- The full native live-node visit, including all setup and output delivery. The returned
intermediate states are reached by actual instructions, not supplied node or preprocessing oracles.
The node's signed envelope derives the delivery address/counter fits. -/
theorem visit_exec {w : ℕ} (x : Data 128) (values : Fin 3 → ℕ → ℤ)
    (hm : 2 ≤ x.regs limit)
    (hmod : GenericRAM.Signed.Fits w ((x.regs limit ^ 2 : ℕ) : ℤ))
    (hbudget : Fits (w + 2) (Modulus.budget ((modulusState x).comap kernel)))
    (hnode : ∀ M, 1 ≤ M → M ≤ x.regs limit ^ 2 →
      GenericRAM.Signed.Fits w ((recordLayout x M).budget : ℤ))
    (hN : 2 * x.regs limit ^ 2 ≤ x.regs groups)
    (hcard : x.regs primeCount = (Nat.primesLE (x.regs limit)).card)
    (hbefore : x.regs bitmap + x.regs limit < x.regs heap)
    (hbitmap : ∀ q ≤ x.regs limit,
      x.mem (x.regs bitmap + q) = if q.Prime then 1 else 0)
    (hvalues : ∀ j i, i < x.regs (arrayLength j) → GenericRAM.Signed.Fits w (values j i))
    (hbdd : ∀ j i, i < x.regs (arrayLength j) → (values j i).natAbs ≤ x.regs magnitude)
    (hsrc : ∀ j, x.regs (arraySource j) + x.regs (arrayLength j) ≤ x.regs heap)
    (hinput : ∀ j i, i < x.regs (arrayLength j) →
      x.mem (x.regs (arraySource j) + i) = Signed.encode (values j i))
    (hinj : ∀ j, Set.InjOn (values j)
      (↑(Finset.range (x.regs (arrayLength j))) : Set ℕ))
    (hone : x.regs one = 1)
    (htable : x.regs outputs + x.regs outputCount < x.regs heap) :
    ∃ (M : ℕ) (u b : Data 128),
      ExecWithin (w + 2) visit x (deliveryState b)
        (Modulus.cost ((modulusState x).comap kernel) +
          66 * (recordLayout x M).total + 15 * M + 12 * x.regs groups + 277) ∧
      (∀ i, 64 ≤ i.val → i ≠ selected → u.regs i = x.regs i) ∧ u.regs selected = M ∧
      (∀ p < x.regs heap, u.mem p = x.mem p) ∧
      NodePacking.Output (recordLayout x M) values u.mem b.mem ∧
      (∀ i, 64 ≤ i.val → b.regs i = u.regs i) ∧
      1 ≤ M ∧ M ≤ x.regs limit ^ 2 ∧
      M = Cslib.Algorithms.ThreeSum.ChanHe.modulus
        (Nat.primesLE (x.regs limit)) (x.regs digits)
        ((Finset.range (x.regs (arrayLength 0))).image (values 0))
        ((Finset.range (x.regs (arrayLength 1))).image (values 1))
        ((Finset.range (x.regs (arrayLength 2))).image (values 2)) := by
  obtain ⟨M, u, b, he, hu, hus, hprefix, hout, hpb, hMpos, hMle, hM⟩ :=
    construct_exec x values hm hmod hbudget hnode hN hcard hbefore hbitmap
      hvalues hbdd hsrc hinput hinj
  have hbp (i : Fin 128) (hi : 64 ≤ i.val) (hne : i ≠ selected) :
      b.regs i = x.regs i := by regs_frame
  have hbTable : b.regs outputs + b.regs outputCount < b.regs heap := by
    simpa only [hbp outputs (by decide) (by decide), hbp outputCount (by decide) (by decide),
      hbp heap (by decide) (by decide)] using htable
  have hEnd : Fits (w + 2) (b.regs heap + 3 + 2 *
      (b.regs (slot 2) + b.regs (slot 4) + b.regs (slot 6)) +
      4 * b.regs groups + b.regs selected) := by
    rw [← recordLayout_endpoint, hpb selected (by decide), hus, recordLayout_congr x b M hbp]
    exact (Signed.unsigned_fits_of_signed (hnode M hMpos hMle)).of_le (recordLayout x M).bounds.1
  have hd := deliver_exec b (by regs_frame) hbTable hEnd
  refine ⟨M, u, b, ?_, hu, hus, hprefix, hout, hpb, hMpos, hMle, hM⟩
  obtain ⟨_, _, _, hm, hn, htotal⟩ := ExecWithin.seq_iff.mp he
  obtain ⟨_, _, _, hpM, hkM, hmodulus⟩ := ExecWithin.seq_iff.mp hm
  obtain ⟨_, _, _, hcopy, hn, hrest⟩ := ExecWithin.seq_iff.mp hn
  obtain ⟨_, _, _, hpN, hkN, hnodeTime⟩ := ExecWithin.seq_iff.mp hn
  exact (hpM.seq (hkM.seq (hcopy.seq (hpN.seq (hkN.seq hd.within))))).mono (by omega)

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

end
