/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Pruned.Node
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Recursive pruned-query controller, root evaluation and callable kernel

This module proves the inter-child progress invariant across all four dispatch phases, completes
the all-depth recursive controller induction, verifies root initialization and full evaluation
with ordered reporting, and exports the callable native pruned-query kernel.

## Main definitions

* `PrunedQuery.NodeProgress`: the actual dispatch cursor, frame, directory and partial values.

## Main results

* `PrunedQuery.exec_ready_enter`: native entry establishes the zero-term invariant.
* `PrunedQuery.exec_progress_child`: an actual nonempty scan and push enters the next child.
* `PrunedQuery.exec_progress_empty`: skipping a computed empty child advances the term index.
* `PrunedQuery.exec_progress_finish`: the exhausted-term branch returns the existing result.
* `PrunedQuery.exec_progress_return`: indexed signed accumulation advances the partial sums.
* `PrunedQuery.exec_ready`: all-depth execution of the fixed pruned-query controller.
* `PrunedQuery.exec_rootFinish`: write the computed root count and enter its first phase.
* `PrunedQuery.exec_evaluate`: root deduplication, all-depth traversal and ordered reporting.
* `PrunedQuery.exec_kernel`: compute powers/layout, deduplicate supplied queries, execute the
  complete pruned traversal and report answers using ordinary caller pointers and a fresh epoch.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PrunedQuery

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ### Stored partial sums between native child calls -/

/-- Progress after `k` of the ten actual child dispatches. The initial state is kept only to
express the concrete spatial frame and preservation of its occupied request list. -/
structure NodeProgress (L f a0 b0 n d p E : ℕ) (S : Finset (OutStr (n + 1)))
    (a b : Leaf (n + 1) → ℤ) (x : Data registers) (k : ℕ) (y : Data registers) : Prop where
  /-- The constants and workspace pointers are unchanged. -/
  regs : KernelRegs L f a0 b0 y
  /-- The cursor is at this internal node. -/
  level_eq : y.regs level = d
  /-- The next controller step dispatches the stored term. -/
  mode_eq : y.regs mode = 1
  /-- A dispatching node is active. -/
  active_eq : y.regs active = 1
  /-- The first three frame words survive all child returns. -/
  frame : (Block.mk (f + 4 * d) 4).Realizes y.mem ![S.card, p, 10 ^ d, k]
  /-- The parent's requests remain in the actual original row. -/
  requests : ∀ i < S.card,
    y.mem (f + 4 * (L + 1) + d * 10 ^ L + i) =
      x.mem (f + 4 * (L + 1) + d * 10 ^ L + i)
  /-- Every requested accumulator holds the completed prefix of terms. -/
  values : ∀ q ∈ S,
    y.mem (f + 4 * (L + 1) + (L + 1) * 10 ^ L + d * 10 ^ L + (queryIndex q).val) =
      encode (partialValue a b S q k)
  /-- Native scans only increase the generation. -/
  epoch_le : E ≤ y.regs epoch
  /-- Each completed term pays for its scan and its possible descendant calls. -/
  epoch_upper : y.regs epoch ≤ E + k * (1 + epochAllowance n)
  /-- All directory cells admit a further fresh generation. -/
  timestamps : ∀ q < 10 ^ L,
    y.mem (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L + q) ≤ y.regs epoch
  /-- Only the explicit descendant workspace may have changed. -/
  footprint : Modifies (nodeWrites L f d) x.mem y.mem

/-- The native scan's quotient image is the existing mathematical child set, even though
the shared timestamp directory no longer marks the parent's membership. -/
theorem NodeProgress.scan_eq {L f a0 b0 n d p E k : ℕ} {S : Finset (OutStr (n + 1))}
    {a b : Leaf (n + 1) → ℤ} {x y : Data registers}
    (hx : NodeReady L f a0 b0 (n + 1) d p E S x)
    (hy : NodeProgress L f a0 b0 n d p E S a b x k y) (t : Fin 10) :
    scanSet true t.val (fun i => y.mem (f + 4 * (L + 1) + d * 10 ^ L + i)) S.card =
      (childSet S (DigitCodes.termDigits t)).image (fun q => (queryIndex q).val) := by
  rw [scanSet_child, Finset.image_congr fun i hi => hy.requests i (Finset.mem_range.mp hi),
    hx.image_read, childCodes_eq_image]

/-- Before a dispatch, the original scalar budget covers the fresh scan and every possible
descendant generation for that term. -/
theorem NodeProgress.epoch_child_le {L f a0 b0 n d p E k : ℕ}
    {S : Finset (OutStr (n + 1))} {a b : Leaf (n + 1) → ℤ} {x y : Data registers}
    (hy : NodeProgress L f a0 b0 n d p E S a b x k y) (hk : k < 10) :
    y.regs epoch + 1 + epochAllowance n ≤ E + epochAllowance (n + 1) := by
  have hp := mul_epochAllowance_le (n := n) (by omega : k + 1 ≤ 10)
  nlinarith only [hy.epoch_upper, hp]

/-- Entry performs the actual frame loads, clear loop and term store. The same returned state
has zero partial sums and the original request list, including when that list is empty. -/
theorem exec_ready_enter {w L f a0 b0 n d p E : ℕ} (S : Finset (OutStr (n + 1)))
    (a b : Leaf (n + 1) → ℤ) (x : Data registers)
    (hx : NodeReady L f a0 b0 (n + 1) d p E S x)
    (hfit : Fits w (nodeBudget L f a0 b0 E (n + 1))) :
    ∃ y, ExecWithin w step x y (7 * S.card + 28) ∧
      NodeProgress L f a0 b0 n d p E S a b x 0 y := by
  have hd : d < L := by have := hx.depth_add; omega
  have hpow : (10 : ℕ) ^ (n + 1) ≤ 10 ^ L :=
    Nat.pow_le_pow_right (by decide) (by have := hx.depth_add; omega)
  let input := fun i => x.mem (f + 4 * (L + 1) + d * 10 ^ L + i)
  have hcodes : ∀ i < S.card, input i < 10 ^ L :=
    fun i hi => (hx.read_lt hi).trans_le hpow
  obtain ⟨y, hy, hregs, hlevel, hmode, hE, hactive, hmem, hread, hframe⟩ :=
    exec_node_enter (N := S.card) x hx.regs hx.level_eq hd hx.mode_eq (hx.frame 0) hx.card_le
      input (fun _ _ => rfl) hcodes (hfit.of_le (by unfold nodeBudget; omega))
  have hrow (j : ℕ) (hj : j < 4) :
      ¬(Block.mk (f + 4 * (L + 1) + (L + 1) * 10 ^ L + d * 10 ^ L)
        (10 ^ L)).Owns (f + 4 * d + j) := by dsimp only [Block.Owns]; omega
  have hstamp (q : ℕ) :
      ¬(Block.mk (f + 4 * (L + 1) + (L + 1) * 10 ^ L + d * 10 ^ L)
        (10 ^ L)).Owns (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L + q) := by
    dsimp only [Block.Owns]
    have hm := Nat.mul_le_mul_right (10 ^ L) (by omega : d + 1 ≤ L + 1)
    rintro ⟨_, hlt⟩; nlinarith only [hm, hlt]
  refine ⟨y, hy, ⟨hregs, hlevel, hmode, hactive.trans hx.active_eq, ?_, hread, ?_,
    by rw [hE, hx.epoch_eq], by simp only [Nat.zero_mul, Nat.add_zero, hE, hx.epoch_eq, le_refl],
    ?_, hframe⟩⟩
  · intro (j : Fin 4)
    change y.mem (f + 4 * d + j.val) = ![S.card, p, 10 ^ d, 0] j
    rw [hmem]
    by_cases hj3 : j.val = 3
    · obtain rfl : j = 3 := Fin.ext hj3
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by omega), zeroQueryPrefix_outside hcodes (hrow j.val j.isLt)]
      fin_cases j <;> first
        | exact hx.frame 0 | exact hx.frame 1 | exact hx.frame 2 | exact absurd rfl hj3
  · intro q hq
    obtain ⟨i, hi, hqi⟩ := hx.exists_read hq
    have hval : f + 4 * (L + 1) + (L + 1) * 10 ^ L + d * 10 ^ L +
        (queryIndex q).val ≠ f + 4 * d + 3 := by omega
    rw [hmem, Function.update_of_ne hval, partialValue_zero, show encode 0 = 0 from rfl, ← hqi]
    exact zeroQueryPrefix_at hi
  · intro q hq
    rw [hmem, Function.update_of_ne (by omega), zeroQueryPrefix_outside hcodes (hstamp q),
      hE, hx.epoch_eq]
    exact hx.requests.stamp_le q hq

/-! ### Child entry established by the native dispatch -/

/-- A pushed child's strided input cells are the existing `sliceAt`, rather than a supplied
child array. Both preceding native phases preserve the original source block below `f`. -/
theorem NodeProgress.child_source {L f a0 b0 n d p E base : ℕ}
    {S : Finset (OutStr (n + 1))} {a b c : Leaf (n + 1) → ℤ}
    {x y u : Data registers} (hx : NodeReady L f a0 b0 (n + 1) d p E S x) (k : Fin 10)
    (hy : NodeProgress L f a0 b0 n d p E S a b x k.val y)
    (hpush : Modifies (childWrites L f d) y.mem u.mem) (hbase : base + 10 ^ L ≤ f)
    (hc : ∀ v, x.mem (base + p + 10 ^ d * (Encoding.leafIndex v).val) =
      Signed.encode (c v)) (v : Leaf n) :
    u.mem (base + (p + k.val * 10 ^ d) + 10 ^ (d + 1) * (Encoding.leafIndex v).val) =
      Signed.encode (sliceAt c (DigitCodes.termDigits k) v) := by
  have hd : d < L := by
    have := hx.depth_add
    omega
  let t := DigitCodes.termDigits k
  have hnot := notMem_nodeWrites_before (L := L) (d := d) (hx.source_before hbase (Fin.cons t v))
  have haddr : base + (p + k.val * 10 ^ d) + 10 ^ (d + 1) * (Encoding.leafIndex v).val =
      base + p + 10 ^ d * (Encoding.leafIndex (Fin.cons t v)).val := by
    rw [leafIndex_cons, DigitCodes.termDigits.symm_apply_apply k, pow_succ]
    ring
  rw [haddr, hpush _ (fun h => hnot (childWrites_subset_nodeWrites hd h)), hy.footprint _ hnot]
  exact hc (Fin.cons t v)

/-- The computed child state satisfies the concrete node-entry assertion and has a budget
derived from the original parent parameters. No child execution is assumed here. -/
theorem exec_progress_child {w L f a0 b0 n d p E : ℕ}
    (S : Finset (OutStr (n + 1))) (a b : Leaf (n + 1) → ℤ) (x y : Data registers)
    (hx : NodeReady L f a0 b0 (n + 1) d p E S x) (k : Fin 10)
    (hy : NodeProgress L f a0 b0 n d p E S a b x k.val y)
    (hne : (childSet S (DigitCodes.termDigits k)).Nonempty)
    (hfit : Fits w (nodeBudget L f a0 b0 E (n + 1))) :
    ∃ z, ExecWithin w step y z (20 * S.card + 42) ∧
      NodeReady L f a0 b0 n (d + 1) (p + k.val * 10 ^ d) (y.regs epoch + 1)
        (childSet S (DigitCodes.termDigits k)) z ∧
      Modifies (childWrites L f d) y.mem z.mem ∧
      Fits w (nodeBudget L f a0 b0 (y.regs epoch + 1) n) := by
  have hd : d < L := by
    have := hx.depth_add
    omega
  have hnL : n + 1 ≤ L := by
    have := hx.depth_add
    omega
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ (10 : ℕ)) hnL
  let input := fun i => y.mem (f + 4 * (L + 1) + d * 10 ^ L + i)
  have hscan := hy.scan_eq hx k
  have hE := hy.epoch_child_le k.isLt
  obtain ⟨z, hz, hregs, hlevel, hmode, hactive, hepoch, hrequests, hcount, hpref,
      hstride, hterm, hframe⟩ := exec_node_child (N := S.card) (p := p) (k := k.val) y
    hy.regs hy.level_eq hd hy.mode_eq (hy.frame 0) hx.card_le (hy.frame 1) hx.prefix_lt
    (hy.frame 2) (hy.frame 3) k.isLt input (fun _ _ => rfl)
    (fun i hi => (hy.requests i hi ▸ hx.read_lt hi).trans_le hpow) hy.timestamps
    (hscan ▸ hne.image _) (hfit.of_le (by
      unfold nodeBudget
      omega))
  refine ⟨z, hz, ⟨hregs, ?_, ?_, hlevel, hmode,
    hactive.trans hy.active_eq, hepoch, fun j => ?_,
    by simpa only [input, hscan] using hrequests⟩,
    hframe, hfit.of_le (nodeBudget_child_le hE)⟩
  · have := hx.depth_add
    omega
  · rw [pow_succ]
    nlinarith only [hx.prefix_lt, k.isLt]
  change z.mem (f + 4 * (d + 1) + j.val) =
    ![(childSet S (DigitCodes.termDigits k)).card, p + k.val * 10 ^ d, 10 ^ (d + 1), 0] j
  fin_cases j
  · change z.mem (f + 4 * (d + 1)) = (childSet S (DigitCodes.termDigits k)).card
    simpa only [input, hscan, card_image_queryIndex] using hcount
  · exact hpref
  · exact hstride
  · exact hterm

/-! ### Skipping a computed empty child -/

private theorem notMem_emptyChildWrites_values {L f d q : ℕ} (hd : d < L)
    (hq : q < 10 ^ L) :
    f + 4 * (L + 1) + (L + 1) * 10 ^ L + d * 10 ^ L + q ∉ emptyChildWrites L f d := by
  simp only [emptyChildWrites, Finset.mem_union, Block.mem_footprint, Block.Owns]
  have hbound : d * 10 ^ L + q < (L + 1) * 10 ^ L :=
    (by nlinarith only [hq] : d * 10 ^ L + q < (d + 1) * 10 ^ L).trans_le
      (Nat.mul_le_mul_right (10 ^ L) (by omega))
  have hsep : (d + 1) * 10 ^ L + 10 ^ L ≤ (L + 1) * 10 ^ L := by
    nlinarith only [Nat.mul_le_mul_right (10 ^ L) (by omega : d + 2 ≤ L + 1)]
  rw [mul_assoc 2]
  omega

/-- The proof selects the empty mathematical case, and the actual native scan proves that
the machine takes its zero-count branch. Every directory update and loop test is charged. -/
theorem exec_progress_empty {w L f a0 b0 n d p E : ℕ}
    (S : Finset (OutStr (n + 1))) (a b : Leaf (n + 1) → ℤ) (x y : Data registers)
    (hx : NodeReady L f a0 b0 (n + 1) d p E S x) (k : Fin 10)
    (hy : NodeProgress L f a0 b0 n d p E S a b x k.val y)
    (hempty : childSet S (DigitCodes.termDigits k) = ∅)
    (hfit : Fits w (nodeBudget L f a0 b0 E (n + 1))) :
    ∃ z, ExecWithin w step y z (20 * S.card + 33) ∧
      NodeProgress L f a0 b0 n d p E S a b x (k.val + 1) z := by
  have hd : d < L := by have := hx.depth_add; omega
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ (10 : ℕ))
    (by have := hx.depth_add; omega : n + 1 ≤ L)
  let input := fun i => y.mem (f + 4 * (L + 1) + d * 10 ^ L + i)
  have hcodes (i : ℕ) (hi : i < S.card) : input i < 10 ^ L :=
    (hy.requests i hi ▸ hx.read_lt hi).trans_le hpow
  have hscan : scanSet true k.val input S.card = ∅ := by
    rw [hy.scan_eq hx k, hempty, Finset.image_empty]
  have hE := hy.epoch_child_le k.isLt
  obtain ⟨z, hz, hregs, hlevel, hmode, hactive, hepoch, htable, hfirst, hterm, hframe⟩ :=
    exec_node_emptyChild (N := S.card) (k := k.val) y hy.regs hy.level_eq hd hy.mode_eq
      (hy.frame 0) hx.card_le (hy.frame 3) k.isLt input (fun _ _ => rfl) hcodes
      hy.timestamps hscan (hfit.of_le (by unfold nodeBudget; omega))
  have hmod : Modifies (nodeWrites L f d) y.mem z.mem :=
    fun c hc => hframe c (fun h => hc (emptyChildWrites_subset_nodeWrites hd h))
  refine ⟨z, hz, ⟨hregs, hlevel, hmode, hactive.trans hy.active_eq, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩⟩
  · intro j
    change z.mem (f + 4 * d + j.val) = ![S.card, p, 10 ^ d, k.val + 1] j
    fin_cases j <;> first | exact hterm | (refine (hfirst _ ?_).trans (hy.frame _); simp)
  · intro i hi
    exact (hmod _ (notMem_nodeWrites_list hd.le (hi.trans_le hx.card_le))).trans
      (hy.requests i hi)
  · intro q hq
    rw [hframe _ (notMem_emptyChildWrites_values hd ((queryIndex q).isLt.trans_le hpow)),
      hy.values q hq, partialValue_succ]
    simp [Pruned.childResult, hempty]
  · exact hepoch ▸ hy.epoch_le.trans (Nat.le_succ _)
  · rw [hepoch]; nlinarith only [hy.epoch_upper]
  · exact fun q hq => hepoch ▸ htable.stamp_le q hq
  · simpa only [Finset.union_self] using hy.footprint.trans hmod

/-! ### Returning from a completed native internal node -/

/-- All ten stored partial sums give the existing `Pruned.result`. The native final dispatch
and pop change registers only, stopping at the root and resuming accumulation at a parent. -/
theorem exec_progress_finish {w L f a0 b0 n d p E : ℕ}
    (S : Finset (OutStr (n + 1))) (a b : Leaf (n + 1) → ℤ) (x y : Data registers)
    (hx : NodeReady L f a0 b0 (n + 1) d p E S x)
    (hy : NodeProgress L f a0 b0 n d p E S a b x 10 y)
    (hfit : Fits w (nodeBudget L f a0 b0 E (n + 1))) :
    ∃ z, ExecWithin w step y z 26 ∧ NodeResult L f a0 b0 (n + 1) d E S a b x z := by
  have hd : d ≤ L := by have := hx.depth_add; omega
  obtain ⟨z, hz, hregs, hmem, hlevel, hmode, hactive, hepoch⟩ :=
    exec_node_finish y hy.regs hy.level_eq hd hy.mode_eq (hy.frame 3)
      (hfit.of_le (by unfold nodeBudget; omega))
  refine ⟨z, hz, ⟨hregs, hlevel, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro hpos
    simpa only [ite_eq_right (by omega : d ≠ 0)] using hmode
  · simpa only [hy.active_eq] using hactive
  · rw [hepoch]
    exact hy.epoch_le
  · rw [hepoch]
    exact hy.epoch_upper.trans (Nat.add_le_add_left (epochAllowance_succ n) E)
  · intro q hq
    rw [hmem, hepoch]
    exact hy.timestamps q hq
  · intro q hq
    rw [hmem, hy.values q hq, partialValue_ten a b S q hq]
  · simpa only [hmem] using hy.footprint

/-! ### Accumulation after a proved native child return -/

private theorem notMem_childWrites_frame {L f d j : ℕ} (hd : d < L) (hj : j < 4) :
    f + 4 * d + j ∉ childWrites L f d := by
  simp only [childWrites, Finset.mem_union, Block.mem_footprint, Block.Owns]
  omega

private theorem notMem_childWrites_values {L f d q : ℕ} (hd : d < L)
    (hq : q < 10 ^ L) :
    f + 4 * (L + 1) + (L + 1) * 10 ^ L + d * 10 ^ L + q ∉ childWrites L f d := by
  simp only [childWrites, Finset.mem_union, Block.mem_footprint, Block.Owns]
  have hm := Nat.mul_le_mul_right (10 ^ L) (by omega : d + 2 ≤ L + 1)
  simp only [Nat.add_mul, Nat.two_mul, Nat.one_mul] at hm ⊢
  omega

/-- Ordinary child postconditions suffice to prove the actual parent accumulation step.
All signed fits follow from the common original-input magnitude envelope. -/
theorem exec_progress_return {w L f a0 b0 n d p E A B : ℕ}
    (S : Finset (OutStr (n + 1))) (a b : Leaf (n + 1) → ℤ)
    (x y u z : Data registers) (hx : NodeReady L f a0 b0 (n + 1) d p E S x) (k : Fin 10)
    (hy : NodeProgress L f a0 b0 n d p E S a b x k.val y)
    (hne : (childSet S (DigitCodes.termDigits k)).Nonempty)
    (hpush : Modifies (childWrites L f d) y.mem u.mem)
    (hz : NodeResult L f a0 b0 n (d + 1) (y.regs epoch + 1)
      (childSet S (DigitCodes.termDigits k))
      (sliceAt a (DigitCodes.termDigits k)) (sliceAt b (DigitCodes.termDigits k)) u z)
    (ha : ∀ v, |a v| ≤ (A : ℤ)) (hb : ∀ v, |b v| ≤ (B : ℤ))
    (hw : 0 < w) (hmag : magnitudeBound L A B < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (nodeBudget L f a0 b0 E (n + 1))) :
    ∃ v, ExecWithin (w + 2) step z v (31 * S.card + 29) ∧
      NodeProgress L f a0 b0 n d p E S a b x (k.val + 1) v := by
  obtain ⟨hd, hdn, hn⟩ : d < L ∧ d + 1 ≤ L ∧ n + 1 ≤ L := by have := hx.depth_add; omega
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ (10 : ℕ)) hn
  have henv := magnitudeBound_fits hw hmag
  have hsub := childWrites_subset_nodeWrites (f := f) hd
  have hsub' := nodeWrites_child_subset (f := f) hd
  have hmid : Modifies (nodeWrites L f d) y.mem z.mem := by
    intro c hc
    exact (hz.frame c (fun h => hc (hsub' h))).trans (hpush c (fun h => hc (hsub h)))
  have hparent (j : ℕ) (hj : j < 4) : z.mem (f + 4 * d + j) = y.mem (f + 4 * d + j) :=
    (hz.frame _ (notMem_nodeWrites_ancestor_frame hdn (by omega) hj)).trans
      (hpush _ (notMem_childWrites_frame hd hj))
  have hvalues (q : ℕ) (hq : q < 10 ^ L) :
      z.mem (f + 4 * (L + 1) + (L + 1) * 10 ^ L + d * 10 ^ L + q) =
        y.mem (f + 4 * (L + 1) + (L + 1) * 10 ^ L + d * 10 ^ L + q) :=
    (hz.frame _ (notMem_nodeWrites_ancestor_values hdn (by omega) hq)).trans
      (hpush _ (notMem_childWrites_values hd hq))
  let input := fun i => x.mem (f + 4 * (L + 1) + d * 10 ^ L + i)
  have hinput : ∀ i < S.card, z.mem (f + 4 * (L + 1) + d * 10 ^ L + i) = input i := fun i hi =>
    (hmid _ (notMem_nodeWrites_list hd.le (hi.trans_le hx.card_le))).trans (hy.requests i hi)
  have hquery : ∀ i < S.card, ∃ q ∈ S, (queryIndex q).val = input i :=
    fun i hi => hx.exists_of_read hi
  have hcodes : ∀ i < S.card, input i < 10 ^ L := fun i hi => (hx.read_lt hi).trans_le hpow
  let V := fun c => if h : c < 10 ^ (n + 1) then
    partialValue a b S (queryAt ⟨c, h⟩) k.val else 0
  let C := fun c => if h : c < 10 ^ n then
    Pruned.childResult a b S (DigitCodes.termDigits k) (queryAt ⟨c, h⟩) else 0
  have hV (q : OutStr (n + 1)) : V (queryIndex q).val = partialValue a b S q k.val := by
    simp only [V, dite_eq_left (queryIndex q).isLt, Fin.eta, queryAt_queryIndex]
  have hC (q : OutStr n) : C (queryIndex q).val =
      Pruned.childResult a b S (DigitCodes.termDigits k) q := by
    simp only [C, dite_eq_left (queryIndex q).isLt, Fin.eta, queryAt_queryIndex]
  have hsel (q : OutStr (n + 1)) : selected true k.val (queryIndex q).val ↔
      (DigitCodes.termDigits k).Contributes (q 0) := by
    simp only [selected, ↓reduceIte, queryIndex_mod, contributes_iff_digit]
  have hlevel : z.regs level = d := by
    simpa only [ite_eq_right (by omega : d + 1 ≠ 0), Nat.add_sub_cancel_right] using hz.level_eq
  have hactive : z.regs active = 1 := by
    simpa only [ite_eq_right (by omega : d + 1 ≠ 0)] using hz.active_eq
  have hN : z.mem (f + 4 * d) = S.card := (hparent 0 (by decide)).trans (hy.frame 0)
  have hterm : z.mem (f + 4 * d + 3) = k.val := (hparent 3 (by decide)).trans (hy.frame 3)
  have hparentValues : ∀ i < S.card,
      z.mem (f + 4 * (L + 1) + (L + 1) * 10 ^ L + d * 10 ^ L + input i) =
        encode (V (input i)) := fun i hi => by
    obtain ⟨q, hq, he⟩ := hquery i hi
    rw [← he, hvalues _ ((queryIndex q).isLt.trans_le hpow), hy.values q hq, hV]
  have hchildValues : ∀ i < S.card, selected true k.val (input i) →
      z.mem (f + 4 * (L + 1) + (L + 1) * 10 ^ L + (d + 1) * 10 ^ L + input i / 10) =
        encode (C (input i / 10)) := fun i hi hselected => by
    obtain ⟨q, hq, he⟩ := hquery i hi
    have htail : Fin.tail q ∈ childSet S (DigitCodes.termDigits k) :=
      mem_childSet.mpr ⟨q, hq, (hsel q).mp (he ▸ hselected), rfl⟩
    rw [← he, queryIndex_div, hC]
    simpa only [Pruned.childResult, hne, ↓reduceIte] using hz.values (Fin.tail q) htail
  obtain ⟨v, hv, hregs, hlevel', hmode, hactive', hepoch, hresult, hfirst, hterm',
      hstamp, hframe⟩ := exec_node_return (N := S.card) (k := k.val) z hz.regs hlevel hd
    (hz.mode_eq (by omega)) hN hx.card_le hterm k.isLt input V C hinput hcodes hx.injOn_read
    hparentValues hchildValues
    (fun i hi => by
      obtain ⟨q, _, he⟩ := hquery i hi; rw [← he, hV]
      exact fits_partialValue hn henv a b ha hb S q k.val)
    (fun i hi => by
      obtain ⟨q, _, he⟩ := hquery i hi; rw [← he, queryIndex_div, hC]
      exact fits_childResult (by omega) henv a b ha hb S _ _)
    (hfit.of_le (by unfold nodeBudget; omega))
  refine ⟨v, hv, ⟨hregs, hlevel', hmode, hactive'.trans hactive, ?_,
    fun i hi => (hframe _ (notMem_nodeWrites_list hd.le (hi.trans_le hx.card_le))).trans
      (hinput i hi),
    ?_, hepoch ▸ hy.epoch_le.trans ((Nat.le_succ _).trans hz.epoch_le),
    by rw [hepoch, Nat.add_mul, Nat.one_mul]; have := hz.epoch_upper; have := hy.epoch_upper; omega,
    fun q hq => by rw [hstamp q hq, hepoch]; exact hz.timestamps q hq, ?_⟩⟩
  · intro j
    fin_cases j
    · exact (hfirst 0 (by decide)).trans hN
    · exact ((hfirst 1 (by decide)).trans (hparent 1 (by decide))).trans (hy.frame 1)
    · exact ((hfirst 2 (by decide)).trans (hparent 2 (by decide))).trans (hy.frame 2)
    · exact hterm'
  · intro q hq
    obtain ⟨i, hi, (he : input i = (queryIndex q).val)⟩ := hx.exists_read hq
    have hr := hresult i hi
    rw [he, hV, queryIndex_div, hC] at hr
    simpa only [partialValue_succ, hsel] using hr
  · simpa only [Finset.union_self] using (hy.footprint.trans hmid).trans hframe

/-! ### All-depth execution of the native pruned controller -/

/-- An arbitrary-depth ready node returns the unchanged finite pruned result. The only width
premises concern original pointers, depths, epochs and input magnitudes; all intermediate fits
are derived. Every child is generated and executed by the same fixed native controller. -/
theorem exec_ready {w L f a0 b0 A B : ℕ} (n : ℕ) {d p E : ℕ}
    (S : Finset (OutStr n)) (a b : Leaf n → ℤ) (x : Data registers)
    (hx : NodeReady L f a0 b0 n d p E S x)
    (hleft : ∀ v, x.mem (a0 + p + 10 ^ d * (Encoding.leafIndex v).val) = encode (a v))
    (hright : ∀ v, x.mem (b0 + p + 10 ^ d * (Encoding.leafIndex v).val) = encode (b v))
    (hbeforeA : a0 + 10 ^ L ≤ f) (hbeforeB : b0 + 10 ^ L ≤ f)
    (ha : ∀ v, |a v| ≤ (A : ℤ)) (hb : ∀ v, |b v| ≤ (B : ℤ))
    (hw : 0 < w) (hmag : magnitudeBound L A B < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (nodeBudget L f a0 b0 E n)) :
    ∃ y, NodeResult L f a0 b0 n d E S a b x y ∧
      LoopPrefix (w + 2) (.lt nil active) step x y (traceWeight S) := by
  induction n generalizing d p E x with
  | zero => exact exec_ready_zero S a b x hx hleft hright ha hb hw hmag hfit
  | succ n ih =>
    obtain ⟨y, henter, hy⟩ := exec_ready_enter S a b x hx hfit
    have hterms : ∀ k ≤ 10, ∃ u, NodeProgress L f a0 b0 n d p E S a b x k u ∧
        LoopPrefix (w + 2) (.lt nil active) step y u
          (k * (51 * S.card + 75) + childWeightPrefix S k) := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨y, hy, .refl y⟩
      | succ k ihk =>
        intro hk
        obtain ⟨u, hu, hprevious⟩ := ihk (by omega)
        let t : Fin 10 := ⟨k, by omega⟩
        by_cases hne : (childSet S (DigitCodes.termDigits t)).Nonempty
        · obtain ⟨v, hpush, hv, hpushFrame, hvfit⟩ := exec_progress_child S a b x u hx t hu hne hfit
          obtain ⟨z, hz, hchild⟩ := ih (childSet S (DigitCodes.termDigits t))
            (sliceAt a (DigitCodes.termDigits t)) (sliceAt b (DigitCodes.termDigits t)) v hv
            (hu.child_source hx t hpushFrame hbeforeA hleft)
            (hu.child_source hx t hpushFrame hbeforeB hright)
            (fun v => ha (Fin.cons (DigitCodes.termDigits t) v))
            (fun v => hb (Fin.cons (DigitCodes.termDigits t) v)) hvfit
          obtain ⟨v', hreturn, hv'⟩ := exec_progress_return S a b x u v z hx t hu hne
            hpushFrame hz ha hb hw hmag hfit
          have hza : z.regs active = 1 := by
            simpa only [ite_eq_right (by omega : d + 1 ≠ 0)] using hz.active_eq
          have entered := LoopPrefix.single (cond := .lt nil active)
            (by simp [Cond.holds_lt, hu.regs.nil_eq, hu.active_eq]) hpush
          have returned := LoopPrefix.single (cond := .lt nil active)
            (by simp [Cond.holds_lt, hz.regs.nil_eq, hza]) hreturn
          refine ⟨v', hv', (hprevious.trans (entered.trans (hchild.trans returned))).mono ?_⟩
          have hweight : childWeightPrefix S (k + 1) =
              childWeightPrefix S k + traceWeight (childSet S (DigitCodes.termDigits t)) := by
            simpa only [hne, ↓reduceIte, t] using childWeightPrefix_succ S t
          simp only [Nat.add_mul, Nat.one_mul]; omega
        · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
          obtain ⟨v, hskip, hv⟩ := exec_progress_empty S a b x u hx t hu hempty hfit
          refine ⟨v, hv, (hprevious.trans (.single ?_ hskip)).mono ?_⟩
          · simp [Cond.holds_lt, hu.regs.nil_eq, hu.active_eq]
          have hweight : childWeightPrefix S (k + 1) = childWeightPrefix S k := by
            simpa only [hne, ↓reduceIte, Nat.add_zero, t] using childWeightPrefix_succ S t
          simp only [Nat.add_mul, Nat.one_mul]; omega
    obtain ⟨u, hu, hchildren⟩ := hterms 10 (by omega)
    obtain ⟨z, hfinish, hz⟩ := exec_progress_finish S a b x u hx hu hfit
    have entered := LoopPrefix.single (cond := .lt nil active)
      (by simp [Cond.holds_lt, hx.regs.nil_eq, hx.active_eq]) henter
    refine ⟨z, hz, (entered.trans (hchildren.trans (.single ?_ hfinish))).mono ?_⟩
    · simp [Cond.holds_lt, hu.regs.nil_eq, hu.active_eq]
    rw [traceWeight_succ_prefix]
    have := node_local_cost_le S.card
    omega

/-! ### Initialization of the actual root stack frame -/

/-- Registers assigned after the actual root query list has been computed. -/
def RootFinishLocal (i : Fin registers) : Prop :=
  i = address ∨ i = level ∨ i = mode ∨ i = active

instance (i : Fin registers) : Decidable (RootFinishLocal i) :=
  inferInstanceAs (Decidable (i = address ∨ i = level ∨ i = mode ∨ i = active))

/-- Eleven native instructions write the root's computed count, zero prefix, unit stride and
zero term, then set the controller to its entry phase. -/
theorem exec_rootFinish {w : ℕ} (x : Data registers) (h0 : x.regs nil = 0)
    (h1 : x.regs one = 1) (hw : Fits w (x.regs frames + 3)) :
    ∃ y, ExecWithin w rootFinish x y 11 ∧ y.regs level = 0 ∧ y.regs mode = 0 ∧
      y.regs active = 1 ∧
      y.mem = Function.update (Function.update (Function.update (Function.update x.mem
        (x.regs frames) (x.regs childCount)) (x.regs frames + 1) 0)
        (x.regs frames + 2) 1) (x.regs frames + 3) 0 ∧
      Modifies (Block.mk (x.regs frames) 4).footprint x.mem y.mem ∧
      (∀ i, ¬RootFinishLocal i → y.regs i = x.regs i) := by
  refine WP.exists_execWithin ?_
  wram_exec * [rootFinish, h0, h1]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, ?_, fun i hi => ?_⟩
  · intro a ha
    have hnot : ¬(x.regs frames ≤ a ∧ a < x.regs frames + 4) := by
      simpa only [Block.mem_footprint, Block.Owns] using ha
    wram_simp
  · simp only [RootFinishLocal, not_or] at hi
    rcases hi with ⟨h1', h2', h3', h4'⟩
    wram_simp

/-- Registers written by root-list construction and its first frame initialization. -/
def RootLocal (i : Fin registers) : Prop :=
  ScanLocal i ∨ RootFinishLocal i ∨ i = listBase ∨ i = count ∨ i = childList

instance (i : Fin registers) : Decidable (RootLocal i) :=
  inferInstanceAs (Decidable
    (ScanLocal i ∨ RootFinishLocal i ∨ i = listBase ∨ i = count ∨ i = childList))

/-- Construct the actual distinct root list and frame. Repeated input queries are read and
removed by the native timestamp scan, rather than supplied as a mathematical set. The frame,
list and timestamp intervals are the only possible memory writes. -/
theorem exec_rootList {w N capacity : ℕ} (x : Data registers) (input : ℕ → ℕ)
    (hN : x.regs queryCount = N)
    (hinput : ∀ i < N, x.mem (x.regs queries + i) = input i)
    (hcodes : ∀ i < N, input i < capacity)
    (hsep : x.regs lists + capacity ≤ x.regs stamps)
    (hsrcOut : x.regs queries + N ≤ x.regs lists)
    (hframeList : x.regs frames + 4 ≤ x.regs lists)
    (hsrcFrame : x.regs queries + N ≤ x.regs frames)
    (hmarks : ∀ q < capacity, x.mem (x.regs stamps + q) ≤ x.regs epoch)
    (h0 : x.regs nil = 0) (h1 : x.regs one = 1)
    (h10 : x.regs ten = 10) (h9 : x.regs nine = 9)
    (hw : Fits w (x.regs queries + N + x.regs lists + capacity +
      x.regs stamps + capacity + N + capacity + x.regs epoch + x.regs frames + 16)) :
    ∃ y, ExecWithin w rootList x y (20 * N + 19) ∧
      y.regs level = 0 ∧ y.regs mode = 0 ∧ y.regs active = 1 ∧
      y.regs epoch = x.regs epoch + 1 ∧
      ScanMemory y.mem (x.regs lists) (x.regs stamps) (x.regs epoch + 1) capacity
        ((Finset.range N).image input) ∧
      y.mem (x.regs frames) = ((Finset.range N).image input).card ∧
      y.mem (x.regs frames + 1) = 0 ∧ y.mem (x.regs frames + 2) = 1 ∧
      y.mem (x.regs frames + 3) = 0 ∧
      (∀ i < N, y.mem (x.regs queries + i) = input i) ∧
      (∀ a, ¬(Block.mk (x.regs lists) capacity).Owns a →
        ¬(Block.mk (x.regs stamps) capacity).Owns a →
        ¬(Block.mk (x.regs frames) 4).Owns a → y.mem a = x.mem a) ∧
      (∀ i, ¬RootLocal i → y.regs i = x.regs i) := by
  refine WP.exists_execWithin ?_
  wram_exec * [rootList, rootScanSetup, hN]
  wram_call (exec_scan (N := N) (capacity := capacity) false _ input
    (by wram_simp) (by wram_simp; exact hinput)
    (by simpa only [shortened, Bool.false_eq_true, ↓reduceIte] using hcodes)
    (Or.inl (by wram_simp; exact hsep)) (Or.inl (by wram_simp; exact hsrcOut))
    (Or.inl (by wram_simp; exact hsrcOut.trans (Nat.le_trans (Nat.le_add_right _ _) hsep)))
    (by wram_simp; exact hmarks) (by wram_simp [h1]) (by wram_simp [h10]) (by wram_simp [h9])
    (by wram_simp; fits))
    with v ⟨_, hve, hvc, htable, _, hscanFrame, hvreg⟩
  wram_simp at hve hvc htable hscanFrame
  rw [scanSet_root] at hvc htable
  have hvf : v.regs frames = x.regs frames := by regs_frame
  wram_call (exec_rootFinish v (by regs_frame) (by regs_frame) (by rw [hvf]; fits))
    with y ⟨hyl, hym, hya, hmem, hfinishFrame, hyreg⟩
  rw [hvf] at hmem hfinishFrame
  have hyoutside (a : ℕ) (ha : ¬(Block.mk (x.regs frames) 4).Owns a) : y.mem a = v.mem a :=
    hfinishFrame a (by simpa only [Block.mem_footprint] using ha)
  refine ⟨by omega, hyl, hym, hya, by regs_frame, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · ram_keep htable using hyoutside
  · rw [hmem]; simp [hvc]
  · rw [hmem]; simp
  · rw [hmem]; simp
  · rw [hmem]; simp
  · intro i hi
    rw [hyoutside _ (by change ¬(x.regs frames ≤ _ ∧ _ < x.regs frames + 4); omega), hscanFrame]
    · exact hinput i hi
    · change ¬(x.regs lists ≤ _ ∧ _ < x.regs lists + capacity); omega
    · change ¬(x.regs stamps ≤ _ ∧ _ < x.regs stamps + capacity); omega
  · intro a hao has haf
    exact (hyoutside a haf).trans (hscanFrame a hao has)
  · simp only [RootLocal, not_or] at hi
    rcases hi with ⟨hscan, hfin, hb, hc, hl⟩
    rw [hyreg i hfin, hvreg i hscan]
    wram_simp

/-! ### Complete native root evaluation and ordered reporting -/

/-- Evaluate the actual supplied queries after workspace pointers have been computed. The result
uses the existing finite request-set semantics; no initialized directory or traversal certificate
is supplied. Only the original source cells and an upper bound on old timestamps are required. -/
theorem exec_evaluate {w L f a0 b0 q0 o0 Q E A B : ℕ}
    (a b : Leaf L → ℤ) (qs : Fin Q → OutStr L) (x : Data registers)
    (hregs : KernelRegs L f a0 b0 x) (hQ : x.regs queryCount = Q)
    (hq0 : x.regs queries = q0) (ho0 : x.regs output = o0) (hE : x.regs epoch = E)
    (hinput : ∀ i, x.mem (q0 + i.val) = (queryIndex (qs i)).val)
    (hleft : ∀ v, x.mem (a0 + (Encoding.leafIndex v).val) = encode (a v))
    (hright : ∀ v, x.mem (b0 + (Encoding.leafIndex v).val) = encode (b v))
    (hbeforeA : a0 + 10 ^ L ≤ f) (hbeforeB : b0 + 10 ^ L ≤ f)
    (hqueryOut : q0 + Q ≤ o0) (houtFrame : o0 + Q ≤ f)
    (hmarks : ∀ q < 10 ^ L,
      x.mem (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L + q) ≤ E)
    (ha : ∀ v, |a v| ≤ (A : ℤ)) (hb : ∀ v, |b v| ≤ (B : ℤ))
    (hw : 0 < w) (hmag : magnitudeBound L A B < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (evaluationBudget L f a0 b0 q0 o0 Q E)) :
    ∃ y, ExecWithin (w + 2) (ram[ ⟪rootList⟫; ⟪controller⟫; ⟪report⟫ ]) x y
        (29 * Q + traceWeight (Finset.univ.image qs) + 24) ∧
      (∀ i, y.mem (o0 + i.val) = encode
        (Pruned.result L a b (Finset.univ.image qs) (qs i))) ∧
      (∀ c, ¬(o0 ≤ c ∧ c < o0 + Q) →
        ¬(f ≤ c ∧ c < f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L + 10 ^ L) →
          y.mem c = x.mem c) ∧ y.regs output = o0 ∧
      E + 1 ≤ y.regs epoch ∧ y.regs epoch ≤ E + 1 + epochAllowance L ∧
      (∀ q < 10 ^ L,
        y.mem (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L + q) ≤ y.regs epoch) := by
  let S : Finset (OutStr L) := Finset.univ.image qs
  let codes := fun i => if hi : i < Q then (queryIndex (qs ⟨i, hi⟩)).val else 0
  have himage : (Finset.range Q).image codes = S.image (fun v => (queryIndex v).val) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_range, S, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, he⟩
      exact ⟨qs ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, by simpa only [codes, dite_eq_left hi] using he⟩
    · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
      exact ⟨i.val, i.isLt, by simp only [codes, dite_eq_left i.isLt]⟩
  obtain ⟨hpow, hL, _⟩ := depth_span_bounds (d := 0) (Nat.zero_le L)
  have hcodes (i : ℕ) (hi : i < Q) : codes i < 10 ^ L := by
    simpa only [codes, dite_eq_left hi] using (queryIndex (qs ⟨i, hi⟩)).isLt
  refine WP.exists_execWithin ?_
  wram_call (exec_rootList (N := Q) (capacity := 10 ^ L) x codes hQ
      (fun i hi => by simpa only [hq0, codes, dite_eq_left hi] using hinput ⟨i, hi⟩) hcodes
      (by rw [hregs.lists_eq, hregs.stamps_eq]; nlinarith only [hpow])
      (by rw [hq0, hregs.lists_eq]; omega) (by rw [hregs.frames_eq, hregs.lists_eq]; omega)
      (by rw [hq0, hregs.frames_eq]; omega) (by simpa only [hregs.stamps_eq, hE] using hmarks)
      hregs.nil_eq hregs.one_eq hregs.ten_eq hregs.nine_eq
      (hfit.of_le (by
        rw [hq0, hregs.lists_eq, hregs.stamps_eq, hE, hregs.frames_eq]
        unfold evaluationBudget nodeBudget; rw [Nat.mul_assoc 2, Nat.mul_assoc 64]; omega)))
    with u ⟨hul, hum, hua, hue, hur, huc, hup, hus, hut, _, hrootFrame, _⟩
  have hu : NodeReady L f a0 b0 L 0 0 (E + 1) S u := by
    refine ⟨by regs_frame, by omega, by simp, hul, hum, hua, hE ▸ hue, fun j => ?_,
      by simpa only [hregs.lists_eq, hregs.stamps_eq, hE, himage, Nat.zero_mul, Nat.add_zero]
        using hur⟩
    change u.mem (f + 4 * 0 + j.val) = ![S.card, 0, 10 ^ 0, 0] j
    fin_cases j
    · change u.mem f = S.card
      simpa only [hregs.frames_eq, himage, card_image_queryIndex] using huc
    · change u.mem (f + 1) = 0; simpa only [hregs.frames_eq] using hup
    · change u.mem (f + 2) = 1; simpa only [hregs.frames_eq] using hus
    · change u.mem (f + 3) = 0; simpa only [hregs.frames_eq] using hut
  have hrootBefore (c : ℕ) (hc : c < f) : u.mem c = x.mem c := by
    apply hrootFrame c <;>
      simp only [hregs.lists_eq, hregs.stamps_eq, hregs.frames_eq, Block.Owns] <;> omega
  obtain ⟨v, hv, hcontroller⟩ := exec_ready L S a b u hu
    (fun q => by
      simpa only [Nat.add_zero, pow_zero, Nat.one_mul] using
        (hrootBefore _ (by have := (Encoding.leafIndex q).isLt; omega)).trans (hleft q))
    (fun q => by
      simpa only [Nat.add_zero, pow_zero, Nat.one_mul] using
        (hrootBefore _ (by have := (Encoding.leafIndex q).isLt; omega)).trans (hright q))
    hbeforeA hbeforeB ha hb hw hmag (hfit.of_le (by unfold evaluationBudget; omega))
  have hloop := hcontroller.finish (by simp [Cond.holds_lt, hv.regs.nil_eq, hv.active_eq])
  obtain ⟨hqv, hov, hQv⟩ :
      v.regs queries = q0 ∧ v.regs output = o0 ∧ v.regs queryCount = Q := by regs_frame
  have hquery (i : ℕ) (hi : i < Q) : v.mem (v.regs queries + i) = codes i := by
    rw [hqv, hv.frame _ (notMem_nodeWrites_before (by omega)), hrootBefore _ (by omega)]
    simpa only [codes, dite_eq_left hi] using hinput ⟨i, hi⟩
  refine WP.seq (WP.of_execWithin hloop ?_)
  wram_call (exec_report (N := Q) (capacity := 10 ^ L) v codes hQv hquery hcodes
      (Or.inl (by rw [hqv, hov]; omega)) (Or.inr (by rw [hov, hv.regs.values_eq]; omega))
      hv.regs.one_eq (hfit.of_le (by
        rw [hqv, hov, hv.regs.values_eq]; unfold evaluationBudget nodeBudget
        rw [Nat.mul_assoc 64]; omega)))
    with y ⟨_, hvalues, hreportFrame, _⟩
  have hyep : y.regs epoch = v.regs epoch := by regs_frame
  refine ⟨by dsimp only [S]; omega, fun i => ?_, fun c hout hscratch => ?_, by regs_frame,
    hyep ▸ hv.epoch_le, hyep ▸ hv.epoch_upper, fun q hq => ?_⟩
  · have hr := hvalues i.val i.isLt
    rw [hov, hv.regs.values_eq, show codes i.val = (queryIndex (qs i)).val by
      simp only [codes, dite_eq_left i.isLt]] at hr
    refine hr.trans ?_
    simpa only [Nat.zero_mul, Nat.add_zero] using
      hv.values (qs i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  · have htwo : 2 * (L + 1) * 10 ^ L = (L + 1) * 10 ^ L + (L + 1) * 10 ^ L := by ring
    have hcap : 10 ^ L ≤ (L + 1) * 10 ^ L := Nat.le_mul_of_pos_left _ (by omega)
    rw [hreportFrame c (by simpa only [hov, Block.mem_footprint, Block.Owns] using hout),
      hv.frame c (by
        rw [mem_nodeWrites_iff (Nat.zero_le _)]
        simp only [Nat.zero_mul, Nat.add_zero, htwo] at hscratch ⊢; omega)]
    apply hrootFrame c <;>
      simp only [hregs.lists_eq, hregs.stamps_eq, hregs.frames_eq, Block.Owns, htwo] at * <;> omega
  · rw [hreportFrame _ (by simp only [Block.mem_footprint, hov, Block.Owns]; omega), hyep]
    exact hv.timestamps q hq

/-! ### Callable native pruned-query kernel -/

/-- The actual pointer-argument kernel, with computed powers and workspace partition, preserves
all memory outside its output and explicit scratch intervals. No initialized frame/list or child
execution premise is used. The original input magnitude envelope derives every signed fit. -/
theorem exec_kernel {w L f a0 b0 q0 o0 Q E A B : ℕ}
    (a b : Leaf L → ℤ) (qs : Fin Q → OutStr L) (x : Data registers)
    (hL : x.regs inputDepth = L) (hA : x.regs arrayA = a0) (hB : x.regs arrayB = b0)
    (hQ : x.regs queryCount = Q) (hq0 : x.regs queries = q0)
    (ho0 : x.regs output = o0) (hf : x.regs scratch = f) (hE : x.regs epoch = E)
    (hinput : ∀ i, x.mem (q0 + i.val) = (queryIndex (qs i)).val)
    (hleft : ∀ v, x.mem (a0 + (Encoding.leafIndex v).val) = encode (a v))
    (hright : ∀ v, x.mem (b0 + (Encoding.leafIndex v).val) = encode (b v))
    (hbeforeA : a0 + 10 ^ L ≤ f) (hbeforeB : b0 + 10 ^ L ≤ f)
    (hqueryOut : q0 + Q ≤ o0) (houtFrame : o0 + Q ≤ f)
    (hmarks : ∀ q < 10 ^ L,
      x.mem (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L + q) ≤ E)
    (ha : ∀ v, |a v| ≤ (A : ℤ)) (hb : ∀ v, |b v| ≤ (B : ℤ))
    (hw : 0 < w) (hmag : magnitudeBound L A B < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (kernelBudget L f a0 b0 q0 o0 Q E)) :
    ∃ y, ExecWithin (w + 2) kernel x y
        (4 * L + 29 * Q + traceWeight (Finset.univ.image qs) + 41) ∧
      (∀ i, y.mem (o0 + i.val) = encode
        (Pruned.result L a b (Finset.univ.image qs) (qs i))) ∧
      (∀ c, ¬(o0 ≤ c ∧ c < o0 + Q) →
        ¬(f ≤ c ∧ c < f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L + 10 ^ L) →
          y.mem c = x.mem c) ∧ y.regs output = o0 ∧
      E + 1 ≤ y.regs epoch ∧ y.regs epoch ≤ E + 1 + epochAllowance L ∧
      (∀ q < 10 ^ L,
        y.mem (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L + q) ≤ y.regs epoch) := by
  obtain ⟨p, hp, hpmem, hpL, hspan, _, hnil, hone, _, hten, hnine, hfour, _⟩ :=
    exec_powers (Q := Q) x hL (hfit.of_le (by unfold kernelBudget; omega))
  have hpFrame : p.regs scratch = f := by regs_frame
  have hpow : 1 ≤ (10 : ℕ) ^ L := Nat.one_le_pow L _ (by decide)
  have hLcap : L + 1 ≤ (L + 1) * 10 ^ L := by nlinarith only [hpow]
  obtain ⟨u, hu, humem, huf, hul, huv, hus, _⟩ := exec_locate p hone hfour
    (hfit.of_le (by
      rw [hpFrame, hpL, hspan]
      unfold kernelBudget evaluationBudget nodeBudget
      nlinarith only [hpow, hLcap]))
  have hregs : KernelRegs L f a0 b0 u := by
    refine ⟨?_, ?_, ?_, ?_, huf.trans hpFrame,
      by simpa only [hpFrame, hpL] using hul,
      by simpa only [hpFrame, hpL, hspan] using huv,
      by simpa only [hpFrame, hpL, hspan] using hus, ?_, ?_, ?_, ?_, ?_⟩ <;> regs_frame
  have hmem : u.mem = x.mem := humem.trans hpmem
  obtain ⟨y, hy, hvalues, hframe, hout, hel, heu, htable⟩ := exec_evaluate a b qs u hregs
    (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
    (by simpa only [hmem] using hinput) (by simpa only [hmem] using hleft)
    (by simpa only [hmem] using hright) hbeforeA hbeforeB hqueryOut houtFrame
    (by simpa only [hmem] using hmarks) ha hb hw hmag
    (hfit.of_le (by unfold kernelBudget; omega))
  exact ⟨y, (hp.seq (hu.seq hy)).mono (by omega), hvalues, by simpa only [hmem] using hframe,
    hout, hel, heu, htable⟩

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PrunedQuery
