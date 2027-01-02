/-
Copyright (c) 2027 Samuel Schlesinger, Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Core
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import CslibFrontier.Algorithms.Lean.MaxFlow.VertexConnectivity
import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Bounds
import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.UniformVertexSeparator
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Realization.ArrayOps
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Foundations.Data.Fin.Prefix
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# Recognizing vertex connectivity on the Word-RAM

The program takes a dense simple graph on `Fin n` and a single word `k`. It rejects `k ≥ n`;
otherwise it checks the minimum separator size for each unordered nonadjacent pair. All pairs
share the split-network workspace.

## Main definitions

* `encodeVertexConnectivityInput`: row-major graph input with room for three reusable masks.

## Main results

* `exists_vertexConnectivity_program`: a uniform exact Word-RAM recognizer with an
  `O((n + 1) ^ 7)` instruction bound.

## References

This is a direct algorithm using `sepInPlace` and the neighborhood-separator characterization of
vertex connectivity, not a path-packing algorithm.
-/

public section

namespace Cslib.Algorithms.WordRAM.EdmondsKarp

open Cslib.Algorithms.Lean.MaxFlow Cslib.Algorithms.WordRAM.Karger
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.ForMathlib.SimpleGraph (IsVertexConnected)

/-- Dense graph input: the order at address `1`, `3 * n` initially zero mask cells, the row-major
`0`/`1` adjacency matrix, and the single-word threshold `k` at address `2 + 3 * n + n * n`. -/
@[expose] def encodeVertexConnectivityInput {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) : List ℕ :=
  n :: (List.replicate (3 * n) 0 ++
    ((List.finRange n).flatMap (fun u => (List.finRange n).map fun v =>
      if G.Adj u v then 1 else 0) ++ [k]))

private theorem encodeVertexConnectivityInput_eq_flattenMatrix {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    encodeVertexConnectivityInput G k =
      n :: (List.replicate (3 * n) 0 ++
        (flattenMatrix (fun u v : Fin n => if G.Adj u v then 1 else 0) ++ [k])) := by
  simp only [encodeVertexConnectivityInput, ← List.ofFn_eq_map, List.flatMap_ofFn_prod]
  rfl

private abbrev vertexAdjAddr (n u v : ℕ) : ℕ := 2 + 3 * n + u * n + v

private structure CheckArgs where
  size : ℕ
  threshold : ℕ

private structure MaskArgs where
  size : ℕ
  left : ℕ
  right : ℕ

private instance : WordEncoding CheckArgs := .ofEquiv
  ⟨fun d => (d.size, d.threshold), fun (n, k) => ⟨n, k⟩, fun _ => rfl, fun _ => rfl⟩

private instance : WordEncoding MaskArgs := .ofEquiv
  ⟨fun d => (d.size, d.left, d.right), fun (n, u, v) => ⟨n, u, v⟩, fun _ => rfl, fun _ => rfl⟩

private def writeMasks (p : MaskArgs) : Memory.Prog Unit := do
  fillConstProg 2 0 p.size
  Memory.write (2 + p.left) 1
  Memory.write (2 + p.right) 1
  Memory.copy (vertexAdjAddr p.size p.left 0) (2 + p.size) p.size
  Memory.copy (vertexAdjAddr p.size p.right 0) (2 + 2 * p.size) p.size
  pure ()

private def checkPairBody : (CheckArgs × ℕ) × ℕ → Memory.Prog Unit
  | ((d, u), v) => do
    let edge ← Memory.read (vertexAdjAddr d.size u v)
    if u < v ∧ edge = 0 then
      writeMasks ⟨d.size, u, v⟩
      let size ← sepInPlace d.size
      if size < d.threshold then
        Memory.write (sepWorkspace d.size) 0
      else pure ()
    else pure ()

private def checkRowBody : CheckArgs × ℕ → Memory.Prog Unit
  | (d, u) => do
    -- Charge at least one memory operation per row for the loop-realization bound.
    let _ ← Memory.read 0
    forRangeProg checkPairBody (d, u) d.size

private def vertexConnectivityMain (d : CheckArgs) : Memory.Prog ℕ := do
  if d.threshold < d.size then
    let _ ← Memory.allocDirty (sepWorkspace d.size - sepMatBase d.size)
    Memory.write (sepWorkspace d.size) 1
    forRangeProg checkRowBody d d.size
    Memory.read (sepWorkspace d.size)
  else pure 0

/-- The uniform connectivity program. It reads the threshold before reusing its cell as the
start of the split matrix, and returns the acceptance flag as one word. -/
private def vertexConnectivityProg (_ : Unit) : Memory.Prog ℕ := do
  let n ← Memory.read 1
  let k ← Memory.read (sepMatBase n)
  vertexConnectivityMain ⟨n, k⟩

private abbrev maskBudget (n : ℕ) : ℕ := n + ((2 * n + (2 * n + 0) + 1) + 1)

private abbrev checkPairBudget (n : ℕ) : ℕ := (maskBudget n + (sepInPlaceCost n + 1)) + 1

private abbrev checkRowBudget (n : ℕ) : ℕ := checkPairBudget n * n + 1

private abbrev connectivityMainBudget (n : ℕ) : ℕ := ((checkRowBudget n * n + 1) + 1) + 1

private abbrev connectivityBudget (n : ℕ) : ℕ := (connectivityMainBudget n + 1) + 1

attribute [local wram_arith] vertexAdjAddr sepWorkspace sepMatBase ekBound

@[local simp] private theorem length_connectivityInput {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) : (encodeVertexConnectivityInput G k).length = sepMatBase n := by
  simp only [encodeVertexConnectivityInput_eq_flattenMatrix, List.length_cons, List.length_append,
    List.length_replicate, length_flattenMatrix, List.length_nil, sepMatBase]
  omega

private theorem connectivityInput_fits {n w k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hw : Fits w (sepWorkspace n + 1)) (hk : Fits w k) :
    InputFits w (encodeVertexConnectivityInput G k) := by
  refine ⟨by simpa only [length_connectivityInput] using hw.of_le (by wram_omega), ?_⟩
  intro x hx
  simp only [encodeVertexConnectivityInput_eq_flattenMatrix, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at hx
  rcases hx with rfl | hm | hm | rfl
  · wram_omega
  · exact (List.eq_of_mem_replicate hm).symm ▸ fits_zero w
  · obtain ⟨u, v, rfl⟩ := mem_flattenMatrix_iff.mp hm
    split_ifs <;> wram_omega
  · exact hk

private theorem connectivityInput_mem_k {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) :
    (Memory.State.init (encodeVertexConnectivityInput G k)).mem (sepMatBase n) = k := by
  let pre := n :: (List.replicate (3 * n) 0 ++
    flattenMatrix (fun u v : Fin n => if G.Adj u v then 1 else 0))
  have haddr : pre.length + 1 = sepMatBase n := by
    simp only [pre, List.length_cons, List.length_append, List.length_replicate,
      length_flattenMatrix, sepMatBase]
    omega
  have he : encodeVertexConnectivityInput G k = pre ++ [k] := by
    simp only [encodeVertexConnectivityInput_eq_flattenMatrix, pre, List.cons_append,
      List.append_assoc]
  change (Data.init (r := 0) (encodeVertexConnectivityInput G k)).mem (sepMatBase n) = k
  rw [he, ← haddr, ← Nat.add_zero (pre.length + 1), Data.init_mem_append]
  rfl

private theorem connectivityInput_mem_edge {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) (u v : Fin n) :
    (Memory.State.init (encodeVertexConnectivityInput G k)).mem (vertexAdjAddr n u.val v.val) =
      if G.Adj u v then 1 else 0 :=
  (Data.init_mem_slice (r := 0) _ (n :: List.replicate (3 * n) 0)
    (flattenMatrix (fun a b : Fin n => if G.Adj a b then 1 else 0)) [k]
    (encodeVertexConnectivityInput_eq_flattenMatrix G k)
    (i := u.val * n + v.val) (by rw [length_flattenMatrix]; exact List.mul_add_lt_sq u.isLt v.isLt)
    (by simp only [List.length_cons, List.length_replicate]; wram_omega)).trans
    (getElem_flattenMatrix (fun a b : Fin n => if G.Adj a b then 1 else 0) u v)

private theorem rowEnd_le {n u : ℕ} (hu : u < n) :
    vertexAdjAddr n u 0 + n ≤ sepMatBase n := by
  have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hu)
  rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at h
  wram_omega

private theorem realizes_writeMasks :
    Realizes .exact writeMasks WordEncoding.encode WordEncoding.encode
      (fun w p s => p.left < p.size ∧ p.right < p.size ∧
        Fits w (sepWorkspace p.size + 1) ∧ sepWorkspace p.size < s.frontier)
      (fun _ _ => 0) := by
  unfold writeMasks
  realize [realizes_fillConstProg_of_fits, realizes_copy]
  all_goals
    obtain ⟨hu, hv, hw, hf⟩ := h
    have hleft := rowEnd_le hu
    have hright := rowEnd_le hv
    let t := (Memory.spec 0).clientState s (fillConstProg 2 0 d.size)
    let t' : Memory.State := ⟨Function.update (Function.update t.mem (2 + d.left) 1)
      (2 + d.right) 1, t.frontier⟩
    have hft : sepWorkspace d.size < t.frontier :=
      hf.trans_le (Memory.frontier_le_clientState (w := 0) _ _)
    have hft' := hft.trans_le (Memory.frontier_le_clientState (w := 0) t'
      (Memory.copy (2 + 3 * d.size + d.left * d.size) (2 + d.size) d.size))
    first | omega | wram_omega

private theorem realizes_checkRows :
    Realizes .exact (fun (d, count) => forRangeProg checkRowBody d count)
      WordEncoding.encode WordEncoding.encode
      (fun w (d, count) s => count = d.size ∧ Fits w (sepWorkspace d.size + 1) ∧
        Fits w (ekBound (d.size + d.size + 2) (d.size + 1)) ∧ sepWorkspace d.size < s.frontier)
      (fun _ _ => 0) := by
  have hpair : Realizes .exact checkPairBody WordEncoding.encode WordEncoding.encode
      (fun w ((d, u), v) s => u < d.size ∧ v < d.size ∧ Fits w (sepWorkspace d.size + 1) ∧
        Fits w (ekBound (d.size + d.size + 2) (d.size + 1)) ∧ sepWorkspace d.size < s.frontier)
      (fun _ _ => 0) := by
    unfold checkPairBody
    realize [realizes_writeMasks, sepInPlace_realizes]
    all_goals
      obtain ⟨hu, hv, hw, hwB, hf⟩ := h
      have := List.mul_add_lt_sq hu hv
      first | omega | wram_omega
  have hcols := (realizes_forRangeProg hpair (fun d t => by
      rw [checkPairBody, memoryCost_bind']
      exact Nat.le_add_right 1 _)).consequence_valid
    (safe' := fun w ((d, u), count) s => count = d.size ∧ u < d.size ∧
      Fits w (sepWorkspace d.size + 1) ∧ Fits w (ekBound (d.size + d.size + 2) (d.size + 1)) ∧
      sepWorkspace d.size < s.frontier)
    fun _ _ _ _ _ _ ⟨hcount, hu, hw, hwB, hf⟩ =>
      forRangeSafe_of_frontier fun _ hv _ hle => ⟨hu, hcount ▸ hv, hw, hwB, hf.trans_le hle⟩
  have hrow : Realizes .exact checkRowBody WordEncoding.encode WordEncoding.encode
      (fun w (d, u) s => u < d.size ∧ Fits w (sepWorkspace d.size + 1) ∧
        Fits w (ekBound (d.size + d.size + 2) (d.size + 1)) ∧ sepWorkspace d.size < s.frontier)
      (fun _ _ => 0) := by
    unfold checkRowBody
    realize [hcols]
    all_goals
      obtain ⟨hu, hw, hwB, hf⟩ := h
      omega
  exact (realizes_forRangeProg hrow (fun _ _ => by prog_cost [checkRowBody])).consequence_valid
    fun _ _ _ _ _ _ ⟨hcount, hw, hwB, hf⟩ =>
      forRangeSafe_of_frontier fun _ hu _ hle => ⟨hcount ▸ hu, hw, hwB, hf.trans_le hle⟩

private theorem vertexConnectivityProg_realizes :
    Realizes .exact vertexConnectivityProg WordEncoding.encode WordEncoding.encode
      (fun w _ st => Fits w (ekBound (st.mem 1 + st.mem 1 + 2) (st.mem 1 + 1)) ∧
        sepMatBase (st.mem 1) < st.frontier)
      (fun _ _ => 0) := by
  have hmain : Realizes .exact vertexConnectivityMain WordEncoding.encode WordEncoding.encode
      (fun w d s => Fits w (ekBound (d.size + d.size + 2) (d.size + 1)) ∧
        sepMatBase d.size < s.frontier) (fun _ _ => 0) := by
    unfold vertexConnectivityMain
    realize [realizes_checkRows]
    all_goals
      obtain ⟨hb, hf⟩ := h
      have hw := sepWorkspace_succ_fits hb
      first | omega | wram_omega
  unfold vertexConnectivityProg
  realize [hmain]
  all_goals
    have hw := sepWorkspace_succ_fits h.1
    wram_omega

private def graphStored {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Memory.State) : Prop :=
  ∀ u v : Fin n, s.mem (vertexAdjAddr n u.val v.val) = if G.Adj u v then 1 else 0

private abbrev maskRegion (n : ℕ) : Set ℕ := Set.Ico 2 (2 + 3 * n)

private abbrev checkRegion (n : ℕ) : Set ℕ :=
  maskRegion n ∪ Set.Icc (sepMatBase n) (sepWorkspace n)

attribute [local region_simps] maskRegion checkRegion Set.mem_Icc

private abbrev checkReady {n : ℕ} (w : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Memory.State) : Prop :=
  Memory.WellFormed w s ∧ sepWorkspace n < s.frontier ∧ graphStored G s

private theorem checkReady_of_frame {n w : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s t : Memory.State} {S : Set ℕ} (hs : checkReady w G s) (ht : Memory.WellFormed w t)
    (hm : Memory.Modifies S s t) (hsub : S ⊆ checkRegion n) : checkReady w G t := by
  refine ⟨ht, hs.2.1.trans_le hm.1, ?_⟩
  intro u v
  have hf := hs.2.1
  have := List.mul_add_lt_sq u.isLt v.isLt
  exact ((hm.mono hsub).2 _ (by wram_omega) (by region_omega)).trans (hs.2.2 u v)

private theorem checkReady_after {n w c : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s : Memory.State} {α : Type} {p : Memory.Prog α} {Q : α → Memory.State → Prop}
    (hs : checkReady w G s) (h : Memory.FramedTriple w s p c (checkRegion n) Q) :
    Memory.FramedTriple w s p c (checkRegion n) fun r t => checkReady w G t ∧ Q r t := by
  obtain ⟨hv, hc, hm, hq⟩ := framedTriple_iff_realization.mp h
  exact framedTriple_iff_realization.mpr
    ⟨hv, hc, hm, checkReady_of_frame hs (wellFormed_clientState hs.1 hv) hm subset_rfl, hq⟩

private theorem copyNeighborMask_framed {n w dst : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {s : Memory.State} (u : Fin n) (hs : checkReady w G s)
    (hdst : dst + n ≤ 2 + 3 * n) :
    Memory.FramedTriple w s (Memory.copy (vertexAdjAddr n u.val 0) dst n) (2 * n)
      (Set.Ico dst (dst + n)) fun () t =>
        ∀ x : Fin n, t.mem (dst + x.val) = if vget (neighborMask G u) x then 1 else 0 := by
  have hf := hs.2.1
  have hsrc := rowEnd_le u.isLt
  refine .copy (Or.inr (by wram_omega)) (by wram_omega) (by wram_omega)
    (fun i _ => hs.1.mem_fits _) ?_
  intro x
  change ArrayCopy.copyPrefix s.mem (vertexAdjAddr n u.val 0) dst n (dst + x.val) = _
  rw [ArrayCopy.copyPrefix_read x.isLt]
  simpa only [vertexAdjAddr, Nat.add_zero, neighborMask, vget, Vector.getElem_ofFn,
    decide_eq_true_eq] using hs.2.2 u x

private theorem writeMasks_framed {n w : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s : Memory.State} (u v : Fin n) (hs : checkReady w G s) :
    Memory.FramedTriple w s (writeMasks ⟨n, u.val, v.val⟩) (maskBudget n)
      (maskRegion n) fun () t =>
        (∀ x : Fin n, t.mem (2 + x.val) = if vget (terminalMask u v) x then 1 else 0) ∧
        (∀ x : Fin n, t.mem (2 + n + x.val) = if vget (neighborMask G u) x then 1 else 0) ∧
        (∀ x : Fin n, t.mem (2 + 2 * n + x.val) = if vget (neighborMask G v) x then 1 else 0) := by
  have hf := hs.2.1
  have hw := hs.1.frontier_fits.of_le (Nat.succ_le_of_lt hs.2.1)
  have hOne : Fits w 1 := by wram_omega
  rw [writeMasks]
  refine (fillConstProg_spec hs.1 (fits_zero w) (by wram_omega) (by wram_omega)).call
    (by region_omega) fun () t ⟨hfr, htw, hz⟩ hfm => ?_
  have hul := u.isLt
  have hvl := v.isLt
  have hu : 2 + u.val ∈ maskRegion n := by region_omega
  have hv : 2 + v.val ∈ maskRegion n := by region_omega
  refine .write_bind_of_mem (by wram_omega [u.isLt]) hOne hu ?_
  refine .write_bind_of_mem (by wram_omega [v.isLt]) hOne hv ?_
  let tZ : Memory.State :=
    ⟨Function.update (Function.update t.mem (2 + u.val) 1) (2 + v.val) 1, t.frontier⟩
  have hZu := (Memory.Modifies.write t (2 + u.val) 1).mono (Set.singleton_subset_iff.mpr hu)
  have hZv := (Memory.Modifies.write ⟨Function.update t.mem (2 + u.val) 1, t.frontier⟩
    (2 + v.val) 1).mono (Set.singleton_subset_iff.mpr hv)
  have hZfr : Memory.Modifies (maskRegion n) s tZ :=
    ((hfm.mono (by region_omega)).trans hZu).trans hZv
  have hZReady :=
    checkReady_of_frame hs ((htw.write _ hOne).write _ hOne) hZfr Set.subset_union_left
  have hZ (x : Fin n) :
      tZ.mem (2 + x.val) = if vget (terminalMask u v) x then 1 else 0 := by
    by_cases hxu : x.val = u.val <;> by_cases hxv : x.val = v.val <;>
      simp [tZ, Function.update_apply, terminalMask, vget, Fin.ext_iff, hxu, hxv, hz _ x.isLt]
  refine ((copyNeighborMask_framed (dst := 2 + n) u hZReady (by omega)).wellFormed
    hZReady.1).call (by region_omega) fun () tA ⟨hA, hAw⟩ hAf => ?_
  have hAReady := checkReady_of_frame hZReady hAw hAf
    (Set.Subset.trans (by region_omega : Set.Ico (2 + n) (2 + n + n) ⊆ maskRegion n)
      Set.subset_union_left)
  refine (copyNeighborMask_framed (dst := 2 + 2 * n) v hAReady (by omega)).call
    (by region_omega) fun () tB hB hBf => .pure (c := 0) ⟨?_, ?_, hB⟩
  · intro x
    have hx := x.isLt
    exact (hBf.2 _ (by wram_omega [hAReady.2.1]) (by region_omega)).trans
      ((hAf.2 _ (by wram_omega [hZReady.2.1]) (by region_omega)).trans (hZ x))
  · intro x
    have hx := x.isLt
    exact (hBf.2 _ (by wram_omega [hAReady.2.1]) (by region_omega)).trans (hA x)

private abbrev pairPass {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (u v : Fin n) : Prop :=
  u < v → ¬ G.Adj u v →
    k ≤ (minSeparator G (terminalMask u v) (neighborMask G u) (neighborMask G v)).sep.length

private abbrev flagInv (n : ℕ) (s t : Memory.State) (P : Prop) : Prop :=
  t.mem (sepWorkspace n) ≤ 1 ∧
    (t.mem (sepWorkspace n) = 1 ↔ s.mem (sepWorkspace n) = 1 ∧ P)

private theorem checkPair_framed {n k w : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s : Memory.State} (u v : Fin n) (hs : checkReady w G s)
    (hwB : Fits w (ekBound (n + n + 2) (n + 1))) (hflag : s.mem (sepWorkspace n) ≤ 1) :
    Memory.FramedTriple w s (checkPairBody ((⟨n, k⟩, u.val), v.val)) (checkPairBudget n)
      (checkRegion n) fun () t => checkReady w G t ∧ flagInv n s t (pairPass G k u v) := by
  have hf := hs.2.1
  have ha := List.mul_add_lt_sq u.isLt v.isLt
  apply checkReady_after hs
  rw [checkPairBody]
  refine Memory.FramedTriple.read_bind (by wram_omega) ?_
  rw [hs.2.2 u v]
  have hcond : (u.val < v.val ∧ (if G.Adj u v then 1 else 0) = 0) ↔
      u < v ∧ ¬ G.Adj u v := by
    change (_ ∧ _) ↔ u.val < v.val ∧ _
    by_cases h : G.Adj u v <;> simp [h]
  by_cases htest : u < v ∧ ¬ G.Adj u v
  · rw [ite_eq_left (hcond.mpr htest)]
    have hm := writeMasks_framed u v hs
    have hm' := checkReady_after hs (hm.frame_mono Set.subset_union_left)
    obtain ⟨_, t, -, ht, hmEq, hframe, hZ, hA, hB⟩ := hm.exists_eq
    have htReady : checkReady w G t := ht ▸ (framedTriple_iff_realization.mp hm').2.2.2.1
    refine hmEq.call_eq Set.subset_union_left ?_
    have hmaskFlag : t.mem (sepWorkspace n) = s.mem (sepWorkspace n) :=
      hframe.mem_eq_of_not_mem (by wram_omega) (by region_omega)
    have hsep := sepInPlace_framed G (terminalMask u v) (neighborMask G u) (neighborMask G v)
      htReady.1 htReady.2.1.le hwB hZ hA hB htReady.2.2
    refine hsep.call (fun _ ha => Or.inr ⟨ha.1, ha.2.le⟩)
      fun r t' ⟨S, hmin, hsize, _, _⟩ hmod => ?_
    have he : r = (minSeparator G (terminalMask u v) (neighborMask G u)
        (neighborMask G v)).sep.length :=
      hsize.trans ((separatorOfCut_length_sep_eq_cutCapacity hmin).trans
        (minSeparator_length_sep_eq_cutCapacity hmin).symm)
    have hsame := hmod.mem_eq_of_not_mem htReady.2.1 (by simp : sepWorkspace n ∉
      Set.Ico (sepMatBase n) (sepWorkspace n))
    have hlt := htReady.2.1.trans_le hmod.1
    by_cases h : r < k
    · rw [ite_eq_left h]
      refine Memory.FramedTriple.write hlt (fits_zero w) (by region_omega) ?_
      simp only [flagInv, Function.update_self, Nat.zero_le, true_and, Nat.zero_ne_one, false_iff]
      exact fun hgood => (Nat.not_le_of_gt (he ▸ h)) (hgood.2 htest.1 htest.2)
    · rw [ite_eq_right h]
      refine Memory.FramedTriple.pure ?_
      have hpass : pairPass G k u v := fun _ _ => he ▸ Nat.le_of_not_gt h
      change t'.mem (sepWorkspace n) ≤ 1 ∧
        (t'.mem (sepWorkspace n) = 1 ↔ s.mem (sepWorkspace n) = 1 ∧ pairPass G k u v)
      rw [hsame, hmaskFlag]
      exact ⟨hflag, (and_iff_left hpass).symm⟩
  · rw [ite_eq_right (mt hcond.mp htest)]
    refine Memory.FramedTriple.pure ⟨hflag, ?_⟩
    exact ⟨fun h => ⟨h, fun hlt hnadj => (htest ⟨hlt, hnadj⟩).elim⟩, And.left⟩

private theorem flagInv_step {n : ℕ} {s t t' : Memory.State} {P Q R : Prop}
    (hP : flagInv n s t P) (hQ : flagInv n t t' Q) (hR : R ↔ P ∧ Q) :
    flagInv n s t' R := by
  refine ⟨hQ.1, ?_⟩
  rw [hQ.2, hP.2, hR, and_assoc]

private theorem checkRow_framed {n k w : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s : Memory.State} (u : Fin n) (hs : checkReady w G s)
    (hwB : Fits w (ekBound (n + n + 2) (n + 1))) (hflag : s.mem (sepWorkspace n) ≤ 1) :
    Memory.FramedTriple w s (checkRowBody (⟨n, k⟩, u.val)) (checkRowBudget n)
      (checkRegion n) fun () t => checkReady w G t ∧ flagInv n s t (∀ v, pairPass G k u v) := by
  have hf := hs.2.1
  rw [checkRowBody]
  refine Memory.FramedTriple.read_bind (by omega : 0 < s.frontier) ?_
  refine forRangeProg_framed_triple
    (fun j t => checkReady w G t ∧
      flagInv n s t (∀ v : Fin n, v.val < j → pairPass G k u v))
    ⟨hs, hflag, by simp⟩ ?_ ?_
  · intro j hj t ⟨ht, hf⟩ _
    exact (checkPair_framed (k := k) u ⟨j, hj⟩ ht hwB hf.1).mono le_rfl
      fun () _ ⟨hr, hstep⟩ =>
        ⟨hr, flagInv_step hf hstep (Fin.forall_val_lt_succ hj)⟩
  · intro t ⟨ht, hbound, hf⟩ _
    exact ⟨ht, hbound, hf.trans (and_congr_right fun _ =>
      ⟨fun h v => h v v.isLt, fun h v _ => h v⟩)⟩

private theorem checkRows_framed {n k w : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s : Memory.State} (hs : checkReady w G s)
    (hwB : Fits w (ekBound (n + n + 2) (n + 1))) (hflag : s.mem (sepWorkspace n) ≤ 1) :
    Memory.FramedTriple w s (forRangeProg checkRowBody ⟨n, k⟩ n) (checkRowBudget n * n)
      (checkRegion n) fun () t => checkReady w G t ∧ flagInv n s t (∀ u v, pairPass G k u v) := by
  refine forRangeProg_framed_triple
    (fun i t => checkReady w G t ∧
      flagInv n s t (∀ u : Fin n, u.val < i → ∀ v, pairPass G k u v))
    ⟨hs, hflag, by simp⟩ ?_ ?_
  · intro i hi t ⟨ht, hf⟩ _
    exact (checkRow_framed (k := k) ⟨i, hi⟩ ht hwB hf.1).mono le_rfl
      fun () _ ⟨hr, hstep⟩ =>
        ⟨hr, flagInv_step hf hstep (Fin.forall_val_lt_succ hi)⟩
  · intro t ⟨ht, hbound, hf⟩ _
    exact ⟨ht, hbound, hf.trans (and_congr_right fun _ =>
      ⟨fun h u => h u u.isLt, fun h u _ => h u⟩)⟩

private theorem vertexConnectivityProg_framed {n k w : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hwB : Fits w (ekBound (n + n + 2) (n + 1))) (hk : Fits w k) :
    let s := Memory.State.init (encodeVertexConnectivityInput G k)
    Memory.FramedTriple w s (vertexConnectivityProg ()) (connectivityBudget n)
      (checkRegion n) fun r _ => r ≤ 1 ∧ (r = 1 ↔ IsVertexConnected G k) := by
  set s := Memory.State.init (encodeVertexConnectivityInput G k)
  have hw := sepWorkspace_succ_fits hwB
  have hfr : s.frontier = sepMatBase n + 1 := by
    simp only [s, Memory.State.init, length_connectivityInput]
  have h1 : s.mem 1 = n := by simp [s, Memory.State.init, encodeVertexConnectivityInput]
  have hK : s.mem (sepMatBase n) = k := connectivityInput_mem_k G k
  have hwf := Memory.wellFormed_init (connectivityInput_fits G hw hk)
    (show Fits w s.frontier from hfr.symm ▸ hw.of_le (by wram_omega))
  rw [vertexConnectivityProg]
  refine Memory.FramedTriple.read_bind (by wram_omega) ?_
  rw [h1]
  refine Memory.FramedTriple.read_bind (by omega) ?_
  rw [hK, vertexConnectivityMain]
  by_cases hkn : k < n
  · rw [ite_eq_left hkn]
    have hnew : s.frontier + (sepWorkspace n - sepMatBase n) = sepWorkspace n + 1 := by
      rw [hfr]
      have : sepMatBase n ≤ sepWorkspace n := by wram_omega
      omega
    have hfits : Fits w (s.frontier + (sepWorkspace n - sepMatBase n)) := hnew.symm ▸ hw
    refine Memory.FramedTriple.allocDirty_bind hfits ?_
    let a : Memory.State := ⟨s.mem, s.frontier + (sepWorkspace n - sepMatBase n)⟩
    have ha : sepWorkspace n < a.frontier := by
      change sepWorkspace n < s.frontier + (sepWorkspace n - sepMatBase n)
      omega
    have hwfa : Memory.WellFormed w a := hwf.step (o := .allocDirty _) hfits
    have hword : Fits w 1 := by wram_omega
    refine Memory.FramedTriple.write_bind_of_mem ha hword (by region_omega) ?_
    let t : Memory.State := ⟨Function.update a.mem (sepWorkspace n) 1, a.frontier⟩
    have ht : checkReady w G t := by
      refine ⟨hwfa.step (o := .write _ _) ⟨ha, hword⟩, ha, ?_⟩
      intro u v
      have hidx := List.mul_add_lt_sq u.isLt v.isLt
      change Function.update s.mem (sepWorkspace n) 1 (vertexAdjAddr n u.val v.val) = _
      rw [Function.update_of_ne (by wram_omega), connectivityInput_mem_edge G k u v]
    have hflag : t.mem (sepWorkspace n) = 1 := Function.update_self _ _ _
    refine (checkRows_framed (k := k) ht hwB hflag.le).call subset_rfl
      fun () t' ⟨hr, hbound, hall⟩ _ => ?_
    refine Memory.FramedTriple.read hr.2.1 ⟨hbound, hall.trans ?_⟩
    rw [hflag, and_iff_right rfl, isVertexConnected_iff_forall_nonadjacent_minSeparator,
      and_iff_right hkn]
  · rw [ite_eq_right hkn]
    refine Memory.FramedTriple.pure ⟨by omega, ?_⟩
    rw [isVertexConnected_iff_forall_nonadjacent_minSeparator]
    simp only [Nat.zero_ne_one, hkn, false_and]

private theorem connectivityBudget_le (n : ℕ) :
    connectivityBudget n ≤ 5216 * (n + 1) ^ 7 := by
  let x := n + 1
  have hx : 1 ≤ x := by omega
  have hn : n ≤ x := by omega
  have hx5 : x ≤ x ^ 5 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hx (by decide : 1 ≤ 5)
  have hp : checkPairBudget n ≤ 5209 * x ^ 5 := by
    have hs : sepInPlaceCost n ≤ 5200 * x ^ 5 := sepInPlaceCost_le n
    have := Nat.one_le_pow 5 x hx
    dsimp only [checkPairBudget, maskBudget]
    omega
  have hrow : checkRowBudget n ≤ 5210 * x ^ 6 := calc
    _ ≤ (5209 * x ^ 5) * x + 1 := Nat.add_le_add_right (Nat.mul_le_mul hp hn) _
    _ ≤ _ := by
      rw [show 5209 * x ^ 5 * x = 5209 * x ^ 6 by ring]
      have := Nat.one_le_pow 6 x hx
      omega
  have hrows := Nat.mul_le_mul hrow hn
  rw [show 5210 * x ^ 6 * x = 5210 * x ^ 7 by ring] at hrows
  have := Nat.one_le_pow 7 x hx
  change connectivityBudget n ≤ 5216 * x ^ 7
  dsimp only [connectivityBudget, connectivityMainBudget]
  omega

/-- One flat program over `Basis.exact` recognizes global `k`-vertex-connectivity on dense
simple graphs. The graph order, address and flow arithmetic fit the indicated word bound, while
the input `k` need only fit one word. The instruction count includes all input reads, mask writes,
separator calls, loop control and the halt. -/
theorem exists_vertexConnectivity_program :
    ∃ (R C : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n w : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ),
        Fits w (ekBound (n + n + 2) (n + 1)) → Fits w k →
        ∃ (res steps : ℕ),
          Executes w prog (State.init (encodeVertexConnectivityInput G k)) res steps ∧
          steps ≤ C * (n + 1) ^ 7 ∧ res ≤ 1 ∧ (res = 1 ↔ IsVertexConnected G k) := by
  obtain ⟨R, C₀, pc, prog, _, _, hprog⟩ :=
    vertexConnectivityProg_realizes.exists_standard_init_program_state_from_words 0
  refine ⟨R, 5217 * C₀ + 1, by omega, prog, ?_⟩
  intro n w G _ k hwB hk
  set words := encodeVertexConnectivityInput G k
  set s := Memory.State.init words
  have h1 : s.mem 1 = n := by simp [s, words, Memory.State.init, encodeVertexConnectivityInput]
  have hfr : sepMatBase n < s.frontier := by
    simp only [s, words, Memory.State.init, length_connectivityInput]
    exact Nat.lt_succ_self _
  have hw := sepWorkspace_succ_fits hwB
  have hlen : Fits w (words.length + 1) := by
    change Fits w ((encodeVertexConnectivityInput G k).length + 1)
    rw [length_connectivityInput]
    wram_omega
  obtain ⟨hv, hc, _, hres⟩ :=
    framedTriple_iff_realization.mp (vertexConnectivityProg_framed G hwB hk)
  obtain ⟨y, steps, hruns, hhalt, _, _, hsteps⟩ :=
    hprog w () words (fun j => Fin.elim0 j) (Nat.zero_le _) hlen (connectivityInput_fits G hw hk)
      ⟨h1.symm ▸ hwB, h1.symm ▸ hfr⟩ hv
  rw [clientResult_width w] at hhalt
  exact ⟨(Memory.spec 0).clientResult s (vertexConnectivityProg ()), steps + 1,
    ⟨⟨pc, y⟩, steps, hruns, hhalt, rfl⟩,
    Internal.step_bound_of_cost_le (Nat.one_le_pow _ _ (by omega))
      (by simpa only [Nat.add_zero] using hsteps) (hc.trans (connectivityBudget_le n))
      (by omega : 5216 + 1 ≤ 5217), hres⟩

end Cslib.Algorithms.WordRAM.EdmondsKarp
