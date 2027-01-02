/-
Copyright (c) 2027 Samuel Schlesinger, Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.UniformVertexSeparator
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import CslibFrontier.Algorithms.Lean.MaxFlow.VertexConnectivity
import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Bounds
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith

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
`0`/`1` adjacency matrix, and the single-word threshold `k` at address `sepMatBase n`. -/
@[expose] def encodeVertexConnectivityInput {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) : List ℕ :=
  n :: (List.replicate (3 * n) 0 ++
    (flattenMatrix (fun u v : Fin n => if G.Adj u v then 1 else 0) ++ [k]))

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

private def writeMasksBody : MaskArgs × ℕ → Memory.Prog Unit
  | (p, x) => do
    let a ← Memory.read (vertexAdjAddr p.size p.left x)
    let b ← Memory.read (vertexAdjAddr p.size p.right x)
    Memory.write (2 + x) (if x = p.left ∨ x = p.right then 1 else 0)
    Memory.write (2 + p.size + x) a
    Memory.write (2 + 2 * p.size + x) b

private def checkPairBody : (CheckArgs × ℕ) × ℕ → Memory.Prog Unit
  | ((d, u), v) => do
    let edge ← Memory.read (vertexAdjAddr d.size u v)
    if u < v ∧ edge = 0 then
      forRangeProg writeMasksBody ⟨d.size, u, v⟩ d.size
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

private abbrev checkPairBudget (n : ℕ) : ℕ := (5 * n + (sepInPlaceCost n + 1)) + 1

private abbrev checkRowBudget (n : ℕ) : ℕ := checkPairBudget n * n + 1

private abbrev connectivityMainBudget (n : ℕ) : ℕ := ((checkRowBudget n * n + 1) + 1) + 1

private abbrev connectivityBudget (n : ℕ) : ℕ := (connectivityMainBudget n + 1) + 1

attribute [local wram_arith] vertexAdjAddr sepWorkspace sepMatBase ekBound

private theorem workspace_fits {n w : ℕ} (h : Fits w (ekBound (n + n + 2) (n + 1))) :
    Fits w (sepWorkspace n + 1) := h.of_le (by
  dsimp only [sepWorkspace, ekBound]
  nlinarith [Nat.zero_le (n * n * n), Nat.zero_le (n * n)])

@[local simp] private theorem length_connectivityInput {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) : (encodeVertexConnectivityInput G k).length = sepMatBase n := by
  simp only [encodeVertexConnectivityInput, List.length_cons, List.length_append,
    List.length_replicate, length_flattenMatrix, List.length_nil, sepMatBase]
  omega

private theorem connectivityInput_fits {n w k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hw : Fits w (sepWorkspace n + 1)) (hk : Fits w k) :
    InputFits w (encodeVertexConnectivityInput G k) := by
  refine ⟨by simpa only [length_connectivityInput] using hw.of_le (by wram_omega), ?_⟩
  intro x hx
  simp only [encodeVertexConnectivityInput, List.mem_cons, List.mem_append,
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
    simp only [encodeVertexConnectivityInput, pre, List.cons_append, List.append_assoc]
  change (Data.init (r := 0) (encodeVertexConnectivityInput G k)).mem (sepMatBase n) = k
  rw [he, ← haddr, ← Nat.add_zero (pre.length + 1), Data.init_mem_append]
  rfl

private theorem connectivityInput_mem_edge {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) (u v : Fin n) :
    (Memory.State.init (encodeVertexConnectivityInput G k)).mem (vertexAdjAddr n u.val v.val) =
      if G.Adj u v then 1 else 0 :=
  (Data.init_mem_slice (r := 0) _ (n :: List.replicate (3 * n) 0)
    (flattenMatrix (fun a b : Fin n => if G.Adj a b then 1 else 0)) [k] rfl
    (i := u.val * n + v.val) (by rw [length_flattenMatrix]; exact List.mul_add_lt_sq u.isLt v.isLt)
    (by simp only [List.length_cons, List.length_replicate, vertexAdjAddr]; omega)).trans
    (getElem_flattenMatrix (fun a b : Fin n => if G.Adj a b then 1 else 0) u v)

private theorem realizes_writeMasks :
    Realizes .exact (fun (p, count) => forRangeProg writeMasksBody p count)
      WordEncoding.encode WordEncoding.encode
      (fun w (p, count) _ => count = p.size ∧ p.left < p.size ∧ p.right < p.size ∧
        Fits w (sepWorkspace p.size + 1)) (fun _ _ => 0) := by
  have hb : Realizes .exact writeMasksBody WordEncoding.encode WordEncoding.encode
      (fun w (p, x) _ => p.left < p.size ∧ p.right < p.size ∧ x < p.size ∧
        Fits w (sepWorkspace p.size + 1)) (fun _ _ => 0) := by
    unfold writeMasksBody
    realize
    all_goals
      obtain ⟨hu, hv, hx, hw⟩ := h
      have := List.mul_add_lt_sq hu hx
      have := List.mul_add_lt_sq hv hx
      wram_omega
  exact realizes_forRangeProg_stateless hb (fun _ _ => by prog_cost [writeMasksBody])
    fun _ _ _ _ _ ⟨hcount, hu, hv, hw⟩ _ hx _ => ⟨hu, hv, hcount ▸ hx, hw⟩

private theorem realizes_checkRows :
    Realizes .exact (fun (d, count) => forRangeProg checkRowBody d count)
      WordEncoding.encode WordEncoding.encode
      (fun w (d, count) _ => count = d.size ∧ Fits w (sepWorkspace d.size + 1) ∧
        Fits w (ekBound (d.size + d.size + 2) (d.size + 1))) (fun _ _ => 0) := by
  have hpair : Realizes .exact checkPairBody WordEncoding.encode WordEncoding.encode
      (fun w ((d, u), v) _ => u < d.size ∧ v < d.size ∧ Fits w (sepWorkspace d.size + 1) ∧
        Fits w (ekBound (d.size + d.size + 2) (d.size + 1))) (fun _ _ => 0) := by
    unfold checkPairBody
    realize [realizes_writeMasks, sepInPlace_realizes]
    all_goals
      obtain ⟨hu, hv, hw, hwB⟩ := h
      have := List.mul_add_lt_sq hu hv
      first | omega | wram_omega
  have hcols := realizes_forRangeProg_stateless (pre := fun w ((d, u), count) _ =>
      count = d.size ∧ u < d.size ∧ Fits w (sepWorkspace d.size + 1) ∧
        Fits w (ekBound (d.size + d.size + 2) (d.size + 1)))
    hpair (fun d t => by
      rw [checkPairBody, memoryCost_bind']
      exact Nat.le_add_right 1 _)
    (fun _ _ _ _ _ ⟨hcount, hu, hw, hwB⟩ _ hv _ => ⟨hu, hcount ▸ hv, hw, hwB⟩)
  refine realizes_forRangeProg_stateless
    (bodySafe := fun w (d, u) _ => u < d.size ∧ Fits w (sepWorkspace d.size + 1) ∧
      Fits w (ekBound (d.size + d.size + 2) (d.size + 1))) ?_
    (fun _ _ => by prog_cost [checkRowBody])
    (fun _ _ _ _ _ ⟨hcount, hw, hwB⟩ _ hu _ => ⟨hcount ▸ hu, hw, hwB⟩)
  unfold checkRowBody
  realize [hcols]
  all_goals
    obtain ⟨hu, hw, hwB⟩ := h
    omega

private theorem vertexConnectivityProg_realizes :
    Realizes .exact vertexConnectivityProg WordEncoding.encode WordEncoding.encode
      (fun w _ st => Fits w (ekBound (st.mem 1 + st.mem 1 + 2) (st.mem 1 + 1)))
      (fun _ _ => 0) := by
  have hmain : Realizes .exact vertexConnectivityMain WordEncoding.encode WordEncoding.encode
      (fun w d _ => Fits w (ekBound (d.size + d.size + 2) (d.size + 1))) (fun _ _ => 0) := by
    unfold vertexConnectivityMain
    realize [realizes_checkRows]
    all_goals
      have hw := workspace_fits h
      first | omega | wram_omega
  unfold vertexConnectivityProg
  realize [hmain]
  all_goals
    have hw := workspace_fits h
    first | exact h | wram_omega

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

private theorem checkReady_after {n w c : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s : Memory.State} {α : Type} {p : Memory.Prog α} {Q : α → Memory.State → Prop}
    (hs : checkReady w G s) (h : Memory.FramedTriple w s p c (checkRegion n) Q) :
    Memory.FramedTriple w s p c (checkRegion n) fun r t => checkReady w G t ∧ Q r t := by
  obtain ⟨hv, hc, hm, hq⟩ := framedTriple_iff_realization.mp h
  refine framedTriple_iff_realization.mpr
    ⟨hv, hc, hm, ⟨wellFormed_clientState hs.1 hv, hs.2.1.trans_le hm.1, ?_⟩, hq⟩
  intro u v
  have hf := hs.2.1
  have := List.mul_add_lt_sq u.isLt v.isLt
  exact (hm.2 _ (by wram_omega) (by region_omega)).trans (hs.2.2 u v)

private theorem writeMasks_framed {n w : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s : Memory.State} (u v : Fin n) (hs : checkReady w G s) :
    Memory.FramedTriple w s (forRangeProg writeMasksBody ⟨n, u.val, v.val⟩ n) (5 * n)
      (maskRegion n) fun () t =>
        (∀ x : Fin n, t.mem (2 + x.val) = if vget (terminalMask u v) x then 1 else 0) ∧
        (∀ x : Fin n, t.mem (2 + n + x.val) = if vget (neighborMask G u) x then 1 else 0) ∧
        (∀ x : Fin n, t.mem (2 + 2 * n + x.val) = if vget (neighborMask G v) x then 1 else 0) := by
  have hw := hs.1.frontier_fits.of_le (Nat.succ_le_of_lt hs.2.1)
  let inv (i : ℕ) (t : Memory.State) :=
    (∀ x : Fin n, x.val < i → t.mem (2 + x.val) = if x = u ∨ x = v then 1 else 0) ∧
    (∀ x : Fin n, x.val < i → t.mem (2 + n + x.val) = if G.Adj u x then 1 else 0) ∧
    (∀ x : Fin n, x.val < i → t.mem (2 + 2 * n + x.val) = if G.Adj v x then 1 else 0)
  refine forRangeProg_framed_triple inv
    ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩ ?_ ?_
  · intro i hi t ht hm
    let x : Fin n := ⟨i, hi⟩
    have hf : sepWorkspace n < t.frontier := hs.2.1.trans_le hm.1
    have hu := List.mul_add_lt_sq u.isLt hi
    have hv := List.mul_add_lt_sq v.isLt hi
    have ha : t.mem (vertexAdjAddr n u.val i) = if G.Adj u x then 1 else 0 :=
      (hm.2 _ (by wram_omega [hs.2.1]) (by region_omega)).trans (hs.2.2 u x)
    have hb : t.mem (vertexAdjAddr n v.val i) = if G.Adj v x then 1 else 0 :=
      (hm.2 _ (by wram_omega [hs.2.1]) (by region_omega)).trans (hs.2.2 v x)
    have hfitA : Fits w (t.mem (vertexAdjAddr n u.val i)) := by rw [ha]; split_ifs <;> wram_omega
    have hfitB : Fits w (t.mem (vertexAdjAddr n v.val i)) := by rw [hb]; split_ifs <;> wram_omega
    have hfitZ : Fits w (if i = u.val ∨ i = v.val then 1 else 0) := by split_ifs <;> wram_omega
    rw [writeMasksBody]
    framed_triple
    obtain ⟨hz, ha', hb'⟩ := ht
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      by_cases h : y = x
      · subst y
        update_simp
        simp only [Fin.ext_iff, x]
      · have hne : y.val ≠ i := fun e => h (Fin.ext e)
        update_simp [y.isLt] using hz y (by omega)
    · intro y hy
      by_cases h : y = x
      · subst y
        update_simp
        exact ha
      · have hne : y.val ≠ i := fun e => h (Fin.ext e)
        update_simp [y.isLt] using ha' y (by omega)
    · intro y hy
      by_cases h : y = x
      · subst y
        update_simp
        exact hb
      · have hne : y.val ≠ i := fun e => h (Fin.ext e)
        update_simp [y.isLt] using hb' y (by omega)
  · intro t ht _
    exact ⟨fun x => by simpa [terminalMask, vget] using ht.1 x x.isLt,
      fun x => by simpa [neighborMask, vget] using ht.2.1 x x.isLt,
      fun x => by simpa [neighborMask, vget] using ht.2.2 x x.isLt⟩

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
  by_cases htest : u < v ∧ ¬ G.Adj u v
  · have ht : u.val < v.val ∧ (if G.Adj u v then 1 else 0) = 0 := by
      exact ⟨htest.1, ite_eq_right htest.2⟩
    rw [ite_eq_left ht]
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
  · have hn : ¬ (u.val < v.val ∧ (if G.Adj u v then 1 else 0) = 0) := by
      rintro ⟨hlt, hz⟩
      exact htest ⟨hlt, fun hadj => by simp only [ite_eq_left hadj, Nat.one_ne_zero] at hz⟩
    rw [ite_eq_right hn]
    refine Memory.FramedTriple.pure ⟨hflag, ?_⟩
    exact ⟨fun h => ⟨h, fun hlt hnadj => (htest ⟨hlt, hnadj⟩).elim⟩, And.left⟩

private theorem forall_lt_succ_fin {n i : ℕ} (hi : i < n) (P : Fin n → Prop) :
    (∀ x : Fin n, x.val < i + 1 → P x) ↔ (∀ x : Fin n, x.val < i → P x) ∧ P ⟨i, hi⟩ := by
  refine ⟨fun h => ⟨fun x hx => h x (by omega), h ⟨i, hi⟩ (Nat.lt_succ_self i)⟩, ?_⟩
  intro ⟨h, hi'⟩ x hx
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hlt | he
  · exact h x hlt
  · exact (show x = (⟨i, hi⟩ : Fin n) from Fin.ext he).symm ▸ hi'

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
        ⟨hr, flagInv_step hf hstep (forall_lt_succ_fin hj (pairPass G k u))⟩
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
        ⟨hr, flagInv_step hf hstep (forall_lt_succ_fin hi fun u => ∀ v, pairPass G k u v)⟩
  · intro t ⟨ht, hbound, hf⟩ _
    exact ⟨ht, hbound, hf.trans (and_congr_right fun _ =>
      ⟨fun h u => h u u.isLt, fun h u _ => h u⟩)⟩

private theorem vertexConnectivityProg_framed {n k w : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hwB : Fits w (ekBound (n + n + 2) (n + 1))) (hk : Fits w k) :
    let s := Memory.State.init (encodeVertexConnectivityInput G k)
    Memory.FramedTriple w s (vertexConnectivityProg ()) (connectivityBudget n)
      (checkRegion n) fun r _ => r ≤ 1 ∧ (r = 1 ↔ IsVertexConnected G k) := by
  set s := Memory.State.init (encodeVertexConnectivityInput G k)
  have hw := workspace_fits hwB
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
    connectivityBudget n ≤ 5214 * (n + 1) ^ 7 := by
  let x := n + 1
  have hx : 1 ≤ x := by omega
  have hn : n ≤ x := by omega
  have hx5 : x ≤ x ^ 5 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hx (by decide : 1 ≤ 5)
  have hp : checkPairBudget n ≤ 5207 * x ^ 5 := by
    have hs : sepInPlaceCost n ≤ 5200 * x ^ 5 := sepInPlaceCost_le n
    dsimp only [checkPairBudget]
    omega
  have hrow : checkRowBudget n ≤ 5208 * x ^ 6 := calc
    _ ≤ (5207 * x ^ 5) * x + 1 := Nat.add_le_add_right (Nat.mul_le_mul hp hn) _
    _ ≤ _ := by
      rw [show 5207 * x ^ 5 * x = 5207 * x ^ 6 by ring]
      have := Nat.one_le_pow 6 x hx
      omega
  have hrows := Nat.mul_le_mul hrow hn
  rw [show 5208 * x ^ 6 * x = 5208 * x ^ 7 by ring] at hrows
  have := Nat.one_le_pow 7 x hx
  change connectivityBudget n ≤ 5214 * x ^ 7
  dsimp only [connectivityBudget, connectivityMainBudget]
  omega

/-- One flat program over `Basis.exact` recognizes global `k`-vertex-connectivity on dense
simple graphs. The graph order, address and flow arithmetic fit the indicated word bound, while
the input `k` need only fit one word. The instruction count includes all input reads, mask writes,
separator calls, loop control and the halt. -/
theorem exists_vertexConnectivity_program :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n w : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ),
        Fits w (ekBound (n + n + 2) (n + 1)) → Fits w k →
        ∃ (y : Data R) (steps res : ℕ),
          Runs w prog (State.init (encodeVertexConnectivityInput G k)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (n + 1) ^ 7 ∧ res ≤ 1 ∧ (res = 1 ↔ IsVertexConnected G k) := by
  obtain ⟨R, C₀, pc, prog, _, _, hprog⟩ :=
    vertexConnectivityProg_realizes.exists_standard_init_program_state_from_words 0
  refine ⟨R, 5215 * C₀ + 1, pc, by omega, prog, ?_⟩
  intro n w G _ k hwB hk
  set words := encodeVertexConnectivityInput G k
  set s := Memory.State.init words
  have h1 : s.mem 1 = n := by simp [s, words, Memory.State.init, encodeVertexConnectivityInput]
  have hw := workspace_fits hwB
  have hlen : Fits w (words.length + 1) := by
    change Fits w ((encodeVertexConnectivityInput G k).length + 1)
    rw [length_connectivityInput]
    wram_omega
  obtain ⟨hv, hc, _, hres⟩ :=
    framedTriple_iff_realization.mp (vertexConnectivityProg_framed G hwB hk)
  obtain ⟨y, steps, hruns, hhalt, _, _, hsteps⟩ :=
    hprog w () words (fun j => Fin.elim0 j) (Nat.zero_le _) hlen (connectivityInput_fits G hw hk)
      (h1.symm ▸ hwB) hv
  rw [clientResult_width w] at hhalt
  exact ⟨y, steps, (Memory.spec 0).clientResult s (vertexConnectivityProg ()), hruns, hhalt,
    Internal.step_bound_of_cost_le (Nat.one_le_pow _ _ (by omega))
      (by simpa only [Nat.add_zero] using hsteps) (hc.trans (connectivityBudget_le n))
      (by omega : 5214 + 1 ≤ 5215), hres⟩

end Cslib.Algorithms.WordRAM.EdmondsKarp
