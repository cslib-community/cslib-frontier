/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.CSP.Model
public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.Scan
public import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Node descriptor framing invariants and generic DP table-fill lemma

This module provides the shared node-descriptor machinery used across all three parallel node
handler modules (`LeafIntro`, `Forget`, and `Join`) as well as `NodeStep`/`Pass`:

* `writeDescProg`: writes a 4-word node descriptor `[bagPtr, bagLen, tblPtr, tblLen]`.
* `FrameOutsideRange`: framing invariant preserving all previously allocated words outside a
  single descriptor slice `[lo, hi)`.
* `NodeDescAt`: semantic invariant tying a 4-word descriptor slot to `bagList S` and
  `dpInstTree counting q cs vars S`.
* `tableFillProg_spec`: generic indexed loop specification used by `introFillProg`,
  `forgetFillProg`, and `joinFillProg`.

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.DescWriteArgs`: arguments for `writeDescProg`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.writeDescProg`: 4-word node descriptor writer.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.NodeDescAt`: descriptor-slot invariant for a subtree.

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.writeDescProg_framed`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.writeDescProg_spec`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.writeDescProg_realizes`: correctness and
  realization of `writeDescProg`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.NodeDescAt.frame`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.NodeDescAt.mono_frontier`: descriptor framing lemmas.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.tableFillProg_spec`: shared DP table-fill lemma.
-/

public section

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open SimpleGraph
open Cslib.Algorithms.Lean.TreeDecomposition
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Descriptor writes, framing invariants, and the four nice-tree node handlers -/

/-- Register arguments for the 4-word node descriptor writer `writeDescProg`. -/
structure DescWriteArgs where
  /-- Base address of the 4-word descriptor slot for the current tree node. -/
  dCur : ℕ
  /-- Base address of the materialized bag slice. -/
  bagPtr : ℕ
  /-- Length of the materialized bag slice. -/
  bagLen : ℕ
  /-- Base address of the DP table slice. -/
  tblPtr : ℕ
  /-- Length of the DP table slice (`q ^ bagLen`). -/
  tblLen : ℕ

/-- Faithful five-word encoding of `DescWriteArgs`. -/
word_enc_structure encDescWriteArgs : DescWriteArgs where
  dCur : wordWords, bagPtr : wordWords, bagLen : wordWords, tblPtr : wordWords, tblLen : wordWords

instance : WordEncoding DescWriteArgs := ⟨5, encDescWriteArgs⟩

/-- Write the 4-word descriptor `[bagPtr, bagLen, tblPtr, tblLen]` at `a.dCur`. -/
def writeDescProg (a : DescWriteArgs) : Memory.Prog Unit := do
  Memory.write a.dCur a.bagPtr
  Memory.write (a.dCur + 1) a.bagLen
  Memory.write (a.dCur + 2) a.tblPtr
  Memory.write (a.dCur + 3) a.tblLen

/-- Framed-triple specification for `writeDescProg`: writes `[bagPtr, bagLen, tblPtr, tblLen]`
into `[a.dCur, a.dCur + 4)` in 4 memory operations without changing the frontier. -/
theorem writeDescProg_framed {w : ℕ} (a : DescWriteArgs) {s : Memory.State}
    (hd : a.dCur + 4 ≤ s.frontier)
    (hbp : Fits w a.bagPtr) (hbl : Fits w a.bagLen)
    (htp : Fits w a.tblPtr) (htl : Fits w a.tblLen) :
    Memory.FramedTriple w s (writeDescProg a) 4 (Set.Ico a.dCur (a.dCur + 4)) fun _ s₁ =>
      s₁.frontier = s.frontier ∧
      s₁.mem a.dCur = a.bagPtr ∧
      s₁.mem (a.dCur + 1) = a.bagLen ∧
      s₁.mem (a.dCur + 2) = a.tblPtr ∧
      s₁.mem (a.dCur + 3) = a.tblLen := by
  unfold writeDescProg
  framed_triple
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := omega) only [Function.update_of_ne, Function.update_self]

/-- Memory validity, descriptor storage, and range-framing spec for `writeDescProg`. -/
theorem writeDescProg_spec {w : ℕ} (a : DescWriteArgs) {s : Memory.State}
    (hd : a.dCur + 4 ≤ s.frontier)
    (hbp : Fits w a.bagPtr) (hbl : Fits w a.bagLen)
    (htp : Fits w a.tblPtr) (htl : Fits w a.tblLen) :
    let s₁ := (Memory.spec 0).clientState s (writeDescProg a)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (writeDescProg a)) ∧
    s₁.frontier = s.frontier ∧
    FrameOutsideRange a.dCur (a.dCur + 4) s s₁ ∧
    s₁.mem a.dCur = a.bagPtr ∧
    s₁.mem (a.dCur + 1) = a.bagLen ∧
    s₁.mem (a.dCur + 2) = a.tblPtr ∧
    s₁.mem (a.dCur + 3) = a.tblLen ∧
    memoryCost (writeDescProg a) s ≤ 4 := by
  obtain ⟨hv, hc, hm, hfr, h0, h1, h2, h3⟩ :=
    framedTriple_iff_realization.mp (writeDescProg_framed a hd hbp hbl htp htl)
  exact ⟨hv, hfr, ⟨hm.1, fun x hx hout => hm.2 x hx (by simp; omega)⟩, h0, h1, h2, h3, hc⟩

/-- Exact-basis Word-RAM realization certificate for `writeDescProg`. -/
theorem writeDescProg_realizes :
    Realizes .exact writeDescProg WordEncoding.encode WordEncoding.encode
      (fun w a _ => Fits w (a.dCur + 3))
      (fun _ _ => 0) := by
  unfold writeDescProg
  realize
  · exact h.of_le (by omega)
  · exact h.of_le (by omega)
  · exact h

/-- Invariant asserting that descriptor slot `[d, d + 4)` in memory `s` correctly references
the materialized bag and DP table of subtree `S`, both allocated at or above `F_lo`. -/
structure NodeDescAt (F_lo : ℕ) (counting : Bool) (q : ℕ)
    (cs : List (ConstraintTable q)) (vars : List ℕ) (S : NiceTree ℕ) (d : ℕ)
    (s : Memory.State) : Prop where
  /-- Descriptor slot lies strictly below the dynamic allocation threshold `F_lo`. -/
  desc_hi : d + 4 ≤ F_lo
  /-- Materialized bag pointer lies at or above `F_lo`. -/
  bag_lo : F_lo ≤ s.mem d
  /-- Stored bag length equals `(bagList S).length`. -/
  bag_len : s.mem (d + 1) = (bagList S).length
  /-- Materialized bag slice agrees with `bagList S`. -/
  bag_holds : HoldsIn (s.mem d) (bagList S) s
  /-- Materialized DP table pointer lies at or above `F_lo`. -/
  tbl_lo : F_lo ≤ s.mem (d + 2)
  /-- Stored DP table length equals `q ^ (bagList S).length`. -/
  tbl_len : s.mem (d + 3) = q ^ (bagList S).length
  /-- Materialized DP table slice agrees with `dpInstTree counting q cs vars S`. -/
  tbl_holds : HoldsIn (s.mem (d + 2)) (dpInstTree counting q cs vars S) s

/-- Frame `NodeDescAt` across writes strictly restricted to `[lo, hi)` (with `hi ≤ F_lo`). -/
theorem NodeDescAt.frame {F_lo : ℕ} {counting : Bool} {q : ℕ}
    {cs : List (ConstraintTable q)} {vars : List ℕ} {S : NiceTree ℕ} {d lo hi : ℕ}
    {s₀ s₁ : Memory.State} (h : NodeDescAt F_lo counting q cs vars S d s₀)
    (hd : d + 4 ≤ lo ∨ hi ≤ d) (hhi : hi ≤ F_lo)
    (hf : FrameOutsideRange lo hi s₀ s₁) :
    NodeDescAt F_lo counting q cs vars S d s₁ := by
  have hFlo_fr : F_lo ≤ s₀.frontier := by
    have := h.bag_lo; have := h.bag_holds.1; omega
  obtain ⟨hm0, hm1, hm2, hm3⟩ : s₁.mem d = s₀.mem d ∧ s₁.mem (d + 1) = s₀.mem (d + 1) ∧
      s₁.mem (d + 2) = s₀.mem (d + 2) ∧ s₁.mem (d + 3) = s₀.mem (d + 3) := by
    have := h.desc_hi
    refine ⟨hf.2 _ ?_ ?_, hf.2 _ ?_ ?_, hf.2 _ ?_ ?_, hf.2 _ ?_ ?_⟩ <;> omega
  exact
    ⟨h.desc_hi,
     by rw [hm0]; exact h.bag_lo,
     by rw [hm1]; exact h.bag_len,
     by rw [hm0]; exact h.bag_holds.frame_outsideRange (.inr (le_trans hhi h.bag_lo)) hf,
     by rw [hm2]; exact h.tbl_lo,
     by rw [hm3]; exact h.tbl_len,
     by rw [hm2]; exact h.tbl_holds.frame_outsideRange (.inr (le_trans hhi h.tbl_lo)) hf⟩

/-- Lift `NodeDescAt` monotonically across frontier-preserving allocations/writes. -/
theorem NodeDescAt.mono_frontier {F_lo : ℕ} {counting : Bool} {q : ℕ}
    {cs : List (ConstraintTable q)} {vars : List ℕ} {S : NiceTree ℕ} {d : ℕ}
    {s₀ s₁ : Memory.State}
    (h : NodeDescAt F_lo counting q cs vars S d s₀)
    (hp : PreservesBelow s₀.frontier s₀ s₁) :
    NodeDescAt F_lo counting q cs vars S d s₁ :=
  h.frame (.inr le_rfl) (by have := h.desc_hi; omega)
    (FrameOutsideRange.of_preservesBelow d d hp)

/-- Generic invariant-preserving loop specification for filling a contiguous DP table slice
`[tblPtr, tblPtr + tblLen)` in index order `0, 1, ..., tblLen - 1`. -/
theorem tableFillProg_spec {α : Type} {w : ℕ} (step : α × ℕ → Memory.Prog ℕ)
    (a : α) (tblPtr tblLen stepCost : ℕ) (targetTbl : List ℕ) (s : Memory.State)
    (Inv : Memory.State → Prop) (hinv : Inv s)
    (htarget_len : targetTbl.length = tblLen) (htbl_hi : tblPtr + tblLen ≤ s.frontier)
    (hstep : ∀ (k : ℕ) (t : Memory.State), (hk : k < tblLen) →
      let m := tblLen - (k + 1)
      Inv t → t.frontier = s.frontier → PreservesBelow tblPtr s t →
      HoldsIn tblPtr (targetTbl.take m) t →
      let entryVal := targetTbl[m]'(by
        have hm : tblLen - (k + 1) < tblLen := Nat.sub_lt (Nat.zero_lt_of_lt hk) (Nat.succ_pos k)
        simpa only [htarget_len] using hm)
      let t₁ : Memory.State := ⟨Function.update t.mem (tblPtr + m) entryVal, t.frontier⟩
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (step (a, m))) ∧
      (Memory.spec 0).clientState t (step (a, m)) = t₁ ∧
      (Memory.spec 0).clientResult t (step (a, m)) = m + 1 ∧
      Inv t₁ ∧
      memoryCost (step (a, m)) t ≤ stepCost) :
    let prog : Memory.Prog Unit := do let _ ← iterate step a tblLen 0; pure ()
    let s₁ := (Memory.spec 0).clientState s prog
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    s₁.frontier = s.frontier ∧
    PreservesBelow tblPtr s s₁ ∧
    HoldsIn tblPtr targetTbl s₁ ∧
    memoryCost prog s ≤ tblLen * stepCost := by
  obtain ⟨-, hloop⟩ := Memory.FramedTriple.iterate (w := w) (s := s)
    (S := Set.Ico tblPtr (tblPtr + tblLen)) (body := step) (safe := fun _ _ _ => True)
    (d := a) (n := tblLen) (a₀ := 0) (c := stepCost)
    (Q := fun _ t => t.frontier = s.frontier ∧ HoldsIn tblPtr targetTbl t)
    (fun k c t => c = k ∧ Inv t ∧ t.frontier = s.frontier ∧ HoldsIn tblPtr (targetTbl.take k) t)
    ⟨rfl, hinv, rfl, by rw [List.take_zero]; exact HoldsIn.nil (by omega)⟩
    (fun k hk c t ⟨hc, hI, hfr, hh⟩ hmod => ⟨trivial, by
      subst c
      have hm : tblLen - (tblLen - (k + 1) + 1) = k := by omega
      have hp : PreservesBelow tblPtr s t :=
        ⟨by omega, hmod.1, fun x hx => hmod.2 x (by omega) (by region_omega)⟩
      obtain ⟨hv, hst, hres, hI₁, hcost⟩ :=
        hstep (tblLen - (k + 1)) t (by omega) hI hfr hp (by rwa [hm])
      simp only [hm] at hv hst hres hI₁ hcost
      have hk' : k < targetTbl.length := htarget_len ▸ hk
      have htake_len : (targetTbl.take k).length = k := List.length_take_of_le (by omega)
      have hh₁ := holdsIn_append_one (v := targetTbl[k]'hk') hh (by rw [htake_len, hfr]; omega)
      rw [htake_len, ← List.take_succ_eq_append_getElem hk'] at hh₁
      exact framedTriple_iff_realization.mpr ⟨hv, hcost,
        hst ▸ (Memory.Modifies.write t (tblPtr + k) _).mono (by region_omega),
        hres, hst ▸ hI₁, hst ▸ hfr, hst ▸ hh₁⟩⟩)
    fun _ t ⟨_, _, hfr, hh⟩ _ => ⟨hfr, by rwa [List.take_of_length_le htarget_len.le] at hh⟩
  obtain ⟨hv, hc, hm, hfr, hh⟩ := framedTriple_iff_realization.mp
    (Memory.FramedTriple.call (c₂ := 0) hloop subset_rfl
      fun _ _ h _ => Memory.FramedTriple.pure (a := ())
        (Q := fun _ t => t.frontier = s.frontier ∧ HoldsIn tblPtr targetTbl t) h)
  exact ⟨hv, hfr, ⟨by omega, hm.1, fun x hx => hm.2 x (by omega) (by region_omega)⟩, hh,
    (hc.trans (Nat.add_zero _).le).trans_eq (Nat.mul_comm _ _)⟩

end Cslib.Algorithms.WordRAM.TreeDecomposition
