/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.Layout
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith

/-!
# Range copy routine, memory-readiness framing, and adjacency-matrix predicate

This module certifies the low-level `copyRange` `Memory.Prog` routine along with
its frame, admissibility (`MemReady`), cost, and functional specs, plus the `MatrixLoaded`
predicate linking `encodeInput G k` to linear memory.

## Main definitions

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.copyBody`,
  `Cslib.Algorithms.WordRAM.OddCycleTransversal.copyRange`: contiguous slice copy step and loop.
* `Cslib.Algorithms.WordRAM.OddCycleTransversal.MemReady`: well-formed memory frontier invariant.
* `Cslib.Algorithms.WordRAM.OddCycleTransversal.MatrixLoaded`: adjacency-matrix memory invariant.

## Main results

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.copyRange_realizes`: exact-basis realization.
* `Cslib.Algorithms.WordRAM.OddCycleTransversal.copyRange_spec`: functional specification.
* `Cslib.Algorithms.WordRAM.OddCycleTransversal.matrixLoaded_init`: initial-memory invariant.
-/

public section

namespace Cslib.Algorithms.WordRAM.OddCycleTransversal

open SimpleGraph
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-! ### Client reduction and frame helpers for `Memory.Prog` -/

/-- Graph dimension `n` encoded in a `((n, m), k)` step-argument tuple. -/
abbrev GraphStepArgs.n (d : (ℕ × ℕ) × ℕ) : ℕ := d.1.1

/-- Subgraph prefix size `m` encoded in a `((n, m), k)` step-argument tuple. -/
abbrev GraphStepArgs.m (d : (ℕ × ℕ) × ℕ) : ℕ := d.1.2

/-- Current loop index encoded in a `(n, (idx, acc))` step-argument tuple. -/
abbrev LoopAccArgs.idx (d : ℕ × (ℕ × ℕ)) : ℕ := d.2.1

/-- Current accumulator or carry encoded in a `(n, (idx, acc))` step-argument tuple. -/
abbrev LoopAccArgs.acc (d : ℕ × (ℕ × ℕ)) : ℕ := d.2.2

/-! ### Array fill and copy helpers -/

/-- Single step of `copyRange`: copy `src + idx` to `dst + idx`. -/
@[expose] def copyBody : ((ℕ × ℕ) × ℕ) × Unit → Memory.Prog Unit
  | (((src, dst), idx), _) => do
    let v ← Memory.read (src + idx)
    Memory.write (dst + idx) v

/-- Copy `len` contiguous words from `src` to `dst` for `d = ((src, dst), len)`. -/
@[expose] def copyRange (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit :=
  forRangeFoldProg copyBody d.1 d.2 ()

private theorem copyBody_realizes :
    Realizes .exact copyBody WordEncoding.encode WordEncoding.encode
      (fun w (((src, dst), idx), _) _ => Fits w (src + idx) ∧ Fits w (dst + idx))
      (fun _ _ => 0) := by
  unfold copyBody
  realize
  · exact h.1
  · exact h.2

/-- Exact-basis realization certificate for `copyRange`. -/
theorem copyRange_realizes :
    Realizes .exact copyRange (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => let ((src, dst), len) := d; Fits w (src + len) ∧ Fits w (dst + len))
      (fun _ _ => 0) := by
  have hloop := realizes_forRangeFoldProg copyBody_realizes fun ⟨⟨_, _⟩, _⟩ _ =>
    one_le_memoryCost_liftBind _ _ _
  unfold copyRange
  realize [hloop]
  rcases d with ⟨⟨src, dst⟩, len⟩
  dsimp only at h ⊢
  refine forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial fun k hk _ _ _ =>
    ⟨⟨h.1.of_le (Nat.add_le_add_left hk.le _), h.2.of_le (Nat.add_le_add_left hk.le _)⟩, trivial⟩

/-! ### Admissibility (`ValidHistory`) and `memoryCost` bounds -/

/-- Well-formed memory state with allocated workspace `octWorkspace n`. -/
abbrev MemReady (w n : ℕ) (s : Memory.State) : Prop :=
  Memory.WellFormed w s ∧ octWorkspace n ≤ s.frontier

theorem memReady_write {w n : ℕ} {s : Memory.State} (hs : MemReady w n s) (a v : ℕ)
    (hv : Fits w v) : MemReady w n ⟨Function.update s.mem a v, s.frontier⟩ := by
  refine ⟨⟨hs.1.frontier_fits, fun b => ?_⟩, hs.2⟩
  dsimp only
  by_cases hb : b = a
  · subst hb; simpa using hv
  · rw [Function.update_of_ne hb]; exact hs.1.mem_fits b

theorem validHistory_copyRange {w n : ℕ} {d : (ℕ × ℕ) × ℕ} {s : Memory.State}
    (hs : MemReady w n s) (hsrc : let ((src, _), len) := d; src + len ≤ octWorkspace n)
    (hdst : let ((_, dst), len) := d; dst + len ≤ octWorkspace n) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (copyRange d)) := by
  rcases d with ⟨⟨srcB, dstB⟩, len⟩
  unfold copyRange
  refine validHistory_forRangeFoldProg (fun _ _ t => MemReady w n t) hs fun k hk _ t ht => ?_
  dsimp only [copyBody] at hsrc hdst ⊢
  exact ⟨validHistory_read_bind (by have := ht.2; omega)
      (validHistory_write_bind (by have := ht.2; omega) (ht.1.mem_fits _)
        (validHistory_pure _ _ _)),
    memReady_write ht (dstB + k) (t.mem (srcB + k)) (ht.1.mem_fits _)⟩

theorem memoryCost_copyRange_le (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (copyRange d) s ≤ 2 * d.2 := by
  rcases d with ⟨⟨src, dst⟩, len⟩
  unfold copyRange
  refine memoryCost_forRangeFoldProg_le (fun _ _ _ => True) trivial fun k _ _ t _ => ⟨?_, trivial⟩
  prog_cost [copyBody]

/-- `copyRange` preserves `MemReady`. -/
theorem memReady_copyRange {w n : ℕ} {d : (ℕ × ℕ) × ℕ} {s : Memory.State} (hs : MemReady w n s) :
    MemReady w n ((Memory.spec 0).clientState s (copyRange d)) := by
  rcases d with ⟨⟨srcB, dstB⟩, len⟩
  unfold copyRange
  exact forRangeFoldProg_inv (fun _ _ t => MemReady w n t) hs fun k _ _ t ht =>
    memReady_write ht (dstB + k) (t.mem (srcB + k)) (ht.1.mem_fits _)

/-- `copyRange` preserves the memory frontier. -/
theorem frontier_copyRange (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (copyRange d)).frontier = s.frontier := by
  rcases d with ⟨⟨src, dst⟩, len⟩
  unfold copyRange
  exact forRangeFoldProg_inv (fun _ _ t => t.frontier = s.frontier) rfl fun _ _ _ _ ht => ht

theorem preservesAt_copyRange {a : ℕ} {d : (ℕ × ℕ) × ℕ}
    (hout : let ((_, dst), len) := d; a < dst ∨ dst + len ≤ a) :
    PreservesAt a (copyRange d) := by
  rcases d with ⟨⟨src, dst⟩, len⟩
  intro s
  exact forRangeFoldProg_inv (fun _ _ t => t.mem a = s.mem a) rfl (fun k hk _ t ht => by
    dsimp only [copyBody] at hout ⊢
    rw [clientState_bind_read, clientState_write]
    exact (Function.update_of_ne (by omega) _ _).trans ht)

/-- Functional specification of `copyRange`: when `srcB + len ≤ dstB ∨ dstB ≤ srcB`,
copying `len` words from `srcB` to `dstB` writes `s.mem (srcB + i)` to `dstB + i`,
preserves all cells outside `[dstB, dstB + len)`, and preserves `s.frontier`. -/
theorem copyRange_spec {srcB dstB len : ℕ} (hdisj : srcB + len ≤ dstB ∨ dstB ≤ srcB)
    (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (copyRange ((srcB, dstB), len))
    (∀ i < len, s'.mem (dstB + i) = s.mem (srcB + i)) ∧
      (∀ a, (a < dstB ∨ dstB + len ≤ a) → s'.mem a = s.mem a) ∧
      s'.frontier = s.frontier := by
  refine ⟨?_, fun a ha => preservesAt_copyRange ha s, frontier_copyRange _ s⟩
  unfold copyRange
  exact (forRangeFoldProg_inv (body := copyBody) (env := (srcB, dstB)) (n := len) (init := ())
    (s := s)
    (fun k _ t => (∀ i, k ≤ i → i < len → t.mem (srcB + i) = s.mem (srcB + i)) ∧
      (∀ i < k, t.mem (dstB + i) = s.mem (srcB + i)))
    ⟨fun _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    fun k hk _ t ⟨hsrc, hdst⟩ => by
      dsimp only [copyBody]
      rw [clientState_bind_read, clientState_write]
      refine ⟨fun i hik hi => (Function.update_of_ne (by omega) _ _).trans (hsrc i (by omega) hi),
        fun i hi => ?_⟩
      by_cases h : i = k
      · subst h
        simpa using hsrc i le_rfl hk
      · exact (Function.update_of_ne (by omega) _ _).trans (hdst i (by omega))).2

/-- Invariant asserting that row-major adjacency matrix of `G` resides at memory offset `3`. -/
@[expose] def MatrixLoaded {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Memory.State) : Prop :=
  ∀ u v : Fin n, s.mem (3 + u.val * n + v.val) = if G.Adj u v then 1 else 0

/-- `MatrixLoaded` depends only on addresses below `sepBase n`. -/
theorem MatrixLoaded.congr {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s₁ s₂ : Memory.State} (hG : MatrixLoaded G s₁)
    (heq : ∀ a < sepBase n, s₂.mem a = s₁.mem a) : MatrixLoaded G s₂ :=
  fun u v => (heq _ (by dsimp only [sepBase]; nlinarith [u.isLt, v.isLt])).trans (hG u v)

theorem matrixLoaded_init {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    MatrixLoaded G (Memory.State.init (encodeInput G k)) := by
  intro u v
  have hne : 3 + u.val * n + v.val ≠ 0 := by omega
  have hsub : 3 + u.val * n + v.val - 1 = (u.val * n + v.val) + 2 := by omega
  have hlt : u.val * n + v.val < (encodeAdjMatrix G).length := by
    rw [length_encodeAdjMatrix]
    nlinarith [u.isLt, v.isLt]
  change (if 3 + u.val * n + v.val = 0 then (encodeInput G k).length
    else (encodeInput G k).getD (3 + u.val * n + v.val - 1) 0) = _
  rw [ite_eq_right hne, hsub]
  change (encodeAdjMatrix G).getD (u.val * n + v.val) 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    getElem_encodeAdjMatrix]

end Cslib.Algorithms.WordRAM.OddCycleTransversal
