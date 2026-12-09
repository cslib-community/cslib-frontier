/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Program
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# LP-Free SSG Phase 3: Active Reachability and No-Pivot Sign-Magnitude Bareiss

Realizes Phase 3 (`runActiveReachAndBareiss`) of the LP-free permutation-order Simple Stochastic
Game solver over `Cslib.WordRAM.Basis.exact`: builds the sign-magnitude matrix `[2I - A | b]` for
the current random-vertex permutation, computes active reachability via `r` relaxation passes,
zeros inactive rows/columns, and executes `r` columns of no-pivot fraction-free Bareiss
elimination in `O((r + 1) ^ 3)` Word-RAM operations.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset Matrix
open scoped BigOperators Matrix

section WordRAMSolver

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- Single-cell memory update helper for `Memory.State`. -/
abbrev writeMem (s : Memory.State) (a v : ℕ) : Memory.State :=
  { s with mem := Function.update s.mem a v }

/-- Resulting `Memory.State` after running `p` at specification width `0`. -/
abbrev runState {α : Type} (s : Memory.State) (p : Memory.Prog α) : Memory.State :=
  (Memory.spec 0).clientState s p

/-- Return value of running `p` at specification width `0`. -/
abbrev runRes {α : Type} (s : Memory.State) (p : Memory.Prog α) : α :=
  (Memory.spec 0).clientResult s p

/-- Row-major flat index bound for an `r × (r + 1)` augmented matrix. -/
theorem mat_idx_lt {r i j : ℕ} (hi : i < r) (hj : j ≤ r) :
    i * (r + 1) + j < r * (r + 1) := by
  have h1 : (i + 1) * (r + 1) ≤ r * (r + 1) := Nat.mul_le_mul_right (r + 1) hi
  have h2 : i * (r + 1) + (r + 1) = (i + 1) * (r + 1) := by ring
  omega

/-- Convenience monotonicity wrapper for `Fits w` against `memEnd p + 8`. -/
theorem fits_of_memEnd {w : ℕ} {p : SSGParams} {v : ℕ}
    (hw : Fits w (memEnd p + 8)) (hle : v ≤ memEnd p + 8) : Fits w v :=
  hw.of_le hle

/-- Attach the `Memory.Modifies` witness directly to a `FramedTriple` postcondition. -/
theorem framedTriple_and_modifies {α : Type} {w c : ℕ} {s : Memory.State}
    {p : Memory.Prog α} {S : Set ℕ} {Q : α → Memory.State → Prop}
    (hft : Memory.FramedTriple w s p c S Q) :
    Memory.FramedTriple w s p c S fun r s' => Memory.Modifies S s s' ∧ Q r s' := by
  obtain ⟨hv, hc, hm, hq⟩ := framedTriple_iff_realization.mp hft
  exact framedTriple_iff_realization.mpr ⟨hv, hc, hm, hm, hq⟩

/-- Sequence a verified single-word `Memory.read` before a continuation `k`. -/
theorem framedTriple_read_bind {α : Type} {w a v c₂ : ℕ} {s : Memory.State} {S : Set ℕ}
    {k : ℕ → Memory.Prog α} {Q : α → Memory.State → Prop}
    (ha_lt : a < s.frontier) (_ha_fits : Fits w a) (hv : s.mem a = v)
    (hk : Memory.FramedTriple w s (k v) c₂ S Q) :
    Memory.FramedTriple w s (do let x ← Memory.read a; k x) (1 + c₂) S Q := by
  have hr : Memory.FramedTriple w s (Memory.read a) 1 S fun x t => x = v ∧ t = s := by
    framed_triple
  exact Memory.FramedTriple.call hr Set.Subset.rfl fun x t ⟨hx, ht⟩ _ => by
    subst hx; subst ht; exact hk

local macro "ssg_omega" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [pInst, writeMem, runRes, runState, ssgScratch, memEnd,
    metaBase, nextMagBase, nextSignBase, matMagBase, matSignBase, escBase, reachBase, queueBase,
    degBase, stratBase, rankBase, permBase, revEdgeBase, revCurBase, revOffBase, randBase, inEnd,
    avgRAddr, avgLAddr, edgeAddr, offAddr, vtypeAddr] at *
  omega))

local macro "ssg_ft" : tactic => `(tactic| (
  framed_triple
  all_goals try first
    | exact Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩
    | (apply fits_of_memEnd <;> first | assumption | ssg_omega)
    | ssg_omega
    | rfl))

/-! #### Phase 3: Active reachability and no-pivot sign-magnitude Bareiss (`O((r + 1)^3)`) -/

private def zeroRowStep (d : (SSGParams × ℕ) × ℕ) : Memory.Prog ℕ := do
  let p := d.1.1
  let i := d.1.2
  let j := d.2
  let idx := i * (p.r + 1) + j
  Memory.write (matSignBase p + idx) 0
  Memory.write (matMagBase p + idx) 0
  pure (j + 1)

private def decMatEntry (d : SSGParams × ℕ × ℕ) : Memory.Prog Unit := do
  let p := d.1
  let i := d.2.1
  let j := d.2.2
  let idx := i * (p.r + 1) + j
  let s ← Memory.read (matSignBase p + idx)
  let m ← Memory.read (matMagBase p + idx)
  if s = 0 then
    if m = 0 then
      Memory.write (matSignBase p + idx) 1
      Memory.write (matMagBase p + idx) 1
    else
      Memory.write (matMagBase p + idx) (m - 1)
  else
    Memory.write (matMagBase p + idx) (m + 1)

private def maybeDecMat (d : SSGParams × ℕ × ℕ) : Memory.Prog Unit := do
  let p := d.1
  let i := d.2.1
  let rk := d.2.2
  if 0 < rk ∧ rk ≤ p.r then
    decMatEntry (p, i, rk - 1)

private def buildMatRowStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let i := d.2
  let _ ← Memory.read 0
  let _ ← iterate zeroRowStep (p, i) (p.r + 1) 0
  Memory.write (matMagBase p + (i * (p.r + 1) + i)) 2
  let pi ← Memory.read (permBase p + i)
  let u ← Memory.read (randBase p + pi)
  let l ← Memory.read (avgLAddr p u)
  let r' ← Memory.read (avgRAddr p u)
  let rkl ← Memory.read (rankBase p + l)
  let rkr ← Memory.read (rankBase p + r')
  let mutRhs0 := if rkl = p.r + 1 then 1 else 0
  let mutRhs := mutRhs0 + (if rkr = p.r + 1 then 1 else 0)
  Memory.write (matMagBase p + (i * (p.r + 1) + p.r)) mutRhs
  Memory.write (reachBase p + i) (if 0 < mutRhs then 1 else 0)
  maybeDecMat (p, i, rkl)
  maybeDecMat (p, i, rkr)
  pure (i + 1)

private def reachInnerStep (d : (SSGParams × ℕ) × ℕ) : Memory.Prog ℕ := do
  let p := d.1.1
  let i := d.1.2
  let j := d.2
  let s ← Memory.read (matSignBase p + (i * (p.r + 1) + j))
  let m ← Memory.read (matMagBase p + (i * (p.r + 1) + j))
  let rj ← Memory.read (reachBase p + j)
  if s = 1 ∧ 0 < m ∧ rj = 1 then
    Memory.write (reachBase p + i) 1
  pure (j + 1)

private def reachRowStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let i := d.2
  let _ ← Memory.read 0
  let _ ← iterate reachInnerStep (p, i) p.r 0
  pure (i + 1)

private def reachPassStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let t := d.2
  let _ ← Memory.read 0
  let _ ← iterate reachRowStep p p.r 0
  pure (t + 1)

private def zeroInactiveCellStep (d : (SSGParams × ℕ) × ℕ) : Memory.Prog ℕ := do
  let p := d.1.1
  let i := d.1.2
  let j := d.2
  let ri ← Memory.read (reachBase p + i)
  let rj ← if j < p.r then Memory.read (reachBase p + j) else pure 1
  if ri = 0 ∨ rj = 0 then
    let idx := i * (p.r + 1) + j
    Memory.write (matSignBase p + idx) 0
    Memory.write (matMagBase p + idx) (if i = j then 2 else 0)
  pure (j + 1)

private def zeroInactiveRowStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let i := d.2
  let _ ← Memory.read 0
  let _ ← iterate zeroInactiveCellStep (p, i) (p.r + 1) 0
  pure (i + 1)

private def bareissCellStep (d : (SSGParams × ℕ × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let p := d.1.1
  let c := d.1.2.1
  let i := d.1.2.2.1
  let piv := d.1.2.2.2.1
  let det := d.1.2.2.2.2
  let j := d.2
  let idx := i * (p.r + 1) + j
  let sa ← Memory.read (matSignBase p + idx)
  let ma ← Memory.read (matMagBase p + idx)
  if i = c then
    Memory.write (nextSignBase p + idx) sa
    Memory.write (nextMagBase p + idx) ma
  else
    let sb ← Memory.read (matSignBase p + (i * (p.r + 1) + c))
    let mb ← Memory.read (matMagBase p + (i * (p.r + 1) + c))
    let sc ← Memory.read (matSignBase p + (c * (p.r + 1) + j))
    let mc ← Memory.read (matMagBase p + (c * (p.r + 1) + j))
    let p1 := piv * ma
    let p2 := mb * mc
    let s2 := if sb = sc then 1 else 0
    if sa = s2 then
      let q := (p1 + p2) / det
      Memory.write (nextSignBase p + idx) (if q = 0 then 0 else sa)
      Memory.write (nextMagBase p + idx) q
    else if p2 ≤ p1 then
      let q := (p1 - p2) / det
      Memory.write (nextSignBase p + idx) (if q = 0 then 0 else sa)
      Memory.write (nextMagBase p + idx) q
    else
      let q := (p2 - p1) / det
      Memory.write (nextSignBase p + idx) (if q = 0 then 0 else s2)
      Memory.write (nextMagBase p + idx) q
  pure (j + 1)

private def bareissRowStep (d : (SSGParams × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let p := d.1.1
  let c := d.1.2.1
  let piv := d.1.2.2.1
  let det := d.1.2.2.2
  let i := d.2
  let _ ← Memory.read 0
  let _ ← iterate bareissCellStep (p, c, i, piv, det) (p.r + 1) 0
  pure (i + 1)

private def copyNextStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let k := d.2
  let s ← Memory.read (nextSignBase p + k)
  let m ← Memory.read (nextMagBase p + k)
  Memory.write (matSignBase p + k) s
  Memory.write (matMagBase p + k) m
  pure (k + 1)

private def bareissColStep (d : SSGParams × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := d.1
  let c := d.2.1
  let det := d.2.2
  let piv ← Memory.read (matMagBase p + (c * (p.r + 1) + c))
  let _ ← iterate bareissRowStep (p, c, piv, det) p.r 0
  let _ ← iterate copyNextStep p (p.r * (p.r + 1)) 0
  pure (c + 1, piv)

/-- Phase 3 Word-RAM subroutine: builds `[2I - A | b]`, propagates active reachability,
zeros inactive rows/columns, and runs `r` columns of no-pivot sign-magnitude Bareiss elimination,
returning the final positive pivot determinant. -/
def runActiveReachAndBareiss (p : SSGParams) : Memory.Prog ℕ := do
  let _ ← iterate buildMatRowStep p p.r 0
  let _ ← iterate reachPassStep p p.r 0
  let _ ← iterate zeroInactiveRowStep p p.r 0
  let res ← iterate bareissColStep p p.r (0, 1)
  pure res.2


private theorem realizes_zeroRowStep :
    Realizes .exact zeroRowStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1.1 s ∧ d.1.2 < d.1.1.r ∧ d.2 ≤ d.1.1.r)
      (fun _ _ => 0) := by
  unfold zeroRowStep
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hi, hj⟩ := h
    have hmul := mat_idx_lt hi hj
    exact hw.of_le (by ssg_omega)

private theorem realizes_decMatEntry :
    Realizes .exact decMatEntry WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2.1 < d.1.r ∧ d.2.2 ≤ d.1.r ∧
        s.mem (matMagBase d.1 + (d.2.1 * (d.1.r + 1) + d.2.2)) ≤ 2)
      (fun _ _ => 0) := by
  unfold decMatEntry
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hi, hj, hm⟩ := h
    have hmul := mat_idx_lt hi hj
    first
    | omega
    | exact hw.of_le (by ssg_omega)

private theorem realizes_reachInnerStep :
    Realizes .exact reachInnerStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1.1 s ∧ d.1.2 < d.1.1.r ∧ d.2 < d.1.1.r)
      (fun _ _ => 0) := by
  unfold reachInnerStep
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hi, hj⟩ := h
    have hmul := mat_idx_lt hi (Nat.le_of_lt hj)
    exact hw.of_le (by ssg_omega)

private theorem realizes_zeroInactiveCellStep :
    Realizes .exact zeroInactiveCellStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1.1 s ∧ d.1.2 < d.1.1.r ∧ d.2 ≤ d.1.1.r)
      (fun _ _ => 0) := by
  unfold zeroInactiveCellStep
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hi, hj⟩ := h
    have hmul := mat_idx_lt hi hj
    exact hw.of_le (by ssg_omega)

private theorem realizes_bareissCellStep :
    Realizes .exact bareissCellStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1.1 s ∧
        d.1.2.1 < d.1.1.r ∧ d.1.2.2.1 < d.1.1.r ∧ d.2 ≤ d.1.1.r ∧
        0 < d.1.2.2.2.2 ∧
        d.1.2.2.2.1 ≤ 2 ^ d.1.1.r ∧
        s.mem (matMagBase d.1.1 + (d.1.2.2.1 * (d.1.1.r + 1) + d.2)) ≤ 2 ^ d.1.1.r ∧
        s.mem (matMagBase d.1.1 + (d.1.2.2.1 * (d.1.1.r + 1) + d.1.2.1)) ≤ 2 ^ d.1.1.r ∧
        s.mem (matMagBase d.1.1 + (d.1.2.1 * (d.1.1.r + 1) + d.2)) ≤ 2 ^ d.1.1.r)
      (fun _ _ => 0) := by
  unfold bareissCellStep
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hc, hi, hj, hdet, hpiv, hma, hmb, hmc⟩ := h
    first
    | omega
    | exact hw.of_le (by
        have hmul1 := mat_idx_lt hi hj
        have hmul2 := mat_idx_lt hi (Nat.le_of_lt hc)
        have hmul3 := mat_idx_lt hc hj
        ssg_omega)
    | exact hwpow.of_le (by
        have hpow_sq : 2 ^ d.1.1.r * 2 ^ d.1.1.r = 2 ^ (2 * d.1.1.r) := by
          rw [← pow_add, two_mul]
        have hpow_le : 2 * 2 ^ (2 * d.1.1.r) ≤ 2 ^ (2 * d.1.1.r + 3) := by
          calc 2 * 2 ^ (2 * d.1.1.r) = 2 ^ (2 * d.1.1.r + 1) := by rw [pow_succ, mul_comm]
            _ ≤ 2 ^ (2 * d.1.1.r + 3) := Nat.pow_le_pow_right (by decide) (by omega)
        have hp1 : d.1.2.2.2.1 *
            s.mem (matMagBase d.1.1 + (d.1.2.2.1 * (d.1.1.r + 1) + d.2)) ≤ 2 ^ (2 * d.1.1.r) :=
          (Nat.mul_le_mul hpiv hma).trans_eq hpow_sq
        have hp2 : s.mem (matMagBase d.1.1 + (d.1.2.2.1 * (d.1.1.r + 1) + d.1.2.1)) *
            s.mem (matMagBase d.1.1 + (d.1.2.1 * (d.1.1.r + 1) + d.2)) ≤ 2 ^ (2 * d.1.1.r) :=
          (Nat.mul_le_mul hmb hmc).trans_eq hpow_sq
        omega)

private theorem realizes_copyNextStep :
    Realizes .exact copyNextStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2 < d.1.r * (d.1.r + 1))
      (fun _ _ => 0) := by
  unfold copyNextStep
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hk⟩ := h
    exact hw.of_le (by ssg_omega)

private abbrev ZeroRowSafe (w : ℕ) (d : (SSGParams × ℕ) × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1.1 s ∧ d.1.2 < d.1.1.r ∧ d.2 ≤ d.1.1.r

private abbrev MaybeDecMatSafe (w : ℕ) (d : SSGParams × ℕ × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2.1 < d.1.r ∧
    (0 < d.2.2 → d.2.2 ≤ d.1.r →
      s.mem (matMagBase d.1 + (d.2.1 * (d.1.r + 1) + (d.2.2 - 1))) ≤ 2)

private theorem realizes_maybeDecMat :
    Realizes .exact maybeDecMat WordEncoding.encode WordEncoding.encode
      MaybeDecMatSafe (fun _ _ => 0) := by
  unfold maybeDecMat
  realize [realizes_decMatEntry]
  all_goals
    obtain ⟨hbase, hi, hm⟩ := h
    omega

private def BuildMatRowSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  let p := d.1
  let i := d.2
  let s0 := runState s (iterate zeroRowStep (p, i) (p.r + 1) 0)
  let s1 := writeMem s0 (matMagBase p + (i * (p.r + 1) + i)) 2
  let pi := s1.mem (permBase p + i)
  let u := s1.mem (randBase p + pi)
  let l := s1.mem (avgLAddr p u)
  let r' := s1.mem (avgRAddr p u)
  let rkl := s1.mem (rankBase p + l)
  let rkr := s1.mem (rankBase p + r')
  let mutRhs := (if rkl = p.r + 1 then 1 else 0) + (if rkr = p.r + 1 then 1 else 0)
  let s2 := writeMem (writeMem s1 (matMagBase p + (i * (p.r + 1) + p.r)) mutRhs)
    (reachBase p + i) (if 0 < mutRhs then 1 else 0)
  let s3 := runState s2 (maybeDecMat (p, i, rkl))
  ssgBaseSafe w p s ∧ i < p.r ∧
    iterationSafe zeroRowStep ZeroRowSafe w (p, i) (p.r + 1) 0 s ∧
    pi < p.r ∧ u < p.n ∧ l < p.n ∧ r' < p.n ∧ rkl ≤ p.r + 1 ∧ rkr ≤ p.r + 1 ∧
    MaybeDecMatSafe w (p, i, rkl) s2 ∧ MaybeDecMatSafe w (p, i, rkr) s3

private theorem realizes_buildMatRowStep :
    Realizes .exact buildMatRowStep WordEncoding.encode WordEncoding.encode
      BuildMatRowSafe (fun _ _ => 0) := by
  unfold buildMatRowStep
  realize [realizes_zeroRowStep, realizes_maybeDecMat]
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hi, hzero, hpi, hu, hl, hr', hrkl, hrkr, hm1, hm2⟩ := h
    first
    | omega
    | exact hw.of_le (by
        have hmul_ii := mat_idx_lt hi (Nat.le_of_lt hi)
        have hmul_ir := mat_idx_lt hi le_rfl
        ssg_omega)

private abbrev ReachInnerSafe (w : ℕ) (d : (SSGParams × ℕ) × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1.1 s ∧ d.1.2 < d.1.1.r ∧ d.2 < d.1.1.r

private def ReachRowSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.r ∧
    iterationSafe reachInnerStep ReachInnerSafe w (d.1, d.2) d.1.r 0 s

private theorem realizes_reachRowStep :
    Realizes .exact reachRowStep WordEncoding.encode WordEncoding.encode
      ReachRowSafe (fun _ _ => 0) := by
  unfold reachRowStep
  realize [realizes_reachInnerStep]
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hi, hiter⟩ := h
    first
    | exact iterationSafe_imp hiter (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by ssg_omega)

private def ReachPassSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.r ∧
    iterationSafe reachRowStep ReachRowSafe w d.1 d.1.r 0 s

private theorem realizes_reachPassStep :
    Realizes .exact reachPassStep WordEncoding.encode WordEncoding.encode
      ReachPassSafe (fun _ _ => 0) := by
  unfold reachPassStep
  realize [realizes_reachRowStep]
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, ht, hiter⟩ := h
    first
    | exact iterationSafe_imp hiter (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by ssg_omega)

private abbrev ZeroInactiveCellSafe (w : ℕ) (d : (SSGParams × ℕ) × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1.1 s ∧ d.1.2 < d.1.1.r ∧ d.2 ≤ d.1.1.r

private def ZeroInactiveRowSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.r ∧
    iterationSafe zeroInactiveCellStep ZeroInactiveCellSafe w (d.1, d.2) (d.1.r + 1) 0 s

private theorem realizes_zeroInactiveRowStep :
    Realizes .exact zeroInactiveRowStep WordEncoding.encode WordEncoding.encode
      ZeroInactiveRowSafe (fun _ _ => 0) := by
  unfold zeroInactiveRowStep
  realize [realizes_zeroInactiveCellStep]
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hi, hiter⟩ := h
    first
    | exact iterationSafe_imp hiter (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by ssg_omega)

private abbrev BareissCellSafe (w : ℕ) (d : (SSGParams × ℕ × ℕ × ℕ × ℕ) × ℕ)
    (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1.1 s ∧
    d.1.2.1 < d.1.1.r ∧ d.1.2.2.1 < d.1.1.r ∧ d.2 ≤ d.1.1.r ∧
    0 < d.1.2.2.2.2 ∧
    d.1.2.2.2.1 ≤ 2 ^ d.1.1.r ∧
    s.mem (matMagBase d.1.1 + (d.1.2.2.1 * (d.1.1.r + 1) + d.2)) ≤ 2 ^ d.1.1.r ∧
    s.mem (matMagBase d.1.1 + (d.1.2.2.1 * (d.1.1.r + 1) + d.1.2.1)) ≤ 2 ^ d.1.1.r ∧
    s.mem (matMagBase d.1.1 + (d.1.2.1 * (d.1.1.r + 1) + d.2)) ≤ 2 ^ d.1.1.r

private def BareissRowSafe (w : ℕ) (d : (SSGParams × ℕ × ℕ × ℕ) × ℕ)
    (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1.1 s ∧ d.1.2.1 < d.1.1.r ∧ d.2 < d.1.1.r ∧
    iterationSafe bareissCellStep BareissCellSafe
      w (d.1.1, d.1.2.1, d.2, d.1.2.2.1, d.1.2.2.2) (d.1.1.r + 1) 0 s

private theorem realizes_bareissRowStep :
    Realizes .exact bareissRowStep WordEncoding.encode WordEncoding.encode
      BareissRowSafe (fun _ _ => 0) := by
  unfold bareissRowStep
  realize [realizes_bareissCellStep]
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hc, hi, hiter⟩ := h
    first
    | exact iterationSafe_imp hiter (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by ssg_omega)

private abbrev CopyNextSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.r * (d.1.r + 1)

private def BareissColSafe (w : ℕ) (d : SSGParams × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let p := d.1
  let c := d.2.1
  let det := d.2.2
  let piv := s.mem (matMagBase p + (c * (p.r + 1) + c))
  let s1 := runState s (iterate bareissRowStep (p, c, piv, det) p.r 0)
  ssgBaseSafe w p s ∧ c < p.r ∧
    iterationSafe bareissRowStep BareissRowSafe w (p, c, piv, det) p.r 0 s ∧
    iterationSafe copyNextStep CopyNextSafe w p (p.r * (p.r + 1)) 0 s1

private theorem realizes_bareissColStep :
    Realizes .exact bareissColStep WordEncoding.encode WordEncoding.encode
      BareissColSafe (fun _ _ => 0) := by
  unfold bareissColStep
  realize [realizes_bareissRowStep, realizes_copyNextStep]
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hc, h1, h2⟩ := h
    have hmul := mat_idx_lt hc (Nat.le_of_lt hc)
    first
    | exact iterationSafe_imp h1 (fun _ => rfl) (fun _ _ hx => hx)
    | exact iterationSafe_imp h2 (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by ssg_omega)

/-- Safety precondition for `runActiveReachAndBareiss`. -/
def RunBareissSafe (w : ℕ) (p : SSGParams) (s : Memory.State) : Prop :=
  let s1 := runState s (iterate buildMatRowStep p p.r 0)
  let s2 := runState s1 (iterate reachPassStep p p.r 0)
  let s3 := runState s2 (iterate zeroInactiveRowStep p p.r 0)
  ssgBaseSafe w p s ∧
    iterationSafe buildMatRowStep BuildMatRowSafe w p p.r 0 s ∧
    iterationSafe reachPassStep ReachPassSafe w p p.r 0 s1 ∧
    iterationSafe zeroInactiveRowStep ZeroInactiveRowSafe w p p.r 0 s2 ∧
    iterationSafe bareissColStep BareissColSafe w p p.r (0, 1) s3

/-- `Basis.exact` realization certificate for `runActiveReachAndBareiss`. -/
theorem realizes_runActiveReachAndBareiss :
    Realizes .exact runActiveReachAndBareiss WordEncoding.encode WordEncoding.encode
      RunBareissSafe (fun _ _ => 0) := by
  unfold runActiveReachAndBareiss
  realize [realizes_buildMatRowStep, realizes_reachPassStep, realizes_zeroInactiveRowStep,
    realizes_bareissColStep]
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, h1, h2, h3, h4⟩ := h
    first
    | exact h1
    | exact iterationSafe_imp h2 (fun _ => rfl) (fun _ _ hx => hx)
    | exact iterationSafe_imp h3 (fun _ => rfl) (fun _ _ hx => hx)
    | exact iterationSafe_imp h4 (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by ssg_omega)


/-! ##### Phase 3 (`runActiveReachAndBareiss`) correctness and `O((r + 1)^3)` cost -/

/-- Canonical sign-magnitude representation of an integer `z` (`sg ∈ {0, 1}`, `0` uses `sg = 0`). -/
private def IsCanonSM (sg mg : ℕ) (z : ℤ) : Prop :=
  (sg = 0 ∨ sg = 1) ∧ (sg = 1 → 0 < mg) ∧ decodeSM sg mg = z

private theorem isCanonSM_ofNat (m : ℕ) : IsCanonSM 0 m (m : ℤ) :=
  ⟨Or.inl rfl, fun h => absurd h (by decide), rfl⟩

private theorem isCanonSM_natAbs {sg mg : ℕ} {z : ℤ} (h : IsCanonSM sg mg z) :
    mg = z.natAbs := by
  rcases h with ⟨hsg, _, hdec⟩
  subst hdec
  rcases hsg with rfl | rfl <;> simp [decodeSM]

private theorem isCanonSM_of_nonneg {sg mg : ℕ} {z : ℤ} (h : IsCanonSM sg mg z) (hz : 0 ≤ z) :
    sg = 0 ∧ (mg : ℤ) = z := by
  rcases h with ⟨hsg, hpos, hdec⟩
  rcases hsg with rfl | rfl
  · exact ⟨rfl, by simpa [decodeSM] using hdec⟩
  · have := hpos rfl
    simp only [decodeSM, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hdec
    omega

private theorem isCanonSM_neg_iff {sg mg : ℕ} {z : ℤ} (h : IsCanonSM sg mg z) :
    (sg = 1 ∧ 0 < mg) ↔ z < 0 := by
  rcases h with ⟨hsg, hpos, hdec⟩
  subst hdec
  rcases hsg with rfl | rfl
  · simp [decodeSM]
  · have := hpos rfl
    simp [decodeSM, this]

private theorem signedBareiss_cell_eq {sa ma sb mb sc mc piv det : ℕ} {a b c' : ℤ}
    (ha : IsCanonSM sa ma a) (hb : IsCanonSM sb mb b) (hc : IsCanonSM sc mc c')
    (hdet : 0 < det) (hdvd : (det : ℤ) ∣ ((piv : ℤ) * a - b * c')) :
    let out := signedBareissCell piv det sa ma sb mb sc mc
    IsCanonSM out.1 out.2 (((piv : ℤ) * a - b * c') / (det : ℤ)) := by
  rcases ha with ⟨hsa, _, hda⟩
  rcases hb with ⟨hsb, _, hdb⟩
  rcases hc with ⟨hsc, _, hdc⟩
  subst hda hdb hdc
  obtain ⟨hdec, hsg, hzero⟩ := decodeSM_signedBareissCell hdet hsa hsb hsc hdvd
  exact ⟨hsg, fun h1 => Nat.pos_of_ne_zero fun h0 => by have := hzero h0; omega, hdec⟩


private theorem mmatrix_bareiss_step_eq {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsHalfAvgAbsorbing A) {b : Fin r → ℤ}
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ∑ j : Fin r, A i j + b i ≤ 2)
    {c : ℕ} (hc : c < r) :
    let T := halfAvgSystemTable A b
    let st := Cslib.LinearAlgebra.bareissElimCols T c
    let st' := Cslib.LinearAlgebra.bareissElimCols T (c + 1)
    st'.pivotDet = st.table.entry c c ∧
    (∀ i : Fin r, ∀ j : Fin (r + 1),
      st'.table.entry i.val j.val =
        if i.val = c then st.table.entry i.val j.val
        else (st.table.entry c c * st.table.entry i.val j.val -
          st.table.entry i.val c * st.table.entry c j.val) / st.pivotDet) ∧
    (∀ i : Fin r, i.val ≠ c → ∀ j : Fin (r + 1),
      st.pivotDet ∣ (st.table.entry c c * st.table.entry i.val j.val -
        st.table.entry i.val c * st.table.entry c j.val)) := by
  let T := halfAvgSystemTable A b
  let M := halfAvgSystemMatrix A b
  have hc_le : c ≤ r := Nat.le_of_lt hc
  obtain ⟨hrows_dim, hcols_dim, hrows, _, hpdet, htab⟩ :=
    bareissElimCols_halfAvgSystemTable hA hb0 hb1 hc_le
  have hnb := (mmatrix_bareiss_nopivot_bound hA hb0 hb1).1 c hc_le
  set st := Cslib.LinearAlgebra.bareissElimCols T c
  have hcc_ne : st.table.entry c c ≠ 0 := by
    have : 1 ≤ st.table.entry c c := hnb.2.2.2.2.1 ⟨c, hc⟩ le_rfl; omega
  have hfind : Cslib.LinearAlgebra.findPivotRow st c = some c :=
    findPivotRow_range_eq_some (hrows_dim.symm ▸ hc) hrows hcc_ne
  have hstep : Cslib.LinearAlgebra.bareissElimCols T (c + 1) =
      Cslib.LinearAlgebra.bareissStep st c := by
    simp [Cslib.LinearAlgebra.bareissElimCols, st, List.range_succ]
  dsimp only
  refine ⟨by rw [hstep]; simp [Cslib.LinearAlgebra.bareissStep, hfind]; rfl, fun i j => ?_,
    fun i hi j => ?_⟩
  · rw [hstep]
    simp only [Cslib.LinearAlgebra.bareissStep, hfind]
    rw [Cslib.RowTable.entry_tabulate_of_lt _ (by rw [hrows_dim]; exact i.isLt)
      (by rw [hcols_dim]; exact j.isLt)]
    by_cases hic : i.val = c <;> simp [hic, st, T]
  · let S : Fin c → Fin r := Fin.castLE hc_le
    let C : Fin c → Fin (r + 1) := Fin.castLE (Nat.le_trans hc_le (Nat.le_succ r))
    have hΔ : Matrix.pivotDet M S C ≠ 0 := by
      have h1 : 1 ≤ st.pivotDet := hnb.2.2.1; rw [← hpdet]; omega
    have hΔ' : Matrix.bareissMatrix M S C ⟨c, hc⟩ ⟨c, Nat.lt_succ_of_lt hc⟩ ≠ 0 := by
      rwa [← htab ⟨c, hc⟩ ⟨c, Nat.lt_succ_of_lt hc⟩]
    have hp_notMem : ∀ a : Fin c, S a ≠ ⟨c, hc⟩ := fun a ha => by
      have : a.val = c := by simpa [S] using congrArg Fin.val ha
      omega
    have hi_ne : i ≠ ⟨c, hc⟩ := fun h => hi (congrArg Fin.val h)
    have hmul := (Matrix.pivotDet_mul_bareissMatrix_snoc_int M hΔ hp_notMem
      ⟨c, Nat.lt_succ_of_lt hc⟩ hΔ' i j).2 hi_ne
    rw [← hpdet, ← htab ⟨c, hc⟩ ⟨c, Nat.lt_succ_of_lt hc⟩, ← htab i j,
      ← htab i ⟨c, Nat.lt_succ_of_lt hc⟩, ← htab ⟨c, hc⟩ j] at hmul
    exact ⟨_, hmul.symm⟩

/-- Postcondition of Phase 3 (`runActiveReachAndBareiss`): the final denominator `det` and
sign-magnitude matrix cells match `inst.game.permBareissState π`. -/
structure BareissResultIntact (inst : SSGInstance) (π : Equiv.Perm (Fin inst.game.r))
    (det : ℕ) (s : Memory.State) : Prop where
  /-- Final Bareiss pivot determinant is positive. -/
  det_pos : 0 < det
  /-- Final Bareiss pivot determinant is bounded by `2 ^ r`. -/
  det_le : det ≤ 2 ^ inst.game.r
  /-- Final pivot determinant equals `(permBareissState π).pivotDet`. -/
  det_eq : (det : ℤ) = (inst.game.permBareissState π).pivotDet
  /-- Final RHS column signs are `0` and magnitudes match `permBareissState π`. -/
  rhs_eq : ∀ k : Fin inst.game.r,
    s.mem (matSignBase (pInst inst) + (k.val * (inst.game.r + 1) + inst.game.r)) = 0 ∧
    (s.mem (matMagBase (pInst inst) + (k.val * (inst.game.r + 1) + inst.game.r)) : ℤ) =
      (inst.game.permBareissState π).table.entry k.val inst.game.r
  /-- Final RHS column magnitudes are bounded by `2 ^ r`. -/
  rhs_le : ∀ k : Fin inst.game.r,
    s.mem (matMagBase (pInst inst) + (k.val * (inst.game.r + 1) + inst.game.r)) ≤ 2 ^ inst.game.r

/-- Frame preservation for `BareissResultIntact` across modifications outside `[matSignBase,
  nextSignBase)`. -/
theorem BareissResultIntact.of_modifies {inst : SSGInstance}
    {π : Equiv.Perm (Fin inst.game.r)} {det : ℕ} {S : Set ℕ} {s t : Memory.State}
    (h : BareissResultIntact inst π det s) (hfr : memEnd (pInst inst) ≤ s.frontier)
    (hmod : Memory.Modifies S s t)
    (hdisj : ∀ a ∈ S, a < matSignBase (pInst inst) ∨ nextSignBase (pInst inst) ≤ a) :
    BareissResultIntact inst π det t := by
  have heq : ∀ a, matSignBase (pInst inst) ≤ a → a < nextSignBase (pInst inst) →
      t.mem a = s.mem a := fun a ha1 ha2 =>
    hmod.2 a (by ssg_omega) fun hm => by rcases hdisj a hm with h1 | h2 <;> ssg_omega
  refine ⟨h.det_pos, h.det_le, h.det_eq, fun k => ?_, fun k => ?_⟩
  · have hmul := mat_idx_lt k.isLt le_rfl
    rw [heq _ (by ssg_omega) (by ssg_omega), heq _ (by ssg_omega) (by ssg_omega)]
    exact h.rhs_eq k
  · have hmul := mat_idx_lt k.isLt le_rfl
    rw [heq _ (by ssg_omega) (by ssg_omega)]
    exact h.rhs_le k


private theorem decMatEntry_spec {w : ℕ} {p : SSGParams} {i j : ℕ} {z : ℤ} {s : Memory.State}
    (hbase : ssgBaseSafe w p s) (hi : i < p.r) (hj : j ≤ p.r)
    (hsm : IsCanonSM (s.mem (matSignBase p + (i * (p.r + 1) + j)))
      (s.mem (matMagBase p + (i * (p.r + 1) + j))) z)
    (hm_le : s.mem (matMagBase p + (i * (p.r + 1) + j)) ≤ 2) :
    Memory.FramedTriple w s (decMatEntry (p, i, j)) 4 (Set.Ico (reachBase p) (metaBase p))
      fun _ t =>
        IsCanonSM (t.mem (matSignBase p + (i * (p.r + 1) + j)))
          (t.mem (matMagBase p + (i * (p.r + 1) + j))) (z - 1) ∧
        t.mem (matMagBase p + (i * (p.r + 1) + j)) ≤ 3 ∧
        ∀ a, a ≠ matSignBase p + (i * (p.r + 1) + j) →
          a ≠ matMagBase p + (i * (p.r + 1) + j) → t.mem a = s.mem a := by
  obtain ⟨hw, _, hrn, hsn, hfr⟩ := hbase
  have hmul := mat_idx_lt hi hj
  rcases hsm with ⟨hsg, hpos, hdec⟩
  unfold decMatEntry
  ssg_ft
  · dsimp only
    have hsg_upd : Function.update (Function.update s.mem (matSignBase p + (i * (p.r + 1) + j)) 1)
        (matMagBase p + (i * (p.r + 1) + j)) 1 (matSignBase p + (i * (p.r + 1) + j)) = 1 := by
      rw [Function.update_of_ne (by ssg_omega), Function.update_self]
    refine ⟨⟨Or.inr hsg_upd, fun _ => by rw [Function.update_self]; decide, ?_⟩, ?_,
      fun a ha1 ha2 => ?_⟩
    · rw [hsg_upd, Function.update_self]
      have h0 : s.mem (matSignBase p + (i * (p.r + 1) + j)) = 0 := ‹_›
      have h1 : s.mem (matMagBase p + (i * (p.r + 1) + j)) = 0 := ‹_›
      rw [h0, h1] at hdec
      simp only [decodeSM, ↓reduceIte] at hdec
      rw [← hdec]; decide
    · rw [Function.update_self]; decide
    · rw [Function.update_of_ne ha2, Function.update_of_ne ha1]
  · dsimp only
    have h0 : s.mem (matSignBase p + (i * (p.r + 1) + j)) = 0 := ‹_›
    have h1 : s.mem (matMagBase p + (i * (p.r + 1) + j)) ≠ 0 := ‹_›
    have hsg_upd : Function.update s.mem (matMagBase p + (i * (p.r + 1) + j))
        (s.mem (matMagBase p + (i * (p.r + 1) + j)) - 1)
        (matSignBase p + (i * (p.r + 1) + j)) = 0 := by
      rw [Function.update_of_ne (by ssg_omega), h0]
    refine ⟨⟨Or.inl hsg_upd, fun h => absurd (hsg_upd.symm.trans h) (by decide), ?_⟩, ?_,
      fun a _ ha2 => ?_⟩
    · rw [hsg_upd, Function.update_self]
      rw [h0] at hdec
      simp only [decodeSM, ↓reduceIte] at hdec ⊢
      omega
    · rw [Function.update_self]; omega
    · rw [Function.update_of_ne ha2]
  · dsimp only
    have hsg1 : s.mem (matSignBase p + (i * (p.r + 1) + j)) = 1 := by
      rcases hsg with h0 | h1
      · exact absurd h0 ‹_›
      · exact h1
    have hsg_upd : Function.update s.mem (matMagBase p + (i * (p.r + 1) + j))
        (s.mem (matMagBase p + (i * (p.r + 1) + j)) + 1)
        (matSignBase p + (i * (p.r + 1) + j)) = 1 := by
      rw [Function.update_of_ne (by ssg_omega), hsg1]
    refine ⟨⟨Or.inr hsg_upd, fun _ => by rw [Function.update_self]; omega, ?_⟩,
      ?_, fun a _ ha2 => ?_⟩
    · rw [hsg_upd, Function.update_self]
      rw [hsg1] at hdec
      simp only [decodeSM, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hdec ⊢
      omega
    · rw [Function.update_self]; omega
    · rw [Function.update_of_ne ha2]

private theorem maybeDecMat_spec {w : ℕ} {p : SSGParams} {i rk : ℕ}
    {rowZ : ℕ → ℤ} {s : Memory.State}
    (hbase : ssgBaseSafe w p s) (hi : i < p.r)
    (hrow : ∀ j ≤ p.r, IsCanonSM (s.mem (matSignBase p + (i * (p.r + 1) + j)))
      (s.mem (matMagBase p + (i * (p.r + 1) + j))) (rowZ j))
    (hm_le : 0 < rk → rk ≤ p.r → s.mem (matMagBase p + (i * (p.r + 1) + (rk - 1))) ≤ 2) :
    Memory.FramedTriple w s (maybeDecMat (p, i, rk)) 4 (Set.Ico (reachBase p) (metaBase p))
      fun _ t =>
        (∀ j ≤ p.r, IsCanonSM (t.mem (matSignBase p + (i * (p.r + 1) + j)))
          (t.mem (matMagBase p + (i * (p.r + 1) + j)))
          (rowZ j - if 0 < rk ∧ rk ≤ p.r ∧ j = rk - 1 then 1 else 0)) ∧
        ∀ a, (∀ j ≤ p.r, a ≠ matSignBase p + (i * (p.r + 1) + j) ∧
            a ≠ matMagBase p + (i * (p.r + 1) + j)) → t.mem a = s.mem a := by
  unfold maybeDecMat
  dsimp only
  split_ifs with hcond
  · have hjm : rk - 1 ≤ p.r := by omega
    refine (decMatEntry_spec hbase hi hjm (hrow (rk - 1) hjm)
      (hm_le hcond.1 hcond.2)).mono le_rfl fun _ t ⟨hdec, _, hother⟩ => ⟨fun j hj => ?_, ?_⟩
    · by_cases hjeq : j = rk - 1
      · subst hjeq; rw [ite_eq_left ⟨hcond.1, hcond.2, rfl⟩]; exact hdec
      · rw [ite_eq_right (fun h => hjeq h.2.2), sub_zero]
        have h1 : matSignBase p + (i * (p.r + 1) + j) ≠
            matSignBase p + (i * (p.r + 1) + (rk - 1)) := by omega
        have h2 : matSignBase p + (i * (p.r + 1) + j) ≠
            matMagBase p + (i * (p.r + 1) + (rk - 1)) := by
          have := mat_idx_lt hi hj; have := mat_idx_lt hi hjm; ssg_omega
        have h3 : matMagBase p + (i * (p.r + 1) + j) ≠
            matSignBase p + (i * (p.r + 1) + (rk - 1)) := by
          have := mat_idx_lt hi hj; have := mat_idx_lt hi hjm; ssg_omega
        have h4 : matMagBase p + (i * (p.r + 1) + j) ≠
            matMagBase p + (i * (p.r + 1) + (rk - 1)) := by omega
        rw [hother _ h1 h2, hother _ h3 h4]; exact hrow j hj
    · intro a ha
      exact hother a (ha (rk - 1) hjm).1 (ha (rk - 1) hjm).2
  · exact (Memory.FramedTriple.pure (S := Set.Ico (reachBase p) (metaBase p))
      ⟨fun j hj => by
        rw [ite_eq_right (fun h => hcond ⟨h.1, h.2.1⟩), sub_zero]; exact hrow j hj,
        fun _ _ => rfl⟩).mono (Nat.zero_le _) fun _ _ h => h

private def rawPermEntry (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (i : Fin G.r) (j : Fin (G.r + 1)) : ℤ :=
  if hj : j.val < G.r then halfAvgMMatrix (G.permMatrix π) i ⟨j.val, hj⟩ else G.permRhs π i

private theorem zeroRow_spec {w : ℕ} {p : SSGParams} {i : ℕ} {t : Memory.State}
    (hi : i < p.r) (ht_base : ssgBaseSafe w p t) :
    iterationSafe zeroRowStep ZeroRowSafe w (p, i) (p.r + 1) 0 t ∧
      Memory.FramedTriple w t (iterate zeroRowStep (p, i) (p.r + 1) 0) (2 * (p.r + 1))
        (Set.Ico (reachBase p) (metaBase p))
        fun _ t' =>
          (∀ j ≤ p.r, t'.mem (matSignBase p + (i * (p.r + 1) + j)) = 0 ∧
            t'.mem (matMagBase p + (i * (p.r + 1) + j)) = 0) ∧
          (∀ a, (∀ j ≤ p.r, a ≠ matSignBase p + (i * (p.r + 1) + j) ∧
            a ≠ matMagBase p + (i * (p.r + 1) + j)) → t'.mem a = t.mem a) := by
  have ⟨hw, _, _, _, _⟩ := ht_base
  exact Memory.FramedTriple.iterate (w := w) (s := t) (d := (p, i)) (n := p.r + 1)
    (a₀ := 0) (body := zeroRowStep) (safe := ZeroRowSafe) (c := 2)
    (S := Set.Ico (reachBase p) (metaBase p))
    (Q := fun _ t' =>
      (∀ j ≤ p.r, t'.mem (matSignBase p + (i * (p.r + 1) + j)) = 0 ∧
        t'.mem (matMagBase p + (i * (p.r + 1) + j)) = 0) ∧
      (∀ a, (∀ j ≤ p.r, a ≠ matSignBase p + (i * (p.r + 1) + j) ∧
        a ≠ matMagBase p + (i * (p.r + 1) + j)) → t'.mem a = t.mem a))
    (fun k jj t' => jj = k ∧
      (∀ j < k, t'.mem (matSignBase p + (i * (p.r + 1) + j)) = 0 ∧
        t'.mem (matMagBase p + (i * (p.r + 1) + j)) = 0) ∧
      (∀ a, (∀ j < k, a ≠ matSignBase p + (i * (p.r + 1) + j) ∧
        a ≠ matMagBase p + (i * (p.r + 1) + j)) → t'.mem a = t.mem a))
    ⟨rfl, fun _ h => by omega, fun _ _ => rfl⟩
    (fun k hk jj t' ⟨hjj, hdone, hkeep⟩ hmod' => by
      subst jj
      have ht'_base := ssgBaseSafe_of_modifies ht_base hmod'
      have hfr_t' : memEnd p ≤ t'.frontier := ht'_base.2.2.2.2
      have hmul := mat_idx_lt hi (Nat.le_of_lt_succ hk)
      refine ⟨⟨ht'_base, hi, Nat.le_of_lt_succ hk⟩, ?_⟩
      unfold zeroRowStep
      ssg_ft
      refine ⟨rfl, fun j hj => ?_, fun a ha => ?_⟩
      · dsimp only
        by_cases hjk : j = k
        · subst hjk
          rw [Function.update_of_ne (by ssg_omega), Function.update_self, Function.update_self]
          exact ⟨rfl, rfl⟩
        · have hmul_j := mat_idx_lt hi (by omega : j ≤ p.r)
          rw [Function.update_of_ne (by ssg_omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by ssg_omega)]
          exact hdone j (by omega)
      · dsimp only
        rw [Function.update_of_ne (ha k (by omega)).2,
          Function.update_of_ne (ha k (by omega)).1]
        exact hkeep a fun j hj => ha j (by omega))
    (fun _ t' ⟨_, hdone, hkeep⟩ _ =>
      ⟨fun j hj => hdone j (by omega), fun a ha => hkeep a fun j hj => ha j (by omega)⟩)

private theorem buildMatRowMid_spec {α : Type} {w c₂ i pi u l r' rkl rkr : ℕ} {p : SSGParams}
    {t0 : Memory.State} {k : ℕ → ℕ → Memory.Prog α} {Q : α → Memory.State → Prop}
    (hi : i < p.r) (ht0_base : ssgBaseSafe w p t0)
    (hpi_lt : pi < p.r) (hu_lt : u < p.n) (hl_lt : l < p.n) (hr_lt : r' < p.n)
    (hpi_eq : (writeMem t0 (matMagBase p + (i * (p.r + 1) + i)) 2).mem (permBase p + i) = pi)
    (hu_eq : (writeMem t0 (matMagBase p + (i * (p.r + 1) + i)) 2).mem (randBase p + pi) = u)
    (hl_eq : (writeMem t0 (matMagBase p + (i * (p.r + 1) + i)) 2).mem (avgLAddr p u) = l)
    (hr_eq : (writeMem t0 (matMagBase p + (i * (p.r + 1) + i)) 2).mem (avgRAddr p u) = r')
    (hrkl_eq : (writeMem t0 (matMagBase p + (i * (p.r + 1) + i)) 2).mem (rankBase p + l) = rkl)
    (hrkr_eq : (writeMem t0 (matMagBase p + (i * (p.r + 1) + i)) 2).mem (rankBase p + r') = rkr)
    (hk : Memory.FramedTriple w
      (writeMem
        (writeMem (writeMem t0 (matMagBase p + (i * (p.r + 1) + i)) 2)
          (matMagBase p + (i * (p.r + 1) + p.r))
          ((if rkl = p.r + 1 then 1 else 0) + (if rkr = p.r + 1 then 1 else 0)))
        (reachBase p + i)
        (if 0 < (if rkl = p.r + 1 then 1 else 0) + (if rkr = p.r + 1 then 1 else 0) then 1 else 0))
      (k rkl rkr) c₂ (Set.Ico (reachBase p) (metaBase p)) Q) :
    Memory.FramedTriple w t0 (do
        Memory.write (matMagBase p + (i * (p.r + 1) + i)) 2
        let pi' ← Memory.read (permBase p + i)
        let u' ← Memory.read (randBase p + pi')
        let l' ← Memory.read (avgLAddr p u')
        let r'' ← Memory.read (avgRAddr p u')
        let rkl' ← Memory.read (rankBase p + l')
        let rkr' ← Memory.read (rankBase p + r'')
        let mutRhs0 := if rkl' = p.r + 1 then 1 else 0
        let mutRhs' := mutRhs0 + (if rkr' = p.r + 1 then 1 else 0)
        Memory.write (matMagBase p + (i * (p.r + 1) + p.r)) mutRhs'
        Memory.write (reachBase p + i) (if 0 < mutRhs' then 1 else 0)
        k rkl' rkr') (9 + c₂) (Set.Ico (reachBase p) (metaBase p)) Q := by
  have ⟨hw, _, hrn, hsn, hfr_t0⟩ := ht0_base
  have hmul_ii := mat_idx_lt hi (Nat.le_of_lt hi)
  have hmul_ir := mat_idx_lt hi le_rfl
  let t1 := writeMem t0 (matMagBase p + (i * (p.r + 1) + i)) 2
  have hfr_t1 : memEnd p ≤ t1.frontier := hfr_t0
  have hw1 : Memory.FramedTriple w t0 (Memory.write (matMagBase p + (i * (p.r + 1) + i)) 2) 1
      (Set.Ico (reachBase p) (metaBase p)) fun _ s => s = t1 := by ssg_ft
  refine (Memory.FramedTriple.call (c₂ := 8 + c₂) hw1 Set.Subset.rfl fun _ s hs _ => ?_).mono
    (by omega) fun _ _ h => h
  subst s
  refine (framedTriple_read_bind (by ssg_omega) (hw.of_le (by ssg_omega)) hpi_eq <|
    framedTriple_read_bind (by ssg_omega) (hw.of_le (by ssg_omega)) hu_eq <|
    framedTriple_read_bind (by ssg_omega) (hw.of_le (by ssg_omega)) hl_eq <|
    framedTriple_read_bind (by ssg_omega) (hw.of_le (by ssg_omega)) hr_eq <|
    framedTriple_read_bind (by ssg_omega) (hw.of_le (by ssg_omega)) hrkl_eq <|
    framedTriple_read_bind (c₂ := 2 + c₂) (by ssg_omega) (hw.of_le (by ssg_omega)) hrkr_eq ?_).mono
    (by omega) fun _ _ h => h
  let mutRhs : ℕ := (if rkl = p.r + 1 then 1 else 0) + (if rkr = p.r + 1 then 1 else 0)
  have hmut_le : mutRhs ≤ 2 := by dsimp only [mutRhs]; split_ifs <;> omega
  let t2a := writeMem t1 (matMagBase p + (i * (p.r + 1) + p.r)) mutRhs
  have hfr_t2a : memEnd p ≤ t2a.frontier := hfr_t0
  have hw2 : Memory.FramedTriple w t1 (Memory.write (matMagBase p + (i * (p.r + 1) + p.r)) mutRhs) 1
      (Set.Ico (reachBase p) (metaBase p)) fun _ s => s = t2a := by ssg_ft
  refine (Memory.FramedTriple.call (c₂ := 1 + c₂) hw2 Set.Subset.rfl fun _ s hs _ => ?_).mono
    (by omega) fun _ _ h => h
  subst s
  have hw3 : Memory.FramedTriple w t2a
      (Memory.write (reachBase p + i) (if 0 < mutRhs then 1 else 0)) 1
      (Set.Ico (reachBase p) (metaBase p))
      fun _ s => s = writeMem t2a (reachBase p + i) (if 0 < mutRhs then 1 else 0) := by
    have hbit : (if 0 < mutRhs then 1 else 0) ≤ 1 := by split_ifs <;> decide
    ssg_ft
  refine Memory.FramedTriple.call hw3 Set.Subset.rfl fun _ s hs _ => ?_
  subst s
  exact hk

private theorem buildMatRowPost {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)} {i : ℕ}
    {t t0 t4 : Memory.State} (hi : i < (pInst inst).r)
    (hprev_m : ∀ i' : Fin inst.game.r, i'.val < i → ∀ j : Fin (inst.game.r + 1),
      IsCanonSM (t.mem (matSignBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
        (t.mem (matMagBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
        (rawPermEntry inst.game π i' j))
    (hprev_r : ∀ i' : Fin inst.game.r, i'.val < i →
      t.mem (reachBase (pInst inst) + i'.val) = if 0 < inst.game.permRhs π i' then 1 else 0)
    (ht0_keep : ∀ a, (∀ j ≤ (pInst inst).r,
      a ≠ matSignBase (pInst inst) + (i * ((pInst inst).r + 1) + j) ∧
      a ≠ matMagBase (pInst inst) + (i * ((pInst inst).r + 1) + j)) → t0.mem a = t.mem a)
    (ht4_row : ∀ j ≤ (pInst inst).r,
      let p := pInst inst
      let u := inst.game.randomVertex (π ⟨i, hi⟩)
      let rkl := inst.game.permRank π (inst.game.avgLeft u)
      let rkr := inst.game.permRank π (inst.game.avgRight u)
      let mutRhs : ℕ := (if rkl = p.r + 1 then 1 else 0) + (if rkr = p.r + 1 then 1 else 0)
      let row0 : ℕ → ℤ := fun jj => if jj = i then 2 else if jj = p.r then (mutRhs : ℤ) else 0
      IsCanonSM (t4.mem (matSignBase p + (i * (p.r + 1) + j)))
        (t4.mem (matMagBase p + (i * (p.r + 1) + j)))
        ((row0 j - if 0 < rkl ∧ rkl ≤ p.r ∧ j = rkl - 1 then 1 else 0) -
          if 0 < rkr ∧ rkr ≤ p.r ∧ j = rkr - 1 then 1 else 0))
    (ht4_other : ∀ a, (∀ j ≤ (pInst inst).r,
      a ≠ matSignBase (pInst inst) + (i * ((pInst inst).r + 1) + j) ∧
      a ≠ matMagBase (pInst inst) + (i * ((pInst inst).r + 1) + j)) →
      let p := pInst inst
      let u := inst.game.randomVertex (π ⟨i, hi⟩)
      let rkl := inst.game.permRank π (inst.game.avgLeft u)
      let rkr := inst.game.permRank π (inst.game.avgRight u)
      let mutRhs := (if rkl = p.r + 1 then 1 else 0) + (if rkr = p.r + 1 then 1 else 0)
      let t1 := writeMem t0 (matMagBase p + (i * (p.r + 1) + i)) 2
      let t2 := writeMem (writeMem t1 (matMagBase p + (i * (p.r + 1) + p.r)) mutRhs)
        (reachBase p + i) (if 0 < mutRhs then 1 else 0)
      t4.mem a = t2.mem a) :
    i + 1 = i + 1 ∧
      (∀ i' : Fin inst.game.r, i'.val < i + 1 → ∀ j : Fin (inst.game.r + 1),
        IsCanonSM (t4.mem (matSignBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
          (t4.mem (matMagBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
          (rawPermEntry inst.game π i' j)) ∧
      (∀ i' : Fin inst.game.r, i'.val < i + 1 →
        t4.mem (reachBase (pInst inst) + i'.val) =
          if 0 < inst.game.permRhs π i' then 1 else 0) := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  let iFin : Fin inst.game.r := ⟨i, hi⟩
  let u := inst.game.randomVertex (π iFin)
  let lV := inst.game.avgLeft u
  let rV := inst.game.avgRight u
  let rkl := inst.game.permRank π lV
  let rkr := inst.game.permRank π rV
  let mutRhs := (if rkl = p.r + 1 then 1 else 0) + (if rkr = p.r + 1 then 1 else 0)
  let t1 := writeMem t0 (matMagBase p + (i * (p.r + 1) + i)) 2
  let t2 := writeMem (writeMem t1 (matMagBase p + (i * (p.r + 1) + p.r)) mutRhs)
    (reachBase p + i) (if 0 < mutRhs then 1 else 0)
  have hrow_neq : ∀ (i' : Fin inst.game.r) (j : Fin (inst.game.r + 1)), i'.val ≠ i →
      ∀ j' ≤ p.r, i'.val * (p.r + 1) + j.val ≠ i * (p.r + 1) + j' := fun i' j hne j' hj' heq => by
    have hdiv := congrArg (· / (p.r + 1)) heq
    have h1 : (i'.val * (p.r + 1) + j.val) / (p.r + 1) = i'.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos _),
        Nat.div_eq_of_lt (by have := j.isLt; omega : j.val < p.r + 1), Nat.add_zero]
    have h2 : (i * (p.r + 1) + j') / (p.r + 1) = i := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos _),
        Nat.div_eq_of_lt (by omega : j' < p.r + 1), Nat.add_zero]
    rw [h1, h2] at hdiv; exact hne hdiv
  refine ⟨rfl, fun i' hi' j => ?_, fun i' hi' => ?_⟩
  · by_cases hieq : i'.val = i
    · have hi'_eq : i' = iFin := Fin.ext hieq
      subst hi'_eq
      have hsm := ht4_row j.val (Nat.le_of_lt_succ j.isLt)
      dsimp only at hsm
      have hz_eq : (((if j.val = i then 2 else if j.val = p.r then (mutRhs : ℤ) else 0) -
          if 0 < rkl ∧ rkl ≤ p.r ∧ j.val = rkl - 1 then 1 else 0) -
          if 0 < rkr ∧ rkr ≤ p.r ∧ j.val = rkr - 1 then 1 else 0) =
          rawPermEntry inst.game π iFin j := by
        dsimp only [rawPermEntry]
        by_cases hj : j.val < inst.game.r
        · rw [dite_eq_left hj]
          have h1 : (0 < rkl ∧ rkl ≤ p.r ∧ j.val = rkl - 1) ↔ rkl = j.val + 1 := by omega
          have h2 : (0 < rkr ∧ rkr ≤ p.r ∧ j.val = rkr - 1) ↔ rkr = j.val + 1 := by omega
          simp only [h1, h2, halfAvgMMatrix, SimpleStochasticGame.permMatrix,
            Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
            smul_eq_mul, Fin.ext_iff, iFin, u, lV, rV, rkl, rkr]
          rw [ite_eq_right (by omega : j.val ≠ p.r)]
          split_ifs <;> omega
        · have hjr : j.val = p.r := by have := j.isLt; omega
          rw [dite_eq_right hj, ite_eq_right (by omega : j.val ≠ i), ite_eq_left hjr,
            ite_eq_right (by omega), ite_eq_right (by omega)]
          simp only [mutRhs, SimpleStochasticGame.permRhs, u, lV, rV, rkl, rkr, hpr]
          split_ifs <;> norm_num
      change IsCanonSM (t4.mem (matSignBase p + (i * (p.r + 1) + j.val)))
        (t4.mem (matMagBase p + (i * (p.r + 1) + j.val))) (rawPermEntry inst.game π iFin j)
      rw [← hz_eq]
      exact hsm
    · have h1 := mat_idx_lt (r := p.r) i'.isLt (Nat.le_of_lt_succ j.isLt)
      have hneq_s : ∀ j' ≤ p.r,
          matSignBase p + (i'.val * (p.r + 1) + j.val) ≠ matSignBase p + (i * (p.r + 1) + j') ∧
          matSignBase p + (i'.val * (p.r + 1) + j.val) ≠ matMagBase p + (i * (p.r + 1) + j') :=
        fun j' hj' => by
          have h2 := mat_idx_lt hi hj'; have hne := hrow_neq i' j hieq j' hj'
          exact ⟨by omega, by ssg_omega⟩
      have hneq_m : ∀ j' ≤ p.r,
          matMagBase p + (i'.val * (p.r + 1) + j.val) ≠ matSignBase p + (i * (p.r + 1) + j') ∧
          matMagBase p + (i'.val * (p.r + 1) + j.val) ≠ matMagBase p + (i * (p.r + 1) + j') :=
        fun j' hj' => by
          have h2 := mat_idx_lt hi hj'; have hne := hrow_neq i' j hieq j' hj'
          exact ⟨by ssg_omega, by omega⟩
      change IsCanonSM (t4.mem (matSignBase p + (i'.val * (p.r + 1) + j.val)))
        (t4.mem (matMagBase p + (i'.val * (p.r + 1) + j.val))) (rawPermEntry inst.game π i' j)
      rw [ht4_other _ hneq_s, ht4_other _ hneq_m]
      dsimp only [writeMem]
      rw [Function.update_of_ne (by ssg_omega), Function.update_of_ne (by ssg_omega),
        Function.update_of_ne (by ssg_omega), ht0_keep _ hneq_s,
        Function.update_of_ne (by ssg_omega), Function.update_of_ne (hneq_m p.r le_rfl).2,
        Function.update_of_ne (hneq_m i (Nat.le_of_lt hi)).2, ht0_keep _ hneq_m]
      exact hprev_m i' (by omega) j
  · rw [ht4_other _ fun j' hj' => by
        have := mat_idx_lt hi hj'; have := i'.isLt; constructor <;> ssg_omega]
    dsimp only [writeMem]
    by_cases hieq : i'.val = i
    · have hi'_eq : i' = iFin := Fin.ext hieq
      subst hi'_eq
      rw [Function.update_self]
      have hiff : 0 < mutRhs ↔ 0 < inst.game.permRhs π iFin := by
        simp only [mutRhs, SimpleStochasticGame.permRhs, u, lV, rV, rkl, rkr, hpr]
        split_ifs <;> omega
      change (if 0 < mutRhs then 1 else 0) = if 0 < inst.game.permRhs π iFin then 1 else 0
      simp only [hiff]
    · rw [Function.update_of_ne (by omega),
        Function.update_of_ne (by have := i'.isLt; ssg_omega),
        Function.update_of_ne (by have := i'.isLt; ssg_omega),
        ht0_keep _ fun j' hj' => by
          have := mat_idx_lt hi hj'; have := i'.isLt; constructor <;> ssg_omega]
      exact hprev_r i' (by omega)

private theorem buildMatRowSafe_mk {w : ℕ} {p : SSGParams} {i : ℕ} {s : Memory.State}
    {pi u l r' rkl rkr : ℕ}
    (hbase : ssgBaseSafe w p s) (hi : i < p.r)
    (hzero : iterationSafe zeroRowStep ZeroRowSafe w (p, i) (p.r + 1) 0 s)
    (hpi : (writeMem (runState s (iterate zeroRowStep (p, i) (p.r + 1) 0))
      (matMagBase p + (i * (p.r + 1) + i)) 2).mem (permBase p + i) = pi)
    (hu : (writeMem (runState s (iterate zeroRowStep (p, i) (p.r + 1) 0))
      (matMagBase p + (i * (p.r + 1) + i)) 2).mem (randBase p + pi) = u)
    (hl : (writeMem (runState s (iterate zeroRowStep (p, i) (p.r + 1) 0))
      (matMagBase p + (i * (p.r + 1) + i)) 2).mem (avgLAddr p u) = l)
    (hr' : (writeMem (runState s (iterate zeroRowStep (p, i) (p.r + 1) 0))
      (matMagBase p + (i * (p.r + 1) + i)) 2).mem (avgRAddr p u) = r')
    (hrkl : (writeMem (runState s (iterate zeroRowStep (p, i) (p.r + 1) 0))
      (matMagBase p + (i * (p.r + 1) + i)) 2).mem (rankBase p + l) = rkl)
    (hrkr : (writeMem (runState s (iterate zeroRowStep (p, i) (p.r + 1) 0))
      (matMagBase p + (i * (p.r + 1) + i)) 2).mem (rankBase p + r') = rkr)
    (hpi_lt : pi < p.r) (hu_lt : u < p.n) (hl_lt : l < p.n) (hr_lt : r' < p.n)
    (hrkl_le : rkl ≤ p.r + 1) (hrkr_le : rkr ≤ p.r + 1)
    (hm1 : MaybeDecMatSafe w (p, i, rkl)
      (writeMem
        (writeMem (writeMem (runState s (iterate zeroRowStep (p, i) (p.r + 1) 0))
          (matMagBase p + (i * (p.r + 1) + i)) 2) (matMagBase p + (i * (p.r + 1) + p.r))
          ((if rkl = p.r + 1 then 1 else 0) + (if rkr = p.r + 1 then 1 else 0)))
        (reachBase p + i)
        (if 0 < (if rkl = p.r + 1 then 1 else 0) + (if rkr = p.r + 1 then 1 else 0)
          then 1 else 0)))
    (hm2 : MaybeDecMatSafe w (p, i, rkr)
      (runState
        (writeMem
          (writeMem (writeMem (runState s (iterate zeroRowStep (p, i) (p.r + 1) 0))
            (matMagBase p + (i * (p.r + 1) + i)) 2) (matMagBase p + (i * (p.r + 1) + p.r))
            ((if rkl = p.r + 1 then 1 else 0) + (if rkr = p.r + 1 then 1 else 0)))
          (reachBase p + i)
          (if 0 < (if rkl = p.r + 1 then 1 else 0) + (if rkr = p.r + 1 then 1 else 0)
            then 1 else 0))
        (maybeDecMat (p, i, rkl)))) :
    BuildMatRowSafe w (p, i) s := by
  subst pi u l r' rkl rkr
  exact ⟨hbase, hi, hzero, hpi_lt, hu_lt, hl_lt, hr_lt, hrkl_le, hrkr_le, hm1, hm2⟩

private theorem buildMatRow_init_row {p : SSGParams} {i mutRhs : ℕ} {t0 : Memory.State}
    (hi : i < p.r) (ht0_z : ∀ j ≤ p.r,
      t0.mem (matSignBase p + (i * (p.r + 1) + j)) = 0 ∧
      t0.mem (matMagBase p + (i * (p.r + 1) + j)) = 0) :
    let t1 := writeMem t0 (matMagBase p + (i * (p.r + 1) + i)) 2
    let t2 := writeMem (writeMem t1 (matMagBase p + (i * (p.r + 1) + p.r)) mutRhs)
      (reachBase p + i) (if 0 < mutRhs then 1 else 0)
    ∀ j ≤ p.r,
      IsCanonSM (t2.mem (matSignBase p + (i * (p.r + 1) + j)))
        (t2.mem (matMagBase p + (i * (p.r + 1) + j)))
        (if j = i then 2 else if j = p.r then (mutRhs : ℤ) else 0) := by
  intro t1 t2 j hj
  have hmul_ii := mat_idx_lt hi (Nat.le_of_lt hi)
  have hmul_ir := mat_idx_lt hi le_rfl
  have hmul_j := mat_idx_lt hi hj
  have hsg0 : t2.mem (matSignBase p + (i * (p.r + 1) + j)) = 0 := by
    dsimp only [t2, t1, writeMem]
    rw [Function.update_of_ne (by ssg_omega), Function.update_of_ne (by ssg_omega),
      Function.update_of_ne (by ssg_omega)]
    exact (ht0_z j hj).1
  have hmg_eq : t2.mem (matMagBase p + (i * (p.r + 1) + j)) =
      if j = i then 2 else if j = p.r then mutRhs else 0 := by
    dsimp only [t2, t1, writeMem]
    rw [Function.update_of_ne (by ssg_omega)]
    by_cases hjr : j = p.r
    · subst hjr; rw [Function.update_self, ite_eq_right (by omega : p.r ≠ i), ite_eq_left rfl]
    · rw [Function.update_of_ne (by omega)]
      by_cases hji : j = i
      · subst hji; rw [Function.update_self, ite_eq_left rfl]
      · rw [Function.update_of_ne (by omega), ite_eq_right hji, ite_eq_right hjr]
        exact (ht0_z j hj).2
  rw [hsg0, hmg_eq]
  split_ifs <;> exact isCanonSM_ofNat _

private def buildMatRowAfterZero (p : SSGParams) (i : ℕ) : Memory.Prog ℕ := do
  Memory.write (matMagBase p + (i * (p.r + 1) + i)) 2
  let pi' ← Memory.read (permBase p + i)
  let u' ← Memory.read (randBase p + pi')
  let l' ← Memory.read (avgLAddr p u')
  let r'' ← Memory.read (avgRAddr p u')
  let rkl' ← Memory.read (rankBase p + l')
  let rkr' ← Memory.read (rankBase p + r'')
  let mutRhs0 := if rkl' = p.r + 1 then 1 else 0
  let mutRhs' := mutRhs0 + (if rkr' = p.r + 1 then 1 else 0)
  Memory.write (matMagBase p + (i * (p.r + 1) + p.r)) mutRhs'
  Memory.write (reachBase p + i) (if 0 < mutRhs' then 1 else 0)
  maybeDecMat (p, i, rkl')
  maybeDecMat (p, i, rkr')
  pure (i + 1)

private theorem buildMatRow_m2_of_dec {p : SSGParams} {i rkl mutRhs : ℕ} (rkr : ℕ)
    {t3 : Memory.State}
    (ht3_row : ∀ j ≤ p.r, IsCanonSM (t3.mem (matSignBase p + (i * (p.r + 1) + j)))
      (t3.mem (matMagBase p + (i * (p.r + 1) + j)))
      ((if j = i then 2 else if j = p.r then (mutRhs : ℤ) else 0) -
        if 0 < rkl ∧ rkl ≤ p.r ∧ j = rkl - 1 then 1 else 0)) :
    0 < rkr → rkr ≤ p.r → t3.mem (matMagBase p + (i * (p.r + 1) + (rkr - 1))) ≤ 2 := fun h1 h2 => by
  have hnat := isCanonSM_natAbs (ht3_row (rkr - 1) (by omega))
  rw [ite_eq_right (by omega : rkr - 1 ≠ p.r)] at hnat
  have hz : (t3.mem (matMagBase p + (i * (p.r + 1) + (rkr - 1))) : ℤ) ≤ 2 := by
    rw [hnat, Int.natCast_natAbs, abs_le]; split_ifs <;> omega
  exact_mod_cast hz

private theorem buildMatRowStep_spec {inst : SSGInstance} {w : ℕ} {l : List ℕ} {i : ℕ}
    {t : Memory.State} (hi : i < (pInst inst).r) (ht_base : ssgBaseSafe w (pInst inst) t)
    (ht_in : InputIntact inst t) (ht_rand : RandListIntact inst t)
    (ht_perm : PermIntact inst l t)
    (ht_attr : AttrResultIntact inst (permOfList ht_perm.1) t)
    (hprev_m : ∀ i' : Fin inst.game.r, i'.val < i → ∀ j : Fin (inst.game.r + 1),
      IsCanonSM (t.mem (matSignBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
        (t.mem (matMagBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
        (rawPermEntry inst.game (permOfList ht_perm.1) i' j))
    (hprev_r : ∀ i' : Fin inst.game.r, i'.val < i →
      t.mem (reachBase (pInst inst) + i'.val) =
        if 0 < inst.game.permRhs (permOfList ht_perm.1) i' then 1 else 0) :
    BuildMatRowSafe w (pInst inst, i) t ∧
      Memory.FramedTriple w t (buildMatRowStep (pInst inst, i)) (2 * (pInst inst).r + 20)
        (Set.Ico (reachBase (pInst inst)) (metaBase (pInst inst)))
        fun idx t' => idx = i + 1 ∧
          (∀ i' : Fin inst.game.r, i'.val < i + 1 → ∀ j : Fin (inst.game.r + 1),
            IsCanonSM (t'.mem (matSignBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
              (t'.mem (matMagBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
              (rawPermEntry inst.game (permOfList ht_perm.1) i' j)) ∧
          (∀ i' : Fin inst.game.r, i'.val < i + 1 →
            t'.mem (reachBase (pInst inst) + i'.val) =
              if 0 < inst.game.permRhs (permOfList ht_perm.1) i' then 1 else 0) := by
  set p := pInst inst
  have hpn : p.n = inst.game.n := rfl
  have hpm : p.m = inst.game.m := rfl
  have hpr : p.r = inst.game.r := rfl
  have ⟨hw, hwpow, hrn, hsn, hfr_t⟩ := ht_base
  let π := permOfList ht_perm.1
  have hZero := zeroRow_spec hi ht_base
  let t0 := runState t (iterate zeroRowStep (p, i) (p.r + 1) 0)
  have ht0_mod := (framedTriple_iff_realization.mp hZero.2).2.2.1
  have ⟨ht0_z, ht0_keep⟩ := (framedTriple_iff_realization.mp hZero.2).2.2.2
  have ht0_base := ssgBaseSafe_of_modifies ht_base ht0_mod
  have hmul_ii := mat_idx_lt hi (Nat.le_of_lt hi)
  let t1 := writeMem t0 (matMagBase p + (i * (p.r + 1) + i)) 2
  have ht1_out : ∀ a, a < matSignBase p → t1.mem a = t.mem a := fun a ha => by
    dsimp only [t1, writeMem]; rw [Function.update_of_ne (by ssg_omega)]
    exact ht0_keep a fun j hj => by have := mat_idx_lt hi hj; constructor <;> ssg_omega
  let iFin : Fin inst.game.r := ⟨i, hi⟩
  let u := inst.game.randomVertex (π iFin)
  let lV := inst.game.avgLeft u
  let rV := inst.game.avgRight u
  let rkl := inst.game.permRank π lV
  let rkr := inst.game.permRank π rV
  have hpi_eq : t1.mem (permBase p + i) = (π iFin).val := by
    rw [ht1_out _ (by ssg_omega), ht_perm.2 i hi, permOfList_apply_val]
  have hu_eq : t1.mem (randBase p + (π iFin).val) = u.val := by
    rw [ht1_out _ (by have := (π iFin).isLt; ssg_omega), ht_rand (π iFin)]
  have hl_eq : t1.mem (avgLAddr p u.val) = lV.val := by
    rw [ht1_out _ (by have := u.isLt; ssg_omega), ht_in.avgL u]
  have hr_eq : t1.mem (avgRAddr p u.val) = rV.val := by
    rw [ht1_out _ (by have := u.isLt; ssg_omega), ht_in.avgR u]
  have hrkl_eq : t1.mem (rankBase p + lV.val) = rkl := by
    rw [ht1_out _ (by have := lV.isLt; ssg_omega), ht_attr.rank_eq lV]
  have hrkr_eq : t1.mem (rankBase p + rV.val) = rkr := by
    rw [ht1_out _ (by have := rV.isLt; ssg_omega), ht_attr.rank_eq rV]
  let mutRhs : ℕ := (if rkl = p.r + 1 then 1 else 0) + (if rkr = p.r + 1 then 1 else 0)
  let t2 := writeMem (writeMem t1 (matMagBase p + (i * (p.r + 1) + p.r)) mutRhs)
    (reachBase p + i) (if 0 < mutRhs then 1 else 0)
  have ht2_base : ssgBaseSafe w p t2 := ⟨hw, hwpow, hrn, hsn, ht0_base.2.2.2.2⟩
  have ht2_row : ∀ j ≤ p.r,
      IsCanonSM (t2.mem (matSignBase p + (i * (p.r + 1) + j)))
        (t2.mem (matMagBase p + (i * (p.r + 1) + j)))
        (if j = i then 2 else if j = p.r then (mutRhs : ℤ) else 0) :=
    buildMatRow_init_row (mutRhs := mutRhs) hi ht0_z
  have ht2_m2 : 0 < rkl → rkl ≤ p.r →
      t2.mem (matMagBase p + (i * (p.r + 1) + (rkl - 1))) ≤ 2 := fun h1 h2 => by
    have h := isCanonSM_natAbs (ht2_row (rkl - 1) (by omega))
    rw [ite_eq_right (by omega : rkl - 1 ≠ p.r)] at h
    by_cases hEq : rkl - 1 = i
    · rw [ite_eq_left hEq] at h; omega
    · rw [ite_eq_right hEq] at h; omega
  have hDec1 := maybeDecMat_spec ht2_base hi ht2_row ht2_m2
  let t3 := runState t2 (maybeDecMat (p, i, rkl))
  have ⟨ht3_row, ht3_keep⟩ := (framedTriple_iff_realization.mp hDec1).2.2.2
  have ht3_base := ssgBaseSafe_of_modifies ht2_base (framedTriple_iff_realization.mp hDec1).2.2.1
  have ht3_m2 := buildMatRow_m2_of_dec rkr ht3_row
  have hDec2 := maybeDecMat_spec ht3_base hi ht3_row ht3_m2
  refine ⟨buildMatRowSafe_mk ht_base hi hZero.1 hpi_eq hu_eq hl_eq hr_eq hrkl_eq hrkr_eq
    (π iFin).isLt u.isLt lV.isLt rV.isLt (inst.game.permRank_le π lV) (inst.game.permRank_le π rV)
    ⟨ht2_base, hi, ht2_m2⟩ ⟨ht3_base, hi, ht3_m2⟩, ?_⟩
  unfold buildMatRowStep
  have hr0 : Memory.FramedTriple w t (Memory.read 0) 1
      (Set.Ico (reachBase p) (metaBase p)) fun _ t' => t' = t := by ssg_ft
  have hDec2_post := (framedTriple_iff_realization.mp hDec2).2.2.2
  have hTail2 := Memory.FramedTriple.seq (c₂ := 0) (k := fun _ => pure (i + 1)) hDec2
    Set.Subset.rfl (Memory.FramedTriple.pure (S := Set.Ico (reachBase p) (metaBase p))
      (Q := fun idx t' => idx = i + 1 ∧
        (∀ i' : Fin inst.game.r, i'.val < i + 1 → ∀ j : Fin (inst.game.r + 1),
          IsCanonSM (t'.mem (matSignBase p + (i'.val * (inst.game.r + 1) + j.val)))
            (t'.mem (matMagBase p + (i'.val * (inst.game.r + 1) + j.val)))
            (rawPermEntry inst.game π i' j)) ∧
        (∀ i' : Fin inst.game.r, i'.val < i + 1 →
          t'.mem (reachBase p + i'.val) = if 0 < inst.game.permRhs π i' then 1 else 0))
      (buildMatRowPost hi hprev_m hprev_r ht0_keep hDec2_post.1
        (fun a ha => by rw [hDec2_post.2 a ha, ht3_keep a ha])))
  have hTail1 := Memory.FramedTriple.seq
    (k := fun _ => do maybeDecMat (p, i, rkr); pure (i + 1)) hDec1 Set.Subset.rfl hTail2
  have hMidSeq := buildMatRowMid_spec
    (k := fun rkl' rkr' => do maybeDecMat (p, i, rkl'); maybeDecMat (p, i, rkr'); pure (i + 1))
    hi ht0_base (π iFin).isLt u.isLt lV.isLt rV.isLt
    hpi_eq hu_eq hl_eq hr_eq hrkl_eq hrkr_eq hTail1
  have hSeq0 := Memory.FramedTriple.seq (k := fun _ => buildMatRowAfterZero p i)
    hZero.2 Set.Subset.rfl hMidSeq
  refine (Memory.FramedTriple.call (c₂ := 2 * (p.r + 1) + (9 + (4 + (4 + 0))))
    hr0 Set.Subset.rfl fun _ t' ht' _ => by subst t'; exact hSeq0).mono
    (by dsimp only [p]; omega) fun _ _ h => h


private theorem buildMatRows_spec {inst : SSGInstance} {w : ℕ} {l : List ℕ} {s₀ : Memory.State}
    (hin : InputIntact inst s₀) (hrand : RandListIntact inst s₀) (hperm : PermIntact inst l s₀)
    (hbase : ssgBaseSafe w (pInst inst) s₀)
    (hattr : AttrResultIntact inst (permOfList hperm.1) s₀) :
    iterationSafe buildMatRowStep BuildMatRowSafe w (pInst inst) (pInst inst).r 0 s₀ ∧
      Memory.FramedTriple w s₀ (iterate buildMatRowStep (pInst inst) (pInst inst).r 0)
        ((2 * (pInst inst).r + 20) * (pInst inst).r)
        (Set.Ico (reachBase (pInst inst)) (metaBase (pInst inst)))
        fun _ t =>
          (∀ i : Fin inst.game.r, ∀ j : Fin (inst.game.r + 1),
            IsCanonSM (t.mem (matSignBase (pInst inst) + (i.val * (inst.game.r + 1) + j.val)))
              (t.mem (matMagBase (pInst inst) + (i.val * (inst.game.r + 1) + j.val)))
              (rawPermEntry inst.game (permOfList hperm.1) i j)) ∧
          (∀ i : Fin inst.game.r,
            t.mem (reachBase (pInst inst) + i.val) =
              if 0 < inst.game.permRhs (permOfList hperm.1) i then 1 else 0) := by
  set p := pInst inst
  have hpn : p.n = inst.game.n := rfl
  have hpm : p.m = inst.game.m := rfl
  have hpr : p.r = inst.game.r := rfl
  have hfr : memEnd p ≤ s₀.frontier := hbase.2.2.2.2
  exact Memory.FramedTriple.iterate (w := w) (s := s₀) (d := p) (n := p.r)
    (a₀ := 0) (body := buildMatRowStep) (safe := BuildMatRowSafe) (c := 2 * p.r + 20)
    (S := Set.Ico (reachBase p) (metaBase p))
    (Q := fun _ t =>
      (∀ i : Fin inst.game.r, ∀ j : Fin (inst.game.r + 1),
        IsCanonSM (t.mem (matSignBase p + (i.val * (p.r + 1) + j.val)))
          (t.mem (matMagBase p + (i.val * (p.r + 1) + j.val)))
          (rawPermEntry inst.game (permOfList hperm.1) i j)) ∧
      (∀ i : Fin inst.game.r,
        t.mem (reachBase p + i.val) =
          if 0 < inst.game.permRhs (permOfList hperm.1) i then 1 else 0))
    (fun k idx t => idx = k ∧
      (∀ i : Fin inst.game.r, i.val < k → ∀ j : Fin (inst.game.r + 1),
        IsCanonSM (t.mem (matSignBase p + (i.val * (p.r + 1) + j.val)))
          (t.mem (matMagBase p + (i.val * (p.r + 1) + j.val)))
          (rawPermEntry inst.game (permOfList hperm.1) i j)) ∧
      (∀ i : Fin inst.game.r, i.val < k →
        t.mem (reachBase p + i.val) =
          if 0 < inst.game.permRhs (permOfList hperm.1) i then 1 else 0))
    ⟨rfl, fun _ h => by omega, fun _ h => by omega⟩
    (fun i hi idx t ⟨hidx, hprev_m, hprev_r⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hbase hmod
      have ht_in := hin.of_modifies (by ssg_omega) hmod fun a ha => by
        have := (Set.mem_Ico.mp ha).1; ssg_omega
      have ht_rand := hrand.of_modifies (by ssg_omega) hmod fun a ha =>
        Or.inr (by have := (Set.mem_Ico.mp ha).1; ssg_omega)
      have ht_perm := hperm.of_modifies (by ssg_omega) hmod fun a ha =>
        Or.inr (by have := (Set.mem_Ico.mp ha).1; ssg_omega)
      have ht_attr := hattr.of_modifies (by ssg_omega) hmod fun a ha =>
        Or.inr (by have := (Set.mem_Ico.mp ha).1; ssg_omega)
      exact buildMatRowStep_spec hi ht_base ht_in ht_rand ht_perm ht_attr hprev_m hprev_r)
    (fun _ t ⟨_, hm, hr⟩ _ => ⟨fun i => hm i i.isLt, fun i => hr i i.isLt⟩)

private theorem reachInnerLoop_spec {inst : SSGInstance} {w i : ℕ}
    {π : Equiv.Perm (Fin inst.game.r)} {t' : Memory.State} (hi : i < (pInst inst).r)
    (ht'_base : ssgBaseSafe w (pInst inst) t')
    (ht'_mat : ∀ a : Fin inst.game.r, ∀ b : Fin (inst.game.r + 1),
      IsCanonSM (t'.mem (matSignBase (pInst inst) + (a.val * (inst.game.r + 1) + b.val)))
        (t'.mem (matMagBase (pInst inst) + (a.val * (inst.game.r + 1) + b.val)))
        (rawPermEntry inst.game π a b))
    (hbit' : ∀ u : Fin inst.game.r,
      t'.mem (reachBase (pInst inst) + u.val) = 0 ∨ t'.mem (reachBase (pInst inst) + u.val) = 1)
    (hhi' : Finset.univ.filter (fun u : Fin inst.game.r =>
      t'.mem (reachBase (pInst inst) + u.val) = 1) ⊆ inst.game.permReach1 π) :
    let p := pInst inst
    let iFin : Fin inst.game.r := ⟨i, hi⟩
    iterationSafe reachInnerStep ReachInnerSafe w (p, i) p.r 0 t' ∧
      Memory.FramedTriple w t' (iterate reachInnerStep (p, i) p.r 0) (4 * p.r)
        (Set.Ico (reachBase p) (escBase p))
        fun _ t'' =>
          (∀ u : Fin inst.game.r, u ≠ iFin →
            t''.mem (reachBase p + u.val) = t'.mem (reachBase p + u.val)) ∧
          (t''.mem (reachBase p + i) = 0 ∨ t''.mem (reachBase p + i) = 1) ∧
          (t'.mem (reachBase p + i) = 1 → t''.mem (reachBase p + i) = 1) ∧
          (t''.mem (reachBase p + i) = 1 → iFin ∈ inst.game.permReach1 π) ∧
          (∀ j : Fin inst.game.r, j ≠ iFin → 0 < inst.game.permMatrix π iFin j →
            t'.mem (reachBase p + j.val) = 1 → t''.mem (reachBase p + i) = 1) := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  let iFin : Fin inst.game.r := ⟨i, hi⟩
  exact Memory.FramedTriple.iterate (w := w) (s := t') (d := (p, i)) (n := p.r)
    (a₀ := 0) (body := reachInnerStep) (safe := ReachInnerSafe) (c := 4)
    (S := Set.Ico (reachBase p) (escBase p))
    (Q := fun _ t'' =>
      (∀ u : Fin inst.game.r, u ≠ iFin →
        t''.mem (reachBase p + u.val) = t'.mem (reachBase p + u.val)) ∧
      (t''.mem (reachBase p + i) = 0 ∨ t''.mem (reachBase p + i) = 1) ∧
      (t'.mem (reachBase p + i) = 1 → t''.mem (reachBase p + i) = 1) ∧
      (t''.mem (reachBase p + i) = 1 → iFin ∈ inst.game.permReach1 π) ∧
      (∀ j : Fin inst.game.r, j ≠ iFin → 0 < inst.game.permMatrix π iFin j →
        t'.mem (reachBase p + j.val) = 1 → t''.mem (reachBase p + i) = 1))
    (fun j jj t'' => jj = j ∧
      (∀ u : Fin inst.game.r, u ≠ iFin →
        t''.mem (reachBase p + u.val) = t'.mem (reachBase p + u.val)) ∧
      (t''.mem (reachBase p + i) = 0 ∨ t''.mem (reachBase p + i) = 1) ∧
      (t'.mem (reachBase p + i) = 1 → t''.mem (reachBase p + i) = 1) ∧
      (t''.mem (reachBase p + i) = 1 → iFin ∈ inst.game.permReach1 π) ∧
      (∀ u : Fin inst.game.r, u.val < j → u ≠ iFin →
        0 < inst.game.permMatrix π iFin u →
        t'.mem (reachBase p + u.val) = 1 → t''.mem (reachBase p + i) = 1))
    ⟨rfl, fun _ _ => rfl, hbit' iFin, id, fun h1 =>
      hhi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩), fun _ h => by omega⟩
    (fun j hj jj t'' ⟨hjj, hoth, hbi, hmono, hsound, hseen⟩ hmod'' => by
      subst jj
      have ht''_base := ssgBaseSafe_of_modifies ht'_base hmod''
      have ⟨hw, _, _, _, hfr_t''⟩ := ht''_base
      have hfr_t' : memEnd p ≤ t'.frontier := ht'_base.2.2.2.2
      have hmul := mat_idx_lt hi (Nat.le_of_lt hj)
      let jFin : Fin inst.game.r := ⟨j, hj⟩
      have hsm_ij : IsCanonSM (t''.mem (matSignBase p + (i * (p.r + 1) + j)))
          (t''.mem (matMagBase p + (i * (p.r + 1) + j)))
          (halfAvgMMatrix (inst.game.permMatrix π) iFin jFin) := by
        have h := ht'_mat iFin ⟨j, Nat.lt_succ_of_lt hj⟩
        dsimp only [rawPermEntry] at h; rw [dite_eq_left hj] at h
        rw [hmod''.2 _ (by ssg_omega) fun hm => by have := (Set.mem_Ico.mp hm).2; ssg_omega,
          hmod''.2 _ (by ssg_omega) fun hm => by have := (Set.mem_Ico.mp hm).2; ssg_omega]
        exact h
      refine ⟨⟨ht''_base, hi, hj⟩, ?_⟩
      unfold reachInnerStep
      ssg_ft
      · have hcond : t''.mem (matSignBase p + (i * (p.r + 1) + j)) = 1 ∧
            0 < t''.mem (matMagBase p + (i * (p.r + 1) + j)) ∧
            t''.mem (reachBase p + j) = 1 := ‹_›
        have hneg : halfAvgMMatrix (inst.game.permMatrix π) iFin jFin < 0 :=
          (isCanonSM_neg_iff hsm_ij).mp ⟨hcond.1, hcond.2.1⟩
        have hij_ne : jFin ≠ iFin := fun heq => by
          rw [heq] at hneg
          simp only [halfAvgMMatrix, SimpleStochasticGame.permMatrix, Matrix.sub_apply,
            Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
            ↓reduceIte, mul_one] at hneg
          split_ifs at hneg <;> omega
        have hpos_m : 0 < inst.game.permMatrix π iFin jFin := by
          rw [halfAvgMMatrix_apply_ne _ (Ne.symm hij_ne)] at hneg; omega
        have hj_in : jFin ∈ inst.game.permReach1 π :=
          hhi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [← hoth jFin hij_ne]; exact hcond.2.2⟩)
        have hi_in : iFin ∈ inst.game.permReach1 π := by
          rw [← inst.game.permReachStep_permReach1 π, SimpleStochasticGame.mem_permReachStep_iff]
          exact Or.inr (Or.inr ⟨jFin, hpos_m, hj_in⟩)
        refine ⟨rfl, fun u hu => ?_, Or.inr (by simp), fun _ => by simp,
          fun _ => hi_in, fun _ _ _ _ _ => by simp⟩
        dsimp only
        rw [Function.update_of_ne (fun h => hu (Fin.ext (by dsimp only [iFin]; omega)))]
        exact hoth u hu
      · have hnc : ¬(t''.mem (matSignBase p + (i * (p.r + 1) + j)) = 1 ∧
            0 < t''.mem (matMagBase p + (i * (p.r + 1) + j)) ∧
            t''.mem (reachBase p + j) = 1) := ‹_›
        refine ⟨rfl, hoth, hbi, hmono, hsound, fun u hu hne hpos ht'u => ?_⟩
        by_cases huj : u.val = j
        · have huf : u = jFin := Fin.ext huj
          exfalso; apply hnc
          have hneg : halfAvgMMatrix (inst.game.permMatrix π) iFin jFin < 0 := by
            rw [← huf, halfAvgMMatrix_apply_ne _ (Ne.symm hne)]; omega
          obtain ⟨h1, h2⟩ := (isCanonSM_neg_iff hsm_ij).mpr hneg
          have hoth_u := hoth u hne; rw [huj] at hoth_u ht'u
          exact ⟨h1, h2, by rw [hoth_u]; exact ht'u⟩
        · exact hseen u (by omega) hne hpos ht'u)
    (fun _ t'' ⟨_, h1, h2, h3, h4, h5⟩ _ => ⟨h1, h2, h3, h4, fun j => h5 j j.isLt⟩)

private theorem reachRowLoop_spec {inst : SSGInstance} {w : ℕ}
    {π : Equiv.Perm (Fin inst.game.r)} {t : Memory.State}
    (ht_base : ssgBaseSafe w (pInst inst) t)
    (ht_mat : ∀ a : Fin inst.game.r, ∀ b : Fin (inst.game.r + 1),
      IsCanonSM (t.mem (matSignBase (pInst inst) + (a.val * (inst.game.r + 1) + b.val)))
        (t.mem (matMagBase (pInst inst) + (a.val * (inst.game.r + 1) + b.val)))
        (rawPermEntry inst.game π a b))
    (hbit : ∀ u : Fin inst.game.r,
      t.mem (reachBase (pInst inst) + u.val) = 0 ∨ t.mem (reachBase (pInst inst) + u.val) = 1)
    (hbase_sub : Finset.univ.filter (fun i : Fin inst.game.r => 0 < inst.game.permRhs π i) ⊆
      Finset.univ.filter (fun i : Fin inst.game.r => t.mem (reachBase (pInst inst) + i.val) = 1))
    (hhi : Finset.univ.filter (fun i : Fin inst.game.r =>
      t.mem (reachBase (pInst inst) + i.val) = 1) ⊆ inst.game.permReach1 π) :
    let p := pInst inst
    let reachSet : Memory.State → Finset (Fin inst.game.r) := fun s =>
      Finset.univ.filter fun i => s.mem (reachBase p + i.val) = 1
    iterationSafe reachRowStep ReachRowSafe w p p.r 0 t ∧
      Memory.FramedTriple w t (iterate reachRowStep p p.r 0) ((1 + 4 * p.r) * p.r)
        (Set.Ico (reachBase p) (escBase p))
        fun _ t' =>
          (∀ u : Fin inst.game.r,
            t'.mem (reachBase p + u.val) = 0 ∨ t'.mem (reachBase p + u.val) = 1) ∧
          inst.game.permReachStep π (reachSet t) ⊆ reachSet t' ∧
          reachSet t' ⊆ inst.game.permReach1 π := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  let reachSet : Memory.State → Finset (Fin inst.game.r) := fun s =>
    Finset.univ.filter fun i => s.mem (reachBase p + i.val) = 1
  exact Memory.FramedTriple.iterate (w := w) (s := t) (d := p) (n := p.r)
    (a₀ := 0) (body := reachRowStep) (safe := ReachRowSafe) (c := 1 + 4 * p.r)
    (S := Set.Ico (reachBase p) (escBase p))
    (Q := fun _ t' =>
      (∀ u : Fin inst.game.r,
        t'.mem (reachBase p + u.val) = 0 ∨ t'.mem (reachBase p + u.val) = 1) ∧
      inst.game.permReachStep π (reachSet t) ⊆ reachSet t' ∧
      reachSet t' ⊆ inst.game.permReach1 π)
    (fun i idx' t' => idx' = i ∧
      (∀ u : Fin inst.game.r,
        t'.mem (reachBase p + u.val) = 0 ∨ t'.mem (reachBase p + u.val) = 1) ∧
      reachSet t ⊆ reachSet t' ∧
      reachSet t' ⊆ inst.game.permReach1 π ∧
      (∀ u : Fin inst.game.r, u.val < i →
        u ∈ inst.game.permReachStep π (reachSet t) → u ∈ reachSet t'))
    ⟨rfl, hbit, Finset.Subset.refl _, hhi, fun _ h => by omega⟩
    (fun i hi idx' t' ⟨hidx', hbit', hsub', hhi', hprog'⟩ hmod' => by
      subst idx'
      have ht'_base := ssgBaseSafe_of_modifies ht_base hmod'
      have ⟨hw, _, _, _, hfr_t'⟩ := ht'_base
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      have ht'_mat : ∀ a : Fin inst.game.r, ∀ b : Fin (inst.game.r + 1),
          IsCanonSM (t'.mem (matSignBase p + (a.val * (p.r + 1) + b.val)))
            (t'.mem (matMagBase p + (a.val * (p.r + 1) + b.val)))
            (rawPermEntry inst.game π a b) := fun a b => by
        have hmul := mat_idx_lt (r := p.r) a.isLt (Nat.le_of_lt_succ b.isLt)
        rw [hmod'.2 _ (by ssg_omega) fun hm => by have := (Set.mem_Ico.mp hm).2; ssg_omega,
          hmod'.2 _ (by ssg_omega) fun hm => by have := (Set.mem_Ico.mp hm).2; ssg_omega]
        exact ht_mat a b
      let iFin : Fin inst.game.r := ⟨i, hi⟩
      have hInner := reachInnerLoop_spec hi ht'_base ht'_mat hbit' hhi'
      refine ⟨⟨ht'_base, hi, hInner.1⟩, ?_⟩
      unfold reachRowStep
      refine (framedTriple_read_bind (by ssg_omega) (hw.of_le (by ssg_omega)) rfl <|
        (Memory.FramedTriple.call (c₂ := 0) hInner.2 Set.Subset.rfl
          fun _ t'' ⟨hoth, hbi, hmono, hsound, hseen⟩ _ =>
            Memory.FramedTriple.pure (S := Set.Ico (reachBase p) (escBase p))
              ⟨rfl, fun u => by
                  by_cases hui : u = iFin
                  · subst hui; exact hbi
                  · rw [hoth u hui]; exact hbit' u,
                fun u hu => by
                  simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
                  have hu' :=
                    (Finset.mem_filter.mp (hsub' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))).2
                  by_cases hui : u = iFin
                  · subst hui; exact hmono hu'
                  · rw [hoth u hui]; exact hu',
                fun u hu => by
                  simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
                  by_cases hui : u = iFin
                  · subst hui; exact hsound hu
                  · rw [hoth u hui] at hu
                    exact hhi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩),
                fun u hu hstep => by
                  simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  by_cases hui : u.val = i
                  · have huf : u = iFin := Fin.ext hui; subst huf
                    rw [SimpleStochasticGame.mem_permReachStep_iff] at hstep
                    rcases hstep with hu_t | hrhs_pos | ⟨j, hpos_m, hj_t⟩
                    · exact hmono (Finset.mem_filter.mp (hsub' hu_t)).2
                    · have hmem := hbase_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrhs_pos⟩)
                      exact hmono (Finset.mem_filter.mp (hsub' hmem)).2
                    · by_cases hji : j = iFin
                      · subst hji; exact hmono (Finset.mem_filter.mp (hsub' hj_t)).2
                      · exact hseen j hji hpos_m (Finset.mem_filter.mp (hsub' hj_t)).2
                  · rw [hoth u (fun h => hui (congrArg Fin.val h))]
                    exact (Finset.mem_filter.mp (hprog' u (by omega) hstep)).2⟩)).mono
          (by dsimp only [p]; omega) fun _ _ h => h)
    (fun _ t' ⟨_, hbit', _, hhi', hprog'⟩ _ => ⟨hbit', fun u hu => hprog' u u.isLt hu, hhi'⟩)

private theorem reachPasses_spec {inst : SSGInstance} {w : ℕ} {π : Equiv.Perm (Fin inst.game.r)}
    {s1 : Memory.State} (hs1_base : ssgBaseSafe w (pInst inst) s1)
    (hs1_mat : ∀ i : Fin inst.game.r, ∀ j : Fin (inst.game.r + 1),
      IsCanonSM (s1.mem (matSignBase (pInst inst) + (i.val * (inst.game.r + 1) + j.val)))
        (s1.mem (matMagBase (pInst inst) + (i.val * (inst.game.r + 1) + j.val)))
        (rawPermEntry inst.game π i j))
    (hs1_reach : ∀ i : Fin inst.game.r,
      s1.mem (reachBase (pInst inst) + i.val) = if 0 < inst.game.permRhs π i then 1 else 0) :
    iterationSafe reachPassStep ReachPassSafe w (pInst inst) (pInst inst).r 0 s1 ∧
      Memory.FramedTriple w s1 (iterate reachPassStep (pInst inst) (pInst inst).r 0)
        ((1 + (pInst inst).r * (1 + 4 * (pInst inst).r)) * (pInst inst).r)
        (Set.Ico (reachBase (pInst inst)) (escBase (pInst inst)))
        fun _ t => ∀ i : Fin inst.game.r,
          (t.mem (reachBase (pInst inst) + i.val) = 0 ∨
            t.mem (reachBase (pInst inst) + i.val) = 1) ∧
          (t.mem (reachBase (pInst inst) + i.val) = 1 ↔ i ∈ inst.game.permReach1 π) := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  have ⟨hw, _, _, _, hfr1⟩ := hs1_base
  let baseR : Finset (Fin inst.game.r) := Finset.univ.filter fun i => 0 < inst.game.permRhs π i
  let reachSet : Memory.State → Finset (Fin inst.game.r) := fun t =>
    Finset.univ.filter fun i => t.mem (reachBase p + i.val) = 1
  have hbaseR_sub : baseR ⊆ inst.game.permReach1 π :=
    iterate_le_subset (inst.game.permReachStep_inc π) baseR (Nat.zero_le _)
  exact Memory.FramedTriple.iterate (w := w) (s := s1) (d := p) (n := p.r)
    (a₀ := 0) (body := reachPassStep) (safe := ReachPassSafe) (c := 1 + p.r * (1 + 4 * p.r))
    (S := Set.Ico (reachBase p) (escBase p))
    (Q := fun _ t =>
      (∀ i : Fin inst.game.r,
        (t.mem (reachBase p + i.val) = 0 ∨ t.mem (reachBase p + i.val) = 1) ∧
        (t.mem (reachBase p + i.val) = 1 ↔ i ∈ inst.game.permReach1 π)))
    (fun k idx t => idx = k ∧
      (∀ i : Fin inst.game.r, t.mem (reachBase p + i.val) = 0 ∨ t.mem (reachBase p + i.val) = 1) ∧
      (inst.game.permReachStep π)^[k] baseR ⊆ reachSet t ∧
      reachSet t ⊆ inst.game.permReach1 π)
    ⟨rfl, fun i => by rw [hs1_reach i]; split_ifs <;> simp,
      fun i hi => by
        simp only [Function.iterate_zero, id_eq, baseR, Finset.mem_filter, Finset.mem_univ,
          true_and] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hs1_reach i, ite_eq_left hi]⟩,
      fun i hi => by
        have h1 := (Finset.mem_filter.mp hi).2; rw [hs1_reach i] at h1
        apply hbaseR_sub; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_cases hpos : 0 < inst.game.permRhs π i
        · exact hpos
        · rw [ite_eq_right hpos] at h1; exact absurd h1 (by decide)⟩
    (fun k hk idx t ⟨hidx, hbit, hlow, hhi⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hs1_base hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      have ht_mat : ∀ i : Fin inst.game.r, ∀ j : Fin (inst.game.r + 1),
          IsCanonSM (t.mem (matSignBase p + (i.val * (p.r + 1) + j.val)))
            (t.mem (matMagBase p + (i.val * (p.r + 1) + j.val)))
            (rawPermEntry inst.game π i j) := fun i j => by
        have hmul := mat_idx_lt (r := p.r) i.isLt (Nat.le_of_lt_succ j.isLt)
        rw [hmod.2 _ (by ssg_omega) fun hm => by have := (Set.mem_Ico.mp hm).2; ssg_omega,
          hmod.2 _ (by ssg_omega) fun hm => by have := (Set.mem_Ico.mp hm).2; ssg_omega]
        exact hs1_mat i j
      have hRows := reachRowLoop_spec ht_base ht_mat hbit
        ((iterate_le_subset (inst.game.permReachStep_inc π) baseR (Nat.zero_le _)).trans hlow) hhi
      refine ⟨⟨ht_base, hk, hRows.1⟩, ?_⟩
      unfold reachPassStep
      refine (framedTriple_read_bind (by ssg_omega) (hw.of_le (by ssg_omega)) rfl <|
        Memory.FramedTriple.call (c₂ := 0) hRows.2 Set.Subset.rfl
          fun _ t' ⟨hbit', hstep_sub, hhi'⟩ _ =>
            Memory.FramedTriple.pure (S := Set.Ico (reachBase p) (escBase p))
              ⟨rfl, hbit', by
                rw [Function.iterate_succ_apply']; intro u hu; apply hstep_sub
                rw [SimpleStochasticGame.mem_permReachStep_iff] at hu ⊢
                rcases hu with h1 | h2 | ⟨j, hm, hj⟩
                · exact Or.inl (hlow h1)
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨j, hm, hlow hj⟩), hhi'⟩).mono
        (by rw [Nat.mul_comm (1 + 4 * p.r) p.r]; omega) fun _ _ h => h)
    (fun _ t ⟨_, hbit, hlow, hhi⟩ _ => fun i => ⟨hbit i,
      ⟨fun h1 => hhi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩),
       fun hmem => (Finset.mem_filter.mp (hlow hmem)).2⟩⟩)

private theorem mat_cell_eq_iff {r i j : ℕ} (hj : j < r + 1)
    (a : Fin r) (b : Fin (r + 1)) :
    (a.val = i ∧ b.val = j) ↔ (a.val * (r + 1) + b.val = i * (r + 1) + j) := by
  constructor
  · rintro ⟨rfl, rfl⟩; rfl
  · intro heq
    have hdiv := congrArg (· / (r + 1)) heq
    have h1 : (a.val * (r + 1) + b.val) / (r + 1) = a.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt b.isLt, Nat.add_zero]
    have h2 : (i * (r + 1) + j) / (r + 1) = i := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hj, Nat.add_zero]
    rw [h1, h2] at hdiv
    exact ⟨hdiv, by rw [hdiv] at heq; omega⟩

private theorem permActiveTable_entry_eq {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    (i : Fin G.r) (j : Fin (G.r + 1)) :
    (halfAvgSystemTable (G.permActiveMatrix π) (G.permActiveRhs π)).entry i.val j.val =
      if hjr : j.val < G.r then
        if i ∈ G.permReach1 π ∧ ⟨j.val, hjr⟩ ∈ G.permReach1 π then rawPermEntry G π i j
        else if i.val = j.val then 2 else 0
      else if i ∈ G.permReach1 π then rawPermEntry G π i j else 0 := by
  rw [halfAvgSystemTable_entry]
  dsimp only [halfAvgSystemMatrix, rawPermEntry]
  by_cases hjr : j.val < G.r
  · rw [dite_eq_left hjr, dite_eq_left hjr]
    simp only [halfAvgMMatrix, SimpleStochasticGame.permActiveMatrix, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.ext_iff]
    split_ifs <;> norm_num
  · rw [dite_eq_right hjr, dite_eq_right hjr]
    simp only [SimpleStochasticGame.permActiveRhs, Matrix.of_apply, dite_eq_right hjr]

private theorem zeroInactiveCell_step_spec {inst : SSGInstance} {w i j : ℕ}
    {π : Equiv.Perm (Fin inst.game.r)} {t' : Memory.State}
    (hi : i < (pInst inst).r) (hj : j < (pInst inst).r + 1)
    (ht'_base : ssgBaseSafe w (pInst inst) t')
    (ht'_reach : ∀ u : Fin inst.game.r,
      (t'.mem (reachBase (pInst inst) + u.val) = 0 ∨
        t'.mem (reachBase (pInst inst) + u.val) = 1) ∧
      (t'.mem (reachBase (pInst inst) + u.val) = 1 ↔ u ∈ inst.game.permReach1 π))
    (hmat' : ∀ a : Fin inst.game.r, ∀ b : Fin (inst.game.r + 1),
      IsCanonSM (t'.mem (matSignBase (pInst inst) + (a.val * (inst.game.r + 1) + b.val)))
        (t'.mem (matMagBase (pInst inst) + (a.val * (inst.game.r + 1) + b.val)))
        (if a.val < i ∨ (a.val = i ∧ b.val < j) then
          (halfAvgSystemTable (inst.game.permActiveMatrix π)
            (inst.game.permActiveRhs π)).entry a.val b.val
        else rawPermEntry inst.game π a b)) :
    let p := pInst inst
    let T := halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π)
    ZeroInactiveCellSafe w ((p, i), j) t' ∧
      Memory.FramedTriple w t' (zeroInactiveCellStep ((p, i), j)) 4
        (Set.Ico (matSignBase p) (nextSignBase p))
        fun jj t'' => jj = j + 1 ∧
          ∀ a : Fin inst.game.r, ∀ b : Fin (inst.game.r + 1),
            IsCanonSM (t''.mem (matSignBase p + (a.val * (p.r + 1) + b.val)))
              (t''.mem (matMagBase p + (a.val * (p.r + 1) + b.val)))
              (if a.val < i ∨ (a.val = i ∧ b.val < j + 1) then T.entry a.val b.val
              else rawPermEntry inst.game π a b) := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  have ⟨hw, _, _, _, hfr_t'⟩ := ht'_base
  have hmul := mat_idx_lt hi (Nat.le_of_lt_succ hj)
  let iFin : Fin inst.game.r := ⟨i, hi⟩
  let jFin : Fin (inst.game.r + 1) := ⟨j, hj⟩
  have hri_zero : t'.mem (reachBase p + i) = 0 ↔ iFin ∉ inst.game.permReach1 π := by
    rw [← (ht'_reach iFin).2]
    rcases (ht'_reach iFin).1 with h0 | h1 <;> [rw [h0]; rw [h1]] <;> decide
  have hT_entry := permActiveTable_entry_eq (G := inst.game) (π := π) iFin jFin
  have hlt_iff : ∀ (a : Fin inst.game.r) (b : Fin (inst.game.r + 1)), ¬(a.val = i ∧ b.val = j) →
      ((a.val < i ∨ a.val = i ∧ b.val < j + 1) ↔ (a.val < i ∨ a.val = i ∧ b.val < j)) :=
    fun a b hne => by
      constructor <;> rintro (h1 | ⟨h1, h2⟩) <;> [exact Or.inl h1; exact Or.inr ⟨h1, by
        omega⟩; exact Or.inl h1; exact Or.inr ⟨h1, by omega⟩]
  have hkeep_sm : ∀ (a : Fin inst.game.r) (b : Fin (inst.game.r + 1)) (v : ℕ), ¬(a.val = i ∧
    b.val = j) →
      IsCanonSM
        (Function.update (Function.update t'.mem (matSignBase p + (i * (p.r + 1) + j)) 0)
          (matMagBase p + (i * (p.r + 1) + j)) v (matSignBase p + (a.val * (p.r + 1) + b.val)))
        (Function.update (Function.update t'.mem (matSignBase p + (i * (p.r + 1) + j)) 0)
          (matMagBase p + (i * (p.r + 1) + j)) v (matMagBase p + (a.val * (p.r + 1) + b.val)))
        (if a.val < i ∨ a.val = i ∧ b.val < j + 1 then
          (halfAvgSystemTable (inst.game.permActiveMatrix π)
            (inst.game.permActiveRhs π)).entry a.val b.val
        else rawPermEntry inst.game π a b) := fun a b v hab => by
    have hneq_idx : a.val * (p.r + 1) + b.val ≠ i * (p.r + 1) + j :=
      fun h => hab ((mat_cell_eq_iff hj a b).mpr h)
    have hmul_ab := mat_idx_lt (r := p.r) a.isLt (Nat.le_of_lt_succ b.isLt)
    rw [Function.update_of_ne (by ssg_omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by ssg_omega)]
    simp only [hlt_iff a b hab]
    exact hmat' a b
  have hkeep_eq : ∀ (heq : (halfAvgSystemTable (inst.game.permActiveMatrix π)
        (inst.game.permActiveRhs π)).entry i j = rawPermEntry inst.game π iFin jFin),
      j + 1 = j + 1 ∧ ∀ a : Fin inst.game.r, ∀ b : Fin (inst.game.r + 1),
        IsCanonSM (t'.mem (matSignBase p + (a.val * (p.r + 1) + b.val)))
          (t'.mem (matMagBase p + (a.val * (p.r + 1) + b.val)))
          (if a.val < i ∨ a.val = i ∧ b.val < j + 1 then
            (halfAvgSystemTable (inst.game.permActiveMatrix π)
              (inst.game.permActiveRhs π)).entry a.val b.val
          else rawPermEntry inst.game π a b) := fun heq => by
    refine ⟨rfl, fun a b => ?_⟩
    by_cases hab : a.val = i ∧ b.val = j
    · rcases hab with ⟨hai, hbj⟩
      have hae : a = iFin := Fin.ext hai
      have hbe : b = jFin := Fin.ext hbj
      rw [hae, hbe, ite_eq_left (Or.inr ⟨rfl, by omega⟩), heq]
      have hprev := hmat' iFin jFin
      rwa [ite_eq_right (by dsimp only [iFin, jFin]; omega)] at hprev
    · simp only [hlt_iff a b hab]; exact hmat' a b
  refine ⟨⟨ht'_base, hi, Nat.le_of_lt_succ hj⟩, ?_⟩
  unfold zeroInactiveCellStep
  framed_triple
  all_goals try first
    | exact Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩
    | ssg_omega
  · have hjr : j < inst.game.r := by have : j < p.r := ‹_›; omega
    have hor : t'.mem (reachBase p + i) = 0 ∨ t'.mem (reachBase p + j) = 0 := ‹_›
    have hnot_both : ¬(iFin ∈ inst.game.permReach1 π ∧
        (⟨j, hjr⟩ : Fin inst.game.r) ∈ inst.game.permReach1 π) := fun ⟨h1, h2⟩ => by
      rcases hor with hz | hz
      · exact hri_zero.mp hz h1
      · have h1' : t'.mem (reachBase p + j) = 1 := (ht'_reach ⟨j, hjr⟩).2.mpr h2; omega
    refine ⟨rfl, fun a b => ?_⟩
    by_cases hab : a.val = i ∧ b.val = j
    · rcases hab with ⟨hai, hbj⟩
      have hmul_ab := mat_idx_lt a.isLt (Nat.le_of_lt_succ b.isLt); dsimp only
      rw [hai, hbj, Function.update_of_ne (by ssg_omega), Function.update_self,
        Function.update_self, ite_eq_left (Or.inr ⟨rfl, by omega⟩), hT_entry,
        dite_eq_left hjr, ite_eq_right hnot_both]
      split_ifs <;> exact isCanonSM_ofNat _
    · exact hkeep_sm a b _ hab
  · have hjr : j < inst.game.r := by have : j < p.r := ‹_›; omega
    have hnor : ¬(t'.mem (reachBase p + i) = 0 ∨ t'.mem (reachBase p + j) = 0) := ‹_›
    have hboth : iFin ∈ inst.game.permReach1 π ∧
        (⟨j, hjr⟩ : Fin inst.game.r) ∈ inst.game.permReach1 π :=
      ⟨(ht'_reach iFin).2.mp ((ht'_reach iFin).1.resolve_left (fun h => hnor (Or.inl h))),
       (ht'_reach ⟨j, hjr⟩).2.mp ((ht'_reach ⟨j, hjr⟩).1.resolve_left (fun h => hnor (Or.inr h)))⟩
    exact hkeep_eq (by rw [hT_entry, dite_eq_left hjr, ite_eq_left hboth])
  · have hnjr : ¬(j < inst.game.r) := by have : ¬(j < p.r) := ‹_›; omega
    have hor : t'.mem (reachBase p + i) = 0 ∨ (1 : ℕ) = 0 := ‹_›
    have hnoti : iFin ∉ inst.game.permReach1 π := hri_zero.mp (hor.resolve_right (by decide))
    refine ⟨rfl, fun a b => ?_⟩
    by_cases hab : a.val = i ∧ b.val = j
    · rcases hab with ⟨hai, hbj⟩
      have hmul_ab := mat_idx_lt a.isLt (Nat.le_of_lt_succ b.isLt); dsimp only
      rw [hai, hbj, Function.update_of_ne (by ssg_omega), Function.update_self,
        Function.update_self, ite_eq_left (Or.inr ⟨rfl, by omega⟩), hT_entry,
        dite_eq_right hnjr, ite_eq_right hnoti, ite_eq_right (by omega : i ≠ j)]
      exact isCanonSM_ofNat 0
    · exact hkeep_sm a b _ hab
  · have hnjr : ¬(j < inst.game.r) := by have : ¬(j < p.r) := ‹_›; omega
    have hnor : ¬(t'.mem (reachBase p + i) = 0 ∨ (1 : ℕ) = 0) := ‹_›
    have hi_in : iFin ∈ inst.game.permReach1 π :=
      (ht'_reach iFin).2.mp ((ht'_reach iFin).1.resolve_left (fun h => hnor (Or.inl h)))
    exact hkeep_eq (by rw [hT_entry, dite_eq_right hnjr, ite_eq_left hi_in])

private theorem zeroInactiveRows_spec {inst : SSGInstance} {w : ℕ}
    {π : Equiv.Perm (Fin inst.game.r)} {s2 : Memory.State}
    (hs2_base : ssgBaseSafe w (pInst inst) s2)
    (hs2_reach : ∀ i : Fin inst.game.r,
      (s2.mem (reachBase (pInst inst) + i.val) = 0 ∨
        s2.mem (reachBase (pInst inst) + i.val) = 1) ∧
      (s2.mem (reachBase (pInst inst) + i.val) = 1 ↔ i ∈ inst.game.permReach1 π))
    (hs2_mat : ∀ i : Fin inst.game.r, ∀ j : Fin (inst.game.r + 1),
      IsCanonSM (s2.mem (matSignBase (pInst inst) + (i.val * (inst.game.r + 1) + j.val)))
        (s2.mem (matMagBase (pInst inst) + (i.val * (inst.game.r + 1) + j.val)))
        (rawPermEntry inst.game π i j)) :
    let T := halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π)
    iterationSafe zeroInactiveRowStep ZeroInactiveRowSafe w (pInst inst) (pInst inst).r 0 s2 ∧
      Memory.FramedTriple w s2 (iterate zeroInactiveRowStep (pInst inst) (pInst inst).r 0)
        ((1 + 4 * ((pInst inst).r + 1)) * (pInst inst).r)
        (Set.Ico (matSignBase (pInst inst)) (nextSignBase (pInst inst)))
        fun _ t => ∀ i : Fin inst.game.r, ∀ j : Fin (inst.game.r + 1),
          IsCanonSM (t.mem (matSignBase (pInst inst) + (i.val * (inst.game.r + 1) + j.val)))
            (t.mem (matMagBase (pInst inst) + (i.val * (inst.game.r + 1) + j.val)))
            (T.entry i.val j.val) := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  have ⟨hw, _, _, _, hfr2⟩ := hs2_base
  let rawEntry := rawPermEntry inst.game π
  let T := halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π)
  exact Memory.FramedTriple.iterate (w := w) (s := s2) (d := p) (n := p.r)
    (a₀ := 0) (body := zeroInactiveRowStep) (safe := ZeroInactiveRowSafe)
    (c := 1 + 4 * (p.r + 1)) (S := Set.Ico (matSignBase p) (nextSignBase p))
    (Q := fun _ t => ∀ i : Fin inst.game.r, ∀ j : Fin (inst.game.r + 1),
      IsCanonSM (t.mem (matSignBase p + (i.val * (p.r + 1) + j.val)))
        (t.mem (matMagBase p + (i.val * (p.r + 1) + j.val))) (T.entry i.val j.val))
    (fun k idx t => idx = k ∧
      ∀ i : Fin inst.game.r, ∀ j : Fin (inst.game.r + 1),
        IsCanonSM (t.mem (matSignBase p + (i.val * (p.r + 1) + j.val)))
          (t.mem (matMagBase p + (i.val * (p.r + 1) + j.val)))
          (if i.val < k then T.entry i.val j.val else rawEntry i j))
    ⟨rfl, fun i j => by simpa using hs2_mat i j⟩
    (fun i hi idx t ⟨hidx, hmat⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hs2_base hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      have ht_reach : ∀ u : Fin inst.game.r,
          (t.mem (reachBase p + u.val) = 0 ∨ t.mem (reachBase p + u.val) = 1) ∧
          (t.mem (reachBase p + u.val) = 1 ↔ u ∈ inst.game.permReach1 π) := fun u => by
        rw [hmod.2 _ (by have := u.isLt; ssg_omega) fun hm => by
          have := (Set.mem_Ico.mp hm).1; have := u.isLt; ssg_omega]
        exact hs2_reach u
      have hCells := Memory.FramedTriple.iterate (w := w) (s := t) (d := (p, i)) (n := p.r + 1)
        (a₀ := 0) (body := zeroInactiveCellStep) (safe := ZeroInactiveCellSafe) (c := 4)
        (S := Set.Ico (matSignBase p) (nextSignBase p))
        (Q := fun _ t' =>
          ∀ a : Fin inst.game.r, ∀ b : Fin (inst.game.r + 1),
            IsCanonSM (t'.mem (matSignBase p + (a.val * (p.r + 1) + b.val)))
              (t'.mem (matMagBase p + (a.val * (p.r + 1) + b.val)))
              (if a.val < i + 1 then T.entry a.val b.val else rawEntry a b))
        (fun j jj t' => jj = j ∧
          ∀ a : Fin inst.game.r, ∀ b : Fin (inst.game.r + 1),
            IsCanonSM (t'.mem (matSignBase p + (a.val * (p.r + 1) + b.val)))
              (t'.mem (matMagBase p + (a.val * (p.r + 1) + b.val)))
              (if a.val < i ∨ (a.val = i ∧ b.val < j) then T.entry a.val b.val else rawEntry a b))
        ⟨rfl, fun a b => by simpa using hmat a b⟩
        (fun j hj jj t' ⟨hjj, hmat'⟩ hmod' => by
          subst jj
          have ht'_base := ssgBaseSafe_of_modifies ht_base hmod'
          have ht'_reach : ∀ u : Fin inst.game.r,
              (t'.mem (reachBase p + u.val) = 0 ∨ t'.mem (reachBase p + u.val) = 1) ∧
              (t'.mem (reachBase p + u.val) = 1 ↔ u ∈ inst.game.permReach1 π) := fun u => by
            rw [hmod'.2 _ (by have := u.isLt; ssg_omega) fun hm => by
              have := (Set.mem_Ico.mp hm).1; have := u.isLt; ssg_omega]
            exact ht_reach u
          exact zeroInactiveCell_step_spec hi hj ht'_base ht'_reach hmat')
        (fun _ t' ⟨_, hmat'⟩ _ a b => by
          have hiff : (a.val < i ∨ a.val = i ∧ b.val < p.r + 1) ↔ a.val < i + 1 := by
            have := b.isLt; omega
          simpa only [hiff] using hmat' a b)
      refine ⟨⟨ht_base, hi, hCells.1⟩, ?_⟩
      unfold zeroInactiveRowStep
      refine (framedTriple_read_bind (by ssg_omega) (hw.of_le (by ssg_omega)) rfl <|
        Memory.FramedTriple.call (c₂ := 0) hCells.2 Set.Subset.rfl
          fun _ t' hmat' _ => Memory.FramedTriple.pure (S :=
            Set.Ico (matSignBase p) (nextSignBase p))
            ⟨rfl, hmat'⟩).mono (by omega) fun _ _ h => h)
    (fun _ t ⟨_, hmat⟩ _ i j => by have h := hmat i j; rwa [ite_eq_left i.isLt] at h)

private theorem bareiss_entry_natAbs_le {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    {c : ℕ} (hc : c ≤ G.r) (a : Fin G.r) (b : Fin (G.r + 1)) :
    ((Cslib.LinearAlgebra.bareissElimCols
      (halfAvgSystemTable (G.permActiveMatrix π)
        (G.permActiveRhs π)) c).table.entry a.val b.val).natAbs ≤
      2 ^ G.r := by
  have hA := G.permActiveMatrix_isHalfAvgAbsorbing π
  have h2 := ((mmatrix_bareiss_nopivot_bound hA.1 hA.2.1 hA.2.2).1 c hc).2.2.2.2.2.2.2 a b
  have : (((Cslib.LinearAlgebra.bareissElimCols
      (halfAvgSystemTable (G.permActiveMatrix π)
        (G.permActiveRhs π)) c).table.entry a.val b.val).natAbs : ℤ) ≤
      (2 : ℤ) ^ G.r := by rw [Int.natCast_natAbs]; exact h2
  exact_mod_cast this

private theorem bareissCellStep_spec {inst : SSGInstance} {w c i j piv det : ℕ}
    {π : Equiv.Perm (Fin inst.game.r)} {t2 : Memory.State}
    (hc : c < inst.game.r) (hi : i < inst.game.r) (hj : j < inst.game.r + 1)
    (ht2_base : ssgBaseSafe w (pInst inst) t2) (hdet_pos : 0 < det)
    (hdet_eq : (det : ℤ) = (Cslib.LinearAlgebra.bareissElimCols
      (halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π)) c).pivotDet)
    (hpiv_le : piv ≤ 2 ^ inst.game.r)
    (hpiv_eq : (piv : ℤ) = (Cslib.LinearAlgebra.bareissElimCols
      (halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π))
      c).table.entry c c)
    (hmat2 : ∀ a : Fin inst.game.r, ∀ b : Fin (inst.game.r + 1),
      IsCanonSM (t2.mem (matSignBase (pInst inst) + (a.val * (inst.game.r + 1) + b.val)))
        (t2.mem (matMagBase (pInst inst) + (a.val * (inst.game.r + 1) + b.val)))
        ((Cslib.LinearAlgebra.bareissElimCols
          (halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π))
          c).table.entry a.val b.val)) :
    let p := pInst inst
    let T := halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π)
    let bSt' := Cslib.LinearAlgebra.bareissElimCols T (c + 1)
    BareissCellSafe w ((p, c, i, piv, det), j) t2 ∧
      Memory.FramedTriple w t2 (bareissCellStep ((p, c, i, piv, det), j)) 8
        (Set.Ico (nextSignBase p) (metaBase p))
        fun jj t3 => jj = j + 1 ∧
          IsCanonSM (t3.mem (nextSignBase p + (i * (p.r + 1) + j)))
            (t3.mem (nextMagBase p + (i * (p.r + 1) + j))) (bSt'.table.entry i j) ∧
          ∀ a, a ≠ nextSignBase p + (i * (p.r + 1) + j) →
            a ≠ nextMagBase p + (i * (p.r + 1) + j) → t3.mem a = t2.mem a := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  have ⟨hw, hwpow, _, _, hfr_t2⟩ := ht2_base
  have hA_props := inst.game.permActiveMatrix_isHalfAvgAbsorbing π
  let T := halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π)
  let bSt := Cslib.LinearAlgebra.bareissElimCols T c
  let bSt' := Cslib.LinearAlgebra.bareissElimCols T (c + 1)
  have hstep_c := mmatrix_bareiss_step_eq hA_props.1 hA_props.2.1 hA_props.2.2 hc
  have hcell_le : ∀ (a : Fin inst.game.r) (b : Fin (inst.game.r + 1)),
      t2.mem (matMagBase p + (a.val * (p.r + 1) + b.val)) ≤ 2 ^ p.r := fun a b => by
    rw [isCanonSM_natAbs (hmat2 a b)]; exact bareiss_entry_natAbs_le (Nat.le_of_lt hc) a b
  have hmul_ij := mat_idx_lt (r := p.r) hi (Nat.le_of_lt_succ hj)
  have hmul_ic := mat_idx_lt (r := p.r) hi (Nat.le_of_lt hc)
  have hmul_cj := mat_idx_lt (r := p.r) hc (Nat.le_of_lt_succ hj)
  have hma_le : t2.mem (matMagBase p + (i * (p.r + 1) + j)) ≤ 2 ^ p.r := hcell_le ⟨i, hi⟩ ⟨j, hj⟩
  have hmb_le : t2.mem (matMagBase p + (i * (p.r + 1) + c)) ≤ 2 ^ p.r :=
    hcell_le ⟨i, hi⟩ ⟨c, Nat.lt_succ_of_lt hc⟩
  have hmc_le : t2.mem (matMagBase p + (c * (p.r + 1) + j)) ≤ 2 ^ p.r := hcell_le ⟨c, hc⟩ ⟨j, hj⟩
  have hsm_a : IsCanonSM (t2.mem (matSignBase p + (i * (p.r + 1) + j)))
      (t2.mem (matMagBase p + (i * (p.r + 1) + j))) (bSt.table.entry i j) := hmat2 ⟨i, hi⟩ ⟨j, hj⟩
  have hsm_b : IsCanonSM (t2.mem (matSignBase p + (i * (p.r + 1) + c)))
      (t2.mem (matMagBase p + (i * (p.r + 1) + c))) (bSt.table.entry i c) :=
    hmat2 ⟨i, hi⟩ ⟨c, Nat.lt_succ_of_lt hc⟩
  have hsm_c : IsCanonSM (t2.mem (matSignBase p + (c * (p.r + 1) + j)))
      (t2.mem (matMagBase p + (c * (p.r + 1) + j))) (bSt.table.entry c j) := hmat2 ⟨c, hc⟩ ⟨j, hj⟩
  have hsa_le1 : t2.mem (matSignBase p + (i * (p.r + 1) + j)) ≤ 1 := by
    rcases hsm_a.1 with h | h <;> omega
  have hp12_le : piv * t2.mem (matMagBase p + (i * (p.r + 1) + j)) +
      t2.mem (matMagBase p + (i * (p.r + 1) + c)) *
        t2.mem (matMagBase p + (c * (p.r + 1) + j)) ≤ 2 ^ (2 * p.r + 3) := by
    have h1 : piv * t2.mem (matMagBase p + (i * (p.r + 1) + j)) ≤ 2 ^ p.r * 2 ^ p.r :=
      Nat.mul_le_mul hpiv_le hma_le
    have h2 : t2.mem (matMagBase p + (i * (p.r + 1) + c)) *
        t2.mem (matMagBase p + (c * (p.r + 1) + j)) ≤ 2 ^ p.r * 2 ^ p.r :=
      Nat.mul_le_mul hmb_le hmc_le
    have hpow2 : 2 ^ p.r * 2 ^ p.r + 2 ^ p.r * 2 ^ p.r ≤ 2 ^ (2 * p.r + 3) := by
      calc 2 ^ p.r * 2 ^ p.r + 2 ^ p.r * 2 ^ p.r = 2 ^ (2 * p.r + 1) := by
            rw [← two_mul, ← pow_add, show p.r + p.r = 2 * p.r by omega, pow_succ, mul_comm]
        _ ≤ 2 ^ (2 * p.r + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨⟨ht2_base, hc, hi, Nat.le_of_lt_succ hj, hdet_pos, hpiv_le, hma_le, hmb_le, hmc_le⟩, ?_⟩
  unfold bareissCellStep
  framed_triple
  all_goals try first
    | exact Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩
    | ssg_omega
  · have hic : i = c := ‹_›
    refine ⟨rfl, ?_, fun a ha1 ha2 => by
      dsimp only; rw [Function.update_of_ne ha2, Function.update_of_ne ha1]⟩
    dsimp only; rw [Function.update_of_ne (by ssg_omega), Function.update_self,
      Function.update_self]
    have he := hstep_c.2.1 ⟨i, hi⟩ ⟨j, hj⟩; dsimp only at he; rw [ite_eq_left hic] at he
    rw [he]; exact hsm_a
  all_goals
    have hine : i ≠ c := ‹_›
    have hdvd := hstep_c.2.2 ⟨i, hi⟩ hine ⟨j, hj⟩; rw [← hdet_eq, ← hpiv_eq] at hdvd
    have hcell_sm := signedBareiss_cell_eq hsm_a hsm_b hsm_c hdet_pos hdvd
    have he := hstep_c.2.1 ⟨i, hi⟩ ⟨j, hj⟩; dsimp only at he
    rw [ite_eq_right hine, ← hdet_eq, ← hpiv_eq] at he; rw [← he] at hcell_sm
    refine ⟨rfl, ?_, fun a ha1 ha2 => by
      dsimp only; rw [Function.update_of_ne ha2, Function.update_of_ne ha1]⟩
    dsimp only; rw [Function.update_of_ne (by ssg_omega), Function.update_self,
      Function.update_self]
    dsimp only [signedBareissCell] at hcell_sm
    first
    | (have h1 : t2.mem (matSignBase p + (i * (p.r + 1) + j)) =
          if t2.mem (matSignBase p + (i * (p.r + 1) + c)) =
            t2.mem (matSignBase p + (c * (p.r + 1) + j)) then 1 else 0 := ‹_›
       rwa [ite_eq_left h1] at hcell_sm)
    | (have h1 : t2.mem (matSignBase p + (i * (p.r + 1) + j)) ≠
          if t2.mem (matSignBase p + (i * (p.r + 1) + c)) =
            t2.mem (matSignBase p + (c * (p.r + 1) + j)) then 1 else 0 := ‹_›
       have h2 : t2.mem (matMagBase p + (i * (p.r + 1) + c)) *
          t2.mem (matMagBase p + (c * (p.r + 1) + j)) ≤
          piv * t2.mem (matMagBase p + (i * (p.r + 1) + j)) := ‹_›
       rwa [ite_eq_right h1, ite_eq_left h2] at hcell_sm)
    | (have h1 : t2.mem (matSignBase p + (i * (p.r + 1) + j)) ≠
          if t2.mem (matSignBase p + (i * (p.r + 1) + c)) =
            t2.mem (matSignBase p + (c * (p.r + 1) + j)) then 1 else 0 := ‹_›
       have h2 : ¬(t2.mem (matMagBase p + (i * (p.r + 1) + c)) *
          t2.mem (matMagBase p + (c * (p.r + 1) + j)) ≤
          piv * t2.mem (matMagBase p + (i * (p.r + 1) + j))) := ‹_›
       rwa [ite_eq_right h1, ite_eq_right h2] at hcell_sm)

private theorem bareissRowInner_spec {inst : SSGInstance} {w c i piv det : ℕ}
    {π : Equiv.Perm (Fin inst.game.r)} {t1 : Memory.State}
    (hc : c < inst.game.r) (hi : i < inst.game.r)
    (ht1_base : ssgBaseSafe w (pInst inst) t1) (hdet_pos : 0 < det)
    (hdet_eq : (det : ℤ) = (Cslib.LinearAlgebra.bareissElimCols
      (halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π)) c).pivotDet)
    (hpiv_le : piv ≤ 2 ^ inst.game.r)
    (hpiv_eq : (piv : ℤ) = (Cslib.LinearAlgebra.bareissElimCols
      (halfAvgSystemTable (inst.game.permActiveMatrix π)
        (inst.game.permActiveRhs π)) c).table.entry c c)
    (hmat1 : ∀ a : Fin inst.game.r, ∀ b : Fin (inst.game.r + 1),
      IsCanonSM (t1.mem (matSignBase (pInst inst) + (a.val * (inst.game.r + 1) + b.val)))
        (t1.mem (matMagBase (pInst inst) + (a.val * (inst.game.r + 1) + b.val)))
        ((Cslib.LinearAlgebra.bareissElimCols
          (halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π))
          c).table.entry a.val b.val))
    (hprev : ∀ a : Fin inst.game.r, a.val < i → ∀ b : Fin (inst.game.r + 1),
      IsCanonSM (t1.mem (nextSignBase (pInst inst) + (a.val * (inst.game.r + 1) + b.val)))
        (t1.mem (nextMagBase (pInst inst) + (a.val * (inst.game.r + 1) + b.val)))
        ((Cslib.LinearAlgebra.bareissElimCols
          (halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π))
          (c + 1)).table.entry a.val b.val)) :
    let p := pInst inst
    let bSt' := Cslib.LinearAlgebra.bareissElimCols
      (halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π)) (c + 1)
    iterationSafe bareissCellStep BareissCellSafe w (p, c, i, piv, det) (p.r + 1) 0 t1 ∧
      Memory.FramedTriple w t1 (iterate bareissCellStep (p, c, i, piv, det) (p.r + 1) 0)
        (8 * (p.r + 1)) (Set.Ico (nextSignBase p) (metaBase p))
        fun _ t2 => ∀ a : Fin inst.game.r, a.val < i + 1 → ∀ b : Fin (inst.game.r + 1),
          IsCanonSM (t2.mem (nextSignBase p + (a.val * (p.r + 1) + b.val)))
            (t2.mem (nextMagBase p + (a.val * (p.r + 1) + b.val))) (bSt'.table.entry a.val b.val) :=
              by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  let T := halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π)
  let bSt := Cslib.LinearAlgebra.bareissElimCols T c
  let bSt' := Cslib.LinearAlgebra.bareissElimCols T (c + 1)
  have hfr_t1 : memEnd p ≤ t1.frontier := ht1_base.2.2.2.2
  exact Memory.FramedTriple.iterate (w := w) (s := t1)
    (d := (p, c, i, piv, det)) (n := p.r + 1) (a₀ := 0) (body := bareissCellStep)
    (safe := BareissCellSafe) (c := 8) (S := Set.Ico (nextSignBase p) (metaBase p))
    (Q := fun _ t2 =>
      ∀ a : Fin inst.game.r, a.val < i + 1 → ∀ b : Fin (inst.game.r + 1),
        IsCanonSM (t2.mem (nextSignBase p + (a.val * (p.r + 1) + b.val)))
          (t2.mem (nextMagBase p + (a.val * (p.r + 1) + b.val))) (bSt'.table.entry a.val b.val))
    (fun j jj t2 => jj = j ∧
      (∀ a : Fin inst.game.r, a.val < i → ∀ b : Fin (inst.game.r + 1),
        IsCanonSM (t2.mem (nextSignBase p + (a.val * (p.r + 1) + b.val)))
          (t2.mem (nextMagBase p + (a.val * (p.r + 1) + b.val))) (bSt'.table.entry a.val b.val)) ∧
      (∀ b : Fin (inst.game.r + 1), b.val < j →
        IsCanonSM (t2.mem (nextSignBase p + (i * (p.r + 1) + b.val)))
          (t2.mem (nextMagBase p + (i * (p.r + 1) + b.val))) (bSt'.table.entry i b.val)))
    ⟨rfl, hprev, fun _ h => by omega⟩
    (fun j hj jj t2 ⟨hjj, hprev2, hcur2⟩ hmod2 => by
      subst jj
      have ht2_base := ssgBaseSafe_of_modifies ht1_base hmod2
      have hmat2 : ∀ a : Fin inst.game.r, ∀ b : Fin (inst.game.r + 1),
          IsCanonSM (t2.mem (matSignBase p + (a.val * (p.r + 1) + b.val)))
            (t2.mem (matMagBase p + (a.val * (p.r + 1) + b.val))) (bSt.table.entry a.val b.val) :=
              fun a b => by
        have hmul := mat_idx_lt (r := p.r) a.isLt (Nat.le_of_lt_succ b.isLt)
        rw [hmod2.2 _ (by ssg_omega) fun hm => by have := (Set.mem_Ico.mp hm).1; ssg_omega,
          hmod2.2 _ (by ssg_omega) fun hm => by have := (Set.mem_Ico.mp hm).1; ssg_omega]
        exact hmat1 a b
      have hstep := bareissCellStep_spec hc hi hj ht2_base hdet_pos hdet_eq hpiv_le hpiv_eq hmat2
      have hmul_ij := mat_idx_lt (r := p.r) hi (Nat.le_of_lt_succ hj)
      refine ⟨hstep.1, hstep.2.mono le_rfl fun jj t3 ⟨hjj', hsm', hoth⟩ =>
        ⟨hjj', fun a ha b => ?_, fun b hb => ?_⟩⟩
      · change ∀ addr, addr ≠ nextSignBase p + (i * (p.r + 1) + j) →
          addr ≠ nextMagBase p + (i * (p.r + 1) + j) → t3.mem addr = t2.mem addr at hoth
        have hne : a.val * (p.r + 1) + b.val ≠ i * (p.r + 1) + j :=
          fun h => by have := (mat_cell_eq_iff hj a b).mpr h; omega
        have hmul_ab := mat_idx_lt (r := p.r) a.isLt (Nat.le_of_lt_succ b.isLt)
        rw [hoth _ (by omega) (by ssg_omega), hoth _ (by ssg_omega) (by omega)]
        exact hprev2 a ha b
      · change ∀ addr, addr ≠ nextSignBase p + (i * (p.r + 1) + j) →
          addr ≠ nextMagBase p + (i * (p.r + 1) + j) → t3.mem addr = t2.mem addr at hoth
        by_cases hbj : b.val = j
        · rw [hbj]; exact hsm'
        · have hne : i * (p.r + 1) + b.val ≠ i * (p.r + 1) + j := by omega
          have hmul_ib := mat_idx_lt (r := p.r) hi (Nat.le_of_lt_succ b.isLt)
          rw [hoth _ (by omega) (by ssg_omega), hoth _ (by ssg_omega) (by omega)]
          exact hcur2 b (by omega))
    (fun _ t2 ⟨_, hprev2, hcur2⟩ _ a ha b => by
      by_cases hai : a.val = i
      · rw [hai]; exact hcur2 b b.isLt
      · exact hprev2 a (by omega) b)

private theorem bareissRowSteps_spec {inst : SSGInstance} {w c : ℕ}
    {π : Equiv.Perm (Fin inst.game.r)} {t : Memory.State} (hc : c < inst.game.r)
    (ht_base : ssgBaseSafe w (pInst inst) t)
    (hmat : ∀ i : Fin inst.game.r, ∀ j : Fin (inst.game.r + 1),
      IsCanonSM (t.mem (matSignBase (pInst inst) + (i.val * (inst.game.r + 1) + j.val)))
        (t.mem (matMagBase (pInst inst) + (i.val * (inst.game.r + 1) + j.val)))
        ((Cslib.LinearAlgebra.bareissElimCols
          (halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π))
          c).table.entry i.val j.val)) :
    let p := pInst inst
    let T := halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π)
    let bSt := Cslib.LinearAlgebra.bareissElimCols T c
    let bSt' := Cslib.LinearAlgebra.bareissElimCols T (c + 1)
    let piv := t.mem (matMagBase p + (c * (p.r + 1) + c))
    let det := bSt.pivotDet.toNat
    iterationSafe bareissRowStep BareissRowSafe w (p, c, piv, det) p.r 0 t ∧
      Memory.FramedTriple w t (iterate bareissRowStep (p, c, piv, det) p.r 0)
        ((1 + 8 * (p.r + 1)) * p.r) (Set.Ico (nextSignBase p) (metaBase p))
        fun _ t1 => ∀ a : Fin inst.game.r, ∀ b : Fin (inst.game.r + 1),
          IsCanonSM (t1.mem (nextSignBase p + (a.val * (p.r + 1) + b.val)))
            (t1.mem (nextMagBase p + (a.val * (p.r + 1) + b.val)))
            (bSt'.table.entry a.val b.val) := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  have ⟨hw, _, _, _, hfr_t⟩ := ht_base
  have hA_props := inst.game.permActiveMatrix_isHalfAvgAbsorbing π
  let T := halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π)
  let bSt := Cslib.LinearAlgebra.bareissElimCols T c
  let bSt' := Cslib.LinearAlgebra.bareissElimCols T (c + 1)
  have hbnd_c := (mmatrix_bareiss_nopivot_bound hA_props.1 hA_props.2.1 hA_props.2.2).1 c
    (Nat.le_of_lt hc)
  let det := bSt.pivotDet.toNat
  have hdet1 : 1 ≤ bSt.pivotDet := hbnd_c.2.2.1
  have hdet_pos : 0 < det := by omega
  have hdet_eq : (det : ℤ) = bSt.pivotDet := by omega
  let piv := t.mem (matMagBase p + (c * (p.r + 1) + c))
  have hcc_sm := hmat ⟨c, hc⟩ ⟨c, Nat.lt_succ_of_lt hc⟩
  have hpiv_eq : (piv : ℤ) = bSt.table.entry c c :=
    (isCanonSM_of_nonneg hcc_sm (by
      have := hbnd_c.2.2.2.2.1 ⟨c, hc⟩ le_rfl
      dsimp only [bSt, T] at this ⊢; omega)).2
  have hpiv_le : piv ≤ 2 ^ p.r := by
    change t.mem (matMagBase p + (c * (p.r + 1) + c)) ≤ 2 ^ p.r
    rw [isCanonSM_natAbs hcc_sm]
    exact bareiss_entry_natAbs_le (Nat.le_of_lt hc) ⟨c, hc⟩ ⟨c, Nat.lt_succ_of_lt hc⟩
  exact Memory.FramedTriple.iterate (w := w) (s := t) (d := (p, c, piv, det))
    (n := p.r) (a₀ := 0) (body := bareissRowStep) (safe := BareissRowSafe)
    (c := 1 + 8 * (p.r + 1)) (S := Set.Ico (nextSignBase p) (metaBase p))
    (Q := fun _ t1 => ∀ a : Fin inst.game.r, ∀ b : Fin (inst.game.r + 1),
      IsCanonSM (t1.mem (nextSignBase p + (a.val * (p.r + 1) + b.val)))
        (t1.mem (nextMagBase p + (a.val * (p.r + 1) + b.val))) (bSt'.table.entry a.val b.val))
    (fun i idx t1 => idx = i ∧
      ∀ a : Fin inst.game.r, a.val < i → ∀ b : Fin (inst.game.r + 1),
        IsCanonSM (t1.mem (nextSignBase p + (a.val * (p.r + 1) + b.val)))
          (t1.mem (nextMagBase p + (a.val * (p.r + 1) + b.val))) (bSt'.table.entry a.val b.val))
    ⟨rfl, fun _ h => by omega⟩
    (fun i hi idx t1 ⟨hidx, hprev⟩ hmod1 => by
      subst idx
      have ht1_base := ssgBaseSafe_of_modifies ht_base hmod1
      have hfr_t1 : memEnd p ≤ t1.frontier := ht1_base.2.2.2.2
      have hmat1 : ∀ a : Fin inst.game.r, ∀ b : Fin (inst.game.r + 1),
          IsCanonSM (t1.mem (matSignBase p + (a.val * (p.r + 1) + b.val)))
            (t1.mem (matMagBase p + (a.val * (p.r + 1) + b.val))) (bSt.table.entry a.val b.val) :=
              fun a b => by
        have hmul := mat_idx_lt (r := p.r) a.isLt (Nat.le_of_lt_succ b.isLt)
        rw [hmod1.2 _ (by ssg_omega) fun hm => by have := (Set.mem_Ico.mp hm).1; ssg_omega,
          hmod1.2 _ (by ssg_omega) fun hm => by have := (Set.mem_Ico.mp hm).1; ssg_omega]
        exact hmat a b
      have hBCells :=
        bareissRowInner_spec hc hi ht1_base hdet_pos hdet_eq hpiv_le hpiv_eq hmat1 hprev
      refine ⟨⟨ht1_base, hc, hi, hBCells.1⟩, ?_⟩
      unfold bareissRowStep
      refine (framedTriple_read_bind (by ssg_omega) (hw.of_le (by ssg_omega)) rfl <|
        Memory.FramedTriple.call (c₂ := 0) hBCells.2 Set.Subset.rfl
          fun _ t2 hpost2 _ => Memory.FramedTriple.pure (S := Set.Ico (nextSignBase p) (metaBase p))
            ⟨rfl, hpost2⟩).mono (by dsimp only [p]; omega) fun _ _ h => h)
    (fun _ t1 ⟨_, hpost⟩ _ a b => hpost a a.isLt b)

private theorem copyNextLoop_spec {inst : SSGInstance} {w c : ℕ}
    {π : Equiv.Perm (Fin inst.game.r)} {tNext : Memory.State} (hc : c < inst.game.r)
    (htNext_base : ssgBaseSafe w (pInst inst) tNext)
    (htNext_post : ∀ a : Fin inst.game.r, ∀ b : Fin (inst.game.r + 1),
      IsCanonSM (tNext.mem (nextSignBase (pInst inst) + (a.val * (inst.game.r + 1) + b.val)))
        (tNext.mem (nextMagBase (pInst inst) + (a.val * (inst.game.r + 1) + b.val)))
        ((Cslib.LinearAlgebra.bareissElimCols
          (halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π))
          (c + 1)).table.entry a.val b.val)) :
    let p := pInst inst
    let bSt' := Cslib.LinearAlgebra.bareissElimCols
      (halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π)) (c + 1)
    iterationSafe copyNextStep CopyNextSafe w p (p.r * (p.r + 1)) 0 tNext ∧
      Memory.FramedTriple w tNext (iterate copyNextStep p (p.r * (p.r + 1)) 0)
        (4 * (p.r * (p.r + 1))) (Set.Ico (matSignBase p) (nextSignBase p))
        fun _ t2 => ∀ a : Fin inst.game.r, ∀ b : Fin (inst.game.r + 1),
          IsCanonSM (t2.mem (matSignBase p + (a.val * (p.r + 1) + b.val)))
            (t2.mem (matMagBase p + (a.val * (p.r + 1) + b.val))) (bSt'.table.entry a.val b.val) :=
              by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  have ⟨hw, hwpow, _, _, _⟩ := htNext_base
  let bSt' := Cslib.LinearAlgebra.bareissElimCols
    (halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π)) (c + 1)
  have hpow_le : 2 ^ p.r ≤ 2 ^ (2 * p.r + 3) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Memory.FramedTriple.iterate (w := w) (s := tNext) (d := p)
    (n := p.r * (p.r + 1)) (a₀ := 0) (body := copyNextStep) (safe := CopyNextSafe) (c := 4)
    (S := Set.Ico (matSignBase p) (nextSignBase p))
    (Q := fun _ t2 => ∀ a : Fin inst.game.r, ∀ b : Fin (inst.game.r + 1),
      IsCanonSM (t2.mem (matSignBase p + (a.val * (p.r + 1) + b.val)))
        (t2.mem (matMagBase p + (a.val * (p.r + 1) + b.val))) (bSt'.table.entry a.val b.val))
    (fun k idx t2 => idx = k ∧
      ∀ q < k, t2.mem (matSignBase p + q) = tNext.mem (nextSignBase p + q) ∧
        t2.mem (matMagBase p + q) = tNext.mem (nextMagBase p + q))
    ⟨rfl, fun _ h => by omega⟩
    (fun k hk idx t2 ⟨hidx, hcopied⟩ hmod2 => by
      subst idx
      have ht2_base := ssgBaseSafe_of_modifies htNext_base hmod2
      have hfr_t2 : memEnd p ≤ t2.frontier := ht2_base.2.2.2.2
      have hfr_tn : memEnd p ≤ tNext.frontier := htNext_base.2.2.2.2
      have ha_lt : k / (p.r + 1) < inst.game.r := Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm]
        exact hk)
      have hb_lt : k % (p.r + 1) < inst.game.r + 1 := Nat.mod_lt _ (Nat.succ_pos _)
      have hdecomp : k / (p.r + 1) * (p.r + 1) + k % (p.r + 1) = k := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod k (p.r + 1)
      have hnext_s_eq : t2.mem (nextSignBase p + k) = tNext.mem (nextSignBase p + k) :=
        hmod2.2 _ (by ssg_omega) fun hm => by have := (Set.mem_Ico.mp hm).2; ssg_omega
      have hnext_m_eq : t2.mem (nextMagBase p + k) = tNext.mem (nextMagBase p + k) :=
        hmod2.2 _ (by ssg_omega) fun hm => by have := (Set.mem_Ico.mp hm).2; ssg_omega
      have hsm_k : IsCanonSM (tNext.mem (nextSignBase p + k)) (tNext.mem (nextMagBase p + k))
          (bSt'.table.entry (k / (p.r + 1)) (k % (p.r + 1))) := by
        have h := htNext_post ⟨k / (p.r + 1), ha_lt⟩ ⟨k % (p.r + 1), hb_lt⟩
        change IsCanonSM (tNext.mem (nextSignBase p + (k / (p.r + 1) * (p.r + 1) + k % (p.r + 1))))
          (tNext.mem (nextMagBase p + (k / (p.r + 1) * (p.r + 1) + k % (p.r + 1))))
          (bSt'.table.entry (k / (p.r + 1)) (k % (p.r + 1))) at h
        rwa [hdecomp] at h
      have hm_fits : Fits w (t2.mem (nextMagBase p + k)) := by
        rw [hnext_m_eq, isCanonSM_natAbs hsm_k]
        exact hwpow.of_le ((bareiss_entry_natAbs_le hc ⟨k / (p.r + 1), ha_lt⟩ ⟨k % (p.r +
          1), hb_lt⟩).trans hpow_le)
      have hs_fits : Fits w (t2.mem (nextSignBase p + k)) := by
        rw [hnext_s_eq]; rcases hsm_k.1 with h | h <;> exact hw.of_le (by ssg_omega)
      refine ⟨⟨ht2_base, hk⟩, ?_⟩
      unfold copyNextStep
      framed_triple
      all_goals try first
        | exact Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩
        | ssg_omega
      refine ⟨rfl, fun q hq => ?_⟩
      dsimp only
      by_cases hqk : q = k
      · subst hqk
        rw [Function.update_of_ne (by ssg_omega), Function.update_self, Function.update_self,
          hnext_s_eq, hnext_m_eq]
        exact ⟨rfl, rfl⟩
      · rw [Function.update_of_ne (by ssg_omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by ssg_omega)]
        exact hcopied q (by omega))
    (fun _ t2 ⟨_, hcopied⟩ _ a b => by
      obtain ⟨h1, h2⟩ := hcopied _ (mat_idx_lt a.isLt (Nat.le_of_lt_succ b.isLt))
      rw [h1, h2]; exact htNext_post a b)

private theorem bareissCols_post {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {res : ℕ × ℕ} {t : Memory.State}
    (hres : res = (inst.game.r, (inst.game.permBareissState π).pivotDet.toNat))
    (hmat : ∀ i : Fin inst.game.r, ∀ j : Fin (inst.game.r + 1),
      IsCanonSM (t.mem (matSignBase (pInst inst) + (i.val * (inst.game.r + 1) + j.val)))
        (t.mem (matMagBase (pInst inst) + (i.val * (inst.game.r + 1) + j.val)))
        ((inst.game.permBareissState π).table.entry i.val j.val)) :
    BareissResultIntact inst π res.2 t := by
  have hA := inst.game.permActiveMatrix_isHalfAvgAbsorbing π
  have hbnd_r := (mmatrix_bareiss_nopivot_bound hA.1 hA.2.1 hA.2.2).1 inst.game.r le_rfl
  have hres2 : res.2 = (inst.game.permBareissState π).pivotDet.toNat := congrArg Prod.snd hres
  have hdet1 : 1 ≤ (inst.game.permBareissState π).pivotDet := hbnd_r.2.2.1
  have hdet2 : (inst.game.permBareissState π).pivotDet ≤ (2 : ℤ) ^ inst.game.r := hbnd_r.2.2.2.1
  refine ⟨by omega, ?_, by omega, fun k => ?_, fun k => ?_⟩
  · have : ((res.2 : ℕ) : ℤ) ≤ (2 : ℤ) ^ inst.game.r := by omega
    exact_mod_cast this
  · simpa only [Fin.val_last] using isCanonSM_of_nonneg (hmat k (Fin.last inst.game.r))
      (hbnd_r.2.2.2.2.2.2.1 k)
  · have h1 := isCanonSM_natAbs (hmat k (Fin.last inst.game.r))
    simpa only [Fin.val_last] using h1 ▸ bareiss_entry_natAbs_le (π :=
      π) le_rfl k (Fin.last inst.game.r)

private theorem bareissCols_spec {inst : SSGInstance} {w : ℕ}
    {π : Equiv.Perm (Fin inst.game.r)} {s3 : Memory.State}
    (hs3_base : ssgBaseSafe w (pInst inst) s3)
    (hs3_mat : ∀ i : Fin inst.game.r, ∀ j : Fin (inst.game.r + 1),
      IsCanonSM (s3.mem (matSignBase (pInst inst) + (i.val * (inst.game.r + 1) + j.val)))
        (s3.mem (matMagBase (pInst inst) + (i.val * (inst.game.r + 1) + j.val)))
        ((halfAvgSystemTable (inst.game.permActiveMatrix π)
          (inst.game.permActiveRhs π)).entry i.val j.val)) :
    iterationSafe bareissColStep BareissColSafe w (pInst inst) (pInst inst).r (0, 1) s3 ∧
      Memory.FramedTriple w s3 (iterate bareissColStep (pInst inst) (pInst inst).r (0, 1))
        ((1 + (pInst inst).r * (1 + 8 * ((pInst inst).r + 1)) +
          4 * ((pInst inst).r * ((pInst inst).r + 1))) * (pInst inst).r)
        (Set.Ico (matSignBase (pInst inst)) (metaBase (pInst inst)))
        fun res t => BareissResultIntact inst π res.2 t := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  have ⟨hw, _, _, _, _⟩ := hs3_base
  have hA_props := inst.game.permActiveMatrix_isHalfAvgAbsorbing π
  let T := halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π)
  exact Memory.FramedTriple.iterate (w := w) (s := s3) (d := p) (n := p.r)
    (a₀ := (0, 1)) (body := bareissColStep) (safe := BareissColSafe)
    (c := 1 + p.r * (1 + 8 * (p.r + 1)) + 4 * (p.r * (p.r + 1)))
    (S := Set.Ico (matSignBase p) (metaBase p))
    (Q := fun res t => BareissResultIntact inst π res.2 t)
    (fun c st t =>
      let bSt := Cslib.LinearAlgebra.bareissElimCols T c
      st = (c, bSt.pivotDet.toNat) ∧
      ∀ i : Fin inst.game.r, ∀ j : Fin (inst.game.r + 1),
        IsCanonSM (t.mem (matSignBase p + (i.val * (p.r + 1) + j.val)))
          (t.mem (matMagBase p + (i.val * (p.r + 1) + j.val))) (bSt.table.entry i.val j.val))
    ⟨by simp [Cslib.LinearAlgebra.bareissElimCols, Cslib.LinearAlgebra.bareissInit],
      fun i j => by simpa [Cslib.LinearAlgebra.bareissElimCols,
        Cslib.LinearAlgebra.bareissInit] using hs3_mat i j⟩
    (fun c hc st t ⟨hst, hmat⟩ hmod => by
      subst hst
      have ht_base := ssgBaseSafe_of_modifies hs3_base hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      let bSt := Cslib.LinearAlgebra.bareissElimCols T c
      let bSt' := Cslib.LinearAlgebra.bareissElimCols T (c + 1)
      have hbnd_c := (mmatrix_bareiss_nopivot_bound hA_props.1 hA_props.2.1 hA_props.2.2).1 c
        (Nat.le_of_lt hc)
      have hstep_c := mmatrix_bareiss_step_eq hA_props.1 hA_props.2.1 hA_props.2.2 hc
      let det := bSt.pivotDet.toNat
      let piv := t.mem (matMagBase p + (c * (p.r + 1) + c))
      have hpiv_eq : (piv : ℤ) = bSt.table.entry c c :=
        (isCanonSM_of_nonneg (hmat ⟨c, hc⟩ ⟨c, Nat.lt_succ_of_lt hc⟩)
          (by have := hbnd_c.2.2.2.2.1 ⟨c, hc⟩ le_rfl; dsimp only [bSt, T] at this ⊢; omega)).2
      have hBRows := bareissRowSteps_spec hc ht_base hmat
      let tNext := runState t (iterate bareissRowStep (p, c, piv, det) p.r 0)
      have htNext_base :=
        ssgBaseSafe_of_modifies ht_base (framedTriple_iff_realization.mp hBRows.2).2.2.1
      have hCopy := copyNextLoop_spec hc htNext_base
        (framedTriple_iff_realization.mp hBRows.2).2.2.2
      have hmul_cc := mat_idx_lt hc (Nat.le_of_lt hc)
      refine ⟨⟨ht_base, hc, hBRows.1, hCopy.1⟩, ?_⟩
      unfold bareissColStep
      have hDetNext : (c + 1, piv) = (c + 1, bSt'.pivotDet.toNat) := by
        have h1 : bSt'.pivotDet = bSt.table.entry c c := hstep_c.1
        congr 1; omega
      refine (framedTriple_read_bind (by ssg_omega) (hw.of_le (by ssg_omega)) rfl <|
        Memory.FramedTriple.seq (k := fun _ => do
          let _ ← iterate copyNextStep p (p.r * (p.r + 1)) 0
          pure (c + 1, piv)) hBRows.2
          (fun a ha => Set.mem_Ico.mpr
            ⟨le_trans (by ssg_omega) (Set.mem_Ico.mp ha).1, (Set.mem_Ico.mp ha).2⟩)
          (Memory.FramedTriple.seq (c₂ := 0) (k := fun _ => pure (c + 1, piv)) hCopy.2
            (fun a ha => Set.mem_Ico.mpr
              ⟨(Set.mem_Ico.mp ha).1, lt_of_lt_of_le (Set.mem_Ico.mp ha).2 (by ssg_omega)⟩)
            (Memory.FramedTriple.pure (S := Set.Ico (matSignBase p) (metaBase p))
              ⟨hDetNext, (framedTriple_iff_realization.mp hCopy.2).2.2.2⟩))).mono
        (by dsimp only [p]; rw [Nat.mul_comm (1 + 8 * (inst.game.r + 1)) inst.game.r]; omega)
        fun _ _ h => h)
    (fun res t ⟨hres, hmat⟩ _ => bareissCols_post hres hmat)

/-- Functional and `O((r + 1) ^ 3)` cost specification for `runActiveReachAndBareiss`. -/
theorem runActiveReachAndBareiss_spec {inst : SSGInstance} {w : ℕ} {l : List ℕ}
    {s₀ : Memory.State} (hin : InputIntact inst s₀) (hrand : RandListIntact inst s₀)
    (hperm : PermIntact inst l s₀) (hbase : ssgBaseSafe w (pInst inst) s₀)
    (hattr : AttrResultIntact inst (permOfList hperm.1) s₀) :
    RunBareissSafe w (pInst inst) s₀ ∧
      Memory.FramedTriple w s₀ (runActiveReachAndBareiss (pInst inst))
        (28 * (inst.game.r + 1) ^ 3)
        (Set.Ico (reachBase (pInst inst)) (metaBase (pInst inst)))
        fun det t => BareissResultIntact inst (permOfList hperm.1) det t := by
  set p := pInst inst
  have hpn : p.n = inst.game.n := rfl
  have hpm : p.m = inst.game.m := rfl
  have hpr : p.r = inst.game.r := rfl
  let π := permOfList hperm.1
  have hBuild := buildMatRows_spec hin hrand hperm hbase hattr
  let s1 := runState s₀ (iterate buildMatRowStep p p.r 0)
  have hs1_mod := (framedTriple_iff_realization.mp hBuild.2).2.2.1
  have ⟨hs1_mat, hs1_reach⟩ := (framedTriple_iff_realization.mp hBuild.2).2.2.2
  have hs1_base := ssgBaseSafe_of_modifies hbase hs1_mod
  have hReach := reachPasses_spec hs1_base hs1_mat hs1_reach
  let s2 := runState s1 (iterate reachPassStep p p.r 0)
  have hs2_mod := (framedTriple_iff_realization.mp hReach.2).2.2.1
  have hs2_reach := (framedTriple_iff_realization.mp hReach.2).2.2.2
  have hs2_base := ssgBaseSafe_of_modifies hs1_base hs2_mod
  have hs2_mat : ∀ i : Fin inst.game.r, ∀ j : Fin (inst.game.r + 1),
      IsCanonSM (s2.mem (matSignBase p + (i.val * (inst.game.r + 1) + j.val)))
        (s2.mem (matMagBase p + (i.val * (inst.game.r + 1) + j.val)))
        (rawPermEntry inst.game π i j) := by
    intro i j
    have hmul := mat_idx_lt (r := p.r) i.isLt (Nat.le_of_lt_succ j.isLt)
    have hfr1 : memEnd p ≤ s1.frontier := hs1_base.2.2.2.2
    have hm2 : Memory.Modifies (Set.Ico (reachBase p) (escBase p)) s1 s2 := hs2_mod
    have h1 : s2.mem (matSignBase p + (i.val * (p.r + 1) + j.val)) =
        s1.mem (matSignBase p + (i.val * (p.r + 1) + j.val)) :=
      hm2.2 _ (by ssg_omega) fun hm => by have := (Set.mem_Ico.mp hm).2; ssg_omega
    have h2 : s2.mem (matMagBase p + (i.val * (p.r + 1) + j.val)) =
        s1.mem (matMagBase p + (i.val * (p.r + 1) + j.val)) :=
      hm2.2 _ (by ssg_omega) fun hm => by have := (Set.mem_Ico.mp hm).2; ssg_omega
    change IsCanonSM (s2.mem (matSignBase p + (i.val * (p.r + 1) + j.val)))
      (s2.mem (matMagBase p + (i.val * (p.r + 1) + j.val))) (rawPermEntry inst.game π i j)
    rw [h1, h2]
    exact hs1_mat i j
  have hZeroInact := zeroInactiveRows_spec hs2_base hs2_reach hs2_mat
  let s3 := runState s2 (iterate zeroInactiveRowStep p p.r 0)
  have hs3_mod := (framedTriple_iff_realization.mp hZeroInact.2).2.2.1
  have hs3_mat := (framedTriple_iff_realization.mp hZeroInact.2).2.2.2
  have hs3_base := ssgBaseSafe_of_modifies hs2_base hs3_mod
  have hBareiss := bareissCols_spec hs3_base hs3_mat
  refine ⟨⟨hbase, hBuild.1, hReach.1, hZeroInact.1, hBareiss.1⟩, ?_⟩
  unfold runActiveReachAndBareiss
  have hSubReach : Set.Ico (reachBase p) (escBase p) ⊆ Set.Ico (reachBase p) (metaBase p) :=
    fun a ha => Set.mem_Ico.mpr ⟨(Set.mem_Ico.mp ha).1,
      lt_of_lt_of_le (Set.mem_Ico.mp ha).2 (by ssg_omega)⟩
  have hSubMat : Set.Ico (matSignBase p) (nextSignBase p) ⊆ Set.Ico (reachBase p) (metaBase p) :=
    fun a ha => Set.mem_Ico.mpr ⟨le_trans (by ssg_omega) (Set.mem_Ico.mp ha).1,
      lt_of_lt_of_le (Set.mem_Ico.mp ha).2 (by ssg_omega)⟩
  have hSubBar : Set.Ico (matSignBase p) (metaBase p) ⊆ Set.Ico (reachBase p) (metaBase p) :=
    fun a ha => Set.mem_Ico.mpr ⟨le_trans (by ssg_omega) (Set.mem_Ico.mp ha).1,
      (Set.mem_Ico.mp ha).2⟩
  have hSeq4 := Memory.FramedTriple.call (c₂ := 0) hBareiss.2 hSubBar
    fun res t hres _ => Memory.FramedTriple.pure (S := Set.Ico (reachBase p) (metaBase p)) hres
  have hSeq3 := Memory.FramedTriple.seq (k := fun _ => do
    let res ← iterate bareissColStep p p.r (0, 1)
    pure res.2) hZeroInact.2 hSubMat hSeq4
  have hSeq2 := Memory.FramedTriple.seq (k := fun _ => do
    let _ ← iterate zeroInactiveRowStep p p.r 0
    let res ← iterate bareissColStep p p.r (0, 1)
    pure res.2) hReach.2 hSubReach hSeq3
  have hSeq1 := Memory.FramedTriple.seq (k := fun _ => do
    let _ ← iterate reachPassStep p p.r 0
    let _ ← iterate zeroInactiveRowStep p p.r 0
    let res ← iterate bareissColStep p p.r (0, 1)
    pure res.2) hBuild.2 Set.Subset.rfl hSeq2
  refine hSeq1.mono ?_ fun _ _ h => h
  have hbound : (2 * p.r + 20) * p.r +
      ((1 + p.r * (1 + 4 * p.r)) * p.r +
        ((1 + 4 * (p.r + 1)) * p.r +
          ((1 + p.r * (1 + 8 * (p.r + 1)) + 4 * (p.r * (p.r + 1))) * p.r + 0))) ≤
      28 * (p.r + 1) ^ 3 := by
    have hr3 : 28 * (p.r + 1) ^ 3 = 28 * p.r ^ 3 + 84 * p.r ^ 2 + 84 * p.r + 28 := by ring
    have hlhs : (2 * p.r + 20) * p.r +
        ((1 + p.r * (1 + 4 * p.r)) * p.r +
          ((1 + 4 * (p.r + 1)) * p.r +
            ((1 + p.r * (1 + 8 * (p.r + 1)) + 4 * (p.r * (p.r + 1))) * p.r + 0))) =
        16 * p.r ^ 3 + 20 * p.r ^ 2 + 27 * p.r := by ring
    rw [hr3, hlhs]
    nlinarith [Nat.zero_le (p.r ^ 3), Nat.zero_le (p.r ^ 2)]
  exact hbound


end WordRAMSolver

end Cslib.Algorithms.WordRAM.StochasticGame
