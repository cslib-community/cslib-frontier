/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Strassen.Forms
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.FinCases

/-!
# Strassen control steps, returned-child accumulation, leaf execution, and parent stages

Internal execution lemmas for every individual controller stage composed by `Strassen.Exec`:
output clearing and stack pops, static seven-way phase dispatch, multi-quarter partial-sum
accumulation after a returned child, scalar leaf execution via `CyclicConvolution.exec`,
positive-depth entry (stage 0), intermediate child transitions (stages 1–6), and final parent
return (stage 7).

## Main definitions

* `dispatchBudget`, `dispatchState`: comparison/tag cost and post-dispatch state for `dispatch`.
* `progressValue`: intra-stage partial-sum invariant across the four output quarters.
* `receiveBudget`: coefficient-loop cost for accumulating one returned child product.

## Main results

* `exec_clear`, `exec_pop`, `exec_dispatch`: output clearing, stack return, and phase dispatch.
* `exec_accumulate_quarters`, `exec_accumulate_progress`, `exec_returnedUpdates`: partial-sum
  accumulation of a returned child across its contributing output quarters.
* `exec_leaf`, `exec_step_leaf`: scalar leaf cyclic convolution and full leaf controller step.
* `exec_stage_zero`, `exec_step_entry`, `exec_stage_next`, `exec_stage_finish`: nonleaf parent
  entry, child-to-child transitions, and final return stage.
-/

public section

namespace Cslib.Algorithms.WordRAM.Strassen

open Cslib.WordRAM Cslib.WordRAM.Signed

/-- Clear the actual current output, deriving its end pointer and charging every store.
Only the two cursor registers change. -/
theorem exec_clear {w : ℕ} (x : Data 64) (h0 : x.regs Reg.zero = 0)
    (h1 : x.regs Reg.one = 1) (hw : Fits w (x.regs Reg.output + x.regs Reg.size)) :
    ∃ y, ExecWithin w clear x y (4 * x.regs Reg.size + 4) ∧
      y.mem = WordRAM.clear x.mem (x.regs Reg.output) (x.regs Reg.size) ∧
      ∀ i, i ≠ Reg.address → i ≠ Reg.index → y.regs i = x.regs i := by
  let z := (x.set Reg.address (x.regs Reg.output)).set Reg.index
    (x.regs Reg.output + x.regs Reg.size)
  have hsetup : ExecWithin w
      (ram[ Reg.address ← Reg.output; Reg.index ← Reg.output + Reg.size ]) x z 2 := by
    wram_exec
  have he := zeroFill_exec (x := z) (w := w)
    (cur := Reg.address) (stop := Reg.index) (zero := Reg.zero) (one := Reg.one)
    (by decide) (by decide) (by decide)
    (by wram_simp [z]; exact h0)
    (by wram_simp [z]; exact h1)
    (by wram_simp [z]; omega)
    (by wram_simp [z]; exact hw)
  have hcount : z.regs Reg.index - z.regs Reg.address = x.regs Reg.size := by
    wram_simp [z]
  let y : Data 64 := ⟨Function.update z.regs Reg.address (z.regs Reg.index),
    WordRAM.clear z.mem (z.regs Reg.address) (z.regs Reg.index - z.regs Reg.address)⟩
  refine ⟨y, (hsetup.seq he.within).mono (by rw [hcount]; omega), ?_, fun i ha hi => ?_⟩
  · dsimp only [y]; rw [hcount]; rfl
  · simp only [y, z, Data.set, Function.update_of_ne ha, Function.update_of_ne hi]

/-- Return to the parent or finish the root in three instructions.
The subtraction is charged, and its fit follows from the actual frame pointer. -/
theorem exec_pop {w : ℕ} (x : Data 64) (h7 : x.regs Reg.frameWidth = 7)
    (hw : Fits w (x.regs Reg.frame)) :
    ∃ y, ExecWithin w pop x y 3 ∧ y.mem = x.mem ∧
      y.regs Reg.frame =
        (if x.regs Reg.frames < x.regs Reg.frame then x.regs Reg.frame - 7
          else x.regs Reg.frame) ∧
      y.regs Reg.active =
        (if x.regs Reg.frames < x.regs Reg.frame then x.regs Reg.active else 0) ∧
      ∀ i, i ≠ Reg.frame → i ≠ Reg.active → y.regs i = x.regs i := by
  wram_exec [pop, h7]
  all_goals
    wram_simp [hc]
    exact fun i hf ha => by wram_simp

/-- Comparisons and tag constants executed before the selected real stage. -/
@[expose] def dispatchBudget (phase : Fin 8) : ℕ :=
  if phase.val < 7 then 3 * phase.val + 1 else 20

/-- The tag value actually assigned by the branch chain before entering a stage. -/
@[expose] def dispatchState (phase : Fin 8) (x : Data 64) : Data 64 :=
  if phase.val = 0 then x else x.set Reg.tag (min phase.val 6)

/-- The dispatch prefix only writes the tag register. -/
theorem dispatchState_regs (phase : Fin 8) (x : Data 64) (i : Fin 64) (hi : i ≠ Reg.tag) :
    (dispatchState phase x).regs i = x.regs i := by
  unfold dispatchState
  split
  · rfl
  · exact Function.update_of_ne hi _ _

/-- Comparisons and tag constants never change memory. -/
theorem dispatchState_mem (phase : Fin 8) (x : Data 64) : (dispatchState phase x).mem = x.mem := by
  unfold dispatchState
  split <;> rfl

/-- Follow the actual phase chain, charging every failed comparison and tag assignment.
The stage premise is an internal composition step, discharged by the native stage lemmas. -/
theorem exec_dispatch {w T : ℕ} (phase : Fin 8) (x y : Data 64)
    (hzero : x.regs Reg.zero = 0) (hphase : x.regs Reg.phase = phase.val)
    (hfit : Fits w 6)
    (hstage : ExecWithin w (stage phase) (dispatchState phase x) y T) :
    ExecWithin w dispatch x y (T + dispatchBudget phase) := by
  have hfit_le (v : ℕ) (hv : v ≤ 6) : Fits w v := hfit.of_le hv
  refine WP.execWithin ?_
  unfold dispatch
  fin_cases phase <;>
    simp only [dispatchBudget, dispatchState, Fin.isValue, Fin.reduceFinMk, Fin.zero_eta,
      Fin.mk_one, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceMul, Nat.reduceAdd,
      Nat.min_def, Nat.reduceLeDiff] at hphase hstage ⊢ <;>
    wram_exec [hphase, hzero, hfit_le]
  all_goals refine WP.of_execWithin (y := y) (T := T) ?_ ⟨by omega, rfl⟩
  all_goals simpa only [Data.set_set] using hstage

/-- One actual accumulation updates its selected quarter and preserves all other quarters.
Header and child-buffer facts are derived from the actual register frame theorem. -/
theorem exec_accumulate_quarters {w p k a b out scratch frames frame A B : ℕ}
    (t : Fin 4) (subtract : Bool) (x : Data 64) (u : Fin 4 → ℕ → ℤ) (v : ℕ → ℤ)
    (hx : NodeHeader p (k + 1) a b out scratch frames frame x)
    (hc : ChildBuffers p k scratch x)
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (hu : ∀ s j, j < 4 ^ k * p → (u s j).natAbs ≤ A)
    (hv : ∀ j < 4 ^ k * p, (v j).natAbs ≤ B)
    (hout : ∀ s j, j < 4 ^ k * p →
      x.mem (out + s.val * (4 ^ k * p) + j) = encode (u s j))
    (hprod : ∀ j < 4 ^ k * p, x.mem (scratch + 2 * (4 ^ k * p) + j) = encode (v j))
    (hmag : GenericRAM.Signed.Fits w ((A + B : ℕ) : ℤ))
    (haddr : Fits (w + 2) (addressBound frames frame (k + 1))) :
    ∃ y, ExecWithin (w + 2) (accumulate t.val subtract) x y (26 * (4 ^ k * p) + 10) ∧
      NodeHeader p (k + 1) a b out scratch frames frame y ∧
      ChildBuffers p k scratch y ∧
      (∀ s j, j < 4 ^ k * p → y.mem (out + s.val * (4 ^ k * p) + j) =
        encode (if s = t then if subtract then u s j - v j else u s j + v j else u s j)) ∧
      ∀ d, (d < out + t.val * (4 ^ k * p) ∨
        out + t.val * (4 ^ k * p) + 4 ^ k * p ≤ d) → y.mem d = x.mem d := by
  let q := 4 ^ k * p
  have hsize : 4 ^ (k + 1) * p = 4 * q := by dsimp [q]; rw [pow_succ]; ring
  have ho : out + 4 * q ≤ scratch := by simpa only [hsize] using hl.output_before
  have hs : scratch + 4 * q ≤ frames := by simpa only [hsize] using hl.scratch_before
  have hf := hl.frames_before
  obtain ⟨y, hy, values, frameMem, regs⟩ := exec_accumulate subtract x (u t) v
    hc.quarter_eq t.isLt hmag (hu t) hv
    (by simpa only [hx.output_eq] using hout t)
    (by simpa only [hc.product_eq] using hprod)
    (by rw [hx.output_eq, hc.product_eq]; exact haddr.of_le (by unfold addressBound; omega))
    (Or.inr (by rw [hx.output_eq, hc.product_eq]; omega))
  refine ⟨y, hy, hx.of_regs_eq (fun i hi _ => regs i hi (by rintro rfl; contradiction)),
    hc.of_regs_eq (fun i hi _ => regs i (by omega) (by rintro rfl; contradiction)), ?_,
    fun d hd => frameMem d (by simpa only [hx.output_eq] using hd)⟩
  intro s j hj
  by_cases he : s = t
  · subst s
    simpa only [hx.output_eq, ite_true] using values j hj
  · have hstep {m n : ℕ} (h : m < n) : m * q + q ≤ n * q :=
      Nat.succ_mul m q ▸ Nat.mul_le_mul_right q h
    have hsep : out + s.val * q + j < out + t.val * q ∨
        out + t.val * q + q ≤ out + s.val * q + j := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne he) with h | h <;> have := hstep h <;> omega
    rw [frameMem _ (by simpa only [hx.output_eq] using hsep), hout s j hj, ite_eq_right he]

/-- A quarter has either received the current child or retains its previous partial sum. -/
@[expose] def progressValue (p k : ℕ) (phase : Fin 7) (done : Fin 4 → Bool)
    (u v : ℕ → ℤ) (s : Fin 4) (r : ℕ) : ℤ :=
  if done s then
    Cslib.Algorithms.MatrixMultiplication.Strassen.partialValue p k (phase.val + 1) u v s r
  else Cslib.Algorithms.MatrixMultiplication.Strassen.partialValue p k phase.val u v s r

/-- Both sides of the intra-stage invariant inherit the proved four-contribution bound. -/
theorem progressValue_natAbs_le {p k A B j : ℕ} (phase : Fin 7) (done : Fin 4 → Bool)
    (u v : ℕ → ℤ) (s : Fin 4)
    (hu : ∀ i < 4 ^ (k + 1) * p, (u i).natAbs ≤ A)
    (hv : ∀ i < 4 ^ (k + 1) * p, (v i).natAbs ≤ B) (hj : j < 4 ^ k * p) :
    (progressValue p k phase done u v s j).natAbs ≤
      4 * (p * ((2 * A) * (2 * B)) * 16 ^ k) := by
  unfold progressValue
  split <;> exact Cslib.Algorithms.MatrixMultiplication.Strassen.partialValue_natAbs_le
    u v s (by omega) fun t =>
      Cslib.Algorithms.MatrixMultiplication.Strassen.childProduct_natAbs_le u v t hu hv hj

/-- One actual returned-child update advances exactly one not-yet-updated output quarter.
The child product and complete high-bank header survive the real in-place loop. -/
theorem exec_accumulate_progress {w p k A B a b out scratch frames frame : ℕ}
    (phase : Fin 7) (done : Fin 4 → Bool) (t : Fin 4) (subtract : Bool)
    (x : Data 64) (u v : ℕ → ℤ)
    (hx : NodeHeader p (k + 1) a b out scratch frames frame x)
    (hc : ChildBuffers p k scratch x)
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (hu : ∀ i < 4 ^ (k + 1) * p, (u i).natAbs ≤ A)
    (hv : ∀ i < 4 ^ (k + 1) * p, (v i).natAbs ≤ B)
    (hnot : done t = false)
    (hsign : Cslib.Algorithms.MatrixMultiplication.Strassen.contribution phase t =
      if subtract then -1 else 1)
    (hout : ∀ s j, j < 4 ^ k * p → x.mem (out + s.val * (4 ^ k * p) + j) =
      encode (progressValue p k phase done u v s j))
    (hprod : ∀ j < 4 ^ k * p, x.mem (scratch + 2 * (4 ^ k * p) + j) = encode
      (Cslib.Algorithms.MatrixMultiplication.Strassen.childProduct p k u v phase j))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound p A B (k + 1) : ℤ))
    (haddr : Fits (w + 2) (addressBound frames frame (k + 1))) :
    ∃ y, ExecWithin (w + 2) (accumulate t.val subtract) x y (26 * (4 ^ k * p) + 10) ∧
      NodeHeader p (k + 1) a b out scratch frames frame y ∧
      ChildBuffers p k scratch y ∧
      (∀ s j, j < 4 ^ k * p → y.mem (out + s.val * (4 ^ k * p) + j) =
        encode (progressValue p k phase (Function.update done t true) u v s j)) ∧
      (∀ j < 4 ^ k * p, y.mem (scratch + 2 * (4 ^ k * p) + j) = encode
        (Cslib.Algorithms.MatrixMultiplication.Strassen.childProduct p k u v phase j)) ∧
      ∀ d, (d < out + t.val * (4 ^ k * p) ∨
        out + t.val * (4 ^ k * p) + 4 ^ k * p ≤ d) → y.mem d = x.mem d := by
  let C := p * ((2 * A) * (2 * B)) * 16 ^ k
  have hfit : GenericRAM.Signed.Fits w ((4 * C + C : ℕ) : ℤ) := hmag.of_natAbs_le (by
    have := accumulation_le_magnitudeBound p A B k
    rw [Int.natAbs_natCast]; omega)
  obtain ⟨y, hy, yh, yc, values, memory⟩ := exec_accumulate_quarters t subtract x
    (progressValue p k phase done u v)
    (Cslib.Algorithms.MatrixMultiplication.Strassen.childProduct p k u v phase)
    hx hc hl (fun s j hj => progressValue_natAbs_le phase done u v s hu hv hj)
    (fun j hj => Cslib.Algorithms.MatrixMultiplication.Strassen.childProduct_natAbs_le
      u v phase hu hv hj) hout hprod hfit haddr
  refine ⟨y, hy, yh, yc, fun s j hj => ?_, fun j hj => ?_, memory⟩
  · rw [values s j hj]
    congr 1
    by_cases he : s = t
    · subst s
      simp only [ite_true, progressValue, hnot, Bool.false_eq_true, ite_false,
        Function.update_self,
        Cslib.Algorithms.MatrixMultiplication.Strassen.partialValue_succ, hsign]
      cases subtract <;> simp [sub_eq_add_neg]
    · simp only [he, ite_false, progressValue, Function.update_of_ne he]
  · rw [memory _ (Or.inr ?_), hprod j hj]
    have ho := hl.output_before
    rw [pow_succ', Nat.mul_assoc] at ho; stride_omega [t.isLt]

section
open Cslib.Algorithms.MatrixMultiplication.Strassen
  (childProduct contribution partialValue partialValue_succ)

/-- Five children require two accumulations; the last two require one each. -/
@[expose] def receiveBudget (phase : Fin 7) (q : ℕ) : ℕ :=
  if phase.val < 5 then 52 * q + 20 else 26 * q + 10

/-- The generated return prefixes advance the finite partial-sum invariant. Each contributing
quadrant costs one coefficient loop, for twelve loops over the seven return stages. -/
theorem exec_returnedUpdates {w p k A B a b out scratch frames frame : ℕ}
    (phase : Fin 7) (x : Data 64) (u v : ℕ → ℤ)
    (hx : NodeHeader p (k + 1) a b out scratch frames frame x)
    (hc : ChildBuffers p k scratch x)
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (hu : ∀ i < 4 ^ (k + 1) * p, (u i).natAbs ≤ A)
    (hv : ∀ i < 4 ^ (k + 1) * p, (v i).natAbs ≤ B)
    (hout : ∀ s j, j < 4 ^ k * p → x.mem (out + s.val * (4 ^ k * p) + j) = encode
      (partialValue p k phase.val u v s j))
    (hprod : ∀ j < 4 ^ k * p, x.mem (scratch + 2 * (4 ^ k * p) + j) = encode
      (childProduct p k u v phase j))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound p A B (k + 1) : ℤ))
    (haddr : Fits (w + 2) (addressBound frames frame (k + 1))) :
    ∃ y, ExecWithin (w + 2) (returnedUpdates phase (outputQuarters phase)) x y
        (receiveBudget phase (4 ^ k * p)) ∧
      NodeHeader p (k + 1) a b out scratch frames frame y ∧
      ChildBuffers p k scratch y ∧
      (∀ s j, j < 4 ^ k * p → y.mem (out + s.val * (4 ^ k * p) + j) = encode
        (partialValue p k (phase.val + 1) u v s j)) ∧
      (∀ j < 4 ^ k * p, y.mem (scratch + 2 * (4 ^ k * p) + j) = encode
        (childProduct p k u v phase j)) ∧
      ∀ d, (d < out ∨ out + 4 ^ (k + 1) * p ≤ d) → y.mem d = x.mem d := by
  let q := 4 ^ k * p
  let Val (remaining : List (Fin 4)) (s : Fin 4) (j : ℕ) :=
    progressValue p k phase (fun t => decide (t ∉ remaining)) u v s j
  let Product (y : Data 64) := ∀ j < q, y.mem (scratch + 2 * q + j) =
    encode (childProduct p k u v phase j)
  have run (qs : List (Fin 4)) (distinct : qs.Nodup)
      (nonzero : ∀ t ∈ qs, contribution phase t ≠ 0)
      (s : Data 64) (sh : NodeHeader p (k + 1) a b out scratch frames frame s)
      (sc : ChildBuffers p k scratch s) (sp : Product s)
      (so : ∀ t j, j < q → s.mem (out + t.val * q + j) = encode (Val qs t j)) :
      ∃ y, ExecWithin (w + 2) (returnedUpdates phase qs) s y (qs.length * (26 * q + 10)) ∧
        NodeHeader p (k + 1) a b out scratch frames frame y ∧ ChildBuffers p k scratch y ∧
        (∀ t j, j < q → y.mem (out + t.val * q + j) =
          encode (partialValue p k (phase.val + 1) u v t j)) ∧
        Product y ∧ ∀ d, (d < out ∨ out + 4 ^ (k + 1) * p ≤ d) → y.mem d = s.mem d := by
    induction qs generalizing s with
    | nil =>
      exact ⟨s, ⟨0, Nat.zero_le _, Cslib.Program.Exec.skip⟩, sh, sc,
        by simpa [Val, progressValue] using so, sp, by simp⟩
    | cons t rest ih =>
      obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp distinct
      have sign : ∀ (p : Fin 7) (t : Fin 4),
          contribution p t ≠ 0 →
          contribution p t =
            if contribution p t < 0 then -1 else 1 := by decide
      obtain ⟨m, hm, mh, mc, mo, mp, mf⟩ := exec_accumulate_progress phase
        (fun i => decide (i ∉ t :: rest)) t
        (decide (contribution phase t < 0))
        s u v sh sc hl hu hv (by simp)
        (by simpa using sign phase t (nonzero t (by simp))) so sp hmag haddr
      have mask : Function.update (fun i => decide (i ∉ t :: rest)) t true =
          (fun i => decide (i ∉ rest)) := by
        funext i
        by_cases hi : i = t <;> simp [hi, fresh]
      rw [mask] at mo
      obtain ⟨y, hy, yh, yc, yo, yp, yf⟩ := ih distinct (fun i hi => nonzero i (by simp [hi]))
        m mh mc mp mo
      refine ⟨y, (hm.seq hy).mono ?_, yh, yc, yo, yp, fun d hd => ?_⟩
      · simp only [List.length_cons, Nat.succ_mul, q]
        lia
      · have ht := Nat.mul_le_mul_right q t.isLt
        have hsize : 4 ^ (k + 1) * p = 4 * q := by
          dsimp [q]
          rw [pow_succ]
          ring
        rw [Nat.succ_mul] at ht
        refine (yf d hd).trans (mf d ?_)
        change d < out + t.val * q ∨ out + t.val * q + q ≤ d
        lia
  have mem (t : Fin 4) : t ∈ outputQuarters phase ↔
      contribution phase t ≠ 0 := by simp [outputQuarters]
  have initial (t j) (hj : j < q) : x.mem (out + t.val * q + j) =
      encode (Val (outputQuarters phase) t j) := by
    rw [hout t j hj]
    by_cases ht : t ∈ outputQuarters phase
    · simp [Val, progressValue, ht]
    · have hz := not_ne_iff.mp (mt (mem t).2 ht)
      simp [Val, progressValue, ht, partialValue_succ, hz]
  obtain ⟨y, hy, rest⟩ := run (outputQuarters phase)
    (List.Nodup.filter _ (List.nodup_finRange _))
    (fun t ht => (mem t).mp ht) x hx hc hprod initial
  refine ⟨y, hy.mono ?_, rest⟩
  have len : ∀ ph : Fin 7, (outputQuarters ph).length = if ph.val < 5 then 2 else 1 := by decide
  rw [len, receiveBudget]
  split <;> simp [q]
  lia
end

section
open Cslib.CyclicIntRing

/-- A scalar leaf, including four argument copies, all coefficient operations, and return.
Both input arrays are preserved. The frame and active flag implement the real parent return. -/
theorem exec_leaf {w p A B : ℕ} (x : Data 64) (u v : ℕ → ℤ)
    (hlen : x.regs Reg.modulus = p)
    (hbound : GenericRAM.Signed.Fits w (CyclicConvolution.magnitudeBound p A B : ℤ))
    (hu : ∀ i < p, (u i).natAbs ≤ A) (hv : ∀ i < p, (v i).natAbs ≤ B)
    (hA : ∀ i < p, x.mem (x.regs Reg.inputA + i) = encode (u i))
    (hB : ∀ i < p, x.mem (x.regs Reg.inputB + i) = encode (v i))
    (h2p : Fits (w + 2) (2 * p))
    (ha : Fits (w + 2) (x.regs Reg.inputA + p))
    (hb : Fits (w + 2) (x.regs Reg.inputB + p))
    (hout : Fits (w + 2) (x.regs Reg.output + p))
    (hdisjA : x.regs Reg.inputA + p ≤ x.regs Reg.output ∨
      x.regs Reg.output + p ≤ x.regs Reg.inputA)
    (hdisjB : x.regs Reg.inputB + p ≤ x.regs Reg.output ∨
      x.regs Reg.output + p ≤ x.regs Reg.inputB)
    (h7 : x.regs Reg.frameWidth = 7) (hf : Fits (w + 2) (x.regs Reg.frame)) :
    ∃ y, ExecWithin (w + 2) leaf x y (42 * p * p + 9 * p + 11) ∧
      (∀ r < p, y.mem (x.regs Reg.output + r) = encode (convolution p u v r)) ∧
      (∀ a, a < x.regs Reg.output ∨ x.regs Reg.output + p ≤ a → y.mem a = x.mem a) ∧
      y.regs Reg.frame =
        (if x.regs Reg.frames < x.regs Reg.frame then x.regs Reg.frame - 7
          else x.regs Reg.frame) ∧
      y.regs Reg.active =
        (if x.regs Reg.frames < x.regs Reg.frame then x.regs Reg.active else 0) ∧
      ∀ i, 32 ≤ i.val → i ≠ Reg.frame → i ≠ Reg.active → y.regs i = x.regs i := by
  wram_exec [leaf, hlen]
  wram_call (CyclicConvolution.exec _ u v
    (by wram_simp [CyclicConvolution.Reg.length]) hbound hu hv
    (by wram_simp [CyclicConvolution.Reg.inputA]; exact hA)
    (by wram_simp [CyclicConvolution.Reg.inputB]; exact hB) h2p
    (by wram_simp [CyclicConvolution.Reg.inputA]; exact ha)
    (by wram_simp [CyclicConvolution.Reg.inputB]; exact hb)
    (by wram_simp [CyclicConvolution.Reg.output]; exact hout)
    (by wram_simp [CyclicConvolution.Reg.inputA, CyclicConvolution.Reg.output]; exact hdisjA)
    (by wram_simp [CyclicConvolution.Reg.inputB, CyclicConvolution.Reg.output]; exact hdisjB))
    canonical (Fin.castLE_injective _) with s ⟨values, frame, _⟩
  wram_call (exec_pop _ (by wram_simp [h7]) (by wram_simp [hf])) with
    y ⟨hym, hyf, hya, hyr⟩
  wram_simp [CyclicConvolution.Reg.output] at values frame
  wram_simp at hym
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [hym]
    exact values r hr
  · intro a ha'
    rw [hym]
    exact frame a ha'
  · wram_simp [hyf]
  · wram_simp [hya]
  · intro i hi hframe hactive
    rw [hyr i hframe hactive, Data.extend_regs_of_forall_ne _ _ i (by
      intro j hj
      have hv := congrArg Fin.val hj
      change j.val = i.val at hv
      omega)]
    update_simp [Reg.length, Reg.target, Reg.operandB, Reg.operandA]

/-- A loaded scalar frame executes a complete native controller step, including the actual
depth dispatch and every frame read. All original coefficient/magnitude premises are explicit. -/
theorem exec_step_leaf {w p A B : ℕ} (x : Data 64) (u v : ℕ → ℤ)
    (h0 : x.regs Reg.zero = 0) (h1 : x.regs Reg.one = 1)
    (h7 : x.regs Reg.frameWidth = 7) (hd : x.regs Reg.depth = 0)
    (hframe : ∀ j : Fin 7, x.mem (x.regs Reg.frame + j.val) = x.regs (field j))
    (hptr : Fits (w + 2) (x.regs Reg.frame + 7))
    (hlen : x.regs Reg.modulus = p)
    (hbound : GenericRAM.Signed.Fits w (CyclicConvolution.magnitudeBound p A B : ℤ))
    (hu : ∀ i < p, (u i).natAbs ≤ A) (hv : ∀ i < p, (v i).natAbs ≤ B)
    (hA : ∀ i < p, x.mem (x.regs Reg.inputA + i) = encode (u i))
    (hB : ∀ i < p, x.mem (x.regs Reg.inputB + i) = encode (v i))
    (h2p : Fits (w + 2) (2 * p))
    (ha : Fits (w + 2) (x.regs Reg.inputA + p))
    (hb : Fits (w + 2) (x.regs Reg.inputB + p))
    (hout : Fits (w + 2) (x.regs Reg.output + p))
    (hdisjA : x.regs Reg.inputA + p ≤ x.regs Reg.output ∨
      x.regs Reg.output + p ≤ x.regs Reg.inputA)
    (hdisjB : x.regs Reg.inputB + p ≤ x.regs Reg.output ∨
      x.regs Reg.output + p ≤ x.regs Reg.inputB) :
    ∃ y, ExecWithin (w + 2) step x y (42 * p * p + 9 * p + 26) ∧
      (∀ i < p, y.mem (x.regs Reg.output + i) = encode (convolution p u v i)) ∧
      (∀ a, a < x.regs Reg.output ∨ x.regs Reg.output + p ≤ a → y.mem a = x.mem a) ∧
      y.regs Reg.frame =
        (if x.regs Reg.frames < x.regs Reg.frame then x.regs Reg.frame - 7
          else x.regs Reg.frame) ∧
      y.regs Reg.active =
        (if x.regs Reg.frames < x.regs Reg.frame then x.regs Reg.active else 0) ∧
      ∀ i, 32 ≤ i.val → i ≠ Reg.address → i ≠ Reg.frame → i ≠ Reg.active →
        y.regs i = x.regs i := by
  obtain ⟨s, hs, hm, hr⟩ := exec_loadCurrent x h1 hptr hframe
  obtain ⟨y, hy, values, frame, hyf, hya, hyr⟩ := exec_leaf s u v
    (by regs_frame) hbound hu hv
    (by simpa only [hm, hr Reg.inputA (by decide)] using hA)
    (by simpa only [hm, hr Reg.inputB (by decide)] using hB) h2p
    (by simpa only [hr Reg.inputA (by decide)] using ha)
    (by simpa only [hr Reg.inputB (by decide)] using hb)
    (by simpa only [hr Reg.output (by decide)] using hout)
    (by simpa only [hr Reg.inputA (by decide), hr Reg.output (by decide)] using hdisjA)
    (by simpa only [hr Reg.inputB (by decide), hr Reg.output (by decide)] using hdisjB)
    (by regs_frame)
    (by rw [hr Reg.frame (by decide)]; exact hptr.of_le (by omega))
  have he : ExecWithin (w + 2) step x y (42 * p * p + 9 * p + 26) := by
    have hc : (Cond.eq Reg.depth Reg.zero).Holds s := by
      simp only [Cond.holds_eq, hr Reg.depth (by decide), hr Reg.zero (by decide), hd, h0]
    exact (hs.seq (.branch_pos hc hy)).mono (by omega)
  refine ⟨y, he, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hr Reg.output (by decide)] using values
  · simpa only [hr Reg.output (by decide), hm] using frame
  · simpa only [hr Reg.frames (by decide), hr Reg.frame (by decide)] using hyf
  · simpa only [hr Reg.frames (by decide), hr Reg.frame (by decide),
      hr Reg.active (by decide)] using hya
  · intro i hi haddr hframe hactive
    exact (hyr i hi hframe hactive).trans (hr i haddr)
end

/-- The first real parent stage clears its output and computes both first-child operands.
No clean output or preformed child input is required. -/
theorem exec_stage_zero {w p k A B a b out scratch frames frame : ℕ}
    (x : Data 64) (u v : ℕ → ℤ)
    (hx : NodeHeader p (k + 1) a b out scratch frames frame x)
    (hc : ChildBuffers p k scratch x)
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (hu : ∀ i < 4 ^ (k + 1) * p, (u i).natAbs ≤ A)
    (hv : ∀ i < 4 ^ (k + 1) * p, (v i).natAbs ≤ B)
    (hleft : ∀ i < 4 ^ (k + 1) * p, x.mem (a + i) = encode (u i))
    (hright : ∀ i < 4 ^ (k + 1) * p, x.mem (b + i) = encode (v i))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound p A B (k + 1) : ℤ))
    (haddr : Fits (w + 2) (addressBound frames frame (k + 1))) :
    ∃ y, ExecWithin (w + 2) (stage 0) x y (68 * (4 ^ k * p) + 54) ∧
      NodeReady p k scratch (scratch + 4 ^ k * p) (scratch + 2 * (4 ^ k * p))
        (scratch + 3 * (4 ^ k * p)) frames (frame + 7) y ∧
      (∀ j < 4 ^ k * p, y.mem (scratch + j) = encode
        (Cslib.Algorithms.MatrixMultiplication.Strassen.leftOperand p k u 0 j)) ∧
      (∀ j < 4 ^ k * p, y.mem (scratch + 4 ^ k * p + j) = encode
        (Cslib.Algorithms.MatrixMultiplication.Strassen.rightOperand p k v 0 j)) ∧
      (∀ j < 4 ^ (k + 1) * p, y.mem (out + j) = 0) ∧
      y.mem (frame + 6) = 1 ∧
      ∀ d, (d < out ∨ out + 4 ^ (k + 1) * p ≤ d) →
        (d < scratch ∨ scratch + 2 * (4 ^ k * p) ≤ d) →
        (d < frame + 6 ∨ frame + 14 ≤ d) → y.mem d = x.mem d := by
  let q := 4 ^ k * p
  have hsize : 4 ^ (k + 1) * p = 4 * q := by dsimp [q]; rw [pow_succ]; ring
  have ho := hl.output_before
  have hs := hl.scratch_before
  have hf := hl.frames_before
  obtain ⟨s, he, hm, hr⟩ := exec_clear x hx.zero_eq hx.one_eq
    (by rw [hx.output_eq, hx.size_eq]; exact haddr.of_le (by unfold addressBound; omega))
  have sh : NodeHeader p (k + 1) a b out scratch frames frame s := hx.of_regs_eq_cursors hr
  have sc : ChildBuffers p k scratch s := hc.of_regs_eq (fun i hi hi' =>
    hr i (by intro he; subst i; contradiction) (by intro he; subst i; contradiction))
  have houtside (d : ℕ) (hd : d < out ∨ out + 4 ^ (k + 1) * p ≤ d) : s.mem d = x.mem d := by
    rw [hm, hx.output_eq, hx.size_eq]
    exact WordRAM.clear_of_not_owns (by simp only [Block.Owns]; omega)
  obtain ⟨hleft', hright'⟩ := hl.inputs_of_outside houtside
  obtain ⟨y, hy, ready, leftValues, rightValues, parentPhase, memory⟩ := exec_prepareChild 0
    s u v sh sc hl hu hv
    (fun i hi => (hleft' i hi).trans (hleft i hi))
    (fun i hi => (hright' i hi).trans (hright i hi))
    hmag haddr
  refine ⟨y, (he.seq hy).mono (by rw [hx.size_eq, hsize]; omega), ready,
    leftValues, rightValues, ?_, parentPhase, ?_⟩
  · intro j hj
    rw [memory _ (Or.inl (by omega)) (Or.inl (by omega)), hm, hx.output_eq, hx.size_eq]
    exact WordRAM.clear_of_owns (by simpa only [Block.Owns] using And.intro (by omega) (by omega))
  · intro d hd hds hdf
    exact (memory d hds hdf).trans (houtside d hd)

/-- The actual first positive-depth controller iteration includes frame loading, depth
comparison, computed child pointers, phase dispatch, clearing and both operand loops. -/
theorem exec_step_entry {w p k A B a b out scratch frames frame : ℕ}
    (x : Data 64) (u v : ℕ → ℤ)
    (hx : NodeReady p (k + 1) a b out scratch frames frame x)
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (hu : ∀ i < 4 ^ (k + 1) * p, (u i).natAbs ≤ A)
    (hv : ∀ i < 4 ^ (k + 1) * p, (v i).natAbs ≤ B)
    (hleft : ∀ i < 4 ^ (k + 1) * p, x.mem (a + i) = encode (u i))
    (hright : ∀ i < 4 ^ (k + 1) * p, x.mem (b + i) = encode (v i))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound p A B (k + 1) : ℤ))
    (haddr : Fits (w + 2) (addressBound frames frame (k + 1))) :
    ∃ y, ExecWithin (w + 2) step x y (68 * (4 ^ k * p) + 77) ∧
      NodeReady p k scratch (scratch + 4 ^ k * p) (scratch + 2 * (4 ^ k * p))
        (scratch + 3 * (4 ^ k * p)) frames (frame + 7) y ∧
      (∀ j < 4 ^ k * p, y.mem (scratch + j) = encode
        (Cslib.Algorithms.MatrixMultiplication.Strassen.leftOperand p k u 0 j)) ∧
      (∀ j < 4 ^ k * p, y.mem (scratch + 4 ^ k * p + j) = encode
        (Cslib.Algorithms.MatrixMultiplication.Strassen.rightOperand p k v 0 j)) ∧
      (∀ j < 4 ^ (k + 1) * p, y.mem (out + j) = 0) ∧
      y.mem (frame + 6) = 1 ∧
      ∀ d, (d < out ∨ out + 4 ^ (k + 1) * p ≤ d) →
        (d < scratch ∨ scratch + 2 * (4 ^ k * p) ≤ d) →
        (d < frame + 6 ∨ frame + 14 ≤ d) → y.mem d = x.mem d := by
  refine WP.exists_execWithin ?_
  unfold step
  refine WP.seq (WP.of_spec (exec_loadCurrent x hx.one_eq
    (by rw [hx.frame_eq]; exact haddr.of_le (by unfold addressBound; omega))
    (by simpa only [hx.frame_eq] using hx.frame_words)) ?_)
  rintro s ⟨sm, sr⟩
  have sh : NodeHeader p (k + 1) a b out scratch frames frame s :=
    hx.toNodeHeader.of_regs_eq_cursors (fun i hi _ => sr i hi)
  wram_exec [sh.depth_eq, sh.zero_eq]
  wram_call (exec_locateChild_header s sh hl haddr) with r ⟨rh, rc, rm, rr⟩
  have rphase : r.regs Reg.phase = 0 := by regs_frame
  obtain ⟨y, hy, ready, valuesA, valuesB, zeros, parentPhase, memory⟩ :=
    exec_stage_zero r u v rh rc hl hu hv
      (by simpa only [rm, sm] using hleft) (by simpa only [rm, sm] using hright) hmag haddr
  have hd : ExecWithin (w + 2) dispatch r y (68 * (4 ^ k * p) + 54 + dispatchBudget 0) :=
    exec_dispatch 0 r y rh.zero_eq rphase
      (haddr.of_le (by unfold addressBound; omega))
      (by simpa [dispatchState] using hy)
  refine WP.of_execWithin hd ⟨by norm_num [dispatchBudget], ready, valuesA, valuesB,
    zeros, parentPhase, fun d hd' hds hdf => ?_⟩
  simpa only [rm, sm] using memory d hd' hds hdf

/-- Each of the first six actual return stages advances the output partial sum and computes
the next real recursive child. The seventh child returns through a separate final-pop case. -/
theorem exec_stage_next {w p k A B a b out scratch frames frame : ℕ}
    (phase : Fin 6) (x : Data 64) (u v : ℕ → ℤ)
    (hx : NodeHeader p (k + 1) a b out scratch frames frame x)
    (hc : ChildBuffers p k scratch x)
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (hu : ∀ i < 4 ^ (k + 1) * p, (u i).natAbs ≤ A)
    (hv : ∀ i < 4 ^ (k + 1) * p, (v i).natAbs ≤ B)
    (hleft : ∀ i < 4 ^ (k + 1) * p, x.mem (a + i) = encode (u i))
    (hright : ∀ i < 4 ^ (k + 1) * p, x.mem (b + i) = encode (v i))
    (hout : ∀ s j, j < 4 ^ k * p → x.mem (out + s.val * (4 ^ k * p) + j) = encode
      (Cslib.Algorithms.MatrixMultiplication.Strassen.partialValue p k phase.val u v s j))
    (hprod : ∀ j < 4 ^ k * p, x.mem (scratch + 2 * (4 ^ k * p) + j) = encode
      (Cslib.Algorithms.MatrixMultiplication.Strassen.childProduct
        p k u v ⟨phase.val, by omega⟩ j))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound p A B (k + 1) : ℤ))
    (haddr : Fits (w + 2) (addressBound frames frame (k + 1))) :
    ∃ y, ExecWithin (w + 2) (stage ⟨phase.val + 1, by omega⟩) x y
        (receiveBudget ⟨phase.val, by omega⟩ (4 ^ k * p) + 52 * (4 ^ k * p) + 50) ∧
      NodeReady p k scratch (scratch + 4 ^ k * p) (scratch + 2 * (4 ^ k * p))
        (scratch + 3 * (4 ^ k * p)) frames (frame + 7) y ∧
      (∀ j < 4 ^ k * p, y.mem (scratch + j) = encode
        (Cslib.Algorithms.MatrixMultiplication.Strassen.leftOperand
          p k u ⟨phase.val + 1, by omega⟩ j)) ∧
      (∀ j < 4 ^ k * p, y.mem (scratch + 4 ^ k * p + j) = encode
        (Cslib.Algorithms.MatrixMultiplication.Strassen.rightOperand
          p k v ⟨phase.val + 1, by omega⟩ j)) ∧
      (∀ s j, j < 4 ^ k * p → y.mem (out + s.val * (4 ^ k * p) + j) = encode
        (Cslib.Algorithms.MatrixMultiplication.Strassen.partialValue
          p k (phase.val + 1) u v s j)) ∧
      y.mem (frame + 6) = phase.val + 2 ∧
      ∀ d, (d < out ∨ out + 4 ^ (k + 1) * p ≤ d) →
        (d < scratch ∨ scratch + 2 * (4 ^ k * p) ≤ d) →
        (d < frame + 6 ∨ frame + 14 ≤ d) → y.mem d = x.mem d := by
  let current : Fin 7 := ⟨phase.val, by lia⟩
  let next : Fin 7 := ⟨phase.val + 1, by lia⟩
  have hsize : 4 ^ (k + 1) * p = 4 * (4 ^ k * p) := by rw [pow_succ]; ring
  have ho := hl.output_before
  have hs := hl.scratch_before
  have hf := hl.frames_before
  obtain ⟨s, he, sh, sc, outputValues, productValues, outputFrame⟩ :=
    exec_returnedUpdates current x u v hx hc hl hu hv hout hprod hmag haddr
  obtain ⟨hleft', hright'⟩ := hl.inputs_of_outside outputFrame
  obtain ⟨y, hy, ready, leftValues, rightValues, parentPhase, memory⟩ := exec_prepareChild next
    s u v sh sc hl hu hv
    (fun i hi => (hleft' i hi).trans (hleft i hi))
    (fun i hi => (hright' i hi).trans (hright i hi))
    hmag haddr
  refine ⟨y, ?_, ready, leftValues, rightValues, ?_, ?_, ?_⟩
  · change ExecWithin _ (stage phase.castSucc.succ) _ _ _
    rw [stage, Fin.cases_succ, Fin.lastCases_castSucc]
    exact (he.seq hy).mono (by dsimp [current]; lia)
  · intro t j hj
    have ht := Nat.mul_le_mul_right (4 ^ k * p) (Nat.succ_le_of_lt t.isLt)
    rw [Nat.succ_mul] at ht
    rw [hsize] at ho
    rw [memory _ (Or.inl (by omega)) (Or.inl (by omega)), outputValues t j hj]
  · simpa only [next, Nat.add_assoc] using parentPhase
  · intro d hd hds hdf
    exact (memory d hds hdf).trans (outputFrame d hd)

/-- The actual seventh return stage produces every parent coefficient and performs the
real parent/root pop. All inputs to this lemma are internal current-state invariants. -/
theorem exec_stage_finish {w p k A B a b out scratch frames frame : ℕ}
    (x : Data 64) (u v : ℕ → ℤ)
    (hx : NodeHeader p (k + 1) a b out scratch frames frame x)
    (hc : ChildBuffers p k scratch x)
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (hu : ∀ i < 4 ^ (k + 1) * p, (u i).natAbs ≤ A)
    (hv : ∀ i < 4 ^ (k + 1) * p, (v i).natAbs ≤ B)
    (hout : ∀ s j, j < 4 ^ k * p → x.mem (out + s.val * (4 ^ k * p) + j) = encode
      (Cslib.Algorithms.MatrixMultiplication.Strassen.partialValue p k 6 u v s j))
    (hprod : ∀ j < 4 ^ k * p, x.mem (scratch + 2 * (4 ^ k * p) + j) = encode
      (Cslib.Algorithms.MatrixMultiplication.Strassen.childProduct p k u v 6 j))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound p A B (k + 1) : ℤ))
    (haddr : Fits (w + 2) (addressBound frames frame (k + 1))) :
    ∃ y, ExecWithin (w + 2) (stage 7) x y (26 * (4 ^ k * p) + 13) ∧
      NodeResult p (k + 1) out scratch frames frame u v x y := by
  obtain ⟨s, hs, sh, _, outputValues, _, memory⟩ := exec_returnedUpdates 6 x u v
    hx hc hl hu hv hout hprod hmag haddr
  obtain ⟨y, hy, hm, hframe, hactive, hr⟩ := exec_pop s sh.frameWidth_eq
    (by rw [sh.frame_eq]; exact haddr.of_le (by unfold addressBound; omega))
  have he' : ExecWithin (w + 2) (stage 7) x y (26 * (4 ^ k * p) + 13) := by
    change ExecWithin _ (.seq (returnedUpdates 6 (outputQuarters 6)) pop) _ _ _
    exact (hs.seq hy).mono (by norm_num [receiveBudget])
  refine ⟨y, he', fun i hi => ?_, fun d hd => ?_, by regs_frame, by regs_frame, by regs_frame,
    by simpa only [sh.frames_eq, sh.frame_eq] using hframe,
    by simpa only [sh.frames_eq, sh.frame_eq, sh.active_eq] using hactive,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame⟩
  · let q := 4 ^ k * p
    have hq : 0 < q := Nat.mul_pos (by positivity) hl.modulus_pos
    have hsize : 4 ^ (k + 1) * p = 4 * q := by dsimp [q]; rw [pow_succ]; ring
    let t : Fin 4 := ⟨i / q, (Nat.div_lt_iff_lt_mul hq).mpr (by simpa only [hsize] using hi)⟩
    have hmidx : t.val * q + i % q = i := by
      simpa only [t, Nat.mul_comm] using Nat.div_add_mod i q
    have hv' := outputValues t (i % q) (Nat.mod_lt i hq)
    change s.mem (out + t.val * q + i % q) = encode
      (Cslib.Algorithms.MatrixMultiplication.Strassen.partialValue p k 7 u v t (i % q)) at hv'
    have hp' := Cslib.Algorithms.MatrixMultiplication.Strassen.multiply_eq_partialValue
      hl.modulus_pos u v t (Nat.mod_lt i hq)
    rw [Nat.add_assoc, hmidx, ← hp', hmidx] at hv'
    rw [hm]; exact hv'
  · have hn : ¬(out ≤ d ∧ d < out + 4 ^ (k + 1) * p) := fun h => hd (Or.inl h)
    rw [hm]; exact memory d (by omega)

end Cslib.Algorithms.WordRAM.Strassen
