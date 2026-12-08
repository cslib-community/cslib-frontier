/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Strassen.Progress

/-!
# Native returned-child partial sums

A returned Strassen child contributes to one or two real output quarters. These internal
lemmas compose the actual in-place coefficient loops, derive the next partial sum and
preserve the returned child product. Their footprints protect original inputs and frames.
Every coefficient operation is charged; zero-contribution quarters require no write.
-/

public section

namespace Cslib.Algorithms.WordRAM.Strassen

open Cslib.WordRAM Cslib.WordRAM.Signed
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

end Cslib.Algorithms.WordRAM.Strassen
