/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.Matrix
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.FinIndex
import Mathlib.Tactic.Linarith

/-!
# From exchange tables to a shortest-path predecessor array

The matrix builder, zero initialization of the flow matrix, and the dense BFS share one physical
RAM memory. The only input arrays are the original four solver tables. All matrix and search
scratch may contain arbitrary bounded words on entry.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatroidIntersection

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.EdmondsKarp

/-- One uniform standard Word-RAM program materializes the actual solver's exchange network,
initializes zero flow and searches it in quadratic time, including all three phases. The first
twelve registers belong to the table builder. The next four hold the flow block's start,
exclusive end, zero and one. The remaining bank supplies the five BFS arguments and frontier.
Input tables may overlap BFS scratch once consumed. -/
theorem exists_tableSearch_code :
    ∃ (r C : ℕ) (frontier : Fin r) (args : Fin 5 ↪ Fin r) (code : Code .standard (16 + r)),
      0 < C ∧ (∀ i, args i ≠ frontier) ∧
      ∀ {n w : ℕ} (indep₁ indep₂ : Finset (Fin n) → Bool) (I : Finset (Fin n))
        (mb sb : ℕ) (x : Data (16 + r)),
        let T := exchTables indep₁ indep₂ (List.finRange n) I
        let N := searchNetwork T
        let f := Network.Flow.zero N
        let c : Ctx := ⟨2 + n, mb, sb, 1⟩
        let m (i : Fin 12) := (i.castAdd 4).castAdd r
        let z (i : Fin 4) := (Fin.natAdd 12 i).castAdd r
        let s (i : Fin r) := Fin.natAdd 16 i
        x.Bounded w → MatrixInput w mb T (x.comap m) →
        x.regs ∘ z = ![sb, sb + (2 + n) ^ 2, 0, 1] →
        (x.comap s).regs ∘ args = WordEncoding.encode (c, N.s.val) →
        CtxFits w c → sb + ekScratch (2 + n) ≤ x.regs (s frontier) →
        ∃ y, ExecWithin w code x y (C * (n + 3) ^ 2) ∧
          (∀ v, y.mem (distAddr c v.val) = f.resDist v) ∧
          (y.mem (distAddr c N.t.val) < 2 + n ↔ (exchSearch (List.finRange n) T).isLeft) ∧
          (∀ v, 0 < f.resDist v → f.resDist v < 2 + n →
            ∃ u, y.mem (predAddr c v.val) = u.val ∧
              f.resDist u + 1 = f.resDist v ∧ 0 < N.cap u v) ∧
          ∀ j, j < mb ∨ sb + ekScratch (2 + n) ≤ j → y.mem j = x.mem j := by
  obtain ⟨r, C, fr, args, bfs, hC, hdis, hsearch⟩ := exists_search_code
  let m (i : Fin 12) := (i.castAdd 4).castAdd r
  let z (i : Fin 4) := (Fin.natAdd 12 i).castAdd r
  let s (i : Fin r) := Fin.natAdd 16 i
  have hm : Function.Injective m := by fin_index [m]
  have hs : Function.Injective s := by fin_index [s]
  let reset := zeroFill (z 0) (z 1) (z 2) (z 3)
  refine ⟨r, C + 60, fr, args, (buildMatrix.rename m).seq (reset.seq (bfs.rename s)),
    by omega, hdis, ?_⟩
  intro n w indep₁ indep₂ I mb sb x T N f c _ _ _ hx hinput hzero hargs hc hfr
  obtain ⟨a, ⟨t, ht, ha⟩, hmat, hframe⟩ := buildMatrix_exchTables indep₁ indep₂ I (x.comap m)
    hinput
  let u := a.extend m x
  have h₁ : Exec w (buildMatrix.rename m) x u t := ha.rename hm
  have kept (j : Fin 4) : u.regs (z j) = x.regs (z j) :=
    Data.extend_regs_of_forall_ne a x _ (fun i => by fin_index [m, z])
  have arg (j : Fin 4) : u.regs (z j) = ![sb, sb + (2 + n) ^ 2, 0, 1] j :=
    (kept j).trans (congrFun hzero j)
  have hbase : u.regs (z 0) = sb := arg 0
  have hend : u.regs (z 1) = sb + (2 + n) ^ 2 := arg 1
  have hfit : Fits w (u.regs (z 1)) := by
    rw [hend, Nat.pow_two]
    apply hc.2.1.of_le
    dsimp [c, ekScratch]
    omega
  let v : Data (16 + r) :=
    ⟨Function.update u.regs (z 0) (u.regs (z 1)), clear u.mem sb ((2 + n) ^ 2)⟩
  have h₂ : Exec w reset u v (4 * (2 + n) ^ 2 + 2) := by
    have he := zeroFill_exec (w := w) (x := u) (cur := z 0) (stop := z 1)
      (zero := z 2) (one := z 3) (by fin_index [z]) (by fin_index [z]) (by fin_index [z])
      (arg 2) (arg 3) (by omega) hfit
    simpa only [reset, v, hbase, hend, Nat.add_sub_cancel_left] using he
  have bank (i : Fin r) : v.regs (s i) = x.regs (s i) := by
    have hn : s i ≠ z 0 := by fin_index [z, s]
    simp only [v, Function.update_of_ne hn]
    exact Data.extend_regs_of_forall_ne a x _ (fun j => by fin_index [m, s])
  have hvargs : (v.comap s).regs ∘ args = WordEncoding.encode (c, N.s.val) :=
    (funext fun i => bank (args i)).trans hargs
  have hsep : mb + (2 + n) * (2 + n) ≤ sb := hc.1
  have hvcap (i j : Fin (2 + n)) : v.mem (mb + i.val * (2 + n) + j.val) = N.cap i j := by
    have hlt : mb + i.val * (2 + n) + j.val < sb := by
      have := List.mul_add_lt_sq i.isLt j.isLt
      omega
    simpa [v, clear, Nat.not_le_of_lt hlt, u, Data.extend] using hmat i j
  have hflow (i j : Fin (2 + n)) : v.mem (sb + i.val * (2 + n) + j.val) = 0 := by
    apply clear_of_owns
    constructor
    · dsimp
      omega
    · dsimp
      rw [Nat.pow_two]
      have := List.mul_add_lt_sq i.isLt j.isLt
      omega
  obtain ⟨out, ⟨t₃, ht₃, h₃⟩, hbf, hd, hbranch, hp⟩ := hsearch T mb sb (v.comap s)
    ((h₂.bounded (h₁.bounded hx)).comap s) hvargs hc ((bank fr) ▸ hfr) hvcap hflow
  have run := h₁.seq (h₂.seq (h₃.rename hs))
  refine ⟨_, ⟨_, ?_, run⟩, hd, hbranch, hp, ?_⟩
  · have heq : 2 + n + 1 = n + 3 := by omega
    rw [heq] at ht₃
    nlinarith [sq_nonneg (n : ℤ)]
  · intro j hj
    have he := hbf j (by
      dsimp [c, distAddr, predAddr, ekScratch] at *
      omega)
    change out.mem j = x.mem j
    rw [he]
    change clear u.mem sb ((2 + n) ^ 2) j = x.mem j
    dsimp [ekScratch] at hj
    rw [clear_of_not_owns]
    · apply hframe j
      rw [Nat.pow_two]
      omega
    · change ¬(sb ≤ j ∧ j < sb + (2 + n) ^ 2)
      rw [Nat.pow_two]
      omega

end Cslib.Algorithms.WordRAM.MatroidIntersection
