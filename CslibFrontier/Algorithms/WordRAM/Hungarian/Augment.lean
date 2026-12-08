/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Hungarian.MemLayout
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Tactic.Fits

/-!
# Augmenting-path application and row-mate scatter (`augmentCode`)

Internal `O(n)` subroutine flipping an augmenting path in `colMate` and rebuilding `rowMate`.
-/

public section

namespace Cslib.Algorithms.WordRAM.Hungarian

open Cslib.WordRAM
open Cslib.Algorithms.Lean.MaxFlow
open Reg

/-- Augmenting-path walk body: rematch column `idx2` to `bestRow[idx2]` and advance to its previous
matched column `rowMate[bestRow[idx2]]`. -/
private def augBody : Code .standard 28 := ram[
  addr ← baseBestRow + idx2; val ← *addr;
  addr ← baseRowMate + val; val2 ← *addr;
  addr ← baseColMate + idx2; *addr ← val;
  idx2 ← val2 ]

/-- Apply augmenting path ending at `rj1` to `colMate`. -/
private def augCode : Code .standard 28 :=
  .seq (ram[ idx2 ← rj1 ]) (.loop (.lt idx2 rn) augBody)

/-- Scatter `colMate` into `rowMate` after clearing `rowMate` to `n`. -/
private def scatterRowMateBody : Code .standard 28 := ram[
  addr ← baseColMate + idx; val ← *addr;
  if val < rn then [ addr ← baseRowMate + val; *addr ← idx ] else [ tmp ← zero ];
  idx ← idx + one ]

/-- Rebuild `rowMate` from `colMate` in `O(n)` instructions. -/
private def rebuildRowMateCode : Code .standard 28 :=
  .seq (fillConst baseRowMate rn)
    (.seq (ram[ idx ← #0 ]) (.loop (.lt idx rn) scatterRowMateBody))

/-- Augment matching along `rj1`'s tree path, rebuild `rowMate`, and set `augmented := 1`. -/
def augmentCode : Code .standard 28 :=
  .seq augCode (.seq rebuildRowMateCode (ram[ augmented ← #1 ]))

private theorem exec_augCode {w n bC M : ℕ} {c : Fin n × Fin n → ℤ} {W : ℕ} {r j₁ : Fin n}
    {s : HgState n} {bestRow : Fin n → Fin n}
    (hSI : HgStepInv c W r s bestRow) (x : Data 28)
    (hb : BaseRegs n bC M x) (hSM : StepMem bC s bestRow x.mem)
    (hrj1 : x.regs rj1 = j₁.val)
    (hfit : Fits w (bC + n * n + 8 * n + 2)) :
    ∃ y, ExecWithin w augCode x y (9 * n + 3) ∧
      (∀ i : Fin 28, i.val < 21 → y.regs i = x.regs i) ∧
      (∀ j : Fin n, y.mem (bC + n * n + 2 * n + j.val) =
        encodeOptFin (vget (hgApplyEdges s.mate (vget s.path j₁)) j)) ∧
      (∀ a, ¬(bC + n * n + 2 * n ≤ a ∧ a < bC + n * n + 3 * n) → y.mem a = x.mem a) := by
  let dC := bC + n * n + 2 * n
  have hpres : ∀ i : Fin 28, i.val < 21 → augBody.Preserves i := by decide
  let I (y : Data 28) : Prop :=
    (∀ a, ¬(dC ≤ a ∧ a < dC + n) → y.mem a = x.mem a) ∧
      ((y.regs idx2 = n ∧ ∀ j : Fin n, y.mem (dC + j.val) =
          encodeOptFin (vget (hgApplyEdges s.mate (vget s.path j₁)) j)) ∨
       ∃ (j : Fin n) (pref : List (Fin n × Fin n)),
         y.regs idx2 = j.val ∧
         vget s.path j₁ = pref ++ vget s.path j ∧
         ∀ k : Fin n, y.mem (dC + k.val) = encodeOptFin (vget (hgApplyEdges s.mate pref) k))
  let rank (y : Data 28) : ℕ :=
    if h : y.regs idx2 < n then (vget s.path ⟨y.regs idx2, h⟩).length else 0
  have hcond_iff : ∀ v m,
      (Cond.lt idx2 rn).Holds ((x.set idx2 j₁.val).havoc augBody v m) ↔ v idx2 < n := fun v m => by
    simp only [Cond.holds_lt]
    wram_simp [hb.hrn]
  have hrank₀ : rank (x.set idx2 j₁.val) ≤ n := by
    simp only [rank]
    wram_simp [j₁.isLt]
    exact hSI.length_path_le j₁
  refine WP.exists_execWithin ?_
  wram_exec * [augCode]
  refine WP.loop_invariant (T := 7) I rank
    ⟨fun _ _ => rfl, .inr ⟨j₁, [], by wram_simp, rfl, fun k => hSM.hcol k⟩⟩ ?_ ?_
  · intro v m ⟨hf, hstate⟩ hc
    wram_simp [Data.havoc_mem] at hf hstate
    have hlt : v idx2 < n := (hcond_iff v m).mp hc
    rcases hstate with ⟨heqn, _⟩ | ⟨j, pref, hj_eq, hpath_eq, hcol_pref⟩
    · omega
    have hj_fin : (⟨v idx2, hlt⟩ : Fin n) = j := Fin.ext hj_eq
    let u := bestRow j
    have hu_lt := u.isLt
    have hbest_j : m (bC + n * n + 6 * n + j.val) = u.val := by
      rw [hf _ (by simp only [dC]; omega)]
      exact hSM.hbest j
    have hrow : m (bC + n * n + 7 * n + 1 + u.val) = x.mem (bC + n * n + 7 * n + 1 + u.val) :=
      hf _ (by simp only [dC]; omega)
    have hcol_upd (k : Fin n) :
        Function.update m (dC + j.val) u.val (dC + k.val) =
          encodeOptFin (vget (vset (hgApplyEdges s.mate pref) j (some u)) k) := by
      rcases eq_or_ne k j with rfl | hkj
      · simp [encodeOptFin]
      · rw [Function.update_of_ne (fun h => hkj (Fin.ext (by omega))), hcol_pref k,
          vget_vset_ne _ _ hkj.symm]
    wram_exec * [augBody, hj_eq, hbest_j, hrow]
    by_cases hex : ∃ j' : Fin n, vget s.mate j' = some u
    · obtain ⟨j', hj'⟩ := hex
      refine ⟨⟨fun a ha => by wram_simp [Data.havoc_mem, hf a ha],
          .inr ⟨j', pref ++ [(u, j)], by wram_simp [hSM.hrow_some j' u hj'], ?_, fun k => ?_⟩⟩, ?_⟩
      · rw [hpath_eq, hSI.path_eq_cons hj', List.append_assoc, List.singleton_append]
      · wram_simp
        simpa [dC, Data.havoc_mem, hgApplyEdges, List.foldl_append] using hcol_upd k
      · simp only [rank]
        wram_simp [hSM.hrow_some j' u hj', j'.isLt, hlt, hj_fin, hSI.path_eq_cons hj']
        simp only [↓reduceDIte, Fin.eta, List.length_cons]
        omega
    · have hfree : ∀ j' : Fin n, vget s.mate j' ≠ some u := fun j' h => hex ⟨j', h⟩
      refine ⟨⟨fun a ha => by wram_simp [Data.havoc_mem, hf a ha],
          .inl ⟨by wram_simp [hSM.hrow_none u hfree], fun k => ?_⟩⟩, ?_⟩
      · wram_simp
        simpa [dC, Data.havoc_mem, hpath_eq, hSI.path_eq_singleton hfree,
          hgApplyEdges, List.foldl_append, u] using hcol_upd k
      · simp only [rank]
        wram_simp [hSM.hrow_none u hfree, hlt, hj_fin, hSI.path_eq_singleton hfree]
        simp only [↓reduceDIte, List.length_singleton]
        omega
  · intro v m ⟨hf, hstate⟩ hcy
    wram_simp [Data.havoc_mem] at hf hstate ⊢
    rcases hstate with ⟨_, hcol_final⟩ | ⟨j, _, hj_eq, _, _⟩
    · refine ⟨by have := Nat.mul_le_mul_right 9 hrank₀; omega,
        fun i hi => by rw [Data.havoc_regs_of_preserves (hpres i hi)]; wram_simp,
        hcol_final, fun a ha => hf a (by simp only [dC]; omega)⟩
    · exact absurd j.isLt (hj_eq ▸ mt (hcond_iff v m).mpr hcy)

private theorem exec_rebuildRowMateCode {w n bC M : ℕ} {mate : Vector (Option (Fin n)) n}
    (hM : IsMatching (fun _ => true) (mateMatching mate)) (x : Data 28)
    (hb : BaseRegs n bC M x)
    (hcol : ∀ j : Fin n, x.mem (bC + n * n + 2 * n + j.val) = encodeOptFin (vget mate j))
    (hfit : Fits w (bC + n * n + 8 * n + 2)) :
    ∃ y, ExecWithin w rebuildRowMateCode x y (13 * n + 6) ∧
      (∀ i : Fin 28, i.val < 21 → y.regs i = x.regs i) ∧
      (∀ j i : Fin n, vget mate j = some i → y.mem (bC + n * n + 7 * n + 1 + i.val) = j.val) ∧
      (∀ i : Fin n, (∀ j : Fin n, vget mate j ≠ some i) →
        y.mem (bC + n * n + 7 * n + 1 + i.val) = n) ∧
      (∀ a, ¬(bC + n * n + 7 * n + 1 ≤ a ∧ a < bC + n * n + 8 * n + 1) → y.mem a = x.mem a) := by
  let bRM := bC + n * n + 7 * n + 1
  have hpres : ∀ i : Fin 28, i.val < 21 → scatterRowMateBody.Preserves i := by decide
  let P (k : ℕ) (y : Data 28) : Prop :=
    (∀ a, ¬(bRM ≤ a ∧ a < bRM + n) → y.mem a = x.mem a) ∧
      (∀ j : Fin n, j.val < k → ∀ i : Fin n, vget mate j = some i → y.mem (bRM + i.val) = j.val) ∧
      (∀ i : Fin n, (∀ j : Fin n, j.val < k → vget mate j ≠ some i) → y.mem (bRM + i.val) = n)
  refine WP.exists_execWithin ?_
  unfold rebuildRowMateCode
  wram_call (exec_fillConst baseRowMate rn (by decide) (by decide) x hb
      (by rw [hb.hbaseRowMate]; omega) hfit) with y₁ ⟨hr₁, hrm₁, hf₁⟩
  simp only [hb.hbaseRowMate, hb.hrn] at hrm₁ hf₁
  wram_exec *
  refine WP.loop_count (N := n) (T := 6) P (by decide)
    (by wram_simp [(by regs_frame : y₁.regs rn = n)]) (by wram_simp [Nat.zero_le])
    ⟨fun a ha => hf₁ a (by simp only [bRM] at ha; omega), fun _ hj => by wram_simp at hj,
      fun i _ => hrm₁ i.val i.isLt⟩ ?_ ?_
  · intro k hk v m hidx ⟨hf, hsome, hnone⟩
    wram_simp [P, Data.havoc_mem] at hidx hf hsome hnone
    let j₀ : Fin n := ⟨k, hk⟩
    have hcol_j₀ : m (bC + n * n + 2 * n + k) = encodeOptFin (vget mate j₀) := by
      rw [hf _ (by simp only [bRM]; omega)]
      exact hcol j₀
    cases hmj : vget mate j₀ with
    | none =>
      wram_exec * [scatterRowMateBody, hidx, hcol_j₀, hmj, encodeOptFin]
      refine ⟨by wram_simp, fun a ha => by wram_simp [Data.havoc_mem, hf a ha],
        fun j hj i hm => ?_, fun i hall => ?_⟩
      · wram_simp [Data.havoc_mem]
        have hj_ne : j.val ≠ k := fun h => by
          have : j = j₀ := Fin.ext h
          rw [this, hmj] at hm
          cases hm
        exact hsome j (by omega) i hm
      · wram_simp [Data.havoc_mem]
        exact hnone i fun j hj => hall j (by omega)
    | some i₀ =>
      wram_exec * [scatterRowMateBody, hidx, hcol_j₀, hmj, encodeOptFin, i₀.isLt]
      refine ⟨by wram_simp, fun a ha => ?_, fun j hj i hm => ?_, fun i hall => ?_⟩
      · wram_simp [Data.havoc_mem,
          show a ≠ bC + n * n + 7 * n + 1 + i₀.val by simp only [bRM] at ha; have := i₀.isLt; omega]
        exact hf a ha
      · by_cases hii : i = i₀
        · subst hii
          obtain rfl : j = j₀ := hM.2.1 i j j₀
            (mem_mateMatching.mpr hm) (mem_mateMatching.mpr hmj)
          wram_simp [bRM]
          rfl
        · have hj_ne : j.val ≠ k := fun h =>
            hii (Option.some.inj (hm.symm.trans ((congrArg (vget mate) (Fin.ext h)).trans hmj)))
          wram_simp [Data.havoc_mem, bRM, show i.val ≠ i₀.val from fun h => hii (Fin.ext h)]
          exact hsome j (by omega) i hm
      · have hii : i ≠ i₀ := fun h => hall j₀ (Nat.lt_succ_self _) (h ▸ hmj)
        wram_simp [Data.havoc_mem, bRM, show i.val ≠ i₀.val from fun h => hii (Fin.ext h)]
        exact hnone i fun j hj => hall j (by omega)
  · intro v m _ ⟨hf, hsome, hnone⟩
    wram_simp [P, Data.havoc_mem] at hf hsome hnone ⊢
    exact ⟨by omega,
      fun i hi => by rw [Data.havoc_regs_of_preserves (hpres i hi)]; wram_simp [hr₁ i hi],
      fun j i hm => hsome j j.isLt i hm, fun i hall => hnone i fun j _ => hall j,
      fun a ha => hf a (by simp only [bRM]; omega)⟩

theorem exec_augmentCode {w n bC M W : ℕ} {C : Fin n × Fin n → ℕ} {r j₁ : Fin n}
    {s : HgState n} {bestRow : Fin n → Fin n}
    (hSI : HgStepInv (fun p => (C p : ℤ)) W r s bestRow)
    (hj₁ : vget s.used j₁ = false) (hz : vget s.minv j₁ = 0) (hfree : vget s.mate j₁ = none)
    (x : Data 28) (hb : BaseRegs n bC M x) (hSM : StepMem bC s bestRow x.mem)
    (hrj1 : x.regs rj1 = j₁.val)
    (hfit : Fits w (bC + n * n + 8 * n + 2 * W + 2)) :
    ∃ y, ExecWithin w augmentCode x y (22 * n + 10) ∧
      (∀ i : Fin 28, i.val < 17 → y.regs i = x.regs i) ∧
      y.regs augmented = 1 ∧
      OuterMem bC s.y s.z (hgApplyEdges s.mate (vget s.path j₁)) y.mem ∧
      (∀ a, ¬(bC + n * n + 2 * n ≤ a ∧ a < bC + n * n + 3 * n) ∧
        ¬(bC + n * n + 7 * n + 1 ≤ a ∧ a < bC + n * n + 8 * n + 1) → y.mem a = x.mem a) := by
  obtain ⟨hOB', _⟩ := hgOuterBound_augment hSI hj₁ hz hfree
  refine WP.exists_execWithin ?_
  unfold augmentCode
  wram_call (exec_augCode hSI x hb hSM hrj1 (by fits)) with y₁ ⟨hr₁, hcol₁, hf₁⟩
  wram_call (exec_rebuildRowMateCode hOB'.matching y₁ (by regs_frame) hcol₁ (by fits))
    with y₂ ⟨hr₂, hsome₂, hnone₂, hf₂⟩
  wram_exec *
  refine ⟨fun i hi => ?_, by wram_simp, ⟨fun i => by mem_frame [hSM.hy i],
    fun j => by mem_frame [hSM.hnz j], fun j => by mem_frame [hcol₁ j], hsome₂, hnone₂⟩,
    by mem_frame⟩
  have : i.val < 21 := by omega
  wram_simp
  regs_frame


end Cslib.Algorithms.WordRAM.Hungarian
