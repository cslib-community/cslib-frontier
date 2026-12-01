/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.HopcroftKarp.Internal
import CslibFrontier.Algorithms.WordRAM.HopcroftKarp.DFSStep
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import Mathlib.Algebra.BigOperators.Fin

/-!
# Hopcroft–Karp iterative DFS augmentation phase on the word RAM

Implements the `O(m + r + |E|)` word-RAM depth-first augmentation phase `Internal.dfsPhaseCode`
used by `CslibFrontier.Algorithms.WordRAM.HopcroftKarp`, matching
`Cslib.Algorithms.Lean.MaxFlow.hkPhase` ([HopcroftKarp1973]; [CLRS2009], Problem 26-6).

## Main definitions

* `Cslib.Algorithms.WordRAM.HopcroftKarp.Internal.dfsPhaseCode`: clears `vis`, runs explicit-stack
  DFS from every layer-`0` root, and rematches `colMate` along the collected disjoint augmenting
  paths.

## Main results

* `Cslib.Algorithms.WordRAM.HopcroftKarp.Internal.exec_dfsPhaseCode`: `O(m + r + |E|)` instruction
  bound and exact agreement with `hkPhase`.

## References

* [J. E. Hopcroft and R. M. Karp, *An n^{5/2} Algorithm for Maximum Matchings in Bipartite
  Graphs*][HopcroftKarp1973]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein,
  *Introduction to Algorithms*][CLRS2009]
-/

public section

namespace Cslib.Algorithms.WordRAM.HopcroftKarp.Internal

open Cslib.WordRAM
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.HopcroftKarp.Reg

/-- Postcondition of executing `dfsLoop` from stack depth `d` over remaining neighbours `vs`. -/
private def DfsLevelPost (w bOff k f d : ℕ) (inst : SparseInstance)
    (mate : Vector (Option (Fin inst.m)) inst.r) (dist : Vector (Option ℕ) inst.m)
    (augPairs path : List (Fin inst.m × Fin inst.r)) (u : Fin inst.m)
    (vs : List (Fin inst.r)) (vis : Vector Bool inst.r) (x : Data 34) : Prop :=
  let res := hkDfsLevel inst.graph mate dist (decide (f = 0)) d
    (dfsNext inst.graph inst.adj mate dist f d) u vs vis []
  match res.2 with
  | some q =>
    ∃ z, ExecWithin w dfsLoop x z
        (38 * vs.length + (dfsPot inst mate vis - dfsPot inst mate res.1) + 12 * (k + 1) + 33) ∧
      (∀ i : Fin 34, i.val < 25 → z.regs i = x.regs i) ∧
      z.regs augLen = (augPairs ++ (path ++ q)).length ∧
      VisMem inst bOff res.1 z.mem ∧
      AugMem inst bOff (augPairs ++ (path ++ q)) z.mem ∧
      (∀ a, ¬(bOff + inst.m + 1 + inst.numEdges + inst.r + 3 * inst.m ≤ a ∧
          a < bOff + inst.m + 1 + inst.numEdges + 4 * inst.r + 6 * inst.m + 6) →
        z.mem a = x.mem a)
  | none =>
    ∃ y,
      (∀ z T_after, ExecWithin w dfsLoop y z T_after →
        ExecWithin w dfsLoop x z
          (38 * vs.length + 14 + (dfsPot inst mate vis - dfsPot inst mate res.1) + T_after)) ∧
      (∀ i : Fin 34, i.val < 25 → y.regs i = x.regs i) ∧
      y.regs augLen = augPairs.length ∧
      (if d = 0 then y.regs active = 0 else y.regs active = 1 ∧ y.regs rd = d - 1) ∧
      VisMem inst bOff res.1 y.mem ∧
      (∀ a, DfsSubtreeOutside inst bOff d a → y.mem a = x.mem a)

private theorem exec_dfsLevel_nil {w bOff k f d : ℕ} {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r} {dist : Vector (Option ℕ) inst.m}
    {augPairs path : List (Fin inst.m × Fin inst.r)} {u : Fin inst.m}
    {pre : List (Fin inst.r)} {vis : Vector Bool inst.r} {x : Data 34}
    (hd_le : d ≤ k) (hk_le : k ≤ inst.m + 1)
    (hsplit : inst.adj u = pre ++ [])
    (hfr : DfsFrame inst bOff k mate dist augPairs d path u pre vis x)
    (hfit : Fits w (bOff + 7 * inst.m + 5 * inst.r + inst.numEdges + 8)) :
    DfsLevelPost w bOff k f d inst mate dist augPairs path u [] vis x := by
  have hc_loop : (Cond.eq active one).Holds x := by
    rw [Cond.holds_eq, hfr.hact, hfr.hb.hone]
  obtain ⟨y, he_pop, hr_y, hal_y, hact_y, hmem_y⟩ :=
    exec_dfsStep_pop hd_le hk_le (by simpa using hsplit) hfr hfit
  dsimp only [DfsLevelPost, hkDfsLevel]
  exact ⟨y, fun z T_after he_after =>
    (ExecWithin.loop_iter hc_loop he_pop he_after).mono (by omega),
    hr_y, hal_y, hact_y, hmem_y ▸ hfr.hvisM, fun a _ => congrFun hmem_y a⟩

private theorem exec_dfsLevel_skip {w bOff k f d : ℕ} {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r} {dist : Vector (Option ℕ) inst.m}
    {augPairs path : List (Fin inst.m × Fin inst.r)} {u : Fin inst.m}
    {pre vs : List (Fin inst.r)} {v : Fin inst.r}
    {vis : Vector Bool inst.r} {x : Data 34}
    (hd_le : d ≤ k) (hk_le : k ≤ inst.m + 1)
    (hsplit : inst.adj u = pre ++ v :: vs)
    (hfr : DfsFrame inst bOff k mate dist augPairs d path u pre vis x)
    (hcond : vget vis v = true ∨
      (vget vis v = false ∧ vget mate v = none ∧ d ≠ k) ∨
      (vget vis v = false ∧ ∃ w₀, vget mate v = some w₀ ∧
        ¬(d < k ∧ vget dist w₀ = some (d + 1))))
    (hfit : Fits w (bOff + 7 * inst.m + 5 * inst.r + inst.numEdges + 8))
    (heq_R : hkDfsLevel inst.graph mate dist (decide (f = 0)) d
        (dfsNext inst.graph inst.adj mate dist f d) u (v :: vs) vis [] =
      hkDfsLevel inst.graph mate dist (decide (f = 0)) d
        (dfsNext inst.graph inst.adj mate dist f d) u vs vis [])
    (ih_step : ∀ x₁, DfsFrame inst bOff k mate dist augPairs d path u (pre ++ [v]) vis x₁ →
      DfsLevelPost w bOff k f d inst mate dist augPairs path u vs vis x₁) :
    DfsLevelPost w bOff k f d inst mate dist augPairs path u (v :: vs) vis x := by
  have hc_loop : (Cond.eq active one).Holds x := by
    rw [Cond.holds_eq, hfr.hact, hfr.hb.hone]
  obtain ⟨x₁, he_skip, hr₁, hfr₁, hf_sub₁, hf_all₁⟩ :=
    exec_dfsStep_skip hd_le hk_le hsplit hfr hcond hfit
  have hrec := ih_step x₁ hfr₁
  dsimp only [DfsLevelPost] at hrec ⊢
  rw [heq_R]
  cases hr2 : (hkDfsLevel inst.graph mate dist (decide (f = 0)) d
      (dfsNext inst.graph inst.adj mate dist f d) u vs vis []).2 with
  | some q =>
    rw [hr2] at hrec
    obtain ⟨z, he_rest, hr_z, hal_z, hvis_z, haug_z, hf_z⟩ := hrec
    exact ⟨z, (ExecWithin.loop_iter hc_loop he_skip he_rest).mono
      (by simp only [List.length_cons]; omega),
      fun i hi => (hr_z i hi).trans (hr₁ i hi), hal_z, hvis_z, haug_z,
      fun a ha => (hf_z a ha).trans (hf_all₁ a ha)⟩
  | none =>
    rw [hr2] at hrec
    obtain ⟨y, htrans, hr_y, hal_y, hact_y, hvis_y, hf_y⟩ := hrec
    exact ⟨y, fun z T_after he_after =>
      (ExecWithin.loop_iter hc_loop he_skip (htrans z T_after he_after)).mono
        (by simp only [List.length_cons]; omega),
      fun i hi => (hr_y i hi).trans (hr₁ i hi), hal_y, hact_y, hvis_y,
      fun a ha => (hf_y a ha).trans (hf_sub₁ a ha)⟩

private theorem exec_dfsLevel_cons_unvisited {w bOff k f d : ℕ} {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r} {dist : Vector (Option ℕ) inst.m}
    {augPairs path : List (Fin inst.m × Fin inst.r)} {u : Fin inst.m}
    {pre vs : List (Fin inst.r)} {v : Fin inst.r}
    {vis : Vector Bool inst.r} {x : Data 34}
    (hd_le : d ≤ k) (hk_le : k ≤ inst.m + 1)
    (hsplit : inst.adj u = pre ++ v :: vs)
    (hfr : DfsFrame inst bOff k mate dist augPairs d path u pre vis x)
    (hfit : Fits w (bOff + 7 * inst.m + 5 * inst.r + inst.numEdges + 8))
    (ih_step : ∀ x₁, DfsFrame inst bOff k mate dist augPairs d path u (pre ++ [v]) vis x₁ →
      DfsLevelPost w bOff k f d inst mate dist augPairs path u vs vis x₁)
    (hunvis : inst.graph (u, v) = true → inst.adj u = (pre ++ [v]) ++ vs → vget vis v = false →
      DfsLevelPost w bOff k f d inst mate dist augPairs path u (v :: vs) vis x) :
    DfsLevelPost w bOff k f d inst mate dist augPairs path u (v :: vs) vis x := by
  have hGu : inst.graph (u, v) = true := decide_eq_true (by rw [hsplit]; simp)
  have hsplit' : inst.adj u = (pre ++ [v]) ++ vs := by simp [hsplit]
  by_cases hvv : vget vis v = false
  · exact hunvis hGu hsplit' hvv
  · have hvv_t : vget vis v = true := Bool.eq_true_of_not_eq_false hvv
    exact exec_dfsLevel_skip hd_le hk_le hsplit hfr (Or.inl hvv_t) hfit
      (by simp [hkDfsLevel, hvv_t]) ih_step

private theorem exec_dfsLevel {w bOff k : ℕ} {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r} {dist : Vector (Option ℕ) inst.m}
    (hk_le : k ≤ inst.m + 1) (augPairs : List (Fin inst.m × Fin inst.r)) :
    ∀ (f d : ℕ), f + d = k →
      ∀ (path : List (Fin inst.m × Fin inst.r)) (u : Fin inst.m)
        (pre vs : List (Fin inst.r)) (vis : Vector Bool inst.r) (x : Data 34),
        inst.adj u = pre ++ vs →
        DfsFrame inst bOff k mate dist augPairs d path u pre vis x →
        Fits w (bOff + 7 * inst.m + 5 * inst.r + inst.numEdges + 8) →
        DfsLevelPost w bOff k f d inst mate dist augPairs path u vs vis x := by
  intro f
  induction f with
  | zero =>
    intro d hfd path u pre vs vis x hsplit hfr hfit
    obtain rfl : d = k := by omega
    induction vs generalizing pre vis x with
    | nil => exact exec_dfsLevel_nil (le_refl d) hk_le hsplit hfr hfit
    | cons v vs ih =>
      refine exec_dfsLevel_cons_unvisited (le_refl d) hk_le hsplit hfr hfit
        (fun x₁ hfr₁ => ih (pre ++ [v]) vis x₁ (by simp [hsplit]) hfr₁) fun hGu hsplit' hvv => ?_
      cases hmv : vget mate v with
      | none =>
        obtain ⟨z, he_acc, hr_z, hal_z, hvis_z, haug_z, hf_z⟩ :=
          exec_dfsStep_accept hk_le hsplit hfr hvv hmv hfit
        simp only [DfsLevelPost, hkDfsLevel, hGu, hvv, hmv]
        exact ⟨z, he_acc.mono (by omega), hr_z, hal_z, hvis_z, haug_z, hf_z⟩
      | some w₀ =>
        exact exec_dfsLevel_skip (le_refl d) hk_le hsplit hfr
          (Or.inr (Or.inr ⟨hvv, w₀, hmv, fun h => Nat.lt_irrefl d h.1⟩)) hfit
          (by simp [hkDfsLevel, hGu, hvv, hmv])
          (fun x₁ hfr₁ => ih (pre ++ [v]) vis x₁ hsplit' hfr₁)
  | succ f ih_f =>
    intro d hfd path u pre vs vis x hsplit hfr hfit
    have hd_lt_k : d < k := by omega
    induction vs generalizing pre vis x with
    | nil => exact exec_dfsLevel_nil hd_lt_k.le hk_le hsplit hfr hfit
    | cons v vs ih =>
      refine exec_dfsLevel_cons_unvisited hd_lt_k.le hk_le hsplit hfr hfit
        (fun x₁ hfr₁ => ih (pre ++ [v]) vis x₁ (by simp [hsplit]) hfr₁) fun hGu hsplit' hvv => ?_
      have hc_loop : (Cond.eq active one).Holds x := by
        rw [Cond.holds_eq, hfr.hact, hfr.hb.hone]
      cases hmv : vget mate v with
      | none =>
        exact exec_dfsLevel_skip hd_lt_k.le hk_le hsplit hfr
          (Or.inr (Or.inl ⟨hvv, hmv, hd_lt_k.ne⟩)) hfit
          (by simp [hkDfsLevel, hGu, hvv, hmv])
          (fun x₁ hfr₁ => ih (pre ++ [v]) vis x₁ hsplit' hfr₁)
      | some w₀ =>
        by_cases hdw : vget dist w₀ = some (d + 1)
        · obtain ⟨x_push, he_push, hr_p, hfr_p, hspd_p, hf_sub_p, hf_all_p⟩ :=
            exec_dfsStep_push hd_lt_k hk_le hsplit hfr hvv hmv hdw hfit
          have hpot_v : dfsPot inst mate (vset vis v true) +
              (38 * (inst.adj w₀).length + 14) = dfsPot inst mate vis := by
            simpa [dfsVertWeight, hkDfsCost, hmv] using
              dfsPot_vset_true (inst := inst) (mate := mate) hvv
          have hchild := ih_f (d + 1) (by omega) (path ++ [(u, v)]) w₀ [] (inst.adj w₀)
            (vset vis v true) x_push rfl hfr_p hfit
          dsimp only [DfsLevelPost] at hchild ⊢
          rw [← hkDfs_eq_dfsLevel] at hchild
          obtain ⟨_, hpot_child, hcov_child⟩ :=
            hkDfs_pure_props (inst := inst) (mate := mate) (dist := dist) f (d + 1) w₀
              (vset vis v true) (augPairs ++ (path ++ [(u, v)])) hfr_p.hcovers
          have heq_step : hkDfsLevel inst.graph mate dist (decide (f + 1 = 0)) d
              (dfsNext inst.graph inst.adj mate dist (f + 1) d) u (v :: vs) vis [] =
            let res := hkDfs inst.graph inst.adj mate dist f (d + 1) w₀ (vset vis v true) []
            match res.2 with
            | some qw => (res.1, some ((u, v) :: qw))
            | none => hkDfsLevel inst.graph mate dist (decide (f + 1 = 0)) d
                (dfsNext inst.graph inst.adj mate dist (f + 1) d) u vs res.1 [] := by
            simp only [hkDfsLevel, hGu, hvv, hmv, hdw, dfsNext]
            cases (hkDfs inst.graph inst.adj mate dist f (d + 1) w₀ (vset vis v true) []).2 <;>
              simp
          rw [heq_step]
          dsimp only
          cases hrw : (hkDfs inst.graph inst.adj mate dist f (d + 1) w₀
              (vset vis v true) []).2 with
          | some qw =>
            rw [hrw] at hchild hcov_child
            dsimp only
            obtain ⟨z, he_child, hr_z, hal_z, hvis_z, haug_z, hf_z⟩ := hchild
            simp only [List.append_assoc, List.singleton_append] at hal_z haug_z
            exact ⟨z, (ExecWithin.loop_iter hc_loop he_push he_child).mono
              (by simp only [List.length_cons]; omega),
              fun i hi => (hr_z i hi).trans (hr_p i hi), hal_z, hvis_z, haug_z,
              fun a ha => (hf_z a ha).trans (hf_all_p a ha)⟩
          | none =>
            rw [hrw] at hchild hcov_child
            dsimp only
            obtain ⟨y_pop, htrans_c, hr_c, hal_c, hact_c, hvis_c, hf_c⟩ := hchild
            rw [ite_eq_right (Nat.succ_ne_zero d)] at hact_c
            have hcov_back : VisCovers
                (hkDfs inst.graph inst.adj mate dist f (d + 1) w₀ (vset vis v true) []).1
                (augPairs ++ path) :=
              ⟨hfr.hcovers.1, fun e he => hcov_child.2 e (by
                simp only [List.mem_append] at he ⊢
                exact he.elim Or.inl (Or.inr ∘ Or.inl))⟩
            have haug_le : augPairs.length ≤ inst.r :=
              Nat.le_of_add_right_le (List.length_append .. ▸ hfr.hcovers.length_le)
            have hc_d {a} (ha : DfsSubtreeOutside inst bOff d a) : y_pop.mem a = x.mem a :=
              (hf_c a (by simp only [DfsSubtreeOutside] at ha ⊢; omega)).trans (hf_sub_p a ha)
            have hc_far {a} (ha : ¬(bOff + inst.m + 1 + inst.numEdges + inst.r + 3 * inst.m ≤ a ∧
                a < bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 6 * inst.m + 6)) :
                y_pop.mem a = x.mem a :=
              hc_d (by simp only [DfsSubtreeOutside]; omega)
            have hfr_pop : DfsFrame inst bOff k mate dist augPairs d path u (pre ++ [v])
                (hkDfs inst.graph inst.adj mate dist f (d + 1) w₀ (vset vis v true) []).1
                y_pop :=
              { hplen := hfr.hplen
                hcovers := hcov_back
                hb := hfr_p.hb.of_eq fun i hi => hr_c i (by omega)
                hcsr := hfr.hcsr.of_outside fun _ _ => hc_far (by omega)
                hmate := hfr.hmate.of_outside fun _ _ => hc_far (by omega)
                hdM := hfr.hdM.of_outside fun _ _ => hc_far (by omega)
                hvisM := hvis_c
                haugM := hfr.haugM.of_outside haug_le fun _ _ => hc_far (by omega)
                hstack := fun i hi => by
                  rw [hc_d (by simp only [DfsSubtreeOutside]; omega),
                    hc_d (by simp only [DfsSubtreeOutside]; omega)]
                  exact hfr.hstack i hi
                hsu := (hc_d (by simp only [DfsSubtreeOutside]; omega)).trans hfr.hsu
                hsp := (hf_c _ (by simp only [DfsSubtreeOutside]; omega)).trans hspd_p
                hrk := (hr_c rk (by decide)).trans hfr_p.hrk
                hrd := by simpa using hact_c.2
                hal := hal_c
                hact := hact_c.1 }
            have hpot_rem := (hkDfsLevel_pure_props (mate := mate) (dist := dist) (f + 1) d
              (fun w' vis₀ ps₀ hc => hkDfs_pure_props f (d + 1) w' vis₀ ps₀ hc)
              u vs _ (augPairs ++ path) hcov_back).2.1
            have hrem := ih (pre ++ [v]) _ y_pop hsplit' hfr_pop
            dsimp only [DfsLevelPost] at hrem
            cases hr2 : (hkDfsLevel inst.graph mate dist (decide (f + 1 = 0)) d
                (dfsNext inst.graph inst.adj mate dist (f + 1) d) u vs
                (hkDfs inst.graph inst.adj mate dist f (d + 1) w₀
                  (vset vis v true) []).1 []).2 with
            | some q =>
              rw [hr2] at hrem
              obtain ⟨z, he_rem, hr_z, hal_z, hvis_z, haug_z, hf_z⟩ := hrem
              exact ⟨z, (ExecWithin.loop_iter hc_loop he_push (htrans_c z _ he_rem)).mono
                (by simp only [List.length_cons]; omega),
                fun i hi => (hr_z i hi).trans ((hr_c i hi).trans (hr_p i hi)),
                hal_z, hvis_z, haug_z, fun a ha => (hf_z a ha).trans (hc_far (by omega))⟩
            | none =>
              rw [hr2] at hrem
              obtain ⟨y_end, htrans_rem, hr_end, hal_end, hact_end, hvis_end, hf_end⟩ := hrem
              exact ⟨y_end, fun z T_after he_after =>
                (ExecWithin.loop_iter hc_loop he_push
                  (htrans_c z _ (htrans_rem z T_after he_after))).mono
                  (by simp only [List.length_cons]; omega),
                fun i hi => (hr_end i hi).trans ((hr_c i hi).trans (hr_p i hi)),
                hal_end, hact_end, hvis_end, fun a ha => (hf_end a ha).trans (hc_d ha)⟩
        · exact exec_dfsLevel_skip hd_lt_k.le hk_le hsplit hfr
            (Or.inr (Or.inr ⟨hvv, w₀, hmv, fun h => hdw h.2⟩)) hfit
            (by simp [hkDfsLevel, hGu, hvv, hmv, hdw])
            (fun x₁ hfr₁ => ih (pre ++ [v]) vis x₁ hsplit' hfr₁)

private def dfsRootSetup : Code .standard 34 := ram[
  rd ← #0;
  addr ← bStackUReg; *addr ← qHead;
  addr ← bOffReg + qHead; val ← *addr;
  addr ← bStackPosReg; *addr ← val;
  active ← one ]

private def dfsRootBody : Code .standard 34 :=
  .seq (ram[ addr ← bDistReg + qHead; val ← *addr ])
    (.seq (.branch (.eq val one) (.seq dfsRootSetup dfsLoop) (ram[ tmp ← zero ]))
      (ram[ qHead ← qHead + one ]))

private def applyAugBody : Code .standard 34 := ram[
  addr ← bAugUReg + idx; val ← *addr;
  addr ← bAugVReg + idx; val2 ← *addr;
  addr ← bColMateReg + val2; *addr ← val;
  idx ← idx + one ]

private def applyAugCode : Code .standard 34 :=
  .seq (ram[ idx ← #0 ]) (.loop (.lt idx augLen) applyAugBody)

/-- Explicit-stack DFS augmentation phase (`O(m + r + |E|)` instructions per phase). -/
def dfsPhaseCode : Code .standard 34 :=
  .seq (clearAt bVisReg rr)
    (.seq (ram[ augLen ← #0; qHead ← #0 ])
      (.seq (.loop (.lt qHead rm) dfsRootBody) applyAugCode))

/-- A DFS from a layer-`0` root `u` that ends with the visited flags `vis'` and finds the
augmenting path `q`, if any: `dfsLoop` appends `q` to the collected pairs, within the work of the
neighbour scans of `u` and the potential the new visited flags use. -/
private theorem exec_dfsRoot {w bOff k : ℕ} {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r} {dist : Vector (Option ℕ) inst.m}
    (hk_le : k ≤ inst.m + 1) (augPairs : List (Fin inst.m × Fin inst.r)) (u : Fin inst.m)
    (vis vis' : Vector Bool inst.r) (q : Option (List (Fin inst.m × Fin inst.r)))
    (hres : hkDfs inst.graph inst.adj mate dist k 0 u vis [] = (vis', q)) {x : Data 34}
    (hfr : DfsFrame inst bOff k mate dist augPairs 0 [] u [] vis x)
    (hfit : Fits w (bOff + 7 * inst.m + 5 * inst.r + inst.numEdges + 8)) :
    ∃ z, ExecWithin w dfsLoop x z (38 * (inst.adj u).length +
        (dfsPot inst mate vis - dfsPot inst mate vis') + 12 * (q.getD []).length + 35) ∧
      dfsPot inst mate vis' ≤ dfsPot inst mate vis ∧
      (∀ i : Fin 34, i.val < 25 → z.regs i = x.regs i) ∧
      z.regs augLen = (augPairs ++ q.getD []).length ∧
      VisCovers vis' (augPairs ++ q.getD []) ∧
      VisMem inst bOff vis' z.mem ∧ AugMem inst bOff (augPairs ++ q.getD []) z.mem ∧
      ∀ a, ¬(bOff + inst.m + 1 + inst.numEdges + inst.r + 3 * inst.m ≤ a ∧
          a < bOff + inst.m + 1 + inst.numEdges + 4 * inst.r + 6 * inst.m + 6) →
        z.mem a = x.mem a := by
  have hdfs := exec_dfsLevel hk_le augPairs k 0 (by omega) [] u [] (inst.adj u) vis x rfl hfr hfit
  obtain ⟨-, hpot, hcov⟩ := hkDfs_pure_props (inst := inst) (mate := mate) (dist := dist) k 0 u
    vis augPairs (by simpa using hfr.hcovers)
  dsimp only [DfsLevelPost] at hdfs
  rw [← hkDfs_eq_dfsLevel, hres] at hdfs
  dsimp only at hdfs
  rw [hres] at hpot hcov
  cases q with
  | some q =>
    obtain ⟨z, he, hr, hal, hvis, haug, hf⟩ := hdfs
    simp only [List.nil_append] at hal haug
    exact ⟨z, he.mono (by rw [Option.getD_some, hcov.2]; omega), hpot, hr, hal, hcov.1, hvis, haug,
      hf⟩
  | none =>
    obtain ⟨y, htrans, hr, hal, hact, hvis, hf⟩ := hdfs
    have hc : ¬(Cond.eq active one).Holds y := by
      rw [Cond.holds_eq, hact, (hr one (by decide)).trans hfr.hb.hone]
      simp
    simp only [Option.getD_none, List.append_nil, List.length_nil]
    exact ⟨y, (htrans y 2 (ExecWithin.loop_exit hc)).mono (by omega), hpot, hr, hal, hcov, hvis,
      hfr.haugM.of_outside hcov.length_le fun a ha =>
        hf a (by simp only [DfsSubtreeOutside]; omega),
      fun a ha => hf a (by simp only [DfsSubtreeOutside]; omega)⟩

private theorem exec_dfsRootsLoop {w bOff k : ℕ} {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r} {dist : Vector (Option ℕ) inst.m}
    (hk_le : k ≤ inst.m + 1)
    (pre us : List (Fin inst.m)) (hsplit : List.finRange inst.m = pre ++ us)
    (vis : Vector Bool inst.r)
    (augPairs pureAcc : List (Fin inst.m × Fin inst.r))
    (hcovers : VisCovers vis augPairs)
    (hfin_eq : augPairs.toFinset = pureAcc.toFinset)
    (x : Data 34) (hb : BaseRegs inst bOff x) (hcsr : CSRMem inst bOff x.mem)
    (hmate : MateMem inst bOff mate x.mem)
    (hdM : DistMem inst bOff dist x.mem)
    (hvisM : VisMem inst bOff vis x.mem)
    (haugM : AugMem inst bOff augPairs x.mem)
    (hrk : x.regs rk = k)
    (hqh : x.regs qHead = pre.length)
    (hal : x.regs augLen = augPairs.length)
    (hfit : Fits w (bOff + 7 * inst.m + 5 * inst.r + inst.numEdges + 8)) :
    ∃ y augPairs',
      ExecWithin w (.loop (.lt qHead rm) dfsRootBody) x y
        ((us.map (fun u => 38 * (inst.adj u).length + 49)).sum +
          dfsPot inst mate vis + 12 * (augPairs'.length - augPairs.length) + 2) ∧
      augPairs.length ≤ augPairs'.length ∧
      (∀ i : Fin 34, i.val < 20 → y.regs i = x.regs i) ∧
      y.regs augLen = augPairs'.length ∧
      VisCovers (Vector.replicate inst.r true) augPairs' ∧
      augPairs'.toFinset = (hkDfsRoots inst.graph inst.adj mate dist k us vis pureAcc).toFinset ∧
      AugMem inst bOff augPairs' y.mem ∧
      (∀ a, ¬(bOff + inst.m + 1 + inst.numEdges + inst.r + 3 * inst.m ≤ a ∧
          a < bOff + inst.m + 1 + inst.numEdges + 4 * inst.r + 6 * inst.m + 6) →
        y.mem a = x.mem a) := by
  induction us generalizing pre vis augPairs pureAcc x with
  | nil =>
    simp only [List.append_nil] at hsplit
    have hc : ¬(Cond.lt qHead rm).Holds x := by
      simp [Cond.holds_lt, hqh, hb.hrm, ← List.length_finRange (n := inst.m), hsplit]
    exact ⟨x, augPairs, (ExecWithin.loop_exit hc).mono (by omega), le_refl _,
      fun _ _ => rfl, hal, ⟨hcovers.1, fun _ _ => by simp [vget_replicate]⟩,
      hfin_eq, haugM, fun _ _ => rfl⟩
  | cons u us ih =>
    have hu_val : u.val = pre.length := by
      have h := congrArg (·[pre.length]?) hsplit
      simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_eq_some_iff, List.getElem_finRange] at h
      obtain ⟨_, rfl⟩ := h
      rfl
    have hc_loop : (Cond.lt qHead rm).Holds x := by
      simp [Cond.holds_lt, hqh, hb.hrm, ← hu_val]
    -- One iteration: the DFS from `u` if `u` is a root, and the state `hkDfsRoots` reaches.
    obtain ⟨vis₁, aug₁, pure₁, x₁, he₁, hpot₁, hle₁, hr₁, hqh₁, hal₁, hcov₁, hfin₁, hvis₁, haug₁,
        hf₁, hroots⟩ : ∃ vis₁ aug₁ pure₁ x₁, ExecWithin w dfsRootBody x x₁
          (38 * (inst.adj u).length + 47 + (dfsPot inst mate vis - dfsPot inst mate vis₁) +
            12 * (aug₁.length - augPairs.length)) ∧
        dfsPot inst mate vis₁ ≤ dfsPot inst mate vis ∧ augPairs.length ≤ aug₁.length ∧
        (∀ i : Fin 34, i.val < 22 → x₁.regs i = x.regs i) ∧
        x₁.regs qHead = u.val + 1 ∧ x₁.regs augLen = aug₁.length ∧ VisCovers vis₁ aug₁ ∧
        aug₁.toFinset = pure₁.toFinset ∧ VisMem inst bOff vis₁ x₁.mem ∧
        AugMem inst bOff aug₁ x₁.mem ∧
        (∀ a, ¬(bOff + inst.m + 1 + inst.numEdges + inst.r + 3 * inst.m ≤ a ∧
            a < bOff + inst.m + 1 + inst.numEdges + 4 * inst.r + 6 * inst.m + 6) →
          x₁.mem a = x.mem a) ∧
        hkDfsRoots inst.graph inst.adj mate dist k (u :: us) vis pureAcc =
          hkDfsRoots inst.graph inst.adj mate dist k us vis₁ pure₁ := by
      rw [← hu_val] at hqh
      by_cases hdu0 : vget dist u = some 0
      · rcases hres : hkDfs inst.graph inst.adj mate dist k 0 u vis [] with ⟨vis₁, q⟩
        refine ⟨vis₁, augPairs ++ q.getD [], (q.map (· ++ pureAcc)).getD pureAcc,
          WP.exists_execWithin ?_⟩
        wram_exec [dfsRootBody, dfsRootSetup, hb.hbDist, hqh, hdM u, hdu0, encodeDist, hb.hone,
          hb.hbStackU, hb.hbOff, hb.hbStackPos, hcsr.hoff u.isLt.le]
        wram_call (exec_dfsRoot (bOff := bOff) hk_le augPairs u vis vis₁ q hres ..)
          with z ⟨hpot, hr, hal', hcov', hvis', haug', hf'⟩
        · have hzq : z.regs qHead = u.val := by rw [hr qHead (by decide)]; wram_simp [hqh]
          have hz1 : z.regs one = 1 := by rw [hr one (by decide)]; wram_simp [hb.hone]
          wram_exec [hzq, hz1]
          wram_simp [hzq, hz1]
          refine ⟨by simp only [List.length_append, Nat.add_sub_cancel_left]; omega, hpot,
            by simp, fun i hi => ?_, hal', hcov', by cases q <;> simp [hfin_eq, Finset.union_comm],
            hvis', haug', fun a ha => ?_, ?_⟩
          · wram_simp
            rw [hr i (by omega)]
            wram_simp
          · rw [hf' a ha]
            wram_simp
          · simp only [hkDfsRoots, hdu0, ↓reduceIte]
            rw [hkDfs_acc, hres]
        · exact { hplen := rfl
                  hcovers := by simpa using hcovers
                  hb := hb.of_eq fun i hi => by wram_simp
                  hcsr := hcsr.of_outside fun a ha => by wram_simp
                  hmate := hmate.of_outside fun a ha => by wram_simp
                  hdM := hdM.of_outside fun a ha => by wram_simp
                  hvisM := hvisM.of_outside fun a ha => by wram_simp
                  haugM := haugM.of_outside hcovers.length_le fun a ha => by wram_simp
                  hstack := fun _ hi => absurd hi (Nat.not_lt_zero _)
                  hsu := by wram_simp
                  hsp := by wram_simp [List.length_nil]
                  hrk := by wram_simp [hrk]
                  hrd := by wram_simp
                  hal := by wram_simp [hal]
                  hact := by wram_simp }
      · have hne : encodeDist (vget dist u) ≠ 1 := fun h =>
          hdu0 (by revert h; cases vget dist u <;> simp [encodeDist])
        refine ⟨vis, augPairs, pureAcc, WP.exists_execWithin ?_⟩
        wram_exec [dfsRootBody, hb.hbDist, hqh, hdM u, hne, hb.hone, hb.hzero]
        wram_simp [hal]
        exact ⟨le_rfl, le_rfl, fun i hi => by wram_simp, hcovers, hfin_eq, hvisM, haugM,
          fun _ _ => trivial, by simp [hkDfsRoots, hdu0]⟩
    obtain ⟨y, augPairs', he_rest, hle₂, hr₂, hal₂, hcov₂, hfin₂, haug₂, hf₂⟩ :=
      ih (pre ++ [u]) (by simp [hsplit]) vis₁ aug₁ pure₁ hcov₁ hfin₁ x₁
        (hb.of_eq fun i hi => hr₁ i (by omega)) (hcsr.of_outside fun a ha => hf₁ a (by omega))
        (hmate.of_outside fun a ha => hf₁ a (by omega))
        (hdM.of_outside fun a ha => hf₁ a (by omega))
        hvis₁ haug₁ ((hr₁ rk (by decide)).trans hrk) (by simpa [hu_val] using hqh₁) hal₁
    exact ⟨y, augPairs', (ExecWithin.loop_iter hc_loop he₁ he_rest).mono
      (by simp only [List.map_cons, List.sum_cons]; omega),
      hle₁.trans hle₂, fun i hi => (hr₂ i hi).trans (hr₁ i (by omega)), hal₂, hcov₂,
      by rwa [hroots], haug₂, fun a ha => (hf₂ a ha).trans (hf₁ a ha)⟩

private theorem exec_applyAugCode {w bOff : ℕ} {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r}
    (augPairs : List (Fin inst.m × Fin inst.r))
    (hlen_le : augPairs.length ≤ inst.r)
    (x : Data 34) (hb : BaseRegs inst bOff x)
    (hmate : MateMem inst bOff mate x.mem)
    (haugM : AugMem inst bOff augPairs x.mem)
    (hal : x.regs augLen = augPairs.length)
    (hfit : Fits w (bOff + 7 * inst.m + 5 * inst.r + inst.numEdges + 8)) :
    ∃ y, ExecWithin w applyAugCode x y (9 * augPairs.length + 3) ∧
      (∀ i : Fin 34, i.val < 20 → y.regs i = x.regs i) ∧
      MateMem inst bOff (hkApplyEdges mate augPairs) y.mem ∧
      (∀ a, ¬(bOff + inst.m + 1 + inst.numEdges ≤ a ∧
          a < bOff + inst.m + 1 + inst.numEdges + inst.r) → y.mem a = x.mem a) := by
  obtain ⟨y, he, hmate', hf'⟩ : ∃ y, ExecWithin w applyAugCode x y (9 * augPairs.length + 3) ∧
      MateMem inst bOff (hkApplyEdges mate augPairs) y.mem ∧
      (∀ a, ¬(bOff + inst.m + 1 + inst.numEdges ≤ a ∧
          a < bOff + inst.m + 1 + inst.numEdges + inst.r) → y.mem a = x.mem a) := by
    refine WP.exists_execWithin ?_
    wram_exec [applyAugCode]
    wram_fold (fun rest y => y.regs idx + rest.length = augPairs.length ∧
        MateMem inst bOff (hkApplyEdges mate (augPairs.take (y.regs idx))) y.mem ∧
        ∀ a, ¬(bOff + inst.m + 1 + inst.numEdges ≤ a ∧
          a < bOff + inst.m + 1 + inst.numEdges + inst.r) → y.mem a = x.mem a)
      over (List.replicate augPairs.length ()) cost (fun _ => 7)
    case init => wram_simp; exact ⟨by simp, by simpa [hkApplyEdges] using hmate, fun _ _ => trivial⟩
    case exit => rintro v m ⟨hk, -⟩; rw [hal]; omega
    case step =>
      rintro _ as v m ⟨hk, hmate_y, hf_y⟩
      have hlt : v idx < augPairs.length := by omega
      have hv_lt := (augPairs[v idx]'hlt).2.isLt
      refine ⟨by rw [hal]; omega, ?_⟩
      wram_exec [applyAugBody, hb.hbAugU, hb.hbAugV, hb.hbColMate, hb.hone,
        (hf_y _ (by omega)).trans (haugM (v idx) hlt).1,
        (hf_y _ (by omega)).trans (haugM (v idx) hlt).2]
      wram_simp
      refine ⟨by omega, fun v₀ => ?_, fun a ha => by wram_simp; exact hf_y a ha⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
      simp only [hkApplyEdges, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases eq_or_ne v₀ (augPairs[v idx]'hlt).2 with rfl | hne
      · simp [encodeOptFin]
      · rw [Function.update_of_ne (by have := Fin.val_ne_of_ne hne; omega),
          vget_vset_ne _ _ hne.symm]
        exact hmate_y v₀
    case post =>
      rintro v m ⟨hk, hmate', hf'⟩
      rw [List.take_of_length_le (by omega)] at hmate'
      exact ⟨by simp; omega, hmate', hf'⟩
  exact ⟨y, he, fun i hi => he.regs_eq (by revert i; decide), hmate', hf'⟩

/-- `O(m + r + |E|)` execution of `dfsPhaseCode`, agreeing with `hkPhase`. -/
theorem exec_dfsPhaseCode {w bOff k : ℕ} {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r} {dist : Vector (Option ℕ) inst.m}
    (hM : IsMatching inst.graph (mateMatching mate))
    (hk_le : k ≤ inst.m + 1)
    (x : Data 34) (hb : BaseRegs inst bOff x) (hcsr : CSRMem inst bOff x.mem)
    (hmate : MateMem inst bOff mate x.mem)
    (hdM : DistMem inst bOff dist x.mem)
    (hrk : x.regs rk = k)
    (hfit : Fits w (bOff + 7 * inst.m + 5 * inst.r + inst.numEdges + 8)) :
    ∃ y, ExecWithin w dfsPhaseCode x y (49 * inst.m + 39 * inst.r + 76 * inst.numEdges + 11) ∧
      (∀ i : Fin 34, i.val < 20 → y.regs i = x.regs i) ∧
      MateMem inst bOff (hkPhase inst.graph inst.adj mate dist k) y.mem ∧
      (∀ a, ¬(bOff + inst.m + 1 + inst.numEdges ≤ a ∧
          a < bOff + inst.m + 1 + inst.numEdges + 4 * inst.r + 6 * inst.m + 6) →
        y.mem a = x.mem a) := by
  obtain ⟨y₁, he₁, hr₁, hzero₁, hkeep₁⟩ := exec_clearAt bVisReg rr (by decide) (by decide) x
    hb.hzero hb.hone hb.hbVis hb.hrr (hfit.of_le (by omega))
  have he₂ : ExecWithin w (.seq (ram[ augLen ← #0 ]) (ram[ qHead ← #0 ]) : Code .standard 34)
      y₁ ((y₁.set augLen 0).set qHead 0) 2 := by
    wram_exec
  have hb₂ : BaseRegs inst bOff ((y₁.set augLen 0).set qHead 0) :=
    hb.of_eq fun i hi => by wram_simp [hr₁ i (by omega)]
  have hcov₀ : VisCovers (Vector.replicate inst.r false) ([] : List (Fin inst.m × Fin inst.r)) :=
    ⟨List.nodup_nil, fun _ h => nomatch h⟩
  obtain ⟨y₃, augPairs', he₃, _, hr₃, hal₃, hcov₃, hfin₃, haug₃, hf₃⟩ :=
    exec_dfsRootsLoop hk_le [] (List.finRange inst.m) rfl (Vector.replicate inst.r false)
      [] [] hcov₀ rfl _ hb₂ (hcsr.of_outside fun a ha => hkeep₁ a (by omega))
      (hmate.of_outside fun a ha => hkeep₁ a (by omega))
      (hdM.of_outside fun a ha => hkeep₁ a (by omega))
      (fun v => by simpa [vget_replicate] using hzero₁ v v.isLt) (fun _ hi => nomatch hi)
      (by wram_simp [hr₁ rk (by decide), hrk]) (by wram_simp; rfl) (by wram_simp; rfl) hfit
  have hlen_aug : augPairs'.length ≤ inst.r := hcov₃.length_le
  have hmate₃ : MateMem inst bOff mate y₃.mem :=
    hmate.of_outside fun a ha => (hf₃ a (by omega)).trans (hkeep₁ a (by omega))
  obtain ⟨y₄, he₄, hr₄, hmate₄, hf₄⟩ :=
    exec_applyAugCode augPairs' hlen_aug y₃ (hb₂.of_eq fun i hi => hr₃ i (by omega))
      hmate₃ haug₃ hal₃ hfit
  rw [hkApplyEdges_eq_of_toFinset_eq mate hcov₃.1
    (hkDfsRoots_nodup_snd mate dist k (List.finRange inst.m)
      (Vector.replicate inst.r false) [] hcov₀) hfin₃] at hmate₄
  have hsum_roots :
      ((List.finRange inst.m).map (fun u => 38 * (inst.adj u).length + 49)).sum =
        38 * inst.numEdges + 49 * inst.m := by
    rw [← Fin.sum_univ_def]
    simp [SparseInstance.numEdges, bipAdjSteps, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Nat.mul_comm]
  have hpot_init := dfsPot_replicate_le hM
  refine ⟨y₄, (he₁.seq (he₂.seq (he₃.seq he₄))).mono ?_,
    fun i hi => (hr₄ i hi).trans ((hr₃ i hi).trans (by wram_simp [hr₁ i (by omega)])),
    hmate₄, fun a ha =>
      (hf₄ a (by omega)).trans ((hf₃ a (by omega)).trans (hkeep₁ a (by omega)))⟩
  simp only [List.length_nil, Nat.sub_zero] at he₃
  omega

end Cslib.Algorithms.WordRAM.HopcroftKarp.Internal
