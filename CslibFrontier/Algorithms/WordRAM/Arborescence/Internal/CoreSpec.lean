/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Arborescence.Internal.CoreProg
public import CslibFrontier.Algorithms.WordRAM.Arborescence.Internal.ReducedCost
import CslibFrontier.Algorithms.WordRAM.Arborescence.Internal.BasicSpec
import CslibFrontier.Algorithms.WordRAM.Arborescence.Internal.BestEntryExitSpec
import CslibFrontier.Algorithms.WordRAM.Arborescence.Internal.ContractSpec
import CslibFrontier.Algorithms.WordRAM.Arborescence.Internal.ExpandSpec
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Fits

/-!
# Full `edmondsCoreProg_spec` correctness and `O(n³)` memory-cost theorem (internal)

Combines the forward contraction loop and backward expansion loop invariants to establish
`edmondsCoreProg_spec` with `O(n³)` total `memoryCost` and width-independent admissibility.
-/

namespace Cslib.Algorithms.WordRAM.Arborescence.Internal

open Cslib.Algorithms.Lean.Arborescence
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.Signed

/-! ### Full solver `edmondsCoreProg_spec`, entry programs, and `O(n³)` Word-RAM theorems -/

private structure LevelFrame (n : ℕ) where
  parents : ParentTable n
  inCycle : Vector Bool n
  bEntry : Vector (Option (Fin n)) n
  bExit : Vector (Option (Fin n)) n
  x0 : Fin n

private def expandFrames {n : ℕ} : List (LevelFrame n) → ParentTable n → ParentTable n
  | [], q => q
  | fr :: rest, q =>
    expandParentTable fr.parents fr.inCycle fr.bEntry fr.bExit fr.x0 (expandFrames rest q)

private theorem expandFrames_append_singleton {n : ℕ} (frs : List (LevelFrame n))
    (fr : LevelFrame n) (q : ParentTable n) :
    expandFrames (frs ++ [fr]) q =
      expandFrames frs (expandParentTable fr.parents fr.inCycle fr.bEntry fr.bExit fr.x0 q) := by
  induction frs with
  | nil => rfl
  | cons _ _ ih => simp [expandFrames, ih]

private def FrameStored (ws n k : ℕ) (fr : LevelFrame n) (s : Memory.State) : Prop :=
  s.mem (frameRepAddr ws n k) = fr.x0.val ∧
    (∀ v : Fin n, s.mem (frameParentBase ws n k + v.val) = (fr.parents[v.val]).val) ∧
    (∀ v : Fin n, s.mem (frameMaskBase ws n k + v.val) = if fr.inCycle[v.val] then 1 else 0) ∧
    (∀ v : Fin n, s.mem (frameBEntryBase ws n k + v.val) = optFinIdx fr.bEntry[v.val]) ∧
    (∀ v : Fin n, s.mem (frameBExitBase ws n k + v.val) = optFinIdx fr.bExit[v.val])

/-- The cells one contraction round may change: the current tables and candidate arrays, and the
frame's mask, entry, exit and representative cells. -/
private def roundFrame (ws n k : ℕ) : Set ℕ :=
  {a | (ws ≤ a ∧ a < ws + 4 * (n * n) + 2 * n) ∨
    (frameMaskBase ws n k ≤ a ∧ a < frameBase ws n k + (4 * n + 1))}

/-- Close an address-disjointness or region-membership goal by `omega` over the arithmetic
hypotheses, after unfolding region membership and the workspace layout. -/
local macro "layout_omega" : tactic => `(tactic| (
  try dsimp -failIfUnchanged only [roundFrame, Set.mem_ofPred_eq, curAdjBase, curCostBase,
    candPredBase, candCostBase, frameParentBase, frameMaskBase, frameBEntryBase, frameBExitBase,
    frameRepAddr, frameBase, curParentBase, nextParentBase, wsSize]
  omega))

/-- A stored frame survives a step that changes only cells satisfying `P`, when the frame's
cells avoid `P`; the default proof of that disjointness unfolds the workspace layout. -/
private theorem frameStored_congr {ws n k : ℕ} {fr : LevelFrame n} {P : ℕ → Prop}
    {s₁ s₂ : Memory.State} (hmod : ∀ addr, ¬P addr → s₂.mem addr = s₁.mem addr)
    (h : FrameStored ws n k fr s₁)
    (hdisj : ∀ addr, frameBase ws n k ≤ addr → addr < frameBase ws n k + (4 * n + 1) → ¬P addr :=
      by intro a h1 h2; dsimp -failIfUnchanged only [frameBase, curAdjBase, curCostBase,
        candPredBase, candCostBase, frameParentBase, frameMaskBase, frameBEntryBase,
        frameBExitBase, frameRepAddr, curParentBase, nextParentBase, wsSize] at h1 h2 ⊢; omega) :
    FrameStored ws n k fr s₂ := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨(hmod _ (hdisj _ ?_ ?_)).trans h0, fun v => (hmod _ (hdisj _ ?_ ?_)).trans (h1 v),
    fun v => (hmod _ (hdisj _ ?_ ?_)).trans (h2 v), fun v => (hmod _ (hdisj _ ?_ ?_)).trans (h3 v),
    fun v => (hmod _ (hdisj _ ?_ ?_)).trans (h4 v)⟩ <;> layout_omega

/-- A matrix stored at `base` survives a step that changes only cells satisfying `P`, when its
cells avoid `P`; the default proof of that disjointness unfolds the workspace layout. -/
private theorem matrix_mem_congr {n base : ℕ} {P : ℕ → Prop} {s₁ s₂ : Memory.State}
    {val : Fin n → Fin n → ℕ}
    (hmod : ∀ addr, ¬P addr → s₂.mem addr = s₁.mem addr)
    (hprev : ∀ u col : Fin n, s₁.mem (base + u.val * n + col.val) = val u col)
    (hdisj : ∀ u col : Fin n, u.val * n + col.val < n * n → ¬P (base + u.val * n + col.val) := by
      intro u col hlt; layout_omega) :
    ∀ u col : Fin n, s₂.mem (base + u.val * n + col.val) = val u col := fun u col =>
  (hmod _ (hdisj u col (List.mul_add_lt_sq u.isLt col.isLt))).trans (hprev u col)

/-- A vector stored at `base` survives a step that changes only cells satisfying `P`, when its
cells avoid `P`; the default proof of that disjointness unfolds the workspace layout. -/
private theorem vec_mem_congr {n base : ℕ} {P : ℕ → Prop} {s₁ s₂ : Memory.State}
    {val : Fin n → ℕ}
    (hmod : ∀ addr, ¬P addr → s₂.mem addr = s₁.mem addr)
    (hprev : ∀ x : Fin n, s₁.mem (base + x.val) = val x)
    (hdisj : ∀ x : Fin n, ¬P (base + x.val) := by intro x; layout_omega) :
    ∀ x : Fin n, s₂.mem (base + x.val) = val x := fun x =>
  (hmod _ (hdisj x)).trans (hprev x)

/-- An old-form memory specification (admissible history, cost bound, unchanged frontier, every
cell outside `P` unchanged) as a framed triple, over a frame `S` containing `P`, that fixes the
result and final state, so that `framed_triple` can call it. The default proof of `P ⊆ S` unfolds
the workspace layout. -/
private theorem framedTriple_of_spec {α : Type} {w c : ℕ} {s : Memory.State}
    {p : Memory.Prog α} {P : ℕ → Prop} {S : Set ℕ}
    (hv : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p))
    (hc : memoryCost p s ≤ c) (hfr : ((Memory.spec 0).clientState s p).frontier = s.frontier)
    (hmod : ∀ a, ¬P a → ((Memory.spec 0).clientState s p).mem a = s.mem a)
    (hPS : ∀ a, P a → a ∈ S := by
      intro a ha; dsimp -failIfUnchanged only [roundFrame, Set.mem_ofPred_eq, curAdjBase,
        curCostBase, candPredBase, candCostBase, frameParentBase, frameMaskBase, frameBEntryBase,
        frameBExitBase, frameRepAddr, frameBase, curParentBase, nextParentBase, wsSize] at ha ⊢
      omega) :
    Memory.FramedTriple w s p c S fun r t =>
      r = (Memory.spec 0).clientResult s p ∧ t = (Memory.spec 0).clientState s p :=
  framedTriple_iff_realization.mpr
    ⟨hv, hc, ⟨hfr.ge, fun a _ ha => hmod a fun hP => ha (hPS a hP)⟩, rfl, rfl⟩

/-- `framed_walk` that first settles by `simp` (with the facts `hs`) each conditional whose
condition the fixed result of the preceding call decides, so that dead branches are not walked.
The postconditions are left to the author, and the cost comparison too when `omega` fails. -/
local macro "decided_walk" " [" hs:term,* "]" : tactic => do
  let hs ← hs.getElems.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:term)
  `(tactic| focus
  eapply Cslib.DataStructure.Memory.FramedTriple.mono (hQ := fun _ _ => id)
  on_goal 1 => (repeat' first
    | (guard_target =~ Cslib.DataStructure.Memory.FramedTriple _ _ _ _ _ _
       simp only [↓reduceIte, $hs,*])
    | framed_triple_step)
  on_goal -1 => try omega)

private theorem contractRoundBodyProg_spec {w n ws k B_k : ℕ} (r x0 : Fin n)
    (a : AdjTable n) (c : CostTable ℤ n) (f : ParentTable n) (s₀ : Memory.State)
    (hk : k < n) (hws : WsFits w ws n) (hf : ws + wsSize n ≤ s₀.frontier)
    (hfit_diff : Fits w (4 * B_k + 2))
    (ha : ∀ u col : Fin n,
      s₀.mem (curAdjBase ws n + u.val * n + col.val) = if a[u.val][col.val] then 1 else 0)
    (hc : ∀ u col : Fin n,
      s₀.mem (curCostBase ws n + u.val * n + col.val) = Signed.encode c[u.val][col.val])
    (hfp : ∀ v : Fin n, s₀.mem (frameParentBase ws n k + v.val) = (f[v.val]).val)
    (hB : ∀ u col : Fin n, (c[u.val][col.val]).natAbs ≤ B_k) :
    let ca : ContractArgs := ⟨n, r.val, x0.val, ws, k⟩
    let s' := (Memory.spec 0).clientState s₀ (contractRoundBodyProg ca)
    let inCycle := cycleMask f x0
    let bEntry := bestEntryTable a c inCycle
    let bExit := reducedBestExitTable a c f inCycle
    let a' := contractAdjTable a inCycle bEntry bExit x0 r
    let c' := contractReducedCostTable a c f inCycle bEntry bExit x0
    ContractRoundBodySafe w ca s₀ ∧
      (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (contractRoundBodyProg ca)) ∧
      memoryCost (contractRoundBodyProg ca) s₀ ≤ 36 * (n * n) + 8 * n + 1 ∧
      s'.frontier = s₀.frontier ∧
      (∀ addr, ¬((ws ≤ addr ∧ addr < ws + 4 * (n * n) + 2 * n) ∨
        (frameMaskBase ws n k ≤ addr ∧ addr < frameBase ws n k + (4 * n + 1))) →
        s'.mem addr = s₀.mem addr) ∧
      (∀ u col : Fin n,
        s'.mem (curAdjBase ws n + u.val * n + col.val) = if a'[u.val][col.val] then 1 else 0) ∧
      (∀ u col : Fin n,
        s'.mem (curCostBase ws n + u.val * n + col.val) = Signed.encode c'[u.val][col.val]) ∧
      FrameStored ws n k ⟨f, inCycle, bEntry, bExit, x0⟩ s' := by
  have h1 : Fits w 1 := hws.of_le (by dsimp only [wsSize]; omega)
  have hfr_le := frame_le_frames hk
  have hf_exp : ws + (4 * (n * n) + 4 * n + n * (4 * n + 1)) ≤ s₀.frontier := hf
  have hfit_c : ∀ u col : Fin n, Fits w (Signed.encode c[u.val][col.val]) := fun u col => by
    unfold Signed.encode; split_ifs <;> fits [hB u col]
  have hx0_fit : Fits w x0.val := by dsimp only [WsFits, wsSize] at hws; fits
  let s0 : Memory.State := ⟨Function.update s₀.mem (frameRepAddr ws n k) x0.val, s₀.frontier⟩
  have hs0_fr : s0.frontier = s₀.frontier := rfl
  have hs0_mod : ∀ addr, ¬(addr = frameRepAddr ws n k) → s0.mem addr = s₀.mem addr :=
    fun _ hne => Function.update_of_ne hne _ _
  have hfp0 := vec_mem_congr hs0_mod hfp
  have ha0 := matrix_mem_congr hs0_mod ha
  have hc0 := matrix_mem_congr hs0_mod hc
  obtain ⟨hcm_safe, hcm_vh, hcm_mc, hcm_fr, hcm_mod, hm1⟩ := cycleMaskProg_spec
    (parentBase := frameParentBase ws n k) (maskBase := frameMaskBase ws n k) f x0 s0 h1
    (hws.of_le (by layout_omega)) (hws.of_le (by layout_omega)) (hws.of_le (by layout_omega))
    (by layout_omega) (by layout_omega) (Or.inl (by layout_omega)) hfp0
  set s1 := (Memory.spec 0).clientState s0
    (cycleMaskProg ⟨n, frameParentBase ws n k, frameMaskBase ws n k, x0.val⟩)
  set inCycle := cycleMask f x0
  have ha1 := matrix_mem_congr hcm_mod ha0
  have hc1 := matrix_mem_congr hcm_mod hc0
  have hfp1 := vec_mem_congr hcm_mod hfp0
  obtain ⟨hbe_safe, hbe_vh, hbe_mc, hbe_fr, hbe_mod, hbe2⟩ :=
    bestEntryProg_spec r.pos a c inCycle s1 hk hws (hcm_fr ▸ hf) ha1 hc1 hm1 hfit_c
  set s2 := (Memory.spec 0).clientState s1 (bestEntryProg ⟨n, ws, k⟩)
  set bEntry := bestEntryTable a c inCycle
  have ha2 := matrix_mem_congr hbe_mod ha1
  have hc2 := matrix_mem_congr hbe_mod hc1
  have hm2 := vec_mem_congr hbe_mod hm1
  have hfp2 := vec_mem_congr hbe_mod hfp1
  obtain ⟨hbx_safe, hbx_vh, hbx_mc, hbx_fr, hbx_mod, hbx3⟩ := bestExitProg_spec r.pos a c f
    inCycle s2 hk hws (hbe_fr ▸ hcm_fr ▸ hf) hfit_diff ha2 hc2 hm2 hfp2 hB
  set s3 := (Memory.spec 0).clientState s2 (bestExitProg ⟨n, ws, k⟩)
  set bExit := reducedBestExitTable a c f inCycle
  have ha3 := matrix_mem_congr hbx_mod ha2
  have hc3 := matrix_mem_congr hbx_mod hc2
  have hm3 := vec_mem_congr hbx_mod hm2
  have hfp3 := vec_mem_congr hbx_mod hfp2
  have hbe3 := vec_mem_congr hbx_mod hbe2
  obtain ⟨hct_safe, hct_vh, hct_mc, hct_fr, hct_mod, hct_a, hct_c⟩ :=
    contractTablesProg_spec r x0 a c f inCycle bEntry bExit s3 hk hws
      (hbx_fr ▸ hbe_fr ▸ hcm_fr ▸ hf) hfit_diff ha3 hc3 hm3 hfp3 hbe3 hbx3 hB
  set s4 := (Memory.spec 0).clientState s3 (contractTablesProg ⟨n, r.val, x0.val, ws, k⟩)
  have hs4_fr : s4.frontier = s₀.frontier := hct_fr.trans (hbx_fr.trans (hbe_fr.trans hcm_fr))
  have hs4_frame : FrameStored ws n k ⟨f, inCycle, bEntry, bExit, x0⟩ s4 := by
    refine ⟨?_, vec_mem_congr hct_mod hfp3, vec_mem_congr hct_mod hm3,
      vec_mem_congr hct_mod hbe3, vec_mem_congr hct_mod hbx3⟩
    rw [hct_mod, hbx_mod, hbe_mod, hcm_mod]
    · exact Function.update_self _ _ _
    all_goals layout_omega
  have hcm_ft := framedTriple_of_spec (S := roundFrame ws n k) hcm_vh hcm_mc hcm_fr hcm_mod
  have hbe_ft := framedTriple_of_spec (S := roundFrame ws n k) hbe_vh hbe_mc hbe_fr hbe_mod
  have hbx_ft := framedTriple_of_spec (S := roundFrame ws n k) hbx_vh hbx_mc hbx_fr hbx_mod
  have hct_ft := framedTriple_of_spec (S := roundFrame ws n k) hct_vh hct_mc hct_fr hct_mod
  have hft : Memory.FramedTriple w s₀ (contractRoundBodyProg ⟨n, r.val, x0.val, ws, k⟩)
      (36 * (n * n) + 8 * n + 1) (roundFrame ws n k)
      fun _ t => t.frontier = s₀.frontier ∧ t = s4 := by
    unfold contractRoundBodyProg
    framed_triple
    · layout_omega
    · layout_omega
    · linarith
  obtain ⟨hvh, hmc, hfr, hS, hst⟩ := Memory.FramedTriple.realization_of_frontier_eq hft
  refine ⟨⟨hk, hws, hcm_safe.1, hcm_safe.2, hbe_safe, hbx_safe, hct_safe.1, hct_safe.2⟩, hvh, hmc,
    hfr, fun a ha => not_not.1 fun h => ha (hS a h), ?_⟩
  rw [hst]
  exact ⟨hct_a, hct_c, hs4_frame⟩

private theorem backwardProg_spec {w n ws depth : ℕ} (hpos : 0 < n)
    (frs : List (LevelFrame n)) (q₀ : ParentTable n) (s₀ : Memory.State)
    (hdepth_le : depth ≤ n) (hlen : frs.length = depth)
    (hws : WsFits w ws n) (hf : ws + wsSize n ≤ s₀.frontier)
    (hcur : ∀ v : Fin n, s₀.mem (curParentBase ws n + v.val) = (q₀[v.val]).val)
    (hfrs : ∀ k (hk : k < frs.length), FrameStored ws n k frs[k] s₀) :
    let ba : BackwardArgs := ⟨n, ws, depth⟩
    let s' := (Memory.spec 0).clientState s₀ (backwardProg ba)
    let pFinal := expandFrames frs q₀
    iterationSafe backwardStep BackwardStepSafe w ba depth 0 s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (backwardProg ba)) ∧
      memoryCost (backwardProg ba) s₀ ≤ (7 * n + 4) * depth ∧
      s'.frontier = s₀.frontier ∧
      (∀ addr, ¬(curParentBase ws n ≤ addr ∧ addr < nextParentBase ws n + n) →
        s'.mem addr = s₀.mem addr) ∧
      (∀ v : Fin n, s'.mem (curParentBase ws n + v.val) = (pFinal[v.val]).val) := by
  have hf_pos : 0 < s₀.frontier := by dsimp only [wsSize] at hf; nlinarith only [hf, hpos]
  obtain ⟨hsafe, hft⟩ := Memory.FramedTriple.iterate (w := w) (s := s₀)
    (S := {a | curParentBase ws n ≤ a ∧ a < nextParentBase ws n + n}) (c := 7 * n + 4)
    (body := backwardStep) (safe := BackwardStepSafe) (d := ⟨n, ws, depth⟩) (n := depth) (a₀ := 0)
    (fun j idx s =>
      s.frontier = s₀.frontier ∧ idx = j ∧
        (∀ k (hk : k < frs.length), FrameStored ws n k frs[k] s) ∧
        (∀ v : Fin n,
          s.mem (curParentBase ws n + v.val) =
            ((expandFrames (frs.drop (depth - j)) q₀)[v.val]).val))
    ⟨rfl, rfl, hfrs, fun v => by simpa [← hlen, expandFrames] using hcur v⟩
    (fun j hj idx s ⟨hfr, hidx, hfrs_s, hcur_s⟩ _ => by
      subst idx
      set k := depth - (j + 1)
      have hk_d : k < depth := by omega
      have hk_len : k < frs.length := hlen ▸ hk_d
      have hstored := hfrs_s k hk_len
      set fr := frs[k]
      obtain ⟨hexp_safe, hexp_vh, hexp_mc, hexp_fr, hexp_mod, hexp_val⟩ :=
        expandLevelProg_spec fr.x0 fr.parents (expandFrames (frs.drop (depth - j)) q₀) fr.inCycle
          fr.bEntry fr.bExit s (by omega) hws (hfr ▸ hf) hstored.1 hcur_s hstored.2.1
          hstored.2.2.1 hstored.2.2.2.1 hstored.2.2.2.2
      have hexp_ft := framedTriple_of_spec
        (S := {a | curParentBase ws n ≤ a ∧ a < nextParentBase ws n + n}) hexp_vh hexp_mc hexp_fr
        hexp_mod fun _ => id
      refine ⟨⟨hj, hws.of_le (by layout_omega), hexp_safe⟩, ?_⟩
      unfold backwardStep
      framed_triple
      refine ⟨hexp_fr.trans hfr, rfl, fun m hm => frameStored_congr hexp_mod (hfrs_s m hm)
        (fun a ha1 ha2 => by
          dsimp only [frameBase, curParentBase, nextParentBase] at ha1 ha2 ⊢; omega),
        fun v => ?_⟩
      rw [← List.cons_getElem_drop_succ (h := hk_len), show k + 1 = depth - j by omega]
      exact hexp_val v)
    fun _ _ h _ => h
  obtain ⟨hvh, hmc, hfr_end, hS, -, -, hcur_end⟩ :=
    Memory.FramedTriple.realization_of_frontier_eq hft
  unfold backwardProg
  refine ⟨hsafe, hvh, hmc, hfr_end, fun a ha => not_not.1 fun h => ha (hS a h), fun v => ?_⟩
  simpa using hcur_end v

private theorem forwardStep_contract_math {n k M₀ : ℕ} {r x0 : Fin n}
    {a₀ a_k : AdjTable n} {c₀ cUnred cRed : CostTable ℤ n} {frs : List (LevelFrame n)}
    (hk : k < n) (hpot : RowPotEq a_k cUnred cRed)
    (heq_aux : edmondsTableAux r n a₀ c₀ =
      (edmondsTableAux r (n - k) a_k cUnred).map (expandFrames frs))
    (hfeas_b : (selectParents a_k cRed r).feasible = true)
    (hcyc_case : findCycleTable r (selectParents a_k cRed r).parents = some x0)
    (hbnd_k : ∀ u col : Fin n, -(M₀ : ℤ) ≤ cRed[u.val][col.val] ∧
      cRed[u.val][col.val] ≤ (k + 1 : ℤ) * M₀) :
    let f_k := (selectParents a_k cRed r).parents
    let inCycle := cycleMask f_k x0
    let bEntry := bestEntryTable a_k cRed inCycle
    let bExit := reducedBestExitTable a_k cRed f_k inCycle
    let other := otherCycleCost cUnred f_k inCycle
    let a' := contractAdjTable a_k inCycle bEntry bExit x0 r
    let cUnred' := contractCostTable cUnred inCycle other bEntry bExit x0
    let cRed' := contractReducedCostTable a_k cRed f_k inCycle bEntry bExit x0
    let newFr : LevelFrame n := ⟨f_k, inCycle, bEntry, bExit, x0⟩
    RowPotEq a' cUnred' cRed' ∧
      edmondsTableAux r n a₀ c₀ =
        (edmondsTableAux r (n - (k + 1)) a' cUnred').map (expandFrames (frs ++ [newFr])) ∧
      ∀ u col : Fin n, -(M₀ : ℤ) ≤ cRed'[u.val][col.val] ∧
        cRed'[u.val][col.val] ≤ ((k + 1 : ℕ) + 1 : ℤ) * M₀ := by
  have hsel_eq_unred : selectParents a_k cRed r = selectParents a_k cUnred r :=
    selectParents_of_rowPotEq r hpot
  obtain ⟨hfr_root, hfeas_v⟩ := selectParents_feasible_spec a_k cRed r hfeas_b
  obtain ⟨hx0_in, hnot_r⟩ :=
    not_inCycle_root r (selectParents a_k cRed r).parents hfr_root hcyc_case
  let f_k := (selectParents a_k cRed r).parents
  let inCycle := cycleMask f_k x0
  have hact : ∀ x : Fin n, inCycle[x.val] = true → a_k[x.val][f_k[x.val].val] = true :=
    fun x hx => (hfeas_v x (hnot_r x hx)).1
  have hopt : ∀ x : Fin n, inCycle[x.val] = true →
      ∀ w : Fin n, a_k[x.val][w.val] = true → w ≠ x →
        cRed[x.val][f_k[x.val].val] ≤ cRed[x.val][w.val] :=
    fun x hx => (hfeas_v x (hnot_r x hx)).2.2
  have hbe_eq : bestEntryTable a_k cRed inCycle = bestEntryTable a_k cUnred inCycle :=
    bestEntryTable_of_rowPotEq inCycle hpot
  have hbx_eq : reducedBestExitTable a_k cRed f_k inCycle =
      bestExitTable a_k cUnred inCycle (otherCycleCost cUnred f_k inCycle) :=
    reducedBestExitTable_eq_bestExitTable hpot hact
  have hfuel_eq : n - k = (n - (k + 1)) + 1 := by omega
  refine ⟨rowPotEq_contractReduced hpot hx0_in hact, ?_, fun u col => ?_⟩
  · rw [heq_aux, hfuel_eq]
    dsimp only [f_k, inCycle] at hbe_eq hbx_eq ⊢
    simp only [edmondsTableAux, ← hsel_eq_unred, hfeas_b, ↓reduceIte, hcyc_case, ← hbe_eq,
      ← hbx_eq, Option.map_map]
    congr 1
    funext q
    exact (expandFrames_append_singleton frs ⟨(selectParents a_k cRed r).parents,
      cycleMask (selectParents a_k cRed r).parents x0,
      bestEntryTable a_k cRed (cycleMask (selectParents a_k cRed r).parents x0),
      reducedBestExitTable a_k cRed (selectParents a_k cRed r).parents
        (cycleMask (selectParents a_k cRed r).parents x0), x0⟩ q).symm
  · have hb := contractReducedCostTable_bounds (bEntry := bestEntryTable a_k cRed inCycle)
      (x0 := x0) hbnd_k hopt u col
    exact ⟨hb.1, by push_cast; linarith only [hb.2]⟩

private theorem forwardProg_spec {w n ws M₀ : ℕ} (r : Fin n)
    (a₀ : AdjTable n) (c₀ : CostTable ℤ n) (s₀ : Memory.State)
    (hws : WsFits w ws n) (hf : ws + wsSize n ≤ s₀.frontier)
    (hwb : Fits w (wordBound n M₀))
    (ha₀ : ∀ u col : Fin n,
      s₀.mem (curAdjBase ws n + u.val * n + col.val) = if a₀[u.val][col.val] then 1 else 0)
    (hc₀ : ∀ u col : Fin n,
      s₀.mem (curCostBase ws n + u.val * n + col.val) = Signed.encode c₀[u.val][col.val])
    (hB₀ : ∀ u col : Fin n, (c₀[u.val][col.val]).natAbs ≤ M₀) :
    let ca : CoreArgs := ⟨n, r.val, ws⟩
    let res := (Memory.spec 0).clientResult s₀ (forwardProg ca)
    let s1 := (Memory.spec 0).clientState s₀ (forwardProg ca)
    iterationSafe forwardStep ForwardStepSafe w ca n ⟨0, 0, 0⟩ s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (forwardProg ca)) ∧
      memoryCost (forwardProg ca) s₀ ≤ (43 * (n * n) + 11 * n + 2) * n ∧
      s1.frontier = s₀.frontier ∧
      (∀ addr, ¬(ws ≤ addr ∧ addr < ws + wsSize n) → s1.mem addr = s₀.mem addr) ∧
      ((res.status = 1 ∧ res.depth ≤ n ∧
          ∃ (frs : List (LevelFrame n)) (q₀ : ParentTable n),
            frs.length = res.depth ∧
            edmondsTableAux r n a₀ c₀ = some (expandFrames frs q₀) ∧
            (∀ v : Fin n, s1.mem (curParentBase ws n + v.val) = (q₀[v.val]).val) ∧
            (∀ j (hj : j < frs.length), FrameStored ws n j frs[j] s1)) ∨
        (res.status ≠ 1 ∧ edmondsTableAux r n a₀ c₀ = none)) := by
  have h1 : Fits w 1 := hws.of_le (by dsimp only [wsSize]; omega)
  have hf_pos : 0 < s₀.frontier := by
    have hr_pos := r.pos
    dsimp only [wsSize] at hf
    nlinarith only [hf, hr_pos]
  have hdiff_fit : ∀ k < n, Fits w (4 * ((k + 1) * M₀) + 2) := fun k hk => by
    dsimp only [wordBound] at hwb; fits [Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)]
  obtain ⟨hsafe, hft⟩ := Memory.FramedTriple.iterate (w := w) (s := s₀)
    (S := {a | ws ≤ a ∧ a < ws + wsSize n}) (c := 43 * (n * n) + 11 * n + 2)
    (body := forwardStep) (safe := ForwardStepSafe) (d := ⟨n, r.val, ws⟩) (n := n)
    (a₀ := ⟨0, 0, 0⟩)
    (fun k st s =>
      s.frontier = s₀.frontier ∧ st.k = k ∧
        ((st.status = 0 ∧ st.depth = k ∧
            ∃ (a_k : AdjTable n) (cUnred cRed : CostTable ℤ n) (frs : List (LevelFrame n)),
              frs.length = k ∧
              RowPotEq a_k cUnred cRed ∧
              edmondsTableAux r n a₀ c₀ =
                (edmondsTableAux r (n - k) a_k cUnred).map (expandFrames frs) ∧
              (∀ u col : Fin n,
                s.mem (curAdjBase ws n + u.val * n + col.val) =
                  if a_k[u.val][col.val] then 1 else 0) ∧
              (∀ u col : Fin n,
                s.mem (curCostBase ws n + u.val * n + col.val) =
                  Signed.encode cRed[u.val][col.val]) ∧
              (∀ u col : Fin n,
                -(M₀ : ℤ) ≤ cRed[u.val][col.val] ∧ cRed[u.val][col.val] ≤ (k + 1 : ℤ) * M₀) ∧
              (∀ j (hj : j < frs.length), FrameStored ws n j frs[j] s)) ∨
          (st.status = 1 ∧ st.depth ≤ k ∧
            ∃ (frs : List (LevelFrame n)) (q₀ : ParentTable n),
              frs.length = st.depth ∧
              edmondsTableAux r n a₀ c₀ = some (expandFrames frs q₀) ∧
              (∀ v : Fin n, s.mem (curParentBase ws n + v.val) = (q₀[v.val]).val) ∧
              (∀ j (hj : j < frs.length), FrameStored ws n j frs[j] s)) ∨
          (st.status = 2 ∧ edmondsTableAux r n a₀ c₀ = none)))
    ⟨rfl, rfl, Or.inl ⟨rfl, rfl, a₀, c₀, c₀, [], rfl, ⟨fun _ => 0, fun _ _ _ => by simp⟩,
      by simp [expandFrames], ha₀, hc₀, fun u col => by have := hB₀ u col; omega,
      fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩
    (fun k hk ⟨kIdx, status, depth⟩ t ⟨hfr, hst_k, hbranch⟩ _ => by
      dsimp only at hst_k hbranch
      subst kIdx
      have hf_t : ws + wsSize n ≤ t.frontier := hfr ▸ hf
      have hf_t_pos : 0 < t.frontier := hfr ▸ hf_pos
      unfold forwardStep
      rcases hbranch with
          ⟨hst0, hdep, a_k, cUnred, cRed, frs, hlen, hpot, heq_aux, ha_k, hc_k, hbnd_k, hfrs_k⟩ |
          hrest
      swap
      · have hst : status ≠ 0 := by rcases hrest with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
        refine ⟨⟨hk, hws, fun h => absurd h hst⟩, ?_⟩
        decided_walk [hst]
        exact ⟨hfr, rfl, Or.inr (hrest.imp (fun ⟨h1, hd, h⟩ => ⟨h1, Nat.le_succ_of_le hd, h⟩) id)⟩
      subst status depth
      have hfr_le_k := frame_le_frames hk
      have hfit_diff := hdiff_fit k hk
      have hfuel_eq : n - k = (n - (k + 1)) + 1 := by omega
      have hmul (j : ℕ) (hj : j < frs.length) :
          j * (4 * n + 1) + (4 * n + 1) ≤ k * (4 * n + 1) := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right (4 * n + 1) (hlen ▸ hj : j < k)
      have hB_k : ∀ u col : Fin n, (cRed[u.val][col.val]).natAbs ≤ (k + 1) * M₀ := fun u col => by
        have := hbnd_k u col
        have : (M₀ : ℤ) ≤ (k + 1) * M₀ := le_mul_of_one_le_left (by positivity) (by omega)
        zify; rw [abs_le]; constructor <;> linarith
      obtain ⟨⟨-, hsel_safe⟩, hsel_vh, hsel_mc, hsel_fr, hsel_mod, hsel_res, hsel_par⟩ :=
        selectParentsProg_spec r a_k cRed t hk hws hf_t ha_k hc_k fun u col =>
          hfit_diff.of_le (by have := hB_k u col; unfold Signed.encode; split_ifs <;> omega)
      set sSel := (Memory.spec 0).clientState t (selectParentsProg ⟨n, r.val, ws, k⟩)
      set sel := selectParents a_k cRed r
      have hsel_eq_unred : sel = selectParents a_k cUnred r := selectParents_of_rowPotEq r hpot
      have hf_sSel : ws + wsSize n ≤ sSel.frontier := hsel_fr ▸ hf_t
      have hf_sSel_exp : ws + (4 * (n * n) + 4 * n + n * (4 * n + 1)) ≤ sSel.frontier := hf_sSel
      have hsel_ft := framedTriple_of_spec (S := {a | ws ≤ a ∧ a < ws + wsSize n}) hsel_vh hsel_mc
        hsel_fr hsel_mod
      rw [hsel_res] at hsel_ft
      have ha_sel := matrix_mem_congr hsel_mod ha_k
      have hc_sel := matrix_mem_congr hsel_mod hc_k
      have hfrs_sel (j : ℕ) (hj : j < frs.length) : FrameStored ws n j frs[j] sSel :=
        frameStored_congr hsel_mod (hfrs_k j hj) (fun a h1 h2 => by
          have := hmul j hj
          dsimp only [frameBase, candPredBase, candCostBase, frameParentBase] at h1 h2 ⊢
          omega)
      obtain ⟨hfc_safe, hfc_vh, hfc_mc, hfc_st, hfc_res⟩ :=
        findCycleProg_spec r sel.parents sSel h1 (hws.of_le (by layout_omega))
          (hws.of_le (by layout_omega)) (hsel_fr ▸ hf_t_pos) (by layout_omega) hsel_par
      have hfc_ft := Memory.FramedTriple.of_readOnly hfc_vh hfc_st hfc_res hfc_mc
      cases hfeas_b : sel.feasible
      · refine ⟨⟨hk, hws, fun _ => ⟨hsel_safe, fun h => h (by simp [hsel_res, hfeas_b]) |>.elim⟩⟩,
          ?_⟩
        decided_walk [hfeas_b, Bool.false_eq_true]
        · refine ⟨hsel_fr.trans hfr, rfl, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
          rw [heq_aux, hfuel_eq]
          simp [edmondsTableAux, ← hsel_eq_unred, hfeas_b]
        · nlinarith only [hsel_mc]
      cases hcyc : findCycleTable r sel.parents
      · obtain ⟨hcp_safe, hcp_vh, hcp_mc, hcp_fr, hcp_mod, hcp_val⟩ := copyWordsProg_spec
          ⟨frameParentBase ws n k, curParentBase ws n, n⟩ sSel (by layout_omega) (by layout_omega)
          (Or.inr (by layout_omega)) (hws.of_le (by layout_omega)) (hws.of_le (by layout_omega))
          (hws.of_le (by layout_omega)) fun i hi => by
            dsimp only; rw [hsel_par ⟨i, hi⟩]; dsimp only [WsFits, wsSize] at hws; fits
        have hcp_ft := framedTriple_of_spec (S := {a | ws ≤ a ∧ a < ws + wsSize n}) hcp_vh hcp_mc
          hcp_fr hcp_mod
        refine ⟨⟨hk, hws, fun _ => ⟨hsel_safe, fun _ => ⟨hfc_safe, ?_⟩⟩⟩, ?_⟩
        · rw [hfc_st, hfc_res, hcyc]
          exact ⟨fun _ => hcp_safe, fun h => absurd rfl h⟩
        decided_walk [hfeas_b, hcyc, optFinIdx]
        · refine ⟨hcp_fr.trans (hsel_fr.trans hfr), rfl, Or.inr (Or.inl ⟨rfl, Nat.le_succ k, frs,
            sel.parents, hlen, ?_, fun v => (hcp_val v.val v.isLt).trans (hsel_par v), fun j hj =>
              frameStored_congr hcp_mod (hfrs_sel j hj)⟩)⟩
          rw [heq_aux, hfuel_eq]
          simp [edmondsTableAux, ← hsel_eq_unred, hfeas_b, hcyc]
        · nlinarith only [hsel_mc, hfc_mc, hcp_mc]
      rename_i x0
      have hx0_ne : x0.val ≠ n := x0.isLt.ne
      obtain ⟨hcrb_safe, hcrb_vh, hcrb_mc, hcrb_fr, hcrb_mod, hcrb_a, hcrb_c, hcrb_frm⟩ :=
        contractRoundBodyProg_spec r x0 a_k cRed sel.parents sSel hk hws hf_sSel hfit_diff ha_sel
          hc_sel hsel_par hB_k
      obtain ⟨hpot', heq_aux', hbnd'⟩ :=
        forwardStep_contract_math hk hpot heq_aux hfeas_b hcyc hbnd_k
      have hcrb_ft := framedTriple_of_spec (S := {a | ws ≤ a ∧ a < ws + wsSize n}) hcrb_vh hcrb_mc
        hcrb_fr hcrb_mod
      refine ⟨⟨hk, hws, fun _ => ⟨hsel_safe, fun _ => ⟨hfc_safe, ?_⟩⟩⟩, ?_⟩
      · rw [hfc_st, hfc_res, hcyc]
        exact ⟨fun h => absurd h hx0_ne, fun _ => hcrb_safe⟩
      decided_walk [hfeas_b, hcyc, optFinIdx, hx0_ne]
      · refine ⟨hcrb_fr.trans (hsel_fr.trans hfr), rfl, Or.inl ⟨rfl, rfl, _, _, _, _,
          by simp [hlen], hpot', heq_aux', hcrb_a, hcrb_c, hbnd', fun j hj => ?_⟩⟩
        rw [List.length_append, List.length_singleton] at hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · rw [List.getElem_append_left hlt]
          exact frameStored_congr hcrb_mod (hfrs_sel j hlt) (fun a h1 h2 => by
            have := hmul j hlt
            dsimp only [frameBase, frameMaskBase] at h1 h2 ⊢
            omega)
        · simp only [List.getElem_append_right (le_refl frs.length), Nat.sub_self,
            List.getElem_singleton]
          rw [hlen]
          exact hcrb_frm
      · nlinarith only [hsel_mc, hfc_mc, hcrb_mc])
    fun _ _ h _ => h
  obtain ⟨hvh, hmc, hfr_e, hS, -, hcases⟩ := Memory.FramedTriple.realization_of_frontier_eq hft
  unfold forwardProg
  refine ⟨hsafe, hvh, hmc, hfr_e, fun a ha => not_not.1 fun h => ha (hS a h), ?_⟩
  rcases hcases with ⟨hst0, _, a_n, cUnred, cRed, frs, _, _, heq_aux, _⟩ | hst1 | ⟨hst2, hnone⟩
  · refine Or.inr ⟨ne_of_eq_of_ne hst0 (by decide), ?_⟩
    simpa [Nat.sub_self, edmondsTableAux] using heq_aux
  · exact Or.inl hst1
  · exact Or.inr ⟨ne_of_eq_of_ne hst2 (by decide), hnone⟩

public theorem edmondsCoreProg_spec {w n ws M₀ : ℕ} (r : Fin n)
    (a₀ : AdjTable n) (c₀ : CostTable ℤ n) (s₀ : Memory.State)
    (hws : WsFits w ws n) (hf : ws + wsSize n ≤ s₀.frontier)
    (hwb : Fits w (wordBound n M₀))
    (ha₀ : ∀ u col : Fin n,
      s₀.mem (curAdjBase ws n + u.val * n + col.val) = if a₀[u.val][col.val] then 1 else 0)
    (hc₀ : ∀ u col : Fin n,
      s₀.mem (curCostBase ws n + u.val * n + col.val) = Signed.encode c₀[u.val][col.val])
    (hB₀ : ∀ u col : Fin n, (c₀[u.val][col.val]).natAbs ≤ M₀) :
    let ca : CoreArgs := ⟨n, r.val, ws⟩
    let res := (Memory.spec 0).clientResult s₀ (forwardProg ca)
    let s1 := (Memory.spec 0).clientState s₀ (forwardProg ca)
    let s' := (Memory.spec 0).clientState s₀ (edmondsCoreProg ca)
    let status := (Memory.spec 0).clientResult s₀ (edmondsCoreProg ca)
    (Fits w 1 ∧
      iterationSafe forwardStep ForwardStepSafe w ca n ⟨0, 0, 0⟩ s₀ ∧
      (res.status = 1 →
        iterationSafe backwardStep BackwardStepSafe w ⟨n, ws, res.depth⟩ res.depth 0 s1)) ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (edmondsCoreProg ca)) ∧
      memoryCost (edmondsCoreProg ca) s₀ ≤ 43 * n ^ 3 + 18 * n ^ 2 + 6 * n ∧
      s'.frontier = s₀.frontier ∧
      (∀ addr, ¬(ws ≤ addr ∧ addr < ws + wsSize n) → s'.mem addr = s₀.mem addr) ∧
      match edmondsTableAux r n a₀ c₀ with
      | some p =>
        status = 1 ∧ ∀ v : Fin n, s'.mem (curParentBase ws n + v.val) = (p[v.val]).val
      | none =>
        status = 0 := by
  have h1 : Fits w 1 := hws.of_le (by dsimp only [wsSize]; omega)
  have hfwd := forwardProg_spec r a₀ c₀ s₀ hws hf hwb ha₀ hc₀ hB₀
  have hfwd_ft := framedTriple_of_spec (S := {a | ws ≤ a ∧ a < ws + wsSize n}) hfwd.2.1 hfwd.2.2.1
    hfwd.2.2.2.1 hfwd.2.2.2.2.1 fun _ => id
  rcases hfwd.2.2.2.2.2 with ⟨hst1, hdep_le, frs, q₀, hlen, heq_some, hcur1, hfrs1⟩ |
      ⟨hst_ne, heq_none⟩
  · obtain ⟨hbwd_safe, hbwd_vh, hbwd_mc, hbwd_fr, hbwd_mod, hbwd_cur⟩ :=
      backwardProg_spec r.pos frs q₀ _ hdep_le hlen hws (hfwd.2.2.2.1 ▸ hf) hcur1 hfrs1
    have hbwd_ft := framedTriple_of_spec (S := {a | ws ≤ a ∧ a < ws + wsSize n}) hbwd_vh hbwd_mc
      hbwd_fr hbwd_mod fun a ha => by
        dsimp only [Set.mem_ofPred_eq, curParentBase, nextParentBase, wsSize] at ha ⊢; omega
    have hft : Memory.FramedTriple w s₀ (edmondsCoreProg ⟨n, r.val, ws⟩)
        (43 * n ^ 3 + 18 * n ^ 2 + 6 * n) {a | ws ≤ a ∧ a < ws + wsSize n} fun st t =>
          t.frontier = s₀.frontier ∧ st = 1 ∧
            ∀ v : Fin n, t.mem (curParentBase ws n + v.val) = (expandFrames frs q₀)[v.val] := by
      unfold edmondsCoreProg
      decided_walk [hst1]
      · exact ⟨hbwd_fr.trans hfwd.2.2.2.1, rfl, hbwd_cur⟩
      · nlinarith only [hfwd.2.2.1, Nat.mul_le_mul_left (7 * n + 4) hdep_le]
    obtain ⟨hvh, hmc, hfr, hS, hst, hcur⟩ := Memory.FramedTriple.realization_of_frontier_eq hft
    refine ⟨⟨h1, hfwd.1, fun _ => hbwd_safe⟩, hvh, hmc, hfr,
      fun a ha => not_not.1 fun h => ha (hS a h), ?_⟩
    rw [heq_some]
    exact ⟨hst, hcur⟩
  · have hft : Memory.FramedTriple w s₀ (edmondsCoreProg ⟨n, r.val, ws⟩)
        (43 * n ^ 3 + 18 * n ^ 2 + 6 * n) {a | ws ≤ a ∧ a < ws + wsSize n} fun st t =>
          t.frontier = s₀.frontier ∧ st = 0 := by
      unfold edmondsCoreProg
      decided_walk [hst_ne]
      · exact ⟨hfwd.2.2.2.1, rfl⟩
      · nlinarith only [hfwd.2.2.1]
    obtain ⟨hvh, hmc, hfr, hS, hst⟩ := Memory.FramedTriple.realization_of_frontier_eq hft
    refine ⟨⟨h1, hfwd.1, fun h => absurd h hst_ne⟩, hvh, hmc, hfr,
      fun a ha => not_not.1 fun h => ha (hS a h), ?_⟩
    rw [heq_none]
    exact hst

end Cslib.Algorithms.WordRAM.Arborescence.Internal
