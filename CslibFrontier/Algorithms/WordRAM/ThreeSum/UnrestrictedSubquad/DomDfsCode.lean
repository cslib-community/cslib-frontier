/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Preliminaries
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Primitives
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.CoordSort
public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.Structured

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Data.Nat.Choose.Bounds

/-!
# `[Chan2008]` Dominance DFS Subroutines, Potential, and Preserves Algebra

This module defines the combinatorial dominance-recursion potential `domPot`, the slab-pair
matching and hit predicates (`SlabPairMatches`, `SlabHasHit`), and all structured Word-RAM
subroutines that implement one step of the explicit-stack dominance DFS:

1. **Combinatorial potential:** `domPot rem lvl` bounds recursive work by
   `Nat.choose (rem + lvl + 1) rem ≤ (L + 2)^rem * 2^rem`.
2. **Cross-pair collection:** `domDfsCollectCode` filters red points from `[l, mid)` and blue
   points from `[mid, r)` into `chanTmpPtsBase`.
3. **Base-case sweep:** `domDfsBaseCaseCode` runs `baseCaseBSearchCode` for every collected
   red–blue pair `(a, c)` at the leaf coordinate `c = ds - 1`.
4. **Explicit stack operations and DFS step/loop:** `domDfsPushCode`, `domDfsPopCode`,
   `domDfsCondPushCode`, `domDfsPopSplitCollectCode`, `domDfsRecChildCode`, `domDfsStepCode`,
   and `domDfsLoopCode`.

## Main definitions

* `domPot`: two-parameter recursion potential for the dominance divide-and-conquer tree.
* `SlabPairMatches`, `SlabHasHit`: permutation-match and zero-weight-triangle hit predicates for
  an `(a, c)` pair over slab `[b0, b0 + ds)`.
* `domRedPts`, `domBluePts`: filtered red prefix and blue suffix extracted at a midpoint split.
* `domDfsCollectCode`, `domDfsBaseCaseCode`, `domDfsPushCode`, `domDfsPopCode`,
  `domDfsCondPushCode`, `domDfsPopSplitCollectCode`, `domDfsRecChildCode`, `domDfsStepCode`,
  `domDfsLoopCode`: Word-RAM dominance-DFS subroutines.

## Main results

* `domPot_mono_right`, `domPot_add_one_le_chan`: monotonicity and binomial upper bound on
  `domPot`.
* `slabPairMatches_iff_forall_domCoordKey`: bridges `SlabPairMatches` to coordinate-wise
  dominance inequalities on `domCoordKey`.
* `exec_domDfsCollectCode`, `exec_domDfsBaseCaseCode`, `exec_domDfsPushCode`,
  `exec_domDfsPopCode`: execution, footprint, and register-preservation specs for DFS primitives.
* `preserves_domDfsLoopCode`: compositional register-preservation theorem for the dominance-DFS
  engine.

## Implementation notes

Loop invariants and register-disjointness sets (`FilterLoopInv`, `BaseCaseInnerInv`,
`BaseCaseOuterInv`, `BaseCaseOuterKeep`) are structured with named fields so proof bodies avoid
nested `.2.2.1` projection chains. Register preservation for `domDfsStepCode` and
`domDfsLoopCode` is proved compositionally from the preservation lemmas of its subroutines rather
than unfolding the whole instruction tree.

## References

* [T. M. Chan, *All-Pairs Shortest Paths with Real Weights in O(n³ / log n) Time*][Chan2008]
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

open Cslib.WordRAM
open ChanDomReg

attribute [local wram_arith]
  chanKeyBase chanSortPermBase chanTmpPtsBase chanLevelBase chanStackBase

/-! ## Dominance Recursion Potential -/

/-- Two-parameter combinatorial potential `domPot rem lvl` upper-bounding the number of
recursive dominance-DFS nodes with `rem` coordinates remaining and interval depth `lvl`. -/
@[expose] def domPot : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | rem + 1, lvl + 1 => 1 + domPot (rem + 1) lvl + domPot rem (lvl + 1)

/-- `domPot` is monotone in its second (interval-depth) argument. -/
theorem domPot_mono_right {rem lvl₁ lvl₂ : ℕ} (h : lvl₁ ≤ lvl₂) :
    domPot rem lvl₁ ≤ domPot rem lvl₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    cases rem with
    | zero => simp [domPot]
    | succ r =>
      refine ih.trans ?_
      simp only [domPot]
      omega

private theorem domPot_add_one_le_choose : ∀ rem lvl : ℕ,
    domPot rem lvl + 1 ≤ Nat.choose (rem + lvl + 1) rem
  | 0, lvl => by simp [domPot]
  | rem + 1, 0 => by simp [domPot, Nat.choose_succ_self_right]
  | rem + 1, lvl + 1 => by
    have h1 := domPot_add_one_le_choose (rem + 1) lvl
    have h2 := domPot_add_one_le_choose rem (lvl + 1)
    have hadd : rem + 1 + (lvl + 1) + 1 = (rem + lvl + 2) + 1 := by omega
    have hpas : Nat.choose (rem + 1 + (lvl + 1) + 1) (rem + 1) =
        Nat.choose (rem + lvl + 2) rem + Nat.choose (rem + lvl + 2) (rem + 1) := by
      rw [hadd, Nat.choose_succ_succ]
    have heq1 : rem + 1 + lvl + 1 = rem + lvl + 2 := by omega
    have heq2 : rem + (lvl + 1) + 1 = rem + lvl + 2 := by omega
    rw [heq1] at h1
    rw [heq2] at h2
    simp only [domPot]
    omega

/-- Binomial upper bound `domPot rem lvl + 1 ≤ (L + 2)^rem * 2^rem` when `rem ≤ L + 1` and
`lvl ≤ L`. -/
theorem domPot_add_one_le_chan {rem lvl L : ℕ} (hrem : rem ≤ L + 1) (hlvl : lvl ≤ L) :
    domPot rem lvl + 1 ≤ (L + 2) ^ rem * 2 ^ rem := by
  calc domPot rem lvl + 1
      ≤ Nat.choose (rem + lvl + 1) rem := domPot_add_one_le_choose rem lvl
    _ ≤ (rem + lvl + 1) ^ rem := Nat.choose_le_pow _ _
    _ ≤ (2 * (L + 2)) ^ rem := Nat.pow_le_pow_left (by omega) rem
    _ = (L + 2) ^ rem * 2 ^ rem := by rw [Nat.mul_pow, Nat.mul_comm]

/-! ## Cross-Pair Filter and Collect Subroutines -/

/-- Predicate selecting red (`p < t`) or blue (`t ≤ p`) points during dominance splitting. -/
private abbrev domFilterPred (keepRed : Bool) (t : ℕ) : ℕ → Bool :=
  if keepRed then fun p => decide (p < t) else fun p => !decide (p < t)

/-- Red points extracted from the left half `pts.take (mid - l)`. -/
@[expose] def domRedPts (t l mid : ℕ) (pts : List ℕ) : List ℕ :=
  (pts.take (mid - l)).filter (fun p => decide (p < t))

/-- Blue points extracted from the right half `pts.drop (mid - l)`. -/
@[expose] def domBluePts (t l mid : ℕ) (pts : List ℕ) : List ℕ :=
  (pts.drop (mid - l)).filter (fun p => !decide (p < t))

private def domDfsFilterLoop (keepRed : Bool) (rLim : Fin 44) : Code .standard 44 := ram[
  while zI < rLim do [
    zS3 ← zS17 + zI;
    zS4 ← *zS3;
    if zS4 < zT then [
      ⟪if keepRed then ram[ zS5 ← zS16 + zK; *zS5 ← zS4; zK ← zK + zOne ] else ram[ zS0 ← zS0 ]⟫ ]
    else [
      ⟪if keepRed then ram[ zS0 ← zS0 ] else ram[ zS5 ← zS16 + zK; *zS5 ← zS4; zK ← zK + zOne ]⟫ ];
    zI ← zI + zOne ] ]

/-- Collects red points from `[zL, zMid)` followed by blue points from `[zMid, zR)` at level
`zCoord` into `chanTmpPtsBase`, leaving the red count in `zJ` and total count in `zK`. -/
def domDfsCollectCode : Code .standard 44 := ram[
  zS0 ← zD + zD;
  zS1 ← zT + zT;
  zS16 ← zWork + zS0;
  zS16 ← zS16 + zS1;
  zS16 ← zS16 + zS1;
  zS17 ← zS16 + zS1;
  zS2 ← zCoord * zS1;
  zS17 ← zS17 + zS2;
  zK ← #0;
  zI ← zL;
  ⟪domDfsFilterLoop true zMid⟫;
  zJ ← zK;
  zI ← zMid;
  ⟪domDfsFilterLoop false zR⟫ ]

private theorem preserves_domDfsFilterLoop {keepRed : Bool} {rLim i : Fin 44}
    (hi : i.val < 26 ∨ i = zS16 ∨ i = zS17) (hI : i ≠ zI) (hK : i ≠ zK) :
    (domDfsFilterLoop keepRed rLim).Preserves i := by
  have hneS : i ≠ zS0 ∧ i ≠ zS3 ∧ i ≠ zS4 ∧ i ≠ zS5 := by
    rcases hi with h | rfl | rfl
    · simp only [ne_eq, Fin.ext_iff, zS0, zS3, zS4, zS5]
      omega
    all_goals decide
  obtain ⟨h0, h3, h4, h5⟩ := hneS
  cases keepRed <;>
    simp only [domDfsFilterLoop, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
      reduceCtorEq, not_false_eq_true, ↓reduceIte, Bool.false_eq_true,
      h0.symm, h3.symm, h4.symm, h5.symm, hI.symm, hK.symm, and_self]

/-- `domDfsCollectCode` preserves every outer register `< 26` outside `{zI, zJ, zK}`. -/
private theorem preserves_domDfsCollectCode {i : Fin 44} (hi : i.val < 26)
    (hI : i ≠ zI) (hJ : i ≠ zJ) (hK : i ≠ zK) :
    domDfsCollectCode.Preserves i := by
  have hf1 := preserves_domDfsFilterLoop (keepRed := true) (rLim := zMid) (Or.inl hi) hI hK
  have hf2 := preserves_domDfsFilterLoop (keepRed := false) (rLim := zR) (Or.inl hi) hI hK
  simp only [domDfsCollectCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    hf1, hf2, hI.symm, hJ.symm, hK.symm, not_false_eq_true, and_true]
  simp only [Fin.ext_iff, zS0, zS1, zS2, zS16, zS17]
  omega

private structure FilterLimNe (rLim : Fin 44) : Prop where
  neI : rLim ≠ zI
  neK : rLim ≠ zK
  neS0 : rLim ≠ zS0
  neS3 : rLim ≠ zS3
  neS4 : rLim ≠ zS4
  neS5 : rLim ≠ zS5

private structure FilterLoopInv (t tmpBase lvlBase start lim : ℕ) (keepRed : Bool)
    (rLim : Fin 44) (src pref : List ℕ) (xmem : ℕ → ℕ) (k : ℕ) (s : Data 44) : Prop where
  geStart : start ≤ k
  rT : s.regs zT = t
  rOne : s.regs zOne = 1
  rLimEq : s.regs rLim = lim
  r16 : s.regs zS16 = tmpBase
  r17 : s.regs zS17 = lvlBase
  rK : s.regs zK = (pref ++ (src.take (k - start)).filter (domFilterPred keepRed t)).length
  mod : Modifies (Block.mk tmpBase (2 * t)).footprint xmem s.mem
  hold : Block.HoldsList tmpBase
    (pref ++ (src.take (k - start)).filter (domFilterPred keepRed t)) s.mem

private theorem exec_domDfsFilterLoop {w t tmpBase lvlBase start lim : ℕ}
    {keepRed : Bool} {rLim : Fin 44} {src pref : List ℕ} (x : Data 44)
    (hrLim : rLim = zMid ∨ rLim = zR) (hord : start ≤ lim) (hlim : lim ≤ 2 * t)
    (hsrc_len : src.length = lim - start) (hpref_le : pref.length + src.length ≤ 2 * t)
    (hdisj : tmpBase + 2 * t ≤ lvlBase)
    (hsrc : Block.HoldsList (lvlBase + start) src x.mem)
    (hpref : Block.HoldsList tmpBase pref x.mem)
    (hT : x.regs zT = t) (ho : x.regs zOne = 1) (hI : x.regs zI = start)
    (hLim : x.regs rLim = lim) (hK : x.regs zK = pref.length)
    (h16 : x.regs zS16 = tmpBase) (h17 : x.regs zS17 = lvlBase)
    (hfit : Fits w (lvlBase + 2 * t + 2)) :
    ∃ y, ExecWithin w (domDfsFilterLoop keepRed rLim) x y (12 * (lim - start) + 2) ∧
      Modifies (Block.mk tmpBase (2 * t)).footprint x.mem y.mem ∧
      Block.HoldsList tmpBase (pref ++ src.filter (domFilterPred keepRed t)) y.mem ∧
      y.regs zK = (pref ++ src.filter (domFilterPred keepRed t)).length ∧
      ∀ i : Fin 44, i.val < 26 ∨ i = zS16 ∨ i = zS17 → i ≠ zI → i ≠ zK → y.regs i = x.regs i := by
  let pred := domFilterPred keepRed t
  have hne : FilterLimNe rLim := by
    rcases hrLim with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide, by decide,
      by decide⟩
  let P := FilterLoopInv t tmpBase lvlBase start lim keepRed rLim src pref x.mem
  obtain ⟨y, hy, hyInv, _⟩ :=
    ExecWithin.loop_count (B := .standard) (w := w) (index := zI) (limit := rLim) (N := lim)
      (T := 10) (body := ram[
        zS3 ← zS17 + zI; zS4 ← *zS3;
        if zS4 < zT then [
          ⟪if keepRed then ram[ zS5 ← zS16 + zK; *zS5 ← zS4; zK ← zK + zOne ]
           else ram[ zS0 ← zS0 ]⟫ ]
        else [
          ⟪if keepRed then ram[ zS0 ← zS0 ]
           else ram[ zS5 ← zS16 + zK; *zS5 ← zS4; zK ← zK + zOne ]⟫ ];
        zI ← zI + zOne ]) P (fun _ hs => hs.rLimEq) (by
      intro s hs hlt
      set k := s.regs zI
      have hgeStart := hs.geStart
      set cur := pref ++ (src.take (k - start)).filter pred
      have hcur_len : cur.length < 2 * t := by
        have hlen_f := (List.length_filter_le pred (src.take (k - start))).trans
          (List.length_take_le _ _)
        simp only [cur, List.length_append]
        omega
      have hk_sub : k - start < src.length := by omega
      set elem := src[k - start]'hk_sub
      have hmem_pt : s.mem (lvlBase + s.regs zI) = elem := by
        have haddr : lvlBase + s.regs zI = lvlBase + start + (k - start) := by omega
        have hout : lvlBase + s.regs zI < tmpBase ∨ tmpBase + 2 * t ≤ lvlBase + s.regs zI := by
          omega
        rw [Modifies.block_iff.mp hs.mod _ hout, haddr]
        exact hsrc.get (k - start) hk_sub
      have htake_succ : src.take (k + 1 - start) = src.take (k - start) ++ [elem] := by
        have hsub : k + 1 - start = (k - start) + 1 := by omega
        rw [hsub, List.take_succ_eq_append_getElem hk_sub]
      -- Branch helper 1: append `elem` to the output buffer when `pred elem = true`.
      have hstep_app (hpr : pred elem = true) :
          WP w (ram[ zS5 ← zS16 + zK; *zS5 ← zS4; zK ← zK + zOne ] : Code .standard 44)
              ((s.set zS3 (lvlBase + k)).set zS4 elem)
            fun u t => t ≤ 3 ∧ u.regs zI = k ∧ u.regs zOne = 1 ∧ P (k + 1) (u.set zI (k + 1)) := by
        have hcur_len' :
            (pref ++ (src.take (k - start)).filter (domFilterPred keepRed t)).length < 2 * t :=
          hcur_len
        wram_exec (disch := first | assumption | fits | omega) [hs.r16, hs.rK, hs.rOne]
        have hcur' : pref ++ (src.take (k + 1 - start)).filter (domFilterPred keepRed t) =
            (pref ++ (src.take (k - start)).filter (domFilterPred keepRed t)) ++ [elem] := by
          simp [htake_succ, hpr, pred, List.append_assoc]
        refine ⟨by wram_simp [k], by wram_simp [hs.rOne],
          ⟨by omega, by wram_simp [hs.rT], by wram_simp [hs.rOne],
            by simp only [Data.set_regs, Data.write_regs,
              Function.update_of_ne hne.neI, Function.update_of_ne hne.neK,
              Function.update_of_ne hne.neS5, Function.update_of_ne hne.neS4,
              Function.update_of_ne hne.neS3, hs.rLimEq],
            by wram_simp [hs.r16], by wram_simp [hs.r17],
            by wram_simp [hcur', List.length_append, List.length_singleton], ?_, ?_⟩⟩
        · wram_simp [Data.write_mem]
          exact modifies_update_of_mem hs.mod (by omega) (by omega)
        · wram_simp [Data.write_mem, hcur']
          exact holdsList_append_singleton_update hs.hold
      -- Branch helper 2: no-op when `pred elem = false`.
      have hstep_skip (hpr : pred elem = false) :
          WP w (ram[ zS0 ← zS0 ] : Code .standard 44) ((s.set zS3 (lvlBase + k)).set zS4 elem)
            fun u t => t ≤ 3 ∧ u.regs zI = k ∧ u.regs zOne = 1 ∧ P (k + 1) (u.set zI (k + 1)) := by
        wram_exec
        have hcur' : pref ++ (src.take (k + 1 - start)).filter (domFilterPred keepRed t) =
            pref ++ (src.take (k - start)).filter (domFilterPred keepRed t) := by
          simp [htake_succ, hpr, pred]
        exact ⟨by wram_simp [k], by wram_simp [hs.rOne],
          ⟨by omega, by wram_simp [hs.rT], by wram_simp [hs.rOne],
            by simp only [Data.set_regs,
              Function.update_of_ne hne.neI, Function.update_of_ne hne.neS0,
              Function.update_of_ne hne.neS4, Function.update_of_ne hne.neS3, hs.rLimEq],
            by wram_simp [hs.r16], by wram_simp [hs.r17], by wram_simp [hs.rK, hcur'], hs.mod,
            hcur'.symm ▸ hs.hold⟩⟩
      have htail {c : Code .standard 44} {d : ℕ} (hd : d ≤ 2)
          (h : WP w c ((s.set zS3 (lvlBase + k)).set zS4 elem) fun u t =>
            t ≤ 3 ∧ u.regs zI = k ∧ u.regs zOne = 1 ∧ P (k + 1) (u.set zI (k + 1))) :
          WP w c ((s.set zS3 (lvlBase + k)).set zS4 elem) fun y T =>
            WP w (.op (.bin .add zI zI zOne)) y fun z T₂ =>
              T₂ + (T + d) + 1 + 1 ≤ 10 ∧ P (k + 1) z ∧ z.regs zI = k + 1 :=
        WP.mono h fun u _ ⟨ht, hi, h1, hP⟩ => by
          wram_exec (disch := first | assumption | fits | omega) [hi, h1]
          exact ⟨hP, by wram_simp⟩
      refine WP.exists_execWithin ?_
      wram_exec (disch := first | assumption | fits | omega) [hs.r17, hs.rT, hmem_pt]
      · cases keepRed
        · exact htail (by omega) (hstep_skip (by simp [pred, domFilterPred, hc]))
        · exact htail (by omega) (hstep_app (by simp [pred, domFilterPred, hc]))
      · cases keepRed
        · exact htail (by omega) (hstep_app (by simp [pred, domFilterPred, hc]))
        · exact htail (by omega) (hstep_skip (by simp [pred, domFilterPred, hc])))
      (hI ▸ hord)
      ⟨hI ▸ le_rfl, hT, ho, hLim, h16, h17, by simp [hI, hK], Modifies.refl _ _,
       by simpa [hI] using hpref⟩
  rw [hI] at hy
  have hKy := hyInv.rK
  have hhold := hyInv.hold
  rw [List.take_of_length_le (by omega)] at hKy hhold
  exact ⟨y, hy.mono (by omega), hyInv.mod, hhold, hKy, fun i hi hneI hneK =>
    hy.regs_eq (preserves_domDfsFilterLoop hi hneI hneK)⟩

/-- Executing `domDfsCollectCode` extracts `domRedPts` and `domBluePts` into `chanTmpPtsBase`
within `12 * (r - l) + 22` steps. -/
theorem exec_domDfsCollectCode {w work d t c l mid r : ℕ} {pts : List ℕ} (x : Data 44)
    (hpts_len : pts.length = r - l) (hord : l ≤ mid) (hord2 : mid ≤ r) (hr : r ≤ 2 * t)
    (hc : c < d) (hpts : Block.HoldsList (chanLevelBase work d t + c * (2 * t) + l) pts x.mem)
    (hT : x.regs zT = t) (hwork : x.regs zWork = work) (hD : x.regs zD = d)
    (ho : x.regs zOne = 1) (hC : x.regs zCoord = c) (hL : x.regs zL = l)
    (hMid : x.regs zMid = mid) (hR : x.regs zR = r)
    (hfit : Fits w (chanStackBase work d t + 2 * t + 4)) :
    ∃ y, ExecWithin w domDfsCollectCode x y (12 * (r - l) + 22) ∧
      Modifies (Block.mk (chanTmpPtsBase work d t) (2 * t)).footprint x.mem y.mem ∧
      Block.HoldsList (chanTmpPtsBase work d t)
        (domRedPts t l mid pts ++ domBluePts t l mid pts) y.mem ∧
      y.regs zJ = (domRedPts t l mid pts).length ∧
      y.regs zK = (domRedPts t l mid pts).length + (domBluePts t l mid pts).length ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zI → i ≠ zJ → i ≠ zK → y.regs i = x.regs i := by
  set tmpBase := chanTmpPtsBase work d t
  set lvlBase := chanLevelBase work d t + c * (2 * t)
  set redPts := domRedPts t l mid pts
  set bluePts := domBluePts t l mid pts
  have hc_le : c * (2 * t) ≤ d * (2 * t) := Nat.mul_le_mul_right _ (by omega)
  have hc2 : c * (t + t) = c * (2 * t) := by ring
  have hfit_flat : Fits w (work + 2 * d + 6 * t + d * (2 * t) + 2 * t + 4) := hfit
  have hfit_lvl : Fits w (lvlBase + 2 * t + 2) := by
    dsimp only [lvlBase, chanLevelBase]
    fits
  have hpts_L : Block.HoldsList (lvlBase + l) (pts.take (mid - l)) x.mem := fun q => by
    dsimp only [Block.read]
    have hq : q.val < pts.length := by
      have hlt := q.isLt
      simp only [List.length_take, hpts_len] at hlt
      omega
    simpa only [Fin.getElem_fin, List.getElem_take] using hpts.get q.val hq
  have hpts_R : Block.HoldsList (lvlBase + mid) (pts.drop (mid - l)) x.mem := fun q => by
    dsimp only [Block.read]
    have hq : mid - l + q.val < pts.length := by
      have hlt := q.isLt
      simp only [List.length_drop, hpts_len] at hlt
      omega
    have h1 := hpts.get (mid - l + q.val) hq
    have haddr : chanLevelBase work d t + c * (2 * t) + l + (mid - l + q.val) =
        lvlBase + mid + q.val := by
      dsimp only [lvlBase]
      omega
    rw [haddr] at h1
    simpa only [Fin.getElem_fin, List.getElem_drop] using h1
  have hdisj_tl : tmpBase + 2 * t ≤ lvlBase := by wram_omega
  have hrun : ∃ y, ExecWithin w domDfsCollectCode x y (12 * (r - l) + 22) ∧
      Modifies (Block.mk tmpBase (2 * t)).footprint x.mem y.mem ∧
      Block.HoldsList tmpBase (redPts ++ bluePts) y.mem ∧
      y.regs zJ = redPts.length ∧ y.regs zK = redPts.length + bluePts.length := by
    refine WP.exists_execWithin ?_
    unfold domDfsCollectCode
    wram_exec (disch := first | assumption | fits | omega) [hD, hT, hwork, hC, hL, hc2]
    have htp : work + (d + d) + (t + t) + (t + t) = tmpBase := by wram_omega
    have hlb : work + (d + d) + (t + t) + (t + t) + (t + t) + c * (2 * t) = lvlBase := by
      wram_omega
    -- Phase 1: filter red points from `[l, mid)` into `tmpBase`.
    refine WP.of_spec (exec_domDfsFilterLoop (keepRed := true) (rLim := zMid)
      (src := pts.take (mid - l)) (pref := []) _ (Or.inl rfl) hord (by omega)
      (by
        simp only [List.length_take, hpts_len]
        omega)
      (by
        simp only [List.length_nil, List.length_take, hpts_len]
        omega) hdisj_tl hpts_L
      (fun q => Fin.elim0 q) (by wram_simp [hT]) (by wram_simp [ho]) (by wram_simp)
      (by wram_simp [hMid])
      (by
        wram_simp
        rfl) (by wram_simp [htp]) (by wram_simp [hlb])
      hfit_lvl) ?_
    rintro y₁ ⟨hmod1, hhold1, hy1K, hy1_r⟩
    have hy1K' : y₁.regs zK = redPts.length := by
      simpa only [List.nil_append, domFilterPred, ↓reduceIte, redPts, domRedPts] using hy1K
    have hy1_mid : y₁.regs zMid = mid := by
      rw [hy1_r zMid (by decide) (by decide) (by decide)]
      wram_simp [hMid]
    have hy1_ptsR : Block.HoldsList (lvlBase + mid) (pts.drop (mid - l)) y₁.mem := fun q => by
      dsimp only [Block.read]
      have hout : lvlBase + mid + q.val < tmpBase ∨
          tmpBase + 2 * t ≤ lvlBase + mid + q.val := by omega
      rw [Modifies.block_iff.mp hmod1 _ hout]
      exact hpts_R q
    wram_exec [hy1K', hy1_mid]
    have hred_len : redPts.length ≤ mid - l :=
      (List.length_filter_le _ _).trans (List.length_take_le _ _)
    -- Phase 2: filter blue points from `[mid, r)` immediately after the red points.
    refine WP.of_spec (exec_domDfsFilterLoop (keepRed := false) (rLim := zR)
      (src := pts.drop (mid - l)) (pref := redPts) _ (Or.inr rfl) hord2 hr
      (by
        simp only [List.length_drop, hpts_len]
        omega)
      (by
        simp only [List.length_drop, hpts_len]
        omega) hdisj_tl hy1_ptsR
      (by simpa [redPts, domRedPts, domFilterPred] using hhold1)
      (by wram_simp [hy1_r zT (by decide) (by decide) (by decide), hT])
      (by wram_simp [hy1_r zOne (by decide) (by decide) (by decide), ho])
      (by wram_simp [hy1_mid])
      (by wram_simp [hy1_r zR (by decide) (by decide) (by decide), hR])
      (by wram_simp [hy1K'])
      (by wram_simp [hy1_r zS16 (by decide) (by decide) (by decide), htp])
      (by wram_simp [hy1_r zS17 (by decide) (by decide) (by decide), hlb]) hfit_lvl) ?_
    rintro y₂ ⟨hmod2, hhold2, hy2K, hy2_r⟩
    refine ⟨by omega, fun a ha => (hmod2 a ha).trans (hmod1 a ha),
      by simpa [bluePts, domBluePts, domFilterPred] using hhold2, ?_,
      by simpa [bluePts, domBluePts, domFilterPred, List.length_append] using hy2K⟩
    rw [hy2_r zJ (by decide) (by decide) (by decide)]
    wram_simp
  obtain ⟨y, he, hmod, hhold, hJ, hK⟩ := hrun
  exact ⟨y, he, hmod, hhold, hJ, hK, fun i hi hI hJ' hK' =>
    he.regs_eq (preserves_domDfsCollectCode hi hI hJ' hK')⟩

/-! ## Base-Case Dominance Leaf Sweep -/

private def domDfsBaseCaseInnerCode : Code .standard 44 := ram[
  while zMid < zK do [
    zS2 ← zR;
    zS0 ← zL + zMid;
    zS3 ← *zS0;
    zS3 ← zS3 - zT;
    ⟪baseCaseBSearchCode⟫;
    zMid ← zMid + zOne ] ]

/-- Leaf dominance routine: loops over every collected red–blue pair in `chanTmpPtsBase` and
runs `baseCaseBSearchCode` to test for a zero-weight triangle in slab `[b0, b0 + ds)`. -/
def domDfsBaseCaseCode : Code .standard 44 := ram[
  zS0 ← zD + zD;
  zS1 ← zT + zT;
  zL ← zWork + zS0;
  zL ← zL + zS1;
  zL ← zL + zS1;
  zI ← #0;
  while zI < zJ do [
    zS0 ← zL + zI;
    zR ← *zS0;
    zMid ← zJ;
    ⟪domDfsBaseCaseInnerCode⟫;
    zI ← zI + zOne ] ]

private theorem preserves_domDfsBaseCaseInnerCode {i : Fin 44} (hi : i.val < 26)
    (hAns : i ≠ zAns) (hMid : i ≠ zMid) :
    domDfsBaseCaseInnerCode.Preserves i := by
  have hne (s : Fin 44) (hs : 26 ≤ s.val) : s ≠ i := (ne_of_lt_26_le hi hs).symm
  have hbs := preserves_baseCaseBSearchCode hi hAns
  simp only [domDfsBaseCaseInnerCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    hbs, true_and]
  exact ⟨hne zS2 (by decide), hne zS0 (by decide), hne zS3 (by decide), hne zS3 (by decide),
    hMid.symm⟩

/-- `domDfsBaseCaseCode` preserves every outer register `< 26` outside
`{zAns, zL, zR, zMid, zI}`. -/
private theorem preserves_domDfsBaseCaseCode {i : Fin 44} (hi : i.val < 26)
    (hAns : i ≠ zAns) (hL : i ≠ zL) (hR : i ≠ zR) (hMid : i ≠ zMid) (hI : i ≠ zI) :
    domDfsBaseCaseCode.Preserves i := by
  have hne (s : Fin 44) (hs : 26 ≤ s.val) : s ≠ i := (ne_of_lt_26_le hi hs).symm
  have hinner := preserves_domDfsBaseCaseInnerCode hi hAns hMid
  simp only [domDfsBaseCaseCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    hinner, true_and]
  exact ⟨hne zS0 (by decide), hne zS1 (by decide), hL.symm, hL.symm, hL.symm, hI.symm,
    hne zS0 (by decide), hR.symm, hMid.symm, hI.symm⟩

/-- The permutation `π` matches the pair `(a, c)` on slab `[b0, b0 + ds)`. -/
abbrev SlabPairMatches (I : ZeroTriangleInstance) (b0 ds : ℕ) (π : List ℕ)
    (a c : Fin I.t) : Prop :=
  SlabPermMatches ds (fun k =>
    if hk : b0 + k < I.t then I.wAB a ⟨b0 + k, hk⟩ + I.wBC ⟨b0 + k, hk⟩ c else 0) π

/-- Exists a middle vertex `b ∈ [b0, b0 + ds)` forming a zero-weight triangle with `(a, c)`. -/
abbrev SlabHasHit (I : ZeroTriangleInstance) (b0 ds : ℕ) (a c : Fin I.t) : Prop :=
  ∃ b : Fin I.t, b0 ≤ b.val ∧ b.val < b0 + ds ∧ I.wAB a b + I.wBC b c + I.wAC a c = 0

/-- `SlabPairMatches` holds iff red point `a` precedes blue point `I.t + b` in every dominance
coordinate `r < ds - 1`. -/
theorem slabPairMatches_iff_forall_domCoordKey
    {I : ZeroTriangleInstance} {M b0 ds : ℕ} {π : List ℕ}
    (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t)
    (hAB : ∀ a b : Fin I.t, (I.wAB a b).natAbs ≤ M)
    (hBC : ∀ b c : Fin I.t, (I.wBC b c).natAbs ≤ M)
    (a b : Fin I.t) :
    SlabPairMatches I b0 ds π a b ↔
      ∀ r, r + 1 < ds →
        domCoordKey I M b0 π r a.val ≤ domCoordKey I M b0 π r (I.t + b.val) := by
  obtain ⟨hπ_len, hπ_lt⟩ := perm_range_getD_lt hπ_perm
  let wAB' : ℕ → ℤ := fun k => if hk : b0 + k < I.t then I.wAB a ⟨b0 + k, hk⟩ else 0
  let wBC' : ℕ → ℤ := fun k => if hk : b0 + k < I.t then I.wBC ⟨b0 + k, hk⟩ b else 0
  have hbridge : SlabPairMatches I b0 ds π a b ↔ SlabPermMatches ds (fun k => wAB' k + wBC' k) π :=
    forall₂_congr fun r _ => by
      dsimp only [wAB', wBC']
      split_ifs <;> omega
  rw [hbridge, slabPermMatches_iff_shifted hπ_len (hπ_perm.nodup_iff.mpr List.nodup_range)
    (fun k => by
      dsimp only [wAB']
      split_ifs with hk
      · exact hAB a ⟨b0 + k, hk⟩
      · simp)
    (fun k => by
      dsimp only [wBC']
      split_ifs with hk
      · exact hBC ⟨b0 + k, hk⟩ b
      · simp)]
  refine forall₂_congr fun r hr => ?_
  have hr_lt := hπ_lt r (by omega)
  have hr1_lt := hπ_lt (r + 1) hr
  have hu : b0 + π.getD r 0 < I.t := by omega
  have hw : b0 + π.getD (r + 1) 0 < I.t := by omega
  dsimp only [wAB', wBC']
  rw [dite_eq_left hu, dite_eq_left hw, dite_eq_left hu, dite_eq_left hw]
  exact (domCoordKey_red_le_blue_iff hu hw).symm

private structure BaseCaseInnerInv (I : ZeroTriangleInstance) (b0 ds nR : ℕ)
    (bluePts : List ℕ) (a : Fin I.t) (hblue_lt : ∀ p ∈ bluePts, p < 2 * I.t)
    (s : Data 44) (m : ℕ) (u : Data 44) : Prop where
  geNR : nR ≤ m
  mem : u.mem = s.mem
  regs : ∀ r : Fin 44, r.val < 26 → r ≠ zAns → r ≠ zMid → u.regs r = s.regs r
  ansLe : u.regs zAns ≤ 1
  ansIff : u.regs zAns = 1 ↔ s.regs zAns = 1 ∨
    ∃ jj < m - nR, ∃ hjj : jj < bluePts.length,
      SlabHasHit I b0 ds a
        ⟨bluePts[jj]'hjj - I.t, by
          have := hblue_lt _ (List.getElem_mem hjj)
          omega⟩

private theorem exec_domDfsBaseCaseInnerCode {w bAB bBC bAC M work d b0 ds nR : ℕ}
    {I : ZeroTriangleInstance} {π bluePts : List ℕ} {a : Fin I.t} (s : Data 44)
    (hmat : MatrixMem I bAB bBC bAC M s.mem)
    (hπ_hold : Block.HoldsList work π s.mem) (hπ_perm : π.Perm (List.range ds))
    (hb0_ds : b0 + ds ≤ I.t) (_ : ds ≤ d)
    (hblue : Block.HoldsList (chanTmpPtsBase work d I.t + nR) bluePts s.mem)
    (hlen_le : nR + bluePts.length ≤ 2 * I.t)
    (hblue_ge : ∀ p ∈ bluePts, I.t ≤ p) (hblue_lt : ∀ p ∈ bluePts, p < 2 * I.t)
    (hmatch_a : ∀ b (hb : b < I.t), I.t + b ∈ bluePts → SlabPairMatches I b0 ds π a ⟨b, hb⟩)
    (hT : s.regs zT = I.t) (hAB : s.regs zBaseAB = bAB) (hBC : s.regs zBaseBC = bBC)
    (hAC : s.regs zBaseAC = bAC) (hM : s.regs zM = M) (hwork : s.regs zWork = work)
    (hB0 : s.regs zB0 = b0) (hDs : s.regs zDs = ds) (h0 : s.regs zZero = 0)
    (h1 : s.regs zOne = 1) (h2 : s.regs zTwo = 2) (h3M : s.regs zThreeM = 3 * M)
    (hL : s.regs zL = chanTmpPtsBase work d I.t) (hR : s.regs zR = a.val)
    (hMid : s.regs zMid = nR) (hK : s.regs zK = nR + bluePts.length) (hans : s.regs zAns ≤ 1)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d I.t + I.t * I.t + 2 * I.t + 4))
    (hwork_ge : MatrixBasesBefore I.t bAB bBC bAC work) :
    ∃ y, ExecWithin w domDfsBaseCaseInnerCode s y
        (bluePts.length * (40 * (Nat.log 2 ds + 1) + 69) + 2) ∧
      y.mem = s.mem ∧ y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ s.regs zAns = 1 ∨
        ∃ b : Fin I.t, I.t + b.val ∈ bluePts ∧ SlabHasHit I b0 ds a b) ∧
      ∀ r : Fin 44, r.val < 26 → r ≠ zAns → r ≠ zMid → y.regs r = s.regs r := by
  set tmpBase := chanTmpPtsBase work d I.t
  have hfit_flat : Fits w (work + 2 * d + 6 * I.t + d * (2 * I.t) + I.t * I.t + 2 * I.t + 4) :=
    hfit_addr
  have hmax_work : max (max (max bAB bBC) bAC) work = work := by
    have := hwork_ge.ab
    have := hwork_ge.bc
    have := hwork_ge.ac
    omega
  have hfit_bs : Fits w (max (max (max bAB bBC) bAC) work + I.t * I.t + ds + 2) := by
    rw [hmax_work]
    fits
  let P := BaseCaseInnerInv I b0 ds nR bluePts a hblue_lt s
  obtain ⟨y, hy, hyInv, _⟩ :=
    ExecWithin.loop_count (B := .standard) (w := w) (index := zMid) (limit := zK)
      (N := nR + bluePts.length) (T := 40 * (Nat.log 2 ds + 1) + 67)
      (body := ram[
        zS2 ← zR; zS0 ← zL + zMid; zS3 ← *zS0; zS3 ← zS3 - zT;
        ⟪baseCaseBSearchCode⟫; zMid ← zMid + zOne ])
      P (fun _ hu => (hu.regs zK (by decide) (by decide) (by decide)).trans hK) (by
        intro u hu hlt_m
        set m := u.regs zMid
        have hgeNR := hu.geNR
        set jj := m - nR
        have hjj : jj < bluePts.length := by omega
        have hbge := hblue_ge _ (List.getElem_mem hjj)
        have hblt := hblue_lt _ (List.getElem_mem hjj)
        let b : Fin I.t := ⟨bluePts[jj]'hjj - I.t, by omega⟩
        have hmem_b : u.mem (tmpBase + u.regs zMid) = bluePts[jj]'hjj := by
          have haddr : tmpBase + u.regs zMid = tmpBase + nR + jj := by omega
          rw [hu.mem, haddr]
          exact hblue.get jj hjj
        have hfit_m : Fits w (tmpBase + u.regs zMid) := hfit_flat.of_le (by wram_omega)
        refine WP.exists_execWithin ?_
        wram_exec (disch := first | assumption | fits | omega)
          [(hu.regs zR (by decide) (by decide) (by decide)).trans hR,
           (hu.regs zL (by decide) (by decide) (by decide)).trans hL,
           (hu.regs zT (by decide) (by decide) (by decide)).trans hT, hmem_b, hfit_m]
        let u0 := (((u.set zS2 a.val).set zS0 (tmpBase + u.regs zMid)).set
          zS3 (bluePts[jj]'hjj)).set zS3 (bluePts[jj]'hjj - I.t)
        have hu0_r (r : Fin 44) (hr : r.val < 26) : u0.regs r = u.regs r := by
          update_simp [u0, zS3, zS0, zS2]
        let ur (r : Fin 44) {v} (hs : s.regs r = v) (hr : r.val < 26 := by decide)
            (ha' : r ≠ zAns := by decide) (hm' : r ≠ zMid := by decide) : u0.regs r = v :=
          (hu0_r r hr).trans ((hu.regs r hr ha' hm').trans hs)
        have hb_mem : I.t + b.val ∈ bluePts := by
          have hadd : I.t + b.val = bluePts[jj]'hjj := by
            dsimp only [b]
            omega
          rw [hadd]
          exact List.getElem_mem hjj
        refine WP.of_spec (exec_baseCaseBSearchCode (I := I) (π := π) (a := a) (c := b) u0
          (by
            wram_simp [u0, hu.mem]
            exact hmat)
          (by
            wram_simp [u0, hu.mem]
            exact hπ_hold)
          hπ_perm hb0_ds (hmatch_a b.val b.isLt hb_mem)
          (ur zT hT) (ur zBaseAB hAB) (ur zBaseBC hBC) (ur zBaseAC hAC) (ur zM hM) (ur zThreeM h3M)
          (ur zWork hwork) (ur zB0 hB0) (ur zDs hDs) (ur zZero h0) (ur zOne h1) (ur zTwo h2)
          (by wram_simp [u0, hu.ansLe])
          (by wram_simp [u0]) (by wram_simp [u0, b]) (by fits) hfit_bs) ?_
        rintro v ⟨hvm, hvans, hviff, hvpres⟩
        have hv_r (r : Fin 44) (hr : r.val < 26) (hneA : r ≠ zAns) : v.regs r = u.regs r :=
          (hvpres r hr hneA).trans (hu0_r r hr)
        wram_exec (disch := first | assumption | fits | omega)
          [(hv_r zOne (by decide) (by decide)).trans
            ((hu.regs zOne (by decide) (by decide) (by decide)).trans h1),
           hv_r zMid (by decide) (by decide)]
        have hsub : u.regs zMid + 1 - nR = jj + 1 := Nat.sub_add_comm hu.geNR
        refine ⟨⟨by omega, by wram_simp [u0, hvm, hu.mem], fun r hr hneA hneM => by
            simp only [Data.set_regs, Function.update_of_ne hneM]
            exact (hv_r r hr hneA).trans (hu.regs r hr hneA hneM),
          by wram_simp [hvans], ?_⟩, by wram_simp [m]⟩
        wram_simp [u0, hviff, hu.ansIff, m, hsub]
        refine ⟨fun h => h.elim (fun h' => h'.elim Or.inl fun ⟨j', hj', hj'b, hh⟩ =>
            Or.inr ⟨j', Nat.lt_succ_of_lt hj', hj'b, hh⟩) (fun hh =>
            Or.inr ⟨jj, Nat.lt_succ_self jj, hjj, hh⟩),
          fun h => h.elim (fun h0 => Or.inl (Or.inl h0)) fun ⟨j', hj', hj'b, hh⟩ =>
            (Nat.lt_succ_iff_lt_or_eq.mp hj').elim
              (fun hlt' => Or.inl (Or.inr ⟨j', hlt', hj'b, hh⟩))
              (fun heq => by
                subst heq
                exact Or.inr hh)⟩)
      (hMid ▸ Nat.le_add_right nR bluePts.length)
      ⟨hMid ▸ le_rfl, rfl, fun _ _ _ _ => rfl, hans, by simp [hMid]⟩
  rw [hMid, Nat.add_sub_cancel_left] at hy
  refine ⟨y, hy.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _), hyInv.mem,
    hyInv.ansLe, ?_, hyInv.regs⟩
  rw [hyInv.ansIff, Nat.add_sub_cancel_left]
  refine or_congr_right ⟨fun ⟨jj, _, hjj, hh⟩ => ?_, fun ⟨b, hb_mem, hh⟩ => ?_⟩
  · have hbge := hblue_ge _ (List.getElem_mem hjj)
    have hblt := hblue_lt _ (List.getElem_mem hjj)
    have hadd : I.t + (bluePts[jj]'hjj - I.t) = bluePts[jj]'hjj := by omega
    refine ⟨⟨bluePts[jj]'hjj - I.t, by omega⟩, ?_, hh⟩
    rw [hadd]
    exact List.getElem_mem hjj
  · obtain ⟨jj, hjj, hbj⟩ := List.getElem_of_mem hb_mem
    have hblt := hblue_lt _ (List.getElem_mem hjj)
    have hfin : (⟨bluePts[jj]'hjj - I.t, by omega⟩ : Fin I.t) = b :=
      Fin.ext (by
        simp only
        omega)
    exact ⟨jj, hjj, hjj, hfin.symm ▸ hh⟩

private structure BaseCaseOuterKeep (r : Fin 44) : Prop where
  lt26 : r.val < 26
  neAns : r ≠ zAns
  neL : r ≠ zL
  neR : r ≠ zR
  neMid : r ≠ zMid
  neI : r ≠ zI

private structure BaseCaseOuterInv (I : ZeroTriangleInstance) (work d b0 ds : ℕ)
    (redPts bluePts : List ℕ) (hred_lt : ∀ p ∈ redPts, p < I.t)
    (x : Data 44) (i : ℕ) (s : Data 44) : Prop where
  mem : s.mem = x.mem
  regs : ∀ r, BaseCaseOuterKeep r → s.regs r = x.regs r
  rL : s.regs zL = chanTmpPtsBase work d I.t
  ansLe : s.regs zAns ≤ 1
  ansIff : s.regs zAns = 1 ↔ x.regs zAns = 1 ∨
    ∃ ii < i, ∃ hii : ii < redPts.length, ∃ b : Fin I.t, I.t + b.val ∈ bluePts ∧
      SlabHasHit I b0 ds ⟨redPts[ii]'hii, hred_lt _ (List.getElem_mem hii)⟩ b

/-- Executing `domDfsBaseCaseCode` tests all `|redPts| × |bluePts|` cross pairs in
`O(|redPts| * |bluePts| * log ds)` steps without modifying memory. -/
theorem exec_domDfsBaseCaseCode {w bAB bBC bAC M work d b0 ds : ℕ}
    {I : ZeroTriangleInstance} {π redPts bluePts : List ℕ} (x : Data 44)
    (hmat : MatrixMem I bAB bBC bAC M x.mem)
    (hπ_hold : Block.HoldsList work π x.mem) (hπ_perm : π.Perm (List.range ds))
    (hb0_ds : b0 + ds ≤ I.t) (hds_le : ds ≤ d)
    (hpts : Block.HoldsList (chanTmpPtsBase work d I.t) (redPts ++ bluePts) x.mem)
    (hlen_le : redPts.length + bluePts.length ≤ 2 * I.t)
    (hred_lt : ∀ p ∈ redPts, p < I.t)
    (hblue_ge : ∀ p ∈ bluePts, I.t ≤ p) (hblue_lt : ∀ p ∈ bluePts, p < 2 * I.t)
    (hmatch_all : ∀ a (ha : a < I.t), a ∈ redPts → ∀ b (hb : b < I.t), I.t + b ∈ bluePts →
      SlabPairMatches I b0 ds π ⟨a, ha⟩ ⟨b, hb⟩)
    (hT : x.regs zT = I.t) (hAB : x.regs zBaseAB = bAB) (hBC : x.regs zBaseBC = bBC)
    (hAC : x.regs zBaseAC = bAC) (hM : x.regs zM = M) (hwork : x.regs zWork = work)
    (hD : x.regs zD = d) (hB0 : x.regs zB0 = b0) (hDs : x.regs zDs = ds)
    (h0 : x.regs zZero = 0) (h1 : x.regs zOne = 1) (h2 : x.regs zTwo = 2)
    (h3M : x.regs zThreeM = 3 * M)
    (hJ : x.regs zJ = redPts.length) (hK : x.regs zK = redPts.length + bluePts.length)
    (hans : x.regs zAns ≤ 1)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d I.t + I.t * I.t + 2 * I.t + 4))
    (hwork_ge : MatrixBasesBefore I.t bAB bBC bAC work) :
    ∃ y, ExecWithin w domDfsBaseCaseCode x y
        (redPts.length * bluePts.length * (40 * (Nat.log 2 ds + 1) + 70) +
          12 * redPts.length + 12) ∧
      y.mem = x.mem ∧ y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ x.regs zAns = 1 ∨
        ∃ a : Fin I.t, a.val ∈ redPts ∧ ∃ b : Fin I.t, I.t + b.val ∈ bluePts ∧
          SlabHasHit I b0 ds a b) ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zAns → i ≠ zL → i ≠ zR → i ≠ zMid → i ≠ zI →
        y.regs i = x.regs i := by
  set tmpBase := chanTmpPtsBase work d I.t
  have hfit_flat : Fits w (work + 2 * d + 6 * I.t + d * (2 * I.t) + I.t * I.t + 2 * I.t + 4) :=
    hfit_addr
  have hblue_hold : Block.HoldsList (tmpBase + redPts.length) bluePts x.mem := fun q => by
    have hq_len : redPts.length + q.val < (redPts ++ bluePts).length := by
      have hlt : q.val < bluePts.length := q.isLt
      rw [List.length_append]
      omega
    have hq' := hpts.get (redPts.length + q.val) hq_len
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hq'
    have haddr : tmpBase + redPts.length + q.val = tmpBase + (redPts.length + q.val) := by omega
    rwa [Block.read, haddr]
  let Pouter := BaseCaseOuterInv I work d b0 ds redPts bluePts hred_lt x
  have hkeep {r : Fin 44} (h1 : r.val < 26) (h2 : r ≠ zAns) (h3 : r ≠ zL) (h4 : r ≠ zR)
      (h5 : r ≠ zMid) (h6 : r ≠ zI) : BaseCaseOuterKeep r :=
    ⟨h1, h2, h3, h4, h5, h6⟩
  have hrun : ∃ y, ExecWithin w domDfsBaseCaseCode x y
      (redPts.length * bluePts.length * (40 * (Nat.log 2 ds + 1) + 70) +
        12 * redPts.length + 12) ∧ Pouter redPts.length y := by
    refine WP.exists_execWithin ?_
    unfold domDfsBaseCaseCode
    wram_exec (disch := first | assumption | fits | omega) [hD, hT, hwork]
    refine WP.of_spec (ExecWithin.loop_count (index := zI) (limit := zJ) (N := redPts.length)
      (T := bluePts.length * (40 * (Nat.log 2 ds + 1) + 69) + 6) Pouter
      (fun _ hs => (hs.regs zJ (hkeep (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide))).trans hJ) (by
        intro s hs hlt
        set ii := s.regs zI
        let a : Fin I.t := ⟨redPts[ii]'hlt, hred_lt _ (List.getElem_mem hlt)⟩
        have hmem_a : s.mem (chanTmpPtsBase work d I.t + s.regs zI) = a.val := by
          have hii_app : ii < (redPts ++ bluePts).length := by
            rw [List.length_append]
            omega
          have hq' := hpts.get ii hii_app
          simp only [List.getElem_append_left (show ii < redPts.length from hlt)] at hq'
          rwa [hs.mem]
        have hfit_i : Fits w (chanTmpPtsBase work d I.t + s.regs zI) :=
          hfit_flat.of_le (by wram_omega)
        refine WP.exists_execWithin ?_
        wram_exec (disch := first | assumption | fits | omega)
          [hs.rL, (hs.regs zJ (hkeep (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide))).trans hJ, hmem_a, hfit_i]
        let sr {r : Fin 44} (hr : BaseCaseOuterKeep r) {v} (hx : x.regs r = v) :
            (((s.set zS0 (chanTmpPtsBase work d I.t + s.regs zI)).set zR a.val).set
              zMid redPts.length).regs r = v := by
          update_simp [zS0, hr.lt26, hr.neMid, hr.neR]
          exact (hs.regs r hr).trans hx
        let srK (r : Fin 44) {v} (hx : x.regs r = v) (h1' : r.val < 26 := by decide)
            (h2' : r ≠ zAns := by decide) (h3' : r ≠ zL := by decide)
            (h4' : r ≠ zR := by decide) (h5' : r ≠ zMid := by decide)
            (h6' : r ≠ zI := by decide) :=
          sr ⟨h1', h2', h3', h4', h5', h6'⟩ hx
        refine WP.of_spec (exec_domDfsBaseCaseInnerCode (a := a) _ (hs.mem ▸ hmat)
          (hs.mem ▸ hπ_hold) hπ_perm hb0_ds hds_le (hs.mem ▸ hblue_hold) hlen_le hblue_ge hblue_lt
          (fun b hb hbB => hmatch_all a.val a.isLt (List.getElem_mem hlt) b hb hbB)
          (srK zT hT) (srK zBaseAB hAB) (srK zBaseBC hBC) (srK zBaseAC hAC) (srK zM hM)
          (srK zWork hwork) (srK zB0 hB0) (srK zDs hDs) (srK zZero h0) (srK zOne h1)
          (srK zTwo h2) (srK zThreeM h3M)
          (by wram_simp [hs.rL]) (by wram_simp) (by wram_simp) (srK zK hK)
          (by wram_simp [hs.ansLe]) hfit_val hfit_addr hwork_ge) ?_
        rintro u₂ ⟨hu2m, hu2ans, hu2iff, hu2r⟩
        have hu2I : u₂.regs zI = ii :=
          (hu2r zI (by decide) (by decide) (by decide)).trans (by wram_simp [ii])
        wram_exec (disch := first | assumption | fits | omega)
          [hu2I, (hu2r zOne (by decide) (by decide) (by decide)).trans (srK zOne h1)]
        refine ⟨⟨by wram_simp [hu2m, hs.mem], fun r hr => by
            simp only [Data.set_regs, Function.update_of_ne hr.neI]
            exact (hu2r r hr.lt26 hr.neAns hr.neMid).trans (sr hr rfl),
          by wram_simp [hu2r zL (by decide) (by decide) (by decide), hs.rL],
          by wram_simp [hu2ans], ?_⟩, by wram_simp [hu2I, ii]⟩
        wram_simp [hu2iff, hs.ansIff]
        refine ⟨fun h => h.elim (fun h' => h'.elim Or.inl fun ⟨i', hi', hi'r, b, hbB, hh⟩ =>
            Or.inr ⟨i', by omega, hi'r, b, hbB, hh⟩) (fun ⟨b, hbB, hh⟩ =>
            Or.inr ⟨ii, by omega, hlt, b, hbB, hh⟩),
          fun h => h.elim (fun h0 => Or.inl (Or.inl h0)) fun ⟨i', hi', hi'r, b, hbB, hh⟩ =>
            (Nat.lt_succ_iff_lt_or_eq.mp hi').elim
              (fun hlt' => Or.inl (Or.inr ⟨i', hlt', hi'r, b, hbB, hh⟩))
              (fun heq => by
                subst heq
                exact Or.inr ⟨b, hbB, hh⟩)⟩)
      (by
        wram_simp
        exact Nat.zero_le _)
      ⟨rfl, fun r hr => by update_simp [zS1, zS0, hr.lt26, hr.neL, hr.neI],
        by
          wram_simp [tmpBase, chanTmpPtsBase]
          omega,
        by wram_simp [hans],
        by
          wram_simp
          simp⟩) ?_
    rintro y ⟨hPy, _⟩
    refine ⟨?_, hPy⟩
    wram_simp
    nlinarith
  obtain ⟨y, he, hyInv⟩ := hrun
  refine ⟨y, he, hyInv.mem, hyInv.ansLe, ?_, fun i hi hA hL' hR' hM' hI' =>
    hyInv.regs i ⟨hi, hA, hL', hR', hM', hI'⟩⟩
  rw [hyInv.ansIff]
  refine or_congr_right ⟨fun ⟨ii, _, hii, b, hbB, hh⟩ =>
      ⟨⟨redPts[ii]'hii, hred_lt _ (List.getElem_mem hii)⟩, List.getElem_mem hii, b, hbB, hh⟩,
    fun ⟨a, ha_mem, b, hbB, hh⟩ => ?_⟩
  obtain ⟨ii, hii, hai⟩ := List.getElem_of_mem ha_mem
  have hfin : (⟨redPts[ii]'hii, hred_lt _ (List.getElem_mem hii)⟩ : Fin I.t) = a := Fin.ext hai
  exact ⟨ii, hii, hii, b, hbB, hfin.symm ▸ hh⟩

/-! ## Explicit Dominance-DFS Stack Operations and Composite Loop Code -/

/-- Pushes a triple `(rc, rl, rr)` onto the dominance-DFS stack at `chanStackBase + 3 * zSp`
and increments `zSp`. -/
def domDfsPushCode (rc rl rr : Fin 44) : Code .standard 44 := ram[
  zS0 ← zD + zD;
  zS1 ← zT + zT;
  zS2 ← zWork + zS0;
  zS2 ← zS2 + zS1;
  zS2 ← zS2 + zS1;
  zS2 ← zS2 + zS1;
  zS3 ← zD * zS1;
  zS2 ← zS2 + zS3;
  zS3 ← zSp + zSp;
  zS3 ← zS3 + zSp;
  zS2 ← zS2 + zS3;
  *zS2 ← rc;
  zS2 ← zS2 + zOne;
  *zS2 ← rl;
  zS2 ← zS2 + zOne;
  *zS2 ← rr;
  zSp ← zSp + zOne ]

/-- Pops the top triple `(zCoord, zL, zR)` from the dominance-DFS stack and sets
`zMid ← (zL + zR) / 2`. -/
def domDfsPopCode : Code .standard 44 := ram[
  zSp ← zSp - zOne;
  zS0 ← zD + zD;
  zS1 ← zT + zT;
  zS2 ← zWork + zS0;
  zS2 ← zS2 + zS1;
  zS2 ← zS2 + zS1;
  zS2 ← zS2 + zS1;
  zS3 ← zD * zS1;
  zS2 ← zS2 + zS3;
  zS3 ← zSp + zSp;
  zS3 ← zS3 + zSp;
  zS2 ← zS2 + zS3;
  zCoord ← *zS2;
  zS2 ← zS2 + zOne;
  zL ← *zS2;
  zS2 ← zS2 + zOne;
  zR ← *zS2;
  zMid ← zL + zR;
  zMid ← zMid / zTwo ]

/-- Pushes `(zCoord, rl, rr)` onto the dominance-DFS stack iff `rl + 1 < rr`. -/
@[expose] def domDfsCondPushCode (rl rr : Fin 44) : Code .standard 44 := ram[
  zS4 ← rl + zOne; if zS4 < rr then [ ⟪domDfsPushCode zCoord rl rr⟫ ] else [ zS0 ← zS0 ] ]

/-- Pops the top frame, conditionally pushes its left and right sub-intervals, and collects its
cross pairs into `chanTmpPtsBase`. -/
@[expose] def domDfsPopSplitCollectCode : Code .standard 44 := ram[
  ⟪domDfsPopCode⟫;
  ⟪domDfsCondPushCode zL zMid⟫;
  ⟪domDfsCondPushCode zMid zR⟫;
  ⟪domDfsCollectCode⟫ ]

/-- Sorts collected cross pairs by the next coordinate key and pushes the child frame. -/
@[expose] def domDfsRecChildCode : Code .standard 44 := ram[
  ⟪buildCoordKeysAndSortCode⟫;
  ⟪domDfsPushCode zCoord zZero zK⟫ ]

/-- Executes one iteration of the explicit-stack dominance DFS. -/
@[expose] def domDfsStepCode : Code .standard 44 := ram[
  ⟪domDfsPopSplitCollectCode⟫;
  if zZero < zJ then [
    if zJ < zK then [
      zCoord ← zCoord + zOne;
      if zCoord < zMCoord then [ ⟪domDfsRecChildCode⟫ ]
      else [ ⟪domDfsBaseCaseCode⟫ ] ]
    else [ zS0 ← zS0 ] ]
  else [ zS0 ← zS0 ] ]

/-- Runs `domDfsStepCode` until the dominance-DFS stack is empty (`zSp = 0`). -/
@[expose] def domDfsLoopCode : Code .standard 44 := ram[
  while zZero < zSp do [ ⟪domDfsStepCode⟫ ] ]

/-- `domDfsPushCode` preserves every outer register `< 26` other than `zSp`. -/
private theorem preserves_domDfsPushCode {rc rl rr i : Fin 44} (hi : i.val < 26) (hSp : i ≠ zSp) :
    (domDfsPushCode rc rl rr).Preserves i := by
  simp only [domDfsPushCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    reduceCtorEq, not_false_eq_true, hSp.symm, true_and, and_true]
  simp only [Fin.ext_iff, zS0, zS1, zS2, zS3]
  omega

/-- `domDfsPopCode` preserves every outer register `< 26` outside `{zSp, zCoord, zL, zR, zMid}`. -/
private theorem preserves_domDfsPopCode {i : Fin 44} (hi : i.val < 26)
    (hSp : i ≠ zSp) (hC : i ≠ zCoord) (hL : i ≠ zL) (hR : i ≠ zR) (hMid : i ≠ zMid) :
    domDfsPopCode.Preserves i := by
  simp only [domDfsPopCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    hSp.symm, hC.symm, hL.symm, hR.symm, hMid.symm, not_false_eq_true, true_and, and_true]
  simp only [Fin.ext_iff, zS0, zS1, zS2, zS3]
  omega

/-- `domDfsCondPushCode` preserves every outer register `< 26` other than `zSp`. -/
private theorem preserves_domDfsCondPushCode {rl rr i : Fin 44} (hi : i.val < 26) (hSp : i ≠ zSp) :
    (domDfsCondPushCode rl rr).Preserves i := by
  have hpush := preserves_domDfsPushCode (rc := zCoord) (rl := rl) (rr := rr) hi hSp
  simp only [domDfsCondPushCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    hpush, true_and, Fin.ext_iff, zS0, zS4]
  omega

/-- `domDfsPopSplitCollectCode` preserves every context register `< 18`. -/
theorem preserves_domDfsPopSplitCollectCode {i : Fin 44} (hi : i.val < 18) :
    domDfsPopSplitCollectCode.Preserves i := by
  have hi26 : i.val < 26 := by omega
  have hne (r : Fin 44) (hr : 18 ≤ r.val := by decide) : i ≠ r := fun e => by
    subst e
    omega
  exact ⟨preserves_domDfsPopCode hi26 (hne zSp) (hne zCoord) (hne zL) (hne zR) (hne zMid),
    preserves_domDfsCondPushCode hi26 (hne zSp),
    preserves_domDfsCondPushCode hi26 (hne zSp),
    preserves_domDfsCollectCode hi26 (hne zI) (hne zJ) (hne zK)⟩

/-- `domDfsRecChildCode` preserves every outer register `< 26` other than `zSp`. -/
private theorem preserves_domDfsRecChildCode {i : Fin 44} (hi : i.val < 26) (hSp : i ≠ zSp) :
    domDfsRecChildCode.Preserves i :=
  ⟨preserves_buildCoordKeysAndSortCode hi, preserves_domDfsPushCode hi hSp⟩

/-- `domDfsStepCode` preserves every context register `< 18` other than `zAns`. -/
private theorem preserves_domDfsStepCode {i : Fin 44} (hi : i.val < 18) (hAns : i ≠ zAns) :
    domDfsStepCode.Preserves i := by
  have hi26 : i.val < 26 := by omega
  have hne (r : Fin 44) (hr : 18 ≤ r.val := by decide) : i ≠ r := fun e => by
    subst e
    omega
  have hpsc := preserves_domDfsPopSplitCollectCode hi
  have hrec := preserves_domDfsRecChildCode hi26 (hne zSp)
  have hbase := preserves_domDfsBaseCaseCode hi26 hAns (hne zL) (hne zR) (hne zMid) (hne zI)
  have hneS0 : zS0 ≠ i := (hne zS0).symm
  have hneC : zCoord ≠ i := (hne zCoord).symm
  simp only [domDfsStepCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    hpsc, hrec, hbase, hneS0, hneC, not_false_eq_true, and_self]

/-- `domDfsLoopCode` preserves every context register `< 18` other than `zAns`. -/
theorem preserves_domDfsLoopCode {i : Fin 44} (hi : i.val < 18) (hAns : i ≠ zAns) :
    domDfsLoopCode.Preserves i :=
  preserves_domDfsStepCode hi hAns

/-- `domDfsPushCode` never reads word width. -/
theorem not_readsWidth_domDfsPushCode (rc rl rr : Fin 44) :
    ¬(domDfsPushCode rc rl rr).ReadsWidth := by
  simp [domDfsPushCode, Code.ReadsWidth, Op.bin, Op.ReadsWidth]

/-- `domDfsPushCode` is randomness-free. -/
theorem isRandFree_domDfsPushCode (rc rl rr : Fin 44) :
    (domDfsPushCode rc rl rr).IsRandFree := by
  simp [domDfsPushCode, Code.IsRandFree]

/-- `domDfsLoopCode` never reads word width. -/
theorem not_readsWidth_domDfsLoopCode : ¬domDfsLoopCode.ReadsWidth := by
  have hpop : ¬domDfsPopCode.ReadsWidth := by decide
  have hcol : ¬domDfsCollectCode.ReadsWidth := by decide
  have hbase : ¬domDfsBaseCaseCode.ReadsWidth := by
    simp only [domDfsBaseCaseCode, domDfsBaseCaseInnerCode, Code.ReadsWidth,
      not_readsWidth_baseCaseBSearchCode, false_or]
    decide
  simp only [domDfsLoopCode, domDfsStepCode, domDfsPopSplitCollectCode, domDfsCondPushCode,
    domDfsRecChildCode, Code.ReadsWidth, hpop, hcol, hbase, not_readsWidth_domDfsPushCode,
    not_readsWidth_buildCoordKeysAndSortCode, false_or, or_false]
  decide

/-- `domDfsLoopCode` is randomness-free. -/
theorem isRandFree_domDfsLoopCode : domDfsLoopCode.IsRandFree := by
  have hpop : domDfsPopCode.IsRandFree := by decide
  have hcol : domDfsCollectCode.IsRandFree := by decide
  have hbase : domDfsBaseCaseCode.IsRandFree := by
    simp only [domDfsBaseCaseCode, domDfsBaseCaseInnerCode, Code.IsRandFree,
      isRandFree_baseCaseBSearchCode, and_true]
  simp only [domDfsLoopCode, domDfsStepCode, domDfsPopSplitCollectCode, domDfsCondPushCode,
    domDfsRecChildCode, Code.IsRandFree, hpop, hcol, hbase, isRandFree_domDfsPushCode,
    isRandFree_buildCoordKeysAndSortCode, and_true]

/-- Executing `domDfsPushCode` writes `(c, l, r)` to stack slot `sp` and increments `zSp` in
`17` steps. -/
theorem exec_domDfsPushCode {w work d t sp c l r : ℕ} {rc rl rr : Fin 44} (x : Data 44)
    (hrc : rc.val < 26) (hrl : rl.val < 26) (hrr : rr.val < 26)
    (hT : x.regs zT = t) (hwork : x.regs zWork = work) (hD : x.regs zD = d)
    (ho : x.regs zOne = 1) (hSp : x.regs zSp = sp)
    (hvc : x.regs rc = c) (hvl : x.regs rl = l) (hvr : x.regs rr = r)
    (hfit : Fits w (chanStackBase work d t + 3 * sp + 4)) :
    ∃ y, ExecWithin w (domDfsPushCode rc rl rr) x y 17 ∧
      Modifies (Block.mk (chanStackBase work d t + 3 * sp) 3).footprint x.mem y.mem ∧
      y.mem (chanStackBase work d t + 3 * sp) = c ∧
      y.mem (chanStackBase work d t + 3 * sp + 1) = l ∧
      y.mem (chanStackBase work d t + 3 * sp + 2) = r ∧
      y.regs zSp = sp + 1 ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zSp → y.regs i = x.regs i := by
  set sb := chanStackBase work d t
  have hfit_flat : Fits w (work + 2 * d + 6 * t + d * (2 * t) + 3 * sp + 4) := hfit
  have hd2t : d * (t + t) = d * (2 * t) := by ring
  let addrCode : Code .standard 44 := ram[
    zS0 ← zD + zD; zS1 ← zT + zT; zS2 ← zWork + zS0;
    zS2 ← zS2 + zS1; zS2 ← zS2 + zS1; zS2 ← zS2 + zS1;
    zS3 ← zD * zS1; zS2 ← zS2 + zS3; zS3 ← zSp + zSp;
    zS3 ← zS3 + zSp; zS2 ← zS2 + zS3 ]
  -- Phase 1: compute the stack-slot base address `sb + 3 * sp` in `zS2`.
  have haddr : ∃ u, ExecWithin w addrCode x u 11 ∧ u.mem = x.mem ∧
      u.regs zS2 = sb + 3 * sp ∧ ∀ i : Fin 44, i.val < 26 → u.regs i = x.regs i := by
    have h1 : ∃ u, ExecWithin w addrCode x u 11 ∧ u.mem = x.mem ∧ u.regs zS2 = sb + 3 * sp := by
      wram_exec (disch := first | assumption | fits | omega) [addrCode, hD, hT, hwork, hSp, hd2t]
      refine ⟨rfl, ?_⟩
      wram_simp [sb, chanStackBase]
      omega
    obtain ⟨u, he, hm, hs2⟩ := h1
    refine ⟨u, he, hm, hs2, fun i hi => he.regs_eq ?_⟩
    simp only [addrCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
      Fin.ext_iff, zS0, zS1, zS2, zS3]
    omega
  obtain ⟨u, hu_ex, hu_m, hu_s2, hu_r⟩ := haddr
  have hu_rc : u.regs rc = c := (hu_r rc hrc).trans hvc
  have hu_rl : u.regs rl = l := (hu_r rl hrl).trans hvl
  have hu_rr : u.regs rr = r := (hu_r rr hrr).trans hvr
  have hu_o : u.regs zOne = 1 := (hu_r zOne (by decide)).trans ho
  have hu_sp : u.regs zSp = sp := (hu_r zSp (by decide)).trans hSp
  have hne_s2 {q : Fin 44} (hq : q.val < 26) : q ≠ zS2 := ne_of_lt_26_le hq (by decide)
  -- Phase 2: write the three frame words `(c, l, r)` and increment `zSp`.
  let u1 := u.write (sb + 3 * sp) c
  let u2 := u1.set zS2 (sb + 3 * sp + 1)
  let u3 := u2.write (sb + 3 * sp + 1) l
  let u4 := u3.set zS2 (sb + 3 * sp + 2)
  let u5 := u4.write (sb + 3 * sp + 2) r
  let y := u5.set zSp (sp + 1)
  have hs1 : Exec (B := .standard) w (.op (.store zS2 rc)) u u1 1 :=
    Exec.op (by simp only [Op.eval, hu_s2, hu_rc, u1])
  have hs2 : Exec (B := .standard) w (.op (.bin .add zS2 zS2 zOne)) u1 u2 1 := by
    simpa only [u1, u2, Data.write_regs, hu_s2, hu_o, BinOp.eval] using
      Exec.bin (w := w) (x := u1) (f := .add) (d := zS2) (i := zS2) (j := zOne)
        (by simpa only [u1, Data.write_regs, hu_s2, hu_o, BinOp.eval] using hfit.of_le (by omega))
  have hs3 : Exec (B := .standard) w (.op (.store zS2 rl)) u2 u3 1 :=
    Exec.op (by simp only [Op.eval, u2, u3, u1, Data.set_regs, Data.write_regs,
      Function.update_self, Function.update_of_ne (hne_s2 hrl), hu_rl])
  have hs4 : Exec (B := .standard) w (.op (.bin .add zS2 zS2 zOne)) u3 u4 1 := by
    simpa only [u4, u3, u2, u1, Data.write_regs, Data.set_regs, Function.update_self,
        Function.update_of_ne (hne_s2 (by decide : zOne.val < 26)), hu_o, BinOp.eval] using
      Exec.bin (w := w) (x := u3) (f := .add) (d := zS2) (i := zS2) (j := zOne)
        (by simpa only [u3, u2, u1, Data.write_regs, Data.set_regs, Function.update_self,
              Function.update_of_ne (hne_s2 (by decide : zOne.val < 26)), hu_o, BinOp.eval] using
            hfit.of_le (by omega))
  have hs5 : Exec (B := .standard) w (.op (.store zS2 rr)) u4 u5 1 :=
    Exec.op (by simp only [Op.eval, u5, u4, u3, u2, u1, Data.set_regs, Data.write_regs,
      Function.update_self, Function.update_of_ne (hne_s2 hrr), hu_rr])
  have hs6 : Exec (B := .standard) w (.op (.bin .add zSp zSp zOne)) u5 y 1 := by
    simpa only [y, u5, u4, u3, u2, u1, Data.write_regs, Data.set_regs,
        Function.update_of_ne (hne_s2 (by decide : zSp.val < 26)),
        Function.update_of_ne (hne_s2 (by decide : zOne.val < 26)), hu_sp, hu_o, BinOp.eval] using
      Exec.bin (w := w) (x := u5) (f := .add) (d := zSp) (i := zSp) (j := zOne)
        (by simpa only [u5, u4, u3, u2, u1, Data.write_regs, Data.set_regs,
              Function.update_of_ne (hne_s2 (by decide : zSp.val < 26)),
              Function.update_of_ne (hne_s2 (by decide : zOne.val < 26)),
              hu_sp, hu_o, BinOp.eval] using hfit.of_le (by omega))
  have hfull : ExecWithin w (domDfsPushCode rc rl rr) x y 17 :=
    (execWithin_append hu_ex (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hs6))))).within).mono
      (by omega)
  refine ⟨y, hfull, ?_, ?_, ?_, ?_, by simp [y], fun i hi hneSp => ?_⟩
  · rw [Modifies.block_iff]
    intro a ha
    dsimp only at ha
    update_simp [y, u5, u4, u3, u2, u1]
    rw [hu_m]
  · update_simp [y, u5, u4, u3, u2, u1]
  · update_simp [y, u5, u4, u3, u2, u1]
  · update_simp [y, u5, u4, u3, u2, u1]
  · exact hfull.regs_eq (preserves_domDfsPushCode hi hneSp)

/-- Executing `domDfsPopCode` pops `(c, l, r)` from stack slot `sp - 1` and sets
`zMid = (l + r) / 2` in `19` steps without modifying memory. -/
theorem exec_domDfsPopCode {w work d t sp c l r : ℕ} (x : Data 44)
    (hsp_pos : 0 < sp)
    (hT : x.regs zT = t) (hwork : x.regs zWork = work) (hD : x.regs zD = d)
    (ho : x.regs zOne = 1) (htwo : x.regs zTwo = 2) (hSp : x.regs zSp = sp)
    (hm0 : x.mem (chanStackBase work d t + 3 * (sp - 1)) = c)
    (hm1 : x.mem (chanStackBase work d t + 3 * (sp - 1) + 1) = l)
    (hm2 : x.mem (chanStackBase work d t + 3 * (sp - 1) + 2) = r)
    (hfit : Fits w (chanStackBase work d t + 3 * sp + 4))
    (hfit_lr : Fits w (l + r)) :
    ∃ y, ExecWithin w domDfsPopCode x y 19 ∧ y.mem = x.mem ∧
      y.regs zSp = sp - 1 ∧ y.regs zCoord = c ∧ y.regs zL = l ∧ y.regs zR = r ∧
      y.regs zMid = (l + r) / 2 ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zSp → i ≠ zCoord → i ≠ zL → i ≠ zR → i ≠ zMid →
        y.regs i = x.regs i := by
  set sb := chanStackBase work d t
  have hfit_flat : Fits w (work + 2 * d + 6 * t + d * (2 * t) + 3 * sp + 4) := hfit
  have hd2t : d * (t + t) = d * (2 * t) := by ring
  have hsb_eq : work + (d + d) + (t + t) + (t + t) + (t + t) + d * (t + t) = sb := by
    rw [hd2t]
    wram_omega
  have h3sp : (sp - 1) + (sp - 1) + (sp - 1) = 3 * (sp - 1) := by omega
  have ha2 : sb + 3 * (sp - 1) + 1 + 1 = sb + 3 * (sp - 1) + 2 := by omega
  have hrun : ∃ y, ExecWithin w domDfsPopCode x y 19 ∧ y.mem = x.mem ∧
      y.regs zSp = sp - 1 ∧ y.regs zCoord = c ∧ y.regs zL = l ∧ y.regs zR = r ∧
      y.regs zMid = (l + r) / 2 := by
    wram_exec (disch := first | assumption |
        ((try dsimp only [sb, chanStackBase]); fits) | omega)
      [domDfsPopCode, hD, hT, hwork, ho, htwo, hSp, hsb_eq, h3sp, ha2, hm0, hm1, hm2]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨y, he, hm, hsp, hc, hl, hr, hmid⟩ := hrun
  exact ⟨y, he, hm, hsp, hc, hl, hr, hmid, fun i hi h1 h2 h3 h4 h5 =>
    he.regs_eq (preserves_domDfsPopCode hi h1 h2 h3 h4 h5)⟩

end Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad
