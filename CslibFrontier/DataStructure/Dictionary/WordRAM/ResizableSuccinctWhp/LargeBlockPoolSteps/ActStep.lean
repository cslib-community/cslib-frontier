/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolSteps.Frame
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Logic.Function.UpdateKernel
import CslibFrontier.Tactic.UpdateSimp

/-!
# Active-Job Step Preservation for `BlockPoolState`

All definitions and theorems in this module are **original**. They prove `CoreValid` and live
logical-coordinate lookup preservation across `BlockPoolState.actStepOne`, covering both
promotion steps (mid-promotion cursor advance and final slab commit) and demotion steps
(mid-demotion cursor retreat and final block release back onto `unresStack`).

## Main results

* `BlockPoolState.CoreValid.actStepOne_spec`: advancing an active promotion or demotion job
  (assuming `actCode b = K → q b < maxSlabs`) satisfies `StepPreserves`, preserving `CoreValid`,
  `nSide`, `bktCount`, swap bounds `< nSide`, and every live lookup across `applySwaps osw.toList`.

## Implementation notes

The proof splits along the active job mode of bucket `b`:

* Promotion (`1 ≤ actCode b ≤ K`) first aligns the current ring item with slot `cur` of `actBlk b`
  via `swapTailCoords`, then either increments `actCode b` (`promoteMidState`) or commits
  `actBlk b` as a pure slab and frees its tail-block ID (`promoteCommitState`).
* Demotion (`K < actCode b ≤ 2 * K`) binds the retreating active-prefix slot `(actBlk b, cur')`
  into bucket `b`'s tail ring without moving any physical data (`osw = none`), then either
  decrements `actCode b` or pushes `actBlk b` back onto `unresStack`.

Internal helpers used only for active-job stepping remain `private` to keep the public interface
limited to `CoreValid.actStepOne_spec`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable

namespace BlockPoolState

section ActStepHelpers

variable {bp bp' : BlockPoolState}

private theorem CoreValid.retag_act_same (hv : bp.CoreValid) (bp' : BlockPoolState) {b : ℕ}
    (hc0 : bp.actCode b ≠ 0) (hc0' : bp'.actCode b ≠ 0)
    (hac_ne : ∀ b' ≠ b, bp'.actCode b' = bp.actCode b')
    (hM : bp'.M = bp.M := by rfl) (hBf : bp'.bFull = bp.bFull := by rfl)
    (hab : bp'.actBlk = bp.actBlk := by rfl) (hbt : bp'.blkTag = bp.blkTag := by rfl)
    (hm1 : bp'.blkMeta1 = bp.blkMeta1 := by rfl) :
    (∀ b' < bp'.M, bp'.actCode b' ≠ 0 →
      bp'.actBlk b' < bp'.bFull ∧ bp'.blkTag (bp'.actBlk b') = 2 ∧
      bp'.blkMeta1 (bp'.actBlk b') = b') ∧
    (∀ P < bp'.bFull, bp'.blkTag P = 2 →
      bp'.blkMeta1 P < bp'.M ∧ bp'.actCode (bp'.blkMeta1 P) ≠ 0 ∧
      bp'.actBlk (bp'.blkMeta1 P) = P) := by
  refine ⟨fun b' hb' hne => ?_, fun P hP ht2 => ?_⟩
  · rw [hM] at hb'
    rw [hab, hBf, hbt, hm1]
    by_cases he : b' = b
    · obtain rfl := he
      exact hv.act_fwd b' hb' hc0
    · rw [hac_ne b' he] at hne
      exact hv.act_fwd b' hb' hne
  · rw [hBf] at hP
    rw [hbt] at ht2
    rw [hM, hab, hm1]
    obtain ⟨hb_lt, hact_ne, hab_eq⟩ := hv.act_bwd P hP ht2
    refine ⟨hb_lt, ?_, hab_eq⟩
    by_cases he : bp.blkMeta1 P = b
    · exact he.symm ▸ hc0'
    · rw [hac_ne _ he]
      exact hact_ne

private theorem CoreValid.retag_act_remove (hv : bp.CoreValid) (bp' : BlockPoolState)
    {b P_act : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b ≠ 0)
    (hac_b : bp'.actCode b = 0) (hac_ne : ∀ b' ≠ b, bp'.actCode b' = bp.actCode b')
    (hbt_P : bp'.blkTag P_act ≠ 2) (hbt_ne : ∀ P ≠ P_act, bp'.blkTag P = bp.blkTag P)
    (hm1_ne : ∀ P ≠ P_act, bp'.blkMeta1 P = bp.blkMeta1 P)
    (hPa : bp.actBlk b = P_act := by rfl) (hM : bp'.M = bp.M := by rfl)
    (hBf : bp'.bFull = bp.bFull := by rfl) (hab : bp'.actBlk = bp.actBlk := by rfl) :
    (∀ b' < bp'.M, bp'.actCode b' ≠ 0 →
      bp'.actBlk b' < bp'.bFull ∧ bp'.blkTag (bp'.actBlk b') = 2 ∧
      bp'.blkMeta1 (bp'.actBlk b') = b') ∧
    (∀ P < bp'.bFull, bp'.blkTag P = 2 →
      bp'.blkMeta1 P < bp'.M ∧ bp'.actCode (bp'.blkMeta1 P) ≠ 0 ∧
      bp'.actBlk (bp'.blkMeta1 P) = P) := by
  obtain ⟨_, _, hact_m1⟩ := hv.act_fwd b hb hc0
  have hP_m1 : bp.blkMeta1 P_act = b := hPa ▸ hact_m1
  refine ⟨fun b' hb' hne => ?_, fun P hP ht2 => ?_⟩
  · rw [hM] at hb'
    have hbe : b' ≠ b := fun h => hne (h ▸ hac_b)
    rw [hac_ne b' hbe] at hne
    obtain ⟨hP_lt, ht2, hm1⟩ := hv.act_fwd b' hb' hne
    have hneP : bp.actBlk b' ≠ P_act := fun h => hbe (hm1.symm.trans (h ▸ hP_m1))
    rw [hab, hBf, hbt_ne _ hneP, hm1_ne _ hneP]
    exact ⟨hP_lt, ht2, hm1⟩
  · rw [hBf] at hP
    have hneP : P ≠ P_act := fun h => hbt_P (h ▸ ht2)
    rw [hbt_ne P hneP] at ht2
    obtain ⟨hb_lt, hact_ne, hab_eq⟩ := hv.act_bwd P hP ht2
    have hbm : bp.blkMeta1 P ≠ b := fun h => hneP (hab_eq.symm.trans (by rw [h, hPa]))
    rw [hM, hab, hm1_ne P hneP, hac_ne _ hbm]
    exact ⟨hb_lt, hact_ne, hab_eq⟩

private theorem CoreValid.tailRing_inj_live (hv : bp.CoreValid)
    {b₁ k₁ b₂ k₂ : ℕ} (hb₁ : b₁ < bp.M) (hge₁ : bp.actCur b₁ ≤ k₁) (hlt₁ : k₁ < bp.r b₁)
    (hb₂ : b₂ < bp.M) (hge₂ : bp.actCur b₂ ≤ k₂) (hlt₂ : k₂ < bp.r b₂)
    (heq : bp.tailRing b₁ ((bp.head b₁ + k₁) % (6 * bp.K)) =
      bp.tailRing b₂ ((bp.head b₂ + k₂) % (6 * bp.K))) :
    b₁ = b₂ ∧ k₁ = k₂ := by
  have htp : bp.toPhys b₁ (bp.q b₁ * bp.K + k₁) = bp.toPhys b₂ (bp.q b₂ * bp.K + k₂) := by
    rw [bp.toPhys_tailRing hge₁, bp.toPhys_tailRing hge₂, heq]
  have hloc₁ : bp.q b₁ * bp.K + k₁ < bp.bktCount b₁ := by
    unfold bktCount
    omega
  have hloc₂ : bp.q b₂ * bp.K + k₂ < bp.bktCount b₂ := by
    unfold bktCount
    omega
  obtain ⟨rfl, hloc⟩ := hv.toPhys_inj hb₁ hloc₁ hb₂ hloc₂ htp
  exact ⟨rfl, Nat.add_left_cancel hloc⟩

private theorem CoreValid.blkMeta1_ne_of_ne_actBlk (hv : bp.CoreValid)
    {b P : ℕ} (hP : P ≤ bp.bFull) (ht2 : bp.blkTag P = 2) (hne : P ≠ bp.actBlk b) :
    bp.blkMeta1 P ≠ b := by
  have hPl : P < bp.bFull := lt_of_le_of_ne hP fun he => by
    rw [he, hv.blkTag_top] at ht2
    omega
  obtain ⟨_, _, hab_eq⟩ := hv.act_bwd P hPl ht2
  exact fun h => hne (hab_eq.symm.trans (by rw [h]))

private theorem CoreValid.tb_slot_inj (hv : bp.CoreValid)
    {P₁ off₁ P₂ off₂ : ℕ} (hP₁ : P₁ ≤ bp.bFull) (hP₂ : P₂ ≤ bp.bFull)
    (hoff₁ : off₁ < bp.K) (hoff₂ : off₂ < bp.K)
    (ht₁ : bp.blkTag P₁ = 0 ∨ bp.blkTag P₁ = 2) (ht₂ : bp.blkTag P₂ = 0 ∨ bp.blkTag P₂ = 2)
    (heq : bp.blkMeta2 P₁ * bp.K + off₁ = bp.blkMeta2 P₂ * bp.K + off₂) :
    P₁ = P₂ ∧ off₁ = off₂ := by
  have hoff_eq : off₁ = off₂ := by
    have hmod := congrArg (· % bp.K) heq
    rwa [Nat.mul_add_mod_of_lt hoff₁, Nat.mul_add_mod_of_lt hoff₂] at hmod
  have hdiv_eq : bp.blkMeta2 P₁ = bp.blkMeta2 P₂ := by
    have hdiv := congrArg (· / bp.K) heq
    rwa [Nat.mul_add_div_of_lt _ hoff₁, Nat.mul_add_div_of_lt _ hoff₂] at hdiv
  obtain ⟨_, htb₁⟩ := hv.tbAlloc.tb_fwd P₁ hP₁ ht₁
  obtain ⟨_, htb₂⟩ := hv.tbAlloc.tb_fwd P₂ hP₂ ht₂
  have hP_eq : P₁ = P₂ := htb₁.symm.trans (hdiv_eq ▸ htb₂)
  exact ⟨hP_eq, hoff_eq⟩

end ActStepHelpers

section PromoteStep

variable {bp₁ : BlockPoolState}

private theorem CoreValid.physOfTail_promote_cur (hv₁ : bp₁.CoreValid)
    {b cur : ℕ} (hb : b < bp₁.M) (hc0 : bp₁.actCode b ≠ 0) (hcur_K : cur < bp₁.K)
    (htr_cur : bp₁.tailRing b ((bp₁.head b + cur) % (6 * bp₁.K)) =
      bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + cur) :
    bp₁.physOfTail (bp₁.tailRing b ((bp₁.head b + cur) % (6 * bp₁.K))) =
      bp₁.effBlk (bp₁.actBlk b) cur * bp₁.K + cur := by
  obtain ⟨hP_lt, hP_tag, _⟩ := hv₁.act_fwd b hb hc0
  obtain ⟨_, htb_P⟩ := hv₁.tbAlloc.tb_fwd (bp₁.actBlk b) hP_lt.le (Or.inr hP_tag)
  rw [htr_cur]
  unfold physOfTail
  rw [Nat.mul_add_div_of_lt _ hcur_K, Nat.mul_add_mod_of_lt hcur_K, htb_P]

private theorem CoreValid.eq_actBlk_of_promote_cur (hv₁ : bp₁.CoreValid)
    {b cur P off : ℕ} (hb : b < bp₁.M) (hc0 : bp₁.actCode b ≠ 0) (hcur_K : cur < bp₁.K)
    (htr_cur : bp₁.tailRing b ((bp₁.head b + cur) % (6 * bp₁.K)) =
      bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + cur)
    (hP : P ≤ bp₁.bFull) (hoff : off < bp₁.K) (h02 : bp₁.blkTag P = 0 ∨ bp₁.blkTag P = 2)
    (hrko : bp₁.tailOwnerRing (bp₁.blkMeta2 P * bp₁.K + off) < 6 * bp₁.K)
    (htr : bp₁.tailRing b (bp₁.tailOwnerRing (bp₁.blkMeta2 P * bp₁.K + off)) =
      bp₁.blkMeta2 P * bp₁.K + off)
    (hce : circOffset (6 * bp₁.K) (bp₁.head b)
      (bp₁.tailOwnerRing (bp₁.blkMeta2 P * bp₁.K + off)) = cur) :
    P = bp₁.actBlk b ∧ off = cur := by
  obtain ⟨hP_lt, hP_tag, _⟩ := hv₁.act_fwd b hb hc0
  have hrk_eq : bp₁.tailOwnerRing (bp₁.blkMeta2 P * bp₁.K + off) =
      (bp₁.head b + cur) % (6 * bp₁.K) := by
    rw [← hce, add_circOffset_mod hrko]
  rw [hrk_eq, htr_cur] at htr
  exact hv₁.tb_slot_inj hP hP_lt.le hoff hcur_K h02 (Or.inr hP_tag) htr.symm

private theorem promoteMid_actCur {b : ℕ}
    (hc0 : bp₁.actCode b ≠ 0) (hcK : bp₁.actCode b < bp₁.K) :
    bp₁.actCur b = bp₁.actCode b - 1 ∧
    (promoteMidState bp₁ b).actCur b = bp₁.actCode b - 1 + 1 ∧
    (∀ b' ≠ b, (promoteMidState bp₁ b).actCur b' = bp₁.actCur b') := by
  refine ⟨?_, ?_, fun b' hne => actCur_of_eq rfl (Function.update_of_ne hne ..)⟩
  · rw [actCur_of_val rfl, ite_eq_right hc0, ite_eq_left (by omega)]
  · have hc_le : bp₁.actCode b + 1 ≤ (promoteMidState bp₁ b).K := by
      change bp₁.actCode b + 1 ≤ bp₁.K
      omega
    rw [actCur_of_val (Function.update_self ..), ite_eq_right (by omega), ite_eq_left hc_le]
    omega

private theorem CoreValid.promote_mid_coreValid (hv₁ : bp₁.CoreValid)
    {b : ℕ} (hb : b < bp₁.M) (hc0 : bp₁.actCode b ≠ 0) (hcK : bp₁.actCode b < bp₁.K)
    (hcur_r : bp₁.actCode b - 1 < bp₁.r b)
    (htr_cur : bp₁.tailRing b ((bp₁.head b + (bp₁.actCode b - 1)) % (6 * bp₁.K)) =
      bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + (bp₁.actCode b - 1)) :
    (promoteMidState bp₁ b).CoreValid := by
  set cur := bp₁.actCode b - 1
  set P_act := bp₁.actBlk b
  set bp' := promoteMidState bp₁ b
  obtain ⟨_, hP_tag, hP_m1⟩ := hv₁.act_fwd b hb hc0
  obtain ⟨hcur_eq, hac_b, hac_ne⟩ := promoteMid_actCur hc0 hcK
  obtain ⟨hq_le, hr_lt, hhd_lt, _, _⟩ := hv₁.bkt_bounds b hb
  have hc'_b : bp'.actCode b = bp₁.actCode b + 1 := Function.update_self ..
  obtain ⟨hact_f, hact_b⟩ := hv₁.retag_act_same bp' hc0 (by omega)
    (fun _ hne => Function.update_of_ne hne ..)
  refine { hv₁ with
    bkt_bounds := hv₁.bkt_bounds_of_single_bkt bp'
      ⟨hq_le, hr_lt, hhd_lt,
        by
          change bp'.actCode b ≤ 2 * bp₁.K
          omega,
        by
          rw [hac_b]
          change cur + 1 ≤ bp₁.r b
          omega⟩
      (fun _ hne => Function.update_of_ne hne ..)
    act_fwd := hact_f
    act_bwd := hact_b
    tbAlloc := { hv₁.tbAlloc with }
    tail_fwd := fun b' hb' k hk_ge hk_lt => ?_
    tail_bwd := fun P hP off hoff hlt hor => ?_ }
  -- Forward tail bijection: show no remaining live tail entry still sits at `(P_act, cur)`.
  · have hk_ge₁ : bp₁.actCur b' ≤ k := by
      by_cases he : b' = b
      · subst he
        rw [hac_b] at hk_ge
        rw [hcur_eq]
        omega
      · rwa [hac_ne b' he] at hk_ge
    obtain ⟨ht_lt, hP_le, hm2, hkind, hob, hor_eq⟩ := hv₁.tail_fwd b' hb' k hk_ge₁ hk_lt
    refine ⟨ht_lt, hP_le, hm2, ?_, hob, hor_eq⟩
    rcases hkind with h0 | ⟨hPl, ht2, hge_o⟩
    · exact Or.inl h0
    · refine Or.inr ⟨hPl, ht2, ?_⟩
      set tIdx := bp₁.tailRing b' ((bp₁.head b' + k) % (6 * bp₁.K))
      set P := bp₁.tbPhysBlk (tIdx / bp₁.K)
      change bp'.actCur (bp₁.blkMeta1 P) ≤ tIdx % bp₁.K
      by_cases hbm : bp₁.blkMeta1 P = b
      · rw [hbm, hac_b]
        rw [hbm, hcur_eq] at hge_o
        obtain ⟨_, _, hab_eq⟩ := hv₁.act_bwd P hPl ht2
        have hP_eq : P = P_act := hab_eq.symm.trans (by rw [hbm])
        have hne_cur : tIdx % bp₁.K ≠ cur := fun hce => by
          have ht_eq : tIdx = bp₁.tailRing b ((bp₁.head b + cur) % (6 * bp₁.K)) := by
            rw [htr_cur, ← hce, ← hP_eq, hm2, Nat.div_add_mod']
          obtain ⟨rfl, _⟩ := hv₁.tailRing_inj_live hb' hk_ge₁ hk_lt hb hcur_eq.le hcur_r ht_eq
          rw [hac_b] at hk_ge
          omega
        omega
      · rwa [hac_ne _ hbm]
  -- Backward tail bijection: every tail slot in the narrowed domain keeps `actCur ≤ k`.
  · have hor₁ : bp₁.blkTag P = 0 ∨ (bp₁.blkTag P = 2 ∧ bp₁.actCur (bp₁.blkMeta1 P) ≤ off) :=
      hor.imp id fun ⟨h2, hge⟩ => ⟨h2, by
        change bp'.actCur (bp₁.blkMeta1 P) ≤ off at hge
        by_cases hbm : bp₁.blkMeta1 P = b
        · rw [hbm, hac_b] at hge
          rw [hbm, hcur_eq]
          omega
        · rwa [hac_ne _ hbm] at hge⟩
    obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hv₁.tail_bwd P hP off hoff hlt hor₁
    refine ⟨hbo, hrko, ?_, hlt', htr⟩
    set t := bp₁.blkMeta2 P * bp₁.K + off
    change bp'.actCur (bp₁.tailOwnerBkt t) ≤
      circOffset (6 * bp₁.K) (bp₁.head (bp₁.tailOwnerBkt t)) (bp₁.tailOwnerRing t)
    by_cases hbe : bp₁.tailOwnerBkt t = b
    · rw [hbe, hac_b]
      rw [hbe, hcur_eq] at hge
      have hne : circOffset (6 * bp₁.K) (bp₁.head b) (bp₁.tailOwnerRing t) ≠ cur := fun hce => by
        obtain ⟨hP_eq, hoff_eq⟩ := hv₁.eq_actBlk_of_promote_cur hb hc0 (by omega) htr_cur
          hP hoff (hor₁.imp id And.left) hrko (hbe ▸ htr) hce
        rcases hor with ht0 | ⟨_, hge_o⟩
        · change bp₁.blkTag P = 0 at ht0
          rw [hP_eq, hP_tag] at ht0
          omega
        · change bp'.actCur (bp₁.blkMeta1 P) ≤ off at hge_o
          rw [hP_eq, hP_m1, hac_b, hoff_eq] at hge_o
          omega
      omega
    · rwa [hac_ne _ hbe]

private theorem CoreValid.promote_mid_toPhys (hv₁ : bp₁.CoreValid)
    {b : ℕ} (hb : b < bp₁.M) (hc0 : bp₁.actCode b ≠ 0) (hcK : bp₁.actCode b < bp₁.K)
    (htr_cur : bp₁.tailRing b ((bp₁.head b + (bp₁.actCode b - 1)) % (6 * bp₁.K)) =
      bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + (bp₁.actCode b - 1)) (b' loc' : ℕ) :
    (promoteMidState bp₁ b).toPhys b' loc' = bp₁.toPhys b' loc' := by
  obtain ⟨hcur₁, hac_b, hac_ne⟩ := promoteMid_actCur hc0 hcK
  have hphys_cur := hv₁.physOfTail_promote_cur hb hc0 (by omega) htr_cur
  by_cases hbe : b' = b
  · obtain rfl := hbe
    set bp' := promoteMidState bp₁ b'
    have hq' : bp'.q = bp₁.q := rfl
    have hK' : bp'.K = bp₁.K := rfl
    have hsl' : bp'.slabOf = bp₁.slabOf := rfl
    have hab' : bp'.actBlk = bp₁.actBlk := rfl
    have hhd' : bp'.head = bp₁.head := rfl
    have htr' : bp'.tailRing = bp₁.tailRing := rfl
    have heff' : bp'.effBlk = bp₁.effBlk := rfl
    have hpot' : bp'.physOfTail = bp₁.physOfTail := rfl
    unfold toPhys
    dsimp only
    rw [hq', hK', hsl', hab', hhd', htr', heff', hpot']
    split_ifs with h1 h2 h3 h4 <;> try rfl
    · rw [hac_b] at h2
      rw [hcur₁] at h3
      have hloc_eq : loc' - bp₁.q b' * bp₁.K = bp₁.actCode b' - 1 := by omega
      rw [hloc_eq]
      exact hphys_cur.symm
    · rw [hac_b] at h2
      rw [hcur₁] at h4
      omega
  · exact toPhys_eq_of_same_layout (hac_ne b' hbe) (fun _ => rfl)

private theorem CoreValid.promoteCommit_setup (hv₁ : bp₁.CoreValid)
    {b : ℕ} (hb : b < bp₁.M) (hcK : bp₁.actCode b = bp₁.K) :
    bp₁.actCur b = bp₁.K - 1 ∧
    bp₁.actBlk b < bp₁.bFull ∧ bp₁.blkTag (bp₁.actBlk b) = 2 ∧
    (promoteCommitState bp₁ b).actCur b = 0 ∧
    (∀ b' ≠ b, (promoteCommitState bp₁ b).actCur b' = bp₁.actCur b') := by
  have hK := hv₁.K_pos
  obtain ⟨hP_lt, hP_tag, _⟩ := hv₁.act_fwd b hb (by omega)
  exact ⟨by rw [actCur_of_val hcK, ite_eq_right (by omega), ite_eq_left le_rfl],
    hP_lt, hP_tag,
    by rw [actCur_of_val (Function.update_self ..), ite_eq_left rfl],
    fun b' hne => actCur_of_eq rfl (Function.update_of_ne hne ..)⟩

private theorem CoreValid.promote_commit_tailInv (hv₁ : bp₁.CoreValid)
    {b : ℕ} (hb : b < bp₁.M) (hcK : bp₁.actCode b = bp₁.K) (hcur_r : bp₁.K - 1 < bp₁.r b)
    (htr_cur : bp₁.tailRing b ((bp₁.head b + (bp₁.K - 1)) % (6 * bp₁.K)) =
      bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + (bp₁.K - 1)) :
    TailInv (promoteCommitState bp₁ b) := by
  have hK := hv₁.K_pos
  set P_act := bp₁.actBlk b
  set bp' := promoteCommitState bp₁ b
  obtain ⟨_, hP_tag, hP_m1⟩ := hv₁.act_fwd b hb (by omega)
  obtain ⟨hcur_eq, _, _, hac_b, hac_ne⟩ := hv₁.promoteCommit_setup hb hcK
  obtain ⟨_, hr_lt_b, _, _, _⟩ := hv₁.bkt_bounds b hb
  refine ⟨fun b' hb' k hge hlt => ?_, fun P hP off hoff hdom hor => ?_⟩
  -- Forward tail bijection: map post-commit ring index `k` back to pre-commit index `k₀`.
  · have hpre : ∃ k₀, bp₁.actCur b' ≤ k₀ ∧ k₀ < bp₁.r b' ∧
        (bp'.head b' + k) % (6 * bp₁.K) = (bp₁.head b' + k₀) % (6 * bp₁.K) ∧
        ¬(b' = b ∧ k₀ = bp₁.K - 1) := by
      dsimp only [bp', promoteCommitState, freeTb] at hlt ⊢
      by_cases he : b' = b
      · obtain rfl := he
        rw [Function.update_self] at hlt
        rw [Function.update_self, Nat.mod_add_mod, Nat.add_assoc]
        refine ⟨bp₁.K + k, ?_, by omega, rfl, by omega⟩
        rw [hcur_eq]
        omega
      · rw [Function.update_of_ne he] at hlt
        rw [hac_ne b' he] at hge
        exact ⟨k, hge, hlt, by rw [Function.update_of_ne he], fun h => he h.1⟩
    obtain ⟨k₀, hge₀, hlt₀, hrk_eq, hnot_cur⟩ := hpre
    obtain ⟨ht_lt, hP_le, hm2, hkind, hob, hor_eq⟩ := hv₁.tail_fwd b' hb' k₀ hge₀ hlt₀
    set t := bp₁.tailRing b' ((bp₁.head b' + k₀) % (6 * bp₁.K))
    have hneP : bp₁.tbPhysBlk (t / bp₁.K) ≠ P_act := fun hPe => by
      rcases hkind with ⟨ht0, _⟩ | ⟨_, _, hgo⟩
      · rw [hPe, hP_tag] at ht0
        omega
      · rw [hPe, hP_m1, hcur_eq] at hgo
        have hmod_lt := Nat.mod_lt t hK
        have hmod_eq : t % bp₁.K = bp₁.K - 1 := by omega
        have ht_eq : t = bp₁.tailRing b ((bp₁.head b + (bp₁.K - 1)) % (6 * bp₁.K)) := by
          rw [htr_cur, ← hmod_eq, ← hPe, hm2, Nat.div_add_mod']
        exact hnot_cur (hv₁.tailRing_inj_live hb' hge₀ hlt₀ hb hcur_eq.le hcur_r ht_eq)
    have hK' : bp'.K = bp₁.K := rfl
    dsimp only
    rw [hK', hrk_eq]
    dsimp only [bp', promoteCommitState, freeTb]
    rw [Function.update_of_ne hneP]
    refine ⟨ht_lt, hP_le, hm2, ?_, hob, hor_eq⟩
    rcases hkind with ⟨ht0, hdom⟩ | ⟨hPl, ht2, hgo⟩
    · exact Or.inl ⟨(Function.update_of_ne hneP ..).trans ht0, hdom⟩
    · refine Or.inr ⟨hPl, (Function.update_of_ne hneP ..).trans ht2, ?_⟩
      change bp'.actCur (bp₁.blkMeta1 _) ≤ _
      rwa [hac_ne _ (hv₁.blkMeta1_ne_of_ne_actBlk hPl.le ht2 hneP)]
  -- Backward tail bijection: shift bucket `b`'s circular offsets down by `K`.
  · have hneP : P ≠ P_act := fun h => by
      subst h
      have htP : bp'.blkTag P_act = 1 := Function.update_self ..
      omega
    have htagP : bp'.blkTag P = bp₁.blkTag P := Function.update_of_ne hneP ..
    have hor₁ : bp₁.blkTag P = 0 ∨ (bp₁.blkTag P = 2 ∧ bp₁.actCur (bp₁.blkMeta1 P) ≤ off) :=
      hor.imp (fun h0 => htagP.symm.trans h0) fun ⟨h2, hge⟩ => by
        rw [htagP] at h2
        change bp'.actCur (bp₁.blkMeta1 P) ≤ off at hge
        rw [hac_ne _ (hv₁.blkMeta1_ne_of_ne_actBlk hP h2 hneP)] at hge
        exact ⟨h2, hge⟩
    obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hv₁.tail_bwd P hP off hoff hdom hor₁
    have hK' : bp'.K = bp₁.K := rfl
    have hm2P : bp'.blkMeta2 P = bp₁.blkMeta2 P := Function.update_of_ne hneP ..
    dsimp only
    rw [hK', hm2P]
    set t := bp₁.blkMeta2 P * bp₁.K + off
    by_cases hbe : bp₁.tailOwnerBkt t = b
    · set k₀ := circOffset (6 * bp₁.K) (bp₁.head b) (bp₁.tailOwnerRing t)
      have hne_k : k₀ ≠ bp₁.K - 1 := fun hce =>
        hneP (hv₁.eq_actBlk_of_promote_cur hb (by omega) (by omega) htr_cur
          hP hoff (hor₁.imp id And.left) hrko (hbe ▸ htr) hce).1
      have hgeK : bp₁.K ≤ k₀ := by
        rw [hbe, hcur_eq] at hge
        omega
      have hk_sub_lt : k₀ - bp₁.K < 6 * bp₁.K := by
        rw [hbe] at hlt'
        omega
      have hsum : bp₁.head b + bp₁.K + (k₀ - bp₁.K) = bp₁.head b + k₀ := by omega
      have hco := circOffset_add_shift (hd := bp₁.head b) (shift := bp₁.K) hrko hk_sub_lt
        (by rw [hsum]) rfl
      have hob_b : bp'.tailOwnerBkt t = b := hbe
      rw [hob_b, hac_b]
      dsimp only [bp', promoteCommitState, freeTb]
      rw [Function.update_self, Function.update_self, hco]
      rw [hbe] at hlt'
      exact ⟨hb, hrko, Nat.zero_le _, by omega, hbe ▸ htr⟩
    · have hob_eq : bp'.tailOwnerBkt t = bp₁.tailOwnerBkt t := rfl
      have hhd_ne : bp'.head (bp₁.tailOwnerBkt t) = bp₁.head (bp₁.tailOwnerBkt t) :=
        Function.update_of_ne hbe ..
      have hr_ne : bp'.r (bp₁.tailOwnerBkt t) = bp₁.r (bp₁.tailOwnerBkt t) :=
        Function.update_of_ne hbe ..
      rw [hob_eq, hac_ne _ hbe, hhd_ne, hr_ne]
      exact ⟨hbo, hrko, hge, hlt', htr⟩

private theorem CoreValid.promote_commit_coreValid (hv₁ : bp₁.CoreValid)
    {b : ℕ} (hb : b < bp₁.M) (hcK : bp₁.actCode b = bp₁.K) (hcur_r : bp₁.K - 1 < bp₁.r b)
    (hq_lt : bp₁.q b < bp₁.maxSlabs)
    (htr_cur : bp₁.tailRing b ((bp₁.head b + (bp₁.K - 1)) % (6 * bp₁.K)) =
      bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + (bp₁.K - 1)) :
    (promoteCommitState bp₁ b).CoreValid := by
  have hK := hv₁.K_pos
  have hc0 : bp₁.actCode b ≠ 0 := by omega
  set P_act := bp₁.actBlk b
  set vp := bp₁.q b
  set bp' := promoteCommitState bp₁ b
  obtain ⟨hP_lt, hP_tag, hP_m1⟩ := hv₁.act_fwd b hb hc0
  have hac_b : bp'.actCur b = 0 := by
    rw [actCur_of_val (Function.update_self ..), ite_eq_left rfl]
  have htag_P : bp'.blkTag P_act = 1 := Function.update_self ..
  have htag_ne : ∀ P ≠ P_act, bp'.blkTag P = bp₁.blkTag P := fun _ h => Function.update_of_ne h ..
  have hdom_tb := retag_dom_remove (bp := bp₁) (bp' := bp') (P₀ := P_act)
    (bnd := fun s P => P ≤ s.bFull) (pred := fun t => t = 0 ∨ t = 2)
    (fun _ => Iff.rfl) (htag_P ▸ by decide) htag_ne
  obtain ⟨hu_f, hu_b⟩ := hv₁.retag_preserves_unres bp' (P₀ := P_act) (hP_tag ▸ by decide)
    (htag_P ▸ by decide) rfl rfl rfl htag_ne (fun _ _ => rfl)
  obtain ⟨ha_f, ha_b⟩ := hv₁.retag_act_remove bp' hb hc0 (Function.update_self ..)
    (fun _ h => Function.update_of_ne h ..) (htag_P ▸ by decide) htag_ne (fun _ _ => rfl)
  obtain ⟨hbt_lt, hbt_top⟩ := hv₁.blkTag_lt_top_of_retag bp' hP_lt (htag_P ▸ by decide) htag_ne
  obtain ⟨htf, htb⟩ := hv₁.promote_commit_tailInv hb hcK hcur_r htr_cur
  obtain ⟨_, hr_lt, _, _, _⟩ := hv₁.bkt_bounds b hb
  have hq_b : bp'.q b = vp + 1 := Function.update_self ..
  have hr_b : bp'.r b = bp₁.r b - bp₁.K := Function.update_self ..
  have hhd_b : bp'.head b = (bp₁.head b + bp₁.K) % (6 * bp₁.K) := Function.update_self ..
  have hc_b : bp'.actCode b = 0 := Function.update_self ..
  -- Assemble `CoreValid` from the shared retagging lemmas, then check the updated slab bijection.
  refine { hv₁ with
    blkTag_lt := hbt_lt, blkTag_top := hbt_top, unres_fwd := hu_f, unres_bwd := hu_b,
    act_fwd := ha_f, act_bwd := ha_b, tail_fwd := htf, tail_bwd := htb,
    bkt_bounds := hv₁.bkt_bounds_of_single_bkt bp'
      ⟨hq_b ▸ hq_lt,
        by
          change bp'.r b < 6 * bp₁.K
          omega,
        hhd_b ▸ Nat.mod_lt _ (by omega), hc_b ▸ Nat.zero_le _, hac_b ▸ Nat.zero_le _⟩
      (fun _ h => Function.update_of_ne h ..)
      (hq_ne := fun _ h => Function.update_of_ne h ..)
      (hr_ne := fun _ h => Function.update_of_ne h ..)
      (hhd_ne := fun _ h => Function.update_of_ne h ..),
    tbAlloc := hv₁.freeTb_inv (bp' := bp') hP_lt.le (Or.inr hP_tag) rfl rfl rfl rfl rfl
      (fun P hP ht => by
        obtain ⟨_, _, hneP⟩ := (hdom_tb P).mp ⟨hP, ht⟩
        exact Function.update_of_ne hneP ..) hdom_tb,
    topSwap_valid := hv₁.retag_preserves_topSwap bp' (P₀ := P_act) (hP_tag ▸ by decide) htag_ne,
    slab_fwd := fun b' hb' v hv_lt => ?_,
    slab_bwd := fun P hP ht1 => ?_ }
  · dsimp only [bp', promoteCommitState, freeTb] at hv_lt ⊢
    by_cases hpair : b' = b ∧ v = vp
    · obtain ⟨rfl, rfl⟩ := hpair
      rw [Function.update_self, Function.update_self, Function.update_self, Function.update_self]
      exact ⟨hP_lt, rfl, hP_m1, rfl⟩
    · rw [Function.update_update_apply_of_ne hpair]
      have hv_lt₁ : v < bp₁.q b' := by
        by_cases he : b' = b
        · subst he
          rw [Function.update_self] at hv_lt
          omega
        · rwa [Function.update_of_ne he] at hv_lt
      obtain ⟨hP_lt', ht1', hm1', hm2'⟩ := hv₁.slab_fwd b' hb' v hv_lt₁
      have hne : bp₁.slabOf b' v ≠ P_act := fun h => by
        rw [h, hP_tag] at ht1'
        omega
      update_simp using ⟨hP_lt', ht1', hm1', hm2'⟩
  · dsimp only [bp', promoteCommitState, freeTb] at ht1 ⊢
    by_cases hPe : P = P_act
    · obtain rfl := hPe
      rw [Function.update_self, hP_m1, Function.update_self, Function.update_self,
        Function.update_self]
      exact ⟨hb, by omega, rfl⟩
    · rw [Function.update_of_ne hPe] at ht1 ⊢
      obtain ⟨hb_lt', hvp_lt', hsl_eq⟩ := hv₁.slab_bwd P hP ht1
      have hpair_ne : ¬(bp₁.blkMeta1 P = b ∧ bp₁.blkMeta2 P = vp) := fun ⟨hm1, _⟩ => by
        rw [hm1] at hvp_lt'
        omega
      rw [Function.update_update_apply_of_ne hpair_ne]
      refine ⟨hb_lt', ?_, hsl_eq⟩
      by_cases he : bp₁.blkMeta1 P = b
      · rw [he, Function.update_self]
        rw [he] at hvp_lt'
        omega
      · update_simp using hvp_lt'

private theorem CoreValid.promote_commit_toPhys (hv₁ : bp₁.CoreValid)
    {b : ℕ} (hb : b < bp₁.M) (hcK : bp₁.actCode b = bp₁.K)
    (htr_cur : bp₁.tailRing b ((bp₁.head b + (bp₁.K - 1)) % (6 * bp₁.K)) =
      bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + (bp₁.K - 1)) (b' loc' : ℕ) :
    (promoteCommitState bp₁ b).toPhys b' loc' = bp₁.toPhys b' loc' := by
  have hK := hv₁.K_pos
  set P_act := bp₁.actBlk b
  set vp := bp₁.q b
  set bp' := promoteCommitState bp₁ b
  obtain ⟨hcur_eq, _, _, hac_b, hac_ne⟩ := hv₁.promoteCommit_setup hb hcK
  have hphys_cur := hv₁.physOfTail_promote_cur hb (by omega) (by omega) htr_cur
  have hK' : bp'.K = bp₁.K := rfl
  have htr' : bp'.tailRing = bp₁.tailRing := rfl
  have hab' : bp'.actBlk = bp₁.actBlk := rfl
  have heff' : ∀ P o, bp'.effBlk P o = bp₁.effBlk P o := fun _ _ => rfl
  have hpot' : ∀ t, bp'.physOfTail t = bp₁.physOfTail t := fun _ => rfl
  unfold toPhys
  dsimp only
  rw [heff', hpot', hK', htr']
  by_cases he : b' = b
  · obtain rfl := he
    have hq_b : bp'.q b' = vp + 1 := Function.update_self ..
    have hhd_b : bp'.head b' = (bp₁.head b' + bp₁.K) % (6 * bp₁.K) := Function.update_self ..
    rw [hac_b, hcur_eq, hq_b, hhd_b]
    have hsl_eq : ∀ v, bp'.slabOf b' v = if v = vp then P_act else bp₁.slabOf b' v := fun v => by
      dsimp only [bp', promoteCommitState, freeTb]
      rw [Function.update_self, Function.update_apply]
    -- Split `loc'` into existing slabs (`< vp * K`), newly committed slab `vp`, and remaining tail.
    by_cases h1 : loc' < vp * bp₁.K
    · have h2 : loc' < (vp + 1) * bp₁.K := by
        rw [Nat.add_one_mul]
        omega
      rw [ite_eq_left h2, ite_eq_left h1, hsl_eq,
        ite_eq_right (ne_of_lt ((Nat.div_lt_iff_lt_mul hK).mpr h1))]
    · by_cases h2 : loc' < (vp + 1) * bp₁.K
      · have hdv : loc' / bp₁.K = vp := Nat.div_eq_of_lt_le (Nat.le_of_not_lt h1) h2
        have hmd : loc' % bp₁.K = loc' - vp * bp₁.K := by
          rw [Nat.mod_eq_sub_div_mul, hdv]
        rw [ite_eq_left h2, ite_eq_right h1, hsl_eq, ite_eq_left hdv, hmd]
        set k := loc' - vp * bp₁.K
        by_cases hk : k < bp₁.K - 1
        · rw [ite_eq_left hk]
        · have hk_eq : k = bp₁.K - 1 := by
            rw [Nat.add_one_mul] at h2
            dsimp only [k]
            omega
          rw [ite_eq_right hk, hk_eq, hphys_cur]
      · have hnot_lt_cur : ¬(loc' - bp₁.q b' * bp₁.K < bp₁.K - 1) := by
          dsimp only [vp] at h2
          rw [Nat.add_one_mul] at h2
          omega
        have hsub : bp₁.K + (loc' - (vp + 1) * bp₁.K) = loc' - bp₁.q b' * bp₁.K := by
          dsimp only [vp] at h2 ⊢
          rw [Nat.add_one_mul] at h2 ⊢
          omega
        rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right (Nat.not_lt_zero _),
          ite_eq_right hnot_lt_cur, Nat.mod_add_mod, Nat.add_assoc, hsub]
  · have hq_ne : bp'.q b' = bp₁.q b' := Function.update_of_ne he ..
    have hhd_ne : bp'.head b' = bp₁.head b' := Function.update_of_ne he ..
    have hsl_ne : bp'.slabOf b' = bp₁.slabOf b' := Function.update_of_ne he ..
    rw [hac_ne b' he, hq_ne, hhd_ne, hsl_ne, hab', heff']

end PromoteStep

section DemoteStep

variable {bp bp' : BlockPoolState}

/-- Bundled pre-step structural facts for a single demotion step on bucket `b`. -/
private structure DemoteStepSetup (bp : BlockPoolState) (b : ℕ) : Prop where
  r_lt : bp.r b < 6 * bp.K
  blk_lt : bp.actBlk b < bp.bFull
  blkTag : bp.blkTag (bp.actBlk b) = 2
  blkMeta1 : bp.blkMeta1 (bp.actBlk b) = b
  tb_lt : bp.blkMeta2 (bp.actBlk b) < bp.tbHighWater
  tbPhysBlk : bp.tbPhysBlk (bp.blkMeta2 (bp.actBlk b)) = bp.actBlk b
  actCur : bp.actCur b = bp.actCode b - bp.K
  cur'_lt_K : bp.actCode b - bp.K - 1 < bp.K
  cur'_lt_r : bp.actCode b - bp.K - 1 < bp.r b

private theorem CoreValid.demote_step_setup (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc_gt : bp.K < bp.actCode b) :
    DemoteStepSetup bp b := by
  obtain ⟨_, hr_lt, _, hc_le, hcur_le_r⟩ := hv.bkt_bounds b hb
  have hc0 : bp.actCode b ≠ 0 := by omega
  obtain ⟨hP_lt, hP_tag, hP_m1⟩ := hv.act_fwd b hb hc0
  obtain ⟨htb_lt, htb_P⟩ := hv.tbAlloc.tb_fwd (bp.actBlk b) hP_lt.le (Or.inr hP_tag)
  have hcur_eq : bp.actCur b = bp.actCode b - bp.K := by
    rw [actCur_of_val rfl, ite_eq_right hc0, ite_eq_right (not_le.mpr hc_gt)]
  exact
    { r_lt := hr_lt
      blk_lt := hP_lt
      blkTag := hP_tag
      blkMeta1 := hP_m1
      tb_lt := htb_lt
      tbPhysBlk := htb_P
      actCur := hcur_eq
      cur'_lt_K := by omega
      cur'_lt_r := by
        rw [hcur_eq] at hcur_le_r
        omega }

private theorem CoreValid.demote_tail_fwd (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc_gt : bp.K < bp.actCode b)
    (hac_b : bp'.actCur b = bp.actCode b - bp.K - 1)
    (hac_ne : ∀ b' ≠ b, bp'.actCur b' = bp.actCur b')
    (htag_ne : ∀ P ≠ bp.actBlk b, bp'.blkTag P = bp.blkTag P)
    (hm1_ne : ∀ P ≠ bp.actBlk b, bp'.blkMeta1 P = bp.blkMeta1 P)
    (hP_ok : bp'.blkTag (bp.actBlk b) = 0 ∨
      (bp'.blkTag (bp.actBlk b) = 2 ∧ bp'.blkMeta1 (bp.actBlk b) = b))
    (hM : bp'.M = bp.M := by rfl) (hK' : bp'.K = bp.K := by rfl)
    (hBf : bp'.bFull = bp.bFull := by rfl) (hrem : bp'.rem = bp.rem := by rfl)
    (hr : bp'.r = bp.r := by rfl) (hhd : bp'.head = bp.head := by rfl)
    (hm2 : bp'.blkMeta2 = bp.blkMeta2 := by rfl) (htb : bp'.tbPhysBlk = bp.tbPhysBlk := by rfl)
    (htr : bp'.tailRing = (demoteStepBase bp b).tailRing := by rfl)
    (hob : bp'.tailOwnerBkt = (demoteStepBase bp b).tailOwnerBkt := by rfl)
    (hor : bp'.tailOwnerRing = (demoteStepBase bp b).tailOwnerRing := by rfl) :
    TailFwdInv bp' := by
  have hs := hv.demote_step_setup hb hc_gt
  set cur' := bp.actCode b - bp.K - 1
  set P_act := bp.actBlk b
  set rk := (bp.head b + cur') % (6 * bp.K)
  set tIdx := bp.blkMeta2 P_act * bp.K + cur'
  have hP_cond : ∀ off, cur' ≤ off →
      (bp'.blkTag P_act = 0 ∧ (P_act < bp.bFull ∨ off < bp.rem)) ∨
        (P_act < bp.bFull ∧ bp'.blkTag P_act = 2 ∧ bp'.actCur (bp'.blkMeta1 P_act) ≤ off) :=
    fun off ho => hP_ok.elim (fun h0 => Or.inl ⟨h0, Or.inl hs.blk_lt⟩)
      fun ⟨h2, hm⟩ => Or.inr ⟨hs.blk_lt, h2, hm.symm ▸ hac_b.symm ▸ ho⟩
  intro b' hb' k hge hlt
  rw [hM] at hb'
  rw [hr] at hlt
  dsimp only
  rw [hM, hK', hBf, hrem, hhd, hm2, htb, htr, hob, hor]
  dsimp only [demoteStepBase, bindTailSlot]
  by_cases hnew : b' = b ∧ k = cur'
  -- Newly bound slot `(b, cur')` maps directly to `tIdx = blkMeta2 P_act * K + cur'`.
  · obtain ⟨rfl, rfl⟩ := hnew
    rw [Function.update_self, Function.update_self, Nat.mul_add_div_of_lt _ hs.cur'_lt_K,
      Nat.mul_add_mod_of_lt hs.cur'_lt_K, hs.tbPhysBlk, Function.update_self, Function.update_self]
    have ht_lt : tIdx < 8 * bp.M * bp.K := by
      dsimp only [tIdx]
      rw [Nat.mul_comm (bp.blkMeta2 P_act)]
      exact Nat.mul_add_lt_mul_of_lt_of_lt
        (hs.tb_lt.trans_le hv.tbAlloc.tbHighWater_le_max) hs.cur'_lt_K
    exact ⟨ht_lt, hs.blk_lt.le, rfl, hP_cond cur' le_rfl, rfl, rfl⟩
  -- Previously live tail slots avoid both `(b, rk)` and `tIdx`.
  · have hge₁ : bp.actCur b' ≤ k := by
      by_cases he : b' = b
      · obtain rfl := he
        rw [hac_b] at hge
        rw [hs.actCur]
        omega
      · rwa [hac_ne b' he] at hge
    have hne_pair : ¬(b' = b ∧ (bp.head b' + k) % (6 * bp.K) = rk) := fun ⟨he, hrke⟩ => by
      obtain rfl := he
      have h1 := mod_inj_of_range (Nat.le_add_right _ _)
        (Nat.add_lt_add_left (hlt.trans hs.r_lt) _) (Nat.le_add_right _ _)
        (Nat.add_lt_add_left (hs.cur'_lt_r.trans hs.r_lt) _) hrke
      rw [hs.actCur] at hge₁
      omega
    rw [Function.update_update_apply_of_ne hne_pair]
    obtain ⟨ht_lt, hP_le, hm2_eq, hkind, hob_eq, hor_eq⟩ := hv.tail_fwd b' hb' k hge₁ hlt
    set ti := bp.tailRing b' ((bp.head b' + k) % (6 * bp.K))
    have hne_t : ti ≠ tIdx := fun heq => by
      rw [heq, Nat.mul_add_div_of_lt _ hs.cur'_lt_K, Nat.mul_add_mod_of_lt hs.cur'_lt_K,
        hs.tbPhysBlk] at hkind
      rcases hkind with ⟨ht0, _⟩ | ⟨_, _, hgo⟩
      · rw [hs.blkTag] at ht0
        exact absurd ht0 (by decide)
      · rw [hs.blkMeta1, hs.actCur] at hgo
        omega
    rw [Function.update_of_ne hne_t, Function.update_of_ne hne_t]
    refine ⟨ht_lt, hP_le, hm2_eq, ?_, hob_eq, hor_eq⟩
    set P := bp.tbPhysBlk (ti / bp.K)
    by_cases hPe : P = P_act
    · rw [hPe]
      rcases hkind with ⟨ht0, _⟩ | ⟨_, _, hgo⟩
      · rw [hPe, hs.blkTag] at ht0
        exact absurd ht0 (by decide)
      · rw [hPe, hs.blkMeta1, hs.actCur] at hgo
        exact hP_cond _ (by omega)
    · rw [htag_ne P hPe, hm1_ne P hPe]
      exact hkind.imp id fun ⟨hPl, ht2, hgo⟩ =>
        ⟨hPl, ht2, by rwa [hac_ne _ (hv.blkMeta1_ne_of_ne_actBlk hPl.le ht2 hPe)]⟩

private theorem CoreValid.demote_tail_bwd (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc_gt : bp.K < bp.actCode b)
    (hac_b : bp'.actCur b = bp.actCode b - bp.K - 1)
    (hac_ne : ∀ b' ≠ b, bp'.actCur b' = bp.actCur b')
    (htag_ne : ∀ P ≠ bp.actBlk b, bp'.blkTag P = bp.blkTag P)
    (hm1_ne : ∀ P ≠ bp.actBlk b, bp'.blkMeta1 P = bp.blkMeta1 P)
    (hP_ok : (bp'.blkTag (bp.actBlk b) = 0 ∧ bp.actCode b - bp.K - 1 = 0) ∨
      (bp'.blkTag (bp.actBlk b) = 2 ∧ bp'.blkMeta1 (bp.actBlk b) = b))
    (hM : bp'.M = bp.M := by rfl) (hK' : bp'.K = bp.K := by rfl)
    (hBf : bp'.bFull = bp.bFull := by rfl) (hrem : bp'.rem = bp.rem := by rfl)
    (hr : bp'.r = bp.r := by rfl) (hhd : bp'.head = bp.head := by rfl)
    (hm2 : bp'.blkMeta2 = bp.blkMeta2 := by rfl)
    (htr : bp'.tailRing = (demoteStepBase bp b).tailRing := by rfl)
    (hob : bp'.tailOwnerBkt = (demoteStepBase bp b).tailOwnerBkt := by rfl)
    (hor : bp'.tailOwnerRing = (demoteStepBase bp b).tailOwnerRing := by rfl) :
    TailBwdInv bp' := by
  have hK := hv.K_pos
  have hs := hv.demote_step_setup hb hc_gt
  set cur' := bp.actCode b - bp.K - 1
  set P_act := bp.actBlk b
  set rk := (bp.head b + cur') % (6 * bp.K)
  set tIdx := bp.blkMeta2 P_act * bp.K + cur'
  intro P hP off hoff hdom hor'
  rw [hBf] at hP
  rw [hK'] at hoff
  rw [hBf, hrem] at hdom
  dsimp only
  rw [hM, hK', hr, hhd, hm2, htr, hob, hor]
  dsimp only [demoteStepBase, bindTailSlot]
  by_cases hnew : P = P_act ∧ off = cur'
  -- Newly bound slot `(P_act, cur')` points back to `(b, rk)` with circular offset `cur'`.
  · obtain ⟨rfl, rfl⟩ := hnew
    rw [Function.update_self, Function.update_self, Function.update_self, Function.update_self,
      circOffset_add_mod (hs.cur'_lt_r.trans hs.r_lt), hac_b]
    exact ⟨hb, Nat.mod_lt _ (by omega), le_rfl, hs.cur'_lt_r, rfl⟩
  -- Every other live tail slot was already live before the step and avoids `(b, rk)`.
  · have hne_t : bp.blkMeta2 P * bp.K + off ≠ tIdx := fun heq => by
      have ht02 : bp.blkTag P = 0 ∨ bp.blkTag P = 2 := by
        by_cases hPe : P = P_act
        · exact hPe ▸ Or.inr hs.blkTag
        · rw [htag_ne P hPe] at hor'
          exact hor'.imp id And.left
      exact hnew (hv.tb_slot_inj hP hs.blk_lt.le hoff hs.cur'_lt_K ht02 (Or.inr hs.blkTag) heq)
    have hor₁ : bp.blkTag P = 0 ∨ (bp.blkTag P = 2 ∧ bp.actCur (bp.blkMeta1 P) ≤ off) := by
      by_cases hPe : P = P_act
      · obtain rfl := hPe
        refine Or.inr ⟨hs.blkTag, ?_⟩
        rw [hs.blkMeta1, hs.actCur]
        have ho_ne : off ≠ cur' := fun h => hnew ⟨rfl, h⟩
        rcases hP_ok with ⟨_, _⟩ | ⟨h2, hm⟩
        · omega
        · rcases hor' with h0 | ⟨_, hgo⟩
          · rw [h2] at h0
            exact absurd h0 (by decide)
          · rw [hm, hac_b] at hgo
            omega
      · rw [htag_ne P hPe, hm1_ne P hPe] at hor'
        exact hor'.imp id fun ⟨h2, hgo⟩ =>
          ⟨h2, by rwa [hac_ne _ (hv.blkMeta1_ne_of_ne_actBlk hP h2 hPe)] at hgo⟩
    obtain ⟨hbo, hrko, hge, hlt', htro⟩ := hv.tail_bwd P hP off hoff hdom hor₁
    have hne_pair : ¬(bp.tailOwnerBkt (bp.blkMeta2 P * bp.K + off) = b ∧
        bp.tailOwnerRing (bp.blkMeta2 P * bp.K + off) = rk) := fun ⟨he, hrke⟩ => by
      rw [he, hrke, circOffset_add_mod (hs.cur'_lt_r.trans hs.r_lt), hs.actCur] at hge
      omega
    rw [Function.update_of_ne hne_t, Function.update_of_ne hne_t,
      Function.update_update_apply_of_ne hne_pair]
    refine ⟨hbo, hrko, ?_, hlt', htro⟩
    by_cases hbe : bp.tailOwnerBkt (bp.blkMeta2 P * bp.K + off) = b
    · rw [hbe, hac_b]
      rw [hbe, hs.actCur] at hge
      omega
    · rwa [hac_ne _ hbe]

private theorem CoreValid.demote_toPhys (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc_gt : bp.K < bp.actCode b)
    (hac_b : bp'.actCur b = bp.actCode b - bp.K - 1)
    (hac_ne : ∀ b' ≠ b, bp'.actCur b' = bp.actCur b')
    (hK' : bp'.K = bp.K := by rfl) (hq : bp'.q = bp.q := by rfl)
    (hhd : bp'.head = bp.head := by rfl) (hab : bp'.actBlk = bp.actBlk := by rfl)
    (hsl : bp'.slabOf = bp.slabOf := by rfl) (htb : bp'.tbPhysBlk = bp.tbPhysBlk := by rfl)
    (htr : bp'.tailRing = (demoteStepBase bp b).tailRing := by rfl)
    (htsa : bp'.topSwapAct = bp.topSwapAct := by rfl)
    (htss : bp'.topSwapSrc = bp.topSwapSrc := by rfl)
    (htsd : bp'.topSwapDst = bp.topSwapDst := by rfl)
    (htsc : bp'.topSwapCur = bp.topSwapCur := by rfl) :
    ∀ b' < bp.M, ∀ loc' < bp.bktCount b', bp'.toPhys b' loc' = bp.toPhys b' loc' := by
  have hs := hv.demote_step_setup hb hc_gt
  set cur := bp.actCode b - bp.K
  set cur' := cur - 1
  have heff' : ∀ P o, bp'.effBlk P o = bp.effBlk P o := fun P o => by
    unfold effBlk
    rw [htsa, htsc, htss, htsd]
  have hpot' : ∀ t, bp'.physOfTail t = bp.physOfTail t := fun t => by
    unfold physOfTail
    rw [htb, hK', heff']
  intro b' _ loc' hloc'
  unfold toPhys
  dsimp only
  rw [hq, hK', hsl, hab, hhd, htr, heff', hpot']
  dsimp only [demoteStepBase, bindTailSlot]
  by_cases hslab : loc' < bp.q b' * bp.K
  · rw [ite_eq_left hslab, ite_eq_left hslab]
  · rw [ite_eq_right hslab, ite_eq_right hslab]
    set k := loc' - bp.q b' * bp.K
    by_cases hbe : b' = b
    · obtain rfl := hbe
      rw [hac_b, hs.actCur]
      by_cases hk1 : k < cur'
      · rw [ite_eq_left hk1, ite_eq_left (by omega : k < cur), heff']
      · by_cases hk2 : k = cur'
        · rw [hk2, ite_eq_right (by omega), ite_eq_left (by omega : cur' < cur),
            Function.update_self, Function.update_self]
          unfold physOfTail
          rw [Nat.mul_add_div_of_lt _ hs.cur'_lt_K, Nat.mul_add_mod_of_lt hs.cur'_lt_K,
            hs.tbPhysBlk]
        · have hne : (bp.head b' + k) % (6 * bp.K) ≠ (bp.head b' + cur') % (6 * bp.K) :=
            fun he => by
              have hk_r : k < bp.r b' := by
                unfold bktCount at hloc'
                omega
              have h1 := mod_inj_of_range (Nat.le_add_right _ _)
                (Nat.add_lt_add_left (hk_r.trans hs.r_lt) _) (Nat.le_add_right _ _)
                (Nat.add_lt_add_left (hs.cur'_lt_r.trans hs.r_lt) _) he
              omega
          rw [ite_eq_right hk1, ite_eq_right (by omega : ¬(k < cur)),
            Function.update_update_apply_of_ne (fun h => hne h.2)]
    · rw [hac_ne b' hbe]
      by_cases hact : k < bp.actCur b'
      · rw [ite_eq_left hact, ite_eq_left hact, heff']
      · rw [ite_eq_right hact, ite_eq_right hact,
          Function.update_update_apply_of_ne (fun h => hbe h.1)]

private theorem CoreValid.demote_step_spec.{u} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc_gt : bp.K < bp.actCode b) :
    StepPreserves.{u} bp (bp.actStepOne b).1 (bp.actStepOne b).2 := by
  have hc0 : bp.actCode b ≠ 0 := by omega
  set P₀ := bp.actBlk b
  obtain ⟨hq_le, hr_lt, hhd_lt, hc_le, hcur_le_r⟩ := hv.bkt_bounds b hb
  have hs := hv.demote_step_setup hb hc_gt
  unfold actStepOne
  rw [ite_eq_right hc0, ite_eq_right (not_le.mpr hc_gt)]
  dsimp only
  by_cases h1 : 1 < bp.actCode b - bp.K
  -- Mid-demotion branch: decrement `actCode b` while keeping `P₀` tagged active (`2`).
  · rw [ite_eq_left h1]
    dsimp only
    set bp' : BlockPoolState := { bp.demoteStepBase b with
      actCode := Function.update (bp.demoteStepBase b).actCode b (bp.actCode b - 1) }
    have hK' : bp'.K = bp.K := rfl
    have hc'_b : bp'.actCode b = bp.actCode b - 1 := Function.update_self ..
    have hcne : ∀ b' ≠ b, bp'.actCur b' = bp.actCur b' :=
      fun _ h => actCur_of_eq rfl (Function.update_of_ne h ..)
    have hcb : bp'.actCur b = bp.actCode b - bp.K - 1 := by
      rw [actCur_of_val hc'_b, hK', ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
    obtain ⟨ha_f, ha_b⟩ := hv.retag_act_same bp' hc0 (by omega)
      (fun _ h => Function.update_of_ne h ..)
    exact PureStepPreserves.toStepPreserves
      { coreValid :=
          { hv with
            act_fwd := ha_f
            act_bwd := ha_b
            tbAlloc := { hv.tbAlloc with }
            bkt_bounds := hv.bkt_bounds_of_single_bkt bp'
              ⟨hq_le, hr_lt, hhd_lt,
                by
                  change bp'.actCode b ≤ 2 * bp.K
                  omega,
                by
                  rw [hcb]
                  rw [hs.actCur] at hcur_le_r
                  exact (Nat.sub_le ..).trans hcur_le_r⟩
              (fun _ h => Function.update_of_ne h ..)
            tail_fwd := hv.demote_tail_fwd hb hc_gt hcb hcne (fun _ _ => rfl) (fun _ _ => rfl)
              (Or.inr ⟨hs.blkTag, hs.blkMeta1⟩)
            tail_bwd := hv.demote_tail_bwd hb hc_gt hcb hcne (fun _ _ => rfl) (fun _ _ => rfl)
              (Or.inr ⟨hs.blkTag, hs.blkMeta1⟩) }
        nSide := rfl
        bktCount := fun _ => rfl
        toPhys := hv.demote_toPhys hb hc_gt hcb hcne }
  -- Final demotion branch: clear `actCode b` to `0` and push `P₀` onto `unresStack`.
  · rw [ite_eq_right h1]
    dsimp only
    set bp' : BlockPoolState := { (bp.demoteStepBase b).unresPush P₀ with
      actCode := Function.update ((bp.demoteStepBase b).unresPush P₀).actCode b 0 }
    have hc'_b : bp'.actCode b = 0 := Function.update_self ..
    have hcne : ∀ b' ≠ b, bp'.actCur b' = bp.actCur b' :=
      fun _ h => actCur_of_eq rfl (Function.update_of_ne h ..)
    have hcb : bp'.actCur b = bp.actCode b - bp.K - 1 := by
      rw [actCur_of_val hc'_b, ite_eq_left rfl]
      omega
    have htP : bp'.blkTag P₀ = 0 := Function.update_self ..
    have htne : ∀ P ≠ P₀, bp'.blkTag P = bp.blkTag P := fun _ h => Function.update_of_ne h ..
    have hmne : ∀ P ≠ P₀, bp'.blkMeta1 P = bp.blkMeta1 P := fun _ h => Function.update_of_ne h ..
    have hnot_u : ¬(P₀ < bp.bFull ∧ bp.blkTag P₀ = 0) := fun ⟨_, h⟩ => by
      rw [hs.blkTag] at h
      omega
    obtain ⟨hu_f, hu_b⟩ := hv.unresPush_unres (bp' := bp') (P_add := P₀)
      hnot_u rfl rfl (fun _ _ _ => rfl)
      (retag_dom_add (bnd := fun s P => P < s.bFull) (pred := fun t => t = 0)
        (fun _ => Iff.rfl) ⟨hs.blk_lt, htP⟩ htne)
    obtain ⟨hs_f, hs_b⟩ := hv.retag_preserves_slab bp' (P₀ := P₀) (hs.blkTag ▸ by decide)
      (htP ▸ by decide) htne fun P _ ht1 => hmne P fun h => by
        rw [h, hs.blkTag] at ht1
        omega
    obtain ⟨ha_f, ha_b⟩ := hv.retag_act_remove bp' hb hc0 hc'_b
      (fun _ h => Function.update_of_ne h ..) (htP ▸ by decide) htne hmne
    obtain ⟨hbt_lt, hbt_top⟩ := hv.blkTag_lt_top_of_retag bp' hs.blk_lt (htP ▸ by decide) htne
    exact PureStepPreserves.toStepPreserves
      { coreValid :=
          { hv with
            blkTag_lt := hbt_lt, blkTag_top := hbt_top, unres_fwd := hu_f, unres_bwd := hu_b,
            slab_fwd := hs_f, slab_bwd := hs_b, act_fwd := ha_f, act_bwd := ha_b,
            bkt_bounds := hv.bkt_bounds_of_single_bkt bp'
              ⟨hq_le, hr_lt, hhd_lt, hc'_b ▸ Nat.zero_le _, by
                rw [hcb]
                omega⟩
              (fun _ h => Function.update_of_ne h ..),
            tbAlloc := hv.tb_inv_of_same_tag02 (bp' := bp') rfl rfl rfl rfl rfl rfl rfl fun P _ =>
              if hPe : P = P₀ then by
                subst hPe
                exact ⟨fun _ => Or.inr hs.blkTag, fun _ => Or.inl htP⟩
              else by rw [htne P hPe],
            topSwap_valid := hv.retag_preserves_topSwap bp' (P₀ := P₀) (hs.blkTag ▸ by decide) htne,
            tail_fwd := hv.demote_tail_fwd hb hc_gt hcb hcne htne hmne (Or.inl htP),
            tail_bwd := hv.demote_tail_bwd hb hc_gt hcb hcne htne hmne (Or.inl ⟨htP, by omega⟩) }
        nSide := rfl
        bktCount := fun _ => rfl
        toPhys := hv.demote_toPhys hb hc_gt hcb hcne }

end DemoteStep

section ActStepMain

variable {bp : BlockPoolState}

private theorem CoreValid.promote_step_spec.{u} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b ≠ 0) (hcK : bp.actCode b ≤ bp.K)
    (hprom_q : bp.actCode b = bp.K → bp.q b < bp.maxSlabs) :
    StepPreserves.{u} bp (bp.actStepOne b).1 (bp.actStepOne b).2 := by
  unfold actStepOne
  rw [ite_eq_right hc0, ite_eq_left hcK]
  set cur := bp.actCode b - 1
  have hcur_eq : bp.actCur b = cur := by
    rw [actCur_of_val rfl, ite_eq_right hc0, ite_eq_left hcK]
  by_cases hr_le : bp.r b ≤ cur
  · rw [ite_eq_left hr_le]
    exact .refl hv
  · rw [ite_eq_right hr_le]
    dsimp only
    -- Swap tail coordinates `t_cur` and `t_act` so item `cur` lands in `actBlk b` at offset `cur`.
    have hcur_r : cur < bp.r b := Nat.lt_of_not_le hr_le
    obtain ⟨hP_lt, hP_tag, hP_m1⟩ := hv.act_fwd b hb hc0
    set t_cur := bp.tailRing b ((bp.head b + cur) % (6 * bp.K))
    set t_act := bp.blkMeta2 (bp.actBlk b) * bp.K + cur
    have hl_cur : bp.LiveTail t_cur := ⟨b, hb, cur, hcur_eq.le, hcur_r, rfl⟩
    have hl_act : bp.LiveTail t_act := by
      obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hv.tail_bwd (bp.actBlk b) hP_lt.le cur (by omega)
        (Or.inl hP_lt) (Or.inr ⟨hP_tag, by rw [hP_m1, hcur_eq]⟩)
      exact ⟨_, hbo, _, hge, hlt', by rwa [add_circOffset_mod hrko]⟩
    obtain ⟨hv₁, htr_live, _, _⟩ := hv.swapTailCoords_coreValid hl_cur hl_act
    have hsw_spec := hv.swapTailCoords_spec hl_cur hl_act
    have huf := bp.swapTailCoords_unchanged t_cur t_act
    rcases hsw : bp.swapTailCoords t_cur t_act with ⟨bp₁, osw⟩
    rw [hsw] at hv₁ htr_live hsw_spec huf
    obtain ⟨_, hsw_lt, harr₁⟩ := hsw_spec
    have htr_cur : bp₁.tailRing b ((bp₁.head b + (bp₁.actCode b - 1)) % (6 * bp₁.K)) =
        bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + (bp₁.actCode b - 1) := by
      rw [huf.head, huf.actCode, huf.K, huf.blkMeta2, huf.actBlk]
      simpa only [t_cur, Equiv.swap_apply_left] using htr_live b hb cur hcur_eq.le hcur_r
    have hbc₁ : ∀ b', bp₁.bktCount b' = bp.bktCount b' := fun _ => by
      unfold bktCount
      rw [huf.q, huf.K, huf.r]
    by_cases hmid : cur + 1 < bp.K
    -- Mid-promotion: advance `actCode b` by `1` (`promoteMidState`).
    · rw [ite_eq_left hmid]
      dsimp only
      have hc0₁ : bp₁.actCode b ≠ 0 := huf.actCode.symm ▸ hc0
      have hcK₁ : bp₁.actCode b < bp₁.K := by
        rw [huf.actCode, huf.K]
        omega
      have hcur_r₁ : bp₁.actCode b - 1 < bp₁.r b := by
        rw [huf.actCode, huf.r]
        exact hcur_r
      exact
        { coreValid := hv₁.promote_mid_coreValid (huf.M.symm ▸ hb) hc0₁ hcK₁ hcur_r₁ htr_cur
          nSide := huf.nSide
          bktCount := hbc₁
          swap_lt := hsw_lt
          toPhys_applySwaps := fun arr b' loc' hb' hloc' =>
            (congrArg _ (hv₁.promote_mid_toPhys (huf.M.symm ▸ hb) hc0₁ hcK₁ htr_cur b' loc')).trans
              (harr₁ arr b' loc' hb' hloc') }
    -- Final promotion tick (`cur + 1 = K`): commit `actBlk b` as a full pure slab.
    · rw [ite_eq_right hmid]
      dsimp only
      have hc_eq : bp.actCode b = bp.K := by omega
      have hcK₁ : bp₁.actCode b = bp₁.K := by rw [huf.actCode, huf.K, hc_eq]
      have hr₁_gt : bp₁.K - 1 < bp₁.r b := by
        rw [huf.K, huf.r]
        omega
      have htr_K : bp₁.tailRing b ((bp₁.head b + (bp₁.K - 1)) % (6 * bp₁.K)) =
          bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + (bp₁.K - 1) := by
        rwa [hcK₁] at htr_cur
      have hbc' : ∀ b', (promoteCommitState bp₁ b).bktCount b' = bp₁.bktCount b' := fun b' => by
        unfold bktCount
        dsimp only [promoteCommitState, freeTb]
        by_cases he : b' = b
        · obtain rfl := he
          rw [Function.update_self, Function.update_self, Nat.add_one_mul]
          omega
        · rw [Function.update_of_ne he, Function.update_of_ne he]
      have hq_lt₁ : bp₁.q b < bp₁.maxSlabs := by
        rw [huf.q, huf.maxSlabs]
        exact hprom_q hc_eq
      exact
        { coreValid := hv₁.promote_commit_coreValid (huf.M.symm ▸ hb) hcK₁ hr₁_gt hq_lt₁ htr_K
          nSide := huf.nSide
          bktCount := fun b' => (hbc' b').trans (hbc₁ b')
          swap_lt := hsw_lt
          toPhys_applySwaps := fun arr b' loc' hb' hloc' =>
            (congrArg _ (hv₁.promote_commit_toPhys (huf.M.symm ▸ hb) hcK₁ htr_K b' loc')).trans
              (harr₁ arr b' loc' hb' hloc') }

/-- `actStepOne` preserves `CoreValid`, `nSide`, `bktCount`, swap index bounds `< nSide`, and
every live `(b', loc')` lookup across `applySwaps osw.toList`. -/
theorem CoreValid.actStepOne_spec.{u} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hprom_q : bp.actCode b = bp.K → bp.q b < bp.maxSlabs) :
    StepPreserves.{u} bp (bp.actStepOne b).1 (bp.actStepOne b).2 := by
  by_cases hc0 : bp.actCode b = 0
  · unfold actStepOne
    rw [ite_eq_left hc0]
    exact .refl hv
  · by_cases hcK : bp.actCode b ≤ bp.K
    · exact hv.promote_step_spec hb hc0 hcK hprom_q
    · exact hv.demote_step_spec hb (lt_of_not_ge hcK)

end ActStepMain

end BlockPoolState

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
