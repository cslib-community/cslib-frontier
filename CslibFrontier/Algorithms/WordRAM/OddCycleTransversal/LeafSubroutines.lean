/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.CompressProg
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith

/-!
# Functional specifications for the compression-leaf subroutines

This module certifies each step invoked inside `leafProg` (`buildWProg`, `unpackGuessProg`,
`checkProperProg`, `buildTerminalsProg`, `countDelProg`, `commitLeafProg`). It does not depend on
`MinSep` or `Validity`, so all three verification modules build in parallel.

## Main definitions

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.WListSpec`: compacted candidate-set invariant.
* `Cslib.Algorithms.WordRAM.OddCycleTransversal.delSet`,
  `Cslib.Algorithms.WordRAM.OddCycleTransversal.guessCol`: decoded deletion set and colouring.

## Main results

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.buildWProg_spec`,
  `Cslib.Algorithms.WordRAM.OddCycleTransversal.unpackGuessProg_spec`,
  `Cslib.Algorithms.WordRAM.OddCycleTransversal.checkProperProg_spec`,
  `Cslib.Algorithms.WordRAM.OddCycleTransversal.buildTerminalsProg_spec`,
  `Cslib.Algorithms.WordRAM.OddCycleTransversal.countDelProg_spec`,
  `Cslib.Algorithms.WordRAM.OddCycleTransversal.commitLeafProg_spec`: functional specifications of
  the compression-leaf subroutines.
-/

public section

namespace Cslib.Algorithms.WordRAM.OddCycleTransversal

open SimpleGraph SimpleGraph.OddCycleTransversal
open Cslib.Algorithms.Lean.IterativeCompression
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

attribute [local wram_arith] octWorkspace splitCount sepBase colBase wBase wListBase digitBase
  guessBase keepBase flipBase flowBase distBase parBase sepOutBase

/-! ### Compression leaf, base-3 odometer, and iterative compression correctness -/

/-- Invariant relating indicator array `wBase` to the sorted compacted list `wListBase`. -/
structure WListSpec {n : ℕ} (Wset : Finset (Fin n)) (L : ℕ) (s : Memory.State) : Prop where
  /-- Compacted list length equals `Wset.card`. -/
  card_eq : L = Wset.card
  /-- Indicator word at `wBase n + v.1` matches membership `v ∈ Wset`. -/
  w_mem : ∀ v : Fin n, s.mem (wBase n + v.val) = if v ∈ Wset then 1 else 0
  /-- Every `wListBase` entry is a valid vertex index `< n`. -/
  entry_lt : ∀ j < L, s.mem (wListBase n + j) < n
  /-- Every `wListBase` entry belongs to `Wset`. -/
  entry_mem : ∀ j : Fin L, ⟨s.mem (wListBase n + j.val), entry_lt j.val j.isLt⟩ ∈ Wset
  /-- Entries of `wListBase` are strictly increasing. -/
  entry_strictMono : ∀ i j, i < j → j < L → s.mem (wListBase n + i) < s.mem (wListBase n + j)
  /-- Every `w ∈ Wset` appears in `wListBase` at some index `j : Fin L`. -/
  mem_iff_exists : ∀ w : Fin n, w ∈ Wset ↔ ∃ j : Fin L, s.mem (wListBase n + j.val) = w.val

theorem WListSpec.congr {n : ℕ} {Wset : Finset (Fin n)} {L : ℕ} {s₁ s₂ : Memory.State}
    (hW : WListSpec Wset L s₁)
    (heq : ∀ a, wBase n ≤ a → a < digitBase n → s₂.mem a = s₁.mem a) :
    WListSpec Wset L s₂ := by
  have hL_le : L ≤ n := hW.card_eq ▸ Wset.card_le_univ.trans (by simp)
  have hw_eq : ∀ v : Fin n, s₂.mem (wBase n + v.val) = s₁.mem (wBase n + v.val) :=
    fun v => heq _ (by wram_omega) (by wram_omega)
  have hwl_eq : ∀ j < L, s₂.mem (wListBase n + j) = s₁.mem (wListBase n + j) :=
    fun j hj => heq _ (by wram_omega) (by wram_omega)
  refine ⟨hW.card_eq, fun v => (hw_eq v).trans (hW.w_mem v),
    fun j hj => (hwl_eq j hj).symm ▸ hW.entry_lt j hj,
    fun j => by convert hW.entry_mem j using 1; exact Fin.ext (hwl_eq j.val j.isLt),
    fun i j hij hj => by
      rw [hwl_eq i (hij.trans hj), hwl_eq j hj]; exact hW.entry_strictMono i j hij hj,
    fun w => ?_⟩
  rw [hW.mem_iff_exists]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, (hwl_eq j.val j.isLt).trans hj⟩,
    fun ⟨j, hj⟩ => ⟨j, (hwl_eq j.val j.isLt).symm.trans hj⟩⟩

theorem WListSpec.card_le_n {n : ℕ} {Wset : Finset (Fin n)} {L : ℕ} {s : Memory.State}
    (hW : WListSpec Wset L s) : L ≤ n :=
  hW.card_eq ▸ Wset.card_le_univ.trans (by simp)

private theorem WListSpec.entry_inj {n : ℕ} {Wset : Finset (Fin n)} {L : ℕ} {s : Memory.State}
    (hW : WListSpec Wset L s) {i j : Fin L}
    (h : s.mem (wListBase n + i.val) = s.mem (wListBase n + j.val)) : i = j := by
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact absurd h (ne_of_lt (hW.entry_strictMono i.val j.val hlt j.isLt))
  · exact Fin.ext heq
  · exact absurd h.symm (ne_of_lt (hW.entry_strictMono j.val i.val hgt i.isLt))

private theorem exists_fin_lt_succ {n k : ℕ} (hk : k < n) {P : Fin n → Prop} :
    (∃ v : Fin n, v.val < k + 1 ∧ P v) ↔ (∃ v : Fin n, v.val < k ∧ P v) ∨ P ⟨k, hk⟩ :=
  ⟨fun ⟨v, hv, hp⟩ => (Nat.lt_succ_iff_lt_or_eq.mp hv).elim
      (fun hlt => Or.inl ⟨v, hlt, hp⟩) (fun heq => Or.inr ((Fin.ext heq : v = ⟨k, hk⟩) ▸ hp)),
   fun h => h.elim (fun ⟨v, hv, hp⟩ => ⟨v, by omega, hp⟩)
      fun hp => ⟨⟨k, hk⟩, Nat.lt_succ_self k, hp⟩⟩

private theorem preservesAt_buildWProg {a : ℕ} {d : ℕ × ℕ} (ha : a < wBase d.1) :
    PreservesAt a (buildWProg d) := by
  unfold buildWProg
  refine preservesAt_bind (preservesAt_copyRange (Or.inl ha)) fun _ =>
    preservesAt_bind (preservesAt_write _ (by omega)) fun _ =>
    preservesAt_bind (preservesAt_iterate (fun vL => ?_) _ _) fun _ => preservesAt_pure _ _
  unfold buildWListStep
  refine preservesAt_bind (preservesAt_read _ _) fun _ =>
    preservesAt_ite _ ?_ (preservesAt_pure _ _)
  exact preservesAt_bind (preservesAt_write _ (by wram_omega)) fun _ => preservesAt_pure _ _

/-- `buildWProg` forms `W = S ∪ {m}` and compacts it into `wListBase` satisfying `WListSpec`. -/
theorem buildWProg_spec {n m : ℕ} (hm : m < n) {s : Memory.State}
    (hsep01 : ∀ v : Fin n, s.mem (sepBase n + v.val) ≤ 1) :
    let S : Finset (Fin n) := Finset.univ.filter fun v => s.mem (sepBase n + v.val) = 1
    let Wset : Finset (Fin n) := insert ⟨m, hm⟩ S
    let L := (Memory.spec 0).clientResult s (buildWProg (n, m))
    let t := (Memory.spec 0).clientState s (buildWProg (n, m))
    (∀ a < wBase n, t.mem a = s.mem a) ∧ WListSpec Wset L t := by
  intro S Wset L t
  refine ⟨fun a ha => preservesAt_buildWProg ha s, ?_⟩
  set s1 := (Memory.spec 0).clientState s (copyRange ((sepBase n, wBase n), n))
  have hs1 := copyRange_spec (srcB := sepBase n) (dstB := wBase n) (len := n) (by wram_omega) s
  set s2 : Memory.State := ⟨Function.update s1.mem (wBase n + m) 1, s1.frontier⟩
  have hs2_w : ∀ v : Fin n, s2.mem (wBase n + v.val) = if v ∈ Wset then 1 else 0 := fun v => by
    dsimp only [s2]
    by_cases hvm : v.val = m
    · have hvW : v ∈ Wset := (Fin.ext hvm : v = ⟨m, hm⟩) ▸ Finset.mem_insert_self _ _
      rw [hvm, Function.update_self, ite_eq_left hvW]
    · have hne : v ≠ ⟨m, hm⟩ := fun h => hvm (congrArg Fin.val h)
      rw [Function.update_of_ne (by omega), hs1.1 v.val v.isLt]
      have hmemW : v ∈ Wset ↔ s.mem (sepBase n + v.val) = 1 := by simp [Wset, S, hne]
      have := hsep01 v
      by_cases h1 : s.mem (sepBase n + v.val) = 1
      · rw [h1, ite_eq_left (hmemW.mpr h1)]
      · rw [ite_eq_right (fun h => h1 (hmemW.mp h))]; omega
  obtain ⟨_, hlow_end, hcard_end, hlt_mem_end, hmono_end, hex_end⟩ :=
    iterate_fst_inv buildWListStep n n 0
      (fun k len st =>
        (∀ a < wListBase n, st.mem a = s2.mem a) ∧
        len = (Wset.filter fun w => w.val < k).card ∧
        (∀ j < len, st.mem (wListBase n + j) < k ∧
          ∃ w ∈ Wset, st.mem (wListBase n + j) = w.val) ∧
        (∀ i j, i < j → j < len → st.mem (wListBase n + i) < st.mem (wListBase n + j)) ∧
        (∀ w : Fin n, w.val < k → w ∈ Wset → ∃ j < len, st.mem (wListBase n + j) = w.val))
      (fun k hk len st ⟨hlow, hcard, hlt_mem, hmono, hex⟩ => by
        let vFin : Fin n := ⟨k, hk⟩
        have hwv : st.mem (wBase n + k) = if vFin ∈ Wset then 1 else 0 :=
          (hlow _ (by wram_omega)).trans (hs2_w vFin)
        unfold buildWListStep
        dsimp only [LoopAccArgs.idx, LoopAccArgs.acc]
        rw [clientResult_bind_read, clientState_bind_read, hwv]
        by_cases hvW : vFin ∈ Wset
        · rw [ite_eq_left hvW, ite_eq_left rfl, clientResult_bind_write, clientState_bind_write,
            clientResult_pure, clientState_pure]
          dsimp only
          refine ⟨rfl, fun a ha => (Function.update_of_ne (by omega) _ _).trans (hlow a ha),
            by rw [card_filter_val_lt_succ hk, ite_eq_left hvW, hcard],
            fun j hj => ?_, fun i j hij hj => ?_,
            (forall_fin_lt_succ hk).mpr ⟨fun w hw hwW => ?_,
              fun _ => ⟨len, Nat.lt_succ_self len, by simp⟩⟩⟩
          · by_cases hjL : j = len
            · subst hjL; exact ⟨by simp, vFin, hvW, by simp [vFin]⟩
            · obtain ⟨hlt, w, hwW, hweq⟩ := hlt_mem j (by omega)
              exact ⟨by rw [Function.update_of_ne (by omega)]; omega,
                w, hwW, (Function.update_of_ne (by omega) _ _).trans hweq⟩
          · rw [Function.update_of_ne (by omega)]
            by_cases hjL : j = len
            · subst hjL; rw [Function.update_self]; exact (hlt_mem i hij).1
            · rw [Function.update_of_ne (by omega)]; exact hmono i j hij (by omega)
          · obtain ⟨j, hj, hjw⟩ := hex w hw hwW
            exact ⟨j, by omega, (Function.update_of_ne (by omega) _ _).trans hjw⟩
        · rw [ite_eq_right hvW, ite_eq_right (by decide : ¬ (0 = 1)), clientResult_pure,
            clientState_pure]
          exact ⟨rfl, hlow, by rw [card_filter_val_lt_succ hk, ite_eq_right hvW, add_zero, hcard],
            fun j hj => ⟨(hlt_mem j hj).1.trans (Nat.lt_succ_self k), (hlt_mem j hj).2⟩, hmono,
            (forall_fin_lt_succ hk).mpr ⟨hex, fun h => absurd h hvW⟩⟩)
      ⟨fun _ _ => rfl, by simp, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  dsimp only [L, t, buildWProg]
  rw [clientResult_bind, clientResult_bind_write, clientResult_bind, clientResult_pure,
    clientState_bind, clientState_bind_write, clientState_bind, clientState_pure]
  rw [Finset.filter_eq_self.mpr fun w _ => w.isLt] at hcard_end
  refine ⟨hcard_end, fun v => (hlow_end _ (by wram_omega)).trans (hs2_w v),
    fun j hj => (hlt_mem_end j hj).1, fun j => ?_, hmono_end,
    fun w => ⟨fun hw => ?_, fun ⟨j, hj⟩ => ?_⟩⟩
  · obtain ⟨w, hwW, hweq⟩ := (hlt_mem_end j.val j.isLt).2
    exact (Fin.ext hweq : (⟨_, _⟩ : Fin n) = w).symm ▸ hwW
  · obtain ⟨j, hj, hjw⟩ := hex_end w w.isLt hw; exact ⟨⟨j, hj⟩, hjw⟩
  · obtain ⟨w', hw'W, hw'eq⟩ := (hlt_mem_end j.val j.isLt).2
    exact (Fin.ext (hj.symm.trans hw'eq) : w = w').symm ▸ hw'W

/-- Deleted subset `D ⊆ W` encoded by the unpacked guess digits. -/
@[expose] def delSet {n : ℕ} (Wset : Finset (Fin n)) (s : Memory.State) : Finset (Fin n) :=
  Wset.filter fun w => s.mem (guessBase n + w.val) = 0

/-- Candidate `Bool` colouring encoded by the unpacked guess digits on `W \ D`. -/
@[expose] def guessCol (n : ℕ) (s : Memory.State) (w : Fin n) : Bool :=
  s.mem (guessBase n + w.val) == 2

/-- `delSet` depends only on `guessBase n + w.val` for `w ∈ Wset`. -/
theorem delSet_congr {n : ℕ} {Wset : Finset (Fin n)} {s₁ s₂ : Memory.State}
    (h : ∀ w ∈ Wset, s₁.mem (guessBase n + w.val) = s₂.mem (guessBase n + w.val)) :
    delSet Wset s₁ = delSet Wset s₂ := by
  ext w; simp only [delSet, Finset.mem_filter]; exact and_congr_right fun hw => by rw [h w hw]

/-- `guessCol` depends only on `guessBase n + w.val`. -/
theorem guessCol_congr {n : ℕ} {s₁ s₂ : Memory.State}
    (h : ∀ w : Fin n, s₁.mem (guessBase n + w.val) = s₂.mem (guessBase n + w.val)) :
    guessCol n s₁ = guessCol n s₂ :=
  funext fun w => by unfold guessCol; rw [h w]

private theorem digit_pos_iff_notMem_delSet {n L : ℕ} {Wset : Finset (Fin n)} {s : Memory.State}
    (hW : WListSpec Wset L s)
    (hg_eq : ∀ j : Fin L,
      s.mem (guessBase n + s.mem (wListBase n + j.val)) = s.mem (digitBase n + j.val))
    (j : Fin L) :
    0 < s.mem (digitBase n + j.val) ↔
      (⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩ : Fin n) ∉ delSet Wset s := by
  simp only [delSet, Finset.mem_filter, hW.entry_mem j, true_and, hg_eq j]
  omega

theorem unpackGuessProg_spec {n L : ℕ} {Wset : Finset (Fin n)} {s : Memory.State}
    (hW : WListSpec Wset L s) (hdig : ∀ j < L, s.mem (digitBase n + j) ≤ 2) :
    let t := (Memory.spec 0).clientState s (unpackGuessProg (n, L))
    (∀ a < guessBase n, t.mem a = s.mem a) ∧
      (∀ j : Fin L, t.mem (guessBase n + s.mem (wListBase n + j.val)) =
          s.mem (digitBase n + j.val)) ∧
      (∀ v : Fin n, v ∉ Wset → t.mem (guessBase n + v.val) = 0) ∧
      (∀ v : Fin n, t.mem (guessBase n + v.val) ≤ 2) := by
  intro t
  refine ⟨fun a ha => preservesAt_unpackGuessProg ha s, ?_⟩
  set s1 := (Memory.spec 0).clientState s (fillConstProg (guessBase n) 0 n)
  have hs1 := fillConstProg_state (guessBase n) 0 n s
  obtain ⟨_, _, hset_end, hzero_end, hle2_end⟩ := iterate_nat_inv unpackStep n L
    (fun j st =>
      (∀ a < guessBase n, st.mem a = s.mem a) ∧
      (∀ i : Fin L, i.val < j →
        st.mem (guessBase n + s.mem (wListBase n + i.val)) = s.mem (digitBase n + i.val)) ∧
      (∀ v : Fin n, (∀ i : Fin L, i.val < j → s.mem (wListBase n + i.val) ≠ v.val) →
        st.mem (guessBase n + v.val) = 0) ∧
      (∀ v : Fin n, st.mem (guessBase n + v.val) ≤ 2))
    (fun j hj st ⟨hst_low, hset, hzero, hle2⟩ => by
      have hL_le := hW.card_le_n
      unfold unpackStep
      rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
        clientState_bind_read, hst_low _ (by wram_omega), hst_low _ (by wram_omega),
        ite_eq_left ⟨hW.entry_lt j hj, hdig j hj⟩, clientResult_bind_write, clientState_bind_write,
        clientResult_pure, clientState_pure]
      dsimp only
      refine ⟨rfl, fun a ha => (Function.update_of_ne (by omega) _ _).trans (hst_low a ha),
        (forall_fin_lt_succ hj).mpr ⟨fun i hi => ?_, by simp⟩,
        fun v hv => ?_, fun v => ?_⟩
      · have hne : s.mem (wListBase n + i.val) ≠ s.mem (wListBase n + j) :=
          fun h => hi.ne (congrArg Fin.val (hW.entry_inj (j := ⟨j, hj⟩) h))
        exact (Function.update_of_ne (by omega) _ _).trans (hset i hi)
      · have hne : s.mem (wListBase n + j) ≠ v.val := hv ⟨j, hj⟩ (Nat.lt_succ_self j)
        exact (Function.update_of_ne (by omega) _ _).trans (hzero v fun i hi => hv i (by omega))
      · by_cases hv_eq : v.val = s.mem (wListBase n + j)
        · rw [hv_eq, Function.update_self]; exact hdig j hj
        · rw [Function.update_of_ne (by omega)]; exact hle2 v)
    ⟨fun a ha => hs1.2 a (Or.inl ha), fun _ h => absurd h (Nat.not_lt_zero _),
      fun v _ => hs1.1 v.val v.isLt, fun v => by rw [hs1.1 v.val v.isLt]; decide⟩
  have ht_eq : t = (Memory.spec 0).clientState s1 (iterate unpackStep n L 0) := by
    change (Memory.spec 0).clientState s (unpackGuessProg (n, L)) = _
    unfold unpackGuessProg; dsimp only
    rw [clientState_bind, clientState_bind, clientState_pure]
  rw [ht_eq]
  exact ⟨fun j => hset_end j j.isLt,
    fun v hv => hzero_end v fun i _ h => hv ((hW.mem_iff_exists v).mpr ⟨i, h⟩), hle2_end⟩

theorem checkProperProg_spec {n m L : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Wset : Finset (Fin n)} {s : Memory.State} (hG : MatrixLoaded G s)
    (hW : WListSpec Wset L s)
    (hg_eq : ∀ j : Fin L,
      s.mem (guessBase n + s.mem (wListBase n + j.val)) = s.mem (digitBase n + j.val))
    (hg_le : ∀ v : Fin n, s.mem (guessBase n + v.val) ≤ 2) :
    (Memory.spec 0).clientResult s (checkProperProg ((n, m), L)) =
      if ∀ u ∈ Wset, ∀ v ∈ Wset, (prefixGraph G m).Adj u v →
          u ∉ delSet Wset s → v ∉ delSet Wset s → guessCol n s u ≠ guessCol n s v
      then 1 else 0 := by
  let BadPair (i j : Fin L) : Prop :=
    let u : Fin n := ⟨s.mem (wListBase n + i.val), hW.entry_lt i.val i.isLt⟩
    let v : Fin n := ⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩
    0 < s.mem (digitBase n + i.val) ∧ 0 < s.mem (digitBase n + j.val) ∧
      s.mem (digitBase n + i.val) = s.mem (digitBase n + j.val) ∧ (prefixGraph G m).Adj u v
  unfold checkProperProg
  rw [clientResult_bind_read, clientResult_bind, clientResult_pure]
  obtain ⟨_, _, hok_fin⟩ := iterate_fst_inv properOuterStep ((n, m), L) L 1
    (fun k ok st => st = s ∧
      ok = if ∀ i : Fin L, i.val < k → ∀ j : Fin L, ¬ BadPair i j then 1 else 0)
    (fun k hk ok st ⟨hst, hok_eq⟩ => by
      subst st
      let iFin : Fin L := ⟨k, hk⟩
      let uFin : Fin n := ⟨s.mem (wListBase n + k), hW.entry_lt k hk⟩
      unfold properOuterStep
      dsimp only [ProperOuterArgs.n, ProperOuterArgs.m, ProperOuterArgs.L,
        ProperOuterArgs.i, ProperOuterArgs.ok]
      rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
        clientState_bind_read]
      by_cases hdu : 0 < s.mem (digitBase n + k)
      · rw [ite_eq_left ⟨uFin.isLt, hdu⟩, clientResult_bind, clientResult_pure,
          clientState_bind, clientState_pure]
        obtain ⟨_, hst_in, hjok_end⟩ := iterate_fst_inv properInnerStep
          (((n, m), s.mem (wListBase n + k)), s.mem (digitBase n + k)) L ok
          (fun l ok' st' => st' = s ∧
            ok' = if (∀ i : Fin L, i.val < k → ∀ j : Fin L, ¬ BadPair i j) ∧
              (∀ j : Fin L, j.val < l → ¬ BadPair iFin j) then 1 else 0)
          (fun l hl ok' st' ⟨hst', hjok_eq⟩ => by
            subst st'
            let jFin : Fin L := ⟨l, hl⟩
            let vFin : Fin n := ⟨s.mem (wListBase n + l), hW.entry_lt l hl⟩
            have hstep : (Memory.spec 0).clientResult s
                  (properInnerStep ((((n, m), s.mem (wListBase n + k)),
                    s.mem (digitBase n + k)), (l, ok'))) =
                  (l + 1, if BadPair iFin jFin then 0 else ok') ∧
                (Memory.spec 0).clientState s
                  (properInnerStep ((((n, m), s.mem (wListBase n + k)),
                    s.mem (digitBase n + k)), (l, ok'))) = s := by
              unfold properInnerStep
              dsimp only [ProperInnerArgs.n, ProperInnerArgs.m, ProperInnerArgs.u,
                ProperInnerArgs.du, ProperInnerArgs.j, ProperInnerArgs.ok]
              rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
                clientState_bind_read]
              by_cases hcond : s.mem (wListBase n + k) < n ∧ s.mem (wListBase n + l) < n ∧
                  s.mem (wListBase n + k) < m ∧ s.mem (wListBase n + l) < m ∧
                  0 < s.mem (digitBase n + l) ∧
                  s.mem (digitBase n + k) = s.mem (digitBase n + l)
              · rw [ite_eq_left hcond, clientResult_bind_read, clientState_bind_read]
                have hmat := hG uFin vFin; dsimp only [uFin, vFin] at hmat; rw [hmat]
                by_cases hadj : G.Adj uFin vFin
                · have hbad : BadPair iFin jFin :=
                    ⟨hdu, hcond.2.2.2.2.1, hcond.2.2.2.2.2, hadj, hcond.2.2.1, hcond.2.2.2.1⟩
                  simp only [uFin, vFin] at hadj
                  simp [hadj, hbad, client_simps]
                · have hnb : ¬ BadPair iFin jFin := fun hb => hadj hb.2.2.2.1
                  simp only [uFin, vFin] at hadj
                  simp [hadj, hnb, client_simps]
              · have hnb : ¬ BadPair iFin jFin := fun hb =>
                  hcond ⟨uFin.isLt, vFin.isLt, hb.2.2.2.2.1, hb.2.2.2.2.2, hb.2.1, hb.2.2.1⟩
                simp [hcond, hnb, client_simps]
            rw [hstep.1, hstep.2]
            refine ⟨rfl, rfl, ?_⟩
            simp only [forall_fin_lt_succ hl, hjok_eq]
            by_cases hbad : BadPair iFin jFin <;> simp [jFin, hbad])
          ⟨rfl, by simp [hok_eq]⟩
        refine ⟨rfl, hst_in, ?_⟩
        rw [hjok_end]
        simp only [forall_fin_lt_succ hk, iFin, show (∀ j : Fin L, j.val < L → ¬ BadPair iFin j) ↔
          ∀ j : Fin L, ¬ BadPair iFin j from ⟨fun h j => h j j.isLt, fun h j _ => h j⟩]
      · rw [ite_eq_right fun h => hdu h.2, clientResult_pure, clientState_pure]
        refine ⟨rfl, rfl, ?_⟩
        have hnb : ∀ j : Fin L, ¬ BadPair iFin j := fun _ hb => hdu hb.1
        simp only [hok_eq, forall_fin_lt_succ hk]; simp [iFin, hnb])
    ⟨rfl, by simp⟩
  rw [hok_fin]
  congr 1
  apply propext
  constructor
  · intro hno u huW v hvW hadj huD hvD hcol_eq
    obtain ⟨i, hi⟩ := (hW.mem_iff_exists u).mp huW
    obtain ⟨j, hj⟩ := (hW.mem_iff_exists v).mp hvW
    have hui : (⟨s.mem (wListBase n + i.val), hW.entry_lt i.val i.isLt⟩ : Fin n) = u := Fin.ext hi
    have hvj : (⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩ : Fin n) = v := Fin.ext hj
    have hdi := (digit_pos_iff_notMem_delSet hW hg_eq i).mpr (hui.symm ▸ huD)
    have hdj := (digit_pos_iff_notMem_delSet hW hg_eq j).mpr (hvj.symm ▸ hvD)
    have hdu_le := hg_le u
    have hdv_le := hg_le v
    have hgu : s.mem (digitBase n + i.val) = s.mem (guessBase n + u.val) := by rw [← hg_eq i, hi]
    have hgv : s.mem (digitBase n + j.val) = s.mem (guessBase n + v.val) := by rw [← hg_eq j, hj]
    have hdeq : s.mem (digitBase n + i.val) = s.mem (digitBase n + j.val) := by
      unfold guessCol at hcol_eq
      rw [hgu, hgv]
      rcases (by omega : s.mem (guessBase n + u.val) = 1 ∨ s.mem (guessBase n + u.val) = 2)
          with h1 | h1 <;>
        rcases (by omega : s.mem (guessBase n + v.val) = 1 ∨ s.mem (guessBase n + v.val) = 2)
          with h2 | h2 <;> simp [h1, h2] at hcol_eq ⊢
    exact hno i i.isLt j ⟨hdi, hdj, hdeq, by rwa [hui, hvj]⟩
  · intro hprop i _ j ⟨hdi, hdj, hdeq, hadj⟩
    exact hprop _ (hW.entry_mem i) _ (hW.entry_mem j) hadj
      ((digit_pos_iff_notMem_delSet hW hg_eq i).mp hdi)
      ((digit_pos_iff_notMem_delSet hW hg_eq j).mp hdj)
      (by unfold guessCol; rw [hg_eq i, hg_eq j, hdeq])

theorem buildTerminalsProg_spec {n m L : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Wset : Finset (Fin n)} {s : Memory.State} (hG : MatrixLoaded G s)
    (hW : WListSpec Wset L s) (hcol01 : ∀ v : Fin n, s.mem (colBase n + v.val) ≤ 1)
    (hg_eq : ∀ j : Fin L,
      s.mem (guessBase n + s.mem (wListBase n + j.val)) = s.mem (digitBase n + j.val))
    (hg_le : ∀ v : Fin n, s.mem (guessBase n + v.val) ≤ 2) :
    let t := (Memory.spec 0).clientState s (buildTerminalsProg ((n, m), L))
    let c₀ : Fin n → Bool := fun v => s.mem (colBase n + v.val) == 1
    (∀ a < keepBase n, t.mem a = s.mem a) ∧
      (∀ v : Fin n, t.mem (keepBase n + v.val) ≤ 1 ∧
        (t.mem (keepBase n + v.val) = 1 ↔
          v ∈ keepTerminals (prefixGraph G m) (Wset : Set (Fin n))
            (delSet Wset s : Set (Fin n)) (guessCol n s) c₀)) ∧
      (∀ v : Fin n, t.mem (flipBase n + v.val) ≤ 1 ∧
        (t.mem (flipBase n + v.val) = 1 ↔
          v ∈ flipTerminals (prefixGraph G m) (Wset : Set (Fin n))
            (delSet Wset s : Set (Fin n)) (guessCol n s) c₀)) := by
  intro t c₀
  refine ⟨fun a ha => preservesAt_buildTerminalsProg ha s, ?_⟩
  set s1 := (Memory.spec 0).clientState s (fillConstProg (keepBase n) 0 n)
  have hs1 := fillConstProg_state (keepBase n) 0 n s
  set s2 := (Memory.spec 0).clientState s1 (fillConstProg (flipBase n) 0 n)
  have hs2 := fillConstProg_state (flipBase n) 0 n s1
  let termBase (b : Bool) : ℕ := if b then flipBase n else keepBase n
  let TermPred (b : Bool) (v : Fin n) : Prop :=
    v ∉ Wset ∧ ∃ u ∈ Wset, u ∉ delSet Wset s ∧ (prefixGraph G m).Adj u v ∧
      (guessCol n s u == c₀ v) = b
  let HasNbr (v : Fin n) (b : Bool) (j : ℕ) : Prop :=
    ∃ idx : Fin L, idx.val < j ∧
      let u : Fin n := ⟨s.mem (wListBase n + idx.val), hW.entry_lt idx.val idx.isLt⟩
      0 < s.mem (digitBase n + idx.val) ∧ (prefixGraph G m).Adj u v ∧
        (guessCol n s u == c₀ v) = b
  have hasNbr_L_iff (v : Fin n) (hvW : v ∉ Wset) (b : Bool) :
      HasNbr v b L ↔ TermPred b v := by
    refine ⟨fun ⟨idx, _, hpos, hadj, hcol⟩ =>
        ⟨hvW, _, hW.entry_mem idx, (digit_pos_iff_notMem_delSet hW hg_eq idx).mp hpos, hadj, hcol⟩,
      fun ⟨_, u, huW, huD, hadj, hcol⟩ => ?_⟩
    obtain ⟨idx, hidx⟩ := (hW.mem_iff_exists u).mp huW
    have hui : (⟨s.mem (wListBase n + idx.val), hW.entry_lt idx.val idx.isLt⟩ : Fin n) = u :=
      Fin.ext hidx
    exact ⟨idx, idx.isLt, (digit_pos_iff_notMem_delSet hW hg_eq idx).mpr (hui.symm ▸ huD),
      hui.symm ▸ hadj, hui.symm ▸ hcol⟩
  have hterm_zero : ∀ (x : Fin n) (b : Bool), s2.mem (termBase b + x.val) = 0 := fun x b => by
    cases b
    · exact (hs2.2 (keepBase n + x.val) (Or.inl (by wram_omega))).trans (hs1.1 x.val x.isLt)
    · exact hs2.1 x.val x.isLt
  obtain ⟨_, _, hdone_end, _⟩ := iterate_nat_inv termOuterStep ((n, m), L) n
    (fun v st =>
      (∀ a < keepBase n, st.mem a = s.mem a) ∧
      (∀ x : Fin n, x.val < v → ∀ b : Bool,
        st.mem (termBase b + x.val) ≤ 1 ∧ (st.mem (termBase b + x.val) = 1 ↔ TermPred b x)) ∧
      (∀ x : Fin n, v ≤ x.val → ∀ b : Bool, st.mem (termBase b + x.val) = 0))
    (fun v hv st ⟨hst_low, hdone, hzero⟩ => by
      let vFin : Fin n := ⟨v, hv⟩
      have hzv_W : s.mem (wBase n + v) = 0 ↔ vFin ∉ Wset := by
        rw [hW.w_mem vFin]; by_cases h : vFin ∈ Wset <;> simp [h]
      unfold termOuterStep
      dsimp only [TermOuterArgs.n, TermOuterArgs.m, TermOuterArgs.L]
      rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
        clientState_bind_read, hst_low _ (by wram_omega), hst_low _ (by wram_omega)]
      by_cases hcond : s.mem (wBase n + v) = 0 ∧ v < m
      · rw [ite_eq_left hcond, clientResult_bind, clientResult_pure,
          clientState_bind, clientState_pure]
        obtain ⟨_, hi_low_end, hi_other_end, hi_term_end⟩ := iterate_nat_inv termInnerStep
          ((n, m), (v, s.mem (colBase n + v))) L
          (fun j st' =>
            (∀ a < keepBase n, st'.mem a = s.mem a) ∧
            (∀ x : Fin n, x ≠ vFin → ∀ b : Bool,
              st'.mem (termBase b + x.val) = st.mem (termBase b + x.val)) ∧
            (∀ b : Bool, st'.mem (termBase b + v) ≤ 1 ∧
              (st'.mem (termBase b + v) = 1 ↔ HasNbr vFin b j)))
          (fun j hj st' ⟨hi_low, hi_other, hi_term⟩ => by
            let jFin : Fin L := ⟨j, hj⟩
            let uFin : Fin n := ⟨s.mem (wListBase n + j), hW.entry_lt j hj⟩
            have hL_le := hW.card_le_n
            have hnoop (hno : ¬ (0 < s.mem (digitBase n + j) ∧ (prefixGraph G m).Adj uFin vFin)) :
                ∀ b : Bool, st'.mem (termBase b + v) ≤ 1 ∧
                  (st'.mem (termBase b + v) = 1 ↔ HasNbr vFin b (j + 1)) := fun b => by
              have hiff : HasNbr vFin b (j + 1) ↔ HasNbr vFin b j := by
                simp only [HasNbr, exists_fin_lt_succ hj]
                exact or_iff_left fun h => hno ⟨h.1, h.2.1⟩
              exact ⟨(hi_term b).1, (hi_term b).2.trans hiff.symm⟩
            unfold termInnerStep
            dsimp only [TermInnerArgs.n, TermInnerArgs.m, TermInnerArgs.v, TermInnerArgs.cv]
            rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
              clientState_bind_read, hi_low _ (by wram_omega), hi_low _ (by wram_omega)]
            by_cases hicond : s.mem (wListBase n + j) < n ∧ v < n ∧
                s.mem (wListBase n + j) < m ∧ v < m ∧ 0 < s.mem (digitBase n + j)
            · rw [ite_eq_left hicond, clientResult_bind_read, clientState_bind_read,
                hi_low _ (by dsimp only [keepBase]; nlinarith [uFin.isLt, vFin.isLt])]
              have hmat := hG uFin vFin; dsimp only [uFin, vFin] at hmat; rw [hmat]
              by_cases hadj : G.Adj uFin vFin
              · have hp_adj : (prefixGraph G m).Adj uFin vFin :=
                  ⟨hadj, hicond.2.2.1, hicond.2.2.2.1⟩
                rw [ite_eq_left hadj, ite_eq_left rfl]
                have hdu_le : s.mem (digitBase n + j) ≤ 2 := hg_eq jFin ▸ hg_le uFin
                have hcv_le : s.mem (colBase n + v) ≤ 1 := hcol01 vFin
                have hcol_iff : s.mem (digitBase n + j) - 1 = s.mem (colBase n + v) ↔
                    (guessCol n s uFin == c₀ vFin) = true := by
                  unfold guessCol c₀; dsimp only [vFin]; rw [hg_eq jFin]; dsimp only [jFin]
                  have hdpos := hicond.2.2.2.2
                  rcases (by omega : s.mem (digitBase n + j) = 1 ∨ s.mem (digitBase n + j) = 2)
                      with hd | hd <;>
                    rcases (by omega : s.mem (colBase n + v) = 0 ∨ s.mem (colBase n + v) = 1)
                      with hc | hc <;> simp [hd, hc]
                let same : Bool := guessCol n s uFin == c₀ vFin
                have hstep : (Memory.spec 0).clientResult st'
                      (if s.mem (digitBase n + j) - 1 = s.mem (colBase n + v) then
                        (do Memory.write (flipBase n + v) 1; pure (j + 1))
                      else (do Memory.write (keepBase n + v) 1; pure (j + 1))) = j + 1 ∧
                    (Memory.spec 0).clientState st'
                      (if s.mem (digitBase n + j) - 1 = s.mem (colBase n + v) then
                        (do Memory.write (flipBase n + v) 1; pure (j + 1))
                      else (do Memory.write (keepBase n + v) 1; pure (j + 1))) =
                      ⟨Function.update st'.mem (termBase same + v) 1, st'.frontier⟩ := by
                  rcases Bool.eq_false_or_eq_true same with hs | hs <;>
                    simp [hcol_iff, same, termBase, hs, client_simps] <;> rfl
                rw [hstep.1, hstep.2]
                dsimp only
                refine ⟨rfl, fun a ha => (Function.update_of_ne (by
                      rcases Bool.eq_false_or_eq_true same with hs | hs <;>
                        simp only [termBase, hs, ↓reduceIte, Bool.false_eq_true] <;> wram_omega)
                      _ _).trans (hi_low a ha),
                  fun x hx b => (Function.update_of_ne (by
                      have : x.val ≠ v := fun h => hx (Fin.ext h)
                      cases b <;> rcases Bool.eq_false_or_eq_true same with hs | hs <;>
                        simp only [termBase, hs, ↓reduceIte, Bool.false_eq_true] <;> wram_omega)
                      _ _).trans (hi_other x hx b),
                  fun b => ?_⟩
                by_cases hb : b = same
                · subst hb
                  rw [Function.update_self]
                  exact ⟨le_rfl, ⟨fun _ => ⟨jFin, Nat.lt_succ_self j, hicond.2.2.2.2, hp_adj, rfl⟩,
                    fun _ => rfl⟩⟩
                · rw [Function.update_of_ne (by
                    cases b <;> rcases Bool.eq_false_or_eq_true same with hs | hs <;>
                      first | exact absurd hs.symm hb |
                        (simp only [termBase, hs, ↓reduceIte, Bool.false_eq_true]; wram_omega))]
                  have hiff : HasNbr vFin b (j + 1) ↔ HasNbr vFin b j := by
                    simp only [HasNbr, exists_fin_lt_succ hj]
                    exact or_iff_left fun h => hb h.2.2.symm
                  exact ⟨(hi_term b).1, (hi_term b).2.trans hiff.symm⟩
              · rw [ite_eq_right hadj, ite_eq_right (by decide : ¬ (0 = 1)),
                  clientResult_pure, clientState_pure]
                exact ⟨rfl, hi_low, hi_other, hnoop fun h => hadj h.2.1⟩
            · rw [ite_eq_right hicond, clientResult_pure, clientState_pure]
              exact ⟨rfl, hi_low, hi_other, hnoop fun ⟨hp, ha⟩ =>
                hicond ⟨uFin.isLt, hv, ha.2.1, ha.2.2, hp⟩⟩)
          ⟨hst_low, fun _ _ _ => rfl, fun b => by
            rw [hzero vFin le_rfl b]
            exact ⟨Nat.zero_le 1, by simp [HasNbr]⟩⟩
        refine ⟨rfl, hi_low_end, (forall_fin_lt_succ hv).mpr ⟨fun x hx b => ?_, fun b => ?_⟩,
          fun x hx b => (hi_other_end x (fun h => by subst h; dsimp only [vFin] at hx; omega)
            b).trans (hzero x (by omega) b)⟩
        · have hne : x ≠ vFin := fun h => by subst h; dsimp only [vFin] at hx; omega
          rw [hi_other_end x hne b]; exact hdone x hx b
        · exact ⟨(hi_term_end b).1,
            (hi_term_end b).2.trans (hasNbr_L_iff vFin (hzv_W.mp hcond.1) b)⟩
      · rw [ite_eq_right hcond, clientResult_pure, clientState_pure]
        refine ⟨rfl, hst_low, (forall_fin_lt_succ hv).mpr ⟨hdone, fun b => ?_⟩,
          fun x hx => hzero x (by omega)⟩
        rw [hzero vFin le_rfl b]
        refine ⟨Nat.zero_le 1, ⟨fun h => absurd h (by decide),
          fun ⟨hnW, _, _, _, hadj, _⟩ => absurd ⟨hzv_W.mpr hnW, hadj.2.2⟩ hcond⟩⟩)
    ⟨fun a ha => (hs2.2 a (Or.inl (by wram_omega))).trans (hs1.2 a (Or.inl ha)),
      fun _ h => absurd h (Nat.not_lt_zero _), fun x _ => hterm_zero x⟩
  have ht_eq : t = (Memory.spec 0).clientState s2 (iterate termOuterStep ((n, m), L) n 0) := by
    change (Memory.spec 0).clientState s (buildTerminalsProg ((n, m), L)) = _
    unfold buildTerminalsProg; dsimp only [GraphStepArgs.n]
    rw [clientState_bind, clientState_bind, clientState_bind, clientState_pure]
  rw [ht_eq]
  refine ⟨fun v => ⟨(hdone_end v v.isLt false).1, ?_⟩,
    fun v => ⟨(hdone_end v v.isLt true).1, ?_⟩⟩
  · simpa only [termBase, TermPred, mem_keepTerminals, beq_eq_false_iff_ne, ne_eq,
      Finset.mem_coe, Bool.false_eq_true, ↓reduceIte] using (hdone_end v v.isLt false).2
  · simpa only [termBase, TermPred, mem_flipTerminals, beq_iff_eq,
      Finset.mem_coe, ↓reduceIte] using (hdone_end v v.isLt true).2

theorem countDelProg_spec {n L : ℕ} {Wset : Finset (Fin n)} {s : Memory.State}
    (hW : WListSpec Wset L s)
    (hg_eq : ∀ j : Fin L,
      s.mem (guessBase n + s.mem (wListBase n + j.val)) = s.mem (digitBase n + j.val)) :
    (Memory.spec 0).clientResult s (countDelProg (n, L)) = (delSet Wset s).card := by
  let D₀ : Finset (Fin L) := Finset.univ.filter fun j => s.mem (digitBase n + j.val) = 0
  unfold countDelProg
  rw [clientResult_bind_read, clientResult_bind, clientResult_pure]
  obtain ⟨_, _, hcnt_end⟩ := iterate_fst_inv countDelStep n L 0
    (fun k cnt st => st = s ∧ cnt = (D₀.filter fun j => j.val < k).card)
    (fun k hk cnt st ⟨hst, hcnt⟩ => by
      subst st
      unfold countDelStep; dsimp only [LoopAccArgs.idx, LoopAccArgs.acc]
      rw [clientResult_bind_read, clientState_bind_read]
      by_cases h0 : s.mem (digitBase n + k) = 0
      · rw [ite_eq_left h0, clientResult_pure, clientState_pure]
        refine ⟨rfl, rfl, ?_⟩
        rw [card_filter_val_lt_succ hk, ite_eq_left (by simp [D₀, h0]), hcnt]
      · rw [ite_eq_right h0, clientResult_pure, clientState_pure]
        refine ⟨rfl, rfl, ?_⟩
        rw [card_filter_val_lt_succ hk, ite_eq_right (by simp [D₀, h0]), add_zero, hcnt])
    ⟨rfl, by simp⟩
  rw [hcnt_end, Finset.filter_eq_self.mpr fun j _ => j.isLt]
  let fEmb : Fin L → Fin n := fun j => ⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩
  have himg : D₀.image fEmb = delSet Wset s := by
    ext w
    simp only [D₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, delSet]
    refine ⟨fun ⟨j, hd0, hw⟩ => hw ▸ ⟨hW.entry_mem j, (hg_eq j).trans hd0⟩,
      fun ⟨hwW, hg0⟩ => ?_⟩
    obtain ⟨j, hj⟩ := (hW.mem_iff_exists w).mp hwW
    exact ⟨j, (hg_eq j).symm.trans (hj.symm ▸ hg0), Fin.ext hj⟩
  rw [← himg, Finset.card_image_of_injective _ fun i j h => hW.entry_inj (congrArg Fin.val h)]

theorem commitLeafProg_spec {n L : ℕ} {Wset : Finset (Fin n)} {s : Memory.State}
    (hW : WListSpec Wset L s)
    (hcol01 : ∀ v : Fin n, s.mem (colBase n + v.val) ≤ 1) :
    let t := (Memory.spec 0).clientState s (commitLeafProg n)
    let X : Finset (Fin n) := Finset.univ.filter fun v => s.mem (sepOutBase n + v.val) = 1
    (∀ a, (a < sepBase n ∨ wBase n ≤ a) → t.mem a = s.mem a) ∧
      (∀ v : Fin n, t.mem (sepBase n + v.val) = if v ∈ delSet Wset s ∪ X then 1 else 0) ∧
      (∀ v : Fin n, t.mem (colBase n + v.val) ≤ 1) ∧
      (∀ v ∈ Wset, (t.mem (colBase n + v.val) == 1) = guessCol n s v) ∧
      (∀ v : Fin n, v ∉ Wset →
        (t.mem (colBase n + v.val) == 1) =
          ((s.mem (colBase n + v.val) == 1) ==
            decide (s.mem (distBase n + (outIdx v).val) < splitCount n))) := by
  intro t X
  refine ⟨fun a ha => preservesAt_commitLeafProg ha s, ?_⟩
  let NewCol (v : Fin n) : ℕ :=
    if v ∈ Wset then
      if s.mem (guessBase n + v.val) = 2 then 1 else 0
    else if s.mem (distBase n + (outIdx v).val) < splitCount n then
      if s.mem (colBase n + v.val) = 1 then 1 else 0
    else
      if s.mem (colBase n + v.val) = 1 then 0 else 1
  obtain ⟨_, _, _, hdone_end⟩ := iterate_nat_inv commitStep n n
    (fun v st =>
      (∀ a, (a < sepBase n ∨ wBase n ≤ a) → st.mem a = s.mem a) ∧
      (∀ u : Fin n, v ≤ u.val → st.mem (colBase n + u.val) = s.mem (colBase n + u.val)) ∧
      (∀ u : Fin n, u.val < v →
        st.mem (sepBase n + u.val) = (if u ∈ delSet Wset s ∪ X then 1 else 0) ∧
        st.mem (colBase n + u.val) = NewCol u))
    (fun v hv st ⟨hst_out, hcol_ge, hdone⟩ => by
      let vFin : Fin n := ⟨v, hv⟩
      have hw_iff : s.mem (wBase n + v) = 1 ↔ vFin ∈ Wset := by
        rw [hW.w_mem vFin]; by_cases h : vFin ∈ Wset <;> simp [h]
      have hmem_UX : ((s.mem (wBase n + v) = 1 ∧ s.mem (guessBase n + v) = 0) ∨
          s.mem (sepOutBase n + v) = 1) ↔ vFin ∈ delSet Wset s ∪ X := by
        simp [Finset.mem_union, delSet, X, hw_iff, vFin]
      have hstep1 :
          (Memory.spec 0).clientState st (commitStep (n, v)) =
            ⟨Function.update (Function.update st.mem (sepBase n + v)
              (if vFin ∈ delSet Wset s ∪ X then 1 else 0))
              (colBase n + v) (NewCol vFin), st.frontier⟩ ∧
          (Memory.spec 0).clientResult st (commitStep (n, v)) = v + 1 := by
        unfold commitStep
        dsimp only [NewCol]
        rw [clientState_bind_read, clientResult_bind_read, clientState_bind_read,
          clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
          clientState_bind_read, clientResult_bind_read, clientState_bind_read,
          clientResult_bind_read,
          hst_out _ (Or.inr (by wram_omega)), hst_out _ (Or.inr (by wram_omega)),
          hst_out _ (Or.inr (by wram_omega)), hcol_ge vFin le_rfl,
          hst_out _ (Or.inr (by wram_omega))]
        simp only [hmem_UX]
        simp only [hw_iff, outIdx, vFin]
        split_ifs <;> exact ⟨rfl, rfl⟩
      rw [hstep1.1, hstep1.2]
      refine ⟨rfl,
        fun a ha => (Function.update_of_ne (by wram_omega) _ _).trans
          ((Function.update_of_ne (by wram_omega) _ _).trans (hst_out a ha)),
        fun u hu => (Function.update_of_ne (by omega) _ _).trans
          ((Function.update_of_ne (by wram_omega) _ _).trans (hcol_ge u (by omega))),
        (forall_fin_lt_succ hv).mpr ⟨fun u hu =>
          ⟨(Function.update_of_ne (by have := u.isLt; wram_omega) _ _).trans
              ((Function.update_of_ne (by omega) _ _).trans (hdone u hu).1),
           (Function.update_of_ne (by omega) _ _).trans
              ((Function.update_of_ne (by have := u.isLt; wram_omega) _ _).trans (hdone u hu).2)⟩,
          ⟨by simp [vFin, Function.update_of_ne (show sepBase n + v ≠ colBase n + v by wram_omega)],
           by simp [vFin]⟩⟩⟩)
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have ht_eq : t = (Memory.spec 0).clientState s (iterate commitStep n n 0) := by
    change (Memory.spec 0).clientState s (commitLeafProg n) = _
    unfold commitLeafProg; rw [clientState_bind_read, clientState_bind, clientState_pure]
  rw [ht_eq]
  refine ⟨fun v => (hdone_end v v.isLt).1, fun v => ?_, fun v hvW => ?_, fun v hvW => ?_⟩
  · rw [(hdone_end v v.isLt).2]; dsimp only [NewCol]; split_ifs <;> decide
  · rw [(hdone_end v v.isLt).2]; dsimp only [NewCol]; rw [ite_eq_left hvW]
    unfold guessCol; by_cases h : s.mem (guessBase n + v.val) = 2 <;> simp [h]
  · rw [(hdone_end v v.isLt).2]; dsimp only [NewCol]; rw [ite_eq_right hvW]
    have hc_le := hcol01 v
    by_cases hd : s.mem (distBase n + (outIdx v).val) < splitCount n <;>
      rcases (by omega : s.mem (colBase n + v.val) = 0 ∨ s.mem (colBase n + v.val) = 1)
        with hc | hc <;> simp [hd, hc]

end Cslib.Algorithms.WordRAM.OddCycleTransversal
