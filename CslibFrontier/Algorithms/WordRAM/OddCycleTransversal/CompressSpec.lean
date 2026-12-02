/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.LeafSubroutines
import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.MinSep
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith

/-!
# Soundness and completeness of `leafProg` and `compressProg`

This module combines `MinSep` and `LeafSubroutines` to prove `leafProg_spec` (soundness),
`leafProg_complete_at` (completeness via the base-3 odometer digit bijection), and the overall
`compressProg_spec` theorem.

## Main definitions

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.OctStateAt`: inductive invariant on `sepBase` and
  `colBase` for `prefixGraph G m`.

## Main results

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.compressProg_spec`: `compressProg` returns `1` and
  materializes an odd cycle transversal of size `≤ k` iff `prefixGraph G m` admits one.
-/

public section

namespace Cslib.Algorithms.WordRAM.OddCycleTransversal

open SimpleGraph SimpleGraph.OddCycleTransversal
open Cslib.Algorithms.Lean.MaxFlow Cslib.Algorithms.Lean.IterativeCompression
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

attribute [local wram_arith] octWorkspace splitCount sepBase colBase wBase wListBase digitBase
  guessBase keepBase flipBase flowBase distBase parBase sepOutBase

/-- Invariant asserting a valid transversal of `prefixGraph G m` of size `≤ k` at `sepBase` and
proper `2`-colouring off it at `colBase`. -/
@[expose] def OctStateAt {n : ℕ} (G : SimpleGraph (Fin n)) (m k : ℕ) (t : Memory.State) : Prop :=
  (∀ v : Fin n, t.mem (sepBase n + v.val) ≤ 1 ∧ t.mem (colBase n + v.val) ≤ 1) ∧
    let S := Finset.univ.filter fun v : Fin n => t.mem (sepBase n + v.val) = 1
    S.card ≤ k ∧
      ∀ u v : Fin n, (prefixGraph G m).Adj u v → u ∉ S → v ∉ S →
        (t.mem (colBase n + u.val) == 1) ≠ (t.mem (colBase n + v.val) == 1)

theorem OctStateAt.congr {n : ℕ} {G : SimpleGraph (Fin n)} {m k : ℕ}
    {s₁ s₂ : Memory.State} (h : OctStateAt G m k s₁)
    (heq : ∀ a, sepBase n ≤ a → a < wBase n → s₂.mem a = s₁.mem a) :
    OctStateAt G m k s₂ := by
  have hsep : ∀ v : Fin n, s₂.mem (sepBase n + v.val) = s₁.mem (sepBase n + v.val) :=
    fun v => heq _ (by omega) (by wram_omega)
  have hcol : ∀ v : Fin n, s₂.mem (colBase n + v.val) = s₁.mem (colBase n + v.val) :=
    fun v => heq _ (by wram_omega) (by wram_omega)
  have hS : (Finset.univ.filter fun v : Fin n => s₂.mem (sepBase n + v.val) = 1) =
      (Finset.univ.filter fun v : Fin n => s₁.mem (sepBase n + v.val) = 1) := by
    ext v; simp [hsep v]
  refine ⟨fun v => ⟨(hsep v).trans_le (h.1 v).1, (hcol v).trans_le (h.1 v).2⟩, ?_⟩
  dsimp only; rw [hS]
  exact ⟨h.2.1, fun u v hadj hu hv => by rw [hcol u, hcol v]; exact h.2.2 u v hadj hu hv⟩

private theorem cap_lt_succ_of_cutCapacity_le {n : ℕ} {N : Network (Fin (splitCount n))}
    {C : Finset (Fin (splitCount n))} (hcap : N.cutCapacity C ≤ n)
    {x y : Fin (splitCount n)} (hx : x ∈ C) (hy : y ∉ C) :
    N.cap x y < n + 1 := by
  have h1 : N.cap x y ≤ ∑ z ∈ Finset.univ \ C, N.cap x z :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩)
  have h2 : ∑ z ∈ Finset.univ \ C, N.cap x z ≤ N.cutCapacity C :=
    Finset.single_le_sum (f := fun u => ∑ z ∈ Finset.univ \ C, N.cap u z)
      (fun _ _ => Nat.zero_le _) hx
  omega

private structure LeafUnpack {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m L : ℕ)
    (Wset : Finset (Fin n)) (s s1 s2 : Memory.State) : Prop where
  s1_low : ∀ a < guessBase n, s1.mem a = s.mem a
  g_eq : ∀ j : Fin L,
    s1.mem (guessBase n + s.mem (wListBase n + j.val)) = s.mem (digitBase n + j.val)
  g_le : ∀ v : Fin n, s1.mem (guessBase n + v.val) ≤ 2
  matrix1 : MatrixLoaded G s1
  w1 : WListSpec Wset L s1
  g_eq1 : ∀ j : Fin L,
    s1.mem (guessBase n + s1.mem (wListBase n + j.val)) = s1.mem (digitBase n + j.val)
  col01_1 : ∀ v : Fin n, s1.mem (colBase n + v.val) ≤ 1
  chk_eq : (Memory.spec 0).clientResult s1 (checkProperProg ((n, m), L)) =
    if ∀ u ∈ Wset, ∀ v ∈ Wset, (prefixGraph G m).Adj u v →
        u ∉ delSet Wset s1 → v ∉ delSet Wset s1 → guessCol n s1 u ≠ guessCol n s1 v
    then 1 else 0
  s2_eq : ∀ a, s2.mem a = s1.mem a

private theorem leafUnpack_spec {n m L : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Wset : Finset (Fin n)} {s : Memory.State} (hG : MatrixLoaded G s)
    (hW : WListSpec Wset L s) (hdig : ∀ j < L, s.mem (digitBase n + j) ≤ 2)
    (hcol01 : ∀ v : Fin n, s.mem (colBase n + v.val) ≤ 1) :
    let s1 := (Memory.spec 0).clientState s (unpackGuessProg (n, L))
    let s2 := (Memory.spec 0).clientState s1 (checkProperProg ((n, m), L))
    LeafUnpack G m L Wset s s1 s2 := by
  intro s1 s2
  obtain ⟨hs1_low, hg_eq, _, hg_le⟩ := unpackGuessProg_spec hW hdig
  have hL_le := hW.card_le_n
  have hG1 : MatrixLoaded G s1 := hG.congr fun a ha => hs1_low a (by wram_omega)
  have hW1 : WListSpec Wset L s1 := hW.congr fun a _ ha => hs1_low a (by wram_omega)
  have hg_eq1 : ∀ j : Fin L,
      s1.mem (guessBase n + s1.mem (wListBase n + j.val)) = s1.mem (digitBase n + j.val) :=
    fun j => by
      rw [hs1_low (wListBase n + j.val) (by wram_omega),
        hs1_low (digitBase n + j.val) (by wram_omega)]
      exact hg_eq j
  exact ⟨hs1_low, hg_eq, hg_le, hG1, hW1, hg_eq1,
    fun v => (hs1_low _ (by wram_omega)).trans_le (hcol01 v),
    checkProperProg_spec (m := m) hG1 hW1 hg_eq1 hg_le,
    fun a => preservesAt_checkProperProg a _ s1⟩

private structure LeafMid {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m L : ℕ)
    (Wset : Finset (Fin n)) (s s1 s3 s4 : Memory.State) (sepCnt : ℕ)
    (C : Finset (Fin (splitCount n))) : Prop where
  s3_low : ∀ a < keepBase n, s3.mem a = s1.mem a
  s3_keep : ∀ v : Fin n, s3.mem (keepBase n + v.val) ≤ 1 ∧
    (s3.mem (keepBase n + v.val) = 1 ↔
      v ∈ keepTerminals (prefixGraph G m) (Wset : Set (Fin n))
        (delSet Wset s1 : Set (Fin n)) (guessCol n s1)
        (fun u => s.mem (colBase n + u.val) == 1))
  s3_flip : ∀ v : Fin n, s3.mem (flipBase n + v.val) ≤ 1 ∧
    (s3.mem (flipBase n + v.val) = 1 ↔
      v ∈ flipTerminals (prefixGraph G m) (Wset : Set (Fin n))
        (delSet Wset s1 : Set (Fin n)) (guessCol n s1)
        (fun u => s.mem (colBase n + u.val) == 1))
  isMinCut : (splitNet G m s3).IsMinCut C
  cutCap_le : (splitNet G m s3).cutCapacity C ≤ n
  dist_iff : ∀ x : Fin (splitCount n), s4.mem (distBase n + x.val) < splitCount n ↔ x ∈ C
  sepOut : ∀ v : Fin n, s4.mem (sepOutBase n + v.val) =
    if s3.mem (wBase n + v.val) = 0 ∧ inIdx v ∈ C ∧ outIdx v ∉ C then 1 else 0
  sepCnt_eq : sepCnt = (Finset.univ.filter fun v : Fin n => s4.mem (sepOutBase n + v.val) = 1).card
  sepCnt_cap : sepCnt ≤ (splitNet G m s3).cutCapacity C
  s4_s1 : ∀ a < keepBase n, s4.mem a = s1.mem a
  w4 : WListSpec Wset L s4
  delCnt_eq : (Memory.spec 0).clientResult s4 (countDelProg (n, L)) = (delSet Wset s4).card
  sepCnt_le : sepCnt ≤ n
  del_le : (delSet Wset s4).card ≤ n

private theorem leafMid_spec {n m L : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Wset : Finset (Fin n)} {s s1 s2 : Memory.State}
    (hu : LeafUnpack G m L Wset s s1 s2) :
    let s3 := (Memory.spec 0).clientState s2 (buildTerminalsProg ((n, m), L))
    let sepCnt := (Memory.spec 0).clientResult s3 (minSepProg (n, m))
    let s4 := (Memory.spec 0).clientState s3 (minSepProg (n, m))
    ∃ C : Finset (Fin (splitCount n)), LeafMid G m L Wset s s1 s3 s4 sepCnt C := by
  intro s3 sepCnt s4
  have hG2 : MatrixLoaded G s2 := hu.matrix1.congr fun a _ => hu.s2_eq a
  have hW2 : WListSpec Wset L s2 := hu.w1.congr fun a _ _ => hu.s2_eq a
  obtain ⟨hs3_low, hs3_keep, hs3_flip⟩ := buildTerminalsProg_spec (m := m) hG2 hW2
    (fun v => (hu.s2_eq _).trans_le (hu.col01_1 v))
    (fun j => by simp only [hu.s2_eq]; exact hu.g_eq1 j)
    (fun v => (hu.s2_eq _).trans_le (hu.g_le v))
  have hc₀_s2 : (fun v : Fin n => s2.mem (colBase n + v.val) == 1) =
      fun v => s.mem (colBase n + v.val) == 1 :=
    funext fun v => by rw [hu.s2_eq, hu.s1_low _ (by wram_omega)]
  have hdel_s2 : delSet Wset s2 = delSet Wset s1 := delSet_congr fun w _ => hu.s2_eq _
  have hgcol_s2 : guessCol n s2 = guessCol n s1 := guessCol_congr fun w => hu.s2_eq _
  have hG3 : MatrixLoaded G s3 := hG2.congr fun a ha => hs3_low a (by wram_omega)
  obtain ⟨hs4_low, C, hmin, hcapC_le, hdist_iff, hsepOut, hsepCnt_eq, hsepCnt_cap⟩ :=
    minSepProg_spec (m := m) hG3
  change sepCnt = (Finset.univ.filter fun v : Fin n => s4.mem (sepOutBase n + v.val) = 1).card
    at hsepCnt_eq
  have hs4_s1 : ∀ a < keepBase n, s4.mem a = s1.mem a := fun a ha =>
    (hs4_low a (by wram_omega)).trans ((hs3_low a ha).trans (hu.s2_eq a))
  have hW4 : WListSpec Wset L s4 := hu.w1.congr fun a _ ha => hs4_s1 a (by wram_omega)
  have hg_eq4 : ∀ j : Fin L,
      s4.mem (guessBase n + s4.mem (wListBase n + j.val)) = s4.mem (digitBase n + j.val) :=
    fun j => by
      have hL_le := hu.w1.card_le_n
      have hj_lt := hu.w1.entry_lt j.val j.isLt
      rw [hs4_s1 (wListBase n + j.val) (by wram_omega),
        hs4_s1 (digitBase n + j.val) (by wram_omega),
        hs4_s1 (guessBase n + s1.mem (wListBase n + j.val)) (by wram_omega)]
      exact hu.g_eq1 j
  exact ⟨C, fun a ha => (hs3_low a ha).trans (hu.s2_eq a),
    fun v => by simpa only [hdel_s2, hgcol_s2, hc₀_s2] using hs3_keep v,
    fun v => by simpa only [hdel_s2, hgcol_s2, hc₀_s2] using hs3_flip v,
    hmin, hcapC_le, hdist_iff, hsepOut, hsepCnt_eq, hsepCnt_cap, hs4_s1, hW4,
    countDelProg_spec hW4 hg_eq4,
    hsepCnt_eq ▸ (Finset.card_le_univ _).trans (by simp),
    (Finset.card_le_univ _).trans (by simp)⟩

private theorem leafProg_spec {n k m L : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Wset : Finset (Fin n)} {s : Memory.State} (hG : MatrixLoaded G s)
    (hW : WListSpec Wset L s) (hdig : ∀ j < L, s.mem (digitBase n + j) ≤ 2)
    (hcol01 : ∀ v : Fin n, s.mem (colBase n + v.val) ≤ 1)
    (hc₀_prop : ∀ u v : Fin n, (prefixGraph G m).Adj u v → u ∉ Wset → v ∉ Wset →
      (s.mem (colBase n + u.val) == 1) ≠ (s.mem (colBase n + v.val) == 1)) :
    let res := (Memory.spec 0).clientResult s (leafProg (((n, k), m), L))
    let t := (Memory.spec 0).clientState s (leafProg (((n, k), m), L))
    res ≤ 1 ∧
      (∀ a, (a < sepBase n ∨ (wBase n ≤ a ∧ a < guessBase n)) → t.mem a = s.mem a) ∧
      (res = 0 → ∀ a < guessBase n, t.mem a = s.mem a) ∧
      (res = 1 → OctStateAt G m k t) := by
  intro res t
  have hpres_base : ∀ a, (a < sepBase n ∨ (wBase n ≤ a ∧ a < guessBase n)) → t.mem a = s.mem a :=
    fun a ha => preservesAt_leafProg ha s
  set s1 := (Memory.spec 0).clientState s (unpackGuessProg (n, L))
  set s2 := (Memory.spec 0).clientState s1 (checkProperProg ((n, m), L))
  have hu : LeafUnpack G m L Wset s s1 s2 := leafUnpack_spec hG hW hdig hcol01
  by_cases hprop : ∀ u ∈ Wset, ∀ v ∈ Wset, (prefixGraph G m).Adj u v →
      u ∉ delSet Wset s1 → v ∉ delSet Wset s1 → guessCol n s1 u ≠ guessCol n s1 v
  · have hok1 : (Memory.spec 0).clientResult s1 (checkProperProg ((n, m), L)) = 1 := by
      rw [hu.chk_eq, ite_eq_left hprop]
    set s3 := (Memory.spec 0).clientState s2 (buildTerminalsProg ((n, m), L))
    set sepCnt := (Memory.spec 0).clientResult s3 (minSepProg (n, m))
    set s4 := (Memory.spec 0).clientState s3 (minSepProg (n, m))
    obtain ⟨C, (hm : LeafMid G m L Wset s s1 s3 s4 sepCnt C)⟩ := leafMid_spec hu
    set s5 := (Memory.spec 0).clientState s4 (countDelProg (n, L))
    have hs5_eq : ∀ a, s5.mem a = s4.mem a := fun a => preservesAt_countDelProg a _ s4
    have heval : res = (Memory.spec 0).clientResult s5
          (if sepCnt ≤ n ∧ (delSet Wset s4).card ≤ n ∧ (delSet Wset s4).card + sepCnt ≤ k
            then (do commitLeafProg n; pure 1) else pure 0) ∧
        t = (Memory.spec 0).clientState s5
          (if sepCnt ≤ n ∧ (delSet Wset s4).card ≤ n ∧ (delSet Wset s4).card + sepCnt ≤ k
            then (do commitLeafProg n; pure 1) else pure 0) := by
      change (Memory.spec 0).clientResult s (leafProg (((n, k), m), L)) = _ ∧
        (Memory.spec 0).clientState s (leafProg (((n, k), m), L)) = _
      unfold leafProg; dsimp only [CompressCfg.n, CompressCfg.k, CompressCfg.m]
      rw [clientResult_bind, clientState_bind, clientResult_bind, clientState_bind,
        hok1, ite_eq_left rfl, clientResult_bind, clientState_bind,
        clientResult_bind, clientState_bind, clientResult_bind, clientState_bind, hm.delCnt_eq]
      exact ⟨rfl, rfl⟩
    by_cases hsum_le : (delSet Wset s4).card + sepCnt ≤ k
    · have hcond : sepCnt ≤ n ∧ (delSet Wset s4).card ≤ n ∧ (delSet Wset s4).card + sepCnt ≤ k :=
        ⟨hm.sepCnt_le, hm.del_le, hsum_le⟩
      have hres1 : res = 1 := by
        rw [heval.1, ite_eq_left hcond, clientResult_bind, clientResult_pure]
      have ht_eq : t = (Memory.spec 0).clientState s5 (commitLeafProg n) := by
        rw [heval.2, ite_eq_left hcond, clientState_bind, clientState_pure]
      refine ⟨by omega, hpres_base, fun h0 => absurd hres1 (by omega), fun _ => ?_⟩
      rw [ht_eq]
      have hW5 : WListSpec Wset L s5 := hm.w4.congr fun a _ _ => hs5_eq a
      have hcol01_5 : ∀ v : Fin n, s5.mem (colBase n + v.val) ≤ 1 := fun v =>
        (hs5_eq _).trans_le ((hm.s4_s1 _ (by wram_omega)).trans_le (hu.col01_1 v))
      obtain ⟨_, hsep_t, hcol01_t, hcW_t, hcW'_t⟩ := commitLeafProg_spec hW5 hcol01_5
      set s6 := (Memory.spec 0).clientState s5 (commitLeafProg n)
      let X : Finset (Fin n) := Finset.univ.filter fun v => s5.mem (sepOutBase n + v.val) = 1
      have hX_iff : ∀ v : Fin n, v ∈ X ↔ v ∉ Wset ∧ inIdx v ∈ C ∧ outIdx v ∉ C := fun v => by
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, hs5_eq, hm.sepOut v,
          hm.s3_low (wBase n + v.val) (by wram_omega),
          hu.s1_low (wBase n + v.val) (by wram_omega), hW.w_mem v]
        by_cases hvW : v ∈ Wset <;> by_cases hC : inIdx v ∈ C ∧ outIdx v ∉ C <;> simp [hvW, hC]
      have hdel_eq : delSet Wset s5 = delSet Wset s1 :=
        delSet_congr fun w _ => (hs5_eq _).trans (hm.s4_s1 _ (by wram_omega))
      have hgcol_eq : guessCol n s5 = guessCol n s1 :=
        guessCol_congr fun w => (hs5_eq _).trans (hm.s4_s1 _ (by wram_omega))
      have hS6 : (Finset.univ.filter fun v : Fin n => s6.mem (sepBase n + v.val) = 1) =
          delSet Wset s5 ∪ X := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsep_t v]
        change (if v ∈ delSet Wset s5 ∪ X then 1 else 0) = 1 ↔ v ∈ delSet Wset s5 ∪ X
        by_cases h : v ∈ delSet Wset s5 ∪ X <;> simp [h]
      have hX_card : X.card = sepCnt := by
        rw [hm.sepCnt_eq]; congr 1; ext v; simp [X, hs5_eq]
      have hdel5_card : (delSet Wset s5).card = (delSet Wset s4).card :=
        congrArg Finset.card (delSet_congr fun w _ => hs5_eq _)
      refine ⟨fun v => ⟨by rw [hsep_t v]; split_ifs <;> decide, hcol01_t v⟩, ?_⟩
      dsimp only; rw [hS6]
      refine ⟨(Finset.card_union_le _ _).trans (by omega), ?_⟩
      let c₀ : Fin n → Bool := fun v => s.mem (colBase n + v.val) == 1
      let side : Fin n → Bool := fun v => decide (outIdx v ∈ C)
      let c' : Fin n → Bool := fun v => s6.mem (colBase n + v.val) == 1
      have hside_edges : ∀ ⦃u v : Fin n⦄, (prefixGraph G m).Adj u v →
          u ∉ (Wset : Set (Fin n)) → v ∉ (Wset : Set (Fin n)) →
          u ∉ (X : Set (Fin n)) → v ∉ (X : Set (Fin n)) → side u = side v := by
        have hdir : ∀ ⦃u v : Fin n⦄, (prefixGraph G m).Adj u v →
            u ∉ Wset → v ∉ Wset → v ∉ X → outIdx u ∈ C → outIdx v ∈ C := by
          intro u v hadj _ hvW hvX hout_u
          have hcap_uv : (splitNet G m s3).cap (outIdx u) (inIdx v) = n + 1 := by
            rw [splitNet_cap_outIdx_inIdx, ite_eq_left hadj]
          have hin_v : inIdx v ∈ C := by_contra fun hnin =>
            (cap_lt_succ_of_cutCapacity_le hm.cutCap_le hout_u hnin).ne hcap_uv
          exact by_contra fun hnout => hvX ((hX_iff v).mpr ⟨hvW, hin_v, hnout⟩)
        intro u v hadj huW hvW huX hvX
        exact decide_eq_decide.mpr ⟨hdir hadj huW hvW hvX, hdir hadj.symm hvW huW huX⟩
      have hkeep_side : ∀ v ∈ keepTerminals (prefixGraph G m) (Wset : Set (Fin n))
          (delSet Wset s1 : Set (Fin n)) (guessCol n s1) c₀,
          v ∉ (X : Set (Fin n)) → side v = true := by
        intro v hv hvX
        have hcap_0v : (splitNet G m s3).cap (splitNet G m s3).s (inIdx v) = n + 1 := by
          rw [splitNet_cap_s_inIdx, ite_eq_left ((hm.s3_keep v).2.mpr hv)]
        have hin_v : inIdx v ∈ C := by_contra fun hnin =>
          (cap_lt_succ_of_cutCapacity_le hm.cutCap_le hm.isMinCut.1.1 hnin).ne hcap_0v
        exact decide_eq_true (by_contra fun hnout =>
          hvX ((hX_iff v).mpr ⟨(mem_keepTerminals.mp hv).1, hin_v, hnout⟩))
      have hflip_side : ∀ v ∈ flipTerminals (prefixGraph G m) (Wset : Set (Fin n))
          (delSet Wset s1 : Set (Fin n)) (guessCol n s1) c₀,
          v ∉ (X : Set (Fin n)) → side v = false := by
        intro v hv _
        have hcap_v1 : (splitNet G m s3).cap (outIdx v) (splitNet G m s3).t = n + 1 := by
          rw [splitNet_cap_outIdx_t, ite_eq_left ((hm.s3_flip v).2.mpr hv)]
        exact decide_eq_false fun hout =>
          (cap_lt_succ_of_cutCapacity_le hm.cutCap_le hout hm.isMinCut.1.2).ne hcap_v1
      have hproper := proper_of_side (G := prefixGraph G m)
        (W := (Wset : Set (Fin n))) (D := (delSet Wset s1 : Set (Fin n)))
        (X := (X : Set (Fin n))) (c₀ := c₀) (σ := guessCol n s1) (side := side) (c := c')
        (fun u v hadj hu hv => hc₀_prop u v hadj hu hv)
        (fun u v hadj hu hv huD hvD => hprop u hu v hv hadj huD hvD)
        hside_edges hkeep_side hflip_side
        (fun v hvW => hgcol_eq ▸ hcW_t v hvW)
        (fun v hvW => by
          dsimp only [c', c₀, side]
          rw [hcW'_t v hvW, hs5_eq, hs5_eq, hm.s4_s1 (colBase n + v.val) (by wram_omega),
            hu.s1_low (colBase n + v.val) (by wram_omega)]
          congr 1; exact decide_eq_decide.mpr (hm.dist_iff (outIdx v)))
      intro u v hadj hu hv
      rw [hdel_eq] at hu hv
      exact hproper hadj (by simpa [Finset.coe_union] using hu)
        (by simpa [Finset.coe_union] using hv)
    · have hcond : ¬ (sepCnt ≤ n ∧ (delSet Wset s4).card ≤ n ∧
          (delSet Wset s4).card + sepCnt ≤ k) := fun h => hsum_le h.2.2
      have hres0 : res = 0 := by rw [heval.1, ite_eq_right hcond]; rfl
      have ht_eq : t = s5 := by rw [heval.2, ite_eq_right hcond]; rfl
      refine ⟨by omega, hpres_base, fun _ a ha => ?_, fun h1 => absurd hres0 (by omega)⟩
      rw [ht_eq, hs5_eq, hm.s4_s1 a (by wram_omega), hu.s1_low a ha]
  · have hok0 : (Memory.spec 0).clientResult s1 (checkProperProg ((n, m), L)) = 0 := by
      rw [hu.chk_eq, ite_eq_right hprop]
    have heval : res = 0 ∧ t = s2 := by
      change (Memory.spec 0).clientResult s (leafProg (((n, k), m), L)) = 0 ∧
        (Memory.spec 0).clientState s (leafProg (((n, k), m), L)) = s2
      unfold leafProg; dsimp only [CompressCfg.n, CompressCfg.k, CompressCfg.m]
      rw [clientResult_bind, clientState_bind, clientResult_bind, clientState_bind,
        hok0, ite_eq_right (by decide : ¬ (0 = 1))]
      exact ⟨rfl, rfl⟩
    refine ⟨by omega, hpres_base, fun _ a ha => ?_, fun h1 => absurd heval.1 (by omega)⟩
    rw [heval.2, hu.s2_eq, hu.s1_low a ha]

private theorem leafProg_complete_at {n k m L : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Wset T : Finset (Fin n)} {cT : Fin n → Bool} {s : Memory.State}
    (hG : MatrixLoaded G s) (hW : WListSpec Wset L s)
    (hcol01 : ∀ v : Fin n, s.mem (colBase n + v.val) ≤ 1)
    (hc₀_prop : ∀ u v : Fin n, (prefixGraph G m).Adj u v → u ∉ Wset → v ∉ Wset →
      (s.mem (colBase n + u.val) == 1) ≠ (s.mem (colBase n + v.val) == 1))
    (hTk : T.card ≤ k)
    (hcT : ∀ u v : Fin n, (prefixGraph G m).Adj u v → u ∉ T → v ∉ T → cT u ≠ cT v)
    (hdig_T : ∀ j : Fin L, s.mem (digitBase n + j.val) =
      if (⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩ : Fin n) ∈ T then 0
      else if cT ⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩ then 2 else 1) :
    (Memory.spec 0).clientResult s (leafProg (((n, k), m), L)) = 1 := by
  have hdig : ∀ j < L, s.mem (digitBase n + j) ≤ 2 := fun j hj => by
    rw [hdig_T ⟨j, hj⟩]; split_ifs <;> decide
  set s1 := (Memory.spec 0).clientState s (unpackGuessProg (n, L))
  set s2 := (Memory.spec 0).clientState s1 (checkProperProg ((n, m), L))
  have hu : LeafUnpack G m L Wset s s1 s2 := leafUnpack_spec hG hW hdig hcol01
  have hgw : ∀ w ∈ Wset, s1.mem (guessBase n + w.val) =
      if w ∈ T then 0 else if cT w then 2 else 1 := fun w hwW => by
    obtain ⟨j, hj⟩ := (hW.mem_iff_exists w).mp hwW
    have hjw : (⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩ : Fin n) = w := Fin.ext hj
    rw [← hj, hu.g_eq j, hdig_T j, hjw]
  have hdel_T : delSet Wset s1 = T ∩ Wset := by
    ext w; simp only [delSet, Finset.mem_filter, Finset.mem_inter]
    refine ⟨fun ⟨hwW, hg0⟩ => ⟨by_contra fun hwT => ?_, hwW⟩,
      fun ⟨hwT, hwW⟩ => ⟨hwW, by rw [hgw w hwW, ite_eq_left hwT]⟩⟩
    rw [hgw w hwW, ite_eq_right hwT] at hg0; split_ifs at hg0
  have hσ_T : ∀ w ∈ Wset, w ∉ T → guessCol n s1 w = cT w := fun w hwW hwT => by
    unfold guessCol; rw [hgw w hwW, ite_eq_right hwT]; cases cT w <;> rfl
  have hprop : ∀ u ∈ Wset, ∀ v ∈ Wset, (prefixGraph G m).Adj u v →
      u ∉ delSet Wset s1 → v ∉ delSet Wset s1 → guessCol n s1 u ≠ guessCol n s1 v := by
    intro u huW v hvW hadj huD hvD
    have huT : u ∉ T := fun h => huD (hdel_T ▸ Finset.mem_inter.mpr ⟨h, huW⟩)
    have hvT : v ∉ T := fun h => hvD (hdel_T ▸ Finset.mem_inter.mpr ⟨h, hvW⟩)
    rw [hσ_T u huW huT, hσ_T v hvW hvT]; exact hcT u v hadj huT hvT
  have hok1 : (Memory.spec 0).clientResult s1 (checkProperProg ((n, m), L)) = 1 := by
    rw [hu.chk_eq, ite_eq_left hprop]
  set s3 := (Memory.spec 0).clientState s2 (buildTerminalsProg ((n, m), L))
  set sepCnt := (Memory.spec 0).clientResult s3 (minSepProg (n, m))
  set s4 := (Memory.spec 0).clientState s3 (minSepProg (n, m))
  obtain ⟨C, (hm : LeafMid G m L Wset s s1 s3 s4 sepCnt C)⟩ := leafMid_spec hu
  have hdel4_eq : delSet Wset s4 = T ∩ Wset :=
    (delSet_congr fun w _ => hm.s4_s1 _ (by wram_omega)).trans hdel_T
  let c₀ : Fin n → Bool := fun v => s.mem (colBase n + v.val) == 1
  let N := splitNet G m s3
  let K : Finset (Fin (splitCount n)) := Finset.univ.filter fun x =>
    x.val = 0 ∨
      (∃ v : Fin n, x = inIdx v ∧ (v ∈ Wset ∨ v ∈ T ∨ cT v = c₀ v)) ∨
      (∃ v : Fin n, x = outIdx v ∧ v ∉ Wset ∧ v ∉ T ∧ cT v = c₀ v)
  have hK_in (v : Fin n) : inIdx v ∈ K ↔ v ∈ Wset ∨ v ∈ T ∨ cT v = c₀ v := by
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ?_, fun h => Or.inr (Or.inl ⟨v, rfl, h⟩)⟩
    rcases h with h0 | ⟨u, hu, hup⟩ | ⟨u, hu, _⟩
    · dsimp only [inIdx] at h0; omega
    · exact inIdx_injective n hu ▸ hup
    · have := congrArg Fin.val hu; dsimp only [inIdx, outIdx] at this; omega
  have hK_out (v : Fin n) : outIdx v ∈ K ↔ v ∉ Wset ∧ v ∉ T ∧ cT v = c₀ v := by
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ?_, fun h => Or.inr (Or.inr ⟨v, rfl, h⟩)⟩
    rcases h with h0 | ⟨u, hu, _⟩ | ⟨u, hu, hup⟩
    · dsimp only [outIdx] at h0; omega
    · have := congrArg Fin.val hu; dsimp only [inIdx, outIdx] at this; omega
    · have huv : v = u :=
        Fin.ext (by have := congrArg Fin.val hu; dsimp only [outIdx] at this; omega)
      exact huv ▸ hup
  have hK_cut : N.IsCut K := by
    refine ⟨by simp [K, N, splitNet], fun h1K => ?_⟩
    obtain ⟨_, h1_or⟩ := Finset.mem_filter.mp h1K
    rcases h1_or with h | ⟨v, hv, _⟩ | ⟨v, hv, _⟩
    · dsimp only [N, splitNet] at h; omega
    · have := congrArg Fin.val hv; dsimp only [N, splitNet, inIdx] at this; omega
    · have := congrArg Fin.val hv; dsimp only [N, splitNet, outIdx] at this; omega
  have hK_cap : N.cutCapacity K ≤ (T \ Wset).card := by
    refine cutCapacity_le_card_of_inOut fun x hx y hy hne => ?_
    have hyK : y ∉ K := (Finset.mem_sdiff.mp hy).2
    rcases splitNet_cap_ne_zero hne with
      ⟨_, v, rfl, hk1⟩ | ⟨v, rfl, _, hf1⟩ | ⟨v, rfl, rfl, hw0, hcap1⟩ | ⟨u, v, rfl, rfl, hadj⟩
    · exfalso
      obtain ⟨_, w, hwW, hwD, hadj, hne'⟩ := mem_keepTerminals.mp ((hm.s3_keep v).2.mp hk1)
      have hwT : w ∉ T := fun h => hwD (hdel_T ▸ Finset.mem_inter.mpr ⟨h, hwW⟩)
      rw [hσ_T w hwW hwT] at hne'
      by_cases hvT : v ∈ T
      · exact hyK ((hK_in v).mpr (Or.inr (Or.inl hvT)))
      · have hc_ne := hcT w v hadj hwT hvT
        change cT w ≠ c₀ v at hne'
        exact hyK ((hK_in v).mpr (Or.inr (Or.inr (by
          revert hne' hc_ne; cases cT w <;> cases cT v <;> cases c₀ v <;> decide))))
    · exfalso
      obtain ⟨_, w, hwW, hwD, hadj, heq⟩ := mem_flipTerminals.mp ((hm.s3_flip v).2.mp hf1)
      have hwT : w ∉ T := fun h => hwD (hdel_T ▸ Finset.mem_inter.mpr ⟨h, hwW⟩)
      obtain ⟨_, hvT, hcv⟩ := (hK_out v).mp hx
      rw [hσ_T w hwW hwT] at heq
      exact hcT w v hadj hwT hvT (heq.trans hcv.symm)
    · have hvW : v ∉ Wset := by
        rw [hm.s3_low _ (by wram_omega), hu.s1_low _ (by wram_omega), hW.w_mem v] at hw0
        by_cases h : v ∈ Wset <;> simp [h] at hw0 ⊢
      have hvT : v ∈ T := by
        rcases (hK_in v).mp hx with hW' | hT' | hc_eq
        · exact absurd hW' hvW
        · exact hT'
        · exact by_contra fun hvT' => hyK ((hK_out v).mpr ⟨hvW, hvT', hc_eq⟩)
      exact ⟨v, Finset.mem_sdiff.mpr ⟨hvT, hvW⟩, rfl, rfl, hcap1.le⟩
    · exfalso
      obtain ⟨huW, huT, hcu⟩ := (hK_out u).mp hx
      have hvW : v ∉ Wset := fun h => hyK ((hK_in v).mpr (Or.inl h))
      have hvT : v ∉ T := fun h => hyK ((hK_in v).mpr (Or.inr (Or.inl h)))
      have hc0_ne : c₀ u ≠ c₀ v := hc₀_prop u v hadj huW hvW
      have hcT_ne := hcT u v hadj huT hvT
      exact hyK ((hK_in v).mpr (Or.inr (Or.inr (by
        revert hcu hc0_ne hcT_ne; cases cT u <;> cases c₀ u <;> cases cT v <;> cases c₀ v <;>
          decide))))
  have hsep_le_sdiff : sepCnt ≤ (T \ Wset).card :=
    hm.sepCnt_cap.trans ((hm.isMinCut.2 K hK_cut).trans hK_cap)
  have hsum_T : (delSet Wset s4).card + sepCnt ≤ k := by
    rw [hdel4_eq]
    have hpart := Finset.card_inter_add_card_sdiff T Wset
    omega
  unfold leafProg; dsimp only [CompressCfg.n, CompressCfg.k, CompressCfg.m]
  rw [clientResult_bind, clientResult_bind, hok1, ite_eq_left rfl, clientResult_bind,
    clientResult_bind, clientResult_bind, hm.delCnt_eq,
    ite_eq_left ⟨hm.sepCnt_le, hm.del_le, hsum_T⟩, clientResult_bind, clientResult_pure]

private theorem eq_of_base3At_eq {m₁ m₂ : ℕ → ℕ} {base : ℕ} :
    ∀ {L : ℕ}, (∀ j < L, m₁ (base + j) ≤ 2) → (∀ j < L, m₂ (base + j) ≤ 2) →
      base3At m₁ base L = base3At m₂ base L →
      ∀ j < L, m₁ (base + j) = m₂ (base + j)
  | 0, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | L + 1, h1, h2, heq, j, hj => by
    rw [base3At, base3At, Nat.min_eq_left (h1 L (by omega)),
      Nat.min_eq_left (h2 L (by omega))] at heq
    have hlt1 := base3At_lt m₁ base L
    have hlt2 := base3At_lt m₂ base L
    have hd_eq : m₁ (base + L) = m₂ (base + L) := by
      rcases lt_trichotomy (m₁ (base + L)) (m₂ (base + L)) with hlt | hEq | hgt
      · have := Nat.mul_le_mul_right (3 ^ L) hlt; rw [Nat.succ_mul] at this; omega
      · exact hEq
      · have := Nat.mul_le_mul_right (3 ^ L) hgt; rw [Nat.succ_mul] at this; omega
    have hpre_eq : base3At m₁ base L = base3At m₂ base L := by
      rw [hd_eq] at heq; exact Nat.add_right_cancel heq
    by_cases hjL : j = L
    · subst hjL; exact hd_eq
    · exact eq_of_base3At_eq (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega))
        hpre_eq j (by omega)

private theorem preservesAt_incOdomProg {a : ℕ} {d : ℕ × ℕ}
    (ha : a < digitBase d.1 ∨ digitBase d.1 + d.2 ≤ a) :
    PreservesAt a (incOdomProg d) := by
  unfold incOdomProg
  refine preservesAt_bind (preservesAt_read _ _) fun _ =>
    preservesAt_bind (preservesAt_iterate_fst 1 fun j hj carry => ⟨?_, fun s =>
      clientResult_incOdomStep_fst _ s⟩) fun _ => preservesAt_pure _ _
  unfold incOdomStep
  refine preservesAt_bind (preservesAt_read _ _) fun _ =>
    preservesAt_ite _ (preservesAt_ite _ ?_ ?_) (preservesAt_pure _ _)
  all_goals
    exact preservesAt_bind (preservesAt_write _
      (by dsimp only [LoopAccArgs.idx, LoopAccArgs.acc] at ha hj ⊢; omega))
      fun _ => preservesAt_pure _ _

private theorem incOdomProg_digits_le (n L : ℕ) {s : Memory.State}
    (hdig : ∀ j < L, s.mem (digitBase n + j) ≤ 2) :
    ∀ j < L, ((Memory.spec 0).clientState s (incOdomProg (n, L))).mem (digitBase n + j) ≤ 2 := by
  unfold incOdomProg
  rw [clientState_bind_read, clientState_bind, clientState_pure]
  refine (iterate_fst_inv incOdomStep n L 1
    (fun _ _ st => ∀ i < L, st.mem (digitBase n + i) ≤ 2)
    (fun j _ carry st hle => by
      unfold incOdomStep; dsimp only [LoopAccArgs.idx, LoopAccArgs.acc]
      rw [clientResult_bind_read, clientState_bind_read]
      split_ifs with hc hlt
      · rw [clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
        refine ⟨rfl, fun i hi => ?_⟩
        dsimp only
        by_cases hij : i = j
        · subst hij; rw [Function.update_self]; omega
        · rw [Function.update_of_ne (by omega)]; exact hle i hi
      · rw [clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
        refine ⟨rfl, fun i hi => ?_⟩
        dsimp only
        by_cases hij : i = j
        · subst hij; rw [Function.update_self]; decide
        · rw [Function.update_of_ne (by omega)]; exact hle i hi
      · rw [clientResult_pure, clientState_pure]; exact ⟨rfl, hle⟩)
    hdig).2

/-- Soundness and completeness of the base-3 odometer compression search `compressProg`. -/
theorem compressProg_spec {n k m L : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Wset : Finset (Fin n)} {s : Memory.State} (hG : MatrixLoaded G s)
    (hW : WListSpec Wset L s) (hcol01 : ∀ v : Fin n, s.mem (colBase n + v.val) ≤ 1)
    (hc₀_prop : ∀ u v : Fin n, (prefixGraph G m).Adj u v → u ∉ Wset → v ∉ Wset →
      (s.mem (colBase n + u.val) == 1) ≠ (s.mem (colBase n + v.val) == 1)) :
    let res := (Memory.spec 0).clientResult s (compressProg (((n, k), m), L))
    let t := (Memory.spec 0).clientState s (compressProg (((n, k), m), L))
    (∀ a < sepBase n, t.mem a = s.mem a) ∧
      res ≤ 1 ∧
      (res = 1 → OctStateAt G m k t) ∧
      ((∃ T : Finset (Fin n), (prefixGraph G m).IsOddCycleTransversal (T : Set (Fin n)) ∧
        T.card ≤ k) → res = 1) := by
  intro res t
  set s1 := (Memory.spec 0).clientState s (fillConstProg (digitBase n) 0 L)
  have hs1 := fillConstProg_state (digitBase n) 0 L s
  have hbase3_s1 : base3At s1.mem (digitBase n) L = 0 := by
    have hzero_mem : ∀ j, base3At (fun _ => 0) (digitBase n) j = 0 := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => unfold base3At; rw [ih]; simp
    exact (base3At_congr fun j hj => hs1.1 j hj).trans (hzero_mem L)
  have hs1_pre : ∀ a < digitBase n, s1.mem a = s.mem a := fun a ha => hs1.2 a (Or.inl ha)
  let dgTarget (T : Finset (Fin n)) (cT : Fin n → Bool) (a : ℕ) : ℕ :=
    if h : digitBase n ≤ a ∧ a - digitBase n < L then
      let w : Fin n := ⟨s.mem (wListBase n + (a - digitBase n)), hW.entry_lt _ h.2⟩
      if w ∈ T then 0 else if cT w then 2 else 1
    else 0
  have hdgTarget_at (T : Finset (Fin n)) (cT : Fin n → Bool) (j : Fin L) :
      dgTarget T cT (digitBase n + j.val) =
        if (⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩ : Fin n) ∈ T then 0
        else if cT ⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩ then 2 else 1 := by
    dsimp only [dgTarget]
    have hcond : digitBase n ≤ digitBase n + j.val ∧ digitBase n + j.val - digitBase n < L :=
      ⟨by omega, by have := j.isLt; omega⟩
    rw [dite_eq_left hcond]
    have hw_eq : (⟨s.mem (wListBase n + (digitBase n + j.val - digitBase n)),
        hW.entry_lt _ hcond.2⟩ : Fin n) =
        ⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩ :=
      Fin.ext (by dsimp only; rw [Nat.add_sub_cancel_left])
    rw [hw_eq]
  let targetVal (T : Finset (Fin n)) (cT : Fin n → Bool) : ℕ :=
    base3At (dgTarget T cT) (digitBase n) L
  let Sol (T : Finset (Fin n)) (cT : Fin n → Bool) : Prop :=
    T.card ≤ k ∧ ∀ x y : Fin n, (prefixGraph G m).Adj x y → x ∉ T → y ∉ T → cT x ≠ cT y
  have hloop : ∀ rem (st : ℕ × ℕ) (u : Memory.State),
      (∀ a < sepBase n, u.mem a = s.mem a) →
      WListSpec Wset L u →
      (∀ j < L, u.mem (digitBase n + j) ≤ 2) →
      st.2 ≤ 1 →
      (st.2 = 0 → ∀ a < digitBase n, u.mem a = s.mem a) →
      (st.2 = 1 → OctStateAt G m k u) →
      (st.1 = 0 → 3 ^ L ≤ base3At u.mem (digitBase n) L + rem) →
      (∀ T cT, Sol T cT → st.2 = 1 ∨ (st.1 = 0 ∧ base3At u.mem (digitBase n) L ≤ targetVal T cT)) →
      let r_end := (Memory.spec 0).clientResult u
        (boundedWhile (fun _ (x : ℕ × ℕ) => x.1 = 0) guessStep (((n, k), m), L) rem st)
      let u_end := (Memory.spec 0).clientState u
        (boundedWhile (fun _ (x : ℕ × ℕ) => x.1 = 0) guessStep (((n, k), m), L) rem st)
      (∀ a < sepBase n, u_end.mem a = s.mem a) ∧
        r_end.2 ≤ 1 ∧
        (r_end.2 = 1 → OctStateAt G m k u_end) ∧
        (∀ T cT, Sol T cT → r_end.2 = 1) := by
    intro rem
    induction rem with
    | zero =>
      intro st u hlow _ _ hst2 _ hoct hbudget hcomp
      simp only [boundedWhile]
      refine ⟨hlow, hst2, hoct, fun T cT hsol => (hcomp T cT hsol).resolve_right fun ⟨hg0, _⟩ => ?_⟩
      have := base3At_lt u.mem (digitBase n) L
      have := hbudget hg0
      omega
    | succ rem ih =>
      intro st u hlow huW hdig hst2 hzero_mem hoct hbudget hcomp
      unfold boundedWhile
      by_cases hg : st.1 = 0
      · simp only [hg, ↓reduceIte]
        rw [clientResult_bind, clientState_bind]
        dsimp only [guessStep, GuessStepArgs.n, GuessStepArgs.L, GuessStepArgs.found]
        rw [clientResult_bind_read, clientState_bind_read]
        have hgs : ∀ (p q : Memory.Prog ℕ) (f : ℕ → Memory.Prog (ℕ × ℕ)),
            (if st.2 = 0 then p >>= f else q >>= f) = (if st.2 = 0 then p else q) >>= f :=
          fun _ _ _ => by split_ifs <;> rfl
        rw [hgs, clientResult_bind, clientState_bind,
          clientResult_bind, clientResult_pure, clientState_bind, clientState_pure]
        set leafP : Memory.Prog ℕ := if st.2 = 0 then leafProg (((n, k), m), L) else pure st.2
        set f' := (Memory.spec 0).clientResult u leafP
        set u_mid := (Memory.spec 0).clientState u leafP
        have hmid : (∀ a < sepBase n, u_mid.mem a = s.mem a) ∧
            WListSpec Wset L u_mid ∧
            (∀ j < L, u_mid.mem (digitBase n + j) = u.mem (digitBase n + j)) ∧
            f' ≤ 1 ∧
            (f' = 0 → ∀ a < digitBase n, u_mid.mem a = s.mem a) ∧
            (f' = 1 → OctStateAt G m k u_mid) ∧
            (∀ T cT, Sol T cT → f' = 1 ∨ base3At u.mem (digitBase n) L < targetVal T cT) := by
          by_cases hst2_0 : st.2 = 0
          · dsimp only [f', u_mid, leafP]; rw [ite_eq_left hst2_0]
            have hL_le := hW.card_le_n
            have hzero := hzero_mem hst2_0
            have huG : MatrixLoaded G u := hG.congr hlow
            have hu_col01 : ∀ v : Fin n, u.mem (colBase n + v.val) ≤ 1 :=
              fun v => (hzero _ (by wram_omega)).trans_le (hcol01 v)
            have hu_c0 : ∀ x y : Fin n, (prefixGraph G m).Adj x y → x ∉ Wset → y ∉ Wset →
                (u.mem (colBase n + x.val) == 1) ≠ (u.mem (colBase n + y.val) == 1) := by
              intro x y hadj hx hy
              rw [hzero _ (by wram_omega), hzero _ (by wram_omega)]
              exact hc₀_prop x y hadj hx hy
            obtain ⟨hleaf_le, hleaf_pres, hleaf_0, hleaf_1⟩ :=
              leafProg_spec (k := k) huG huW hdig hu_col01 hu_c0
            refine ⟨fun a ha => (hleaf_pres a (Or.inl ha)).trans (hlow a ha),
              huW.congr fun a ha1 ha2 => hleaf_pres a (Or.inr ⟨ha1, by wram_omega⟩),
              fun j hj => hleaf_pres _ (Or.inr ⟨by wram_omega, by wram_omega⟩),
              hleaf_le, fun hf0 a ha => (hleaf_0 hf0 a (by wram_omega)).trans (hzero a ha),
              hleaf_1, fun T cT hsol => ?_⟩
            by_cases hf1 : (Memory.spec 0).clientResult u (leafProg (((n, k), m), L)) = 1
            · exact Or.inl hf1
            · have hle_tar : base3At u.mem (digitBase n) L ≤ targetVal T cT :=
                ((hcomp T cT hsol).resolve_left (by omega)).2
              have hne_tar : base3At u.mem (digitBase n) L ≠ targetVal T cT := fun heq => by
                have hdig_eq' := eq_of_base3At_eq hdig
                  (fun j hj => by rw [hdgTarget_at T cT ⟨j, hj⟩]; split_ifs <;> decide) heq
                have hdig_u : ∀ j : Fin L, u.mem (digitBase n + j.val) =
                    if (⟨u.mem (wListBase n + j.val),
                        huW.entry_lt j.val j.isLt⟩ : Fin n) ∈ T then 0
                    else if cT ⟨u.mem (wListBase n + j.val),
                        huW.entry_lt j.val j.isLt⟩ then 2 else 1 := fun j => by
                  have hfin : (⟨u.mem (wListBase n + j.val),
                        huW.entry_lt j.val j.isLt⟩ : Fin n) =
                      ⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩ :=
                    Fin.ext (hzero _ (by wram_omega))
                  rw [hdig_eq' j.val j.isLt, hdgTarget_at T cT j, hfin]
                exact hf1
                  (leafProg_complete_at (k := k) huG huW hu_col01 hu_c0 hsol.1 hsol.2 hdig_u)
              exact Or.inr (by omega)
          · have hst2_1 : st.2 = 1 := by omega
            dsimp only [f', u_mid, leafP]
            rw [ite_eq_right hst2_0, clientResult_pure, clientState_pure, hst2_1]
            exact ⟨hlow, huW, fun _ _ => rfl, le_rfl, fun h => absurd h (by decide),
              fun _ => hoct hst2_1, fun _ _ _ => Or.inl rfl⟩
        obtain ⟨hm_low, hm_W, hm_dig, hm_le, hm_zero, hm_oct, hm_comp⟩ := hmid
        set done' := (Memory.spec 0).clientResult u_mid (incOdomProg (n, L))
        set u_odom := (Memory.spec 0).clientState u_mid (incOdomProg (n, L))
        have hodom_pre : ∀ a < digitBase n, u_odom.mem a = u_mid.mem a :=
          fun a ha => preservesAt_incOdomProg (Or.inl ha) u_mid
        have hodom := incOdomProg_base3At n L u_mid
        change done' ≤ 1 ∧ base3At u_odom.mem (digitBase n) L + done' * 3 ^ L =
            base3At u_mid.mem (digitBase n) L + 1 at hodom
        rw [base3At_congr hm_dig] at hodom
        have hbud := hbudget hg
        refine ih (done', f') u_odom
          (fun a ha => (hodom_pre a (by wram_omega)).trans (hm_low a ha))
          (hm_W.congr fun a _ ha2 => hodom_pre a ha2)
          (incOdomProg_digits_le n L fun j hj => (hm_dig j hj).trans_le (hdig j hj))
          hm_le
          (fun hf0 a ha => (hodom_pre a ha).trans (hm_zero hf0 a ha))
          (fun hf1 => (hm_oct hf1).congr fun a _ ha2 => hodom_pre a (by wram_omega))
          (fun hd0 => by dsimp only at hd0; rw [hd0, zero_mul, add_zero] at hodom; omega)
          (fun T cT hsol => ?_)
        dsimp only
        rcases hm_comp T cT hsol with hf1 | hlt_tar
        · exact Or.inl hf1
        · have htar_lt : targetVal T cT < 3 ^ L := base3At_lt _ (digitBase n) L
          have hd0 : done' = 0 := by_contra fun hne => by
            have hd1 : done' = 1 := by omega
            rw [hd1, one_mul] at hodom; omega
          refine Or.inr ⟨hd0, ?_⟩
          rw [hd0, zero_mul, add_zero] at hodom; omega
      · simp only [hg, ↓reduceIte]
        exact ⟨hlow, hst2, hoct, fun T cT hsol =>
          (hcomp T cT hsol).resolve_right fun ⟨hg0, _⟩ => hg hg0⟩
  obtain ⟨hlow_fin, hres_le, hres_sound, hres_comp⟩ := hloop (3 ^ L) (0, 0) s1
    (fun a ha => hs1_pre a (by wram_omega))
    (hW.congr fun a _ ha => hs1_pre a ha)
    (fun j hj => by rw [hs1.1 j hj]; decide)
    (by decide) (fun _ => hs1_pre) (fun h => absurd h (by decide))
    (fun _ => by rw [hbase3_s1, zero_add])
    (fun _ _ _ => Or.inr ⟨rfl, by rw [hbase3_s1]; exact Nat.zero_le _⟩)
  dsimp only [res, t, compressProg, CompressCfg.n]
  rw [clientResult_bind, clientResult_bind, clientResult_pure,
    clientState_bind, clientState_bind, clientState_pure]
  refine ⟨hlow_fin, hres_le, hres_sound, ?_⟩
  rintro ⟨T, hToct, hTk⟩
  obtain ⟨cT, hcT⟩ := isOddCycleTransversal_iff_exists_bool.mp hToct
  exact hres_comp T cT ⟨hTk, fun x y hadj hx hy => hcT hadj hx hy⟩

end Cslib.Algorithms.WordRAM.OddCycleTransversal
