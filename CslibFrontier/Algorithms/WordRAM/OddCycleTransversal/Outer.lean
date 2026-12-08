/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.CompressSpec
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Outer iterative-compression loop framed specification

This module proves the single-pass `Memory.FramedTriple` specification `octProg_framedTriple` for
`octProg ()` — simultaneously discharging history admissibility (`ValidHistory`), the
`680 * 3 ^ k * (n + 1) ^ 5` memory-cost bound, and functional correctness — and projects
`octProg_spec_and_cost` from it.

## Main results

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.inputFits_encodeInput`: `InputFits` certificate for
  `encodeInput G k`.
* `Cslib.Algorithms.WordRAM.OddCycleTransversal.octProg_framedTriple`: single-pass framed triple
  for `octProg ()` from `Memory.State.init (encodeInput G k)`.
* `Cslib.Algorithms.WordRAM.OddCycleTransversal.octProg_spec_and_cost`: correctness, memory output
  witness, and exact memory-cost upper bound for `octProg ()`.
-/

public section

namespace Cslib.Algorithms.WordRAM.OddCycleTransversal

open SimpleGraph SimpleGraph.OddCycleTransversal
open Cslib.Algorithms.Lean.IterativeCompression
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

attribute [local wram_arith] octWorkspace octScratch splitCount sepBase colBase wBase

/-! ### Outer vertex-addition loop and uniform Word-RAM program -/

private theorem octProg_cost_arith (n k : ℕ) :
    (((n + (n + 655 * 3 ^ k * (n + 1) ^ 4 * n)) + (octScratch n + 1)) + 1) + 1 ≤
      680 * 3 ^ k * (n + 1) ^ 5 := by
  have hpow3 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  have hscr_le : octScratch n + 1 ≤ 22 * (n + 1) ^ 5 := by
    unfold octScratch splitCount
    nlinarith [Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 2 ≤ 5)]
  have hn_le : n ≤ (n + 1) ^ 5 :=
    (Nat.le_succ n).trans (by simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 1 ≤ 5))
  have hmul_n : 655 * 3 ^ k * (n + 1) ^ 4 * n ≤ 655 * 3 ^ k * (n + 1) ^ 5 := by
    calc 655 * 3 ^ k * (n + 1) ^ 4 * n
        ≤ 655 * 3 ^ k * (n + 1) ^ 4 * (n + 1) := Nat.mul_le_mul_left _ (Nat.le_succ n)
      _ = 655 * 3 ^ k * (n + 1) ^ 5 := by ring
  have hp5_pos : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow 5 (n + 1) (Nat.succ_pos n)
  nlinarith

private structure OctLoopInv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k m alive : ℕ) (st : Memory.State) : Prop where
  matrix : MatrixLoaded G st
  alive_le : alive ≤ 1
  oct_of_alive : alive = 1 → OctStateAt G m k st
  no_sol_of_dead : alive = 0 →
    ¬ ∃ T : Finset (Fin n), G.IsOddCycleTransversal (T : Set (Fin n)) ∧ T.card ≤ k

private theorem octStep_framedTriple {w n k m alive : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {st : Memory.State}
    (hs : MemReady w n st) (hm_lt : m < n) (hinv : OctLoopInv G k m alive st) :
    Memory.FramedTriple w st (octStep ((n, k), (m, alive))) (655 * 3 ^ k * (n + 1) ^ 4)
      (Set.Ici (sepBase n)) fun ma' st' =>
      ma'.1 = m + 1 ∧ OctLoopInv G k (m + 1) ma'.2 st' := by
  have hw := hs.1.frontier_fits.of_le hs.2
  have hfr0 := hs.2
  have hp1_4 : n + 1 ≤ (n + 1) ^ 4 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 1 ≤ 4)
  have hpow3 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  unfold octStep
  dsimp only [OctStepArgs.n, OctStepArgs.k, OctStepArgs.m, OctStepArgs.alive]
  refine (Memory.FramedTriple.read_bind (c := 5 * (n + 1) + 215 * (3 * 3 ^ k) * (n + 1) ^ 4)
    (by wram_omega) ?_).mono (by nlinarith) fun _ _ => id
  by_cases hal : alive = 1
  · rw [ite_eq_left hal]
    obtain ⟨h01_st, hS_card, hS_prop⟩ := hinv.oct_of_alive hal
    set S : Finset (Fin n) := Finset.univ.filter fun v => st.mem (sepBase n + v.val) = 1
    let Wset : Finset (Fin n) := insert ⟨m, hm_lt⟩ S
    refine oct_call hs (c₂ := 215 * (3 * 3 ^ k) * (n + 1) ^ 4)
      (buildWProg_spec hm_lt hs fun v => (h01_st v).1) (by region_omega)
      fun L tW hrtW hW hmW => ?_
    have hfrW := hrtW.2
    have htW_low : ∀ a < wBase n, tW.mem a = st.mem a :=
      fun a ha => hmW.2 a (by wram_omega) (by region_omega)
    have hL_le_n : L ≤ n := hW.card_le_n
    have hL_le_k1 : L ≤ k + 1 :=
      hW.card_eq ▸ (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hS_card 1)
    have hG_tW : MatrixLoaded G tW := hinv.matrix.of_modifies hfr0 hmW
      fun a ha => by region_omega
    have hcW_prop : ∀ u v : Fin n, (prefixGraph G (m + 1)).Adj u v → u ∉ Wset → v ∉ Wset →
        (tW.mem (colBase n + u.val) == 1) ≠ (tW.mem (colBase n + v.val) == 1) := by
      intro u v ⟨hadj, hum1, hvm1⟩ huW hvW
      have hum : u.val ≠ m :=
        fun h => huW ((Fin.ext h : u = ⟨m, hm_lt⟩) ▸ Finset.mem_insert_self _ _)
      have hvm : v.val ≠ m :=
        fun h => hvW ((Fin.ext h : v = ⟨m, hm_lt⟩) ▸ Finset.mem_insert_self _ _)
      rw [htW_low _ (by wram_omega), htW_low _ (by wram_omega)]
      exact hS_prop u v ⟨hadj, by omega, by omega⟩
        (fun h => huW (Finset.mem_insert_of_mem h)) (fun h => hvW (Finset.mem_insert_of_mem h))
    by_cases hLk : L ≤ k
    · rw [ite_eq_left hLk]
      refine Memory.FramedTriple.mono (c := 1) ?_ (by nlinarith) fun _ _ => id
      refine Memory.FramedTriple.write_bind_of_mem (c := 0) (by wram_omega)
        (hw.of_le (by wram_omega)) (by region_omega) (.pure ?_)
      refine ⟨rfl, hG_tW.congr fun a ha => Function.update_of_ne (by omega) _ _, le_rfl,
        fun _ => ?_, fun h0 => absurd h0 Nat.one_ne_zero⟩
      have hS_new : (Finset.univ.filter fun v : Fin n =>
          Function.update tW.mem (sepBase n + m) 1 (sepBase n + v.val) = 1) = Wset := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Wset, Finset.mem_insert, S]
        by_cases hvm : v.val = m
        · subst hvm
          simp [Function.update_self]
        · have hne : v ≠ ⟨m, hm_lt⟩ := fun h => hvm (congrArg Fin.val h)
          rw [Function.update_of_ne (by omega), htW_low _ (by wram_omega)]
          simp [hne]
      refine ⟨fun v => ⟨?_, ?_⟩, ?_⟩
      · dsimp only
        by_cases hvm : v.val = m
        · rw [hvm, Function.update_self]
        · rw [Function.update_of_ne (by omega), htW_low _ (by wram_omega)]
          exact (h01_st v).1
      · dsimp only
        rw [Function.update_of_ne (by wram_omega), htW_low _ (by wram_omega)]
        exact (h01_st v).2
      · dsimp only
        rw [hS_new, ← hW.card_eq]
        exact ⟨hLk, fun u v hadj huW hvW => by
          rw [Function.update_of_ne (by wram_omega), Function.update_of_ne (by wram_omega)]
          exact hcW_prop u v hadj huW hvW⟩
    · rw [ite_eq_right hLk, ite_eq_left hL_le_n]
      have hcol01_tW : ∀ v : Fin n, tW.mem (colBase n + v.val) ≤ 1 :=
        fun v => (htW_low _ (by wram_omega)).trans_le (h01_st v).2
      refine (Memory.FramedTriple.call (c₂ := 0)
        (compressProg_spec (k := k) (m := m + 1) hrtW hG_tW hW hcol01_tW hcW_prop)
        subset_rfl fun ok t_end ⟨hok_le, hok_oct, hok_comp⟩ hm_cp =>
        .pure ⟨rfl, hG_tW.of_modifies hfrW hm_cp fun a ha => by region_omega,
          hok_le, hok_oct, fun hok0 ⟨T, hToct, hTk⟩ => by
            have := hok_comp ⟨T, hToct.anti (prefixGraph_le G (m + 1)), hTk⟩
            omega⟩).mono
        (by rw [show L = k + 1 by omega, pow_succ]; linarith) fun _ _ => id
  · rw [ite_eq_right hal]
    exact (Memory.FramedTriple.pure ⟨rfl, hinv.matrix, Nat.zero_le 1,
      fun h => absurd h Nat.zero_ne_one,
      fun _ => hinv.no_sol_of_dead (by have := hinv.alive_le; omega)⟩).mono
      (Nat.zero_le _) fun _ _ => id

/-- `encodeInput G k` satisfies `InputFits` when `Fits w (octWorkspace n)` and `Fits w k`. -/
theorem inputFits_encodeInput {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {k w : ℕ} (hw : Fits w (octWorkspace n)) (hk : Fits w k) :
    InputFits w (encodeInput G k) := by
  refine ⟨hw.of_le (by simp only [length_encodeInput, octWorkspace]; omega), fun u hu => ?_⟩
  simp only [encodeInput, List.mem_cons, encodeAdjMatrix, List.mem_ofFn] at hu
  rcases hu with rfl | rfl | ⟨_, rfl⟩
  · exact hw.of_le (by wram_omega)
  · exact hk
  · split_ifs
    exacts [hw.of_le (by wram_omega), fits_zero w]

/-- Single-pass framed specification for `octProg ()`: certifies `Memory.spec w` history
admissibility, the `680 * 3 ^ k * (n + 1) ^ 5` memory-cost bound, decision equivalence, and output
witnesses in `sepBase`/`colBase`. -/
theorem octProg_framedTriple {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {k w : ℕ}
    (hw : Fits w (octWorkspace n)) (hk : Fits w k) :
    let s₀ := Memory.State.init (encodeInput G k)
    Memory.FramedTriple w s₀ (octProg ()) (680 * 3 ^ k * (n + 1) ^ 5) Set.univ fun res t =>
      res ≤ 1 ∧
      (res = 1 ↔ ∃ T : Finset (Fin n), G.IsOddCycleTransversal (T : Set (Fin n)) ∧ T.card ≤ k) ∧
      (res = 1 → OctStateAt G n k t) := by
  intro s₀
  have hfr0 : s₀.frontier = 3 + n * n := by
    simp only [s₀, Memory.State.init, length_encodeInput]
    omega
  have hwf0 : Memory.WellFormed w s₀ :=
    Memory.wellFormed_init (inputFits_encodeInput G hw hk)
      (hw.of_le (by wram_omega [length_encodeInput G k]))
  unfold octProg
  refine Memory.FramedTriple.mono
    (c := (((n + (n + 655 * 3 ^ k * (n + 1) ^ 4 * n)) + (octScratch n + 1)) + 1) + 1)
    ?_ (octProg_cost_arith n k) fun _ _ => id
  refine Memory.FramedTriple.read_bind (by omega) ?_
  rw [show s₀.mem 1 = n from rfl]
  refine Memory.FramedTriple.read_bind (by omega) ?_
  rw [show s₀.mem 2 = k from rfl]
  have hal_fit : Fits w (s₀.frontier + octScratch n) := by
    rw [hfr0, frontier_add_octScratch]
    exact hw
  refine Memory.FramedTriple.alloc_bind hal_fit ?_
  set s_al : Memory.State := (Memory.step s₀ (.alloc (octScratch n))).1
  have hs_al : MemReady w n s_al :=
    ⟨hwf0.step (o := .alloc (octScratch n)) hal_fit,
      ((congrArg (· + octScratch n) hfr0).trans (frontier_add_octScratch n)).ge⟩
  have hG_al : MatrixLoaded G s_al := (matrixLoaded_init G k).congr fun a ha =>
    Memory.mem_step_of_lt_frontier s₀ (.alloc (octScratch n)) (hfr0 ▸ ha) (by simp)
  refine oct_call hs_al (c₂ := n + 655 * 3 ^ k * (n + 1) ^ 4 * n)
    (oct_fillZero hs_al (by wram_omega)) (Set.subset_univ _)
    fun _ s_sep hs_sep hsep0 hm_sep => ?_
  refine oct_call hs_sep (c₂ := 655 * 3 ^ k * (n + 1) ^ 4 * n)
    (oct_fillZero hs_sep (by wram_omega)) (Set.subset_univ _)
    fun _ s_col hs_col hcol0 hm_col => ?_
  have hG_col : MatrixLoaded G s_col :=
    (hG_al.of_modifies hs_al.2 hm_sep fun a ha => by region_omega).of_modifies
      hs_sep.2 hm_col fun a ha => by region_omega
  have hoct0 : OctStateAt G 0 k s_col := by
    have hsep0' : ∀ v : Fin n, s_col.mem (sepBase n + v.val) = 0 := fun v =>
      (hm_col.2 _ (by wram_omega [hs_sep.2]) (by region_omega)).trans (hsep0 v.val v.isLt)
    refine ⟨fun v => ⟨(hsep0' v).trans_le (Nat.zero_le 1),
      (hcol0 v.val v.isLt).trans_le (Nat.zero_le 1)⟩, ?_⟩
    dsimp only
    rw [Finset.filter_eq_empty_iff.mpr fun v _ => (hsep0' v).trans_ne Nat.zero_ne_one]
    exact ⟨Nat.zero_le k, fun _ _ hadj => absurd hadj.2.1 (Nat.not_lt_zero _)⟩
  refine Memory.FramedTriple.call (c₂ := 0)
    (oct_iterate_framed (c := 655 * 3 ^ k * (n + 1) ^ 4) (S := Set.Ici (sepBase n))
      (fun m ma st => ma.1 = m ∧ OctLoopInv G k m ma.2 st) hs_col
      ⟨rfl, hG_col, le_rfl, fun _ => hoct0, fun h => absurd h Nat.one_ne_zero⟩
      (fun m hm ma st hrt ⟨hma, hinv⟩ _ => by
        rcases ma with ⟨m', alive⟩
        dsimp only at hma
        subst m'
        exact octStep_framedTriple hrt hm hinv)
      fun _ _ _ h _ => h.2)
    (Set.subset_univ _) fun ma_end s_end hinv _ => .pure ⟨hinv.alive_le, ⟨fun h1 => ?_, fun hex =>
      by_contra fun hne => hinv.no_sol_of_dead
        (Nat.lt_one_iff.mp (lt_of_le_of_ne hinv.alive_le hne)) hex⟩,
      hinv.oct_of_alive⟩
  obtain ⟨_, hcard, hprop⟩ := hinv.oct_of_alive h1
  exact ⟨Finset.univ.filter fun v : Fin n => s_end.mem (sepBase n + v.val) = 1,
    isOddCycleTransversal_iff_exists_bool.mpr ⟨fun v => s_end.mem (colBase n + v.val) == 1,
      fun u v hadj hu hv => hprop u v ((prefixGraph_of_le G le_rfl).symm ▸ hadj) hu hv⟩, hcard⟩

/-- End-to-end cost bound and functional correctness specification for `octProg ()`. -/
theorem octProg_spec_and_cost {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) :
    let s₀ := Memory.State.init (encodeInput G k)
    let res := (Memory.spec 0).clientResult s₀ (octProg ())
    let t := (Memory.spec 0).clientState s₀ (octProg ())
    memoryCost (octProg ()) s₀ ≤ 680 * 3 ^ k * (n + 1) ^ 5 ∧
      res ≤ 1 ∧
      (res = 1 ↔ ∃ T : Finset (Fin n), G.IsOddCycleTransversal (T : Set (Fin n)) ∧ T.card ≤ k) ∧
      (res = 1 → OctStateAt G n k t) := by
  let M := max (octWorkspace n) k
  let w := Nat.log 2 M + 1
  have hM : M < 2 ^ w := Nat.lt_pow_succ_log_self Nat.one_lt_two M
  have hw : Fits w (octWorkspace n) := Nat.lt_of_le_of_lt (le_max_left _ _) hM
  have hk : Fits w k := Nat.lt_of_le_of_lt (le_max_right _ _) hM
  obtain ⟨_, hcost, _, hle, hiff, hoct⟩ :=
    framedTriple_iff_realization.mp (octProg_framedTriple G hw hk)
  exact ⟨hcost, hle, hiff, hoct⟩

end Cslib.Algorithms.WordRAM.OddCycleTransversal
