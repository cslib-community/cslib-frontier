/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.CompressSpec
import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.Cost
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Outer iterative-compression loop correctness and cost bound

This module proves the full end-to-end specification and `680 * 3 ^ k * (n + 1) ^ 5` memory-cost
bound (`octProg_spec_and_cost`) for `octProg ()` by induction over the `n` vertex-addition rounds.

## Main results

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.octProg_spec_and_cost`: correctness, memory output
  witness, and exact memory-cost upper bound for `octProg ()`.
-/

public section

namespace Cslib.Algorithms.WordRAM.OddCycleTransversal

open SimpleGraph SimpleGraph.OddCycleTransversal
open Cslib.Algorithms.Lean.IterativeCompression
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map
attribute [local wram_arith] sepBase colBase wBase

/-! ### Outer vertex-addition loop and uniform Word-RAM program -/

private theorem memoryCost_buildWProg_le (d : ℕ × ℕ) (s : Memory.State) :
    memoryCost (buildWProg d) s ≤ 5 * (d.1 + 1) := by
  rcases d with ⟨n, m⟩
  unfold buildWProg
  have hstep : ∀ vL t, memoryCost (buildWListStep (n, vL)) t ≤ 2 := fun vL t => by
    unfold buildWListStep
    exact (memoryCost_bind_le (memoryCost_read _ t).le fun _ _ =>
      memoryCost_ite_le (le_refl 1) (Nat.zero_le _)).trans (by decide)
  exact (memoryCost_bind_le (memoryCost_copyRange_le ((sepBase n, wBase n), n) s) fun _ t1 =>
    memoryCost_bind_le (memoryCost_write _ _ t1).le fun _ t2 =>
      memoryCost_bind_le (memoryCost_iterate_le_of buildWListStep 2 n hstep n (0, 0) t2)
        fun _ t3 => (memoryCost_pure _ t3).le).trans (by dsimp only; omega)

private theorem iterate_fst_inv_cost {δ β : Type} (body : δ × (ℕ × β) → Memory.Prog (ℕ × β))
    (c : ℕ) (d : δ) (n : ℕ) (b₀ : β) (Inv : ℕ → β → Memory.State → Prop)
    (hstep : ∀ i < n, ∀ b t, Inv i b t →
      memoryCost (body (d, (i, b))) t ≤ c ∧
      ((Memory.spec 0).clientResult t (body (d, (i, b)))).1 = i + 1 ∧
      Inv (i + 1) ((Memory.spec 0).clientResult t (body (d, (i, b)))).2
        ((Memory.spec 0).clientState t (body (d, (i, b)))))
    {s : Memory.State} (h₀ : Inv 0 b₀ s) :
    memoryCost (iterate body d n (0, b₀)) s ≤ c * n ∧
      ((Memory.spec 0).clientResult s (iterate body d n (0, b₀))).1 = n ∧
      Inv n ((Memory.spec 0).clientResult s (iterate body d n (0, b₀))).2
        ((Memory.spec 0).clientState s (iterate body d n (0, b₀))) := by
  suffices aux : ∀ rem i b st, i + rem = n → Inv i b st →
      memoryCost (iterate body d rem (i, b)) st ≤ c * rem ∧
      ((Memory.spec 0).clientResult st (iterate body d rem (i, b))).1 = n ∧
      Inv n ((Memory.spec 0).clientResult st (iterate body d rem (i, b))).2
        ((Memory.spec 0).clientState st (iterate body d rem (i, b))) from
    aux n 0 b₀ s (Nat.zero_add n) h₀
  intro rem
  induction rem with
  | zero =>
    intro i b st hi hinv
    have hin : i = n := by omega
    subst hin; exact ⟨by simp [iterate], rfl, hinv⟩
  | succ rem ih =>
    intro i b st hi hinv
    dsimp only [iterate]
    rw [memoryCost_bind', clientResult_bind, clientState_bind, Nat.mul_succ]
    obtain ⟨hc1, hfst, hinv1⟩ := hstep i (by omega) b st hinv
    set r1 := (Memory.spec 0).clientResult st (body (d, (i, b)))
    set s1 := (Memory.spec 0).clientState st (body (d, (i, b)))
    have hr1 : r1 = (i + 1, r1.2) := Prod.ext hfst rfl
    obtain ⟨hcm, hfst_end, hinv_end⟩ := ih (i + 1) r1.2 s1 (by omega) hinv1
    rw [hr1]
    exact ⟨by omega, hfst_end, hinv_end⟩

private theorem octProg_cost_arith (n k : ℕ) :
    1 + (1 + ((octScratch n + 1) + (n + (n + 655 * 3 ^ k * (n + 1) ^ 4 * n)))) ≤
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
  intro s₀ res t
  have hs₀_1 : s₀.mem 1 = n := rfl
  have hs₀_2 : s₀.mem 2 = k := rfl
  have hs₀_fr : s₀.frontier = 3 + n * n := by
    simp only [s₀, Memory.State.init, length_encodeInput]; omega
  set s_al := (Memory.spec 0).clientState s₀ (Memory.alloc (octScratch n))
  have hs_al_pre : ∀ a < 3 + n * n, s_al.mem a = s₀.mem a := fun a ha =>
    Memory.mem_step_of_lt_frontier s₀ (.alloc (octScratch n)) (hs₀_fr ▸ ha) (by simp)
  set s_sep := (Memory.spec 0).clientState s_al (fillConstProg (sepBase n) 0 n)
  have hs_sep := fillConstProg_state (sepBase n) 0 n s_al
  set s_col := (Memory.spec 0).clientState s_sep (fillConstProg (colBase n) 0 n)
  have hs_col := fillConstProg_state (colBase n) 0 n s_sep
  have hs_col_G : MatrixLoaded G s_col := (matrixLoaded_init G k).congr fun a ha =>
    (hs_col.2 a (Or.inl (by wram_omega))).trans
      ((hs_sep.2 a (Or.inl ha)).trans (hs_al_pre a ha))
  have hoct0 : OctStateAt G 0 k s_col := by
    have hsep0 : ∀ v : Fin n, s_col.mem (sepBase n + v.val) = 0 := fun v =>
      (hs_col.2 _ (Or.inl (by wram_omega))).trans (hs_sep.1 v.val v.isLt)
    have hcol0 : ∀ v : Fin n, s_col.mem (colBase n + v.val) = 0 := fun v => hs_col.1 v.val v.isLt
    refine ⟨fun v => ⟨by rw [hsep0]; decide, by rw [hcol0]; decide⟩, ?_⟩
    have hempty : (Finset.univ.filter fun v : Fin n => s_col.mem (sepBase n + v.val) = 1) = ∅ := by
      ext v; simp [hsep0 v]
    dsimp only; rw [hempty]
    exact ⟨Nat.zero_le k, fun _ _ hadj => absurd hadj.2.1 (Nat.not_lt_zero _)⟩
  have hp1_4 : n + 1 ≤ (n + 1) ^ 4 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 1 ≤ 4)
  have hpow3 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  let LoopInv (m alive : ℕ) (st : Memory.State) : Prop :=
    MatrixLoaded G st ∧
    alive ≤ 1 ∧
    (alive = 1 → OctStateAt G m k st) ∧
    (alive = 0 → ¬ ∃ T : Finset (Fin n), G.IsOddCycleTransversal (T : Set (Fin n)) ∧ T.card ≤ k)
  have hstep : ∀ m < n, ∀ alive st, LoopInv m alive st →
      memoryCost (octStep ((n, k), (m, alive))) st ≤ 655 * 3 ^ k * (n + 1) ^ 4 ∧
      ((Memory.spec 0).clientResult st (octStep ((n, k), (m, alive)))).1 = m + 1 ∧
      LoopInv (m + 1) ((Memory.spec 0).clientResult st (octStep ((n, k), (m, alive)))).2
        ((Memory.spec 0).clientState st (octStep ((n, k), (m, alive)))) := by
    intro m hm_lt alive st ⟨hG_st, hal_le, hal1, hal0⟩
    unfold octStep
    dsimp only [OctStepArgs.n, OctStepArgs.k, OctStepArgs.m, OctStepArgs.alive]
    have hcs0 : (Memory.spec 0).clientState st (Memory.read 0) = st := rfl
    rw [memoryCost_bind', memoryCost_read, hcs0, clientResult_bind_read, clientState_bind_read]
    by_cases hal : alive = 1
    · rw [ite_eq_left hal, memoryCost_bind', clientResult_bind, clientState_bind]
      obtain ⟨h01_st, hS_card, hS_prop⟩ := hal1 hal
      set S : Finset (Fin n) := Finset.univ.filter fun v => st.mem (sepBase n + v.val) = 1
      let Wset : Finset (Fin n) := insert ⟨m, hm_lt⟩ S
      obtain ⟨htW_low, hW⟩ := buildWProg_spec hm_lt fun v => (h01_st v).1
      set L := (Memory.spec 0).clientResult st (buildWProg (n, m))
      set tW := (Memory.spec 0).clientState st (buildWProg (n, m))
      have hL_le_n : L ≤ n := hW.card_le_n
      have hL_le_k1 : L ≤ k + 1 :=
        hW.card_eq ▸ (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hS_card 1)
      have hG_tW : MatrixLoaded G tW := hG_st.congr fun a ha => htW_low a (by wram_omega)
      have hbw := memoryCost_buildWProg_le (n, m) st; dsimp only at hbw
      have hcW_prop : ∀ u v : Fin n, (prefixGraph G (m + 1)).Adj u v →
          u ∉ Wset → v ∉ Wset →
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
      · rw [ite_eq_left hLk, clientResult_bind_write, clientState_bind_write, clientResult_pure,
          clientState_pure]
        have hw_mc : memoryCost (do Memory.write (sepBase n + m) 1; pure (m + 1, 1)) tW ≤ 1 :=
          le_refl 1
        dsimp only [LoopInv]
        refine ⟨by nlinarith [hp1_4, hpow3], rfl,
          hG_tW.congr fun a ha => Function.update_of_ne (by omega) _ _, by decide, fun _ => ?_,
          fun h0 => absurd h0 (by decide)⟩
        refine ⟨fun v => ⟨?_, ?_⟩, ?_⟩
        · dsimp only
          by_cases hvm : v.val = m
          · rw [hvm, Function.update_self]
          · rw [Function.update_of_ne (by omega), htW_low _ (by wram_omega)]; exact (h01_st v).1
        · dsimp only
          rw [Function.update_of_ne (by wram_omega), htW_low _ (by wram_omega)]; exact (h01_st v).2
        · dsimp only
          have hS_new : (Finset.univ.filter fun v : Fin n =>
              Function.update tW.mem (sepBase n + m) 1 (sepBase n + v.val) = 1) = Wset := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Wset, Finset.mem_insert, S]
            by_cases hvm : v.val = m
            · subst hvm; simp [Function.update_self]
            · have hne : v ≠ ⟨m, hm_lt⟩ := fun h => hvm (congrArg Fin.val h)
              rw [Function.update_of_ne (by omega), htW_low _ (by wram_omega)]
              simp [hne]
          rw [hS_new, ← hW.card_eq]
          refine ⟨hLk, fun u v hadj huW hvW => ?_⟩
          rw [Function.update_of_ne (by wram_omega), Function.update_of_ne (by wram_omega)]
          exact hcW_prop u v hadj huW hvW
      · rw [ite_eq_right hLk, ite_eq_left hL_le_n, clientResult_bind, clientResult_pure,
          clientState_bind, clientState_pure]
        have hcp := memoryCost_compressProg_le (d := (((n, k), m + 1), L)) hL_le_n tW
        dsimp only [CompressCfg.n] at hcp
        have hcp_map : memoryCost
            (do let ok ← compressProg (((n, k), m + 1), L); pure (m + 1, ok)) tW ≤
            215 * 3 ^ L * (n + 1) ^ 4 :=
          (memoryCost_bind_le hcp fun _ u => (memoryCost_pure _ u).le).trans (by omega)
        have hpowL : 3 ^ L = 3 * 3 ^ k := by
          rw [(show L = k + 1 by omega), pow_succ, Nat.mul_comm]
        rw [hpowL] at hcp_map
        have hcol01_tW : ∀ v : Fin n, tW.mem (colBase n + v.val) ≤ 1 := fun v =>
          (htW_low _ (by wram_omega)).trans_le (h01_st v).2
        obtain ⟨hcp_low, hcp_le, hcp_sound, hcp_comp⟩ :=
          compressProg_spec (k := k) (m := m + 1) hG_tW hW hcol01_tW hcW_prop
        dsimp only [LoopInv]
        refine ⟨by nlinarith [hp1_4, hpow3], rfl, hG_tW.congr hcp_low, hcp_le, hcp_sound,
          fun hok0 ⟨T, hToct, hTk⟩ => ?_⟩
        have h1 := hcp_comp ⟨T, hToct.anti (prefixGraph_le G (m + 1)), hTk⟩
        omega
    · rw [ite_eq_right hal]
      have hcost_pure : memoryCost (pure (m + 1, 0) : Memory.Prog (ℕ × ℕ)) st = 0 := rfl
      rw [hcost_pure]
      simp only [client_simps, LoopInv]
      exact ⟨by nlinarith [hp1_4, hpow3], trivial, hG_st, by decide,
        fun h => absurd h (by decide), fun _ => hal0 (by omega)⟩
  obtain ⟨hiter_cost, _, _, hal_end_le, hal_end_1, hal_end_0⟩ := iterate_fst_inv_cost octStep
    (655 * 3 ^ k * (n + 1) ^ 4) (n, k) n 1 LoopInv hstep
    ⟨hs_col_G, by decide, fun _ => hoct0, fun h => absurd h (by decide)⟩
  set ma_end := (Memory.spec 0).clientResult s_col (iterate octStep (n, k) n (0, 1))
  set s_end := (Memory.spec 0).clientState s_col (iterate octStep (n, k) n (0, 1))
  have hres_eq : res = ma_end.2 := by
    change (Memory.spec 0).clientResult s₀ (octProg ()) = ma_end.2
    unfold octProg
    rw [clientResult_bind_read, clientResult_bind_read, hs₀_1, hs₀_2, clientResult_bind,
      clientResult_bind, clientResult_bind, clientResult_bind, clientResult_pure]
  have ht_eq : t = s_end := by
    change (Memory.spec 0).clientState s₀ (octProg ()) = s_end
    unfold octProg
    rw [clientState_bind_read, clientState_bind_read, hs₀_1, hs₀_2, clientState_bind,
      clientState_bind, clientState_bind, clientState_bind, clientState_pure]
  have htotal_cost : memoryCost (octProg ()) s₀ ≤ 680 * 3 ^ k * (n + 1) ^ 5 := by
    unfold octProg
    have hr1 : (Memory.spec 0).clientResult s₀ (Memory.read 1) = n := hs₀_1
    have hcs1 : (Memory.spec 0).clientState s₀ (Memory.read 1) = s₀ := rfl
    have hr2 : (Memory.spec 0).clientResult s₀ (Memory.read 2) = k := hs₀_2
    have hcs2 : (Memory.spec 0).clientState s₀ (Memory.read 2) = s₀ := rfl
    rw [memoryCost_bind', memoryCost_read, hr1, hcs1, memoryCost_bind', memoryCost_read, hr2, hcs2,
      memoryCost_bind', memoryCost_alloc]
    refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left ?_ _) _) _).trans
      (octProg_cost_arith n k)
    rw [memoryCost_bind', memoryCost_bind']
    have h1 := memoryCost_fillConstProg_le (sepBase n) 0 n s_al
    have h2 := memoryCost_fillConstProg_le (colBase n) 0 n s_sep
    have h3 : memoryCost (do let res ← iterate octStep (n, k) n (0, 1); pure res.2) s_col ≤
        655 * 3 ^ k * (n + 1) ^ 4 * n :=
      (memoryCost_bind_le hiter_cost fun _ u => (memoryCost_pure _ u).le).trans (by omega)
    change memoryCost (fillConstProg (sepBase n) 0 n) s_al +
      (memoryCost (fillConstProg (colBase n) 0 n) s_sep +
        memoryCost (do let res ← iterate octStep (n, k) n (0, 1); pure res.2) s_col) ≤ _
    omega
  rw [hres_eq, ht_eq]
  refine ⟨htotal_cost, hal_end_le, ⟨fun h1 => ?_, fun hex => by_contra fun hne =>
    hal_end_0 (by omega) hex⟩, hal_end_1⟩
  obtain ⟨_, hcard, hprop⟩ := hal_end_1 h1
  refine ⟨Finset.univ.filter fun v : Fin n => s_end.mem (sepBase n + v.val) = 1,
    isOddCycleTransversal_iff_exists_bool.mpr ⟨fun v => s_end.mem (colBase n + v.val) == 1,
      fun u v hadj hu hv => hprop u v ((prefixGraph_of_le G (le_refl n)).symm ▸ hadj) hu hv⟩,
    hcard⟩

end Cslib.Algorithms.WordRAM.OddCycleTransversal
