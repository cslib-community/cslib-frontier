/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.NetworkProg
import CslibFrontier.Algorithms.WordRAM.ResidualBfs.Semantics
import Mathlib.Tactic.Linarith

/-!
# Split-network semantics, BFS, and minimum-separator correctness

This module proves that `minSepProg` computes a minimum vertex cut in `splitNet` via layered BFS
and unit-capacity flow augmentation on the `(2n + 2)`-vertex split network. It depends only on
`NetworkProg` and builds in parallel with `CompressProg`, `Validity`, and `LeafSubroutines`.

## Main definitions

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.splitNet`: exact `FlowNetwork` modeled in memory.

## Main results

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.minSepProg_spec`: correctness, cut-capacity bound,
  and memory-extraction specification of `minSepProg`.
-/

public section

namespace Cslib.Algorithms.WordRAM.OddCycleTransversal

open SimpleGraph Cslib.Algorithms.WordRAM.ResidualBfs
open Cslib.Algorithms.Lean.MaxFlow Cslib.Algorithms.Lean.IterativeCompression
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-- Vertex-split `FlowNetwork` matching the in-memory `keepBase`/`flipBase`/`wBase` arrays. -/
@[expose] noncomputable def splitNet {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) : Network (Fin (splitCount n)) where
  s := ⟨0, by dsimp only [splitCount]; omega⟩
  t := ⟨1, by dsimp only [splitCount]; omega⟩
  cap x y :=
    if x.val = 0 then
      if 2 ≤ y.val ∧ y.val < n + 2 then
        if s.mem (keepBase n + (y.val - 2)) = 1 then n + 1 else 0
      else 0
    else if y.val = 1 then
      if n + 2 ≤ x.val ∧ x.val < splitCount n then
        if s.mem (flipBase n + (x.val - (n + 2))) = 1 then n + 1 else 0
      else 0
    else if 2 ≤ x.val ∧ x.val < n + 2 then
      if y.val = x.val + n then
        if s.mem (wBase n + (x.val - 2)) = 0 then 1 else 0
      else 0
    else if h : n + 2 ≤ x.val ∧ x.val < splitCount n ∧ 2 ≤ y.val ∧ y.val < n + 2 then
      let u : Fin n := ⟨x.val - (n + 2), by dsimp only [splitCount] at h; omega⟩
      let v : Fin n := ⟨y.val - 2, by omega⟩
      if (prefixGraph G m).Adj u v then n + 1 else 0
    else 0

private theorem splitNet_congr {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m : ℕ)
    {s₁ s₂ : Memory.State} (h : ∀ a < flowBase n, s₁.mem a = s₂.mem a) :
    splitNet G m s₁ = splitNet G m s₂ := by
  unfold splitNet
  congr 1
  funext x y
  dsimp only
  by_cases h1 : x.val = 0
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : 2 ≤ y.val ∧ y.val < n + 2
    · rw [ite_eq_left h2, ite_eq_left h2,
        h (keepBase n + (y.val - 2)) (by dsimp only [keepBase, flowBase]; omega)]
    · rw [ite_eq_right h2, ite_eq_right h2]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : y.val = 1
    · rw [ite_eq_left h2, ite_eq_left h2]
      by_cases h3 : n + 2 ≤ x.val ∧ x.val < splitCount n
      · rw [ite_eq_left h3, ite_eq_left h3,
          h (flipBase n + (x.val - (n + 2)))
            (by dsimp only [flipBase, flowBase, splitCount] at h3 ⊢; omega)]
      · rw [ite_eq_right h3, ite_eq_right h3]
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : 2 ≤ x.val ∧ x.val < n + 2
      · rw [ite_eq_left h3, ite_eq_left h3]
        by_cases h4 : y.val = x.val + n
        · rw [ite_eq_left h4, ite_eq_left h4,
            h (wBase n + (x.val - 2)) (by dsimp only [wBase, flowBase]; omega)]
        · rw [ite_eq_right h4, ite_eq_right h4]
      · rw [ite_eq_right h3, ite_eq_right h3]

private theorem cap_splitNet_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) (x y : Fin (splitCount n)) :
    (splitNet G m s).cap x y ≤ n + 1 := by
  unfold splitNet
  dsimp only
  split_ifs <;> omega

private theorem clientResult_readSplitCap {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {m : ℕ} {s : Memory.State} (hG : MatrixLoaded G s) (x y : Fin (splitCount n)) :
    (Memory.spec 0).clientResult s (readSplitCap (((n, m), x.val), y.val)) =
      (splitNet G m s).cap x y ∧
    (Memory.spec 0).clientState s (readSplitCap (((n, m), x.val), y.val)) = s := by
  refine ⟨?_, clientState_readSplitCap _ s⟩
  unfold readSplitCap splitNet
  dsimp only
  rw [clientResult_bind_read]
  by_cases h1 : x.val = 0
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : 2 ≤ y.val ∧ y.val < n + 2
    · rw [ite_eq_left h2, ite_eq_left h2, clientResult_bind_read]
      split_ifs <;> simp only [client_simps]
    · rw [ite_eq_right h2, ite_eq_right h2]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : y.val = 1
    · rw [ite_eq_left h2, ite_eq_left h2]
      by_cases h3 : n + 2 ≤ x.val ∧ x.val < splitCount n
      · rw [ite_eq_left h3, ite_eq_left h3, clientResult_bind_read]
        split_ifs <;> simp only [client_simps]
      · rw [ite_eq_right h3, ite_eq_right h3]; rfl
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : 2 ≤ x.val ∧ x.val < n + 2
      · rw [ite_eq_left h3, ite_eq_left h3]
        by_cases h4 : y.val = x.val + n
        · rw [ite_eq_left h4, ite_eq_left h4, clientResult_bind_read]
          split_ifs <;> simp only [client_simps]
        · rw [ite_eq_right h4, ite_eq_right h4]; rfl
      · rw [ite_eq_right h3, ite_eq_right h3]
        by_cases h4 : n + 2 ≤ x.val ∧ x.val < splitCount n ∧ 2 ≤ y.val ∧ y.val < n + 2
        · rw [ite_eq_left h4, dite_eq_left h4]
          let u : Fin n := ⟨x.val - (n + 2), by dsimp only [splitCount] at h4; omega⟩
          let v : Fin n := ⟨y.val - 2, by omega⟩
          have hmem := hG u v
          dsimp only [u, v] at hmem
          by_cases hm : x.val - (n + 2) < m ∧ y.val - 2 < m
          · rw [ite_eq_left hm, clientResult_bind_read, hmem]
            by_cases hadj : G.Adj u v
            · have hp : (prefixGraph G m).Adj u v := ⟨hadj, hm.1, hm.2⟩
              change (Memory.spec 0).clientResult s
                (if (if G.Adj u v then 1 else 0) = 1 then pure (n + 1) else pure 0) =
                if (prefixGraph G m).Adj u v then n + 1 else 0
              simp only [hadj, hp, ↓reduceIte, client_simps]
            · have hp : ¬ (prefixGraph G m).Adj u v := fun h => hadj h.1
              change (Memory.spec 0).clientResult s
                (if (if G.Adj u v then 1 else 0) = 1 then pure (n + 1) else pure 0) =
                if (prefixGraph G m).Adj u v then n + 1 else 0
              simp only [hadj, hp, ↓reduceIte, Nat.zero_ne_one, client_simps]
          · rw [ite_eq_right hm]
            have hp : ¬ (prefixGraph G m).Adj u v := fun h => hm ⟨h.2.1, h.2.2⟩
            change (Memory.spec 0).clientResult s (pure 0) =
              if (prefixGraph G m).Adj u v then n + 1 else 0
            simp only [hp, ↓reduceIte, client_simps]
        · rw [ite_eq_right h4, dite_eq_right h4]; rfl

private def FlowStored {n : ℕ} {N : Network (Fin (splitCount n))}
    (f : N.Flow) (s : Memory.State) : Prop :=
  ∀ x y : Fin (splitCount n), s.mem (flowBase n + x.val * splitCount n + y.val) = f x y

private theorem clientResult_readResCap {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {m : ℕ} {s₀ s : Memory.State} (hG : MatrixLoaded G s₀)
    (hlow : ∀ a < flowBase n, s.mem a = s₀.mem a)
    {f : (splitNet G m s₀).Flow} (hf : FlowStored f s) (x y : Fin (splitCount n)) :
    (Memory.spec 0).clientResult s (readResCap (((n, m), x.val), y.val)) = f.resCap x y ∧
      (Memory.spec 0).clientState s (readResCap (((n, m), x.val), y.val)) = s := by
  have hG' : MatrixLoaded G s := fun u v => by
    rw [hlow _ (by dsimp only [flowBase]; nlinarith [u.isLt, v.isLt]), hG u v]
  obtain ⟨hcap_r, hcap_s⟩ := clientResult_readSplitCap (m := m) hG' x y
  rw [splitNet_congr G m hlow] at hcap_r
  unfold readResCap
  rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind, hcap_r, hcap_s]
  dsimp only
  rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
    clientState_bind_read, hf x y, hf y x]
  have hc1 := cap_splitNet_le G m s₀ x y
  have hc2 := cap_splitNet_le G m s₀ y x
  have hle1 := f.le_cap x y
  have hle2 := f.le_cap y x
  have hcond : (splitNet G m s₀).cap x y ≤ n + 1 ∧ f x y ≤ (splitNet G m s₀).cap x y ∧
      f y x ≤ n + 1 := ⟨hc1, hle1, hle2.trans hc2⟩
  rw [ite_eq_left hcond, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

private theorem bfsProg_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {m : ℕ} {s₀ s : Memory.State} (hG : MatrixLoaded G s₀)
    (hlow : ∀ a < flowBase n, s.mem a = s₀.mem a)
    (f : (splitNet G m s₀).Flow) (hf : FlowStored f s) :
    let t := (Memory.spec 0).clientState s (bfsProg (n, m))
    (∀ a < distBase n, t.mem a = s.mem a) ∧
      (∀ x : Fin (splitCount n), t.mem (distBase n + x.val) = f.resDist x) ∧
      (∀ x : Fin (splitCount n), 0 < f.resDist x → f.resDist x < splitCount n →
        ∃ u : Fin (splitCount n),
          t.mem (parBase n + x.val) = u.val ∧
          f.resDist u + 1 = f.resDist x ∧
          0 < f.resCap u x) := by
  apply ResidualBfs.search_spec (fun c : ℕ × ℕ => splitCount c.1)
    (fun c => distBase c.1) (fun c => parBase c.1) readResCap fillRange
    (c := (n, m)) (N := splitNet G m s₀) f (by rfl)
  · intro t ht u v
    apply clientResult_readResCap hG (fun a ha => (ht a (by dsimp only [distBase]; omega)).trans
      (hlow a ha)) _ u v
    intro x y
    rw [ht _ (by dsimp only [distBase]; nlinarith [x.isLt, y.isLt]), hf x y]
  · exact ⟨(fillRange_spec _ _ _ s).1, fun a ha => (fillRange_spec _ _ _ s).2 a (Or.inl ha)⟩

private theorem iterate_pushUnitStep_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {m : ℕ} {s₀ : Memory.State} (f : (splitNet G m s₀).Flow)
    (parOf : Fin (splitCount n) → Fin (splitCount n))
    (hpar : ∀ x : Fin (splitCount n), 0 < f.resDist x → f.resDist x < splitCount n →
      f.resDist (parOf x) + 1 = f.resDist x ∧ 0 < f.resCap (parOf x) x) :
    ∀ rem (cur : Fin (splitCount n)) (u_st : Memory.State),
      rem < splitCount n → f.resDist cur = rem →
      (∀ x : Fin (splitCount n), 0 < f.resDist x → f.resDist x < splitCount n →
        u_st.mem (parBase n + x.val) = (parOf x).val) →
      (∀ x y : Fin (splitCount n),
        ((x, y) ∈ List.consecutivePairs (buildPath parOf rem cur) ∨
          (y, x) ∈ List.consecutivePairs (buildPath parOf rem cur)) →
        u_st.mem (flowBase n + x.val * splitCount n + y.val) = f x y) →
      let t_end := (Memory.spec 0).clientState u_st (iterate pushUnitStep n rem cur.val)
      (∀ a < flowBase n, t_end.mem a = u_st.mem a) ∧
      (∀ x y : Fin (splitCount n),
        t_end.mem (flowBase n + x.val * splitCount n + y.val) =
          if (x, y) ∈ List.consecutivePairs (buildPath parOf rem cur) then
            f x y + (1 - min 1 (f y x))
          else if (y, x) ∈ List.consecutivePairs (buildPath parOf rem cur) then
            f x y - min 1 (f x y)
          else
            u_st.mem (flowBase n + x.val * splitCount n + y.val))
  | 0, cur, u_st, _, _, _, _ => by
    refine ⟨fun _ _ => rfl, fun x y => ?_⟩
    simp only [iterate, buildPath, List.consecutivePairs_singleton, List.not_mem_nil, ↓reduceIte]
    rfl
  | rem + 1, cur, u_st, hrem, hcur, hp_mem, hf_sub => by
    let M := splitCount n
    obtain ⟨hd_p, hrc_p⟩ := hpar cur (by omega) (by omega)
    have hp_rem : f.resDist (parOf cur) = rem := by omega
    have hne_pc : parOf cur ≠ cur := fun h => by rw [h] at hp_rem; omega
    have hpar_val : u_st.mem (parBase n + cur.val) = (parOf cur).val :=
      hp_mem cur (by omega) (by omega)
    have harcs_eq := pathArcs_buildPath_succ parOf rem cur
    have hf_rev : u_st.mem (flowBase n + cur.val * M + (parOf cur).val) = f cur (parOf cur) :=
      hf_sub cur (parOf cur) (Or.inr (by rw [harcs_eq]; simp))
    have hf_fwd : u_st.mem (flowBase n + (parOf cur).val * M + cur.val) = f (parOf cur) cur :=
      hf_sub (parOf cur) cur (Or.inl (by rw [harcs_eq]; simp))
    have hstep_res_state :
        (Memory.spec 0).clientResult u_st (pushUnitStep (n, cur.val)) = (parOf cur).val ∧
        let u1 := (Memory.spec 0).clientState u_st (pushUnitStep (n, cur.val))
        (∀ a < flowBase n, u1.mem a = u_st.mem a) ∧
        (∀ x : Fin M, u1.mem (parBase n + x.val) = u_st.mem (parBase n + x.val)) ∧
        (∀ x y : Fin M,
          u1.mem (flowBase n + x.val * M + y.val) =
            if (x, y) = (parOf cur, cur) then f x y + (1 - min 1 (f y x))
            else if (y, x) = (parOf cur, cur) then f x y - min 1 (f x y)
            else u_st.mem (flowBase n + x.val * M + y.val)) := by
      have hlow1 : ∀ a < flowBase n,
          ((Memory.spec 0).clientState u_st (pushUnitStep (n, cur.val))).mem a = u_st.mem a :=
        fun a ha => preservesAt_pushUnitStep (Or.inl ha) u_st
      have hpar1 : ∀ x : Fin M,
          ((Memory.spec 0).clientState u_st (pushUnitStep (n, cur.val))).mem (parBase n + x.val) =
            u_st.mem (parBase n + x.val) :=
        fun x => preservesAt_pushUnitStep (Or.inr (by dsimp only [parBase]; omega)) u_st
      refine ⟨?_, hlow1, hpar1, ?_⟩
      · unfold pushUnitStep
        dsimp only
        rw [clientResult_bind_read, ite_eq_left cur.isLt, clientResult_bind_read, hpar_val,
          ite_eq_left (parOf cur).isLt,
          clientResult_bind_read, hf_rev]
        by_cases hrev0 : 0 < f cur (parOf cur)
        · rw [ite_eq_left hrev0, clientResult_bind_write]; rfl
        · have hcap_le := cap_splitNet_le G m s₀ (parOf cur) cur
          have hf_lt_cap : f (parOf cur) cur ≤ n := by unfold Network.Flow.resCap at hrc_p; omega
          rw [ite_eq_right hrev0, clientResult_bind_read, hf_fwd, ite_eq_left hf_lt_cap,
            clientResult_bind_write]; rfl
      · intro x y
        dsimp only [M] at x y ⊢
        change ((Memory.spec 0).clientState u_st (pushUnitStep (n, cur.val))).mem
          (flowBase n + x.val * M + y.val) = _
        unfold pushUnitStep
        dsimp only
        rw [clientState_bind_read, ite_eq_left cur.isLt, clientState_bind_read, hpar_val,
          ite_eq_left (parOf cur).isLt,
          clientState_bind_read, hf_rev]
        by_cases hrev0 : 0 < f cur (parOf cur)
        · rw [ite_eq_left hrev0, clientState_bind_write]
          change Function.update u_st.mem (flowBase n + cur.val * M + (parOf cur).val)
            (f cur (parOf cur) - 1) (flowBase n + x.val * M + y.val) = _
          by_cases hxy : (x, y) = (parOf cur, cur)
          · injection hxy with hx hy
            rw [hx, hy]
            simp only [↓reduceIte]
            have hne_addr : flowBase n + (parOf cur).val * M + cur.val ≠
                flowBase n + cur.val * M + (parOf cur).val := by
              intro h
              have heq := finProdFinEquiv.injective
                (a₁ := (parOf cur, cur)) (a₂ := (cur, parOf cur))
                (Fin.ext (by dsimp only [M] at h; simp [finProdFinEquiv, Nat.mul_comm]; omega))
              exact hne_pc (Prod.mk.inj heq).1
            have hmin1 : min 1 (f cur (parOf cur)) = 1 := min_eq_left hrev0
            rw [Function.update_of_ne hne_addr, hf_fwd, hmin1]
            omega
          · simp only [hxy, ↓reduceIte]
            by_cases hyx : (y, x) = (parOf cur, cur)
            · injection hyx with hy hx
              rw [hy, hx]
              simp only [↓reduceIte]
              have hmin1 : min 1 (f cur (parOf cur)) = 1 := min_eq_left hrev0
              rw [Function.update_self, hmin1]
            · simp only [hyx, ↓reduceIte]
              have hne_addr : flowBase n + x.val * M + y.val ≠
                  flowBase n + cur.val * M + (parOf cur).val := by
                intro h
                have heq := finProdFinEquiv.injective
                  (a₁ := (x, y)) (a₂ := (cur, parOf cur))
                  (Fin.ext (by dsimp only [M] at h; simp [finProdFinEquiv, Nat.mul_comm]; omega))
                obtain ⟨hx, hy⟩ := Prod.mk.inj heq
                exact hyx (Prod.ext hy hx)
              exact Function.update_of_ne hne_addr _ _
        · have hrev_eq : f cur (parOf cur) = 0 := by omega
          have hcap_le := cap_splitNet_le G m s₀ (parOf cur) cur
          have hf_lt_cap : f (parOf cur) cur ≤ n := by
            unfold Network.Flow.resCap at hrc_p
            omega
          rw [ite_eq_right hrev0, clientState_bind_read, hf_fwd, ite_eq_left hf_lt_cap,
            clientState_bind_write]
          change Function.update u_st.mem (flowBase n + (parOf cur).val * M + cur.val)
            (f (parOf cur) cur + 1) (flowBase n + x.val * M + y.val) = _
          by_cases hxy : (x, y) = (parOf cur, cur)
          · injection hxy with hx hy
            rw [hx, hy]
            have hmin0 : min 1 (0 : ℕ) = 0 := min_eq_right (Nat.zero_le 1)
            simp only [↓reduceIte, hrev_eq, hmin0, Nat.sub_zero]
            rw [Function.update_self]
          · simp only [hxy, ↓reduceIte]
            have hne_addr : flowBase n + x.val * M + y.val ≠
                flowBase n + (parOf cur).val * M + cur.val := by
              intro h
              have heq := finProdFinEquiv.injective
                (a₁ := (x, y)) (a₂ := (parOf cur, cur))
                (Fin.ext (by dsimp only [M] at h; simp [finProdFinEquiv, Nat.mul_comm]; omega))
              exact hxy heq
            rw [Function.update_of_ne hne_addr]
            by_cases hyx : (y, x) = (parOf cur, cur)
            · injection hyx with hy hx
              rw [hy, hx]
              simp [hf_rev, hrev_eq]
            · simp only [hyx, ↓reduceIte]; rfl
    obtain ⟨hres1, hlow1, hpar1, hflow1⟩ := hstep_res_state
    set u1 := (Memory.spec 0).clientState u_st (pushUnitStep (n, cur.val))
    obtain ⟨_, hle_rem, _, _⟩ := buildPath_props f parOf hpar rem (parOf cur) (by omega) hp_rem
    have hdisj : ∀ a b : Fin M, (a, b) ∈ List.consecutivePairs (buildPath parOf rem (parOf cur)) →
        a ≠ cur ∧ b ≠ cur := by
      intro a b hab
      have ha := hle_rem a (List.fst_mem_of_mem_consecutivePairs hab)
      have hb := hle_rem b (List.snd_mem_of_mem_consecutivePairs hab)
      exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩
    have hf_sub1 : ∀ x y : Fin M,
        ((x, y) ∈ List.consecutivePairs (buildPath parOf rem (parOf cur)) ∨
          (y, x) ∈ List.consecutivePairs (buildPath parOf rem (parOf cur))) →
        u1.mem (flowBase n + x.val * M + y.val) = f x y := by
      intro x y hmem
      rw [hflow1 x y]
      rcases hmem with hxy | hyx
      · obtain ⟨_, hyc⟩ := hdisj x y hxy
        have h1 : (x, y) ≠ (parOf cur, cur) := fun h => hyc (Prod.mk.inj h).2
        have h2 : (y, x) ≠ (parOf cur, cur) := fun h => (hdisj x y hxy).1 (Prod.mk.inj h).2
        rw [ite_eq_right h1, ite_eq_right h2]
        exact hf_sub x y (Or.inl (by rw [harcs_eq]; exact List.mem_append_left _ hxy))
      · obtain ⟨hxc, _⟩ := hdisj y x hyx
        have h1 : (x, y) ≠ (parOf cur, cur) := fun h => hxc (Prod.mk.inj h).2
        have h2 : (y, x) ≠ (parOf cur, cur) := fun h => (hdisj y x hyx).2 (Prod.mk.inj h).2
        rw [ite_eq_right h1, ite_eq_right h2]
        exact hf_sub x y (Or.inr (by rw [harcs_eq]; exact List.mem_append_left _ hyx))
    have hih := iterate_pushUnitStep_spec f parOf hpar rem (parOf cur) u1 (by omega) hp_rem
      (fun x hx1 hx2 => (hpar1 x).trans (hp_mem x hx1 hx2)) hf_sub1
    dsimp only [iterate]
    rw [StateTransitionSpec.clientState_bind, hres1]
    refine ⟨fun a ha => (hih.1 a ha).trans (hlow1 a ha), fun x y => ?_⟩
    rw [hih.2 x y, hflow1 x y, harcs_eq]
    simp only [List.mem_append, List.mem_singleton]
    by_cases h1 : (x, y) ∈ List.consecutivePairs (buildPath parOf rem (parOf cur))
    · rw [ite_eq_left h1, ite_eq_left (Or.inl h1)]
    · by_cases h2 : (x, y) = (parOf cur, cur)
      · have h3 : (y, x) ∉ List.consecutivePairs (buildPath parOf rem (parOf cur)) := fun h =>
          (hdisj y x h).1 (Prod.mk.inj h2).2
        rw [ite_eq_right h1, ite_eq_right h3, ite_eq_left h2, ite_eq_left (Or.inr h2)]
      · have h12 : ¬ ((x, y) ∈ List.consecutivePairs (buildPath parOf rem (parOf cur)) ∨
            (x, y) = (parOf cur, cur)) := not_or.mpr ⟨h1, h2⟩
        rw [ite_eq_right h1, ite_eq_right h12]
        by_cases h3 : (y, x) ∈ List.consecutivePairs (buildPath parOf rem (parOf cur))
        · rw [ite_eq_left h3, ite_eq_left (Or.inl h3)]
        · by_cases h4 : (y, x) = (parOf cur, cur)
          · rw [ite_eq_right h3, ite_eq_right h2, ite_eq_left h4, ite_eq_left (Or.inr h4)]
          · have h34 : ¬ ((y, x) ∈ List.consecutivePairs (buildPath parOf rem (parOf cur)) ∨
                (y, x) = (parOf cur, cur)) := not_or.mpr ⟨h3, h4⟩
            rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right h4, ite_eq_right h34]

private def midCut (n : ℕ) : Finset (Fin (splitCount n)) :=
  Finset.univ.filter fun x => x.val = 0 ∨ (2 ≤ x.val ∧ x.val < n + 2)

private theorem isCut_midCut {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) :
    (splitNet G m s).IsCut (midCut n) := by
  refine ⟨?_, ?_⟩
  · simp [midCut, splitNet]
  · simp [midCut, splitNet]

private theorem cutCapacity_midCut_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) :
    (splitNet G m s).cutCapacity (midCut n) ≤ n := by
  let N := splitNet G m s
  have hinner : ∀ x ∈ midCut n,
      (∑ y ∈ Finset.univ \ midCut n, N.cap x y) ≤ if x.val = 0 then 0 else 1 := by
    intro x hx
    simp only [midCut, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with hx0 | hx_in
    · rw [ite_eq_left hx0]
      refine le_of_eq (Finset.sum_eq_zero fun y hy => ?_)
      simp only [midCut, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      unfold N splitNet
      dsimp only
      rw [ite_eq_left hx0, ite_eq_right (fun h => hy (Or.inr h))]
    · have hxne : x.val ≠ 0 := by omega
      rw [ite_eq_right hxne]
      let y0 : Fin (splitCount n) := ⟨x.val + n, by dsimp only [splitCount]; omega⟩
      have hsub : (∑ y ∈ Finset.univ \ midCut n, N.cap x y) ≤ N.cap x y0 := by
        have hzero : ∀ y ∈ Finset.univ \ midCut n, y ≠ y0 → N.cap x y = 0 := by
          intro y hy hne
          simp only [midCut, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          have hy1 : y.val ≠ 1 → ¬ y.val = x.val + n → N.cap x y = 0 := by
            intro hy_not1 hy_not_add
            unfold N splitNet
            dsimp only
            rw [ite_eq_right hxne, ite_eq_right hy_not1, ite_eq_left hx_in,
              ite_eq_right hy_not_add]
          by_cases hy_eq1 : y.val = 1
          · unfold N splitNet
            dsimp only
            rw [ite_eq_right hxne, ite_eq_left hy_eq1, ite_eq_right (by omega)]
          · exact hy1 hy_eq1 (fun h => hne (Fin.ext h))
        by_cases hy0_mem : y0 ∈ Finset.univ \ midCut n
        · rw [Finset.sum_eq_single y0 (fun y hy hne => hzero y hy hne)
            (fun h => absurd hy0_mem h)]
        · rw [Finset.sum_eq_zero (fun y hy => hzero y hy (fun h => hy0_mem (h ▸ hy)))]
          exact Nat.zero_le _
      refine hsub.trans ?_
      unfold N splitNet
      dsimp only [y0]
      rw [ite_eq_right hxne, ite_eq_right (by omega), ite_eq_left hx_in, ite_eq_left rfl]
      split_ifs <;> omega
  calc N.cutCapacity (midCut n)
      ≤ ∑ x ∈ midCut n, (if x.val = 0 then 0 else 1) := Finset.sum_le_sum hinner
    _ = ((midCut n).filter fun x => x.val ≠ 0).card := by simp [Finset.sum_ite]
    _ = (Finset.univ.image (inIdx (n := n))).card := by
        congr 1
        ext x
        simp only [midCut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, inIdx]
        constructor
        · rintro ⟨hx0 | hxin, hne⟩
          · exact absurd hx0 hne
          · exact ⟨⟨x.val - 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩
        · rintro ⟨v, hv⟩
          subst hv
          dsimp only
          exact ⟨Or.inr ⟨by omega, by omega⟩, by omega⟩
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := Fintype.card_fin n

/-- Minimum-cut correctness and side-indicator specification for `minSepProg`. -/
theorem minSepProg_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {m : ℕ} {s : Memory.State} (hG : MatrixLoaded G s) :
    let res := (Memory.spec 0).clientResult s (minSepProg (n, m))
    let t := (Memory.spec 0).clientState s (minSepProg (n, m))
    let N := splitNet G m s
    (∀ a < flowBase n, t.mem a = s.mem a) ∧
      ∃ C : Finset (Fin (splitCount n)),
        N.IsMinCut C ∧
        N.cutCapacity C ≤ n ∧
        (∀ x : Fin (splitCount n), t.mem (distBase n + x.val) < splitCount n ↔ x ∈ C) ∧
        (∀ v : Fin n, t.mem (sepOutBase n + v.val) =
          if s.mem (wBase n + v.val) = 0 ∧ inIdx v ∈ C ∧ outIdx v ∉ C then 1 else 0) ∧
        res = (Finset.univ.filter fun v : Fin n => t.mem (sepOutBase n + v.val) = 1).card ∧
        res ≤ N.cutCapacity C := by
  intro res t N
  have hlow_all : ∀ a < flowBase n, t.mem a = s.mem a :=
    fun a ha => preservesAt_minSepProg ha s
  refine ⟨hlow_all, ?_⟩
  let M := splitCount n
  have hst_ne : N.s ≠ N.t := by
    intro h; have := congrArg Fin.val h; dsimp only [N, splitNet] at this; omega
  set s1 := (Memory.spec 0).clientState s (fillRange ((flowBase n, 0), M * M))
  have hs1 := fillRange_spec (flowBase n) 0 (M * M) s
  have hf0 : FlowStored (Network.Flow.zero N) s1 := by
    intro x y
    have hxy := hs1.1 (x.val * M + y.val) (by dsimp only [M]; nlinarith [x.isLt, y.isLt])
    change s1.mem (flowBase n + (x.val * M + y.val)) = 0 at hxy
    rw [← Nat.add_assoc] at hxy
    exact hxy
  have hs1_low : ∀ a < flowBase n, s1.mem a = s.mem a := fun a ha => hs1.2 a (Or.inl ha)
  have hrounds := iterate_invariant_of augRoundStep (n, m)
    (fun rem (r : ℕ) st =>
      r + rem = n ∧
      (∀ a < flowBase n, st.mem a = s.mem a) ∧
      ∃ f : N.Flow, FlowStored f st ∧ (¬ f.ResReachable N.s N.t ∨ (r : ℤ) ≤ f.value))
    (fun rem r st ⟨hrsum, hst_low, f, hf_st, hval_or⟩ => by
      unfold augRoundStep
      dsimp only
      rw [clientResult_bind, clientState_bind, clientResult_bind_read, clientState_bind_read]
      set tb := (Memory.spec 0).clientState st (bfsProg (n, m))
      obtain ⟨htb_low, htb_dist, htb_par⟩ := bfsProg_spec hG hst_low f hf_st
      have hd1_eq : tb.mem (distBase n + 1) = f.resDist N.t := htb_dist N.t
      by_cases hd1 : tb.mem (distBase n + 1) < M
      · rw [ite_eq_left hd1, clientResult_bind, clientResult_pure,
          clientState_bind, clientState_pure]
        have ht_reach : f.ResReachable N.s N.t := by
          rw [← f.resDist_lt_card_iff_resReachable, Fintype.card_fin]
          rwa [← hd1_eq]
        have hr_le : (r : ℤ) ≤ f.value := hval_or.resolve_left (not_not.mpr ht_reach)
        let parOf : Fin M → Fin M := fun x =>
          if h : tb.mem (parBase n + x.val) < M then ⟨tb.mem (parBase n + x.val), h⟩
          else ⟨0, by dsimp only [M, splitCount]; omega⟩
        have hparOf : ∀ x : Fin M, 0 < f.resDist x → f.resDist x < M →
            tb.mem (parBase n + x.val) = (parOf x).val ∧
            f.resDist (parOf x) + 1 = f.resDist x ∧ 0 < f.resCap (parOf x) x := by
          intro x hx1 hx2
          obtain ⟨u, hu1, hu2, hu3⟩ := htb_par x hx1 hx2
          have hu_lt : tb.mem (parBase n + x.val) < M := by rw [hu1]; exact u.isLt
          have hp_eq : parOf x = u :=
            Fin.ext (by dsimp only [parOf]; rw [dite_eq_left hu_lt]; exact hu1)
          rw [hp_eq]
          exact ⟨hu1, hu2, hu3⟩
        have hd1_lt : f.resDist N.t < M := by omega
        obtain ⟨hp_head, _, hp_nd, hp_arcs⟩ :=
          buildPath_props f parOf (fun x h1 h2 => (hparOf x h1 h2).2)
            (f.resDist N.t) N.t hd1_lt rfl
        have hp_last := buildPath_getLast? parOf (f.resDist N.t) N.t
        let f' := f.augment (buildPath parOf (f.resDist N.t) N.t) hp_nd hp_head hp_last 1 hp_arcs
        have hf_tb : FlowStored f tb := fun x y => by
          rw [htb_low _ (by dsimp only [distBase]; nlinarith [x.isLt, y.isLt]), hf_st x y]
        have hpush := iterate_pushUnitStep_spec f parOf (fun x h1 h2 => (hparOf x h1 h2).2)
          (f.resDist N.t) N.t tb hd1_lt rfl (fun x h1 h2 => (hparOf x h1 h2).1)
          (fun x y _ => hf_tb x y)
        have hflow_f' : FlowStored f'
            ((Memory.spec 0).clientState tb (iterate pushUnitStep n (f.resDist N.t) 1)) := by
          intro x y
          change ((Memory.spec 0).clientState tb
            (iterate pushUnitStep n (f.resDist N.t) N.t.val)).mem
            (flowBase n + x.val * splitCount n + y.val) = f' x y
          rw [hpush.2 x y, hf_tb x y]
          rfl
        rw [hd1_eq]
        refine ⟨by omega, fun a ha => (hpush.1 a ha).trans
          ((htb_low a (by dsimp only [distBase]; omega)).trans (hst_low a ha)),
          f', hflow_f', Or.inr ?_⟩
        have hval' := f.value_augment hst_ne hp_nd hp_head hp_last 1 hp_arcs
        change ((r + 1 : ℕ) : ℤ) ≤ f'.value
        rw [hval']
        omega
      · rw [ite_eq_right hd1]
        simp only [client_simps]
        have hno_reach : ¬ f.ResReachable N.s N.t := by
          rw [← f.resDist_lt_card_iff_resReachable, Fintype.card_fin, ← hd1_eq]
          exact hd1
        have hf_tb : FlowStored f tb := fun x y => by
          rw [htb_low _ (by dsimp only [distBase]; nlinarith [x.isLt, y.isLt]), hf_st x y]
        exact ⟨by omega, fun a ha =>
          (htb_low a (by dsimp only [distBase]; omega)).trans (hst_low a ha),
          f, hf_tb, Or.inl hno_reach⟩)
    (n := n) (a := 0) (s := s1)
    ⟨Nat.zero_add _, hs1_low, Network.Flow.zero N, hf0, Or.inr (by simp)⟩
  obtain ⟨hrend, hs2_low, f_end, hf_end, hdone_or⟩ := hrounds
  set s2 := (Memory.spec 0).clientState s1 (iterate augRoundStep (n, m) n 0)
  have hr_eq_n : (Memory.spec 0).clientResult s1 (iterate augRoundStep (n, m) n 0) = n := by omega
  rw [hr_eq_n] at hdone_or
  have hno_aug : ¬ ∃ p, f_end.IsAugmentingPath p := by
    rw [f_end.exists_augmentingPath_iff_resReachable]
    rcases hdone_or with hnr | hval_ge
    · exact hnr
    · intro hreach
      obtain ⟨p, hp⟩ := f_end.exists_augmentingPath_iff_resReachable.mpr hreach
      have hlt := f_end.lt_value_augmentByBottleneck hst_ne hp
      have hle_cut := (f_end.augmentByBottleneck p hp).value_le_cutCapacity (isCut_midCut G m s)
      have hcap_mid : N.cutCapacity (midCut n) ≤ n := cutCapacity_midCut_le G m s
      change (f_end.augmentByBottleneck p hp).value ≤ (N.cutCapacity (midCut n) : ℤ) at hle_cut
      omega
  set s3 := (Memory.spec 0).clientState s2 (bfsProg (n, m))
  obtain ⟨hs3_low, hs3_dist, _⟩ := bfsProg_spec hG hs2_low f_end hf_end
  let C := f_end.reachableCut
  have hcut : N.IsCut C := f_end.reachableCut_isCut hno_aug
  have hval_cut : f_end.value = (N.cutCapacity C : ℤ) :=
    f_end.value_eq_cutCapacity_reachableCut hno_aug
  have hmin : N.IsMinCut C := f_end.isMinCut_of_value_eq_cutCapacity hcut hval_cut
  have hcapC_le : N.cutCapacity C ≤ n :=
    (hmin.2 (midCut n) (isCut_midCut G m s)).trans (cutCapacity_midCut_le G m s)
  have hdist_iff : ∀ x : Fin M, s3.mem (distBase n + x.val) < M ↔ x ∈ C := by
    intro x
    rw [hs3_dist x, f_end.mem_reachableCut_iff, ← f_end.resDist_lt_card_iff_resReachable,
      Fintype.card_fin]
  have hext := iterate_invariant_of extractSepStep n
    (fun rem (vc : ℕ × ℕ) st =>
      vc.1 + rem = n ∧
      (∀ a < sepOutBase n, st.mem a = s3.mem a) ∧
      (∀ v : Fin n, v.val < vc.1 → st.mem (sepOutBase n + v.val) =
        if s.mem (wBase n + v.val) = 0 ∧ inIdx v ∈ C ∧ outIdx v ∉ C then 1 else 0) ∧
      vc.2 = ((Finset.univ : Finset (Fin n)).filter fun v =>
        v.val < vc.1 ∧ s.mem (wBase n + v.val) = 0 ∧ inIdx v ∈ C ∧ outIdx v ∉ C).card)
    (fun rem vc st ⟨hvsum, hst_pre, hprev, hcnt⟩ => by
      have hv_lt : vc.1 < n := by omega
      let vFin : Fin n := ⟨vc.1, hv_lt⟩
      have hw_eq : st.mem (wBase n + vc.1) = s.mem (wBase n + vc.1) := by
        rw [hst_pre _ (by dsimp only [sepOutBase, parBase, distBase, flowBase, wBase]; omega),
          hs3_low _ (by dsimp only [distBase, flowBase, wBase]; omega),
          hs2_low _ (by dsimp only [flowBase, wBase]; omega)]
      have hdin_eq : st.mem (distBase n + (vc.1 + 2)) = s3.mem (distBase n + (inIdx vFin).val) :=
        hst_pre _ (by dsimp only [sepOutBase, parBase, distBase, splitCount]; omega)
      have hdout_eq : st.mem (distBase n + (vc.1 + n + 2)) =
          s3.mem (distBase n + (outIdx vFin).val) :=
        hst_pre _ (by dsimp only [sepOutBase, parBase, distBase, splitCount]; omega)
      have hout_le : s3.mem (distBase n + (outIdx vFin).val) ≤ M := by
        rw [hs3_dist]; simpa [Fintype.card_fin] using f_end.resDist_le_card (outIdx vFin)
      have hpred_iff : (s.mem (wBase n + vc.1) = 0 ∧
          s3.mem (distBase n + (inIdx vFin).val) < M ∧
          s3.mem (distBase n + (outIdx vFin).val) = M) ↔
          (s.mem (wBase n + vc.1) = 0 ∧ inIdx vFin ∈ C ∧ outIdx vFin ∉ C) := by
        rw [← hdist_iff (inIdx vFin), ← hdist_iff (outIdx vFin)]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩,
          fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩⟩
      unfold extractSepStep
      dsimp only [LoopAccArgs.idx, LoopAccArgs.acc]
      rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
        clientState_bind_read, clientResult_bind_read, clientState_bind_read,
        hw_eq, hdin_eq, hdout_eq]
      by_cases hp : s.mem (wBase n + vc.1) = 0 ∧
          s3.mem (distBase n + (inIdx vFin).val) < M ∧
          s3.mem (distBase n + (outIdx vFin).val) = M
      · have hp' := hpred_iff.mp hp
        rw [ite_eq_left hp, clientResult_bind_write, clientState_bind_write, clientResult_pure,
          clientState_pure]
        dsimp only
        refine ⟨by omega, fun a ha => ?_, fun u hu => ?_, ?_⟩
        · rw [Function.update_of_ne (by omega)]; exact hst_pre a ha
        · by_cases huv : u.val = vc.1
          · have hueq : u = vFin := Fin.ext huv
            subst hueq
            dsimp only [vFin]
            rw [Function.update_self, ite_eq_left hp']
          · rw [Function.update_of_ne (by omega)]; exact hprev u (by omega)
        · have hfilt : ((Finset.univ : Finset (Fin n)).filter fun v =>
              v.val < vc.1 + 1 ∧ s.mem (wBase n + v.val) = 0 ∧ inIdx v ∈ C ∧ outIdx v ∉ C) =
              insert vFin (((Finset.univ : Finset (Fin n)).filter fun v =>
                v.val < vc.1 ∧ s.mem (wBase n + v.val) = 0 ∧ inIdx v ∈ C ∧ outIdx v ∉ C)) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hlt, hw, hin, hout⟩
              by_cases hveq : v.val = vc.1
              · exact Or.inl (Fin.ext hveq)
              · exact Or.inr ⟨by omega, hw, hin, hout⟩
            · rintro (rfl | ⟨hlt, hw, hin, hout⟩)
              · exact ⟨by dsimp only [vFin]; omega, hp'.1, hp'.2.1, hp'.2.2⟩
              · exact ⟨by omega, hw, hin, hout⟩
          rw [hfilt, Finset.card_insert_of_notMem (by simp [vFin]), hcnt]
      · have hp' : ¬ (s.mem (wBase n + vc.1) = 0 ∧ inIdx vFin ∈ C ∧ outIdx vFin ∉ C) :=
          fun h => hp (hpred_iff.mpr h)
        rw [ite_eq_right hp, clientResult_bind_write, clientState_bind_write, clientResult_pure,
          clientState_pure]
        dsimp only
        refine ⟨by omega, fun a ha => ?_, fun u hu => ?_, ?_⟩
        · rw [Function.update_of_ne (by omega)]; exact hst_pre a ha
        · by_cases huv : u.val = vc.1
          · have hueq : u = vFin := Fin.ext huv
            subst hueq
            dsimp only [vFin]
            rw [Function.update_self, ite_eq_right hp']
          · rw [Function.update_of_ne (by omega)]; exact hprev u (by omega)
        · rw [hcnt]
          symm
          congr 1
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hw, hin, hout⟩
            by_cases hveq : v.val = vc.1
            · have hv_eq : v = vFin := Fin.ext hveq
              subst hv_eq
              exact absurd ⟨hw, hin, hout⟩ hp'
            · exact ⟨by omega, hw, hin, hout⟩
          · rintro ⟨hlt, hw, hin, hout⟩
            exact ⟨by omega, hw, hin, hout⟩)
    (n := n) (a := (0, 0)) (s := s3)
    ⟨Nat.zero_add _, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), by simp⟩
  obtain ⟨hvsum_end, hpre_end, hsep_end, hcnt_end⟩ := hext
  set s4 := (Memory.spec 0).clientState s3 (iterate extractSepStep n n (0, 0))
  set vc_end := (Memory.spec 0).clientResult s3 (iterate extractSepStep n n (0, 0))
  have hvc1 : vc_end.1 = n := by omega
  rw [hvc1] at hsep_end hcnt_end
  have hsep_fin : ∀ v : Fin n, s4.mem (sepOutBase n + v.val) =
      if s.mem (wBase n + v.val) = 0 ∧ inIdx v ∈ C ∧ outIdx v ∉ C then 1 else 0 :=
    fun v => hsep_end v v.isLt
  have hcnt_fin : vc_end.2 =
      (Finset.univ.filter fun v : Fin n => s4.mem (sepOutBase n + v.val) = 1).card := by
    rw [hcnt_end]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, v.isLt, hsep_fin v]
    by_cases h : s.mem (wBase n + v.val) = 0 ∧ inIdx v ∈ C ∧ outIdx v ∉ C <;> simp [h]
  have ht_eq : t = s4 := by
    change (Memory.spec 0).clientState s (minSepProg (n, m)) = s4
    unfold minSepProg
    dsimp only
    rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_pure]
  have hres_eq : res = vc_end.2 := by
    change (Memory.spec 0).clientResult s (minSepProg (n, m)) = vc_end.2
    unfold minSepProg
    dsimp only
    rw [clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
      clientResult_pure]
  rw [ht_eq, hres_eq]
  refine ⟨C, hmin, hcapC_le, ?_, hsep_fin, hcnt_fin, ?_⟩
  · intro x
    rw [hpre_end _ (by dsimp only [sepOutBase, parBase, distBase]; have := x.isLt; omega)]
    exact hdist_iff x
  · let X := Finset.univ.filter fun v : Fin n => s4.mem (sepOutBase n + v.val) = 1
    have hX_sub : X.image (inIdx (n := n)) ⊆ C := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, hsep_fin v] at hv
      split_ifs at hv with h
      exact h.2.1
    have hX_cap : ∀ v ∈ X, 1 ≤ ∑ y ∈ Finset.univ \ C, N.cap (inIdx v) y := by
      intro v hv
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, hsep_fin v] at hv
      split_ifs at hv with h
      have hout_mem : outIdx v ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h.2.2⟩
      have hcap1 : N.cap (inIdx v) (outIdx v) = 1 := by
        unfold N splitNet
        dsimp only [inIdx, outIdx]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
          ite_eq_left (by omega), Nat.add_sub_cancel, ite_eq_left h.1]
      rw [← hcap1]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hout_mem
    rw [hcnt_fin]
    calc X.card
        = (X.image (inIdx (n := n))).card :=
          (Finset.card_image_of_injective X (inIdx_injective n)).symm
      _ = ∑ _x ∈ X.image (inIdx (n := n)), 1 := by simp
      _ ≤ ∑ x ∈ X.image (inIdx (n := n)), ∑ y ∈ Finset.univ \ C, N.cap x y := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
          exact hX_cap v hv
      _ ≤ ∑ x ∈ C, ∑ y ∈ Finset.univ \ C, N.cap x y :=
          Finset.sum_le_sum_of_subset hX_sub
      _ = N.cutCapacity C := rfl

end Cslib.Algorithms.WordRAM.OddCycleTransversal
