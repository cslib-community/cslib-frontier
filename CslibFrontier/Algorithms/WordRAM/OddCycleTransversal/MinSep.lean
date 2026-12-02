/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.NetworkProg
import CslibFrontier.Algorithms.WordRAM.ResidualBfs.Semantics
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.WramOmega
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

attribute [local wram_arith] octWorkspace splitCount sepBase colBase wBase wListBase digitBase
  guessBase keepBase flipBase flowBase distBase parBase sepOutBase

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

/-- Capacity from the source to `inIdx v` in `splitNet`. -/
theorem splitNet_cap_s_inIdx {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) (v : Fin n) :
    (splitNet G m s).cap (splitNet G m s).s (inIdx v) =
      if s.mem (keepBase n + v.val) = 1 then n + 1 else 0 := by
  unfold splitNet; dsimp only [inIdx]
  rw [ite_eq_left rfl, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel]

/-- Capacity from `outIdx v` to the sink in `splitNet`. -/
theorem splitNet_cap_outIdx_t {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) (v : Fin n) :
    (splitNet G m s).cap (outIdx v) (splitNet G m s).t =
      if s.mem (flipBase n + v.val) = 1 then n + 1 else 0 := by
  unfold splitNet; dsimp only [outIdx]
  rw [ite_eq_right (by omega), ite_eq_left rfl,
    ite_eq_left ⟨by omega, by wram_omega⟩,
    show v.val + n + 2 - (n + 2) = v.val by omega]

private theorem splitNet_cap_inIdx_outIdx {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) (v : Fin n) :
    (splitNet G m s).cap (inIdx v) (outIdx v) =
      if s.mem (wBase n + v.val) = 0 then 1 else 0 := by
  unfold splitNet; dsimp only [inIdx, outIdx]
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left ⟨by omega, by omega⟩, ite_eq_left (by omega), Nat.add_sub_cancel]

/-- Capacity from `outIdx u` to `inIdx v` in `splitNet`. -/
theorem splitNet_cap_outIdx_inIdx {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) (u v : Fin n) :
    (splitNet G m s).cap (outIdx u) (inIdx v) =
      if (prefixGraph G m).Adj u v then n + 1 else 0 := by
  unfold splitNet; dsimp only [outIdx, inIdx]
  have h4 : n + 2 ≤ u.val + n + 2 ∧ u.val + n + 2 < splitCount n ∧
      2 ≤ v.val + 2 ∧ v.val + 2 < n + 2 := by wram_omega
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_left h4]
  have hu : (⟨u.val + n + 2 - (n + 2), by omega⟩ : Fin n) = u := Fin.ext (by dsimp only; omega)
  have hv : (⟨v.val + 2 - 2, by omega⟩ : Fin n) = v := Fin.ext (by dsimp only; omega)
  rw [hu, hv]

/-- Every positive-capacity arc of `splitNet G m s` is one of the four split-network edge
families: source-to-keep-in, flip-out-to-sink, non-`W` in-to-out (capacity `1`), or
`prefixGraph G m` out-to-in. -/
theorem splitNet_cap_ne_zero {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {m : ℕ} {s : Memory.State} {x y : Fin (splitCount n)}
    (h : (splitNet G m s).cap x y ≠ 0) :
    (x = (splitNet G m s).s ∧ ∃ v : Fin n, y = inIdx v ∧ s.mem (keepBase n + v.val) = 1) ∨
    (∃ v : Fin n, x = outIdx v ∧ y = (splitNet G m s).t ∧ s.mem (flipBase n + v.val) = 1) ∨
    (∃ v : Fin n, x = inIdx v ∧ y = outIdx v ∧ s.mem (wBase n + v.val) = 0 ∧
      (splitNet G m s).cap x y = 1) ∨
    (∃ u v : Fin n, x = outIdx u ∧ y = inIdx v ∧ (prefixGraph G m).Adj u v) := by
  unfold splitNet at h
  dsimp only at h
  by_cases h1 : x.val = 0
  · rw [ite_eq_left h1] at h
    split_ifs at h with h2 h3 <;> try exact absurd rfl h
    exact Or.inl ⟨Fin.ext h1, ⟨y.val - 2, by omega⟩, Fin.ext (by dsimp only [inIdx]; omega), h3⟩
  · rw [ite_eq_right h1] at h
    by_cases h2 : y.val = 1
    · rw [ite_eq_left h2] at h
      split_ifs at h with h3 h4 <;> try exact absurd rfl h
      exact Or.inr (Or.inl ⟨⟨x.val - (n + 2), by wram_omega⟩,
        Fin.ext (by dsimp only [outIdx]; omega), Fin.ext h2, h4⟩)
    · rw [ite_eq_right h2] at h
      by_cases h3 : 2 ≤ x.val ∧ x.val < n + 2
      · rw [ite_eq_left h3] at h
        split_ifs at h with h4 h5 <;> try exact absurd rfl h
        refine Or.inr (Or.inr (Or.inl ⟨⟨x.val - 2, by omega⟩,
          Fin.ext (by dsimp only [inIdx]; omega), Fin.ext (by dsimp only [outIdx]; omega), h5, ?_⟩))
        unfold splitNet; dsimp only
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_left h4, ite_eq_left h5]
      · rw [ite_eq_right h3] at h
        split_ifs at h with h4 h5 <;> try exact absurd rfl h
        exact Or.inr (Or.inr (Or.inr ⟨⟨x.val - (n + 2), by wram_omega⟩, ⟨y.val - 2, by omega⟩,
          Fin.ext (by dsimp only [outIdx]; omega), Fin.ext (by dsimp only [inIdx]; omega), h5⟩))

/-- Any cut whose positive-capacity crossing arcs are unit in-to-out vertex-split edges of
vertices in `A` has capacity at most `A.card`. -/
theorem cutCapacity_le_card_of_inOut {n : ℕ} {N : Network (Fin (splitCount n))}
    {K : Finset (Fin (splitCount n))} {A : Finset (Fin n)}
    (harcs : ∀ x ∈ K, ∀ y ∈ Finset.univ \ K, N.cap x y ≠ 0 →
      ∃ v ∈ A, x = inIdx v ∧ y = outIdx v ∧ N.cap x y ≤ 1) :
    N.cutCapacity K ≤ A.card := by
  have hrow : ∀ x ∈ K,
      (∑ y ∈ Finset.univ \ K, N.cap x y) ≤ if ∃ v ∈ A, x = inIdx v then 1 else 0 := by
    intro x hx
    split_ifs with hex
    · obtain ⟨v, _, rfl⟩ := hex
      calc ∑ y ∈ Finset.univ \ K, N.cap (inIdx v) y
          ≤ ∑ y ∈ Finset.univ \ K, if y = outIdx v then 1 else 0 :=
            Finset.sum_le_sum fun y hy => by
              by_cases h0 : N.cap (inIdx v) y = 0
              · rw [h0]; exact Nat.zero_le _
              · obtain ⟨u, _, hu, rfl, hle⟩ := harcs _ hx y hy h0
                rw [ite_eq_left (congrArg outIdx (inIdx_injective n hu.symm))]
                exact hle
        _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> omega
    · refine le_of_eq (Finset.sum_eq_zero fun y hy => by_contra fun h0 => ?_)
      obtain ⟨v, hv, hx', _⟩ := harcs x hx y hy h0
      exact hex ⟨v, hv, hx'⟩
  calc N.cutCapacity K
      ≤ ∑ x ∈ K, if ∃ v ∈ A, x = inIdx v then 1 else 0 := Finset.sum_le_sum hrow
    _ = (K.filter fun x => ∃ v ∈ A, x = inIdx v).card := by simp
    _ ≤ (A.image (inIdx (n := n))).card :=
        Finset.card_le_card fun x hx => by
          obtain ⟨_, v, hv, rfl⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
    _ = A.card := Finset.card_image_of_injective _ (inIdx_injective n)

private theorem splitNet_congr {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m : ℕ)
    {s₁ s₂ : Memory.State} (h : ∀ a < flowBase n, s₁.mem a = s₂.mem a) :
    splitNet G m s₁ = splitNet G m s₂ := by
  unfold splitNet; congr 1; funext x y; dsimp only
  by_cases h1 : x.val = 0
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : 2 ≤ y.val ∧ y.val < n + 2
    · rw [ite_eq_left h2, ite_eq_left h2, h _ (by wram_omega)]
    · rw [ite_eq_right h2, ite_eq_right h2]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : y.val = 1
    · rw [ite_eq_left h2, ite_eq_left h2]
      by_cases h3 : n + 2 ≤ x.val ∧ x.val < splitCount n
      · rw [ite_eq_left h3, ite_eq_left h3, h _ (by wram_omega)]
      · rw [ite_eq_right h3, ite_eq_right h3]
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : 2 ≤ x.val ∧ x.val < n + 2
      · rw [ite_eq_left h3, ite_eq_left h3]
        by_cases h4 : y.val = x.val + n
        · rw [ite_eq_left h4, ite_eq_left h4, h _ (by wram_omega)]
        · rw [ite_eq_right h4, ite_eq_right h4]
      · rw [ite_eq_right h3, ite_eq_right h3]

private theorem cap_splitNet_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) (x y : Fin (splitCount n)) :
    (splitNet G m s).cap x y ≤ n + 1 := by
  unfold splitNet; dsimp only; split_ifs <;> omega

private theorem clientResult_readSplitCap {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {m : ℕ} {s : Memory.State} (hG : MatrixLoaded G s) (x y : Fin (splitCount n)) :
    (Memory.spec 0).clientResult s (readSplitCap (((n, m), x.val), y.val)) =
      (splitNet G m s).cap x y ∧
    (Memory.spec 0).clientState s (readSplitCap (((n, m), x.val), y.val)) = s := by
  refine ⟨?_, clientState_readSplitCap _ s⟩
  unfold readSplitCap splitNet
  dsimp only [SplitNetArgs.n, SplitNetArgs.m, SplitNetArgs.arg1]
  rw [clientResult_bind_read]
  by_cases h1 : x.val = 0
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 2 ≤ y.val ∧ y.val < n + 2
    · rw [ite_eq_left h2, ite_eq_left h2, clientResult_bind_read]; split_ifs <;> rfl
    · rw [ite_eq_right h2, ite_eq_right h2]; rfl
  · simp only [h1, ↓reduceIte]
    by_cases h2 : y.val = 1
    · simp only [h2, ↓reduceIte]
      by_cases h3 : n + 2 ≤ x.val ∧ x.val < splitCount n
      · rw [ite_eq_left h3, ite_eq_left h3, clientResult_bind_read]; split_ifs <;> rfl
      · rw [ite_eq_right h3, ite_eq_right h3]; rfl
    · simp only [h2, ↓reduceIte]
      by_cases h3 : 2 ≤ x.val ∧ x.val < n + 2
      · rw [ite_eq_left h3, ite_eq_left h3]
        by_cases h4 : y.val = x.val + n
        · rw [ite_eq_left h4, ite_eq_left h4, clientResult_bind_read]; split_ifs <;> rfl
        · rw [ite_eq_right h4, ite_eq_right h4]; rfl
      · rw [ite_eq_right h3, ite_eq_right h3]
        by_cases h4 : n + 2 ≤ x.val ∧ x.val < splitCount n ∧ 2 ≤ y.val ∧ y.val < n + 2
        · rw [ite_eq_left h4, dite_eq_left h4]
          let u : Fin n := ⟨x.val - (n + 2), by wram_omega⟩
          let v : Fin n := ⟨y.val - 2, by omega⟩
          have hmem : s.mem (3 + (x.val - (n + 2)) * n + (y.val - 2)) =
              if G.Adj u v then 1 else 0 := hG u v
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
  have hG' : MatrixLoaded G s := hG.congr fun a ha => hlow a (by wram_omega)
  obtain ⟨hcap_r, hcap_s⟩ := clientResult_readSplitCap (m := m) hG' x y
  rw [splitNet_congr G m hlow] at hcap_r
  unfold readResCap
  rw [clientResult_bind, clientState_bind, hcap_r, hcap_s]
  dsimp only [SplitNetArgs.n, SplitNetArgs.arg1]
  rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
    clientState_bind_read, hf x y, hf y x,
    ite_eq_left ⟨cap_splitNet_le G m s₀ x y, f.le_cap x y,
      (f.le_cap y x).trans (cap_splitNet_le G m s₀ y x)⟩]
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
    (fun c => distBase c.1) (fun c => parBase c.1) readResCap
    (c := (n, m)) (N := splitNet G m s₀) f le_rfl
  intro t ht u v
  refine clientResult_readResCap hG (fun a ha => (ht a (by wram_omega)).trans (hlow a ha))
    (fun x y => (ht _ (by dsimp only [distBase]; nlinarith [x.isLt, y.isLt])).trans (hf x y)) u v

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
            u_st.mem (flowBase n + x.val * splitCount n + y.val)) := by
  let M := splitCount n
  let frame : Set ℕ := {a | a < flowBase n ∨ distBase n ≤ a}
  intro rem cur s hrem hcur hp_mem hf_sub
  obtain ⟨hkeep, hr⟩ := iterate_augment_spec pushUnitStep n f 1 parOf
    (fun x => parBase n + x.val) (fun x y => flowBase n + x.val * M + y.val) frame
    (fun _ => Or.inr (by wram_omega))
    (fun _ _ ha => preservesAt_pushUnitStep ha) hpar
    (fun t cur hpos hlt hpar_val hf_fwd hf_rev => by
      have hf_lt_cap (hrev : ¬ 0 < f cur (parOf cur)) : f (parOf cur) cur ≤ n := by
        have hrc := (hpar cur hpos hlt).2
        have hcap := cap_splitNet_le G m s₀ (parOf cur) cur
        have hf := f.le_cap (parOf cur) cur
        unfold Network.Flow.resCap at hrc; omega
      have haddr {a b u v : Fin (splitCount n)} :
          flowBase n + a.val * splitCount n + b.val =
            flowBase n + u.val * splitCount n + v.val ↔ a = u ∧ b = v := by
        simpa only [Nat.add_assoc, Nat.add_right_inj] using
          (List.fin_mul_add_inj (x₁ := a) (y₁ := b) (x₂ := u) (y₂ := v))
      have hne_pc : parOf cur ≠ cur := fun h => by
        have := (hpar cur hpos hlt).1; rw [h] at this; omega
      by_cases hrev0 : 0 < f cur (parOf cur)
      · have hst : (Memory.spec 0).clientResult t (pushUnitStep (n, cur.val)) = (parOf cur).val ∧
            (Memory.spec 0).clientState t (pushUnitStep (n, cur.val)) =
              ⟨Function.update t.mem (flowBase n + cur.val * M + (parOf cur).val)
                (f cur (parOf cur) - 1), t.frontier⟩ := by
          unfold pushUnitStep
          rw [clientResult_bind_read, clientState_bind_read, ite_eq_left cur.isLt,
            clientResult_bind_read, clientState_bind_read, hpar_val, ite_eq_left (parOf cur).isLt,
            clientResult_bind_read, clientState_bind_read, hf_rev, ite_eq_left hrev0,
            clientResult_bind_write, clientState_bind_write]
          exact ⟨rfl, rfl⟩
        refine ⟨hst.1, fun x y => ?_⟩
        dsimp only [M] at x y hst hf_fwd hf_rev ⊢
        rw [hst.2]
        have hmin1 : min 1 (f cur (parOf cur)) = 1 := min_eq_left hrev0
        simp only [Function.update_apply, haddr, Prod.mk.injEq, and_comm]
        split_ifs <;> simp_all
      · have hrev_eq : f cur (parOf cur) = 0 := by omega
        have hst : (Memory.spec 0).clientResult t (pushUnitStep (n, cur.val)) = (parOf cur).val ∧
            (Memory.spec 0).clientState t (pushUnitStep (n, cur.val)) =
              ⟨Function.update t.mem (flowBase n + (parOf cur).val * M + cur.val)
                (f (parOf cur) cur + 1), t.frontier⟩ := by
          unfold pushUnitStep
          rw [clientResult_bind_read, clientState_bind_read, ite_eq_left cur.isLt,
            clientResult_bind_read, clientState_bind_read, hpar_val, ite_eq_left (parOf cur).isLt,
            clientResult_bind_read, clientState_bind_read, hf_rev, ite_eq_right hrev0,
            clientResult_bind_read, clientState_bind_read, hf_fwd, ite_eq_left (hf_lt_cap hrev0),
            clientResult_bind_write, clientState_bind_write]
          exact ⟨rfl, rfl⟩
        refine ⟨hst.1, fun x y => ?_⟩
        dsimp only [M] at x y hst hf_fwd hf_rev ⊢
        rw [hst.2]
        simp only [Function.update_apply, haddr, Prod.mk.injEq, and_comm]
        split_ifs <;> simp_all)
    rem cur s hrem hcur hp_mem hf_sub
  exact ⟨fun a ha => hkeep a (Or.inl ha), hr⟩

private def midCut (n : ℕ) : Finset (Fin (splitCount n)) :=
  Finset.univ.filter fun x => x.val = 0 ∨ (2 ≤ x.val ∧ x.val < n + 2)

private theorem isCut_midCut {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) :
    (splitNet G m s).IsCut (midCut n) :=
  ⟨by simp [midCut, splitNet], by simp [midCut, splitNet]⟩

private theorem cutCapacity_midCut_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) :
    (splitNet G m s).cutCapacity (midCut n) ≤ n := by
  refine (cutCapacity_le_card_of_inOut (A := Finset.univ) fun x hx y hy hne => ?_).trans_eq
    (Fintype.card_fin n)
  simp only [midCut, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx hy
  rcases splitNet_cap_ne_zero hne with
    ⟨_, v, rfl, _⟩ | ⟨v, rfl, _, _⟩ | ⟨v, rfl, rfl, _, hcap1⟩ | ⟨u, _, rfl, _, _⟩
  · exact absurd (Or.inr ⟨by dsimp only [inIdx]; omega, by dsimp only [inIdx]; omega⟩) hy
  · dsimp only [outIdx] at hx; omega
  · exact ⟨v, Finset.mem_univ _, rfl, rfl, hcap1.le⟩
  · dsimp only [outIdx] at hx; omega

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
  refine ⟨fun a ha => preservesAt_minSepProg ha s, ?_⟩
  let M := splitCount n
  have hst_ne : N.s ≠ N.t := by
    intro h; have := congrArg Fin.val h; dsimp only [N, splitNet] at this; omega
  set s1 := (Memory.spec 0).clientState s (fillConstProg (flowBase n) 0 (M * M))
  have hs1 := fillConstProg_state (flowBase n) 0 (M * M) s
  have hf0 : FlowStored (Network.Flow.zero N) s1 := fun x y => by
    have hxy := hs1.1 (x.val * M + y.val) (by dsimp only [M]; nlinarith [x.isLt, y.isLt])
    rwa [← Nat.add_assoc] at hxy
  obtain ⟨_, hs2_low, f_end, hf_end, hdone_or⟩ := iterate_nat_inv augRoundStep (n, m) n
    (fun r st => (∀ a < flowBase n, st.mem a = s.mem a) ∧
      ∃ f : N.Flow, FlowStored f st ∧ (¬ f.ResReachable N.s N.t ∨ (r : ℤ) ≤ f.value))
    (fun r _ st ⟨hst_low, f, hf_st, hval_or⟩ => by
      unfold augRoundStep
      dsimp only [GraphStepArgs.n, GraphStepArgs.m]
      rw [clientResult_bind, clientState_bind, clientResult_bind_read, clientState_bind_read]
      set tb := (Memory.spec 0).clientState st (bfsProg (n, m))
      obtain ⟨htb_low, htb_dist, htb_par⟩ := bfsProg_spec hG hst_low f hf_st
      have htb_flow : ∀ a < flowBase n, tb.mem a = s.mem a :=
        fun a ha => (htb_low a (by wram_omega)).trans (hst_low a ha)
      have hf_tb : FlowStored f tb := fun x y =>
        (htb_low _ (by dsimp only [distBase]; nlinarith [x.isLt, y.isLt])).trans (hf_st x y)
      have hd1_eq : tb.mem (distBase n + 1) = f.resDist N.t := htb_dist N.t
      by_cases hd1 : tb.mem (distBase n + 1) < M
      · rw [ite_eq_left hd1, clientResult_bind, clientResult_pure, clientState_bind,
          clientState_pure, hd1_eq]
        have ht_reach : f.ResReachable N.s N.t := by
          rw [← f.resDist_lt_card_iff_resReachable, Fintype.card_fin]; rwa [← hd1_eq]
        have hr_le : (r : ℤ) ≤ f.value := hval_or.resolve_left (not_not.mpr ht_reach)
        choose! parOf hp_mem hpar using htb_par
        have hd1_lt : f.resDist N.t < M := by omega
        obtain ⟨hp_head, _, hp_nd, hp_arcs⟩ := buildPath_props f parOf hpar (f.resDist N.t) N.t
          hd1_lt rfl
        have hp_last := buildPath_getLast? parOf (f.resDist N.t) N.t
        let f' := f.augment (buildPath parOf (f.resDist N.t) N.t) hp_nd hp_head hp_last 1 hp_arcs
        have hpush := iterate_pushUnitStep_spec f parOf hpar (f.resDist N.t) N.t tb hd1_lt rfl
          hp_mem fun x y _ => hf_tb x y
        refine ⟨rfl, fun a ha => (hpush.1 a ha).trans (htb_flow a ha), f', fun x y => ?_,
          Or.inr ?_⟩
        · change ((Memory.spec 0).clientState tb
            (iterate pushUnitStep n (f.resDist N.t) N.t.val)).mem _ = f' x y
          rw [hpush.2 x y, hf_tb x y]; rfl
        · have hval' := f.value_augment hst_ne hp_nd hp_head hp_last 1 hp_arcs
          change ((r + 1 : ℕ) : ℤ) ≤ f'.value; rw [hval']; omega
      · rw [ite_eq_right hd1]
        simp only [client_simps]
        refine ⟨trivial, htb_flow, f, hf_tb, Or.inl ?_⟩
        rw [← f.resDist_lt_card_iff_resReachable, Fintype.card_fin, ← hd1_eq]; exact hd1)
    ⟨fun a ha => hs1.2 a (Or.inl ha), Network.Flow.zero N, hf0, Or.inr (by simp)⟩
  set s2 := (Memory.spec 0).clientState s1 (iterate augRoundStep (n, m) n 0)
  have hno_aug : ¬ ∃ p, f_end.IsAugmentingPath p := by
    rw [f_end.exists_augmentingPath_iff_resReachable]
    rcases hdone_or with hnr | hval_ge
    · exact hnr
    · intro hreach
      obtain ⟨p, hp⟩ := f_end.exists_augmentingPath_iff_resReachable.mpr hreach
      have hlt := f_end.lt_value_augmentByBottleneck hst_ne hp
      have hle_cut := (f_end.augmentByBottleneck p hp).value_le_cutCapacity (isCut_midCut G m s)
      have hcap_mid : N.cutCapacity (midCut n) ≤ n := cutCapacity_midCut_le G m s
      omega
  set s3 := (Memory.spec 0).clientState s2 (bfsProg (n, m))
  obtain ⟨hs3_low, hs3_dist, _⟩ := bfsProg_spec hG hs2_low f_end hf_end
  let C := f_end.reachableCut
  have hmin : N.IsMinCut C :=
    f_end.isMinCut_of_value_eq_cutCapacity (f_end.reachableCut_isCut hno_aug)
      (f_end.value_eq_cutCapacity_reachableCut hno_aug)
  have hcapC_le : N.cutCapacity C ≤ n :=
    (hmin.2 (midCut n) (isCut_midCut G m s)).trans (cutCapacity_midCut_le G m s)
  have hdist_iff : ∀ x : Fin M, s3.mem (distBase n + x.val) < M ↔ x ∈ C := fun x => by
    rw [hs3_dist x, f_end.mem_reachableCut_iff, ← f_end.resDist_lt_card_iff_resReachable,
      Fintype.card_fin]
  let X₀ : Finset (Fin n) := Finset.univ.filter fun v =>
    s.mem (wBase n + v.val) = 0 ∧ inIdx v ∈ C ∧ outIdx v ∉ C
  obtain ⟨_, hpre_end, hsep_end, hcnt_end⟩ := iterate_fst_inv extractSepStep n n 0
    (fun k cnt st =>
      (∀ a < sepOutBase n, st.mem a = s3.mem a) ∧
      (∀ v : Fin n, v.val < k → st.mem (sepOutBase n + v.val) = if v ∈ X₀ then 1 else 0) ∧
      cnt = (X₀.filter fun v => v.val < k).card)
    (fun k hk cnt st ⟨hst_pre, hprev, hcnt⟩ => by
      let vFin : Fin n := ⟨k, hk⟩
      have hw_eq : st.mem (wBase n + k) = s.mem (wBase n + k) :=
        (hst_pre _ (by wram_omega)).trans ((hs3_low _ (by wram_omega)).trans
          (hs2_low _ (by wram_omega)))
      have hdin_eq : st.mem (distBase n + (k + 2)) = s3.mem (distBase n + (inIdx vFin).val) :=
        hst_pre _ (by wram_omega)
      have hdout_eq : st.mem (distBase n + (k + n + 2)) = s3.mem (distBase n + (outIdx vFin).val) :=
        hst_pre _ (by wram_omega)
      have hout_le : s3.mem (distBase n + (outIdx vFin).val) ≤ M := by
        rw [hs3_dist]; simpa [Fintype.card_fin] using f_end.resDist_le_card (outIdx vFin)
      have hpred : (s.mem (wBase n + k) = 0 ∧
          s3.mem (distBase n + (inIdx vFin).val) < M ∧
          s3.mem (distBase n + (outIdx vFin).val) = M) ↔ vFin ∈ X₀ := by
        simp only [X₀, Finset.mem_filter, Finset.mem_univ, true_and,
          ← hdist_iff (inIdx vFin), ← hdist_iff (outIdx vFin)]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩⟩
      unfold extractSepStep
      dsimp only [LoopAccArgs.idx, LoopAccArgs.acc]
      rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
        clientState_bind_read, clientResult_bind_read, clientState_bind_read,
        hw_eq, hdin_eq, hdout_eq]
      have hstep :
          (Memory.spec 0).clientResult st
            (if s.mem (wBase n + k) = 0 ∧ s3.mem (distBase n + (inIdx vFin).val) < M ∧
                s3.mem (distBase n + (outIdx vFin).val) = M then
              (do Memory.write (sepOutBase n + k) 1; pure (k + 1, cnt + 1))
            else
              (do Memory.write (sepOutBase n + k) 0; pure (k + 1, cnt))) =
            (k + 1, cnt + if vFin ∈ X₀ then 1 else 0) ∧
          (Memory.spec 0).clientState st
            (if s.mem (wBase n + k) = 0 ∧ s3.mem (distBase n + (inIdx vFin).val) < M ∧
                s3.mem (distBase n + (outIdx vFin).val) = M then
              (do Memory.write (sepOutBase n + k) 1; pure (k + 1, cnt + 1))
            else
              (do Memory.write (sepOutBase n + k) 0; pure (k + 1, cnt))) =
            ⟨Function.update st.mem (sepOutBase n + k) (if vFin ∈ X₀ then 1 else 0),
              st.frontier⟩ := by
        by_cases hp : vFin ∈ X₀ <;> simp [hpred, hp, client_simps] <;> rfl
      rw [hstep.1, hstep.2]
      refine ⟨rfl, fun a ha => (Function.update_of_ne (by omega) _ _).trans (hst_pre a ha),
        (forall_fin_lt_succ hk).mpr ⟨fun u hu =>
          (Function.update_of_ne (by omega) _ _).trans (hprev u hu),
          by simp [vFin]⟩,
        by rw [card_filter_val_lt_succ hk, hcnt]⟩)
    ⟨fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), by simp⟩
  set s4 := (Memory.spec 0).clientState s3 (iterate extractSepStep n n (0, 0))
  set vc_end := (Memory.spec 0).clientResult s3 (iterate extractSepStep n n (0, 0))
  have hprog : res = vc_end.2 ∧ t = s4 := by
    dsimp only [res, t, minSepProg]
    rw [clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
      clientResult_pure, clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_pure]
    exact ⟨rfl, rfl⟩
  have hsep_fin : ∀ v : Fin n, s4.mem (sepOutBase n + v.val) =
      if s.mem (wBase n + v.val) = 0 ∧ inIdx v ∈ C ∧ outIdx v ∉ C then 1 else 0 := fun v => by
    simpa [X₀] using hsep_end v v.isLt
  have hX_eq : (Finset.univ.filter fun v : Fin n => s4.mem (sepOutBase n + v.val) = 1) = X₀ := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsep_end v v.isLt]
    by_cases h : v ∈ X₀ <;> simp [h]
  have hcnt_fin : vc_end.2 = X₀.card := by
    rwa [Finset.filter_eq_self.mpr fun v _ => v.isLt] at hcnt_end
  rw [hprog.1, hprog.2, hX_eq]
  refine ⟨C, hmin, hcapC_le,
    fun x => (hpre_end (distBase n + x.val) (by have := x.isLt; wram_omega)).symm ▸ hdist_iff x,
    hsep_fin, hcnt_fin, ?_⟩
  rw [hcnt_fin]
  have hX_sub : X₀.image (inIdx (n := n)) ⊆ C := fun x hx => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hv).2.2.1
  calc X₀.card
      = (X₀.image (inIdx (n := n))).card :=
        (Finset.card_image_of_injective X₀ (inIdx_injective n)).symm
    _ = ∑ _x ∈ X₀.image (inIdx (n := n)), 1 := by simp
    _ ≤ ∑ x ∈ X₀.image (inIdx (n := n)), ∑ y ∈ Finset.univ \ C, N.cap x y := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hw0, _, hout⟩ := (Finset.mem_filter.mp hv).2
        have hcap1 : N.cap (inIdx v) (outIdx v) = 1 := by
          rw [splitNet_cap_inIdx_outIdx, ite_eq_left hw0]
        exact hcap1 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hout⟩)
    _ ≤ N.cutCapacity C := Finset.sum_le_sum_of_subset hX_sub

end Cslib.Algorithms.WordRAM.OddCycleTransversal
