/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Real-Capacitated Network Flows and the Max-Flow / Min-Cut Theorem

This module extends finite directed flow networks from integral capacities to arbitrary nonnegative
real capacities.

## Main definitions

* `Cslib.Algorithms.Lean.MaxFlow.RealNetwork`: directed flow network on a vertex type `V`
  with nonnegative real capacities `cap : V → V → ℝ`, source `s`, and sink `t`.
* `Cslib.Algorithms.Lean.MaxFlow.RealNetwork.IsCut`, `RealNetwork.cutCapacity`:
  vertex-partition `s`-`t` cuts and their total forward capacity.
* `Cslib.Algorithms.Lean.MaxFlow.RealNetwork.Flow`, `Flow.netOut`, `Flow.value`:
  feasible real-valued `s`-`t` flows and their net source outflow.

## Main results

* `Cslib.Algorithms.Lean.MaxFlow.RealNetwork.Flow.value_le_cutCapacity`: weak duality,
  showing that every feasible flow has value at most the capacity of any `s`-`t` cut.
* `Cslib.Algorithms.Lean.MaxFlow.RealNetwork.exists_maxFlow_eq_minCut`: strong duality
  (real-capacity Max-Flow / Min-Cut), proved by integer capacity scaling via the integral
  Ford–Fulkerson theorem and compactness of the feasible flow polytope.
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

/-- A directed flow network on vertex type `V` with nonnegative real capacities. -/
structure RealNetwork (V : Type*) where
  /-- Edge capacities `cap u v ≥ 0`. -/
  cap : V → V → ℝ
  /-- Every capacity is nonnegative. -/
  cap_nonneg : ∀ u v, 0 ≤ cap u v
  /-- Source vertex. -/
  s : V
  /-- Sink vertex. -/
  t : V

namespace RealNetwork

variable {V : Type*} [Fintype V]

/-- An `s`-`t` cut in a real-capacitated network. -/
def IsCut (N : RealNetwork V) (S : Finset V) : Prop :=
  N.s ∈ S ∧ N.t ∉ S

omit [Fintype V] in
theorem isCut_iff (N : RealNetwork V) (S : Finset V) :
    N.IsCut S ↔ N.s ∈ S ∧ N.t ∉ S := by rfl

/-- Capacity of an `s`-`t` cut `S`. -/
def cutCapacity [DecidableEq V] (N : RealNetwork V) (S : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, N.cap u v

theorem cutCapacity_eq [DecidableEq V] (N : RealNetwork V) (S : Finset V) :
    N.cutCapacity S = ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, N.cap u v := by rfl

/-- A feasible real-valued `s`-`t` flow in `N`. -/
@[ext]
structure Flow (N : RealNetwork V) where
  /-- Flow on each directed arc `(u, v)`. -/
  toFun : V → V → ℝ
  /-- Flow is nonnegative on every arc. -/
  nonneg : ∀ u v, 0 ≤ toFun u v
  /-- Flow respects capacities. -/
  le_cap : ∀ u v, toFun u v ≤ N.cap u v
  /-- Flow conservation at every intermediate vertex. -/
  conserve : ∀ v, v ≠ N.s → v ≠ N.t → ∑ u, toFun u v = ∑ w, toFun v w

/-- Net outflow from a vertex `u`. -/
def Flow.netOut {N : RealNetwork V} (f : N.Flow) (u : V) : ℝ :=
  (∑ v, f.toFun u v) - (∑ v, f.toFun v u)

/-- Total value of a real flow (net outflow from the source `N.s`). -/
def Flow.value {N : RealNetwork V} (f : N.Flow) : ℝ :=
  f.netOut N.s

/-- Weak duality for real-capacitated flows: `f.value ≤ N.cutCapacity S` for every `s`-`t` cut. -/
theorem Flow.value_le_cutCapacity [DecidableEq V] {N : RealNetwork V} (f : N.Flow)
    {S : Finset V} (hS : N.IsCut S) :
    f.value ≤ N.cutCapacity S := by
  have hsum_net : ∑ u ∈ S, f.netOut u = f.value := by
    rw [← Finset.add_sum_erase _ _ hS.1]
    have hrest : ∑ u ∈ S.erase N.s, f.netOut u = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hus : u ≠ N.s := (Finset.mem_erase.mp hu).1
      have hut : u ≠ N.t := fun h ↦ hS.2 (h ▸ (Finset.mem_erase.mp hu).2)
      simp [Flow.netOut, f.conserve u hus hut]
    rw [hrest, add_zero]
    rfl
  have hnet_cut :
      ∑ u ∈ S, f.netOut u =
        (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f.toFun u v) -
          (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f.toFun v u) := by
    simp only [Flow.netOut, Finset.sum_sub_distrib]
    have hsplit_out :
        ∑ u ∈ S, ∑ v : V, f.toFun u v =
          (∑ u ∈ S, ∑ v ∈ S, f.toFun u v) +
            (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f.toFun u v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    have hsplit_in :
        ∑ u ∈ S, ∑ v : V, f.toFun v u =
          (∑ u ∈ S, ∑ v ∈ S, f.toFun v u) +
            (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f.toFun v u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    have hdiag : ∑ u ∈ S, ∑ v ∈ S, f.toFun u v = ∑ u ∈ S, ∑ v ∈ S, f.toFun v u :=
      Finset.sum_comm
    linarith
  rw [← hsum_net, hnet_cut]
  have hback : 0 ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f.toFun v u :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ f.nonneg v u
  have hfwd : ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f.toFun u v ≤ N.cutCapacity S :=
    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ f.le_cap u v
  linarith

/-- **Real-Valued Max-Flow Min-Cut Theorem**: for any finite directed network with nonnegative
real capacities and `s ≠ t`, there exist a feasible flow `f` and an `s`-`t` cut `S` such that
`f.value = N.cutCapacity S`. Proved by integer capacity scaling via
`Cslib.Algorithms.Lean.MaxFlow.Network.exists_maxFlow_eq_minCut` and compactness. -/
theorem exists_maxFlow_eq_minCut [DecidableEq V] (N : RealNetwork V) (hst : N.s ≠ N.t) :
    ∃ (f : N.Flow) (S : Finset V), N.IsCut S ∧ f.value = N.cutCapacity S := by
  classical
  let P : Set (V × V → ℝ) :=
    { g | (∀ p, 0 ≤ g p ∧ g p ≤ N.cap p.1 p.2) ∧
          (∀ v, v ≠ N.s → v ≠ N.t → ∑ u, g (u, v) = ∑ w, g (v, w)) }
  have hP_compact : IsCompact P := by
    have hbox : IsCompact (Set.pi Set.univ fun p : V × V ↦ Set.Icc (0 : ℝ) (N.cap p.1 p.2)) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hP_eq : P = (Set.pi Set.univ fun p : V × V ↦ Set.Icc (0 : ℝ) (N.cap p.1 p.2)) ∩
        ⋂ v : V, { g : V × V → ℝ | v ≠ N.s → v ≠ N.t → ∑ u, g (u, v) = ∑ w, g (v, w) } := by
      ext g
      simp only [P, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc,
        Set.mem_iInter]
    rw [hP_eq]
    refine hbox.inter_right (isClosed_iInter fun v ↦ ?_)
    by_cases hvs : v = N.s
    · simp [hvs]
    · by_cases hvt : v = N.t
      · simp [hvt]
      · have hset :
            { g : V × V → ℝ | v ≠ N.s → v ≠ N.t → ∑ u, g (u, v) = ∑ w, g (v, w) } =
              { g : V × V → ℝ | ∑ u, g (u, v) = ∑ w, g (v, w) } := by
          ext g
          simp [hvs, hvt]
        rw [hset]
        exact isClosed_eq (by fun_prop) (by fun_prop)
  have h0_mem : (0 : V × V → ℝ) ∈ P := by
    refine ⟨fun p ↦ ⟨le_rfl, N.cap_nonneg p.1 p.2⟩, fun _ _ _ ↦ by simp⟩
  let valFn : (V × V → ℝ) → ℝ := fun g ↦ (∑ v, g (N.s, v)) - (∑ v, g (v, N.s))
  have hval_cont : Continuous valFn := by fun_prop
  obtain ⟨gMax, hgMax_mem, hgMax_max⟩ :=
    hP_compact.exists_isMaxOn ⟨0, h0_mem⟩ hval_cont.continuousOn
  let fMax : N.Flow :=
    { toFun := fun u v ↦ gMax (u, v)
      nonneg := fun u v ↦ (hgMax_mem.1 (u, v)).1
      le_cap := fun u v ↦ (hgMax_mem.1 (u, v)).2
      conserve := hgMax_mem.2 }
  have hcuts_nonempty : (Finset.univ.filter fun S : Finset V ↦ N.IsCut S).Nonempty := by
    refine ⟨{N.s}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self N.s, ?_⟩⟩
    simpa [Finset.mem_singleton] using hst.symm
  obtain ⟨SMin, hSMin_mem, hSMin_min⟩ :=
    Finset.exists_min_image (Finset.univ.filter fun S : Finset V ↦ N.IsCut S)
      N.cutCapacity hcuts_nonempty
  have hSMin_cut : N.IsCut SMin := (Finset.mem_filter.mp hSMin_mem).2
  refine ⟨fMax, SMin, hSMin_cut, le_antisymm (fMax.value_le_cutCapacity hSMin_cut) ?_⟩
  have happrox : ∀ k : ℕ, 1 ≤ k →
      N.cutCapacity SMin - ((Fintype.card V * Fintype.card V : ℕ) : ℝ) / k ≤ fMax.value := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    let Nk : Cslib.Algorithms.Lean.MaxFlow.Network V :=
      { cap := fun u v ↦ Nat.floor ((k : ℝ) * N.cap u v)
        s := N.s
        t := N.t }
    obtain ⟨fk, Sk, _, hSk_min, hfk_eq⟩ :=
      Cslib.Algorithms.Lean.MaxFlow.Network.exists_maxFlow_eq_minCut Nk hst
    have hSk_cut : N.IsCut Sk := hSk_min.1
    let gk : V × V → ℝ := fun p ↦ (fk p.1 p.2 : ℝ) / k
    have hgk_mem : gk ∈ P := by
      refine ⟨fun p ↦ ⟨div_nonneg (Nat.cast_nonneg _) hk_pos.le, ?_⟩, fun v hvs hvt ↦ ?_⟩
      · rw [div_le_iff₀ hk_pos]
        calc (fk p.1 p.2 : ℝ) ≤ (Nk.cap p.1 p.2 : ℝ) := Nat.cast_le.mpr (fk.le_cap p.1 p.2)
          _ ≤ (k : ℝ) * N.cap p.1 p.2 :=
              Nat.floor_le (mul_nonneg hk_pos.le (N.cap_nonneg p.1 p.2))
          _ = N.cap p.1 p.2 * k := mul_comm _ _
      · simp only [gk, ← Finset.sum_div]
        congr 1
        exact_mod_cast fk.conserve v hvs hvt
    have hgk_le : valFn gk ≤ fMax.value := hgMax_max hgk_mem
    have hval_gk : valFn gk = (fk.value : ℝ) / k := by
      simp only [valFn, gk, Cslib.Algorithms.Lean.MaxFlow.Network.Flow.value,
        Cslib.Algorithms.Lean.MaxFlow.Network.Flow.netOut, ← Finset.sum_div]
      rw [← sub_div]
      push_cast
      rfl
    have hcap_Sk :
        (k : ℝ) * N.cutCapacity Sk - ((Fintype.card V * Fintype.card V : ℕ) : ℝ) ≤
          (Nk.cutCapacity Sk : ℝ) := by
      simp only [cutCapacity, Cslib.Algorithms.Lean.MaxFlow.Network.cutCapacity, Nat.cast_sum,
        Finset.mul_sum]
      have hcard :
          ((Fintype.card V * Fintype.card V : ℕ) : ℝ) ≥
            ∑ _u ∈ Sk, ∑ _v ∈ Finset.univ \ Sk, (1 : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_mul]
        have h1 : (Sk.card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (Finset.card_le_univ Sk)
        have h2 : ((Finset.univ \ Sk).card : ℝ) ≤ Fintype.card V :=
          Nat.cast_le.mpr (Finset.card_le_univ _)
        exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hfloor_sum :
          ∑ u ∈ Sk, ∑ v ∈ Finset.univ \ Sk, ((k : ℝ) * N.cap u v - 1) ≤
            ∑ u ∈ Sk, ∑ v ∈ Finset.univ \ Sk, (Nk.cap u v : ℝ) := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
        linarith [Nat.lt_floor_add_one ((k : ℝ) * N.cap u v)]
      simp only [Finset.sum_sub_distrib] at hfloor_sum
      linarith
    have hmin_le : N.cutCapacity SMin ≤ N.cutCapacity Sk :=
      hSMin_min Sk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSk_cut⟩)
    have hfk_real : (fk.value : ℝ) = (Nk.cutCapacity Sk : ℝ) := by
      exact_mod_cast hfk_eq
    calc N.cutCapacity SMin - ((Fintype.card V * Fintype.card V : ℕ) : ℝ) / k
        ≤ N.cutCapacity Sk - ((Fintype.card V * Fintype.card V : ℕ) : ℝ) / k := by linarith
      _ = ((k : ℝ) * N.cutCapacity Sk - ((Fintype.card V * Fintype.card V : ℕ) : ℝ)) / k := by
            field_simp [hk_pos.ne']
      _ ≤ (Nk.cutCapacity Sk : ℝ) / k := div_le_div_of_nonneg_right hcap_Sk hk_pos.le
      _ = valFn gk := by rw [hval_gk, hfk_real]
      _ ≤ fMax.value := hgk_le
  by_contra hlt
  push Not at hlt
  set δ := N.cutCapacity SMin - fMax.value with hδ_def
  have hδ_pos : 0 < δ := sub_pos.mpr hlt
  let C : ℝ := ((Fintype.card V * Fintype.card V : ℕ) : ℝ)
  obtain ⟨k, hk⟩ := exists_nat_gt (C / δ)
  have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hbound := happrox (k + 1) hk1
  have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hC_lt : C / ((k + 1 : ℕ) : ℝ) < δ := by
    rw [div_lt_iff₀ hk_pos]
    have h1 : C / δ < (k + 1 : ℕ) := by
      push_cast
      linarith
    rwa [div_lt_iff₀ hδ_pos, mul_comm] at h1
  linarith

end RealNetwork

end Cslib.Algorithms.Lean.MaxFlow
