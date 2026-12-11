/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Nested MAX-Attractors and Attractor Witnesses

Given a permutation `π` of the `G.r` random vertices of a Simple Stochastic Game `G`, this module
builds the nested random-cut MAX-attractors `permAttr G π k`, the layer rank `permRank G π`,
induced positional strategies `permMaxStrategy G π` and `permMinStrategy G π`, and attractor
witnesses `IsAttrWitness G π σ ord`.

## Main definitions and results

* `SimpleStochasticGame.maxAttrStep`, `SimpleStochasticGame.maxAttr`,
  `SimpleStochasticGame.maxAttrDist`.
* `SimpleStochasticGame.permTarget`, `SimpleStochasticGame.permAttr`,
  `SimpleStochasticGame.permRank`, `SimpleStochasticGame.lt_permRank_iff_mem_permAttr`.
* `SimpleStochasticGame.permMaxStrategy`, `SimpleStochasticGame.permMinStrategy`,
  `SimpleStochasticGame.IsAttrWitness`, `SimpleStochasticGame.permMaxStrategy_isAttrWitness`.

## Implementation notes

* `IsAttrWitness` and the internal `MaxAttrDistSpec` are `Prop`-valued structures with named
  fields (`isMax`, `max_step`, `min_step`), eliminating nested positional projections.
* This module depends only on `Theory.Basic` and `Mathlib.GroupTheory.Perm.Basic`, keeping
  `Theory.BareissMMatrix`, `BareissElimination`, and `Multiword` out of the import cone of
  nested-attractor BFS (`LPFreeOrder.Phase2Attractor`).

## References

* H. Gimbert and F. Horn, *Solving Simple Stochastic Games with Few Random Vertices*,
  Logical Methods in Computer Science 5(2:9), 2009.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset
open scoped BigOperators

namespace SimpleStochasticGame

/-! ## Random-cut MAX-attractors and attractor distance -/

/-- One step of the MAX-attractor operator in the random-cut graph (random and sink vertices are
cut and never added by the step). -/
@[expose] def maxAttrStep (G : SimpleStochasticGame) (S : Finset (Fin G.n)) : Finset (Fin G.n) :=
  Finset.univ.filter fun u =>
    decide (u ∈ S) ||
    match G.vtype u with
    | .sink0 | .sink1 | .avg => false
    | .max => (G.adj u).any fun w => decide (w ∈ S)
    | .min => (G.adj u).all fun w => decide (w ∈ S)

/-- Membership characterization of one MAX-attractor step `maxAttrStep G S`. -/
theorem mem_maxAttrStep_iff (G : SimpleStochasticGame) (S : Finset (Fin G.n)) (u : Fin G.n) :
    u ∈ G.maxAttrStep S ↔
      u ∈ S ∨
      match G.vtype u with
      | .sink0 | .sink1 | .avg => False
      | .max => ∃ w ∈ G.adj u, w ∈ S
      | .min => ∀ w ∈ G.adj u, w ∈ S := by
  simp only [maxAttrStep, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
    decide_eq_true_eq]
  cases G.vtype u <;> simp

/-- Least fixed point of `maxAttrStep` starting from target set `T` (the MAX-attractor in the
random-cut graph). -/
@[expose] def maxAttr (G : SimpleStochasticGame) (T : Finset (Fin G.n)) : Finset (Fin G.n) :=
  (G.maxAttrStep)^[G.n] T

private theorem maxAttrStep_inc (G : SimpleStochasticGame) (S : Finset (Fin G.n)) :
    S ⊆ G.maxAttrStep S := by
  intro u hu
  rw [mem_maxAttrStep_iff]
  exact Or.inl hu

private theorem maxAttrStep_mono (G : SimpleStochasticGame) : Monotone G.maxAttrStep := by
  intro S T hST u hu
  rw [mem_maxAttrStep_iff] at hu ⊢
  rcases hu with h | h
  · exact Or.inl (hST h)
  · right
    cases ht : G.vtype u with
    | sink0 | sink1 | avg => simp only [ht] at h
    | max =>
      simp only [ht] at h
      obtain ⟨w, hw, hwS⟩ := h
      exact ⟨w, hw, hST hwS⟩
    | min =>
      simp only [ht] at h
      exact fun w hw => hST (h w hw)

/-- `maxAttr G T` is a fixed point of `maxAttrStep`. -/
theorem maxAttr_fixed (G : SimpleStochasticGame) (T : Finset (Fin G.n)) :
    G.maxAttrStep (G.maxAttr T) = G.maxAttr T := by
  simpa [maxAttr, Fintype.card_fin] using iterate_fixed_of_card G.maxAttrStep_inc T

/-- Every target set `T` is contained in its MAX-attractor `maxAttr G T`. -/
theorem subset_maxAttr (G : SimpleStochasticGame) (T : Finset (Fin G.n)) : T ⊆ G.maxAttr T :=
  iterate_mono_subset G.maxAttrStep_inc T G.n

private theorem maxAttr_mono (G : SimpleStochasticGame) {T₁ T₂ : Finset (Fin G.n)} (h : T₁ ⊆ T₂) :
    G.maxAttr T₁ ⊆ G.maxAttr T₂ := by
  unfold maxAttr
  have haux : ∀ k, (G.maxAttrStep)^[k] T₁ ⊆ (G.maxAttrStep)^[k] T₂ := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact G.maxAttrStep_mono ih
  exact haux G.n

private theorem maxAttr_mem_cut_iff (G : SimpleStochasticGame) (T : Finset (Fin G.n))
    {u : Fin G.n} (hcut : G.vtype u = .sink0 ∨ G.vtype u = .sink1 ∨ G.vtype u = .avg) :
    u ∈ G.maxAttr T ↔ u ∈ T := by
  constructor
  · intro hu
    have haux : ∀ k, u ∈ (G.maxAttrStep)^[k] T → u ∈ T := by
      intro k
      induction k with
      | zero => exact id
      | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply', mem_maxAttrStep_iff] at hk
        rcases hk with h | h
        · exact ih h
        · rcases hcut with ht | ht | ht <;> simp [ht] at h
    exact haux G.n hu
  · exact fun hu => G.subset_maxAttr T hu

/-- Computable attractor distance: smallest `t ≤ G.n` such that `u ∈ maxAttrStep^[t] T` (or
`G.n + 1` if `u ∉ maxAttr T`). -/
@[expose] def maxAttrDist (G : SimpleStochasticGame) (T : Finset (Fin G.n)) (u : Fin G.n) : ℕ :=
  ((List.range (G.n + 1)).find? fun t => decide (u ∈ (G.maxAttrStep)^[t] T)).getD (G.n + 1)

private structure MaxAttrDistSpec (G : SimpleStochasticGame) (T : Finset (Fin G.n))
    (u : Fin G.n) : Prop where
  le_n : G.maxAttrDist T u ≤ G.n
  mem_dist : u ∈ (G.maxAttrStep)^[G.maxAttrDist T u] T
  notMem_lt : ∀ t < G.maxAttrDist T u, u ∉ (G.maxAttrStep)^[t] T

private theorem maxAttrDist_spec (G : SimpleStochasticGame) (T : Finset (Fin G.n)) {u : Fin G.n}
    (hu : u ∈ G.maxAttr T) : G.MaxAttrDistSpec T u := by
  have hex : ∃ t ∈ List.range (G.n + 1), decide (u ∈ (G.maxAttrStep)^[t] T) = true :=
    ⟨G.n, List.mem_range.mpr (Nat.lt_succ_self G.n), decide_eq_true hu⟩
  obtain ⟨t, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hdist : G.maxAttrDist T u = t := by
    unfold maxAttrDist
    rw [hfind, Option.getD_some]
  have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
  have hsat : u ∈ (G.maxAttrStep)^[t] T := of_decide_eq_true (by simpa using List.find?_some hfind)
  refine ⟨hdist ▸ Nat.lt_succ_iff.mp hmem, hdist ▸ hsat, fun s hs => ?_⟩
  rw [hdist] at hs
  obtain ⟨_, pre, suf, hrange, hpre⟩ := List.find?_eq_some_iff_append.mp hfind
  have hs_mem : s ∈ pre := by
    have hs_in : s ∈ pre ++ t :: suf := hrange ▸ List.mem_range.mpr (by omega)
    rcases List.mem_append.mp hs_in with hp | hts
    · exact hp
    · exfalso
      have hpw : (pre ++ t :: suf).Pairwise (· < ·) := hrange ▸ List.pairwise_lt_range
      rcases List.mem_cons.mp hts with rfl | hsuf
      · omega
      · obtain ⟨_, hpw2, _⟩ := List.pairwise_append.mp hpw
        have hlt := (List.pairwise_cons.mp hpw2).1 s hsuf
        omega
  have hf := hpre s hs_mem
  simpa using hf

private theorem maxAttrDist_le_of_mem (G : SimpleStochasticGame) (T : Finset (Fin G.n))
    {u : Fin G.n} {t : ℕ} (ht : t ≤ G.n) (hu : u ∈ (G.maxAttrStep)^[t] T) :
    G.maxAttrDist T u ≤ t := by
  have huA : u ∈ G.maxAttr T := iterate_le_subset G.maxAttrStep_inc T ht hu
  by_contra hlt
  push Not at hlt
  exact (G.maxAttrDist_spec T huA).notMem_lt t hlt hu

/-! ## Nested permutation targets, ranks, and induced strategies -/

/-- Nested target set `T_k = {sink1} ∪ {a_j | k ≤ j}` for permutation `π` of `Fin G.r`. -/
@[expose] def permTarget (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) (k : ℕ) :
    Finset (Fin G.n) :=
  Finset.univ.filter fun u =>
    decide (G.vtype u = .sink1) ||
      (List.finRange G.r).any fun j => decide (k ≤ j.val ∧ G.randomVertex (π j) = u)

/-- The `k`-th nested MAX-attractor `A_k = maxAttr (T_k)` (`0 ≤ k ≤ G.r`). -/
@[expose] def permAttr (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) (k : ℕ) :
    Finset (Fin G.n) :=
  G.maxAttr (G.permTarget π k)

/-- Nested attractor rank of `u` under `π`:
`0` outside `A_0`, `k + 1` in `A_k \ A_{k+1}` (`0 ≤ k < G.r`), and `G.r + 1` in `A_r`. -/
@[expose] def permRank (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) (u : Fin G.n) : ℕ :=
  ((List.range (G.r + 1)).filter fun k => decide (u ∈ G.permAttr π k)).length

/-- Induced MAX strategy `σ_π`: at every `max` vertex with `permRank u = k + 1`, step to a
neighbor of strictly smaller attractor distance in `A_k`. -/
@[expose] def permMaxStrategy (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (u : Fin G.n) : Fin G.n :=
  match G.permRank π u with
  | 0 => (G.adj u).head (G.adj_ne_nil u)
  | k + 1 =>
    ((G.adj u).find? fun w =>
      decide (G.maxAttrDist (G.permTarget π k) w < G.maxAttrDist (G.permTarget π k) u)).getD
      ((G.adj u).head (G.adj_ne_nil u))

/-- Induced MIN strategy `ρ_π`: at every `min` vertex with `permRank u = k ≤ G.r`, step to a
neighbor outside `A_k` (preserving rank `k`). -/
@[expose] def permMinStrategy (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (u : Fin G.n) : Fin G.n :=
  let k := G.permRank π u
  if k ≤ G.r then
    ((G.adj u).find? fun w => decide (w ∉ G.permAttr π k)).getD ((G.adj u).head (G.adj_ne_nil u))
  else
    (G.adj u).head (G.adj_ne_nil u)

section PermRanks

variable (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))

/-- Membership characterization of the `k`-th nested target set `permTarget G π k`. -/
theorem mem_permTarget_iff (k : ℕ) (u : Fin G.n) :
    u ∈ G.permTarget π k ↔
      G.vtype u = .sink1 ∨ ∃ j : Fin G.r, k ≤ j.val ∧ G.randomVertex (π j) = u := by
  simp [permTarget]

private theorem permTarget_antitone {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    G.permTarget π k₂ ⊆ G.permTarget π k₁ := by
  intro u hu
  rw [mem_permTarget_iff] at hu ⊢
  rcases hu with h1 | ⟨j, hj, rfl⟩
  · exact Or.inl h1
  · exact Or.inr ⟨j, le_trans h hj, rfl⟩

private theorem permAttr_antitone {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    G.permAttr π k₂ ⊆ G.permAttr π k₁ :=
  G.maxAttr_mono (G.permTarget_antitone π h)

/-- Every vertex's nested attractor rank is at most `G.r + 1`. -/
theorem permRank_le (u : Fin G.n) : G.permRank π u ≤ G.r + 1 := by
  unfold permRank
  calc ((List.range (G.r + 1)).filter _).length ≤ (List.range (G.r + 1)).length :=
        List.length_filter_le _ _
    _ = G.r + 1 := List.length_range

/-- For `k ≤ G.r`, `k < permRank G π u` holds iff `u` belongs to the `k`-th nested attractor. -/
theorem lt_permRank_iff_mem_permAttr (u : Fin G.n) {k : ℕ} (hk : k ≤ G.r) :
    k < G.permRank π u ↔ u ∈ G.permAttr π k := by
  -- The filtered prefix of `List.range n` for a downward-closed predicate has length `> k`
  -- iff `P k`.
  have haux : ∀ n : ℕ, ∀ (P : ℕ → Bool), (∀ a b, a ≤ b → P b = true → P a = true) →
      ∀ k < n, k < ((List.range n).filter P).length ↔ P k = true := by
    intro n P hP
    induction n with
    | zero =>
      intro k hk
      omega
    | succ n ih =>
      intro k hk
      rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil]
      cases hPn : P n with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
        by_cases hkn : k < n
        · exact ih k hkn
        · have heq : k = n := by omega
          subst heq
          simp only [hPn, Bool.false_eq_true, iff_false]
          have hle : ((List.range k).filter P).length ≤ k :=
            (List.length_filter_le _ _).trans (by simp)
          omega
      | true =>
        have hall : ∀ j < n, P j = true := fun j hj => hP j n (Nat.le_of_lt hj) hPn
        have hfull : (List.range n).filter P = List.range n :=
          List.filter_eq_self.mpr fun j hj => hall j (List.mem_range.mp hj)
        rw [hfull, List.length_range]
        simp only [↓reduceIte, List.length_singleton]
        by_cases hkn : k < n
        · simp [hk, hall k hkn]
        · have heq : k = n := by omega
          subst heq
          simp [hPn]
  simpa [permRank] using haux (G.r + 1) (fun j => decide (u ∈ G.permAttr π j))
    (fun a b hab hb => decide_eq_true (G.permAttr_antitone π hab (decide_eq_true_eq.mp hb)))
    k (Nat.lt_succ_of_le hk)

/-- Every `sink0` vertex has nested attractor rank `0`. -/
theorem permRank_sink0 {u : Fin G.n} (hu : G.vtype u = .sink0) : G.permRank π u = 0 := by
  by_contra hne
  have hpos : 0 < G.permRank π u := Nat.pos_of_ne_zero hne
  have hmem := (G.lt_permRank_iff_mem_permAttr π u (Nat.zero_le G.r)).mp hpos
  rw [permAttr, G.maxAttr_mem_cut_iff _ (Or.inl hu), mem_permTarget_iff] at hmem
  rcases hmem with h1 | ⟨j, _, hj⟩
  · rw [hu] at h1
    cases h1
  · have havg := G.vtype_randomVertex (π j)
    rw [hj, hu] at havg
    cases havg

/-- Every `sink1` vertex has nested attractor rank `G.r + 1`. -/
theorem permRank_sink1 {u : Fin G.n} (hu : G.vtype u = .sink1) :
    G.permRank π u = G.r + 1 := by
  have hle := G.permRank_le π u
  have hgt : G.r < G.permRank π u :=
    (G.lt_permRank_iff_mem_permAttr π u le_rfl).mpr
      (G.subset_maxAttr _ ((G.mem_permTarget_iff π G.r u).mpr (Or.inl hu)))
  omega

/-- The `i`-th random vertex in `π`-order has nested attractor rank `i.val + 1`. -/
theorem permRank_randomVertex (i : Fin G.r) :
    G.permRank π (G.randomVertex (π i)) = i.val + 1 := by
  have hgt : i.val < G.permRank π (G.randomVertex (π i)) :=
    (G.lt_permRank_iff_mem_permAttr π _ (Nat.le_of_lt i.isLt)).mpr
      (G.subset_maxAttr _ ((G.mem_permTarget_iff π i.val _).mpr (Or.inr ⟨i, le_rfl, rfl⟩)))
  have hnot : ¬(i.val + 1 < G.permRank π (G.randomVertex (π i))) := by
    intro hlt
    have hmem := (G.lt_permRank_iff_mem_permAttr π _ (Nat.succ_le_of_lt i.isLt)).mp hlt
    rw [permAttr, G.maxAttr_mem_cut_iff _ (Or.inr (Or.inr (G.vtype_randomVertex (π i)))),
      mem_permTarget_iff] at hmem
    rcases hmem with h1 | ⟨j, hj, heq⟩
    · have havg := G.vtype_randomVertex (π i)
      rw [h1] at havg
      cases havg
    · have hij : j = i := π.injective (G.randomVertex_injective heq)
      subst hij
      omega
  omega

/-- `permMaxStrategy G π` is a valid positional MAX strategy. -/
theorem permMaxStrategy_isMax : G.IsMaxStrategy (G.permMaxStrategy π) := by
  intro u _
  dsimp only [permMaxStrategy]
  cases G.permRank π u with
  | zero => exact List.head_mem (G.adj_ne_nil u)
  | succ k =>
    dsimp only
    cases hf : (G.adj u).find?
        (fun w => decide
          (G.maxAttrDist (G.permTarget π k) w < G.maxAttrDist (G.permTarget π k) u)) with
    | none => exact List.head_mem (G.adj_ne_nil u)
    | some w => exact List.mem_of_find?_eq_some hf

/-- `permMinStrategy G π` is a valid positional MIN strategy. -/
theorem permMinStrategy_isMin : G.IsMinStrategy (G.permMinStrategy π) := by
  intro u _
  dsimp only [permMinStrategy]
  split_ifs
  · cases hf : (G.adj u).find? (fun w => decide (w ∉ G.permAttr π (G.permRank π u))) with
    | none => exact List.head_mem (G.adj_ne_nil u)
    | some w => exact List.mem_of_find?_eq_some hf
  · exact List.head_mem (G.adj_ne_nil u)

/-- Every neighbor of a `max` vertex has nested attractor rank at most the vertex's own rank. -/
theorem permRank_adj_le_of_max {u w : Fin G.n} (hu : G.vtype u = .max) (hw : w ∈ G.adj u) :
    G.permRank π w ≤ G.permRank π u := by
  by_contra hlt
  push Not at hlt
  have hle : G.permRank π u ≤ G.r := by
    have hrk := G.permRank_le π w
    omega
  have hw_in : w ∈ G.permAttr π (G.permRank π u) :=
    (G.lt_permRank_iff_mem_permAttr π w hle).mp hlt
  have hu_in : u ∈ G.permAttr π (G.permRank π u) := by
    rw [permAttr, ← G.maxAttr_fixed, mem_maxAttrStep_iff]
    right
    simp only [hu]
    exact ⟨w, hw, hw_in⟩
  have hgt := (G.lt_permRank_iff_mem_permAttr π u hle).mpr hu_in
  omega

private theorem permAttr_step_pred {u : Fin G.n} {k : ℕ} (hrk : G.permRank π u = k + 1)
    (hnot1 : G.vtype u ≠ .sink1) (hnotAvg : G.vtype u ≠ .avg) :
    k ≤ G.r ∧ G.maxAttrDist (G.permTarget π k) u ≤ G.n ∧
      0 < G.maxAttrDist (G.permTarget π k) u ∧
      match G.vtype u with
      | .sink0 | .sink1 | .avg => False
      | .max =>
        ∃ w ∈ G.adj u,
          w ∈ (G.maxAttrStep)^[G.maxAttrDist (G.permTarget π k) u - 1] (G.permTarget π k)
      | .min =>
        ∀ w ∈ G.adj u,
          w ∈ (G.maxAttrStep)^[G.maxAttrDist (G.permTarget π k) u - 1] (G.permTarget π k) := by
  have hk : k ≤ G.r := by
    have hle := G.permRank_le π u
    omega
  have hu_in : u ∈ G.permAttr π k := (G.lt_permRank_iff_mem_permAttr π u hk).mp (by omega)
  have hspec := G.maxAttrDist_spec (G.permTarget π k) hu_in
  have hu_notT : u ∉ G.permTarget π k := by
    rw [mem_permTarget_iff]
    rintro (h1 | ⟨j, _, hj⟩)
    · exact hnot1 h1
    · exact hnotAvg (hj ▸ G.vtype_randomVertex (π j))
  have hd_pos : 0 < G.maxAttrDist (G.permTarget π k) u := by
    cases hz : G.maxAttrDist (G.permTarget π k) u with
    | zero =>
      have hmem := hspec.mem_dist
      rw [hz] at hmem
      exact absurd hmem hu_notT
    | succ _ => exact Nat.succ_pos _
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  have hu_nott : u ∉ (G.maxAttrStep)^[t] (G.permTarget π k) := hspec.notMem_lt t (by omega)
  have hu_step : u ∈ G.maxAttrStep ((G.maxAttrStep)^[t] (G.permTarget π k)) := by
    simpa [ht, Function.iterate_succ_apply'] using hspec.mem_dist
  rw [mem_maxAttrStep_iff] at hu_step
  have hstep' := hu_step.resolve_left hu_nott
  have ht_eq : G.maxAttrDist (G.permTarget π k) u - 1 = t := by omega
  refine ⟨hk, hspec.le_n, hd_pos, ?_⟩
  simpa only [ht_eq] using hstep'

/-- Every neighbor of a `min` vertex has nested attractor rank at least the vertex's own rank. -/
theorem permRank_le_adj_of_min {u w : Fin G.n} (hu : G.vtype u = .min) (hw : w ∈ G.adj u) :
    G.permRank π u ≤ G.permRank π w := by
  cases hru : G.permRank π u with
  | zero => exact Nat.zero_le _
  | succ k =>
    obtain ⟨hk, hd_le, _, hstep⟩ := G.permAttr_step_pred π hru (by simp [hu]) (by simp [hu])
    simp only [hu] at hstep
    have hw_in : w ∈ G.permAttr π k :=
      iterate_le_subset G.maxAttrStep_inc _ (by omega) (hstep w hw)
    have hgt := (G.lt_permRank_iff_mem_permAttr π w hk).mpr hw_in
    omega

private theorem permMaxStrategy_dist_lt {u : Fin G.n} (hu : G.vtype u = .max)
    {k : ℕ} (hrk : G.permRank π u = k + 1) :
    G.maxAttrDist (G.permTarget π k) (G.permMaxStrategy π u) <
      G.maxAttrDist (G.permTarget π k) u ∧
    G.permRank π (G.permMaxStrategy π u) = k + 1 := by
  obtain ⟨hk, hd_le, hd_pos, hstep⟩ := G.permAttr_step_pred π hrk (by simp [hu]) (by simp [hu])
  simp only [hu] at hstep
  obtain ⟨w₀, hw₀_adj, hw₀_t⟩ := hstep
  have hw₀_dist : G.maxAttrDist (G.permTarget π k) w₀ < G.maxAttrDist (G.permTarget π k) u := by
    have hle := G.maxAttrDist_le_of_mem (G.permTarget π k) (by omega) hw₀_t
    omega
  have hex : ∃ w ∈ G.adj u,
      decide (G.maxAttrDist (G.permTarget π k) w < G.maxAttrDist (G.permTarget π k) u) = true :=
    ⟨w₀, hw₀_adj, decide_eq_true hw₀_dist⟩
  obtain ⟨w, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hσ_eq : G.permMaxStrategy π u = w := by simp [permMaxStrategy, hrk, hfind]
  have hw_adj : w ∈ G.adj u := List.mem_of_find?_eq_some hfind
  have hw_dist : G.maxAttrDist (G.permTarget π k) w < G.maxAttrDist (G.permTarget π k) u :=
    of_decide_eq_true (by simpa using List.find?_some hfind)
  have hw_in : w ∈ G.permAttr π k := by
    by_contra hnot
    have hdist_eq : G.maxAttrDist (G.permTarget π k) w = G.n + 1 := by
      unfold maxAttrDist
      have hnone : (List.range (G.n + 1)).find?
          (fun s => decide (w ∈ (G.maxAttrStep)^[s] (G.permTarget π k))) = none := by
        rw [List.find?_eq_none]
        intro s hs
        simp only [decide_eq_true_eq]
        intro hws
        exact hnot (iterate_le_subset G.maxAttrStep_inc _
          (Nat.lt_succ_iff.mp (List.mem_range.mp hs)) hws)
      simp [hnone]
    omega
  have hle_rk := G.permRank_adj_le_of_max π hu hw_adj
  have hge_rk := (G.lt_permRank_iff_mem_permAttr π w hk).mpr hw_in
  rw [hσ_eq]
  exact ⟨hw_dist, by omega⟩

private theorem permMin_adj_dist_lt {u : Fin G.n} (hu : G.vtype u = .min)
    {k : ℕ} (hrk : G.permRank π u = k + 1) {w : Fin G.n} (hw : w ∈ G.adj u) :
    G.maxAttrDist (G.permTarget π k) w < G.maxAttrDist (G.permTarget π k) u := by
  obtain ⟨_, hd_le, hd_pos, hstep⟩ := G.permAttr_step_pred π hrk (by simp [hu]) (by simp [hu])
  simp only [hu] at hstep
  have hle := G.maxAttrDist_le_of_mem (G.permTarget π k) (by omega) (hstep w hw)
  omega

/-- At every MIN vertex `u`, `permMinStrategy G π` preserves `permRank` and strictly decreases
layer-local attractor distance whenever `permRank G π u = k + 1`. -/
theorem permMinStrategy_rank_and_dist {u : Fin G.n} (hu : G.vtype u = .min) :
    G.permRank π (G.permMinStrategy π u) = G.permRank π u ∧
    ∀ k, G.permRank π u = k + 1 →
      G.maxAttrDist (G.permTarget π k) (G.permMinStrategy π u) <
        G.maxAttrDist (G.permTarget π k) u := by
  have hrk_eq : G.permRank π (G.permMinStrategy π u) = G.permRank π u := by
    by_cases hle : G.permRank π u ≤ G.r
    · have hu_not : u ∉ G.permAttr π (G.permRank π u) := by
        intro hmem
        have hgt := (G.lt_permRank_iff_mem_permAttr π u hle).mpr hmem
        omega
      have hex : ∃ w ∈ G.adj u, decide (w ∉ G.permAttr π (G.permRank π u)) = true := by
        by_contra hnone
        push Not at hnone
        have hall : ∀ w ∈ G.adj u, w ∈ G.permAttr π (G.permRank π u) := fun w hw => by
          have hw' := hnone w hw
          simpa using hw'
        apply hu_not
        rw [permAttr, ← G.maxAttr_fixed, mem_maxAttrStep_iff]
        right
        simp only [hu]
        exact hall
      obtain ⟨w, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
      have hρ_eq : G.permMinStrategy π u = w := by
        dsimp only [permMinStrategy]
        rw [ite_eq_left hle, hfind]
        rfl
      have hw_adj : w ∈ G.adj u := List.mem_of_find?_eq_some hfind
      have hw_not : w ∉ G.permAttr π (G.permRank π u) :=
        of_decide_eq_true (by simpa using List.find?_some hfind)
      have hge := G.permRank_le_adj_of_min π hu hw_adj
      have hlt_not : ¬(G.permRank π u < G.permRank π w) := fun hlt =>
        hw_not ((G.lt_permRank_iff_mem_permAttr π w hle).mp hlt)
      rw [hρ_eq]
      omega
    · have htop : G.permRank π u = G.r + 1 := by
        have hle_u := G.permRank_le π u
        omega
      have hge := G.permRank_le_adj_of_min π hu (G.permMinStrategy_isMin π u hu)
      have hle' := G.permRank_le π (G.permMinStrategy π u)
      omega
  exact ⟨hrk_eq, fun k hrk => G.permMin_adj_dist_lt π hu hrk (G.permMinStrategy_isMin π u hu)⟩

end PermRanks

/-! ## Attractor witnesses -/

/-- A witness ordering `ord : Fin G.n → ℕ` and MAX strategy `σ` produced by monotonic nested
attractor BFS for permutation `π`. -/
structure IsAttrWitness (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (σ : Fin G.n → Fin G.n) (ord : Fin G.n → ℕ) : Prop where
  /-- `σ` is a valid positional MAX strategy. -/
  isMax : G.IsMaxStrategy σ
  /-- At positive-rank `max` vertices, `σ` preserves rank and strictly decreases `ord`. -/
  max_step : ∀ u, G.vtype u = .max → 0 < G.permRank π u →
    G.permRank π (σ u) = G.permRank π u ∧ ord (σ u) < ord u
  /-- At positive-rank `min` vertices, every same-rank neighbor strictly decreases `ord`. -/
  min_step : ∀ u, G.vtype u = .min → 0 < G.permRank π u →
    ∀ w ∈ G.adj u, G.permRank π w = G.permRank π u → ord w < ord u

/-- The induced MAX strategy `permMaxStrategy G π` and layer-local attractor distance satisfy
`IsAttrWitness G π`. -/
theorem permMaxStrategy_isAttrWitness (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    G.IsAttrWitness π (G.permMaxStrategy π)
      (fun u => G.maxAttrDist (G.permTarget π (G.permRank π u - 1)) u) where
  isMax := G.permMaxStrategy_isMax π
  max_step u hu hpos := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    obtain ⟨hdist, hrk'⟩ := G.permMaxStrategy_dist_lt π hu hk
    refine ⟨by omega, ?_⟩
    simpa only [hk, hrk', Nat.succ_sub_one, Nat.add_sub_cancel] using hdist
  min_step u hu hpos w hw hrkw := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hdist := G.permMin_adj_dist_lt π hu hk hw
    simpa only [hk, hrkw, Nat.succ_sub_one, Nat.add_sub_cancel] using hdist

end SimpleStochasticGame

end Cslib.Algorithms.WordRAM.StochasticGame
