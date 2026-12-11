/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.Basic
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.BareissMMatrix
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.MarkovChain
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nested MAX-Attractors and LP-Free Permutation Evaluation

Given a permutation `π` of the `G.r` random vertices of a Simple Stochastic Game `G`, this module
builds the nested random-cut MAX-attractors `permAttr G π k`, the layer rank `permRank G π`,
induced positional strategies `permMaxStrategy G π` and `permMinStrategy G π`, the reduced active
`r × r` half-average Markov system `(permActiveMatrix G π, permActiveRhs G π)`, and the exact
Bareiss-computed valuation `evalPerm G π`.

## Main definitions and results

* `SimpleStochasticGame.maxAttrStep`, `SimpleStochasticGame.maxAttr`,
  `SimpleStochasticGame.maxAttrDist`.
* `SimpleStochasticGame.permTarget`, `SimpleStochasticGame.permAttr`,
  `SimpleStochasticGame.permRank`, `SimpleStochasticGame.lt_permRank_iff_mem_permAttr`.
* `SimpleStochasticGame.permMaxStrategy`, `SimpleStochasticGame.permMinStrategy`,
  `SimpleStochasticGame.IsAttrWitness`, `SimpleStochasticGame.permMaxStrategy_isAttrWitness`.
* `SimpleStochasticGame.permMatrix`, `SimpleStochasticGame.permRhs`,
  `SimpleStochasticGame.permReach1`, `SimpleStochasticGame.permActiveMatrix`,
  `SimpleStochasticGame.permActiveRhs`, `SimpleStochasticGame.permActiveMatrix_isHalfAvgAbsorbing`.
* `SimpleStochasticGame.permBareissState`, `SimpleStochasticGame.permRandVal`,
  `SimpleStochasticGame.evalPerm`, `SimpleStochasticGame.evalPerm_eq_chainVal_of_attrWitness`,
  `SimpleStochasticGame.evalPerm_eq_chainVal`.

## Implementation notes

* `IsAttrWitness` and the internal `MaxAttrDistSpec` are `Prop`-valued structures with named
  fields (`isMax`, `max_step`, `min_step`), eliminating nested positional projections.
* `permActiveMatrix_isHalfAvgAbsorbing` returns `IsHalfAvgSystem`, giving named access to
  `absorbing`, `rhs_nonneg`, and `rowSum_add_rhs_le`.
* Reachability propagation along an attractor witness is factored into
  `permReach1_subset_chainReach1_of_attrWitness` so `evalPerm_eq_chainVal_of_attrWitness` reads
  directly as a harmonic-characterization check.

## References

* H. Gimbert and F. Horn, *Solving Simple Stochastic Games with Few Random Vertices*,
  Logical Methods in Computer Science 5(2:9), 2009.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset Matrix
open scoped BigOperators Matrix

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

private theorem permMinStrategy_rank_and_dist {u : Fin G.n} (hu : G.vtype u = .min) :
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

/-! ## Reduced active `r × r` system and Bareiss valuation `evalPerm` -/

/-- Reduced `r × r` integer transition matrix `A_π` on random vertices ordered by `π`. -/
@[expose] def permMatrix (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    Matrix (Fin G.r) (Fin G.r) ℤ :=
  Matrix.of fun i j =>
    let u := G.randomVertex (π i)
    (if G.permRank π (G.avgLeft u) = j.val + 1 then 1 else 0) +
    (if G.permRank π (G.avgRight u) = j.val + 1 then 1 else 0)

/-- Reduced RHS `b_π` on random vertices ordered by `π`. -/
@[expose] def permRhs (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) (i : Fin G.r) : ℤ :=
  let u := G.randomVertex (π i)
  (if G.permRank π (G.avgLeft u) = G.r + 1 then 1 else 0) +
  (if G.permRank π (G.avgRight u) = G.r + 1 then 1 else 0)

/-- One backward reachability step in the reduced `r`-vertex chain `A_π` toward `{b_π > 0}`. -/
@[expose] def permReachStep (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (S : Finset (Fin G.r)) : Finset (Fin G.r) :=
  Finset.univ.filter fun i =>
    decide (i ∈ S) || decide (0 < G.permRhs π i) ||
      (List.finRange G.r).any fun j => decide (0 < G.permMatrix π i j ∧ j ∈ S)

/-- Random indices (in `π`-order) that can reach `sink1` in the reduced chain `A_π`. -/
@[expose] def permReach1 (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    Finset (Fin G.r) :=
  (G.permReachStep π)^[G.r] (Finset.univ.filter fun i => 0 < G.permRhs π i)

/-- Active reduced transition matrix `A_π` zeroed outside `permReach1 G π` (always
`IsHalfAvgAbsorbing` on `Fin G.r`). -/
@[expose] def permActiveMatrix (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    Matrix (Fin G.r) (Fin G.r) ℤ :=
  Matrix.of fun i j =>
    if i ∈ G.permReach1 π ∧ j ∈ G.permReach1 π then G.permMatrix π i j else 0

/-- Active reduced RHS `b_π` zeroed outside `permReach1 G π`. -/
@[expose] def permActiveRhs (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (i : Fin G.r) : ℤ :=
  if i ∈ G.permReach1 π then G.permRhs π i else 0

/-- Bareiss–Jordan state on the active reduced system `[2I - A_π | b_π]` for permutation `π`. -/
@[expose] def permBareissState (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    Cslib.LinearAlgebra.BareissState :=
  Cslib.LinearAlgebra.bareissElimCols
    (halfAvgSystemTable (G.permActiveMatrix π) (G.permActiveRhs π)) G.r

/-- Exact rational valuation of the `i`-th random vertex under permutation `π` computed by
no-pivot M-matrix Bareiss elimination. -/
@[expose] def permRandVal (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (i : Fin G.r) : ℚ :=
  let st := G.permBareissState π
  (st.table.entry i.val G.r : ℚ) / (st.pivotDet : ℚ)

/-- LP-free valuation `evalPerm G π : Fin G.n → ℚ` induced by permutation `π` via nested
MAX-attractors and no-pivot M-matrix Bareiss elimination. -/
@[expose] def evalPerm (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (u : Fin G.n) : ℚ :=
  let rk := G.permRank π u
  if rk = 0 then 0
  else if h : rk - 1 < G.r then G.permRandVal π ⟨rk - 1, h⟩
  else 1

section PermEval

variable (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))

/-- Membership characterization of one reduced reachability step `permReachStep G π S`. -/
theorem mem_permReachStep_iff (S : Finset (Fin G.r)) (i : Fin G.r) :
    i ∈ G.permReachStep π S ↔
      i ∈ S ∨ 0 < G.permRhs π i ∨ ∃ j : Fin G.r, 0 < G.permMatrix π i j ∧ j ∈ S := by
  simp [permReachStep, or_assoc]

/-- `permReachStep G π` is inflationary (`S ⊆ permReachStep G π S`). -/
theorem permReachStep_inc (S : Finset (Fin G.r)) : S ⊆ G.permReachStep π S := by
  intro i hi
  rw [mem_permReachStep_iff]
  exact Or.inl hi

/-- `permReach1 G π` is a fixed point of `permReachStep G π`. -/
theorem permReachStep_permReach1 :
    G.permReachStep π (G.permReach1 π) = G.permReach1 π := by
  simpa [permReach1, Fintype.card_fin] using
    iterate_fixed_of_card (G.permReachStep_inc π) (Finset.univ.filter fun i => 0 < G.permRhs π i)

private theorem permMatrix_rowSum_add_rhs_le (i : Fin G.r) :
    ∑ j : Fin G.r, G.permMatrix π i j + G.permRhs π i ≤ 2 := by
  let u := G.randomVertex (π i)
  have hsum_one : ∀ w : Fin G.n,
      (∑ j : Fin G.r, if G.permRank π w = j.val + 1 then (1 : ℤ) else 0) +
      (if G.permRank π w = G.r + 1 then (1 : ℤ) else 0) ≤ 1 := by
    intro w
    by_cases htop : G.permRank π w = G.r + 1
    · have h0 : ∀ j : Fin G.r, G.permRank π w ≠ j.val + 1 := fun j => by omega
      have hsum0 : ∑ j : Fin G.r, (if G.permRank π w = j.val + 1 then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => ite_eq_right (h0 j)
      rw [hsum0, zero_add, ite_eq_left htop]
    · rw [ite_eq_right htop, add_zero]
      by_cases h0 : G.permRank π w = 0
      · have hne : ∀ j : Fin G.r, G.permRank π w ≠ j.val + 1 := fun j => by omega
        simp [hne]
      · have hlt : G.permRank π w - 1 < G.r := by
          have hle := G.permRank_le π w
          omega
        let j₀ : Fin G.r := ⟨G.permRank π w - 1, hlt⟩
        have hsum_eq : ∑ j : Fin G.r, (if G.permRank π w = j.val + 1 then (1 : ℤ) else 0) =
            ∑ j : Fin G.r, if j = j₀ then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hiff : G.permRank π w = j.val + 1 ↔ j = j₀ := by
            simp only [Fin.ext_iff, j₀]
            omega
          simp [hiff]
        rw [hsum_eq]
        simp
  have hsplit : ∑ j : Fin G.r, G.permMatrix π i j =
      (∑ j : Fin G.r, if G.permRank π (G.avgLeft u) = j.val + 1 then (1 : ℤ) else 0) +
      (∑ j : Fin G.r, if G.permRank π (G.avgRight u) = j.val + 1 then (1 : ℤ) else 0) := by
    simp only [permMatrix, Matrix.of_apply, Finset.sum_add_distrib, u]
  rw [hsplit]
  dsimp only [permRhs]
  linarith [hsum_one (G.avgLeft u), hsum_one (G.avgRight u)]

/-- The active reduced system `(permActiveMatrix G π, permActiveRhs G π)` is always an absorbing
half-average system (`IsHalfAvgSystem`). -/
theorem permActiveMatrix_isHalfAvgAbsorbing :
    IsHalfAvgSystem (G.permActiveMatrix π) (G.permActiveRhs π) := by
  have hM_nn : ∀ i j, 0 ≤ G.permMatrix π i j := fun i j => by
    unfold permMatrix
    simp only [Matrix.of_apply]
    split_ifs <;> norm_num
  have hb_nn : ∀ i, 0 ≤ G.permRhs π i := fun i => by
    dsimp only [permRhs]
    split_ifs <;> norm_num
  have hA_nn : ∀ i j, 0 ≤ G.permActiveMatrix π i j := fun i j => by
    unfold permActiveMatrix
    simp only [Matrix.of_apply]
    split_ifs
    · exact hM_nn i j
    · norm_num
  have hArhs_nn : ∀ i, 0 ≤ G.permActiveRhs π i := fun i => by
    unfold permActiveRhs
    split_ifs
    · exact hb_nn i
    · norm_num
  have hsum_act : ∀ i, ∑ j : Fin G.r, G.permActiveMatrix π i j + G.permActiveRhs π i ≤ 2 := by
    intro i
    have h1 : ∑ j : Fin G.r, G.permActiveMatrix π i j ≤ ∑ j : Fin G.r, G.permMatrix π i j := by
      refine Finset.sum_le_sum fun j _ => ?_
      unfold permActiveMatrix
      simp only [Matrix.of_apply]
      split_ifs
      · exact le_rfl
      · exact hM_nn i j
    have h2 : G.permActiveRhs π i ≤ G.permRhs π i := by
      unfold permActiveRhs
      split_ifs
      · exact le_rfl
      · exact hb_nn i
    linarith [G.permMatrix_rowSum_add_rhs_le π i]
  refine
    { absorbing :=
        { nonneg := hA_nn
          rowSum_le := fun i => by linarith [hsum_act i, hArhs_nn i]
          absorbing := ?_ }
      rhs_nonneg := hArhs_nn
      rowSum_add_rhs_le := hsum_act }
  -- Absorbing property: minimize reachability distance to `{permRhs > 0}` over `S`.
  intro S hS
  by_cases hbad : ∃ i ∈ S, i ∉ G.permReach1 π
  · obtain ⟨i, hiS, hnot⟩ := hbad
    refine ⟨i, hiS, ?_⟩
    have h0 : ∀ j, G.permActiveMatrix π i j = 0 := fun j => by simp [permActiveMatrix, hnot]
    simp [h0]
  · push Not at hbad
    classical
    let base := Finset.univ.filter fun j => 0 < G.permRhs π j
    let stepOf : Fin G.r → ℕ := fun i =>
      if h : ∃ t, i ∈ (G.permReachStep π)^[t] base then Nat.find h else G.r + 1
    obtain ⟨i, hiS, hmin⟩ := Finset.exists_min_image S stepOf hS
    have hi_ex : ∃ t, i ∈ (G.permReachStep π)^[t] base := ⟨G.r, hbad i hiS⟩
    have hfind_mem : i ∈ (G.permReachStep π)^[Nat.find hi_ex] base := Nat.find_spec hi_ex
    refine ⟨i, hiS, ?_⟩
    cases hz : Nat.find hi_ex with
    | zero =>
      rw [hz] at hfind_mem
      have hpos : 0 < G.permRhs π i := (Finset.mem_filter.mp hfind_mem).2
      have hact_pos : 0 < G.permActiveRhs π i := by simp [permActiveRhs, hbad i hiS, hpos]
      have hsub : ∑ j ∈ S, G.permActiveMatrix π i j ≤ ∑ j : Fin G.r, G.permActiveMatrix π i j :=
        Finset.sum_le_univ_sum_of_nonneg fun j => hA_nn i j
      linarith [hsum_act i]
    | succ t =>
      have hi_nott : i ∉ (G.permReachStep π)^[t] base := Nat.find_min hi_ex (by omega)
      have hi_step : i ∈ G.permReachStep π ((G.permReachStep π)^[t] base) := by
        simpa [hz, Function.iterate_succ_apply'] using hfind_mem
      rw [mem_permReachStep_iff] at hi_step
      rcases hi_step.resolve_left hi_nott with hpos | ⟨j₀, hMpos, hj₀_t⟩
      · have hact_pos : 0 < G.permActiveRhs π i := by simp [permActiveRhs, hbad i hiS, hpos]
        have hsub : ∑ j ∈ S, G.permActiveMatrix π i j ≤ ∑ j : Fin G.r, G.permActiveMatrix π i j :=
          Finset.sum_le_univ_sum_of_nonneg fun j => hA_nn i j
        linarith [hsum_act i]
      · have hj₀_notS : j₀ ∉ S := by
          intro hj₀S
          have hj_ex : ∃ k, j₀ ∈ (G.permReachStep π)^[k] base := ⟨t, hj₀_t⟩
          have hle := hmin j₀ hj₀S
          have hfi : stepOf i = Nat.find hi_ex := dite_eq_left hi_ex
          have hfj : stepOf j₀ = Nat.find hj_ex := dite_eq_left hj_ex
          have hlt := Nat.find_min' hj_ex hj₀_t
          omega
        have hj₀_R : j₀ ∈ G.permReach1 π := by
          have ht_le : t ≤ G.r := by
            have hle := Nat.find_min' hi_ex (hbad i hiS)
            omega
          exact iterate_le_subset (G.permReachStep_inc π) base ht_le hj₀_t
        have hA_j₀ : 0 < G.permActiveMatrix π i j₀ := by
          simp [permActiveMatrix, hbad i hiS, hj₀_R, hMpos]
        have hsum_ins : ∑ j ∈ insert j₀ S, G.permActiveMatrix π i j ≤ 2 :=
          (Finset.sum_le_univ_sum_of_nonneg fun j => hA_nn i j).trans
            (by linarith [hsum_act i, hArhs_nn i])
        rw [Finset.sum_insert hj₀_notS] at hsum_ins
        linarith

/-- Evaluating `evalPerm G π` at the `i`-th random vertex in `π`-order returns
`permRandVal G π i`. -/
theorem evalPerm_randomVertex (i : Fin G.r) :
    G.evalPerm π (G.randomVertex (π i)) = G.permRandVal π i := by
  unfold evalPerm
  rw [G.permRank_randomVertex π i]
  simp [i.isLt]

/-- Every coordinate of `evalPerm G π` lies in `[0, 1]`. -/
theorem evalPerm_mem_Icc (u : Fin G.n) :
    0 ≤ G.evalPerm π u ∧ G.evalPerm π u ≤ 1 := by
  have hsys := G.permActiveMatrix_isHalfAvgAbsorbing π
  have hspec := mmatrix_bareiss_nopivot_bound hsys.absorbing hsys.rhs_nonneg hsys.rowSum_add_rhs_le
  have hsol := hspec.sol_mem_Icc
  dsimp only [evalPerm]
  split_ifs with h0 hlt
  · norm_num
  · exact hsol ⟨G.permRank π u - 1, hlt⟩
  · norm_num

private theorem permRandVal_eq_zero_of_notMem {i : Fin G.r} (hi : i ∉ G.permReach1 π) :
    G.permRandVal π i = 0 := by
  have hsys := G.permActiveMatrix_isHalfAvgAbsorbing π
  have hspec := mmatrix_bareiss_nopivot_bound hsys.absorbing hsys.rhs_nonneg hsys.rowSum_add_rhs_le
  have hmul := hspec.mulVec_sol
  have hrow := congrFun hmul i
  have hA0 : ∀ j, G.permActiveMatrix π i j = 0 := fun j => by simp [permActiveMatrix, hi]
  have hb_0 : G.permActiveRhs π i = 0 := by simp [permActiveRhs, hi]
  rw [halfAvgMMatrixQ_mulVec_apply] at hrow
  simp only [hA0, hb_0, Int.cast_zero, zero_mul, Finset.sum_const_zero, sub_zero] at hrow
  change 2 * G.permRandVal π i = 0 at hrow
  linarith

/-- Decomposition of the reduced matrix-vector product plus RHS at row `i` into left and right
successor rank indicators. -/
theorem sum_permMatrix_add_rhs_eq (i : Fin G.r) (f : Fin G.r → ℚ) :
    ∑ j : Fin G.r, (G.permMatrix π i j : ℚ) * f j + (G.permRhs π i : ℚ) =
      ((∑ j : Fin G.r,
          (if G.permRank π (G.avgLeft (G.randomVertex (π i))) = j.val + 1 then (1 : ℚ) else 0) *
            f j) +
        if G.permRank π (G.avgLeft (G.randomVertex (π i))) = G.r + 1 then (1 : ℚ) else 0) +
      ((∑ j : Fin G.r,
          (if G.permRank π (G.avgRight (G.randomVertex (π i))) = j.val + 1 then (1 : ℚ) else 0) *
            f j) +
        if G.permRank π (G.avgRight (G.randomVertex (π i))) = G.r + 1 then (1 : ℚ) else 0) := by
  have hM : ∑ j : Fin G.r, (G.permMatrix π i j : ℚ) * f j =
      (∑ j : Fin G.r,
        (if G.permRank π (G.avgLeft (G.randomVertex (π i))) = j.val + 1 then (1 : ℚ) else 0) *
          f j) +
      (∑ j : Fin G.r,
        (if G.permRank π (G.avgRight (G.randomVertex (π i))) = j.val + 1 then (1 : ℚ) else 0) *
          f j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [permMatrix, Matrix.of_apply, Int.cast_add, add_mul]
    congr 1 <;> split_ifs <;> simp
  have hR : (G.permRhs π i : ℚ) =
      (if G.permRank π (G.avgLeft (G.randomVertex (π i))) = G.r + 1 then (1 : ℚ) else 0) +
      (if G.permRank π (G.avgRight (G.randomVertex (π i))) = G.r + 1 then (1 : ℚ) else 0) := by
    simp only [permRhs, Int.cast_add]
    congr 1 <;> split_ifs <;> simp
  rw [hM, hR]
  ring

private theorem sum_rankIndicator_evalPerm (w : Fin G.n) :
    (∑ j : Fin G.r, (if G.permRank π w = j.val + 1 then (1 : ℚ) else 0) * G.permRandVal π j) +
    (if G.permRank π w = G.r + 1 then (1 : ℚ) else 0) = G.evalPerm π w := by
  unfold evalPerm
  by_cases h0 : G.permRank π w = 0
  · simp [h0]
  · by_cases hlt : G.permRank π w - 1 < G.r
    · have hnt : G.permRank π w ≠ G.r + 1 := by omega
      let j₀ : Fin G.r := ⟨G.permRank π w - 1, hlt⟩
      have hsum_eq : ∑ j : Fin G.r,
          (if G.permRank π w = j.val + 1 then (1 : ℚ) else 0) * G.permRandVal π j =
          ∑ j : Fin G.r, if j = j₀ then G.permRandVal π j else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : G.permRank π w = j.val + 1 ↔ j = j₀ := by
          simp only [Fin.ext_iff, j₀]
          omega
        by_cases hj : j = j₀
        · rw [ite_eq_left (hiff.mpr hj), ite_eq_left hj, one_mul]
        · rw [ite_eq_right (fun h => hj (hiff.mp h)), ite_eq_right hj, zero_mul]
      rw [hsum_eq, ite_eq_right hnt, add_zero, ite_eq_right h0, dite_eq_left hlt]
      simp [j₀]
    · have htop : G.permRank π w = G.r + 1 := by
        have hle := G.permRank_le π w
        omega
      have hne : ∀ j : Fin G.r, G.permRank π w ≠ j.val + 1 := fun j => by omega
      have hsum0 : ∑ j : Fin G.r,
          (if G.permRank π w = j.val + 1 then (1 : ℚ) else 0) * G.permRandVal π j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (hne j), zero_mul]
      rw [hsum0, zero_add, ite_eq_left htop, ite_eq_right h0, dite_eq_right hlt]

private theorem permRandVal_eq_avg (i : Fin G.r) :
    G.permRandVal π i =
      (G.evalPerm π (G.avgLeft (G.randomVertex (π i))) +
        G.evalPerm π (G.avgRight (G.randomVertex (π i)))) / 2 := by
  let u := G.randomVertex (π i)
  by_cases hi : i ∈ G.permReach1 π
  · have hsys := G.permActiveMatrix_isHalfAvgAbsorbing π
    have hspec :=
      mmatrix_bareiss_nopivot_bound hsys.absorbing hsys.rhs_nonneg hsys.rowSum_add_rhs_le
    have hmul := hspec.mulVec_sol
    have hrow := congrFun hmul i
    change (halfAvgMMatrixQ (G.permActiveMatrix π) *ᵥ G.permRandVal π) i =
      (G.permActiveRhs π i : ℚ) at hrow
    rw [halfAvgMMatrixQ_mulVec_apply] at hrow
    have hsum_act : ∑ j : Fin G.r, (G.permActiveMatrix π i j : ℚ) * G.permRandVal π j =
        ∑ j : Fin G.r, (G.permMatrix π i j : ℚ) * G.permRandVal π j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold permActiveMatrix
      simp only [Matrix.of_apply, hi, true_and]
      by_cases hj : j ∈ G.permReach1 π
      · rw [ite_eq_left hj]
      · rw [ite_eq_right hj, G.permRandVal_eq_zero_of_notMem π hj]
        simp
    rw [hsum_act] at hrow
    have hrhs_eq : (G.permActiveRhs π i : ℚ) = (G.permRhs π i : ℚ) := by
      simp [permActiveRhs, hi]
    rw [hrhs_eq] at hrow
    have hexpand : ∑ j : Fin G.r, (G.permMatrix π i j : ℚ) * G.permRandVal π j +
        (G.permRhs π i : ℚ) = G.evalPerm π (G.avgLeft u) + G.evalPerm π (G.avgRight u) := by
      rw [← G.sum_rankIndicator_evalPerm π (G.avgLeft u),
        ← G.sum_rankIndicator_evalPerm π (G.avgRight u)]
      exact G.sum_permMatrix_add_rhs_eq π i (G.permRandVal π)
    linarith
  · -- Outside `permReach1 π`: both successors have zero `evalPerm`.
    rw [G.permRandVal_eq_zero_of_notMem π hi]
    have hfix := G.permReachStep_permReach1 π
    have hnot : i ∉ G.permReachStep π (G.permReach1 π) := by rwa [hfix]
    rw [mem_permReachStep_iff, not_or, not_or] at hnot
    obtain ⟨_, hnot_rhs, hnot_step⟩ := hnot
    have hrhs0 : G.permRhs π i = 0 := by
      have hnn : 0 ≤ G.permRhs π i := by
        dsimp only [permRhs]
        split_ifs <;> norm_num
      omega
    have hzero_w : ∀ w : Fin G.n,
        (w = G.avgLeft u ∨ w = G.avgRight u) → G.evalPerm π w = 0 := by
      intro w hw
      dsimp only [evalPerm]
      by_cases h0 : G.permRank π w = 0
      · rw [ite_eq_left h0]
      · rw [ite_eq_right h0]
        by_cases hlt : G.permRank π w - 1 < G.r
        · rw [dite_eq_left hlt]
          let j : Fin G.r := ⟨G.permRank π w - 1, hlt⟩
          have hj_not : j ∉ G.permReach1 π := by
            intro hjR
            apply hnot_step
            refine ⟨j, ?_, hjR⟩
            unfold permMatrix
            simp only [Matrix.of_apply]
            have hjeq : G.permRank π w = j.val + 1 := by
              simp only [j]
              omega
            rcases hw with rfl | rfl
            · rw [ite_eq_left hjeq]
              split_ifs <;> norm_num
            · rw [ite_eq_left hjeq]
              split_ifs <;> norm_num
          exact G.permRandVal_eq_zero_of_notMem π hj_not
        · exfalso
          have htop : G.permRank π w = G.r + 1 := by
            have hle := G.permRank_le π w
            omega
          have hpos : 0 < G.permRhs π i := by
            dsimp only [permRhs]
            rcases hw with rfl | rfl
            · rw [ite_eq_left htop]
              split_ifs <;> norm_num
            · rw [ite_eq_left htop]
              split_ifs <;> norm_num
          omega
    rw [hzero_w _ (Or.inl rfl), hzero_w _ (Or.inr rfl)]
    norm_num

end PermEval

/-! ## Attractor witnesses and exact Markov-chain identity -/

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

private theorem evalPerm_eq_zero_of_notMem_chainReach1 {G : SimpleStochasticGame}
    {π : Equiv.Perm (Fin G.r)} {σ : Fin G.n → Fin G.n} {ord : Fin G.n → ℕ}
    (hw : G.IsAttrWitness π σ ord) {u : Fin G.n}
    (hu : u ∉ G.chainReach1 σ (G.permMinStrategy π)) :
    G.evalPerm π u = 0 := by
  let ρ := G.permMinStrategy π
  -- Phase 1: within any positive rank layer, `ord`-descent propagates `chainReach1` from the
  -- layer's random vertex (or `sink1`).
  have hrank_reach : ∀ {rk : ℕ}, 0 < rk →
      (∀ v, G.vtype v = .avg → G.permRank π v = rk → v ∈ G.chainReach1 σ ρ) →
      ∀ w, G.permRank π w = rk → w ∈ G.chainReach1 σ ρ := by
    intro rk hrk_pos havg w hrk
    suffices ∀ d, ∀ w, ord w = d → G.permRank π w = rk → w ∈ G.chainReach1 σ ρ from
      this (ord w) w rfl hrk
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro w hd hrkw
      cases ht : G.vtype w with
      | sink0 =>
        have hrk0 := G.permRank_sink0 π ht
        omega
      | sink1 => exact G.sink1_mem_chainReach1 σ ρ ht
      | avg => exact havg w ht hrkw
      | max =>
        obtain ⟨hrk', hlt⟩ := hw.max_step w ht (by omega)
        have hσR := ih (ord (σ w)) (by omega) (σ w) rfl (by omega)
        rw [← G.chainReachStep_chainReach1, mem_chainReachStep_iff]
        exact Or.inr (by simp [ht, hσR])
      | min =>
        have hρrk := (G.permMinStrategy_rank_and_dist π ht).1
        have hρrk' : G.permRank π (ρ w) = G.permRank π w := hρrk
        have hlt := hw.min_step w ht (by omega) (ρ w) (G.permMinStrategy_isMin π w ht) hρrk'
        have hρR := ih (ord (ρ w)) (by omega) (ρ w) rfl (by omega)
        rw [← G.chainReachStep_chainReach1, mem_chainReachStep_iff]
        exact Or.inr (by simp [ht, hρR])
  have htop_reach : ∀ w, G.permRank π w = G.r + 1 → w ∈ G.chainReach1 σ ρ :=
    hrank_reach (Nat.succ_pos _) fun v htv hrkv => by
      obtain ⟨j, hj⟩ := G.exists_randomVertex_eq htv
      have hrkj := G.permRank_randomVertex π (π.symm j)
      simp only [Equiv.apply_symm_apply, hj] at hrkj
      omega
  have hlayer_reach : ∀ (k : Fin G.r) (w : Fin G.n), G.permRank π w = k.val + 1 →
      G.randomVertex (π k) ∈ G.chainReach1 σ ρ → w ∈ G.chainReach1 σ ρ := fun k w hrkw hR =>
    hrank_reach (Nat.succ_pos _) (fun v htv hrkv => by
      obtain ⟨j, hj⟩ := G.exists_randomVertex_eq htv
      have hjeq : π.symm j = k := by
        have hrkj := G.permRank_randomVertex π (π.symm j)
        simp only [Equiv.apply_symm_apply, hj] at hrkj
        exact Fin.ext (by omega)
      have hv_eq : v = G.randomVertex (π k) := by rw [← hjeq, Equiv.apply_symm_apply, hj]
      rwa [hv_eq]) w hrkw
  -- Phase 2: lift reduced reachability `permReach1` into `chainReach1 σ ρ`.
  have havg_step : ∀ (i : Fin G.r),
      (G.avgLeft (G.randomVertex (π i)) ∈ G.chainReach1 σ ρ ∨
        G.avgRight (G.randomVertex (π i)) ∈ G.chainReach1 σ ρ) →
      G.randomVertex (π i) ∈ G.chainReach1 σ ρ := fun i hlr => by
    rw [← G.chainReachStep_chainReach1, mem_chainReachStep_iff]
    right
    simp only [G.vtype_randomVertex]
    exact hlr
  have hrhs_reach : ∀ (i : Fin G.r), 0 < G.permRhs π i →
      G.randomVertex (π i) ∈ G.chainReach1 σ ρ := fun i hpos => by
    have hlr : G.permRank π (G.avgLeft (G.randomVertex (π i))) = G.r + 1 ∨
        G.permRank π (G.avgRight (G.randomVertex (π i))) = G.r + 1 := by
      by_contra hnot
      push Not at hnot
      have hr0 : G.permRhs π i = 0 := by simp [permRhs, hnot.1, hnot.2]
      omega
    exact havg_step i (hlr.imp (htop_reach _) (htop_reach _))
  have hrand_reach : ∀ t, ∀ i : Fin G.r,
      i ∈ (G.permReachStep π)^[t] (Finset.univ.filter fun j => 0 < G.permRhs π j) →
      G.randomVertex (π i) ∈ G.chainReach1 σ ρ := by
    intro t
    induction t with
    | zero =>
      intro i hi
      exact hrhs_reach i (Finset.mem_filter.mp hi).2
    | succ t ih =>
      intro i hi
      rw [Function.iterate_succ_apply', mem_permReachStep_iff] at hi
      rcases hi with h | hpos | ⟨j, hMpos, hj⟩
      · exact ih i h
      · exact hrhs_reach i hpos
      · have hj_R := ih j hj
        have hlr : G.permRank π (G.avgLeft (G.randomVertex (π i))) = j.val + 1 ∨
            G.permRank π (G.avgRight (G.randomVertex (π i))) = j.val + 1 := by
          by_contra hnot
          push Not at hnot
          have hM0 : G.permMatrix π i j = 0 := by simp [permMatrix, hnot.1, hnot.2]
          omega
        exact havg_step i (hlr.imp (fun h => hlayer_reach j _ h hj_R)
          (fun h => hlayer_reach j _ h hj_R))
  -- Phase 3: conclude `evalPerm G π u = 0` by case analysis on `permRank G π u`.
  dsimp only [evalPerm]
  by_cases h0 : G.permRank π u = 0
  · rw [ite_eq_left h0]
  · rw [ite_eq_right h0]
    by_cases hlt : G.permRank π u - 1 < G.r
    · rw [dite_eq_left hlt]
      let k : Fin G.r := ⟨G.permRank π u - 1, hlt⟩
      have hk_rk : G.permRank π u = k.val + 1 := by
        dsimp only [k]
        omega
      have hk_not : k ∉ G.permReach1 π := fun hkR =>
        hu (hlayer_reach k u hk_rk (hrand_reach G.r k hkR))
      exact G.permRandVal_eq_zero_of_notMem π hk_not
    · exfalso
      have hle := G.permRank_le π u
      exact hu (htop_reach u (by omega))

/-- **Strategy-parametric identity `evalPerm G π = chainVal G σ (permMinStrategy G π)`**:
for any attractor witness `(σ, ord)` of `π`, the LP-free permutation valuation equals the exact
Markov-chain valuation of `(σ, permMinStrategy G π)`. -/
theorem evalPerm_eq_chainVal_of_attrWitness {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    {σ : Fin G.n → Fin G.n} {ord : Fin G.n → ℕ} (hw : G.IsAttrWitness π σ ord) :
    G.evalPerm π = G.chainVal σ (G.permMinStrategy π) := by
  refine G.chainVal_eq_of_harmonic
    (fun _ hu => G.evalPerm_eq_zero_of_notMem_chainReach1 hw hu) fun u _ => ?_
  cases ht : G.vtype u with
  | sink0 => simp [evalStep, ht, evalPerm, G.permRank_sink0 π ht]
  | sink1 => simp [evalStep, ht, evalPerm, G.permRank_sink1 π ht]
  | max =>
    simp only [evalStep, ht]
    by_cases h0 : G.permRank π u = 0
    · have hle := G.permRank_adj_le_of_max π ht (hw.isMax u ht)
      have hσ0 : G.permRank π (σ u) = 0 := by omega
      simp [evalPerm, h0, hσ0]
    · have hσrk := (hw.max_step u ht (Nat.pos_of_ne_zero h0)).1
      simp [evalPerm, hσrk]
  | min =>
    simp only [evalStep, ht]
    have hρrk := (G.permMinStrategy_rank_and_dist π ht).1
    simp [evalPerm, hρrk]
  | avg =>
    obtain ⟨j, hj⟩ := G.exists_randomVertex_eq ht
    have hu_eq : u = G.randomVertex (π (π.symm j)) := by simp [hj]
    rw [hu_eq, G.evalPerm_randomVertex π (π.symm j), G.permRandVal_eq_avg π (π.symm j)]
    simp only [evalStep, G.vtype_randomVertex]

/-- **Exact identity `evalPerm G π = chainVal G (permMaxStrategy G π) (permMinStrategy G π)`**:
the LP-free permutation valuation equals the exact Markov-chain valuation of its induced
attractor strategy pair. -/
theorem evalPerm_eq_chainVal (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    G.evalPerm π = G.chainVal (G.permMaxStrategy π) (G.permMinStrategy π) :=
  G.evalPerm_eq_chainVal_of_attrWitness (G.permMaxStrategy_isAttrWitness π)

end SimpleStochasticGame

end Cslib.Algorithms.WordRAM.StochasticGame
