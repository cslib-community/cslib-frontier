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
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.Determinacy
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.PermAttractor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Soundness and Completeness of Trap-Augmented LP-Free Permutation Evaluation

This module proves soundness and completeness of the LP-free permutation-order method for arbitrary
(possibly non-stopping) Simple Stochastic Games by augmenting monotonicity
(`SimpleStochasticGame.IsMonotonePerm`) with the combinatorial trap-exclusion predicate
(`SimpleStochasticGame.NoMinZeroTrap`), and derives Gimbert–Horn's plain monotonicity equivalence
on stopping SSGs (`SimpleStochasticGame.lpFree_exact_iff_stopping`).

## Main definitions and results

* `SimpleStochasticGame.IsMonotonePerm`, `SimpleStochasticGame.NoMinZeroTrapFor`,
  `SimpleStochasticGame.NoMinZeroTrap`.
* `SimpleStochasticGame.lpFree_sound_of_attrWitness`,
  `SimpleStochasticGame.lpFree_trapAugmented_sound`.
* `SimpleStochasticGame.lpFree_trapAugmented_complete`,
  `SimpleStochasticGame.lpFree_trapAugmented_sound_and_complete`.
* `SimpleStochasticGame.noMinZeroTrap_of_stopping`,
  `SimpleStochasticGame.lpFree_exact_iff_stopping`.
* `SimpleStochasticGame.exists_perm_complete_for_attrWitness`: strategy-parametric completeness
  simultaneously across every attractor witness `(σ, ord)`.

## Implementation notes

* Completeness is decomposed along its natural mathematical steps: level-set reachability under
  an optimal strategy pair (`levelReach_all_of_pos`), nested MAX-attractor upper and lower
  containment (`maxAttr_val_ge`, `permAttr_contains_above_level`), layer constancy captured by the
  `Prop`-valued structure `LayerValConstant` (`gameValue_layerValConstant`), strict rank escape
  (`avg_escape_of_lex_perm`), and reduced-system uniqueness (`evalPerm_eq_of_layerValConstant`).
* Inline `show` rewrites and positional conjunction projection chains are eliminated via
  `LayerValConstant` and `IsAttrWitness` named projections.

## References

* A. Condon, *The Complexity of Stochastic Games*, Information and Computation 96(2),
  pp. 203–224, 1992.
* H. Gimbert and F. Horn, *Solving Simple Stochastic Games with Few Random Vertices*,
  Logical Methods in Computer Science 5(2:9), 2009.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset Matrix
open scoped BigOperators Matrix

namespace SimpleStochasticGame

/-! ## Monotonicity, trap exclusion, and soundness -/

/-- Monotonicity of `evalPerm G π` along the permutation order `π`. -/
@[expose] def IsMonotonePerm (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) : Prop :=
  ∀ i j : Fin G.r, i ≤ j →
    G.evalPerm π (G.randomVertex (π i)) ≤ G.evalPerm π (G.randomVertex (π j))

/-- Trap-exclusion predicate for an arbitrary attractor MAX strategy `σ`. -/
@[expose] def NoMinZeroTrapFor (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (σ : Fin G.n → Fin G.n) : Prop :=
  ∀ S : Finset (Fin G.n), S.Nonempty →
    (∀ u ∈ S, G.vtype u ≠ .sink1 ∧ 0 < G.evalPerm π u) →
    ¬(∀ u ∈ S, match G.vtype u with
      | .sink0 | .sink1 => False
      | .max => σ u ∈ S
      | .min => ∃ w ∈ G.adj u, w ∈ S
      | .avg => G.avgLeft u ∈ S ∧ G.avgRight u ∈ S)

/-- Combinatorial trap-exclusion condition for general (non-stopping) SSGs: under fixed MAX
strategy `permMaxStrategy G π`, there is no nonempty subset `S ⊆ {u ≠ sink1 | evalPerm G π u > 0}`
closed under `permMaxStrategy G π`, all `avg` edges, and at least one `min` edge per `min`
vertex in `S`. -/
@[expose] def NoMinZeroTrap (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) : Prop :=
  G.NoMinZeroTrapFor π (G.permMaxStrategy π)

private theorem evalPerm_mono_of_rank {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    (hmono : G.IsMonotonePerm π) {u w : Fin G.n} (h : G.permRank π u ≤ G.permRank π w) :
    G.evalPerm π u ≤ G.evalPerm π w := by
  have hbnd_u := G.evalPerm_mem_Icc π u
  have hbnd_w := G.evalPerm_mem_Icc π w
  unfold evalPerm
  by_cases hu0 : G.permRank π u = 0
  · rw [ite_eq_left hu0]
    exact hbnd_w.1
  · rw [ite_eq_right hu0]
    have hw0 : G.permRank π w ≠ 0 := by omega
    rw [ite_eq_right hw0]
    by_cases hwlt : G.permRank π w - 1 < G.r
    · have hult : G.permRank π u - 1 < G.r := by omega
      rw [dite_eq_left hult, dite_eq_left hwlt]
      have hle_fin : (⟨G.permRank π u - 1, hult⟩ : Fin G.r) ≤ ⟨G.permRank π w - 1, hwlt⟩ := by
        refine Fin.le_iff_val_le_val.mpr ?_
        dsimp only
        omega
      have hmo := hmono ⟨G.permRank π u - 1, hult⟩ ⟨G.permRank π w - 1, hwlt⟩ hle_fin
      simpa [G.evalPerm_randomVertex] using hmo
    · rw [dite_eq_right hwlt]
      by_cases hult : G.permRank π u - 1 < G.r
      · rw [dite_eq_left hult]
        simpa [evalPerm, hu0, hult] using hbnd_u.2
      · rw [dite_eq_right hult]

/-- **Strategy-parametric soundness of trap-augmented LP-free characterization**: for any
attractor witness `(σ, ord)` of a monotone permutation `π`, `NoMinZeroTrapFor G π σ` guarantees
that `evalPerm G π` is the exact game value. -/
theorem lpFree_sound_of_attrWitness {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    {σ : Fin G.n → Fin G.n} {ord : Fin G.n → ℕ} (hw : G.IsAttrWitness π σ ord)
    (hmono : G.IsMonotonePerm π) (hnotrap : G.NoMinZeroTrapFor π σ) :
    G.IsGameValue (G.evalPerm π) := by
  let ρ := G.permMinStrategy π
  let v := G.evalPerm π
  have hveq : v = G.chainVal σ ρ := G.evalPerm_eq_chainVal_of_attrWitness hw
  refine ⟨σ, ρ,
    { isMax := hw.isMax, isMin := G.permMinStrategy_isMin π, le_min := ?_, max_le := ?_ }⟩
  · -- Lower bound: `∀ ρ', v ≤ chainVal σ ρ'` (uses `hmono` and `hnotrap`).
    intro ρ' hρ'
    by_contra hnot
    let z := G.chainVal σ ρ'
    obtain ⟨M, hMpos, hSne, hleM⟩ := exists_argmax_diff_pos hnot
    let S : Finset (Fin G.n) := Finset.univ.filter fun u => v u - z u = M
    refine hnotrap S hSne ?_ ?_
    · intro u huS
      have hdiff : v u - z u = M := (Finset.mem_filter.mp huS).2
      have hz0 : 0 ≤ z u := (G.chainVal_mem_Icc σ ρ' u).1
      refine ⟨fun ht1 => ?_, by linarith⟩
      have hv1 : v u = 1 := by
        rw [hveq]
        exact G.chainVal_sink1 σ ρ ht1
      have hz1 : z u = 1 := G.chainVal_sink1 σ ρ' ht1
      linarith
    · intro u huS
      have hdiff : v u - z u = M := (Finset.mem_filter.mp huS).2
      have hvu := G.chainVal_evalStep σ ρ u
      have hzu := G.chainVal_evalStep σ ρ' u
      rw [← hveq] at hvu
      cases ht : G.vtype u with
      | sink0 =>
        have hv0 : v u = 0 := by simp [v, evalPerm, G.permRank_sink0 π ht]
        have hz0 : 0 ≤ z u := (G.chainVal_mem_Icc σ ρ' u).1
        linarith
      | sink1 =>
        have hv1 : v u = 1 := by
          rw [hveq]
          exact G.chainVal_sink1 σ ρ ht
        have hz1 : z u = 1 := G.chainVal_sink1 σ ρ' ht
        linarith
      | max =>
        simp only [evalStep, ht] at hvu hzu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
      | min =>
        simp only [evalStep, ht] at hzu
        have hmem := hρ' u ht
        have hle_v : v u ≤ v (ρ' u) :=
          evalPerm_mono_of_rank hmono (G.permRank_le_adj_of_min π ht hmem)
        have hle' := hleM (ρ' u)
        exact ⟨ρ' u, hmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
      | avg =>
        simp only [evalStep, ht] at hvu hzu
        have hl := hleM (G.avgLeft u)
        have hr := hleM (G.avgRight u)
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
  · -- Upper bound: `∀ σ', chainVal σ' ρ ≤ v` (uses only `hmono`).
    intro σ' hσ'
    refine G.chainVal_le_of_argmax_step_le (fun u => (G.evalPerm_mem_Icc π u).1)
      (fun u ht1 => by
        change v u = 1
        rw [hveq]
        exact G.chainVal_sink1 σ ρ ht1)
      fun _ _ _ u _ => ?_
    have hvu := G.chainVal_evalStep σ ρ u
    rw [← hveq] at hvu
    cases ht : G.vtype u with
    | sink0 | sink1 | min | avg =>
      simp only [evalStep, ht] at hvu ⊢
      exact hvu.ge
    | max =>
      simp only [evalStep, ht]
      exact evalPerm_mono_of_rank hmono (G.permRank_adj_le_of_max π ht (hσ' u ht))

/-- **Soundness of trap-augmented LP-free characterization** (general non-stopping SSGs). -/
theorem lpFree_trapAugmented_sound {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    (hmono : G.IsMonotonePerm π) (hnotrap : G.NoMinZeroTrap π) :
    G.IsGameValue (G.evalPerm π) :=
  G.lpFree_sound_of_attrWitness (G.permMaxStrategy_isAttrWitness π) hmono hnotrap

/-! ## Level-set reachability and completeness -/

section CompletenessHelpers

private theorem exists_monotone_perm {r : ℕ} {α : Type*} [LinearOrder α] (f : Fin r → α) :
    ∃ π : Equiv.Perm (Fin r), Monotone (f ∘ π) := by
  induction r with
  | zero => exact ⟨Equiv.refl _, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    let sw : Equiv.Perm (Fin (k + 1)) := Equiv.swap (Fin.last k) m
    let g : Fin k → α := fun i => f (sw i.castSucc)
    obtain ⟨π₀, hπ₀⟩ := ih g
    let π₁ : Equiv.Perm (Fin (k + 1)) :=
      { toFun := Fin.lastCases (Fin.last k) (fun i => (π₀ i).castSucc)
        invFun := Fin.lastCases (Fin.last k) (fun i => (π₀.symm i).castSucc)
        left_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i
        right_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i }
    refine ⟨π₁.trans sw, fun a b => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b <;>
      intro hab
    · exact le_rfl
    · exfalso
      have hkj : k ≤ j.val := hab
      omega
    · simp only [Function.comp_apply, Equiv.trans_apply, π₁, Equiv.coe_fn_mk, Fin.lastCases_last,
        sw, Equiv.swap_apply_left]
      exact hm _ (Finset.mem_univ _)
    · simp only [Function.comp_apply, Equiv.trans_apply, π₁, Equiv.coe_fn_mk,
        Fin.lastCases_castSucc]
      exact hπ₀ (Fin.le_iff_val_le_val.mpr (by simpa using hab))

private theorem noMinZeroTrapFor_of_avgEscape {G : SimpleStochasticGame}
    {π : Equiv.Perm (Fin G.r)} {σ : Fin G.n → Fin G.n} {ord : Fin G.n → ℕ}
    (hw : G.IsAttrWitness π σ ord)
    (havg_esc : ∀ i : Fin G.r, 0 < G.evalPerm π (G.randomVertex (π i)) →
      i.val + 1 < G.permRank π (G.avgLeft (G.randomVertex (π i))) ∨
      i.val + 1 < G.permRank π (G.avgRight (G.randomVertex (π i)))) :
    G.NoMinZeroTrapFor π σ := by
  intro S hSne hSpos hSclosed
  obtain ⟨u₁, hu₁S, hmax_rk⟩ := Finset.exists_max_image S (G.permRank π) hSne
  set rk := G.permRank π u₁
  have hrk_pos : 0 < rk := by
    by_contra h0
    have hrk0 : G.permRank π u₁ = 0 := by omega
    have hv0 : G.evalPerm π u₁ = 0 := by simp [evalPerm, hrk0]
    linarith [(hSpos u₁ hu₁S).2]
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hrk_pos.ne'
  let S_top := S.filter fun u => G.permRank π u = k + 1
  have hStop_ne : S_top.Nonempty := ⟨u₁, Finset.mem_filter.mpr ⟨hu₁S, hk_eq⟩⟩
  obtain ⟨u, hu_top, hmin_ord⟩ := Finset.exists_min_image S_top ord hStop_ne
  have huS : u ∈ S := (Finset.mem_filter.mp hu_top).1
  have hu_rk : G.permRank π u = k + 1 := (Finset.mem_filter.mp hu_top).2
  have hcl := hSclosed u huS
  cases htu : G.vtype u with
  | sink0 => simp only [htu] at hcl
  | sink1 => exact (hSpos u huS).1 htu
  | max =>
    simp only [htu] at hcl
    obtain ⟨hrk', hlt⟩ := hw.max_step u htu (by omega)
    have hmin_le := hmin_ord (σ u) (Finset.mem_filter.mpr ⟨hcl, by omega⟩)
    omega
  | min =>
    simp only [htu] at hcl
    obtain ⟨w, hw_adj, hwS⟩ := hcl
    have hw_ge := G.permRank_le_adj_of_min π htu hw_adj
    have hw_le : G.permRank π w ≤ k + 1 := by
      have hmax_w := hmax_rk w hwS
      omega
    have hw_rk : G.permRank π w = k + 1 := by omega
    have hlt := hw.min_step u htu (by omega) w hw_adj (by omega)
    have hmin_le := hmin_ord w (Finset.mem_filter.mpr ⟨hwS, hw_rk⟩)
    omega
  | avg =>
    simp only [htu] at hcl
    obtain ⟨j, hj⟩ := G.exists_randomVertex_eq htu
    let i := π.symm j
    have hu_eq : G.randomVertex (π i) = u := by simp [i, hj]
    have hik : i.val = k := by
      have hrki := G.permRank_randomVertex π i
      rw [hu_eq] at hrki
      omega
    have hpos_i : 0 < G.evalPerm π (G.randomVertex (π i)) := by
      rw [hu_eq]
      exact (hSpos u huS).2
    have hesc := havg_esc i hpos_i
    rw [hu_eq, hik] at hesc
    rcases hesc with hl | hr
    · have hmax_l := hmax_rk (G.avgLeft u) hcl.1
      omega
    · have hmax_r := hmax_rk (G.avgRight u) hcl.2
      omega

private noncomputable def levelAbove (G : SimpleStochasticGame) (v : Fin G.n → ℚ) (c : ℚ) :
    Finset (Fin G.n) :=
  by
    classical
    exact Finset.univ.filter fun u => c < v u ∨ G.vtype u = .sink1

private noncomputable def levelReachStep (G : SimpleStochasticGame) (v : Fin G.n → ℚ)
    (σ : Fin G.n → Fin G.n) (c : ℚ) (S : Finset (Fin G.n)) : Finset (Fin G.n) :=
  by
    classical
    exact Finset.univ.filter fun u =>
      u ∈ S ∨
      (v u = c ∧ match G.vtype u with
        | .sink0 => False
        | .sink1 => True
        | .max => σ u ∈ S
        | .min => ∀ w ∈ G.adj u, w ∈ S
        | .avg => G.avgLeft u ∈ S ∨ G.avgRight u ∈ S)

private noncomputable def levelDist (G : SimpleStochasticGame) (v : Fin G.n → ℚ)
    (σ : Fin G.n → Fin G.n) (u : Fin G.n) : ℕ :=
  by
    classical
    exact if h : ∃ t, u ∈ (G.levelReachStep v σ (v u))^[t] (G.levelAbove v (v u)) then
      Nat.find h
    else
      G.n + 1

private theorem levelReachStep_inc (G : SimpleStochasticGame) (v : Fin G.n → ℚ)
    (σ : Fin G.n → Fin G.n) (c : ℚ) (S : Finset (Fin G.n)) :
    S ⊆ G.levelReachStep v σ c S := by
  intro u hu
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl hu⟩

private theorem levelReachStep_fixed (G : SimpleStochasticGame) (v : Fin G.n → ℚ)
    (σ : Fin G.n → Fin G.n) (c : ℚ) :
    G.levelReachStep v σ c ((G.levelReachStep v σ c)^[G.n] (G.levelAbove v c)) =
      (G.levelReachStep v σ c)^[G.n] (G.levelAbove v c) := by
  simpa [Fintype.card_fin] using
    iterate_fixed_of_card (G.levelReachStep_inc v σ c) (G.levelAbove v c)

private theorem levelReach_all_of_pos {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    {σ ρ : Fin G.n → Fin G.n} (hsad : G.IsSaddlePair v σ ρ) {c : ℚ} (hc : 0 < c)
    {u : Fin G.n} (hvu : v u = c) :
    u ∈ (G.levelReachStep v σ c)^[G.n] (G.levelAbove v c) := by
  classical
  have hveq : v = G.chainVal σ ρ :=
    funext fun w => le_antisymm (hsad.le_min ρ hsad.isMin w) (hsad.max_le σ hsad.isMax w)
  have hbell := G.isGameValue_bellmanOp ⟨σ, ρ, hsad⟩
  set R := (G.levelReachStep v σ c)^[G.n] (G.levelAbove v c)
  let S := Finset.univ.filter fun w => v w = c ∧ w ∉ R
  by_contra hu_nR
  -- Build a MIN counter-strategy `ρ'` keeping `S` closed and avoiding `sink1`.
  have hmin_esc : ∀ w ∈ S, G.vtype w = .min → ∃ z ∈ G.adj w, z ∈ S := by
    intro w hwS htw
    obtain ⟨hvw, hw_nR⟩ := (Finset.mem_filter.mp hwS).2
    have hw_nstep : w ∉ G.levelReachStep v σ c R := by rwa [G.levelReachStep_fixed v σ c]
    have hnot_all : ¬(∀ z ∈ G.adj w, z ∈ R) := fun hall =>
      hw_nstep (Finset.mem_filter.mpr
        ⟨Finset.mem_univ w, Or.inr ⟨hvw, by simpa [htw] using hall⟩⟩)
    push Not at hnot_all
    obtain ⟨z, hz_adj, hz_nR⟩ := hnot_all
    have hz_ge : c ≤ v z := by
      have hb := congrFun hbell w
      simp only [bellmanOp, htw] at hb
      rw [← hvw, ← hb]
      exact Finset.inf'_le v (List.mem_toFinset.mpr hz_adj)
    have hz_le : v z ≤ c := by
      by_contra hgt
      push Not at hgt
      exact hz_nR (iterate_mono_subset (G.levelReachStep_inc v σ c) (G.levelAbove v c) G.n
        (Finset.mem_filter.mpr ⟨Finset.mem_univ z, Or.inl hgt⟩))
    exact ⟨z, hz_adj, Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_antisymm hz_le hz_ge, hz_nR⟩⟩
  let ρ' : Fin G.n → Fin G.n := fun w =>
    if h : w ∈ S ∧ G.vtype w = .min then Classical.choose (hmin_esc w h.1 h.2)
    else ρ w
  have hρ' : G.IsMinStrategy ρ' := fun w htw => by
    dsimp only [ρ']
    by_cases hwS : w ∈ S
    · rw [dite_eq_left ⟨hwS, htw⟩]
      exact (Classical.choose_spec (hmin_esc w hwS htw)).1
    · rw [dite_eq_right (fun h => hwS h.1)]
      exact hsad.isMin w htw
  have hns : ∀ w ∈ S, G.vtype w ≠ .sink1 := fun w hwS ht1 => by
    obtain ⟨_, hw_nR⟩ := (Finset.mem_filter.mp hwS).2
    exact hw_nR (iterate_mono_subset (G.levelReachStep_inc v σ c) (G.levelAbove v c) G.n
      (Finset.mem_filter.mpr ⟨Finset.mem_univ w, Or.inr ht1⟩))
  have hclosed : ∀ w ∈ S, match G.vtype w with
      | .sink0 | .sink1 => True
      | .max => σ w ∈ S
      | .min => ρ' w ∈ S
      | .avg => G.avgLeft w ∈ S ∧ G.avgRight w ∈ S := by
    intro w hwS
    obtain ⟨hvw, hw_nR⟩ := (Finset.mem_filter.mp hwS).2
    have hw_nstep : w ∉ G.levelReachStep v σ c R := by rwa [G.levelReachStep_fixed v σ c]
    have hev := G.chainVal_evalStep σ ρ w
    rw [← hveq] at hev
    cases htw : G.vtype w with
    | sink0 | sink1 => trivial
    | max =>
      simp only [evalStep, htw] at hev
      have hσ_nR : σ w ∉ R := fun hσR =>
        hw_nstep (Finset.mem_filter.mpr
          ⟨Finset.mem_univ w, Or.inr ⟨hvw, by simpa [htw] using hσR⟩⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, hσ_nR⟩
    | min =>
      dsimp only [ρ']
      rw [dite_eq_left ⟨hwS, htw⟩]
      exact (Classical.choose_spec (hmin_esc w hwS htw)).2
    | avg =>
      simp only [evalStep, htw] at hev
      have hl_nR : G.avgLeft w ∉ R := fun hlR =>
        hw_nstep (Finset.mem_filter.mpr
          ⟨Finset.mem_univ w, Or.inr ⟨hvw, by simpa [htw] using Or.inl hlR⟩⟩)
      have hr_nR : G.avgRight w ∉ R := fun hrR =>
        hw_nstep (Finset.mem_filter.mpr
          ⟨Finset.mem_univ w, Or.inr ⟨hvw, by simpa [htw] using Or.inr hrR⟩⟩)
      have hl_le : v (G.avgLeft w) ≤ c := by
        by_contra hgt
        push Not at hgt
        exact hl_nR (iterate_mono_subset (G.levelReachStep_inc v σ c) (G.levelAbove v c) G.n
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hgt⟩))
      have hr_le : v (G.avgRight w) ≤ c := by
        by_contra hgt
        push Not at hgt
        exact hr_nR (iterate_mono_subset (G.levelReachStep_inc v σ c) (G.levelAbove v c) G.n
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hgt⟩))
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, hl_nR⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, hr_nR⟩⟩
  have hnotR1 := G.chainVal_eq_zero_of_closed_avoid_sink1 hns hclosed u
    (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu, hu_nR⟩)
  have hz0 : G.chainVal σ ρ' u = 0 := G.chainVal_eq_zero_of_notMem σ ρ' hnotR1
  have hge := hsad.le_min ρ' hρ' u
  linarith

private theorem maxAttr_val_ge {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    (hbell : G.bellmanOp v = v) (T : Finset (Fin G.n)) (c : ℚ) (hc : ∀ w ∈ T, c ≤ v w) :
    ∀ u ∈ G.maxAttr T, c ≤ v u := by
  have haux : ∀ t, ∀ u ∈ (G.maxAttrStep)^[t] T, c ≤ v u := by
    intro t
    induction t with
    | zero => exact hc
    | succ t ih =>
      intro u hu
      rw [Function.iterate_succ_apply', mem_maxAttrStep_iff] at hu
      rcases hu with h | h
      · exact ih u h
      · have hb := congrFun hbell u
        cases htu : G.vtype u with
        | sink0 | sink1 | avg => simp only [htu] at h
        | max =>
          simp only [htu] at h
          obtain ⟨w, hw_adj, hw_t⟩ := h
          simp only [bellmanOp, htu] at hb
          rw [← hb]
          exact (ih w hw_t).trans (Finset.le_sup' v (List.mem_toFinset.mpr hw_adj))
        | min =>
          simp only [htu] at h
          simp only [bellmanOp, htu] at hb
          rw [← hb]
          exact Finset.le_inf' _ _ fun w hw => ih w (h w (List.mem_toFinset.mp hw))
  exact haux G.n

private theorem permAttr_contains_above_level {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    {σ ρ : Fin G.n → Fin G.n} (hsad : G.IsSaddlePair v σ ρ)
    (π : Equiv.Perm (Fin G.r)) (k : ℕ) (c : ℚ) (d : ℕ) (hc : 0 < c)
    (havg_in : ∀ i : Fin G.r, (c < v (G.randomVertex (π i)) ∨
      (v (G.randomVertex (π i)) = c ∧ G.levelDist v σ (G.randomVertex (π i)) < d)) → k ≤ i.val) :
    ∀ u : Fin G.n, (c < v u ∨ (v u = c ∧ G.levelDist v σ u < d)) → u ∈ G.permAttr π k := by
  classical
  -- Step 1: within a single positive value level `c'`, propagate membership along `levelReachStep`.
  have hstep_level : ∀ (c' : ℚ) (d' : ℕ), 0 < c' →
      (∀ w, c' < v w → w ∈ G.permAttr π k) →
      (∀ i : Fin G.r, v (G.randomVertex (π i)) = c' →
        G.levelDist v σ (G.randomVertex (π i)) < d' → k ≤ i.val) →
      ∀ t < d', ∀ u, u ∈ (G.levelReachStep v σ c')^[t] (G.levelAbove v c') →
        u ∈ G.permAttr π k := by
    intro c' d' hc' habove havg_lvl t
    induction t with
    | zero =>
      intro _ u hu
      rcases (Finset.mem_filter.mp hu).2 with hgt | ht1
      · exact habove u hgt
      · exact G.subset_maxAttr _ ((G.mem_permTarget_iff π k u).mpr (Or.inl ht1))
    | succ t ih =>
      intro ht_lt u hu_orig
      have hu := hu_orig
      rw [Function.iterate_succ_apply'] at hu
      rcases (Finset.mem_filter.mp hu).2 with hprev | ⟨hvu, hstep⟩
      · exact ih (by omega) u hprev
      · cases htu : G.vtype u with
        | sink0 => simp only [htu] at hstep
        | sink1 => exact G.subset_maxAttr _ ((G.mem_permTarget_iff π k u).mpr (Or.inl htu))
        | max =>
          simp only [htu] at hstep
          have hσ_in := ih (by omega) (σ u) hstep
          rw [permAttr, ← G.maxAttr_fixed, mem_maxAttrStep_iff]
          right
          simp only [htu]
          exact ⟨σ u, hsad.isMax u htu, hσ_in⟩
        | min =>
          simp only [htu] at hstep
          rw [permAttr, ← G.maxAttr_fixed, mem_maxAttrStep_iff]
          right
          simp only [htu]
          exact fun w hw => ih (by omega) w (hstep w hw)
        | avg =>
          obtain ⟨j, hj⟩ := G.exists_randomVertex_eq htu
          let i := π.symm j
          have hu_eq : G.randomVertex (π i) = u := by simp [i, hj]
          have hld_le : G.levelDist v σ u ≤ t + 1 := by
            have hex : ∃ s, u ∈ (G.levelReachStep v σ (v u))^[s] (G.levelAbove v (v u)) :=
              ⟨t + 1, hvu ▸ hu_orig⟩
            dsimp only [levelDist]
            rw [dite_eq_left hex]
            exact Nat.find_min' hex (hvu ▸ hu_orig)
          have hv_i : v (G.randomVertex (π i)) = c' := by
            rw [hu_eq]
            exact hvu
          have hld_i : G.levelDist v σ (G.randomVertex (π i)) < d' := by
            rw [hu_eq]
            omega
          have hi_ge : k ≤ i.val := havg_lvl i hv_i hld_i
          exact G.subset_maxAttr _ ((G.mem_permTarget_iff π k u).mpr (Or.inr ⟨i, hi_ge, hu_eq⟩))
  -- Step 2: strong induction on `|{w | v w > v u}|` proves membership for all `u` with `v u > c`.
  have habove_c : ∀ m, ∀ u, c < v u →
      (Finset.univ.filter fun w => v u < v w).card = m → u ∈ G.permAttr π k := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro u hcu hcard
      have hu_reach := G.levelReach_all_of_pos hsad (by linarith) (u := u) rfl
      have habove : ∀ w, v u < v w → w ∈ G.permAttr π k := by
        intro w hvw
        have hsub : (Finset.univ.filter fun x => v w < v x) ⊂
            (Finset.univ.filter fun x => v u < v x) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x,
            lt_trans hvw (Finset.mem_filter.mp hx).2⟩, fun heq => ?_⟩
          have hmem : w ∈ Finset.univ.filter fun x => v u < v x :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw⟩
          rw [← heq, Finset.mem_filter] at hmem
          exact lt_irrefl _ hmem.2
        exact ih _ (hcard ▸ Finset.card_lt_card hsub) w (lt_trans hcu hvw) rfl
      exact hstep_level (v u) (G.n + 1) (by linarith) habove
        (fun i hi _ => havg_in i (Or.inl (by linarith))) G.n (Nat.lt_succ_self G.n) u hu_reach
  -- Step 3: conclude for both `c < v u` and `(v u = c ∧ levelDist u < d)`.
  intro u hu
  rcases hu with hgt | ⟨hvu, hlt⟩
  · exact habove_c _ u hgt rfl
  · have hex : ∃ s, u ∈ (G.levelReachStep v σ c)^[s] (G.levelAbove v c) :=
      ⟨G.n, G.levelReach_all_of_pos hsad hc hvu⟩
    have hld : G.levelDist v σ u = Nat.find hex := by
      dsimp only [levelDist]
      rw [hvu, dite_eq_left hex]
    have hmem_f : u ∈ (G.levelReachStep v σ c)^[Nat.find hex] (G.levelAbove v c) :=
      Nat.find_spec hex
    exact hstep_level c d hc (fun w hw => habove_c _ w hw rfl)
      (fun i hi hli => havg_in i (Or.inr ⟨hi, hli⟩)) (Nat.find hex) (by omega) u hmem_f

/-- Constancy of a valuation `v` across all rank layers of permutation `π`. -/
private structure LayerValConstant (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (v : Fin G.n → ℚ) (u : Fin G.n) : Prop where
  rank_zero : G.permRank π u = 0 → v u = 0
  rank_top : G.permRank π u = G.r + 1 → v u = 1
  rank_mid : ∀ i : Fin G.r, G.permRank π u = i.val + 1 → v u = v (G.randomVertex (π i))

private theorem gameValue_layerValConstant {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    {σ ρ : Fin G.n → Fin G.n} (hsad : G.IsSaddlePair v σ ρ)
    {π : Equiv.Perm (Fin G.r)}
    (hπ_v : ∀ {i j : Fin G.r}, i ≤ j → v (G.randomVertex (π i)) ≤ v (G.randomVertex (π j)))
    (u : Fin G.n) :
    G.LayerValConstant π v u := by
  have hveq : v = G.chainVal σ ρ :=
    funext fun w => le_antisymm (hsad.le_min ρ hsad.isMin w) (hsad.max_le σ hsad.isMax w)
  have hbell := G.isGameValue_bellmanOp ⟨σ, ρ, hsad⟩
  have hmem := G.isGameValue_mem_Icc ⟨σ, ρ, hsad⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hnn := (hmem u).1
    by_contra hne
    have hpos : 0 < v u := lt_of_le_of_ne hnn (Ne.symm hne)
    have hu_in : u ∈ G.permAttr π 0 :=
      G.permAttr_contains_above_level hsad π 0 (v u / 2) 0 (by linarith)
        (fun _ _ => Nat.zero_le _) u (Or.inl (by linarith))
    have hgt := (G.lt_permRank_iff_mem_permAttr π u (Nat.zero_le G.r)).mpr hu_in
    omega
  · intro htop
    have hle := (hmem u).2
    have hu_in : u ∈ G.permAttr π G.r :=
      (G.lt_permRank_iff_mem_permAttr π u le_rfl).mp (by omega)
    have hge : 1 ≤ v u := maxAttr_val_ge hbell (G.permTarget π G.r) 1 (fun w hw => by
      rw [mem_permTarget_iff] at hw
      rcases hw with ht1 | ⟨j, hj, _⟩
      · rw [hveq, G.chainVal_sink1 σ ρ ht1]
      · omega) u hu_in
    linarith
  · intro i hrk
    have hu_in : u ∈ G.permAttr π i.val :=
      (G.lt_permRank_iff_mem_permAttr π u (Nat.le_of_lt i.isLt)).mp (by omega)
    have hge' : v (G.randomVertex (π i)) ≤ v u :=
      maxAttr_val_ge hbell (G.permTarget π i.val) (v (G.randomVertex (π i))) (fun w hw => by
        rw [mem_permTarget_iff] at hw
        rcases hw with ht1 | ⟨j, hj, rfl⟩
        · have hvw1 : v w = 1 := by rw [hveq, G.chainVal_sink1 σ ρ ht1]
          rw [hvw1]
          exact (hmem _).2
        · exact hπ_v (Fin.le_iff_val_le_val.mpr hj)) u hu_in
    have hle' : v u ≤ v (G.randomVertex (π i)) := by
      by_contra hgt
      push Not at hgt
      have hpos : 0 < v u := lt_of_le_of_lt (hmem _).1 hgt
      let c := (v (G.randomVertex (π i)) + v u) / 2
      have hc_pos : 0 < c := by
        dsimp only [c]
        linarith [(hmem (G.randomVertex (π i))).1]
      have hc_lt : c < v u := by
        dsimp only [c]
        linarith
      have hu_next : u ∈ G.permAttr π (i.val + 1) :=
        G.permAttr_contains_above_level hsad π (i.val + 1) c 0 hc_pos (fun j hj => by
          rcases hj with hlt | ⟨_, h0⟩
          · by_contra hle_j
            push Not at hle_j
            have hj_le : j ≤ i := Fin.le_iff_val_le_val.mpr (by omega)
            have hvk := hπ_v hj_le
            dsimp only [c] at hlt
            linarith
          · omega) u (Or.inl hc_lt)
      have hgt_rk := (G.lt_permRank_iff_mem_permAttr π u (Nat.succ_le_of_lt i.isLt)).mpr hu_next
      omega
    exact le_antisymm hle' hge'

private theorem avg_escape_of_lex_perm {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    {σ ρ : Fin G.n → Fin G.n} (hsad : G.IsSaddlePair v σ ρ)
    {π : Equiv.Perm (Fin G.r)}
    (hπ_v : ∀ {i j : Fin G.r}, i ≤ j → v (G.randomVertex (π i)) ≤ v (G.randomVertex (π j)))
    (hπ_tie : ∀ {i j : Fin G.r}, i ≤ j →
      v (G.randomVertex (π i)) = v (G.randomVertex (π j)) →
      G.levelDist v σ (G.randomVertex (π j)) ≤ G.levelDist v σ (G.randomVertex (π i)))
    (i : Fin G.r) (hpos : 0 < v (G.randomVertex (π i))) :
    i.val + 1 < G.permRank π (G.avgLeft (G.randomVertex (π i))) ∨
      i.val + 1 < G.permRank π (G.avgRight (G.randomVertex (π i))) := by
  classical
  let u := G.randomVertex (π i)
  let c := v u
  have hex : ∃ s, u ∈ (G.levelReachStep v σ c)^[s] (G.levelAbove v c) :=
    ⟨G.n, G.levelReach_all_of_pos hsad hpos rfl⟩
  have hld : G.levelDist v σ u = Nat.find hex := by
    dsimp only [levelDist]
    rw [dite_eq_left hex]
  have hmem_f : u ∈ (G.levelReachStep v σ c)^[Nat.find hex] (G.levelAbove v c) :=
    Nat.find_spec hex
  have hu_notH : u ∉ G.levelAbove v c := by
    simp only [levelAbove, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    refine ⟨lt_irrefl c, ?_⟩
    have havg := G.vtype_randomVertex (π i)
    rw [havg]
    decide
  have hf_pos : 0 < Nat.find hex := by
    cases hz : Nat.find hex with
    | zero =>
      rw [hz] at hmem_f
      exact absurd hmem_f hu_notH
    | succ _ => exact Nat.succ_pos _
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hf_pos.ne'
  have hu_nott : u ∉ (G.levelReachStep v σ c)^[t] (G.levelAbove v c) := Nat.find_min hex (by omega)
  have hu_step : u ∈ G.levelReachStep v σ c ((G.levelReachStep v σ c)^[t] (G.levelAbove v c)) := by
    simpa [ht, Function.iterate_succ_apply'] using hmem_f
  have hstep' := ((Finset.mem_filter.mp hu_step).2).resolve_left hu_nott
  have htu : G.vtype u = .avg := G.vtype_randomVertex (π i)
  simp only [htu] at hstep'
  have hwin : ∀ w : Fin G.n,
      w ∈ (G.levelReachStep v σ c)^[t] (G.levelAbove v c) → i.val + 1 < G.permRank π w := by
    intro w hwt
    have havg_cond : ∀ j : Fin G.r, (c < v (G.randomVertex (π j)) ∨
        (v (G.randomVertex (π j)) = c ∧ G.levelDist v σ (G.randomVertex (π j)) <
          G.levelDist v σ u)) →
        i.val + 1 ≤ j.val := by
      intro j hj
      by_contra hle
      push Not at hle
      have hj_le : j ≤ i := Fin.le_iff_val_le_val.mpr (by omega)
      rcases hj with hgt | ⟨heq, hlt⟩
      · have hle_v := hπ_v hj_le
        dsimp only [c, u] at hgt
        linarith
      · have heq' : v (G.randomVertex (π j)) = v (G.randomVertex (π i)) := heq
        have hle_d := hπ_tie hj_le heq'
        dsimp only [u] at hlt
        omega
    have hw_in : w ∈ G.permAttr π (i.val + 1) := by
      by_cases hvw : c < v w
      · exact G.permAttr_contains_above_level hsad π (i.val + 1) c (G.levelDist v σ u) hpos
          havg_cond w (Or.inl hvw)
      · have hw_eq : v w = c ∨ G.vtype w = .sink1 := by
          have haux : ∀ s, ∀ x ∈ (G.levelReachStep v σ c)^[s] (G.levelAbove v c),
              c < v x ∨ v x = c ∨ G.vtype x = .sink1 := by
            intro s
            induction s with
            | zero =>
              intro x hx
              rcases (Finset.mem_filter.mp hx).2 with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (Or.inr h2)
            | succ s ih =>
              intro x hx
              rw [Function.iterate_succ_apply'] at hx
              rcases (Finset.mem_filter.mp hx).2 with hprev | ⟨hvx, _⟩
              · exact ih x hprev
              · exact Or.inr (Or.inl hvx)
          rcases haux t w hwt with h1 | h2
          · exact absurd h1 hvw
          · exact h2
        rcases hw_eq with hvc | hts1
        · have hex_w : ∃ s, w ∈ (G.levelReachStep v σ (v w))^[s] (G.levelAbove v (v w)) :=
            ⟨t, hvc ▸ hwt⟩
          have hld_w : G.levelDist v σ w ≤ t := by
            dsimp only [levelDist]
            rw [dite_eq_left hex_w]
            exact Nat.find_min' hex_w (hvc ▸ hwt)
          exact G.permAttr_contains_above_level hsad π (i.val + 1) c (G.levelDist v σ u) hpos
            havg_cond w (Or.inr ⟨hvc, by omega⟩)
        · exact G.subset_maxAttr _ ((G.mem_permTarget_iff π (i.val + 1) w).mpr (Or.inl hts1))
    exact (G.lt_permRank_iff_mem_permAttr π w (Nat.succ_le_of_lt i.isLt)).mpr hw_in
  rcases hstep'.2 with hl | hr
  · exact Or.inl (hwin _ hl)
  · exact Or.inr (hwin _ hr)

private theorem mem_permReach1_of_avg_escape {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    {π : Equiv.Perm (Fin G.r)}
    (hπ_v : ∀ {i j : Fin G.r}, i ≤ j → v (G.randomVertex (π i)) ≤ v (G.randomVertex (π j)))
    (havg_escape : ∀ i : Fin G.r, 0 < v (G.randomVertex (π i)) →
      i.val + 1 < G.permRank π (G.avgLeft (G.randomVertex (π i))) ∨
      i.val + 1 < G.permRank π (G.avgRight (G.randomVertex (π i)))) :
    ∀ i : Fin G.r, 0 < v (G.randomVertex (π i)) → i ∈ G.permReach1 π := by
  suffices ∀ d, ∀ i : Fin G.r, G.r - i.val ≤ d → 0 < v (G.randomVertex (π i)) →
      i ∈ G.permReach1 π from fun i hi => this G.r i (Nat.sub_le _ _) hi
  intro d
  induction d with
  | zero =>
    intro i hi
    omega
  | succ d ih =>
    intro i hi hpos
    have hesc := havg_escape i hpos
    let u := G.randomVertex (π i)
    have hfrom : ∀ w : Fin G.n, (w = G.avgLeft u ∨ w = G.avgRight u) →
        i.val + 1 < G.permRank π w → i ∈ G.permReach1 π := by
      intro w hw hrk
      by_cases htop : G.permRank π w = G.r + 1
      · rw [← G.permReachStep_permReach1, mem_permReachStep_iff]
        refine Or.inr (Or.inl ?_)
        dsimp only [permRhs]
        rcases hw with rfl | rfl
        · rw [ite_eq_left htop]
          split_ifs <;> norm_num
        · rw [ite_eq_left htop]
          split_ifs <;> norm_num
      · have hlt : G.permRank π w - 1 < G.r := by
          have hle := G.permRank_le π w
          omega
        let j : Fin G.r := ⟨G.permRank π w - 1, hlt⟩
        have hj_gt : i.val < j.val := by
          simp only [j]
          omega
        have hj_pos : 0 < v (G.randomVertex (π j)) := by
          have hle := hπ_v (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt hj_gt))
          linarith
        have hj_R := ih j (by omega) hj_pos
        rw [← G.permReachStep_permReach1, mem_permReachStep_iff]
        refine Or.inr (Or.inr ⟨j, ?_, hj_R⟩)
        dsimp only [permMatrix]
        simp only [Matrix.of_apply]
        have hjeq : G.permRank π w = j.val + 1 := by
          simp only [j]
          omega
        rcases hw with rfl | rfl
        · rw [ite_eq_left hjeq]
          split_ifs <;> norm_num
        · rw [ite_eq_left hjeq]
          split_ifs <;> norm_num
    rcases hesc with hl | hr
    · exact hfrom _ (Or.inl rfl) hl
    · exact hfrom _ (Or.inr rfl) hr

private theorem evalPerm_eq_of_layerValConstant {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    {π : Equiv.Perm (Fin G.r)} (hbell : G.bellmanOp v = v) (hv_nn : ∀ u, 0 ≤ v u)
    (hv_layer : ∀ u, G.LayerValConstant π v u)
    (hpos_reach : ∀ i : Fin G.r, 0 < v (G.randomVertex (π i)) → i ∈ G.permReach1 π) :
    G.evalPerm π = v := by
  have hsys := G.permActiveMatrix_isHalfAvgAbsorbing π
  have hA := hsys.absorbing
  have hv_zero_out : ∀ j : Fin G.r, j ∉ G.permReach1 π → v (G.randomVertex (π j)) = 0 := by
    intro j hj
    have hnn := hv_nn (G.randomVertex (π j))
    by_contra hne
    exact hj (hpos_reach j (lt_of_le_of_ne hnn (Ne.symm hne)))
  have hvu_w : ∀ w : Fin G.n,
      (∑ j : Fin G.r, (if G.permRank π w = j.val + 1 then (1 : ℚ) else 0) *
        v (G.randomVertex (π j))) +
      (if G.permRank π w = G.r + 1 then (1 : ℚ) else 0) = v w := by
    intro w
    by_cases h0 : G.permRank π w = 0
    · have hne : ∀ j : Fin G.r, G.permRank π w ≠ j.val + 1 := fun j => by omega
      have hnt : G.permRank π w ≠ G.r + 1 := by omega
      simp [hne, hnt, (hv_layer w).rank_zero h0]
    · by_cases hlt : G.permRank π w - 1 < G.r
      · have hnt : G.permRank π w ≠ G.r + 1 := by omega
        let j₀ : Fin G.r := ⟨G.permRank π w - 1, hlt⟩
        have hsum_j : ∑ j : Fin G.r,
            (if G.permRank π w = j.val + 1 then (1 : ℚ) else 0) * v (G.randomVertex (π j)) =
            ∑ j : Fin G.r, if j = j₀ then v (G.randomVertex (π j)) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hiff : G.permRank π w = j.val + 1 ↔ j = j₀ := by
            simp only [Fin.ext_iff, j₀]
            omega
          by_cases hj : j = j₀
          · rw [ite_eq_left (hiff.mpr hj), ite_eq_left hj, one_mul]
          · rw [ite_eq_right (fun h => hj (hiff.mp h)), ite_eq_right hj, zero_mul]
        rw [hsum_j, ite_eq_right hnt, add_zero]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hmid_rk : G.permRank π w = j₀.val + 1 := by
          simp only [j₀]
          omega
        exact ((hv_layer w).rank_mid j₀ hmid_rk).symm
      · have htop : G.permRank π w = G.r + 1 := by
          have hle := G.permRank_le π w
          omega
        have hne : ∀ j : Fin G.r, G.permRank π w ≠ j.val + 1 := fun j => by omega
        have hsum0 : ∑ j : Fin G.r,
            (if G.permRank π w = j.val + 1 then (1 : ℚ) else 0) * v (G.randomVertex (π j)) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (hne j), zero_mul]
        rw [hsum0, zero_add, ite_eq_left htop, (hv_layer w).rank_top htop]
  -- Both `permRandVal π` and `v ∘ randomVertex ∘ π` solve the nonsingular active M-matrix system.
  have hmul_v : halfAvgMMatrixQ (G.permActiveMatrix π) *ᵥ (fun i => v (G.randomVertex (π i))) =
      fun i => (G.permActiveRhs π i : ℚ) := by
    funext i
    rw [halfAvgMMatrixQ_mulVec_apply]
    by_cases hi : i ∈ G.permReach1 π
    · have hsum_eq : ∑ j : Fin G.r,
          (G.permActiveMatrix π i j : ℚ) * v (G.randomVertex (π j)) =
          ∑ j : Fin G.r, (G.permMatrix π i j : ℚ) * v (G.randomVertex (π j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold permActiveMatrix
        simp only [Matrix.of_apply, hi, true_and]
        by_cases hj : j ∈ G.permReach1 π
        · rw [ite_eq_left hj]
        · rw [ite_eq_right hj, hv_zero_out j hj]
          simp
      rw [hsum_eq]
      have hrhs_eq : (G.permActiveRhs π i : ℚ) = (G.permRhs π i : ℚ) := by
        simp [permActiveRhs, hi]
      rw [hrhs_eq]
      let u := G.randomVertex (π i)
      have hbu := congrFun hbell u
      have htu_avg : G.vtype u = .avg := G.vtype_randomVertex (π i)
      simp only [bellmanOp, htu_avg] at hbu
      have hexp : ∑ j : Fin G.r, (G.permMatrix π i j : ℚ) * v (G.randomVertex (π j)) +
          (G.permRhs π i : ℚ) = v (G.avgLeft u) + v (G.avgRight u) := by
        rw [← hvu_w (G.avgLeft u), ← hvu_w (G.avgRight u)]
        exact G.sum_permMatrix_add_rhs_eq π i fun j => v (G.randomVertex (π j))
      dsimp only [u] at hbu hexp
      linarith
    · have hv0 := hv_zero_out i hi
      have hA0 : ∀ j, G.permActiveMatrix π i j = 0 := fun j => by simp [permActiveMatrix, hi]
      have hb0' : G.permActiveRhs π i = 0 := by simp [permActiveRhs, hi]
      simp [hv0, hA0, hb0']
  have hmul_b :=
    (mmatrix_bareiss_nopivot_bound hA hsys.rhs_nonneg hsys.rowSum_add_rhs_le).mulVec_sol
  have hdet := hA.det_ne_zero_rat
  have hrand_eq : G.permRandVal π = fun i => v (G.randomVertex (π i)) := by
    have h1 : G.permRandVal π = (halfAvgMMatrixQ (G.permActiveMatrix π))⁻¹ *ᵥ
        fun i => (G.permActiveRhs π i : ℚ) := by
      have hmul_b' : halfAvgMMatrixQ (G.permActiveMatrix π) *ᵥ G.permRandVal π =
          fun i => (G.permActiveRhs π i : ℚ) := hmul_b
      rw [← hmul_b', Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
    have h2 : (fun i => v (G.randomVertex (π i))) = (halfAvgMMatrixQ (G.permActiveMatrix π))⁻¹ *ᵥ
        fun i => (G.permActiveRhs π i : ℚ) := by
      rw [← hmul_v, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
    exact h1.trans h2.symm
  funext u
  dsimp only [evalPerm]
  by_cases h0 : G.permRank π u = 0
  · rw [ite_eq_left h0, (hv_layer u).rank_zero h0]
  · rw [ite_eq_right h0]
    by_cases hlt : G.permRank π u - 1 < G.r
    · rw [dite_eq_left hlt, hrand_eq]
      have hmid_rk : G.permRank π u = (⟨G.permRank π u - 1, hlt⟩ : Fin G.r).val + 1 := by
        dsimp only
        omega
      exact ((hv_layer u).rank_mid ⟨G.permRank π u - 1, hlt⟩ hmid_rk).symm
    · rw [dite_eq_right hlt]
      have hle := G.permRank_le π u
      exact ((hv_layer u).rank_top (by omega)).symm

private theorem lpFree_trapAugmented_complete_aux (G : SimpleStochasticGame) :
    ∃ π : Equiv.Perm (Fin G.r),
      G.IsMonotonePerm π ∧ G.NoMinZeroTrap π ∧ G.IsGameValue (G.evalPerm π) ∧
      ∀ i : Fin G.r, 0 < G.evalPerm π (G.randomVertex (π i)) →
        i.val + 1 < G.permRank π (G.avgLeft (G.randomVertex (π i))) ∨
        i.val + 1 < G.permRank π (G.avgRight (G.randomVertex (π i))) := by
  obtain ⟨v, σ, ρ, hsad⟩ := G.exists_gameValue
  have hbell := G.isGameValue_bellmanOp ⟨σ, ρ, hsad⟩
  have hmem := G.isGameValue_mem_Icc ⟨σ, ρ, hsad⟩
  -- Sort random vertices lexicographically by `(v, -levelDist)`.
  let key : Fin G.r → Lex (ℚ × ℤ) := fun j =>
    let u := G.randomVertex j
    toLex (v u, -(G.levelDist v σ u : ℤ))
  obtain ⟨π, hπ_mono⟩ := exists_monotone_perm key
  have hπ_v : ∀ {i j : Fin G.r}, i ≤ j →
      v (G.randomVertex (π i)) ≤ v (G.randomVertex (π j)) := by
    intro i j hij
    rcases Prod.Lex.le_iff.mp (hπ_mono hij) with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  have hπ_tie : ∀ {i j : Fin G.r}, i ≤ j →
      v (G.randomVertex (π i)) = v (G.randomVertex (π j)) →
      G.levelDist v σ (G.randomVertex (π j)) ≤ G.levelDist v σ (G.randomVertex (π i)) := by
    intro i j hij heq
    rcases Prod.Lex.le_iff.mp (hπ_mono hij) with hlt | ⟨_, h2⟩
    · exact absurd heq (ne_of_lt hlt)
    · dsimp only [key, Function.comp_apply, ofLex_toLex] at h2
      omega
  -- Combine layer constancy, strict rank escape, and active-system uniqueness.
  have hv_layer := G.gameValue_layerValConstant hsad hπ_v
  have havg_escape := G.avg_escape_of_lex_perm hsad hπ_v hπ_tie
  have hpos_reach := G.mem_permReach1_of_avg_escape hπ_v havg_escape
  have heval_eq : G.evalPerm π = v :=
    G.evalPerm_eq_of_layerValConstant hbell (fun u => (hmem u).1) hv_layer hpos_reach
  have havg_esc_eval : ∀ i : Fin G.r, 0 < G.evalPerm π (G.randomVertex (π i)) →
      i.val + 1 < G.permRank π (G.avgLeft (G.randomVertex (π i))) ∨
      i.val + 1 < G.permRank π (G.avgRight (G.randomVertex (π i))) := by
    intro i hpos
    rw [heval_eq] at hpos
    exact havg_escape i hpos
  have hmono_eval : G.IsMonotonePerm π := by
    intro i j hij
    rw [heval_eq]
    exact hπ_v hij
  exact ⟨π, hmono_eval,
    noMinZeroTrapFor_of_avgEscape (G.permMaxStrategy_isAttrWitness π) havg_esc_eval,
    heval_eq ▸ ⟨σ, ρ, hsad⟩, havg_esc_eval⟩

end CompletenessHelpers

/-! ## Completeness, stopping specialization, and strategy-parametric theorem -/

/-- **Completeness of trap-augmented LP-free characterization**: every finite SSG (stopping or
non-stopping) admits a permutation `π` of its random vertices satisfying both `IsMonotonePerm G π`
and `NoMinZeroTrap G π`, with `IsGameValue G (evalPerm G π)`. -/
theorem lpFree_trapAugmented_complete (G : SimpleStochasticGame) :
    ∃ π : Equiv.Perm (Fin G.r),
      G.IsMonotonePerm π ∧ G.NoMinZeroTrap π ∧ G.IsGameValue (G.evalPerm π) := by
  obtain ⟨π, hm, hn, hv, _⟩ := G.lpFree_trapAugmented_complete_aux
  exact ⟨π, hm, hn, hv⟩

/-- **Trap-augmented LP-free exact characterization for general (non-stopping) SSGs**:
monotonicity plus `NoMinZeroTrap` is both sound and complete for computing the exact game value
without linear programming. -/
theorem lpFree_trapAugmented_sound_and_complete (G : SimpleStochasticGame) :
    (∀ π : Equiv.Perm (Fin G.r),
      G.IsMonotonePerm π → G.NoMinZeroTrap π → G.IsGameValue (G.evalPerm π)) ∧
    (∃ π : Equiv.Perm (Fin G.r),
      G.IsMonotonePerm π ∧ G.NoMinZeroTrap π ∧ G.IsGameValue (G.evalPerm π)) :=
  ⟨fun _ hmono hnotrap => G.lpFree_trapAugmented_sound hmono hnotrap,
    G.lpFree_trapAugmented_complete⟩

/-- On a stopping SSG, every permutation satisfies `NoMinZeroTrap` automatically. -/
theorem noMinZeroTrap_of_stopping {G : SimpleStochasticGame} (hstop : G.IsStopping)
    (π : Equiv.Perm (Fin G.r)) : G.NoMinZeroTrap π := by
  intro S hSne hSpos hSclosed
  classical
  have hmin_ex : ∀ u ∈ S, G.vtype u = .min → ∃ w ∈ G.adj u, w ∈ S := fun u huS htu => by
    have hcl := hSclosed u huS
    simp only [htu] at hcl
    exact hcl
  let ρ' : Fin G.n → Fin G.n := fun u =>
    if h : u ∈ S ∧ G.vtype u = .min then Classical.choose (hmin_ex u h.1 h.2)
    else (G.adj u).head (G.adj_ne_nil u)
  have hρ' : G.IsMinStrategy ρ' := fun u htu => by
    dsimp only [ρ']
    by_cases huS : u ∈ S
    · rw [dite_eq_left ⟨huS, htu⟩]
      exact (Classical.choose_spec (hmin_ex u huS htu)).1
    · rw [dite_eq_right (fun h => huS h.1)]
      exact List.head_mem (G.adj_ne_nil u)
  refine hstop (G.permMaxStrategy π) ρ' (G.permMaxStrategy_isMax π) hρ' S
    { nonempty := hSne, sink_free := ?_, closed := ?_ }
  · intro u huS
    refine ⟨fun ht0 => ?_, (hSpos u huS).1⟩
    have hcl := hSclosed u huS
    simp [ht0] at hcl
  · intro u huS
    have hcl := hSclosed u huS
    cases htu : G.vtype u with
    | sink0 | sink1 => simp only [htu] at hcl
    | max =>
      simp only [htu] at hcl
      exact hcl
    | min =>
      dsimp only [ρ']
      rw [dite_eq_left ⟨huS, htu⟩]
      exact (Classical.choose_spec (hmin_ex u huS htu)).2
    | avg =>
      simp only [htu] at hcl
      exact hcl

/-- **Exact LP-free characterization on stopping SSGs** (Gimbert–Horn): on any stopping SSG,
a valuation `v : Fin G.n → ℚ` is the unique game value (equivalently, the unique Bellman fixed
point) if and only if `v = evalPerm G π` for some monotone permutation `π` (with no trap check
required). -/
theorem lpFree_exact_iff_stopping {G : SimpleStochasticGame} (hstop : G.IsStopping)
    (v : Fin G.n → ℚ) :
    (G.IsGameValue v ↔ G.bellmanOp v = v) ∧
    (G.IsGameValue v ↔ ∃ π : Equiv.Perm (Fin G.r), G.IsMonotonePerm π ∧ G.evalPerm π = v) := by
  constructor
  · constructor
    · exact G.isGameValue_bellmanOp
    · intro hbell
      obtain ⟨vstar, hvstar⟩ := G.exists_gameValue
      have heq : v = vstar := G.stopping_unique_value hstop hbell (G.isGameValue_bellmanOp hvstar)
      rwa [heq]
  · constructor
    · intro hv
      obtain ⟨π, hmono, _, hvπ⟩ := G.lpFree_trapAugmented_complete
      exact ⟨π, hmono, G.gameValue_unique hvπ hv⟩
    · rintro ⟨π, hmono, rfl⟩
      exact G.lpFree_trapAugmented_sound hmono (G.noMinZeroTrap_of_stopping hstop π)

/-- **Strategy-parametric completeness**: every finite SSG admits a monotone permutation `π`
whose valuation `evalPerm G π` is the exact game value and satisfies `NoMinZeroTrapFor G π σ`
simultaneously for every attractor witness `(σ, ord)` of `π`. -/
theorem exists_perm_complete_for_attrWitness (G : SimpleStochasticGame) :
    ∃ π : Equiv.Perm (Fin G.r),
      G.IsMonotonePerm π ∧ G.IsGameValue (G.evalPerm π) ∧
      ∀ σ ord, G.IsAttrWitness π σ ord → G.NoMinZeroTrapFor π σ := by
  obtain ⟨π, hmono, _, hval, havg_esc⟩ := G.lpFree_trapAugmented_complete_aux
  exact ⟨π, hmono, hval, fun _ _ hw => noMinZeroTrapFor_of_avgEscape hw havg_esc⟩

end SimpleStochasticGame

end Cslib.Algorithms.WordRAM.StochasticGame
