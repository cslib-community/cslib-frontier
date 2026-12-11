/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.MooreBoundsAndStronglyRegular

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.StronglyRegularRationality
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Erdős–Rényi–Sós Friendship Theorem and Windmill Graphs

Pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`) proof of the Erdős–Rényi–Sós (1966)
Friendship Theorem characterizing finite nonempty friendship graphs as odd-order windmill graphs,
paired with canonical `t`-blade windmill constructions `windmillGraph t`.

## Main definitions

* `Cslib.Combinatorics.MooreAndFriendship.IsFriendshipGraph`: every two distinct vertices have a
  unique common neighbor.
* `Cslib.Combinatorics.MooreAndFriendship.IsWindmillGraph`: existence of a universal hub vertex
  whose non-hub vertices all have degree `2`.
* `Cslib.Combinatorics.MooreAndFriendship.windmillGraph`: canonical `t`-blade windmill graph
  `Wd(3, t)` on `Fin (2 * t + 1)`.

## Main results

* `Cslib.Combinatorics.MooreAndFriendship.erdos_renyi_sos_friendship_iff`: a finite nonempty simple
  graph is a friendship graph if and only if it is a windmill graph.
* `Cslib.Combinatorics.MooreAndFriendship.IsFriendshipGraph.odd_card`: every finite nonempty
  friendship graph has odd vertex count.
* `Cslib.Combinatorics.MooreAndFriendship.isFriendshipGraph_windmillGraph`: `windmillGraph t` is a
  friendship graph for every `t : ℕ`.

## Implementation notes

* The proof factors out the two key structural steps of the forward direction:
  `degree_eq_of_nonadj_of_friendship` (distinct non-adjacent vertices have equal degree) and
  `isRegular_of_friendship_no_universal` (a friendship graph without a universal vertex is
  `k`-regular, hence `SRG(v, k, 1, 1)`).
* Tier 1 rationality (`IsStronglyRegular.rationality_and_multiplicity_integrality`) then rules out
  regular friendship graphs with `k ≥ 3` via `c ∣ 1` where `k = c² + 1` and `c ≥ 2`.
* The converse `isFriendshipGraph_of_isWindmillGraph` pairs non-hub vertices via their unique
  non-hub neighbor involution.

## References

* P. Erdős, A. Rényi, and V. T. Sós, *On a problem of graph theory* (1966).
* C. Godsil and G. Royle, *Algebraic Graph Theory* [GodsilRoyle2001].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.MooreAndFriendship

open scoped BigOperators

universe u

/-! ### 1. Friendship and windmill predicates -/

section Friendship

variable {V : Type u} [Fintype V]

/-- `G` is a friendship graph if every two distinct vertices have a unique common neighbor. -/
@[expose] def IsFriendshipGraph (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u w : V, u ≠ w → commonNeighborCard G u w = 1

/-- `G` is a windmill graph if it has a universal hub vertex `u` and every vertex `w ≠ u` has
degree `2`. -/
@[expose] def IsWindmillGraph (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ u : V, (∀ w : V, w ≠ u → G.Adj u w) ∧ ∀ w : V, w ≠ u → G.degree w = 2

/-- In a friendship graph, `G.degree a ≤ G.degree b` for non-adjacent `a, b`. -/
private theorem degree_le_of_nonadj_of_friendship
    {G : SimpleGraph V} [DecidableRel G.Adj] (hF : IsFriendshipGraph G)
    {a b : V} (hnab : ¬ G.Adj a b) :
    G.degree a ≤ G.degree b := by
  classical
  have hex : ∀ x ∈ G.neighborFinset a, ∃ y ∈ G.neighborFinset b, G.Adj x y := by
    intro x hx
    have hax : G.Adj a x := (G.mem_neighborFinset a x).mp hx
    have hxb : x ≠ b := fun h => hnab (h ▸ hax)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hF x b hxb)
    have hym : y ∈ Finset.univ.filter fun z => G.Adj x z ∧ G.Adj b z := by
      rw [hy]
      exact Finset.mem_singleton_self y
    obtain ⟨_, hxy, hby⟩ := Finset.mem_filter.mp hym
    exact ⟨y, (G.mem_neighborFinset b y).mpr hby, hxy⟩
  choose f hf_mem hf_adj using fun x (hx : x ∈ G.neighborFinset a) => hex x hx
  let g : V → V := fun x => if hx : x ∈ G.neighborFinset a then f x hx else a
  have hg_maps : Set.MapsTo g (G.neighborFinset a) (G.neighborFinset b) := by
    intro x hx
    rw [Finset.mem_coe] at hx ⊢
    dsimp only [g]
    simpa only [hx, ↓reduceDIte] using hf_mem x hx
  have hg_inj : Set.InjOn g (G.neighborFinset a) := by
    intro x₁ hx₁ x₂ hx₂ hg_eq
    simp only [Finset.mem_coe] at hx₁ hx₂
    dsimp only [g] at hg_eq
    simp only [hx₁, hx₂, ↓reduceDIte] at hg_eq
    let y := f x₁ hx₁
    have hby : G.Adj b y := (G.mem_neighborFinset b y).mp (hf_mem x₁ hx₁)
    have hay_ne : a ≠ y := fun h => hnab (h ▸ hby).symm
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hF a y hay_ne)
    have hx₁_c : x₁ ∈ ({c} : Finset V) := hc ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (G.mem_neighborFinset a x₁).mp hx₁, (hf_adj x₁ hx₁).symm⟩
    have hx₂_c : x₂ ∈ ({c} : Finset V) := hc ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (G.mem_neighborFinset a x₂).mp hx₂, (hg_eq ▸ hf_adj x₂ hx₂).symm⟩
    exact (Finset.mem_singleton.mp hx₁_c).trans (Finset.mem_singleton.mp hx₂_c).symm
  simpa only [G.card_neighborFinset_eq_degree] using
    Finset.card_le_card_of_injOn g hg_maps hg_inj

/-- In a friendship graph, any two non-adjacent vertices have equal degree. -/
private theorem degree_eq_of_nonadj_of_friendship
    {G : SimpleGraph V} [DecidableRel G.Adj] (hF : IsFriendshipGraph G)
    {u w : V} (hnadj : ¬ G.Adj u w) :
    G.degree u = G.degree w :=
  le_antisymm (degree_le_of_nonadj_of_friendship hF hnadj)
    (degree_le_of_nonadj_of_friendship hF fun h => hnadj h.symm)

/-- A finite nonempty friendship graph with no universal vertex is regular of degree `k` with
`1 ≤ k` and `k + 1 < Fintype.card V`. -/
private theorem isRegular_of_friendship_no_universal [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hF : IsFriendshipGraph G)
    (huniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ G.Adj u w) :
    ∃ k : ℕ, G.IsRegularOfDegree k ∧ 1 ≤ k ∧ k + 1 < Fintype.card V := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨w₀, hw₀_ne, hw₀_nadj⟩ := huniv u₀
  let k : ℕ := G.degree u₀
  obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp (hF u₀ w₀ hw₀_ne.symm)
  have hz₀_mem : z₀ ∈ Finset.univ.filter fun z => G.Adj u₀ z ∧ G.Adj w₀ z := by
    rw [hz₀]
    exact Finset.mem_singleton_self z₀
  obtain ⟨_, hu₀z₀, _⟩ := Finset.mem_filter.mp hz₀_mem
  have hz₀_uniq : ∀ z : V, G.Adj u₀ z → G.Adj w₀ z → z = z₀ := fun z h1 h2 =>
    Finset.mem_singleton.mp (hz₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, h1, h2⟩)
  -- Every vertex other than `z₀` is non-adjacent to at least one of `u₀` or `w₀`.
  have hdeg_ne_z₀ : ∀ x : V, x ≠ z₀ → G.degree x = k := by
    intro x hxz
    by_cases hxu : x = u₀
    · rw [hxu]
    · by_cases hxw : x = w₀
      · rw [hxw]
        exact (degree_eq_of_nonadj_of_friendship hF hw₀_nadj).symm
      · by_cases hux : G.Adj u₀ x
        · have hnwx : ¬ G.Adj w₀ x := fun hwx => hxz (hz₀_uniq x hux hwx)
          exact (degree_eq_of_nonadj_of_friendship hF hnwx).symm.trans
            (degree_eq_of_nonadj_of_friendship hF hw₀_nadj).symm
        · exact (degree_eq_of_nonadj_of_friendship hF hux).symm
  have hreg : G.IsRegularOfDegree k := by
    intro x
    by_cases hxz : x = z₀
    · subst hxz
      obtain ⟨y, hy_ne, hy_nadj⟩ := huniv x
      exact (degree_eq_of_nonadj_of_friendship hF hy_nadj).trans (hdeg_ne_z₀ y hy_ne)
    · exact hdeg_ne_z₀ x hxz
  have hk1 : 1 ≤ k := hreg u₀ ▸ MooreAndFriendship.one_le_degree_of_adj hu₀z₀
  have hkv : k + 1 < Fintype.card V :=
    hreg u₀ ▸ MooreAndFriendship.degree_add_one_lt_card_of_nonadj hw₀_ne hw₀_nadj
  exact ⟨k, hreg, hk1, hkv⟩

/-- Every windmill graph is a friendship graph: non-hub vertices partition into blade pairs whose
only common neighbor with any other non-hub vertex is the hub. -/
private theorem isFriendshipGraph_of_isWindmillGraph
    {G : SimpleGraph V} [DecidableRel G.Adj] (hW : IsWindmillGraph G) :
    IsFriendshipGraph G := by
  classical
  obtain ⟨u, huniv, hdeg2⟩ := hW
  have hex_partner : ∀ w : V, w ≠ u →
      ∃ p : V, p ≠ u ∧ (G.neighborFinset w).erase u = {p} := by
    intro w hwu
    have hu_in : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).mpr (huniv w hwu).symm
    have hc1 : ((G.neighborFinset w).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem hu_in, G.card_neighborFinset_eq_degree, hdeg2 w hwu]
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
    have hp_mem : p ∈ (G.neighborFinset w).erase u := by
      rw [hp]
      exact Finset.mem_singleton_self p
    exact ⟨p, (Finset.mem_erase.mp hp_mem).left, hp⟩
  choose partner hp_ne_u hp_erase using hex_partner
  have hnb_pair : ∀ w : V, (hw : w ≠ u) → G.neighborFinset w = {u, partner w hw} := by
    intro w hw
    have hu_in : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).mpr (huniv w hw).symm
    rw [← Finset.insert_erase hu_in, hp_erase w hw]
  have hp_invol : ∀ w : V, (hw : w ≠ u) → partner (partner w hw) (hp_ne_u w hw) = w := by
    intro w hw
    let p := partner w hw
    have hp_in : p ∈ (G.neighborFinset w).erase u := by
      rw [hp_erase w hw]
      exact Finset.mem_singleton_self p
    have hwp : G.Adj w p := (G.mem_neighborFinset w p).mp (Finset.mem_of_mem_erase hp_in)
    have hw_in : w ∈ (G.neighborFinset p).erase u :=
      Finset.mem_erase.mpr ⟨hw, (G.mem_neighborFinset p w).mpr hwp.symm⟩
    rw [hp_erase p (hp_ne_u w hw)] at hw_in
    exact (Finset.mem_singleton.mp hw_in).symm
  have hub_inter_card : ∀ {w : V} (hw : w ≠ u),
      (G.neighborFinset u ∩ G.neighborFinset w).card = 1 := by
    intro w hw
    have heq : G.neighborFinset u ∩ G.neighborFinset w = {partner w hw} := by
      rw [hnb_pair w hw]
      ext z
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨huz, hzw⟩ => ?_, fun hz => ?_⟩
      · rcases hzw with hzu | rfl
        · rw [hzu] at huz
          exact absurd huz (G.loopless.irrefl u)
        · rfl
      · rw [hz]
        exact ⟨huniv _ (hp_ne_u w hw), Or.inr rfl⟩
    rw [heq, Finset.card_singleton]
  intro x y hxy
  rw [MooreAndFriendship.commonNeighborCard_eq_card_inter]
  by_cases hxu : x = u
  · rw [hxu]
    exact hub_inter_card (hxu ▸ hxy.symm)
  · by_cases hyu : y = u
    · rw [hyu, Finset.inter_comm]
      exact hub_inter_card hxu
    · have hp_ne : partner x hxu ≠ partner y hyu := fun h => by
        have h1 := hp_invol x hxu
        have h2 := hp_invol y hyu
        have h3 : partner (partner x hxu) (hp_ne_u x hxu) =
            partner (partner y hyu) (hp_ne_u y hyu) := by
          congr 1
        exact hxy (h1.symm.trans (h3.trans h2))
      have heq : G.neighborFinset x ∩ G.neighborFinset y = {u} := by
        rw [hnb_pair x hxu, hnb_pair y hyu]
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨h1, h2⟩ => ?_, fun hz => by
          rw [hz]
          exact ⟨Or.inl rfl, Or.inl rfl⟩⟩
        rcases h1 with rfl | rfl
        · rfl
        · rcases h2 with h2 | h2
          · exact h2
          · exact absurd h2 hp_ne
      rw [heq, Finset.card_singleton]

/-- **Erdős–Rényi–Sós Friendship Theorem (1966):** a finite nonempty simple graph is a friendship
graph if and only if it is a windmill graph. -/
theorem erdos_renyi_sos_friendship_iff [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsFriendshipGraph G ↔ IsWindmillGraph G := by
  classical
  refine ⟨fun hF => ?_, isFriendshipGraph_of_isWindmillGraph⟩
  by_cases huniv : ∃ u : V, ∀ w : V, w ≠ u → G.Adj u w
  · -- Universal vertex case: every non-hub vertex has degree `2`.
    obtain ⟨u, hu⟩ := huniv
    refine ⟨u, hu, fun w hwu => ?_⟩
    have hu_mem : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).mpr (hu w hwu).symm
    have herase : (G.neighborFinset w).erase u =
        Finset.univ.filter fun z => G.Adj u z ∧ G.Adj w z := by
      ext z
      simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨hzu, hzw⟩ => ⟨hu z hzu, hzw⟩, fun ⟨huz, hzw⟩ => ⟨huz.ne', hzw⟩⟩
    have hc := congrArg Finset.card herase
    rw [Finset.card_erase_of_mem hu_mem, G.card_neighborFinset_eq_degree] at hc
    have hc1 : (Finset.univ.filter fun z => G.Adj u z ∧ G.Adj w z).card = 1 :=
      hF u w hwu.symm
    have hpos : 1 ≤ G.degree w := MooreAndFriendship.one_le_degree_of_adj (hu w hwu).symm
    omega
  · -- Non-universal case: `G` is `SRG(v, k, 1, 1)` with `k ≥ 3`, impossible by Tier 1 rationality.
    exfalso
    push Not at huniv
    obtain ⟨k, hreg, hk1, hkv⟩ := isRegular_of_friendship_no_universal hF huniv
    have hSRG : IsStronglyRegular G (Fintype.card V) k 1 1 :=
      ⟨rfl, hreg, fun u w hadj => hF u w hadj.ne, fun u w hne _ => hF u w hne⟩
    obtain ⟨_, hrect, _, _, _⟩ := hSRG.degree_mul_eq_and_compl hk1 hkv
    have hk3 : 3 ≤ k := by
      by_contra hlt3
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with hk_eq | hk_eq <;> rw [hk_eq] at hrect hkv <;> omega
    obtain ⟨_, hcases⟩ := hSRG.rationality_and_multiplicity_integrality hk1 hkv (by decide)
    rcases hcases with ⟨_, _, _, _, hlam1⟩ | ⟨d, mp, mm, hd1, _, _, hdsq, _, htr⟩
    · omega
    · simp only [srgDiscriminant, srgTraceOrth, Nat.cast_one, sub_self] at hdsq htr
      have hdsq' : (d : ℤ) ^ 2 = 4 * ((k : ℤ) - 1) := by linarith
      have htr' : (d : ℤ) * ((mp : ℤ) - (mm : ℤ)) = -2 * (k : ℤ) := by linarith
      have hd_even : 2 ∣ d := by
        have hd2_even : (2 : ℤ) ∣ (d : ℤ) ^ 2 := ⟨2 * ((k : ℤ) - 1), by linarith⟩
        exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two (Int.natCast_dvd_natCast.mp hd2_even)
      obtain ⟨c, rfl⟩ := hd_even
      have hc_sq : c ^ 2 + 1 = k := by
        have h1 : (c : ℤ) ^ 2 + 1 = (k : ℤ) := by
          push_cast at hdsq'
          linarith
        exact_mod_cast h1
      have hc2 : 2 ≤ c := by nlinarith
      have hc_dvd1 : (c : ℤ) ∣ 1 := by
        refine ⟨(mm : ℤ) - (mp : ℤ) - (c : ℤ), ?_⟩
        have h2 : (c : ℤ) * ((mp : ℤ) - (mm : ℤ)) = -((c : ℤ) ^ 2 + 1) := by
          have hk_int : (k : ℤ) = (c : ℤ) ^ 2 + 1 := by exact_mod_cast hc_sq.symm
          rw [hk_int] at htr'
          push_cast at htr'
          linarith
        linear_combination h2
      have hc_nat : c ∣ 1 := Int.natCast_dvd_natCast.mp hc_dvd1
      have hc_le1 : c ≤ 1 := Nat.le_of_dvd (by decide) hc_nat
      omega

/-- Every finite nonempty friendship graph has odd order `Odd (Fintype.card V)`. -/
theorem IsFriendshipGraph.odd_card [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsFriendshipGraph G) :
    Odd (Fintype.card V) := by
  classical
  obtain ⟨u, huniv, hdeg2⟩ := (erdos_renyi_sos_friendship_iff G).mp hG
  have hu_deg : G.degree u = Fintype.card V - 1 := by
    have hnb : G.neighborFinset u = Finset.univ.erase u := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.ne', huniv w⟩
    rw [← G.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ]
  have hsum : ∑ v : V, G.degree v = 3 * (Fintype.card V - 1) := by
    rw [← Finset.insert_erase (Finset.mem_univ u), Finset.sum_insert (Finset.notMem_erase u _),
      hu_deg]
    have hrest : ∀ w ∈ Finset.univ.erase u, G.degree w = 2 :=
      fun w hw => hdeg2 w (Finset.mem_erase.mp hw).left
    rw [Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, smul_eq_mul]
    omega
  have h2e := G.sum_degrees_eq_twice_card_edges
  rw [hsum] at h2e
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hdvd : 2 ∣ Fintype.card V - 1 := by
    have h3 : 2 ∣ 3 * (Fintype.card V - 1) := ⟨G.edgeFinset.card, h2e⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 3) h3)
  obtain ⟨t, ht⟩ := hdvd
  exact ⟨t, by omega⟩

end Friendship

/-! ### 2. Canonical `t`-blade windmill realization -/

section Windmill

/-- Canonical `t`-blade windmill graph `Wd(3, t)` on `Fin (2 * t + 1)`. -/
@[expose] def windmillGraph (t : ℕ) : SimpleGraph (Fin (2 * t + 1)) where
  Adj u w := u ≠ w ∧ (u.val = 0 ∨ w.val = 0 ∨ (u.val - 1) / 2 = (w.val - 1) / 2)
  symm := ⟨fun _ _ h => ⟨h.left.symm, by
    rcases h.right with h0 | h0 | hdiv
    · exact Or.inr (Or.inl h0)
    · exact Or.inl h0
    · exact Or.inr (Or.inr hdiv.symm)⟩⟩
  loopless := ⟨fun _ h => h.left rfl⟩

/-- Computable decidable adjacency for `windmillGraph t`. -/
instance instDecidableRelWindmillGraphAdj (t : ℕ) : DecidableRel (windmillGraph t).Adj :=
  fun u w => inferInstanceAs
    (Decidable (u ≠ w ∧ (u.val = 0 ∨ w.val = 0 ∨ (u.val - 1) / 2 = (w.val - 1) / 2)))

/-- Every `windmillGraph t` (`t : ℕ`) is a friendship graph. -/
theorem isFriendshipGraph_windmillGraph (t : ℕ) :
    IsFriendshipGraph (windmillGraph t) := by
  refine (erdos_renyi_sos_friendship_iff (windmillGraph t)).mpr ⟨0, ?_, ?_⟩
  · intro w hw0
    exact ⟨hw0.symm, Or.inl rfl⟩
  · intro w hw0
    have hw_pos : 1 ≤ w.val := Nat.pos_of_ne_zero fun h => hw0 (Fin.ext h)
    let pval : ℕ := if w.val % 2 = 1 then w.val + 1 else w.val - 1
    have hp_lt : pval < 2 * t + 1 := by
      dsimp only [pval]
      split_ifs <;> omega
    let p : Fin (2 * t + 1) := ⟨pval, hp_lt⟩
    have h0_ne_p : (0 : Fin (2 * t + 1)) ≠ p := by
      intro h
      have hv : 0 = pval := congrArg Fin.val h
      dsimp only [pval] at hv
      split_ifs at hv
      omega
    have hnb : (windmillGraph t).neighborFinset w = {0, p} := by
      ext z
      rw [SimpleGraph.mem_neighborFinset]
      simp only [windmillGraph, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_zero]
      dsimp only [p, pval]
      have hw_lt : w.val < 2 * t + 1 := w.isLt
      have hz_lt : z.val < 2 * t + 1 := z.isLt
      split_ifs <;> omega
    rw [← (windmillGraph t).card_neighborFinset_eq_degree, hnb, Finset.card_pair h0_ne_p]

end Windmill

end Cslib.Combinatorics.MooreAndFriendship
