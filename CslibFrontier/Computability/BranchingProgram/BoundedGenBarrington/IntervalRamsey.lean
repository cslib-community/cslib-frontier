/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ErdosStoneMoonMoserAndCaroWei
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Factorial.Basic

import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Graph Interval and Cluster Ramsey Bounds

Formalizes Theorem 1(1) on homogeneous sets in families of interval, unit-interval, and cluster
graphs: class hierarchy and closure, multi-graph Ramsey numbers, Caro–Wei / Turán integer bound,
degeneracy edge bounds, base cases, recurrences, factorial upper bounds, grid lower bound, exact
`clusterRamsey 2 M = (M - 1) ^ 3` via Kőnig's theorem, and sharp `t = 2` bounds.
-/

@[expose] public section

namespace Cslib.BranchingPrograms.BoundedGenBarrington

open scoped BigOperators
open Cslib.SimpleGraph.ErdosStoneMoonMoser

/-! ### 1. Interval, unit-interval, and cluster graphs -/

/-- `G` is an *interval graph*: vertices admit `[L v, R v]` with adjacency iff intervals meet. -/
def IsIntervalGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (L R : V → ℝ), (∀ v, L v ≤ R v) ∧ ∀ u v, G.Adj u v ↔ u ≠ v ∧ L u ≤ R v ∧ L v ≤ R u

/-- `G` is a *unit-interval graph*: centers `c v` give adjacency iff `|c u - c v| ≤ 1`. -/
def IsUnitIntervalGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → ℝ, ∀ u v, G.Adj u v ↔ u ≠ v ∧ |c u - c v| ≤ 1

/-- `G` is a *cluster graph*: adjacency is transitive on distinct vertices. -/
def IsClusterGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w

theorem IsUnitIntervalGraph.isIntervalGraph {V : Type*} {G : SimpleGraph V}
    (h : IsUnitIntervalGraph G) : IsIntervalGraph G :=
  let ⟨c, hc⟩ := h
  ⟨c, fun v => c v + 1, fun _ => by linarith, fun u v => by
    rw [hc u v, abs_le]; constructor <;> rintro ⟨h, _, _⟩ <;> exact ⟨h, by linarith, by linarith⟩⟩

private lemma isClique_closedNhbd {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsClusterGraph G) (v : V) :
    G.IsClique ((insert v (G.neighborFinset v) : Finset V) : Set V) := fun _ ha _ hb hab => by
  simp only [Finset.mem_coe, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact (hab rfl).elim
  · exact hb
  · exact ha.symm
  · exact h ha.symm hb hab

private lemma cluster_closedNhbd_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : IsClusterGraph G) (u v : V) :
    insert u (G.neighborFinset u) = insert v (G.neighborFinset v) ↔ u = v ∨ G.Adj u v := by
  refine ⟨fun heq => (Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self u _)).imp id
    fun hadj => ((G.mem_neighborFinset v u).mp hadj).symm, ?_⟩
  rintro (rfl | huv); · rfl
  ext w; simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  exact ⟨fun hw => hw.elim (fun hwu => Or.inr (hwu ▸ huv.symm)) fun huw =>
      if hwv : w = v then Or.inl hwv else Or.inr (h huv.symm huw (Ne.symm hwv)),
    fun hw => hw.elim (fun hwv => Or.inr (hwv ▸ huv)) fun hvw =>
      if hwu : w = u then Or.inl hwu else Or.inr (h huv hvw (Ne.symm hwu))⟩

theorem IsClusterGraph.isUnitIntervalGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : IsClusterGraph G) : IsUnitIntervalGraph G := by
  classical
  cases nonempty_fintype V
  let cl : V → Finset V := fun v => insert v (G.neighborFinset v)
  let e := Fintype.equivFin (Finset V)
  refine ⟨fun v => 2 * ((e (cl v)).val : ℝ), fun u v => ?_⟩
  have habs : |2 * ((e (cl u)).val : ℝ) - 2 * ((e (cl v)).val : ℝ)| ≤ 1 ↔ cl u = cl v := by
    rw [abs_le]
    refine ⟨fun ⟨_, _⟩ => by_contra fun hne => ?_, fun heq => by rw [heq]; norm_num⟩
    rcases lt_or_gt_of_ne (fun hv => hne (e.injective (Fin.ext hv))) with h | h
    · have : ((e (cl u)).val : ℝ) + 1 ≤ ((e (cl v)).val : ℝ) := by exact_mod_cast h
      linarith
    · have : ((e (cl v)).val : ℝ) + 1 ≤ ((e (cl u)).val : ℝ) := by exact_mod_cast h
      linarith
  rw [habs, cluster_closedNhbd_eq_iff h u v]
  exact ⟨fun hadj => ⟨G.ne_of_adj hadj, Or.inr hadj⟩, fun ⟨hne, h'⟩ => h'.elim (absurd · hne) id⟩

theorem IsClusterGraph.isIntervalGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : IsClusterGraph G) : IsIntervalGraph G := h.isUnitIntervalGraph.isIntervalGraph

private lemma isIntervalGraph_comap {V W : Type*} {G : SimpleGraph V} (h : IsIntervalGraph G)
    {f : W → V} (hf : Function.Injective f) : IsIntervalGraph (G.comap f) :=
  let ⟨L, R, hLR, hA⟩ := h
  ⟨L ∘ f, R ∘ f, fun w => hLR (f w), fun u v => by
    simp only [SimpleGraph.comap_adj, hA (f u) (f v), ne_eq, hf.eq_iff, Function.comp_apply]⟩
private lemma isUnitIntervalGraph_comap {V W : Type*} {G : SimpleGraph V}
    (h : IsUnitIntervalGraph G) {f : W → V} (hf : Function.Injective f) :
    IsUnitIntervalGraph (G.comap f) :=
  let ⟨c, hc⟩ := h
  ⟨c ∘ f, fun u v => by
    simp only [SimpleGraph.comap_adj, hc (f u) (f v), ne_eq, hf.eq_iff, Function.comp_apply]⟩

theorem IsIntervalGraph.induce {V : Type*} {G : SimpleGraph V} (h : IsIntervalGraph G)
    (s : Set V) : IsIntervalGraph (G.induce s) := isIntervalGraph_comap h Subtype.val_injective
theorem IsUnitIntervalGraph.induce {V : Type*} {G : SimpleGraph V} (h : IsUnitIntervalGraph G)
    (s : Set V) : IsUnitIntervalGraph (G.induce s) :=
  isUnitIntervalGraph_comap h Subtype.val_injective
theorem IsClusterGraph.induce {V : Type*} {G : SimpleGraph V} (h : IsClusterGraph G) (s : Set V) :
    IsClusterGraph (G.induce s) := fun _ _ _ h1 h2 hne => h h1 h2 (fun heq => hne (Subtype.ext heq))
theorem isIntervalGraph_of_iso {V W : Type*} {G : SimpleGraph V} (h : IsIntervalGraph G)
    (e : W ≃ V) : IsIntervalGraph (G.comap e) := isIntervalGraph_comap h e.injective
theorem isUnitIntervalGraph_of_iso {V W : Type*} {G : SimpleGraph V} (h : IsUnitIntervalGraph G)
    (e : W ≃ V) : IsUnitIntervalGraph (G.comap e) := isUnitIntervalGraph_comap h e.injective
theorem isClusterGraph_of_iso {V W : Type*} {G : SimpleGraph V} (h : IsClusterGraph G)
    (e : W ≃ V) : IsClusterGraph (G.comap e) := fun _ _ _ h1 h2 hne => h h1 h2 (e.injective.ne hne)
private lemma isClusterGraph_bot {V : Type*} : IsClusterGraph (⊥ : SimpleGraph V) :=
  fun _ _ _ huv => False.elim huv

/-! ### 2. Multi-graph homogeneity and Ramsey numbers -/

/-- `U` is *homogeneous* for `G` if `U` is a clique or independent set in every `G i`. -/
def IsHomogeneousSet {V : Type*} {t : ℕ} (G : Fin t → SimpleGraph V) (U : Finset V) : Prop :=
  ∀ i : Fin t, (G i).IsClique (U : Set V) ∨ (G i).IsIndepSet (U : Set V)

/-- `G` has *no homogeneous set of size `M`*. -/
def HasNoHomogeneous {V : Type*} {t : ℕ} (G : Fin t → SimpleGraph V) (M : ℕ) : Prop :=
  ∀ U : Finset V, U.card = M → ¬ IsHomogeneousSet G U

/-- Maximum vertex count of `t` interval graphs with no homogeneous `M`-set. -/
noncomputable def intervalRamsey (t M : ℕ) : ℕ :=
  sSup {N : ℕ | ∃ G : Fin t → SimpleGraph (Fin N),
    (∀ i, IsIntervalGraph (G i)) ∧ HasNoHomogeneous G M}
/-- Maximum vertex count of `t` unit-interval graphs with no homogeneous `M`-set. -/
noncomputable def unitIntervalRamsey (t M : ℕ) : ℕ :=
  sSup {N : ℕ | ∃ G : Fin t → SimpleGraph (Fin N),
    (∀ i, IsUnitIntervalGraph (G i)) ∧ HasNoHomogeneous G M}
/-- Maximum vertex count of `t` cluster graphs with no homogeneous `M`-set. -/
noncomputable def clusterRamsey (t M : ℕ) : ℕ :=
  sSup {N : ℕ | ∃ G : Fin t → SimpleGraph (Fin N),
    (∀ i, IsClusterGraph (G i)) ∧ HasNoHomogeneous G M}
/-- Maximum vertex count of a cluster-and-interval pair with no homogeneous `M`-set. -/
noncomputable def clusterIntervalRamsey (M : ℕ) : ℕ :=
  sSup {N : ℕ | ∃ (G₁ G₂ : SimpleGraph (Fin N)),
    IsClusterGraph G₁ ∧ IsIntervalGraph G₂ ∧ HasNoHomogeneous ![G₁, G₂] M}

private lemma card_coe_set {V : Type*} (C : Finset V) [Fintype (C : Set V)] :
    Fintype.card (C : Set V) = C.card :=
  (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_coe)).trans (Fintype.card_coe C)
private lemma clique_or_indep_map {V W : Type*} {G : SimpleGraph V} (f : W ↪ V) {U : Finset W}
    (h : (G.comap f).IsClique (U : Set W) ∨ (G.comap f).IsIndepSet (U : Set W)) :
    G.IsClique ((U.map f : Finset V) : Set V) ∨ G.IsIndepSet ((U.map f : Finset V) : Set V) := by
  have hpush : ∀ {R : V → V → Prop}, Set.Pairwise (U : Set W) (fun a b => R (f a) (f b)) →
      Set.Pairwise ((U.map f : Finset V) : Set V) R := fun hR _ hx _ hy hxy => by
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨_, ha, rfl⟩; rcases hy with ⟨_, hb, rfl⟩
    exact hR ha hb (fun hab => hxy (congrArg f hab))
  exact h.imp hpush hpush
private lemma hasNoHomogeneous_comap {V W : Type*} {t M : ℕ} {G : Fin t → SimpleGraph V}
    (h : HasNoHomogeneous G M) (e : W ≃ V) : HasNoHomogeneous (fun i => (G i).comap e) M :=
  fun U hcard hhom => h (U.map e.toEmbedding) (by rw [Finset.card_map, hcard]) fun i =>
    clique_or_indep_map e.toEmbedding (hhom i)
private lemma hasNoHomogeneous_induce_clique {V : Type*} {t M : ℕ}
    {G : Fin (t + 1) → SimpleGraph V} (h : HasNoHomogeneous G M) (i₀ : Fin (t + 1))
    {C : Finset V} (hC : (G i₀).IsClique (C : Set V)) :
    HasNoHomogeneous (fun j : Fin t => (G (i₀.succAbove j)).induce (C : Set V)) M :=
  fun U hcard hhom => h (U.map (Function.Embedding.subtype _)) (by rw [Finset.card_map, hcard])
    fun i => by
      by_cases hi : i = i₀
      · subst hi; refine Or.inl (hC.subset fun _ hx => ?_)
        simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image] at hx
        rcases hx with ⟨a, _, rfl⟩; exact a.property
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        exact clique_or_indep_map (Function.Embedding.subtype _) (hhom j)
private lemma hasNoHomogeneous_induce_clique_fin2 {V : Type*} {M : ℕ}
    {G : Fin 2 → SimpleGraph V} (hH : HasNoHomogeneous G M) (i : Fin 2)
    {C : Finset V} (hC : (G i).IsClique (C : Set V)) :
    HasNoHomogeneous (fun _ : Fin 1 => (G (i.succAbove 0)).induce (C : Set V)) M := by
  have h := hasNoHomogeneous_induce_clique hH i hC; convert h using 1; ext j; fin_cases j; rfl
private lemma hasNoHomogeneous_finOne {t M : ℕ} (hM : 2 ≤ M)
    (G : Fin t → SimpleGraph (Fin 1)) : HasNoHomogeneous G M := fun U hcard _ => by
  have hle : U.card ≤ 1 := by simpa only [Fintype.card_fin] using Finset.card_le_univ U
  omega
private lemma mul_pred_add_one_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a * (b - 1) + 1 ≤ a * b := by
  have := (Nat.mul_add_one a (b - 1)).symm.trans (congrArg (a * ·) (Nat.sub_add_cancel hb)); omega

/-! ### 3. Caro–Wei / Turán bound and degeneracy edge bounds -/

/-- Integer Turán form of Caro–Wei: `|V|² ≤ α(H) * (2 |E(H)| + |V|)`. -/
theorem sq_card_le_maxIndepCard_mul_two_edges_add_card {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    (Fintype.card V) ^ 2 ≤ maxIndepCard H * (2 * H.edgeFinset.card + Fintype.card V) := by
  let a : V → ℚ := fun v => (H.degree v + 1 : ℚ)
  have ha_pos : ∀ v : V, 0 < a v := fun v => by dsimp only [a]; positivity
  have hsum_a : ∑ v : V, a v = (2 * H.edgeFinset.card + Fintype.card V : ℚ) := by
    have hnat : ∑ v : V, (H.degree v + 1) = 2 * H.edgeFinset.card + Fintype.card V := by
      rw [Finset.sum_add_distrib, H.sum_degrees_eq_twice_card_edges, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, mul_one]
    dsimp only [a]; exact_mod_cast hnat
  have hcs : ((Fintype.card V : ℚ)) ^ 2 ≤ (∑ u : V, a u) * (∑ v : V, (a v)⁻¹) := by
    have hnn : (0 : ℚ) ≤ ∑ u : V, ∑ v : V, (a u - a v) ^ 2 / (a u * a v) :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
        div_nonneg (sq_nonneg _) (mul_pos (ha_pos u) (ha_pos v)).le
    have hterm : ∀ u v : V, (a u - a v) ^ 2 / (a u * a v) = a u * (a v)⁻¹ + a v * (a u)⁻¹ - 2 :=
      fun u v => by have := (ha_pos u).ne'; have := (ha_pos v).ne'; field_simp; ring
    have hexp : (∑ u : V, ∑ v : V, (a u - a v) ^ 2 / (a u * a v)) =
        2 * ((∑ u : V, a u) * (∑ v : V, (a v)⁻¹) - ((Fintype.card V : ℚ)) ^ 2) := by
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    linarith
  have hq : ((Fintype.card V : ℚ)) ^ 2 ≤
      (maxIndepCard H : ℚ) * (2 * H.edgeFinset.card + Fintype.card V : ℚ) :=
    hcs.trans ((mul_le_mul_of_nonneg_left (caro_wei_le_maxIndepCard H)
      (Finset.sum_nonneg fun u _ => (ha_pos u).le)).trans_eq (by rw [mul_comm, hsum_a]))
  exact_mod_cast hq

private lemma interval_left_order {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsIntervalGraph G) :
    ∃ σ : Fin (Fintype.card V) ≃ V, ∀ {R : ℕ},
      (∀ C : Finset V, G.IsClique (C : Set V) → C.card ≤ R) →
      ∀ j : Fin (Fintype.card V),
        (Finset.univ.filter fun i : Fin (Fintype.card V) => i < j ∧ G.Adj (σ i) (σ j)).card ≤
          R - 1 := by
  classical
  obtain ⟨L, R', hLR, hadj⟩ := hG
  let σ := (Tuple.sort (L ∘ (Fintype.equivFin V).symm)).trans (Fintype.equivFin V).symm
  have hmono : Monotone (L ∘ σ) := Tuple.monotone_sort (L ∘ (Fintype.equivFin V).symm)
  refine ⟨σ, fun {R} hcl j => ?_⟩
  let S := Finset.univ.filter fun i : Fin (Fintype.card V) => i < j ∧ G.Adj (σ i) (σ j)
  have hnot : σ j ∉ S.image σ := fun hm => by
    rcases Finset.mem_image.mp hm with ⟨_, hi, hij⟩
    exact lt_irrefl j (σ.injective hij ▸ (Finset.mem_filter.mp hi).right.left)
  have hc := hcl (insert (σ j) (S.image σ)) fun _ hu _ hv huv => by
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hu hv
    rcases hu with rfl | ⟨_, ⟨hi₁lt, hi₁adj⟩, rfl⟩
    · rcases hv with rfl | ⟨_, ⟨_, hi₂adj⟩, rfl⟩; · exact (huv rfl).elim
      exact hi₂adj.symm
    · rcases hv with rfl | ⟨_, ⟨hi₂lt, hi₂adj⟩, rfl⟩; · exact hi₁adj
      rcases lt_or_gt_of_ne (fun h => huv (congrArg σ h)) with h | h
      · exact (hadj _ _).mpr ⟨huv, (hmono h.le).trans (hLR _),
          (hmono hi₂lt.le).trans ((hadj _ _).mp hi₁adj).right.right⟩
      · exact (hadj _ _).mpr ⟨huv, (hmono hi₁lt.le).trans ((hadj _ _).mp hi₂adj).right.right,
          (hmono h.le).trans (hLR _)⟩
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective S σ.injective] at hc
  change S.card ≤ _; omega

private lemma card_edgeFinset_eq_sum_leftDeg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin (Fintype.card V) ≃ V) :
    G.edgeFinset.card =
      ∑ j : Fin (Fintype.card V),
        (Finset.univ.filter fun i : Fin (Fintype.card V) => i < j ∧ G.Adj (σ i) (σ j)).card := by
  classical
  have hA : (Finset.univ.filter fun p : Fin (Fintype.card V) × Fin (Fintype.card V) =>
      p.fst < p.snd ∧ G.Adj (σ p.fst) (σ p.snd)).card = G.edgeFinset.card :=
    Finset.card_bij (fun p _ => s(σ p.fst, σ p.snd))
      (fun _ hp => SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).right.right)
      (fun _ hp _ hq heq => by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext (σ.injective h1) (σ.injective h2)
        · exact absurd (σ.injective h1 ▸ σ.injective h2 ▸ (Finset.mem_filter.mp hp).right.left)
            (lt_asymm (Finset.mem_filter.mp hq).right.left))
      (Sym2.ind fun u v he => by
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        rcases lt_or_gt_of_ne (fun h => G.ne_of_adj huv (σ.symm.injective h)) with h | h
        · exact ⟨(σ.symm u, σ.symm v), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, h, by simpa only [Equiv.apply_symm_apply] using huv⟩,
            by simp only [Equiv.apply_symm_apply]⟩
        · exact ⟨(σ.symm v, σ.symm u), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, h, by simpa only [Equiv.apply_symm_apply] using huv.symm⟩,
            by simp only [Equiv.apply_symm_apply, Sym2.eq_swap]⟩)
  rw [← hA, Finset.card_filter, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun j _ => (Finset.card_filter _ _).symm

/-- Degeneracy edge bound for interval graphs: clique size `≤ R` implies `|E(G)| ≤ |V| (R - 1)`. -/
theorem card_edgeFinset_le_of_isIntervalGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsIntervalGraph G) {R : ℕ}
    (hcl : ∀ C : Finset V, G.IsClique (C : Set V) → C.card ≤ R) :
    G.edgeFinset.card ≤ Fintype.card V * (R - 1) := by
  obtain ⟨σ, hσ⟩ := interval_left_order hG; rw [card_edgeFinset_eq_sum_leftDeg G σ]
  exact (Finset.sum_le_sum fun j _ => hσ hcl j).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])

/-- Sharp interval-graph edge bound `2 |E(G)| + R (R - 1) ≤ 2 |V| (R - 1)` when `R ≤ |V|`. -/
theorem two_mul_card_edgeFinset_add_le_of_isIntervalGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsIntervalGraph G) {R : ℕ}
    (hRN : R ≤ Fintype.card V)
    (hcl : ∀ C : Finset V, G.IsClique (C : Set V) → C.card ≤ R) :
    2 * G.edgeFinset.card + R * (R - 1) ≤ 2 * Fintype.card V * (R - 1) := by
  obtain ⟨σ, hσ⟩ := interval_left_order hG; rw [card_edgeFinset_eq_sum_leftDeg G σ]
  have hsum_le : ∑ j : Fin (Fintype.card V),
      (Finset.univ.filter fun i : Fin (Fintype.card V) => i < j ∧ G.Adj (σ i) (σ j)).card ≤
      (∑ k ∈ Finset.range R, k) + (Fintype.card V - R) * (R - 1) := by
    refine (Finset.sum_le_sum fun j _ => (show _ ≤ if j.val < R then j.val else R - 1 by
      split_ifs with hlt
      · let S := Finset.univ.filter fun i : Fin (Fintype.card V) => i < j ∧ G.Adj (σ i) (σ j)
        refine (Finset.card_image_of_injective S Fin.val_injective).symm.trans_le
          ((Finset.card_le_card fun _ hk => ?_).trans_eq (Finset.card_range j.val))
        rcases Finset.mem_image.mp hk with ⟨_, hi, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).right.left
      · exact hσ hcl j)).trans_eq ?_
    rw [Fin.sum_univ_eq_sum_range (fun k => if k < R then k else R - 1) (Fintype.card V),
      ← Finset.sum_range_add_sum_Ico _ hRN]
    congr 1
    · exact Finset.sum_congr rfl fun _ hk => by simp only [Finset.mem_range.mp hk, ↓reduceIte]
    · rw [Finset.sum_congr rfl (g := fun _ => R - 1) fun _ hk => by
          simp only [not_lt.mpr (Finset.mem_Ico.mp hk).left, ↓reduceIte],
        Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have hmul : 2 * (∑ k ∈ Finset.range R, k) + 2 * ((Fintype.card V - R) * (R - 1)) +
      R * (R - 1) = 2 * Fintype.card V * (R - 1) := by
    rw [mul_comm 2, Finset.sum_range_id_mul_two]; zify [hRN]; ring
  omega

/-- Cluster-graph edge bound: clique size `≤ R` implies `2 |E(G)| ≤ |V| (R - 1)`. -/
theorem two_mul_card_edgeFinset_le_of_isClusterGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsClusterGraph G) {R : ℕ}
    (hcl : ∀ C : Finset V, G.IsClique (C : Set V) → C.card ≤ R) :
    2 * G.edgeFinset.card ≤ Fintype.card V * (R - 1) := by
  classical
  rw [← G.sum_degrees_eq_twice_card_edges]
  refine (Finset.sum_le_sum fun v _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
  have hc := hcl _ (isClique_closedNhbd hG v)
  rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    SimpleGraph.card_neighborFinset_eq_degree] at hc; omega

/-- Base case `t = 1`: an interval graph with no `M`-clique or `M`-independent set (`1 ≤ M`) has
at most `(M - 1) ^ 2` vertices. -/
theorem card_le_sq_of_isIntervalGraph_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsIntervalGraph G) {M : ℕ} (hM : 1 ≤ M)
    (hH : HasNoHomogeneous (fun _ : Fin 1 => G) M) : Fintype.card V ≤ (M - 1) ^ 2 := by
  classical
  by_cases hM1 : M = 1
  · subst hM1; refine by_contra fun hpos => ?_
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    exact hH {v} (Finset.card_singleton v) fun _ =>
      Or.inl (by simp only [Finset.coe_singleton, SimpleGraph.isClique_singleton])
  · have hsub : ∀ {S : Finset V},
        (G.IsClique (S : Set V) ∨ G.IsIndepSet (S : Set V)) → S.card ≤ M - 1 := fun {S} hS =>
      by_contra fun hgt => by
        obtain ⟨U, hUS, hUc⟩ := Finset.exists_subset_card_eq (by omega : M ≤ S.card)
        exact hH U hUc fun _ => hS.imp (fun h => h.subset (Finset.coe_subset.mpr hUS))
          (fun h _ ha _ hb => h (hUS ha) (hUS hb))
    obtain ⟨σ, hσ⟩ := interval_left_order hG
    have hpref : ∀ k ≤ Fintype.card V, ∃ c : Fin (Fintype.card V) → Fin (M - 1),
        ∀ a b : Fin (Fintype.card V), a.val < k → b.val < k → G.Adj (σ a) (σ b) → c a ≠ c b := by
      intro k; induction k with
      | zero => exact fun _ => ⟨fun _ => ⟨0, by omega⟩, fun _ _ ha => by omega⟩
      | succ k ih =>
        intro hk; obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hk)
        let j₀ : Fin (Fintype.card V) := ⟨k, hk⟩
        let S := Finset.univ.filter fun i : Fin (Fintype.card V) => i < j₀ ∧ G.Adj (σ i) (σ j₀)
        obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S.image c)
          (t := (Finset.univ : Finset (Fin (M - 1)))) (by
            have hdeg := hσ (fun _ h => hsub (Or.inl h)) j₀
            have : (S.image c).card ≤ S.card := Finset.card_image_le
            rw [Finset.card_univ, Fintype.card_fin]; change S.card ≤ _ at hdeg; omega)
        have hne_j : ∀ x : Fin (Fintype.card V), x.val < k + 1 → x ≠ j₀ →
            G.Adj (σ x) (σ j₀) → c x ≠ col := fun x hx hxj hadj heq => hcol <| heq ▸
          Finset.mem_image_of_mem c (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_of_le_of_ne (by change x.val ≤ k; omega) hxj, hadj⟩)
        refine ⟨Function.update c j₀ col, fun a b ha hb hadj => ?_⟩
        rcases eq_or_ne a j₀ with rfl | haj <;> rcases eq_or_ne b j₀ with rfl | hbj
        · exact (G.loopless.irrefl _ hadj).elim
        · rw [Function.update_self, Function.update_of_ne hbj]
          exact (hne_j b hb hbj hadj.symm).symm
        · rw [Function.update_of_ne haj, Function.update_self]; exact hne_j a ha haj hadj
        · rw [Function.update_of_ne haj, Function.update_of_ne hbj]
          exact hc a b (by have : a.val ≠ k := fun h => haj (Fin.ext h); omega)
            (by have : b.val ≠ k := fun h => hbj (Fin.ext h); omega) hadj
    obtain ⟨c, hc⟩ := hpref (Fintype.card V) le_rfl
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun v : V => c (σ.symm v)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine (Finset.sum_le_sum fun col _ => hsub (Or.inr fun u hu v hv _ hadj =>
      hc (σ.symm u) (σ.symm v) (σ.symm u).isLt (σ.symm v).isLt
        (by simpa only [Equiv.apply_symm_apply] using hadj)
        (((Finset.mem_filter.mp (Finset.mem_coe.mp hu)).right).trans
          ((Finset.mem_filter.mp (Finset.mem_coe.mp hv)).right).symm))).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq])

private lemma sq_card_le_of_union_edges {V : Type*} [Fintype V] {t M : ℕ}
    (G : Fin t → SimpleGraph V) [∀ i, DecidableRel (G i).Adj] (hH : HasNoHomogeneous G M) :
    (Fintype.card V) ^ 2 ≤
      (M - 1) * (2 * (∑ i : Fin t, (G i).edgeFinset.card) + Fintype.card V) := by
  classical
  let H : SimpleGraph V := ⨆ i : Fin t, G i
  refine (sq_card_le_maxIndepCard_mul_two_edges_add_card H).trans (Nat.mul_le_mul ?_
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      ((Finset.card_le_card (Sym2.ind fun _ _ he => by
        obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp (SimpleGraph.mem_edgeFinset.mp he)
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          SimpleGraph.mem_edgeFinset.mpr hi⟩)).trans Finset.card_biUnion_le)) _))
  refine by_contra fun hgt => ?_
  by_cases hM0 : M = 0
  · subst hM0; exact hH ∅ Finset.card_empty fun _ =>
      Or.inl (by simp only [Finset.coe_empty, SimpleGraph.isClique_empty])
  · obtain ⟨S, hS_ind, hS_card⟩ := (maxIndepCard_and_maxCliqueCard_spec H).left
    obtain ⟨U, hUS, hUc⟩ := Finset.exists_subset_card_eq (by omega : M ≤ S.card)
    exact hH U hUc fun i => Or.inr fun _ hu _ hv huv hadj =>
      hS_ind (hUS (Finset.mem_coe.mp hu)) (hUS (Finset.mem_coe.mp hv)) huv
        (SimpleGraph.iSup_adj.mpr ⟨i, hadj⟩)

private lemma card_le_of_edge_sum {V : Type*} [Fintype V] {t M R c : ℕ}
    {G : Fin t → SimpleGraph V} [∀ i, DecidableRel (G i).Adj] (hH : HasNoHomogeneous G M)
    (hsum : 2 * ∑ i : Fin t, (G i).edgeFinset.card ≤ c * (Fintype.card V * (R - 1))) :
    Fintype.card V ≤ (M - 1) * (c * (R - 1) + 1) := by
  by_cases hN : Fintype.card V = 0; · omega
  have hmul : Fintype.card V * Fintype.card V ≤ Fintype.card V * ((M - 1) * (c * (R - 1) + 1)) :=
    by rw [← sq]; exact ((sq_card_le_of_union_edges G hH).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hsum _))).trans_eq (by ring)
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pos_of_ne_zero hN)
private lemma card_le_of_clique_bound_interval {V : Type*} [Fintype V] {t M R : ℕ}
    {G : Fin t → SimpleGraph V} (hG : ∀ i, IsIntervalGraph (G i)) (hH : HasNoHomogeneous G M)
    (hcl : ∀ i (C : Finset V), (G i).IsClique (C : Set V) → C.card ≤ R) :
    Fintype.card V ≤ (M - 1) * (2 * t * (R - 1) + 1) := by
  classical
  exact card_le_of_edge_sum hH ((Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun i _ =>
    card_edgeFinset_le_of_isIntervalGraph (hG i) (hcl i))).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]))

/-! ### 4. Direct factorial bound and exact `sSup` specifications -/

/-- Direct vertex-count bound on `t ≥ 1` interval graphs with no homogeneous `M`-set (`2 ≤ M`). -/
theorem card_le_of_isIntervalGraph_hasNoHomogeneous {V : Type*} [Fintype V] {t M : ℕ}
    (ht : 1 ≤ t) (hM : 2 ≤ M) {G : Fin t → SimpleGraph V}
    (hG : ∀ i, IsIntervalGraph (G i)) (hH : HasNoHomogeneous G M) :
    Fintype.card V ≤ 2 ^ (t - 1) * t.factorial * (M - 1) ^ (t + 1) := by
  induction t generalizing V with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.reduceAdd, Nat.sub_self, pow_zero, Nat.factorial_one, one_mul]
      exact card_le_sq_of_isIntervalGraph_one (hG 0) (by omega)
        (by convert hH using 1; ext i; fin_cases i; rfl)
    | succ k =>
      let R := 2 ^ k * (k + 1).factorial * (M - 1) ^ (k + 2)
      have hRpos : 1 ≤ R := Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ 2 (by omega))
        (Nat.factorial_pos _)) (Nat.one_le_pow _ (M - 1) (by omega))
      have hcl : ∀ i (C : Finset V), (G i).IsClique (C : Set V) → C.card ≤ R := fun i C hC => by
        rw [← card_coe_set C]
        simpa only [Nat.add_sub_cancel] using ih (by omega)
          (G := fun j => (G (i.succAbove j)).induce (C : Set V))
          (fun j => (hG (i.succAbove j)).induce _) (hasNoHomogeneous_induce_clique hH i hC)
      refine ((card_le_of_clique_bound_interval hG hH hcl).trans
        (Nat.mul_le_mul_left _ (mul_pred_add_one_le (by omega) hRpos))).trans_eq ?_
      simp only [R, Nat.add_sub_cancel, pow_succ, Nat.factorial_succ]; ring

private lemma bddAbove_ramsey {t M : ℕ} (ht : 1 ≤ t) (hM : 2 ≤ M) {P : ℕ → Prop}
    (hsub : ∀ N, P N → ∃ G : Fin t → SimpleGraph (Fin N),
      (∀ i, IsIntervalGraph (G i)) ∧ HasNoHomogeneous G M) : BddAbove {N | P N} :=
  ⟨2 ^ (t - 1) * t.factorial * (M - 1) ^ (t + 1), fun N hN => by
    obtain ⟨_, hG, hH⟩ := hsub N hN
    simpa only [Fintype.card_fin] using card_le_of_isIntervalGraph_hasNoHomogeneous ht hM hG hH⟩

theorem le_intervalRamsey_of_witness {t M N : ℕ} (ht : 1 ≤ t) (hM : 2 ≤ M)
    {G : Fin t → SimpleGraph (Fin N)} (hG : ∀ i, IsIntervalGraph (G i))
    (hH : HasNoHomogeneous G M) : N ≤ intervalRamsey t M :=
  le_csSup (bddAbove_ramsey ht hM fun _ => id) ⟨G, hG, hH⟩
theorem card_le_intervalRamsey {V : Type*} [Fintype V] {t M : ℕ} (ht : 1 ≤ t) (hM : 2 ≤ M)
    {G : Fin t → SimpleGraph V} (hG : ∀ i, IsIntervalGraph (G i))
    (hH : HasNoHomogeneous G M) : Fintype.card V ≤ intervalRamsey t M :=
  le_intervalRamsey_of_witness ht hM
    (fun i => isIntervalGraph_of_iso (hG i) (Fintype.equivFin V).symm)
    (hasNoHomogeneous_comap hH (Fintype.equivFin V).symm)
theorem exists_intervalRamsey_witness {t M : ℕ} (ht : 1 ≤ t) (hM : 2 ≤ M) :
    ∃ G : Fin t → SimpleGraph (Fin (intervalRamsey t M)),
      (∀ i, IsIntervalGraph (G i)) ∧ HasNoHomogeneous G M :=
  Nat.sSup_mem (s := {N | ∃ _ : Fin t → SimpleGraph (Fin N), _})
    ⟨1, fun _ => ⊥, fun _ => isClusterGraph_bot.isIntervalGraph, hasNoHomogeneous_finOne hM _⟩
    (bddAbove_ramsey ht hM fun _ => id)

theorem le_unitIntervalRamsey_of_witness {t M N : ℕ} (ht : 1 ≤ t) (hM : 2 ≤ M)
    {G : Fin t → SimpleGraph (Fin N)} (hG : ∀ i, IsUnitIntervalGraph (G i))
    (hH : HasNoHomogeneous G M) : N ≤ unitIntervalRamsey t M :=
  le_csSup (bddAbove_ramsey ht hM fun _ ⟨G, hG, hH⟩ => ⟨G, fun i => (hG i).isIntervalGraph, hH⟩)
    ⟨G, hG, hH⟩
theorem card_le_unitIntervalRamsey {V : Type*} [Fintype V] {t M : ℕ} (ht : 1 ≤ t) (hM : 2 ≤ M)
    {G : Fin t → SimpleGraph V} (hG : ∀ i, IsUnitIntervalGraph (G i))
    (hH : HasNoHomogeneous G M) : Fintype.card V ≤ unitIntervalRamsey t M :=
  le_unitIntervalRamsey_of_witness ht hM
    (fun i => isUnitIntervalGraph_of_iso (hG i) (Fintype.equivFin V).symm)
    (hasNoHomogeneous_comap hH (Fintype.equivFin V).symm)
theorem exists_unitIntervalRamsey_witness {t M : ℕ} (ht : 1 ≤ t) (hM : 2 ≤ M) :
    ∃ G : Fin t → SimpleGraph (Fin (unitIntervalRamsey t M)),
      (∀ i, IsUnitIntervalGraph (G i)) ∧ HasNoHomogeneous G M :=
  Nat.sSup_mem (s := {N | ∃ _ : Fin t → SimpleGraph (Fin N), _})
    ⟨1, fun _ => ⊥, fun _ => isClusterGraph_bot.isUnitIntervalGraph, hasNoHomogeneous_finOne hM _⟩
    (bddAbove_ramsey ht hM fun _ ⟨G, hG, hH⟩ => ⟨G, fun i => (hG i).isIntervalGraph, hH⟩)

theorem le_clusterRamsey_of_witness {t M N : ℕ} (ht : 1 ≤ t) (hM : 2 ≤ M)
    {G : Fin t → SimpleGraph (Fin N)} (hG : ∀ i, IsClusterGraph (G i))
    (hH : HasNoHomogeneous G M) : N ≤ clusterRamsey t M :=
  le_csSup (bddAbove_ramsey ht hM fun _ ⟨G, hG, hH⟩ => ⟨G, fun i => (hG i).isIntervalGraph, hH⟩)
    ⟨G, hG, hH⟩
theorem card_le_clusterRamsey {V : Type*} [Fintype V] {t M : ℕ} (ht : 1 ≤ t) (hM : 2 ≤ M)
    {G : Fin t → SimpleGraph V} (hG : ∀ i, IsClusterGraph (G i))
    (hH : HasNoHomogeneous G M) : Fintype.card V ≤ clusterRamsey t M :=
  le_clusterRamsey_of_witness ht hM
    (fun i => isClusterGraph_of_iso (hG i) (Fintype.equivFin V).symm)
    (hasNoHomogeneous_comap hH (Fintype.equivFin V).symm)
theorem exists_clusterRamsey_witness {t M : ℕ} (ht : 1 ≤ t) (hM : 2 ≤ M) :
    ∃ G : Fin t → SimpleGraph (Fin (clusterRamsey t M)),
      (∀ i, IsClusterGraph (G i)) ∧ HasNoHomogeneous G M :=
  Nat.sSup_mem (s := {N | ∃ _ : Fin t → SimpleGraph (Fin N), _})
    ⟨1, fun _ => ⊥, fun _ => isClusterGraph_bot, hasNoHomogeneous_finOne hM _⟩
    (bddAbove_ramsey ht hM fun _ ⟨G, hG, hH⟩ => ⟨G, fun i => (hG i).isIntervalGraph, hH⟩)

theorem le_clusterIntervalRamsey_of_witness {M N : ℕ} (hM : 2 ≤ M)
    {G₁ G₂ : SimpleGraph (Fin N)} (h1 : IsClusterGraph G₁) (h2 : IsIntervalGraph G₂)
    (hH : HasNoHomogeneous ![G₁, G₂] M) : N ≤ clusterIntervalRamsey M :=
  le_csSup (bddAbove_ramsey (t := 2) (by omega) hM fun _ ⟨G₁, G₂, h1, h2, hH⟩ =>
    ⟨![G₁, G₂], fun i => by fin_cases i <;> [exact h1.isIntervalGraph; exact h2], hH⟩)
    ⟨G₁, G₂, h1, h2, hH⟩
theorem card_le_clusterIntervalRamsey {V : Type*} [Fintype V] {M : ℕ} (hM : 2 ≤ M)
    {G₁ G₂ : SimpleGraph V} (h1 : IsClusterGraph G₁) (h2 : IsIntervalGraph G₂)
    (hH : HasNoHomogeneous ![G₁, G₂] M) : Fintype.card V ≤ clusterIntervalRamsey M :=
  let e := (Fintype.equivFin V).symm
  le_clusterIntervalRamsey_of_witness hM (isClusterGraph_of_iso h1 e) (isIntervalGraph_of_iso h2 e)
    (by convert hasNoHomogeneous_comap hH e using 1; ext i; fin_cases i <;> rfl)
theorem exists_clusterIntervalRamsey_witness {M : ℕ} (hM : 2 ≤ M) :
    ∃ (G₁ G₂ : SimpleGraph (Fin (clusterIntervalRamsey M))),
      IsClusterGraph G₁ ∧ IsIntervalGraph G₂ ∧ HasNoHomogeneous ![G₁, G₂] M :=
  Nat.sSup_mem (s := {N | ∃ G₁ G₂ : SimpleGraph (Fin N), _})
    ⟨1, ⊥, ⊥, isClusterGraph_bot, isClusterGraph_bot.isIntervalGraph, hasNoHomogeneous_finOne hM _⟩
    (bddAbove_ramsey (t := 2) (by omega) hM fun _ ⟨G₁, G₂, h1, h2, hH⟩ =>
      ⟨![G₁, G₂], fun i => by fin_cases i <;> [exact h1.isIntervalGraph; exact h2], hH⟩)

/-! ### 5. Hierarchy, grid lower bound, base cases, and recurrences -/

theorem clusterRamsey_le_unitIntervalRamsey {t M : ℕ} (ht : 1 ≤ t) (hM : 2 ≤ M) :
    clusterRamsey t M ≤ unitIntervalRamsey t M :=
  let ⟨_, hG, hH⟩ := exists_clusterRamsey_witness ht hM
  le_unitIntervalRamsey_of_witness ht hM (fun i => (hG i).isUnitIntervalGraph) hH
theorem unitIntervalRamsey_le_intervalRamsey {t M : ℕ} (ht : 1 ≤ t) (hM : 2 ≤ M) :
    unitIntervalRamsey t M ≤ intervalRamsey t M :=
  let ⟨_, hG, hH⟩ := exists_unitIntervalRamsey_witness ht hM
  le_intervalRamsey_of_witness ht hM (fun i => (hG i).isIntervalGraph) hH

/-- Grid lower bound `(M - 1) ^ (t + 1) ≤ clusterRamsey t M`. -/
theorem pow_le_clusterRamsey {t M : ℕ} (ht : 1 ≤ t) (hM : 2 ≤ M) :
    (M - 1) ^ (t + 1) ≤ clusterRamsey t M := by
  let V := Fin (t + 1) → Fin (M - 1)
  let G : Fin t → SimpleGraph V := fun i =>
    { Adj := fun u v => u ≠ v ∧ u i.castSucc = v i.castSucc
      symm := ⟨fun _ _ ⟨hne, heq⟩ => ⟨hne.symm, heq.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hle_fin : ∀ (U : Finset V) (f : V → Fin (M - 1)), Set.InjOn f (U : Set V) →
      U.card ≤ M - 1 := fun U f hinj => (Finset.card_image_of_injOn hinj).symm.trans_le
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
  have hH : HasNoHomogeneous G M := fun U hUcard hhom => by
    have hall : ∀ i : Fin t, (G i).IsClique (U : Set V) := fun i => (hhom i).elim id fun hind =>
      False.elim <| by
        have := hle_fin U (fun u => u i.castSucc) fun _ hu _ hv h =>
          by_contra fun hne => hind hu hv hne ⟨hne, h⟩
        omega
    have := hle_fin U (fun u => u (Fin.last t)) fun u hu v hv hlast => by_contra fun hne =>
      hne <| funext fun k => Fin.lastCases hlast (fun i => (hall i hu hv hne).right) k
    omega
  simpa only [V, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ] using
    card_le_clusterRamsey ht hM (G := G)
      (fun _ _ _ _ h1 h2 hne => ⟨hne, h1.right.trans h2.right⟩) hH

theorem intervalRamsey_one (M : ℕ) (hM : 2 ≤ M) : intervalRamsey 1 M = (M - 1) ^ 2 := by
  refine le_antisymm ?_ ((pow_le_clusterRamsey (t := 1) (by omega) hM).trans
    ((clusterRamsey_le_unitIntervalRamsey (by omega) hM).trans
      (unitIntervalRamsey_le_intervalRamsey (by omega) hM)))
  obtain ⟨G, hG, hH⟩ := exists_intervalRamsey_witness (t := 1) (by omega) hM
  simpa only [Fintype.card_fin] using card_le_sq_of_isIntervalGraph_one (hG 0) (by omega)
    (by convert hH using 1; ext i; fin_cases i; rfl)
theorem clusterRamsey_one (M : ℕ) (hM : 2 ≤ M) : clusterRamsey 1 M = (M - 1) ^ 2 :=
  le_antisymm ((clusterRamsey_le_unitIntervalRamsey (by omega) hM).trans
    ((unitIntervalRamsey_le_intervalRamsey (by omega) hM).trans_eq (intervalRamsey_one M hM)))
    (pow_le_clusterRamsey (t := 1) (by omega) hM)

theorem intervalRamsey_two_right {t : ℕ} (ht : 1 ≤ t) : intervalRamsey t 2 = 1 := by
  refine le_antisymm ?_ (le_intervalRamsey_of_witness ht (by omega)
    (G := fun _ : Fin t => (⊥ : SimpleGraph (Fin 1)))
    (fun _ => isClusterGraph_bot.isIntervalGraph) (hasNoHomogeneous_finOne (by omega) _))
  obtain ⟨G, _, hH⟩ := exists_intervalRamsey_witness ht (M := 2) (by omega)
  by_contra hgt
  let u : Fin (intervalRamsey t 2) := ⟨0, by omega⟩
  let v : Fin (intervalRamsey t 2) := ⟨1, by omega⟩
  have huv : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp only [u, v] at this; omega
  refine hH {u, v} (Finset.card_pair huv) fun i => ?_
  by_cases hadj : (G i).Adj u v
  · exact Or.inl (by simpa only [Finset.coe_insert, Finset.coe_singleton,
      SimpleGraph.isClique_pair] using fun _ => hadj)
  · refine Or.inr ?_; rw [Finset.coe_insert, Finset.coe_singleton]
    exact Set.pairwise_pair.mpr fun _ => ⟨hadj, fun h => hadj h.symm⟩

theorem intervalRamsey_recurrence {t M : ℕ} (ht : 2 ≤ t) (hM : 2 ≤ M) :
    intervalRamsey t M ≤ (M - 1) * (2 * t * (intervalRamsey (t - 1) M - 1) + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  obtain ⟨G, hG, hH⟩ := exists_intervalRamsey_witness (t := k + 1) (by omega) hM
  simpa only [Fintype.card_fin, Nat.add_sub_cancel] using card_le_of_clique_bound_interval hG hH
    fun i C hC => (card_coe_set C).symm.trans_le <| card_le_intervalRamsey (t := k) (by omega) hM
      (fun j => (hG (i.succAbove j)).induce (C : Set _)) (hasNoHomogeneous_induce_clique hH i hC)
theorem clusterRamsey_recurrence {t M : ℕ} (ht : 2 ≤ t) (hM : 2 ≤ M) :
    clusterRamsey t M ≤ (M - 1) * (t * (clusterRamsey (t - 1) M - 1) + 1) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  obtain ⟨G, hG, hH⟩ := exists_clusterRamsey_witness (t := k + 1) (by omega) hM
  have hsum : 2 * ∑ i : Fin (k + 1), (G i).edgeFinset.card ≤
      (k + 1) * (Fintype.card (Fin (clusterRamsey (k + 1) M)) * (clusterRamsey k M - 1)) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ => two_mul_card_edgeFinset_le_of_isClusterGraph (hG i)
      fun C hC => (card_coe_set C).symm.trans_le <| card_le_clusterRamsey (t := k) (by omega) hM
        (fun j => (hG (i.succAbove j)).induce _)
        (hasNoHomogeneous_induce_clique hH i hC)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  simpa only [Fintype.card_fin, Nat.add_sub_cancel] using card_le_of_edge_sum hH hsum

theorem intervalRamsey_le_factorial {t M : ℕ} (ht : 1 ≤ t) (hM : 2 ≤ M) :
    intervalRamsey t M ≤ 2 ^ (t - 1) * t.factorial * (M - 1) ^ (t + 1) :=
  let ⟨_, hG, hH⟩ := exists_intervalRamsey_witness ht hM
  by simpa only [Fintype.card_fin] using card_le_of_isIntervalGraph_hasNoHomogeneous ht hM hG hH
theorem clusterRamsey_le_factorial {t M : ℕ} (ht : 1 ≤ t) (hM : 2 ≤ M) :
    clusterRamsey t M ≤ t.factorial * (M - 1) ^ (t + 1) := by
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.reduceAdd, Nat.factorial_one, one_mul]; exact le_of_eq (clusterRamsey_one M hM)
    | succ k =>
      have hpos : 1 ≤ clusterRamsey (k + 1) M := (Nat.one_le_pow _ (M - 1) (by omega)).trans
        (pow_le_clusterRamsey (t := k + 1) (by omega) hM)
      refine ((clusterRamsey_recurrence (t := k + 2) (by omega) hM).trans
        ((Nat.mul_le_mul_left _ (mul_pred_add_one_le (by omega) hpos)).trans
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (ih (by omega)))))).trans_eq ?_
      simp only [Nat.factorial_succ, pow_succ]; ring

/-! ### 6. Exact `t = 2` cluster Ramsey via Kőnig's theorem and sharp `t = 2` bounds -/

/-- Exact value `clusterRamsey 2 M = (M - 1) ^ 3`, via Kőnig's theorem. -/
theorem clusterRamsey_two {M : ℕ} (hM : 2 ≤ M) : clusterRamsey 2 M = (M - 1) ^ 3 := by
  classical
  refine le_antisymm ?_ (pow_le_clusterRamsey (t := 2) (by omega) hM)
  obtain ⟨G, hG, hH⟩ := exists_clusterRamsey_witness (t := 2) (by omega) hM
  let V := Fin (clusterRamsey 2 M)
  let cl : Fin 2 → V → Finset V := fun i v => insert v ((G i).neighborFinset v)
  let L := {A : Finset V // A ∈ Finset.univ.image (cl 0)}
  let R := {B : Finset V // B ∈ Finset.univ.image (cl 1)}
  obtain ⟨Mat, Cov, hMat, hCov, hEq⟩ :=
    Cslib.Algorithms.Lean.MaxFlow.exists_maxMatching_eq_minVertexCover
      (fun p : L × R => decide (∃ v : V, cl 0 v = p.fst.val ∧ cl 1 v = p.snd.val))
  have hMat_le : Mat.card ≤ M - 1 := by
    choose f hf0 hf1 using fun e : {p : L × R // p ∈ Mat} =>
      of_decide_eq_true (hMat.left.left e.val e.property)
    have hf_inj : Function.Injective f := fun e₁ e₂ heq => Subtype.ext (Prod.ext
      (Subtype.ext ((hf0 e₁).symm.trans (heq ▸ hf0 e₂)))
      (Subtype.ext ((hf1 e₁).symm.trans (heq ▸ hf1 e₂))))
    have hSind : ∀ i : Fin 2, (G i).IsIndepSet ((Mat.attach.image f : Finset V) : Set V) := by
      intro i _ hu _ hv huv hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨e₂, _, rfl⟩
      have hene : e₁.val ≠ e₂.val := fun h => huv (congrArg f (Subtype.ext h))
      fin_cases i
      · have h1 : e₁.val.fst = e₂.val.fst := Subtype.ext ((hf0 e₁).symm.trans
          (((cluster_closedNhbd_eq_iff (hG 0) _ _).mpr (Or.inr hadj)).trans (hf0 e₂)))
        exact hene (Prod.ext h1 (hMat.left.right.left _ _ _ e₁.property (h1 ▸ e₂.property)))
      · have h2 : e₁.val.snd = e₂.val.snd := Subtype.ext ((hf1 e₁).symm.trans
          (((cluster_closedNhbd_eq_iff (hG 1) _ _).mpr (Or.inr hadj)).trans (hf1 e₂)))
        exact hene (Prod.ext (hMat.left.right.right _ _ _ e₁.property (h2 ▸ e₂.property)) h2)
    by_contra hgt
    have hcard : (Mat.attach.image f).card = Mat.card := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach]
    obtain ⟨U, hUS, hUc⟩ := Finset.exists_subset_card_eq (by omega : M ≤ (Mat.attach.image f).card)
    exact hH U hUc fun i => Or.inr fun _ ha _ hb => hSind i (hUS ha) (hUS hb)
  have hbi_le : ∀ (i : Fin 2) (K : Finset {A : Finset V // A ∈ Finset.univ.image (cl i)}),
      (K.biUnion Subtype.val).card ≤ K.card * (M - 1) ^ 2 := fun i K =>
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => by
      rcases Finset.mem_image.mp a.property with ⟨v, _, hv⟩
      rw [← hv, ← card_coe_set (cl i v)]
      exact card_le_sq_of_isIntervalGraph_one ((hG (i.succAbove 0)).isIntervalGraph.induce _)
        (by omega)
        (hasNoHomogeneous_induce_clique_fin2 hH i (isClique_closedNhbd (hG i) v)))).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
  have hcov : (Finset.univ : Finset V) ⊆
      (Cov.left.biUnion Subtype.val) ∪ (Cov.right.biUnion Subtype.val) := fun v _ => by
    let a : L := ⟨cl 0 v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
    let b : R := ⟨cl 1 v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
    rcases hCov.left a b (decide_eq_true ⟨v, rfl, rfl⟩) with ha | hb
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_insert_self v _⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_insert_self v _⟩)
  have hle : clusterRamsey 2 M ≤ (Cov.left.card + Cov.right.card) * (M - 1) ^ 2 := by
    rw [Nat.add_mul, ← Fintype.card_fin (clusterRamsey 2 M), ← Finset.card_univ]
    exact ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add (hbi_le 0 Cov.left) (hbi_le 1 Cov.right))
  exact (hle.trans_eq (congrArg (· * _) hEq.symm)).trans
    ((Nat.mul_le_mul_right _ hMat_le).trans_eq (by ring))

private lemma pair_quad_step {N M k c : ℕ} {G₁ G₂ : SimpleGraph (Fin N)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hH : HasNoHomogeneous ![G₁, G₂] M)
    (hsum : 2 * (G₁.edgeFinset.card + G₂.edgeFinset.card) +
        k * ((M - 1) ^ 2 * ((M - 1) ^ 2 - 1)) ≤ c * N * ((M - 1) ^ 2 - 1)) :
    N ^ 2 + k * (M - 1) * ((M - 1) ^ 2 * ((M - 1) ^ 2 - 1)) ≤
      (M - 1) * (c * N * ((M - 1) ^ 2 - 1) + N) := by
  let _ : ∀ i : Fin 2, DecidableRel (![G₁, G₂] i).Adj := fun i =>
    match i with | ⟨0, _⟩ => ‹DecidableRel G₁.Adj› | ⟨1, _⟩ => ‹DecidableRel G₂.Adj›
  have hsq := sq_card_le_of_union_edges ![G₁, G₂] hH
  simp only [Fintype.card_fin, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
  have hrew : (M - 1) * (2 * (G₁.edgeFinset.card + G₂.edgeFinset.card) + N) +
      k * (M - 1) * ((M - 1) ^ 2 * ((M - 1) ^ 2 - 1)) =
      (M - 1) * (2 * (G₁.edgeFinset.card + G₂.edgeFinset.card) +
        k * ((M - 1) ^ 2 * ((M - 1) ^ 2 - 1)) + N) := by ring
  exact ((Nat.add_le_add_right hsq _).trans_eq hrew).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hsum _))
private lemma clique_le_sq_of_pair {V : Type*} {M : ℕ} (hM : 2 ≤ M)
    {G₁ G₂ : SimpleGraph V} (h1 : IsIntervalGraph G₁) (h2 : IsIntervalGraph G₂)
    (hH : HasNoHomogeneous ![G₁, G₂] M) :
    (∀ C : Finset V, G₁.IsClique (C : Set V) → C.card ≤ (M - 1) ^ 2) ∧
    (∀ C : Finset V, G₂.IsClique (C : Set V) → C.card ≤ (M - 1) ^ 2) :=
  ⟨fun C hC => (card_coe_set C).symm.trans_le <| card_le_sq_of_isIntervalGraph_one
      (h2.induce _) (by omega) (hasNoHomogeneous_induce_clique_fin2 hH (0 : Fin 2) hC),
   fun C hC => (card_coe_set C).symm.trans_le <| card_le_sq_of_isIntervalGraph_one
      (h1.induce _) (by omega) (hasNoHomogeneous_induce_clique_fin2 hH (1 : Fin 2) hC)⟩
private lemma clusterInterval_quad_bound {M : ℕ} (hM : 2 ≤ M)
    (hRN : (M - 1) ^ 2 ≤ clusterIntervalRamsey M) :
    (clusterIntervalRamsey M) ^ 2 + (M - 1) * ((M - 1) ^ 2 * ((M - 1) ^ 2 - 1)) ≤
      (M - 1) * (3 * clusterIntervalRamsey M * ((M - 1) ^ 2 - 1) + clusterIntervalRamsey M) := by
  classical
  obtain ⟨G₁, G₂, h1, h2, hH⟩ := exists_clusterIntervalRamsey_witness hM
  obtain ⟨hcl1, hcl2⟩ := clique_le_sq_of_pair hM h1.isIntervalGraph h2 hH
  have he1 := two_mul_card_edgeFinset_le_of_isClusterGraph h1 hcl1
  have he2 := two_mul_card_edgeFinset_add_le_of_isIntervalGraph h2
    (by simpa only [Fintype.card_fin]) hcl2
  simp only [Fintype.card_fin] at he1 he2
  simpa only [one_mul] using pair_quad_step (k := 1) (c := 3) hH (by nlinarith)
private lemma intervalRamsey_two_quad_bound {M : ℕ} (hM : 2 ≤ M)
    (hRN : (M - 1) ^ 2 ≤ intervalRamsey 2 M) :
    (intervalRamsey 2 M) ^ 2 + 2 * (M - 1) * ((M - 1) ^ 2 * ((M - 1) ^ 2 - 1)) ≤
      (M - 1) * (4 * intervalRamsey 2 M * ((M - 1) ^ 2 - 1) + intervalRamsey 2 M) := by
  classical
  obtain ⟨G, hG, hH⟩ := exists_intervalRamsey_witness (t := 2) (by omega) hM
  have hH' : HasNoHomogeneous ![G 0, G 1] M := by convert hH using 1; ext i; fin_cases i <;> rfl
  obtain ⟨hcl1, hcl2⟩ := clique_le_sq_of_pair hM (hG 0) (hG 1) hH'
  have he1 := two_mul_card_edgeFinset_add_le_of_isIntervalGraph (hG 0)
    (by simpa only [Fintype.card_fin]) hcl1
  have he2 := two_mul_card_edgeFinset_add_le_of_isIntervalGraph (hG 1)
    (by simpa only [Fintype.card_fin]) hcl2
  simp only [Fintype.card_fin] at he1 he2
  exact pair_quad_step (k := 2) (c := 4) hH' (by nlinarith)
private lemma le_of_quad_bound {N m c : ℕ} (hm : 1 ≤ m) (hc : 2 ≤ c)
    (hquad : m ^ 2 ≤ N → N ^ 2 ≤ m * (c * N * (m ^ 2 - 1) + N)) :
    N ≤ c * m ^ 3 - (c - 1) * m := by
  have h1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
  have h2 : (c - 1) * m ≤ c * m ^ 3 := Nat.mul_le_mul (Nat.sub_le c 1) (by nlinarith : m ≤ m ^ 3)
  by_cases hRN : m ^ 2 ≤ N
  · have hmul : N * N ≤ N * (m * (c * (m ^ 2 - 1) + 1)) := by
      rw [← sq]; exact (hquad hRN).trans_eq (by ring)
    exact (Nat.le_of_mul_le_mul_left hmul (lt_of_lt_of_le (by positivity) hRN)).trans_eq
      (by zify [h1, h2, (by omega : 1 ≤ c)]; ring)
  · refine le_trans (by omega : N ≤ m ^ 2) ?_
    zify [h2, (by omega : 1 ≤ c)]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ m by positivity)
      (show (0 : ℤ) ≤ m - 1 by omega)) (show (0 : ℤ) ≤ c * m + c - 1 by nlinarith)]

theorem clusterIntervalRamsey_le {M : ℕ} (hM : 2 ≤ M) :
    clusterIntervalRamsey M ≤ 3 * (M - 1) ^ 3 - 2 * (M - 1) :=
  le_of_quad_bound (c := 3) (by omega) (by omega) fun hRN =>
    Nat.le_trans (Nat.le_add_right _ _) (clusterInterval_quad_bound hM hRN)
theorem intervalRamsey_two_le {M : ℕ} (hM : 2 ≤ M) :
    intervalRamsey 2 M ≤ 4 * (M - 1) ^ 3 - 3 * (M - 1) :=
  le_of_quad_bound (c := 4) (by omega) (by omega) fun hRN =>
    Nat.le_trans (Nat.le_add_right _ _) (intervalRamsey_two_quad_bound hM hRN)

theorem clusterIntervalRamsey_three_le : clusterIntervalRamsey 3 ≤ 18 := by
  by_cases hRN : 4 ≤ clusterIntervalRamsey 3
  · have hq := clusterInterval_quad_bound (M := 3) (by omega) hRN; norm_num at hq; nlinarith
  · omega
theorem intervalRamsey_two_three_le : intervalRamsey 2 3 ≤ 24 := by
  by_cases hRN : 4 ≤ intervalRamsey 2 3
  · have hq := intervalRamsey_two_quad_bound (M := 3) (by omega) hRN; norm_num at hq; nlinarith
  · omega

end Cslib.BranchingPrograms.BoundedGenBarrington
