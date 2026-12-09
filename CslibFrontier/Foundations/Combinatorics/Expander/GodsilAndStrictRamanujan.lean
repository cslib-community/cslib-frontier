/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.InterlacingFamilies
public import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava
public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Polynomial

/-!
# Godsil Path Trees, Heilmann–Lieb Real-Rootedness, and Strict Bipartite Ramanujan `2`-Lifts

This module establishes C. D. Godsil's path-tree divisibility theory for matching polynomials,
the full Heilmann–Lieb real-rootedness and strict `|r| < 2 √(d - 1)` root-confinement theorem,
the regularity-free Marcus–Spielman–Srivastava edge-signing interlacing family, and the existence
of infinite families of connected `d`-regular strictly Ramanujan (`< 2 √(d - 1)`) bipartite graphs:

1. **Computable Godsil path tree (`godsilPathTree`) and forest matching polynomials:**
   Constructs the finite simple-path tree `godsilPathTree G u` rooted at `[u]`, proves acyclicity
   and maximum-degree preservation (`godsilPathTree_isAcyclic_and_degree_le`), proves Sachs'
   forest identity (`matchingPoly_eq_charpoly_of_isAcyclic`),
   and proves strict `|r| < 2 √(d - 1)` confinement for all forest eigenvalues (`2 ≤ d`,
   `abs_lt_two_mul_sqrt_of_isAcyclic`).
2. **Godsil's ratio identity, connected divisibility, and Heilmann–Lieb interlacing:**
   Proves the polynomial identity
   `matchingPoly G * matchingPoly (T_u \ {[u]}) = matchingPoly (G \ {u}) * matchingPoly T_u`
   and connected divisibility `matchingPoly G ∣ matchingPoly T_u`
   (`godsil_matchingPoly_mul_eq_and_dvd`), deducing real-rootedness, vertex-deletion interlacing
   (`matchingPoly_isRealRooted_and_interlaces`), and strict `|r| < 2 √(d - 1)` confinement on all
   finite graphs of maximum degree at most `d` (`abs_lt_two_mul_sqrt_of_mem_roots_matchingPoly`).
3. **Regularity-free signing interlacing family and strict `< 2 √(d - 1)` Ramanujan `2`-lifts:**
   Proves without any regularity assumption that uniform edge signings form an interlacing family
   (`signedAdj_charpoly_isInterlacingFamily`), extracts a signing with all eigenvalues strictly
   below `2 √(d - 1)` (and strictly inside `(-2 √(d - 1), 2 √(d - 1))` when bipartite,
   `exists_signing_charpoly_roots_lt`), and constructs infinite families of connected `d`-regular
   bipartite graphs satisfying `IsStrictRamanujanBipartite G d` (`3 ≤ d`,
   `exists_strict_bipartite_ramanujan_family`).

## Main definitions

* `Cslib.InterlacingFamilies.extendSimplePaths`, `pathTreeFinset`, `godsilPathTree`
* `Cslib.InterlacingFamilies.IsStrictRamanujanBipartite`

## Main results

* `Cslib.InterlacingFamilies.godsilPathTree_isAcyclic_and_degree_le`
* `Cslib.InterlacingFamilies.matchingPoly_eq_charpoly_of_isAcyclic`
* `Cslib.InterlacingFamilies.abs_lt_two_mul_sqrt_of_isAcyclic`
* `Cslib.InterlacingFamilies.godsil_matchingPoly_mul_eq_and_dvd`
* `Cslib.InterlacingFamilies.matchingPoly_isRealRooted_and_interlaces`
* `Cslib.InterlacingFamilies.abs_lt_two_mul_sqrt_of_mem_roots_matchingPoly`
* `Cslib.InterlacingFamilies.signedAdj_charpoly_isInterlacingFamily`
* `Cslib.InterlacingFamilies.exists_signing_charpoly_roots_lt`
* `Cslib.InterlacingFamilies.exists_strict_bipartite_ramanujan_family`

## References

* H. Sachs, *Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem
  charakteristischen Polynom*, Publ. Math. Debrecen 11, 119–134, 1964.
* [O. J. Heilmann and E. H. Lieb, *Theory of Monomer-Dimer Systems*][HeilmannLieb1972]
* C. D. Godsil, *Matchings and walks in graphs*, J. Graph Theory 5(3), 285–297, 1981.
* [C. D. Godsil and I. Gutman, *On the Theory of the Matching Polynomial*][GodsilGutman1981]
* [A. W. Marcus, D. A. Spielman, and N. Srivastava, *Interlacing Families I: Bipartite Ramanujan
  Graphs of All Degrees*][MarcusSpielmanSrivastava2015]
-/

public section

namespace Cslib.InterlacingFamilies

open Finset Matrix Polynomial
open scoped BigOperators

private theorem image_map_mem_matchingsFinset_gsr {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (f : V₁ → V₂) (hf_inj : Function.Injective f)
    (hf_adj : ∀ {a b}, G₁.Adj a b → G₂.Adj (f a) (f b))
    {M : Finset (Sym2 V₁)} (hM : M ∈ Cslib.Ramanujan.matchingsFinset G₁) :
    M.image (Sym2.map f) ∈ Cslib.Ramanujan.matchingsFinset G₂ := by
  obtain ⟨hsub, hdisj⟩ := (Cslib.Ramanujan.mem_matchingsFinset G₁).mp hM
  refine (Cslib.Ramanujan.mem_matchingsFinset G₂).mpr ⟨?_, ?_⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    have hadj := SimpleGraph.mem_edgeFinset.mp (hsub he')
    rw [← Sym2.mk_fst_out_snd_out e'] at hadj ⊢
    exact SimpleGraph.mem_edgeFinset.mpr (hf_adj hadj)
  · intro e₁ he₁ e₂ he₂ hne w ⟨hw1, hw2⟩
    obtain ⟨e₁', he₁', rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨e₂', he₂', rfl⟩ := Finset.mem_image.mp he₂
    obtain ⟨w₁, hw₁, rfl⟩ := Sym2.mem_map.mp hw1
    obtain ⟨w₂, hw₂, hw2eq⟩ := Sym2.mem_map.mp hw2
    have hw12 : w₁ = w₂ := hf_inj hw2eq.symm
    subst hw12
    exact hdisj _ he₁' _ he₂' (fun h => hne (congrArg (Sym2.map f) h)) w₁ ⟨hw₁, hw₂⟩


/-! ### Section 1: Computable Godsil Path Tree `T_u(G)` -/

/-- Computable one-step simple-path extension in `G`. -/
@[expose] def extendSimplePaths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset (List V)) : Finset (List V) :=
  S ∪ S.biUnion fun l =>
    match l.getLast? with
    | none => ∅
    | some x => (univ.filter fun y => G.Adj x y ∧ y ∉ l).image fun y => l ++ [y]

/-- Vertex finset of simple `G`-paths starting at `u`. -/
@[expose] def pathTreeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset (List V) :=
  (extendSimplePaths G)^[Fintype.card V] {[u]}

/-- Rooted Godsil path tree `T_u(G)` on `pathTreeFinset G u` (Godsil 1981, Section 2). -/
@[expose] def godsilPathTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    SimpleGraph (pathTreeFinset G u) where
  Adj p q := (p.val.length + 1 = q.val.length ∧ p.val <+: q.val) ∨
             (q.val.length + 1 = p.val.length ∧ q.val <+: p.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨hl, _⟩ | ⟨hl, _⟩ <;> omega⟩

instance instDecidableRelGodsilPathTreeAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    DecidableRel (godsilPathTree G u).Adj := fun p q =>
  inferInstanceAs (Decidable ((p.val.length + 1 = q.val.length ∧ p.val <+: q.val) ∨
    (q.val.length + 1 = p.val.length ∧ q.val <+: p.val)))

section PathTreeStructure

/-- Inductive characterization of simple `G`-paths starting at `u`. -/
private inductive IsSimplePathFrom {V : Type*} (G : SimpleGraph V) (u : V) : List V → Prop
  | base : IsSimplePathFrom G u [u]
  | snoc {l : List V} {x y : V} :
      IsSimplePathFrom G u l → l.getLast? = some x → G.Adj x y → y ∉ l →
        IsSimplePathFrom G u (l ++ [y])

private theorem IsSimplePathFrom.ne_nil {V : Type*} {G : SimpleGraph V} {u : V} {l : List V}
    (h : IsSimplePathFrom G u l) : l ≠ [] := by
  cases h <;> simp

private theorem IsSimplePathFrom.length_pos {V : Type*} {G : SimpleGraph V} {u : V} {l : List V}
    (h : IsSimplePathFrom G u l) : 1 ≤ l.length :=
  List.length_pos_iff.mpr h.ne_nil

private theorem IsSimplePathFrom.nodup {V : Type*} {G : SimpleGraph V} {u : V} {l : List V}
    (h : IsSimplePathFrom G u l) : l.Nodup := by
  induction h with
  | base => exact List.nodup_singleton u
  | snoc _ _ _ hnot ih =>
    exact List.nodup_append.mpr ⟨ih, List.nodup_singleton _, fun a ha b hb hab => by
      rw [List.mem_singleton.mp hb] at hab
      exact hnot (hab ▸ ha)⟩

private theorem IsSimplePathFrom.length_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u : V} {l : List V} (h : IsSimplePathFrom G u l) :
    l.length ≤ Fintype.card V := by
  classical
  rw [← List.toFinset_card_of_nodup h.nodup]
  exact Finset.card_le_univ l.toFinset

private theorem mem_iterate_extendSimplePaths_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ∀ (k : ℕ) (l : List V),
      l ∈ (extendSimplePaths G)^[k] {[u]} ↔ IsSimplePathFrom G u l ∧ l.length ≤ k + 1 := by
  intro k
  induction k with
  | zero =>
    intro l
    simp only [Function.iterate_zero, id_eq, mem_singleton, zero_add]
    constructor
    · rintro rfl; exact ⟨.base, le_rfl⟩
    · rintro ⟨hp, hlen⟩
      cases hp with
      | base => rfl
      | snoc hp' _ _ _ =>
        have := hp'.length_pos
        simp only [List.length_append, List.length_singleton] at hlen
        omega
  | succ k ih =>
    intro l
    rw [Function.iterate_succ_apply', extendSimplePaths, mem_union, mem_biUnion]
    constructor
    · rintro (hmem | ⟨l', hl', hstep⟩)
      · obtain ⟨hp, hlen⟩ := (ih l).mp hmem
        exact ⟨hp, by omega⟩
      · obtain ⟨hp', hlen'⟩ := (ih l').mp hl'
        cases hlast : l'.getLast? with
        | none => simp [hlast] at hstep
        | some x =>
          simp only [hlast, mem_image, mem_filter, mem_univ, true_and] at hstep
          obtain ⟨y, ⟨hadj, hnot⟩, rfl⟩ := hstep
          refine ⟨.snoc hp' hlast hadj hnot, ?_⟩
          simp only [List.length_append, List.length_singleton]
          omega
    · rintro ⟨hp, hlen⟩
      cases hp with
      | base =>
        left
        exact (ih [u]).mpr ⟨.base, by simp⟩
      | @snoc l' x y hp' hlast hadj hnot =>
        simp only [List.length_append, List.length_singleton] at hlen
        right
        refine ⟨l', (ih l').mpr ⟨hp', by omega⟩, ?_⟩
        simp only [hlast, mem_image, mem_filter, mem_univ, true_and]
        exact ⟨y, ⟨hadj, hnot⟩, rfl⟩

private theorem mem_pathTreeFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (l : List V) :
    l ∈ pathTreeFinset G u ↔ IsSimplePathFrom G u l := by
  rw [pathTreeFinset, mem_iterate_extendSimplePaths_iff]
  exact ⟨fun h => h.left, fun h => ⟨h, h.length_le_card.trans (Nat.le_succ _)⟩⟩

private theorem prefix_len_add_one_eq_append {V : Type*} {l₁ l₂ : List V}
    (hlen : l₁.length + 1 = l₂.length) (hpre : l₁ <+: l₂) :
    ∃ y : V, l₂ = l₁ ++ [y] := by
  obtain ⟨t, rfl⟩ := hpre
  simp only [List.length_append] at hlen
  have ht : t.length = 1 := by omega
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp ht
  exact ⟨y, rfl⟩

private theorem isSimplePathFrom_snoc_inv {V : Type*} {G : SimpleGraph V} {u y : V} {l : List V}
    (h : IsSimplePathFrom G u (l ++ [y])) (hl_ne : l ≠ []) :
    ∃ x : V, IsSimplePathFrom G u l ∧ l.getLast? = some x ∧ G.Adj x y ∧ y ∉ l := by
  generalize hEq : l ++ [y] = m at h
  cases h with
  | base =>
    cases l with
    | nil => exact absurd rfl hl_ne
    | cons a t =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      have ht_emp : t ++ [y] = [] := hEq.right
      simp at ht_emp
  | @snoc l' x y' hp' hlast hadj hnot =>
    obtain ⟨rfl, hy_eq⟩ := List.append_inj' hEq rfl
    obtain rfl := List.singleton_inj.mp hy_eq
    exact ⟨x, hp', hlast, hadj, hnot⟩

/-- Acyclicity and maximum-degree preservation of `godsilPathTree G u`. -/
theorem godsilPathTree_isAcyclic_and_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) :
    (godsilPathTree G u).IsAcyclic ∧
      ∀ p : pathTreeFinset G u, (godsilPathTree G u).degree p ≤ d := by
  refine ⟨?_, ?_⟩
  · -- Prove `IsAcyclic` by showing every edge `p ~ q` is a bridge separating `{r | q <+: r}`.
    rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    have hbridge_dir : ∀ (p q : pathTreeFinset G u),
        p.val.length + 1 = q.val.length → p.val <+: q.val →
        (godsilPathTree G u).IsBridge s(p, q) := by
      intro p q hlen hpre
      rw [SimpleGraph.isBridge_iff]
      intro ⟨w⟩
      let D : Set (pathTreeFinset G u) := {r | q.val <+: r.val}
      have hp_not : p ∉ D := by
        intro hpD
        have := hpD.length_le
        omega
      have hq_in : q ∈ D := List.prefix_refl q.val
      -- Walk `w` in `deleteEdges {s(p, q)}` from `p ∉ D` to `q ∈ D` cannot cross `D`.
      have hstay : ∀ {a b : pathTreeFinset G u}
          (_ : ((godsilPathTree G u).deleteEdges {s(p, q)}).Walk a b),
          a ∉ D → b ∉ D := by
        intro a b w₀
        induction w₀ with
        | nil => exact id
        | cons hadj_del _ ih =>
          rename_i a m_v b _
          intro ha_not
          refine ih fun hm_in => ?_
          rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj_del
          obtain ⟨hadj_am, hne_edge⟩ := hadj_del
          rcases hadj_am with ⟨hl_am, hpre_am⟩ | ⟨hl_ma, hpre_ma⟩
          · -- `a.val <+: m_v.val` and `q.val <+: m_v.val`
            rcases Nat.lt_or_ge a.val.length q.val.length with hlt_aq | hge_aq
            · have hlen_qm : q.val.length ≤ m_v.val.length := hm_in.length_le
              have heq_qm : m_v.val.length = q.val.length := by omega
              have hmv_eq_q : m_v = q := by
                ext1
                obtain ⟨t, ht⟩ := hm_in
                have ht0 : t = [] := List.length_eq_zero_iff.mp (by
                  have := congrArg List.length ht; simp only [List.length_append] at this; omega)
                rw [ht0, List.append_nil] at ht
                exact ht.symm
              rw [hmv_eq_q] at hl_am hpre_am hne_edge
              have hap_len : a.val.length = p.val.length := by omega
              have ha_eq_p : a = p := by
                ext1
                have h1 : a.val = q.val.take a.val.length := List.prefix_iff_eq_take.mp hpre_am
                have h2 : p.val = q.val.take p.val.length := List.prefix_iff_eq_take.mp hpre
                rw [h1, h2, hap_len]
              exact hne_edge (ha_eq_p ▸ rfl)
            · have hqa : q.val <+: a.val :=
                List.prefix_of_prefix_length_le hm_in hpre_am hge_aq
              exact ha_not hqa
          · exact ha_not (hm_in.trans hpre_ma)
      exact hstay w hp_not hq_in
    intro p q hadj
    rcases hadj with ⟨hlen, hpre⟩ | ⟨hlen, hpre⟩
    · exact hbridge_dir p q hlen hpre
    · rw [Sym2.eq_swap]
      exact hbridge_dir q p hlen hpre
  · -- Degree bound: inject `(godsilPathTree G u).neighborFinset p` into `G.neighborFinset x`.
    intro p
    have hp : IsSimplePathFrom G u p.val := (mem_pathTreeFinset_iff G u p.val).mp p.property
    let x : V := p.val.getLast hp.ne_nil
    have hx_last : p.val.getLast? = some x := List.getLast?_eq_some_getLast hp.ne_nil
    have hchild_adj : ∀ {q : pathTreeFinset G u},
        p.val.length + 1 = q.val.length → p.val <+: q.val →
        G.Adj x (q.val.getLast ((mem_pathTreeFinset_iff G u q.val).mp q.property).ne_nil) := by
      intro q hlen hpre
      obtain ⟨y, hy_eq⟩ := prefix_len_add_one_eq_append hlen hpre
      have hq_path := (mem_pathTreeFinset_iff G u q.val).mp q.property
      rw [hy_eq] at hq_path
      obtain ⟨x', _, hlast', hadj_xy, _⟩ := isSimplePathFrom_snoc_inv hq_path hp.ne_nil
      have hx' : x' = x := Option.some.inj (hlast'.symm.trans hx_last)
      subst hx'
      have hlast_q :
          q.val.getLast ((mem_pathTreeFinset_iff G u q.val).mp q.property).ne_nil = y := by
        simp [hy_eq]
      rwa [hlast_q]
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine le_trans ?_ (hdeg x)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hp1 : p.val.length = 1
    · -- Root case `p.val = [u]` (`x = u`), no parent, children `[u, y]` inject via `getLast`.
      refine Finset.card_le_card_of_injOn (fun q => q.val.getLast
        ((mem_pathTreeFinset_iff G u q.val).mp q.property).ne_nil) ?_ ?_
      · intro q hq
        have hadj := (SimpleGraph.mem_neighborFinset _ p q).mp hq
        rcases hadj with ⟨hlen, hpre⟩ | ⟨hlen, _⟩
        · exact (SimpleGraph.mem_neighborFinset G x _).mpr (hchild_adj hlen hpre)
        · have hq_pos := ((mem_pathTreeFinset_iff G u q.val).mp q.property).length_pos
          omega
      · intro q₁ hq₁ q₂ hq₂ heq_y
        have h₁ := (SimpleGraph.mem_neighborFinset _ p q₁).mp hq₁
        have h₂ := (SimpleGraph.mem_neighborFinset _ p q₂).mp hq₂
        have hq₁_pos := ((mem_pathTreeFinset_iff G u q₁.val).mp q₁.property).length_pos
        have hq₂_pos := ((mem_pathTreeFinset_iff G u q₂.val).mp q₂.property).length_pos
        rcases h₁ with ⟨hl₁, hpre₁⟩ | ⟨hl₁, _⟩
        · rcases h₂ with ⟨hl₂, hpre₂⟩ | ⟨hl₂, _⟩
          · obtain ⟨y₁, hy₁⟩ := prefix_len_add_one_eq_append hl₁ hpre₁
            obtain ⟨y₂, hy₂⟩ := prefix_len_add_one_eq_append hl₂ hpre₂
            dsimp only at heq_y
            have h1 : y₁ = y₂ := by simpa [hy₁, hy₂] using heq_y
            ext1
            rw [hy₁, hy₂, h1]
          · omega
        · omega
    · -- Non-root case `2 ≤ p.val.length`: `p.val = l_par ++ [x]` with `l_par` ending at `w ~ x`.
      have hp2 : 2 ≤ p.val.length := by have := hp.length_pos; omega
      have hdrop_ne : p.val.dropLast ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hp_split : p.val.dropLast ++ [x] = p.val := List.dropLast_append_getLast hp.ne_nil
      have hp_snoc : IsSimplePathFrom G u (p.val.dropLast ++ [x]) := hp_split.symm ▸ hp
      obtain ⟨w, _, hpar_last, hadj_wx, _⟩ := isSimplePathFrom_snoc_inv hp_snoc hdrop_ne
      have hw_mem_par : w ∈ p.val.dropLast := List.mem_of_getLast? hpar_last
      have hw_mem_p : w ∈ p.val := by
        rw [← hp_split]; exact List.mem_append_left [x] hw_mem_par
      let f_nb (q : pathTreeFinset G u) : V :=
        if q.val.length < p.val.length then w
        else q.val.getLast ((mem_pathTreeFinset_iff G u q.val).mp q.property).ne_nil
      refine Finset.card_le_card_of_injOn f_nb ?_ ?_
      · intro q hq
        have hadj := (SimpleGraph.mem_neighborFinset _ p q).mp hq
        dsimp only [f_nb]
        rcases hadj with ⟨hlen, hpre⟩ | ⟨hlen, _⟩
        · rw [ite_eq_right (by omega), Finset.mem_coe, SimpleGraph.mem_neighborFinset]
          exact hchild_adj hlen hpre
        · rw [ite_eq_left (by omega), Finset.mem_coe, SimpleGraph.mem_neighborFinset]
          exact hadj_wx.symm
      · intro q₁ hq₁ q₂ hq₂ heq
        have hchild_ne_w : ∀ q : pathTreeFinset G u,
            p.val.length + 1 = q.val.length → p.val <+: q.val →
            q.val.getLast ((mem_pathTreeFinset_iff G u q.val).mp q.property).ne_nil ≠ w := by
          intro q hlen hpre hqw
          obtain ⟨y, hy⟩ := prefix_len_add_one_eq_append hlen hpre
          have hq_path := (mem_pathTreeFinset_iff G u q.val).mp q.property
          rw [hy] at hq_path
          obtain ⟨_, _, _, _, hy_not⟩ := isSimplePathFrom_snoc_inv hq_path hp.ne_nil
          have hy_eq : y = w := by simpa [hy] using hqw
          exact hy_not (hy_eq ▸ hw_mem_p)
        have h₁ := (SimpleGraph.mem_neighborFinset _ p q₁).mp hq₁
        have h₂ := (SimpleGraph.mem_neighborFinset _ p q₂).mp hq₂
        dsimp only [f_nb] at heq
        rcases h₁ with ⟨hl₁, hpre₁⟩ | ⟨hl₁, hpre₁⟩
        · rcases h₂ with ⟨hl₂, hpre₂⟩ | ⟨hl₂, _⟩
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at heq
            obtain ⟨y₁, hy₁⟩ := prefix_len_add_one_eq_append hl₁ hpre₁
            obtain ⟨y₂, hy₂⟩ := prefix_len_add_one_eq_append hl₂ hpre₂
            have h1 : y₁ = y₂ := by simpa [hy₁, hy₂] using heq
            ext1; rw [hy₁, hy₂, h1]
          · rw [ite_eq_right (by omega), ite_eq_left (by omega)] at heq
            exact absurd heq (hchild_ne_w q₁ hl₁ hpre₁)
        · rcases h₂ with ⟨hl₂, hpre₂⟩ | ⟨hl₂, hpre₂⟩
          · rw [ite_eq_left (by omega), ite_eq_right (by omega)] at heq
            exact absurd heq.symm (hchild_ne_w q₂ hl₂ hpre₂)
          · -- Both parents have length `p.val.length - 1` and are prefixes of `p.val`.
            ext1
            have h1 : q₁.val = p.val.take q₁.val.length := List.prefix_iff_eq_take.mp hpre₁
            have h2 : q₂.val = p.val.take q₂.val.length := List.prefix_iff_eq_take.mp hpre₂
            rw [h1, h2, show q₁.val.length = q₂.val.length by omega]

end PathTreeStructure

/-! ### Section 2: Matching-Polynomial Recurrences, Forests, and Strict Heilmann–Lieb Bound -/

section MatchingPolyAndForests

private theorem two_mul_card_le_of_isMatching {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    (hM : M ∈ Cslib.Ramanujan.matchingsFinset G) :
    2 * M.card ≤ Fintype.card V := by
  classical
  obtain ⟨hsub, hdisj⟩ := (Cslib.Ramanujan.mem_matchingsFinset G).mp hM
  have hsum : ∑ e ∈ M, e.toFinset.card = 2 * M.card := by
    have h2 : ∀ e ∈ M, e.toFinset.card = 2 := fun e he => by
      have hadj := SimpleGraph.mem_edgeFinset.mp (hsub he)
      exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet hadj)
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hsum, ← Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne =>
    Finset.disjoint_left.mpr fun w hw1 hw2 =>
      hdisj e₁ he₁ e₂ he₂ hne w ⟨Sym2.mem_toFinset.mp hw1, Sym2.mem_toFinset.mp hw2⟩)]
  exact Finset.card_le_univ _

private theorem matchingPoly_monic_and_natDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Cslib.Ramanujan.matchingPoly G).Monic ∧
    (Cslib.Ramanujan.matchingPoly G).natDegree = Fintype.card V := by
  have hdef : Cslib.Ramanujan.matchingPoly G =
      ∑ M ∈ Cslib.Ramanujan.matchingsFinset G,
        (-1 : ℝ) ^ M.card • Polynomial.X ^ (Fintype.card V - 2 * M.card) :=
    rfl
  rw [hdef]
  have hemp : (∅ : Finset (Sym2 V)) ∈ Cslib.Ramanujan.matchingsFinset G := by
    rw [Cslib.Ramanujan.mem_matchingsFinset]
    exact ⟨Finset.empty_subset _, fun _ h => absurd h (notMem_empty _)⟩
  rw [← Finset.add_sum_erase _ _ hemp]
  simp only [card_empty, pow_zero, Nat.mul_zero, Nat.sub_zero, one_smul]
  set rest : Polynomial ℝ := ∑ M ∈ (Cslib.Ramanujan.matchingsFinset G).erase ∅,
    (-1 : ℝ) ^ M.card • Polynomial.X ^ (Fintype.card V - 2 * M.card)
  by_cases hV0 : Fintype.card V = 0
  · have her : (Cslib.Ramanujan.matchingsFinset G).erase ∅ = ∅ := by
      ext M
      simp only [mem_erase, notMem_empty, iff_false, not_and]
      intro hne hM
      have h2 := two_mul_card_le_of_isMatching hM
      have hpos : 1 ≤ M.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne)
      omega
    have hrest0 : rest = 0 := by simp [rest, her]
    rw [hrest0, add_zero, hV0, pow_zero]
    exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
  · have hrest_lt : rest.natDegree < Fintype.card V := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.pos_of_ne_zero hV0, fun M hM => ?_⟩
      obtain ⟨hne, hMm⟩ := mem_erase.mp hM
      have hpos : 1 ≤ M.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne)
      dsimp only [Function.comp_apply]
      rw [Polynomial.smul_eq_C_mul]
      refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt ?_
      omega
    have hdeg : (Polynomial.X ^ Fintype.card V + rest).natDegree = Fintype.card V := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow _
      · rwa [Polynomial.natDegree_X_pow]
    refine ⟨?_, hdeg⟩
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, ite_eq_left rfl, Polynomial.coeff_eq_zero_of_natDegree_lt hrest_lt,
      add_zero]

private theorem matchingPoly_eval_neg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) :
    (Cslib.Ramanujan.matchingPoly G).eval (-x) =
      (-1 : ℝ) ^ Fintype.card V * (Cslib.Ramanujan.matchingPoly G).eval x := by
  rw [Cslib.Ramanujan.matchingPoly]
  change (Polynomial.evalRingHom (-x)) (∑ M ∈ Cslib.Ramanujan.matchingsFinset G, _) =
    (-1 : ℝ) ^ Fintype.card V *
      (Polynomial.evalRingHom x) (∑ M ∈ Cslib.Ramanujan.matchingsFinset G, _)
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  have h2le := two_mul_card_le_of_isMatching hM
  simp only [Polynomial.smul_eq_C_mul, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hneg_pow : (-x) ^ (Fintype.card V - 2 * M.card) =
      (-1 : ℝ) ^ Fintype.card V * x ^ (Fintype.card V - 2 * M.card) := by
    rw [neg_eq_neg_one_mul x, mul_pow]
    congr 1
    have hsq : (-1 : ℝ) ^ (2 * M.card) = 1 := by rw [pow_mul]; norm_num
    conv_rhs => rw [show Fintype.card V = (Fintype.card V - 2 * M.card) + 2 * M.card by omega,
      pow_add, hsq, mul_one]
  rw [hneg_pow]
  ring

/-- Strict `|r| < 2 √(d - 1)` root confinement for `matchingPoly G` (`2 ≤ d`). -/
private theorem abs_lt_two_mul_sqrt_of_mem_roots_matchingPoly_aux {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d)
    {r : ℝ} (hr : r ∈ (Cslib.Ramanujan.matchingPoly G).roots) :
    |r| < 2 * Real.sqrt ((d : ℝ) - 1) := by
  have heval0 : (Cslib.Ramanujan.matchingPoly G).eval r = 0 := Polynomial.isRoot_of_mem_roots hr
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hge : 2 * Real.sqrt ((d : ℝ) - 1) ≤ -r := by linarith
    have hpos := Cslib.Ramanujan.matchingPoly_pos_of_two_mul_sqrt_le G hd hdeg hge
    rw [matchingPoly_eval_neg G r, heval0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · by_contra hge
    push Not at hge
    have hpos := Cslib.Ramanujan.matchingPoly_pos_of_two_mul_sqrt_le G hd hdeg hge
    linarith

/-- Every nonempty finite acyclic graph has a vertex of degree at most `1`. -/
private theorem exists_degree_le_one_of_isAcyclic {W : Type*} [Fintype W]
    [Nonempty W] (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsAcyclic) :
    ∃ v : W, T.degree v ≤ 1 := by
  classical
  by_contra hall
  push Not at hall
  have hsum_deg : ∑ v : W, 2 ≤ ∑ v : W, T.degree v := Finset.sum_le_sum fun v _ => hall v
  rw [Finset.sum_const, card_univ, smul_eq_mul] at hsum_deg
  have htwice := T.sum_degrees_eq_twice_card_edges
  have hedge := hT.ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.coe_edgeFinset T, Set.ncard_coe_finset] at hedge
  omega

/-- Cofactor / Leibniz recurrence for `(T.adjMatrix ℝ).charpoly` at a vertex `v` of degree `≤ 1`. -/
private theorem adjMatrix_charpoly_of_degree_le_one {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (v : W) (hdeg : T.degree v ≤ 1) :
    (T.adjMatrix ℝ).charpoly =
      Polynomial.X * ((T.induce {w : W | w ≠ v}).adjMatrix ℝ).charpoly -
      ∑ u ∈ T.neighborFinset v,
        ((T.induce {w : W | w ≠ v ∧ w ≠ u}).adjMatrix ℝ).charpoly := by
  classical
  let M : Matrix W W (Polynomial ℝ) := (T.adjMatrix ℝ).charmatrix
  let W₁ := {w : W | w ≠ v}
  let M₁ : Matrix W₁ W₁ (Polynomial ℝ) := ((T.induce {w : W | w ≠ v}).adjMatrix ℝ).charmatrix
  have hM_entry : ∀ a b : W₁, M a.val b.val = M₁ a b := fun a b => by
    simp only [M, M₁, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      SimpleGraph.adjMatrix_apply, SimpleGraph.induce_adj, Subtype.ext_iff]
  have hM_vv : M v v = Polynomial.X := by
    simp [M, Matrix.charmatrix, SimpleGraph.adjMatrix_apply]
  have hM_not_adj : ∀ w : W, w ≠ v → ¬ T.Adj v w → M v w = 0 ∧ M w v = 0 := fun w hw hna => by
    have hna' : ¬ T.Adj w v := fun h => hna h.symm
    simp [M, Matrix.charmatrix, hw, hw.symm, SimpleGraph.adjMatrix_apply, hna, hna']
  -- Partition `Perm W` by whether `σ v = v` or `σ v ≠ v`.
  have hfix_sum : ∑ σ ∈ (univ : Finset (Equiv.Perm W)).filter (fun σ => σ v = v),
      Equiv.Perm.sign σ • ∏ w : W, M (σ w) w =
      Polynomial.X * ((T.induce {w : W | w ≠ v}).adjMatrix ℝ).charpoly := by
    rw [Matrix.charpoly, Matrix.det_apply, Finset.mul_sum]
    let liftPerm (τ : Equiv.Perm W₁) : Equiv.Perm W := Equiv.Perm.extendDomain τ (Equiv.refl W₁)
    refine (Finset.sum_bij (fun τ _ => liftPerm τ) ?_ ?_ ?_ ?_).symm
    · intro τ _
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      dsimp only [liftPerm]
      exact Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.refl W₁) (by simp [W₁])
    · intro τ₁ _ τ₂ _ heq
      ext w
      have hw := congrArg (fun σ : Equiv.Perm W => σ w.val) heq
      have h1 := Equiv.Perm.extendDomain_apply_image τ₁ (Equiv.refl W₁) w
      have h2 := Equiv.Perm.extendDomain_apply_image τ₂ (Equiv.refl W₁) w
      dsimp only [liftPerm, Equiv.refl_apply] at hw h1 h2
      rwa [h1, h2] at hw
    · intro σ hσ
      have hfix : σ v = v := (mem_filter.mp hσ).right
      let τ : Equiv.Perm W₁ :=
        { toFun := fun w => ⟨σ w.val, fun h => w.property (σ.injective (h.trans hfix.symm))⟩
          invFun := fun w => ⟨σ.symm w.val, fun h =>
            w.property (by have := congrArg σ h; simpa [hfix] using this)⟩
          left_inv := fun w => Subtype.ext (σ.symm_apply_apply w.val)
          right_inv := fun w => Subtype.ext (σ.apply_symm_apply w.val) }
      refine ⟨τ, mem_univ _, ?_⟩
      ext w
      by_cases hw : w = v
      · subst hw
        exact (Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.refl W₁) (by simp [W₁])).trans
          hfix.symm
      · exact (Equiv.Perm.extendDomain_apply_subtype τ (Equiv.refl W₁) hw).trans rfl
    · intro τ _
      have hsgn : Equiv.Perm.sign (liftPerm τ) = Equiv.Perm.sign τ :=
        Equiv.Perm.sign_extendDomain τ (Equiv.refl W₁)
      rw [hsgn, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
      rw [← Finset.mul_prod_erase univ _ (mem_univ v)]
      have hfv : liftPerm τ v = v :=
        Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.refl W₁) (by simp [W₁])
      rw [hfv, hM_vv]
      have hrest : ∏ x ∈ univ.erase v, M (liftPerm τ x) x = ∏ a : W₁, M₁ (τ a) a := by
        refine (Finset.prod_bij (fun a _ => a.val)
          (fun a _ => mem_erase.mpr ⟨a.property, mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, (mem_erase.mp hx).left⟩, mem_univ _, rfl⟩)
          (fun a _ => ?_)).symm
        have hl : liftPerm τ a.val = (τ a).val :=
          Equiv.Perm.extendDomain_apply_subtype τ (Equiv.refl W₁) a.property
        rw [hl, hM_entry]
      rw [hrest]
      dsimp only [M₁, W₁]
      ring
  rw [Matrix.charpoly, Matrix.det_apply]
  change ∑ σ : Equiv.Perm W, Equiv.Perm.sign σ • ∏ w : W, M (σ w) w = _
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun σ : Equiv.Perm W => σ v = v), hfix_sum]
  -- Now evaluate the `σ v ≠ v` sum using `T.degree v ≤ 1`.
  have hcard_nb : (T.neighborFinset v).card ≤ 1 := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree]
  rcases Nat.eq_zero_or_pos (T.neighborFinset v).card with hnb0 | hnb_pos
  · -- `T.degree v = 0`: every `σ` with `σ v ≠ v` has `M (σ v) v = 0`!
    have hnb_emp : T.neighborFinset v = ∅ := Finset.card_eq_zero.mp hnb0
    rw [hnb_emp, Finset.sum_empty, sub_zero]
    have hzero : ∑ σ ∈ univ.filter (fun σ : Equiv.Perm W => ¬ σ v = v),
        Equiv.Perm.sign σ • ∏ w : W, M (σ w) w = 0 := by
      refine Finset.sum_eq_zero fun σ hσ => ?_
      have hne : σ v ≠ v := (mem_filter.mp hσ).right
      have hna : ¬ T.Adj v (σ v) := fun hadj => by
        have : σ v ∈ T.neighborFinset v := (SimpleGraph.mem_neighborFinset T v _).mpr hadj
        rw [hnb_emp] at this; exact notMem_empty _ this
      have hm0 : M (σ v) v = 0 := (hM_not_adj (σ v) hne hna).right
      have hp0 : (∏ w : W, M (σ w) w) = 0 := Finset.prod_eq_zero (mem_univ v) hm0
      rw [hp0, smul_zero]
    rw [hzero, add_zero]
  · -- `T.degree v = 1`: `T.neighborFinset v = {u}`, only `2`-cycle `(v u)` survives!
    have hnb1 : (T.neighborFinset v).card = 1 := by omega
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hnb1
    rw [hu_eq, Finset.sum_singleton, sub_eq_add_neg]
    congr 1
    have huv : T.Adj v u := by
      have : u ∈ T.neighborFinset v := by rw [hu_eq]; exact mem_singleton_self u
      exact (SimpleGraph.mem_neighborFinset T v u).mp this
    have hvu_ne : v ≠ u := T.ne_of_adj huv
    have honly_u : ∀ w : W, T.Adj v w ↔ w = u := fun w => by
      rw [← SimpleGraph.mem_neighborFinset, hu_eq, mem_singleton]
    have hM_vu : M v u = -1 ∧ M u v = -1 := by
      simp [M, Matrix.charmatrix, hvu_ne, hvu_ne.symm, SimpleGraph.adjMatrix_apply, huv, huv.symm]
    -- Any `σ` with `σ v ≠ v` and nonzero product must satisfy `σ v = u` AND `σ u = v`!
    let S_swap := univ.filter fun σ : Equiv.Perm W => σ v = u ∧ σ u = v
    have hsub_zero : ∑ σ ∈ univ.filter (fun σ : Equiv.Perm W => ¬ σ v = v),
        Equiv.Perm.sign σ • ∏ w : W, M (σ w) w =
        ∑ σ ∈ S_swap, Equiv.Perm.sign σ • ∏ w : W, M (σ w) w := by
      refine (Finset.sum_subset (fun σ hσ => mem_filter.mpr ⟨mem_univ _, ?_⟩) ?_).symm
      · rw [(mem_filter.mp hσ).right.left]; exact hvu_ne.symm
      · intro σ hσ hnot_swap
        have hne : σ v ≠ v := (mem_filter.mp hσ).right
        by_cases hsv : σ v = u
        · have hsu_ne : σ u ≠ v := fun hsu =>
            hnot_swap (mem_filter.mpr ⟨mem_univ _, hsv, hsu⟩)
          let w₀ := σ.symm v
          have hw₀_v : w₀ ≠ v := fun h => hne (by simpa [w₀] using congrArg σ h.symm)
          have hw₀_u : w₀ ≠ u := fun h => hsu_ne (by simpa [w₀] using congrArg σ h.symm)
          have hna : ¬ T.Adj v w₀ := fun hadj => hw₀_u ((honly_u w₀).mp hadj)
          have hm0 : M (σ w₀) w₀ = 0 := by
            dsimp only [w₀]; rw [σ.apply_symm_apply]; exact (hM_not_adj w₀ hw₀_v hna).left
          have hp0 : (∏ w : W, M (σ w) w) = 0 := Finset.prod_eq_zero (mem_univ w₀) hm0
          rw [hp0, smul_zero]
        · have hna : ¬ T.Adj v (σ v) := fun hadj => hsv ((honly_u (σ v)).mp hadj)
          have hm0 : M (σ v) v = 0 := (hM_not_adj (σ v) hne hna).right
          have hp0 : (∏ w : W, M (σ w) w) = 0 := Finset.prod_eq_zero (mem_univ v) hm0
          rw [hp0, smul_zero]
    rw [hsub_zero]
    let W₂ := {w : W | w ≠ v ∧ w ≠ u}
    let M₂ : Matrix W₂ W₂ (Polynomial ℝ) :=
      ((T.induce {w : W | w ≠ v ∧ w ≠ u}).adjMatrix ℝ).charmatrix
    have hM₂_entry : ∀ a b : W₂, M a.val b.val = M₂ a b := fun a b => by
      simp only [M, M₂, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        SimpleGraph.adjMatrix_apply, SimpleGraph.induce_adj, Subtype.ext_iff]
    rw [Matrix.charpoly, Matrix.det_apply, ← Finset.sum_neg_distrib]
    let liftSwap (τ : Equiv.Perm W₂) : Equiv.Perm W :=
      Equiv.swap v u * Equiv.Perm.extendDomain τ (Equiv.refl W₂)
    refine (Finset.sum_bij (fun τ _ => liftSwap τ) ?_ ?_ ?_ ?_).symm
    · intro τ _
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · dsimp only [liftSwap, Equiv.Perm.mul_apply]
        rw [Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.refl W₂) (by simp [W₂]),
          Equiv.swap_apply_left]
      · dsimp only [liftSwap, Equiv.Perm.mul_apply]
        rw [Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.refl W₂) (by simp [W₂]),
          Equiv.swap_apply_right]
    · intro τ₁ _ τ₂ _ heq
      have heq' : Equiv.Perm.extendDomain τ₁ (Equiv.refl W₂) =
          Equiv.Perm.extendDomain τ₂ (Equiv.refl W₂) := mul_left_cancel heq
      ext w
      have hw := congrArg (fun σ : Equiv.Perm W => σ w.val) heq'
      have h1 := Equiv.Perm.extendDomain_apply_image τ₁ (Equiv.refl W₂) w
      have h2 := Equiv.Perm.extendDomain_apply_image τ₂ (Equiv.refl W₂) w
      dsimp only [Equiv.refl_apply] at hw h1 h2
      rwa [h1, h2] at hw
    · intro σ hσ
      obtain ⟨hsv, hsu⟩ := (mem_filter.mp hσ).right
      let σ' := Equiv.swap v u * σ
      have hfix_v : σ' v = v := by simp [σ', hsv]
      have hfix_u : σ' u = u := by simp [σ', hsu]
      let τ : Equiv.Perm W₂ :=
        { toFun := fun w => ⟨σ' w.val,
            fun h => w.property.left (σ'.injective (h.trans hfix_v.symm)),
            fun h => w.property.right (σ'.injective (h.trans hfix_u.symm))⟩
          invFun := fun w => ⟨σ'.symm w.val,
            fun h => w.property.left (by have := congrArg σ' h; simpa [hfix_v] using this),
            fun h => w.property.right (by have := congrArg σ' h; simpa [hfix_u] using this)⟩
          left_inv := fun w => Subtype.ext (σ'.symm_apply_apply w.val)
          right_inv := fun w => Subtype.ext (σ'.apply_symm_apply w.val) }
      refine ⟨τ, mem_univ _, ?_⟩
      have hext_eq : Equiv.Perm.extendDomain τ (Equiv.refl W₂) = σ' := by
        ext w
        by_cases hwv : w = v
        · subst hwv
          exact (Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.refl W₂) (by simp [W₂])).trans
            hfix_v.symm
        · by_cases hwu : w = u
          · subst hwu
            exact (Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.refl W₂) (by simp [W₂])).trans
              hfix_u.symm
          · exact (Equiv.Perm.extendDomain_apply_subtype τ (Equiv.refl W₂) ⟨hwv, hwu⟩).trans rfl
      dsimp only [liftSwap]
      rw [hext_eq]
      dsimp only [σ']
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    · intro τ _
      have hsgn : (Equiv.Perm.sign (liftSwap τ) : ℤ) = -(Equiv.Perm.sign τ : ℤ) := by
        dsimp only [liftSwap]
        rw [map_mul, Equiv.Perm.sign_swap hvu_ne, Equiv.Perm.sign_extendDomain τ (Equiv.refl W₂)]
        simp
      rw [Units.smul_def, Units.smul_def, hsgn, zsmul_eq_mul, zsmul_eq_mul, Int.cast_neg, neg_mul]
      congr 1
      rw [← Finset.mul_prod_erase univ _ (mem_univ v)]
      have hu_er : u ∈ univ.erase v := mem_erase.mpr ⟨hvu_ne.symm, mem_univ u⟩
      rw [← Finset.mul_prod_erase (univ.erase v) _ hu_er]
      have hlv : liftSwap τ v = u := by
        dsimp only [liftSwap, Equiv.Perm.mul_apply]
        rw [Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.refl W₂) (by simp [W₂]),
          Equiv.swap_apply_left]
      have hlu : liftSwap τ u = v := by
        dsimp only [liftSwap, Equiv.Perm.mul_apply]
        rw [Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.refl W₂) (by simp [W₂]),
          Equiv.swap_apply_right]
      rw [hlv, hlu, hM_vu.left, hM_vu.right]
      have hrest : ∏ x ∈ (univ.erase v).erase u, M (liftSwap τ x) x =
          ∏ a : W₂, M₂ (τ a) a := by
        refine (Finset.prod_bij (fun a _ => a.val)
          (fun a _ => mem_erase.mpr ⟨a.property.right, mem_erase.mpr ⟨a.property.left, mem_univ _⟩⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, (mem_erase.mp (mem_erase.mp hx).right).left, (mem_erase.mp hx).left⟩,
            mem_univ _, rfl⟩)
          (fun a _ => ?_)).symm
        have hl : liftSwap τ a.val = (τ a).val := by
          dsimp only [liftSwap, Equiv.Perm.mul_apply]
          rw [Equiv.Perm.extendDomain_apply_subtype τ (Equiv.refl W₂) a.property]
          exact Equiv.swap_apply_of_ne_of_ne (τ a).property.left (τ a).property.right
        rw [hl, hM₂_entry]
      rw [hrest]
      dsimp only [M₂, W₂]
      ring

private theorem matchingPoly_eq_charpoly_of_isAcyclic_ind :
    ∀ (n : ℕ) {U : Type*} [Fintype U] [DecidableEq U]
      (F : SimpleGraph U) [DecidableRel F.Adj],
      Fintype.card U = n → F.IsAcyclic →
      Cslib.Ramanujan.matchingPoly F = (F.adjMatrix ℝ).charpoly := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ _ F _ hcard hF
    by_cases hn0 : n = 0
    · have : IsEmpty U := Fintype.card_eq_zero_iff.mp (hcard.trans hn0)
      obtain ⟨hm, hd0⟩ := matchingPoly_monic_and_natDegree F
      rw [Fintype.card_eq_zero] at hd0
      rw [Polynomial.eq_one_of_monic_natDegree_zero hm hd0]
      symm
      exact Polynomial.eq_one_of_monic_natDegree_zero
        (F.adjMatrix ℝ).charpoly_monic
        ((F.adjMatrix ℝ).charpoly_natDegree_eq_dim.trans Fintype.card_eq_zero)
    · have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v, hv_deg⟩ := exists_degree_le_one_of_isAcyclic F hF
      rw [Cslib.Ramanujan.matchingPoly_eq_sub_sum F v,
        adjMatrix_charpoly_of_degree_le_one F v hv_deg]
      have hc1 : Fintype.card {w : U | w ≠ v} < n := by
        rw [← hcard]
        exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          fun hsurj => by obtain ⟨w, hw_eq⟩ := hsurj v; exact w.property hw_eq
      have hF1 : (F.induce {w : U | w ≠ v}).IsAcyclic :=
        hF.of_comap (Function.Embedding.subtype _)
      rw [ih _ hc1 _ rfl hF1]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      have hc2 : Fintype.card {w : U | w ≠ v ∧ w ≠ u} < n := by
        rw [← hcard]
        exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          fun hsurj => by obtain ⟨w, hw_eq⟩ := hsurj v; exact w.property.left hw_eq
      have hF2 : (F.induce {w : U | w ≠ v ∧ w ≠ u}).IsAcyclic :=
        hF.of_comap (Function.Embedding.subtype _)
      exact ih _ hc2 _ rfl hF2

/-- Forest matching polynomial equals adjacency characteristic polynomial (Sachs 1964). -/
theorem matchingPoly_eq_charpoly_of_isAcyclic {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsAcyclic) :
    Cslib.Ramanujan.matchingPoly T = (T.adjMatrix ℝ).charpoly :=
  matchingPoly_eq_charpoly_of_isAcyclic_ind (Fintype.card W) T rfl hT

/-- Strict `|r| < 2 √(d - 1)` eigenvalue bound on finite forests (`2 ≤ d`; Heilmann–Lieb 1972). -/
theorem abs_lt_two_mul_sqrt_of_isAcyclic {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsAcyclic)
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ w, T.degree w ≤ d)
    {r : ℝ} (hr : r ∈ (T.adjMatrix ℝ).charpoly.roots) :
    |r| < 2 * Real.sqrt ((d : ℝ) - 1) := by
  rw [← matchingPoly_eq_charpoly_of_isAcyclic T hT] at hr
  exact abs_lt_two_mul_sqrt_of_mem_roots_matchingPoly_aux T hd hdeg hr

end MatchingPolyAndForests

/-! ### Section 3: Godsil's Path-Tree Ratio Identity, Divisibility, and Interlacing -/

section GodsilRatioAndInterlacing

/-- Disjoint-fiber product identity for `matchingPoly` when no edge crosses fibers of `π`. -/
private theorem matchingPoly_eq_prod_fibers {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V → ι) (hclosed : ∀ ⦃x y : V⦄, G.Adj x y → π x = π y) :
    Cslib.Ramanujan.matchingPoly G =
      ∏ i : ι, Cslib.Ramanujan.matchingPoly (G.induce {x : V | π x = i}) := by
  classical
  -- Prove for every `s : Finset ι` that `matchingPoly (G.induce {x | π x ∈ s}) = ∏ i ∈ s, ...`.
  have hfin : ∀ s : Finset ι,
      Cslib.Ramanujan.matchingPoly (G.induce {x : V | π x ∈ s}) =
        ∏ i ∈ s, Cslib.Ramanujan.matchingPoly (G.induce {x : V | π x = i}) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [prod_empty]
      have : IsEmpty {x : V // π x ∈ (∅ : Finset ι)} := ⟨fun x => notMem_empty _ x.property⟩
      obtain ⟨hm, hd0⟩ := matchingPoly_monic_and_natDegree (G.induce {x : V | π x ∈ (∅ : Finset ι)})
      rw [Fintype.card_eq_zero] at hd0
      exact Polynomial.eq_one_of_monic_natDegree_zero hm hd0
    | @insert a s ha ih =>
      rw [prod_insert ha, ← ih]
      let V_all := {x : V // π x ∈ insert a s}
      let V_a := {x : V // π x = a}
      let V_s := {x : V // π x ∈ s}
      let G_all := G.induce {x : V | π x ∈ insert a s}
      let G_a := G.induce {x : V | π x = a}
      let G_s := G.induce {x : V | π x ∈ s}
      have hcard_sum : Fintype.card V_all = Fintype.card V_a + Fintype.card V_s := by
        let eqv : V_all ≃ V_a ⊕ V_s :=
          { toFun := fun x =>
              if h : π x.val = a then Sum.inl ⟨x.val, h⟩
              else Sum.inr ⟨x.val, (mem_insert.mp x.property).resolve_left h⟩
            invFun := fun y => match y with
              | Sum.inl x => ⟨x.val, mem_insert.mpr (Or.inl x.property)⟩
              | Sum.inr x => ⟨x.val, mem_insert_of_mem x.property⟩
            left_inv := fun x => by by_cases h : π x.val = a <;> simp [h]
            right_inv := fun y => by
              cases y with
              | inl x => simp only [dite_eq_left x.property]; rfl
              | inr x =>
                have hne : π x.val ≠ a := fun h => ha (h ▸ x.property)
                simp only [dite_eq_right hne]; rfl }
        rw [Fintype.card_congr eqv, Fintype.card_sum]
      rw [Cslib.Ramanujan.matchingPoly, Cslib.Ramanujan.matchingPoly, Cslib.Ramanujan.matchingPoly]
      change ∑ M ∈ Cslib.Ramanujan.matchingsFinset G_all, _ =
        (∑ M₁ ∈ Cslib.Ramanujan.matchingsFinset G_a, _) *
        (∑ M₂ ∈ Cslib.Ramanujan.matchingsFinset G_s, _)
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      let emb_a : V_a ↪ V_all :=
        { toFun := fun x => ⟨x.val, mem_insert.mpr (Or.inl x.property)⟩
          inj' := fun _ _ h => Subtype.ext (congrArg (fun z : V_all => z.val) h) }
      let emb_s : V_s ↪ V_all :=
        { toFun := fun x => ⟨x.val, mem_insert_of_mem x.property⟩
          inj' := fun _ _ h => Subtype.ext (congrArg (fun z : V_all => z.val) h) }
      have hdisj_as : ∀ (e₁ : Sym2 V_a) (e₂ : Sym2 V_s) (w : V_all),
          ¬(w ∈ Sym2.map emb_a e₁ ∧ w ∈ Sym2.map emb_s e₂) := by
        intro e₁ e₂ w ⟨hw1, hw2⟩
        obtain ⟨x₁, _, hx1⟩ := Sym2.mem_map.mp hw1
        obtain ⟨x₂, _, hx2⟩ := Sym2.mem_map.mp hw2
        have hxeq : x₁.val = x₂.val := congrArg Subtype.val (hx1.trans hx2.symm)
        exact ha (x₁.property ▸ hxeq ▸ x₂.property)
      refine (Finset.sum_bij
        (fun P _ => P.fst.image (Sym2.map emb_a) ∪ P.snd.image (Sym2.map emb_s))
        ?_ ?_ ?_ ?_).symm
      · rintro ⟨M₁, M₂⟩ hP
        have h1 := (Cslib.Ramanujan.mem_matchingsFinset G_all).mp
          (image_map_mem_matchingsFinset_gsr emb_a emb_a.injective (G₂ := G_all)
            (fun h => h) (mem_product.mp hP).left)
        have h2 := (Cslib.Ramanujan.mem_matchingsFinset G_all).mp
          (image_map_mem_matchingsFinset_gsr emb_s emb_s.injective (G₂ := G_all)
            (fun h => h) (mem_product.mp hP).right)
        refine (Cslib.Ramanujan.mem_matchingsFinset G_all).mpr
          ⟨Finset.union_subset h1.left h2.left, ?_⟩
        intro e₁ he₁ e₂ he₂ hne w ⟨hw1, hw2⟩
        rcases mem_union.mp he₁ with he₁a | he₁s <;> rcases mem_union.mp he₂ with he₂a | he₂s
        · exact h1.right _ he₁a _ he₂a hne w ⟨hw1, hw2⟩
        · obtain ⟨e₁', _, rfl⟩ := mem_image.mp he₁a
          obtain ⟨e₂', _, rfl⟩ := mem_image.mp he₂s
          exact hdisj_as e₁' e₂' w ⟨hw1, hw2⟩
        · obtain ⟨e₁', _, rfl⟩ := mem_image.mp he₁s
          obtain ⟨e₂', _, rfl⟩ := mem_image.mp he₂a
          exact hdisj_as e₂' e₁' w ⟨hw2, hw1⟩
        · exact h2.right _ he₁s _ he₂s hne w ⟨hw1, hw2⟩
      · rintro ⟨M₁, M₂⟩ _ ⟨N₁, N₂⟩ _ heq
        have hfilt_a : ∀ (A : Finset (Sym2 V_a)) (B : Finset (Sym2 V_s)),
            (A.image (Sym2.map emb_a) ∪ B.image (Sym2.map emb_s)).filter
              (fun e => ∀ w ∈ e, π w.val = a) = A.image (Sym2.map emb_a) := by
          intro A B; ext e
          simp only [mem_filter, mem_union, mem_image]
          constructor
          · rintro ⟨(hA | ⟨e', _, rfl⟩), hall⟩
            · exact hA
            · exfalso
              induction e' using Sym2.ind with
              | _ x _ =>
                exact ha (hall (emb_s x) (Sym2.mem_map.mpr ⟨_, Sym2.mem_mk_left _ _, rfl⟩) ▸
                  x.property)
          · intro hA
            refine ⟨Or.inl hA, fun w hw => ?_⟩
            obtain ⟨_, _, rfl⟩ := hA
            obtain ⟨x, _, rfl⟩ := Sym2.mem_map.mp hw
            exact x.property
        have hfilt_s : ∀ (A : Finset (Sym2 V_a)) (B : Finset (Sym2 V_s)),
            (A.image (Sym2.map emb_a) ∪ B.image (Sym2.map emb_s)).filter
              (fun e => ∀ w ∈ e, π w.val ∈ s) = B.image (Sym2.map emb_s) := by
          intro A B; ext e
          simp only [mem_filter, mem_union, mem_image]
          constructor
          · rintro ⟨(⟨e', _, rfl⟩ | hB), hall⟩
            · exfalso
              induction e' using Sym2.ind with
              | _ x _ =>
                exact ha (x.property ▸
                  hall (emb_a x) (Sym2.mem_map.mpr ⟨_, Sym2.mem_mk_left _ _, rfl⟩))
            · exact hB
          · intro hB
            refine ⟨Or.inr hB, fun w hw => ?_⟩
            obtain ⟨_, _, rfl⟩ := hB
            obtain ⟨x, _, rfl⟩ := Sym2.mem_map.mp hw
            exact x.property
        have hA := congrArg (fun S => S.filter fun e : Sym2 V_all => ∀ w ∈ e, π w.val = a) heq
        have hB := congrArg (fun S => S.filter fun e : Sym2 V_all => ∀ w ∈ e, π w.val ∈ s) heq
        dsimp only at hA hB
        rw [hfilt_a, hfilt_a] at hA
        rw [hfilt_s, hfilt_s] at hB
        exact Prod.ext
          (Finset.image_injective (Sym2.map.injective emb_a.injective) hA)
          (Finset.image_injective (Sym2.map.injective emb_s.injective) hB)
      · intro M hM
        obtain ⟨hsub, hdisj⟩ := (Cslib.Ramanujan.mem_matchingsFinset G_all).mp hM
        let M₁ := G_a.edgeFinset.filter fun e => Sym2.map emb_a e ∈ M
        let M₂ := G_s.edgeFinset.filter fun e => Sym2.map emb_s e ∈ M
        have hM₁ : M₁ ∈ Cslib.Ramanujan.matchingsFinset G_a :=
          (Cslib.Ramanujan.mem_matchingsFinset G_a).mpr
            ⟨filter_subset _ _, fun e₁ he₁ e₂ he₂ hne w ⟨hw1, hw2⟩ =>
              hdisj _ (mem_filter.mp he₁).right _ (mem_filter.mp he₂).right
                (fun h => hne (Sym2.map.injective emb_a.injective h)) (emb_a w)
                ⟨Sym2.mem_map.mpr ⟨_, hw1, rfl⟩, Sym2.mem_map.mpr ⟨_, hw2, rfl⟩⟩⟩
        have hM₂ : M₂ ∈ Cslib.Ramanujan.matchingsFinset G_s :=
          (Cslib.Ramanujan.mem_matchingsFinset G_s).mpr
            ⟨filter_subset _ _, fun e₁ he₁ e₂ he₂ hne w ⟨hw1, hw2⟩ =>
              hdisj _ (mem_filter.mp he₁).right _ (mem_filter.mp he₂).right
                (fun h => hne (Sym2.map.injective emb_s.injective h)) (emb_s w)
                ⟨Sym2.mem_map.mpr ⟨_, hw1, rfl⟩, Sym2.mem_map.mpr ⟨_, hw2, rfl⟩⟩⟩
        refine ⟨(M₁, M₂), mem_product.mpr ⟨hM₁, hM₂⟩, ?_⟩
        ext e
        simp only [mem_union, mem_image, M₁, M₂, mem_filter]
        constructor
        · rintro (⟨_, ⟨_, hm⟩, rfl⟩ | ⟨_, ⟨_, hm⟩, rfl⟩) <;> exact hm
        · intro heM
          have hadj := G_all.mem_edgeFinset.mp (hsub heM)
          induction e using Sym2.ind with
          | _ x y =>
            have hsame : π x.val = π y.val := hclosed hadj
            rcases mem_insert.mp x.property with h_eq_a | h_in_s
            · left
              let e' : Sym2 V_a := s(⟨x.val, h_eq_a⟩, ⟨y.val, hsame.symm.trans h_eq_a⟩)
              exact ⟨e', ⟨SimpleGraph.mem_edgeFinset.mpr hadj, heM⟩, rfl⟩
            · right
              have hy_in_s : π y.val ∈ s := by rw [← hsame]; exact h_in_s
              let e' : Sym2 V_s := s(⟨x.val, h_in_s⟩, ⟨y.val, hy_in_s⟩)
              exact ⟨e', ⟨SimpleGraph.mem_edgeFinset.mpr hadj, heM⟩, rfl⟩
      · rintro ⟨M₁, M₂⟩ hP
        have hdisj_img : Disjoint (M₁.image (Sym2.map emb_a)) (M₂.image (Sym2.map emb_s)) := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          obtain ⟨e₁, _, rfl⟩ := mem_image.mp he1
          obtain ⟨e₂, _, heq⟩ := mem_image.mp he2
          induction e₁ using Sym2.ind with
          | _ x y =>
            have hm1 : emb_a x ∈ Sym2.map emb_a s(x, y) :=
              Sym2.mem_map.mpr ⟨_, Sym2.mem_mk_left x y, rfl⟩
            exact hdisj_as s(x, y) e₂ (emb_a x) ⟨hm1, heq ▸ hm1⟩
        have hcard_u : (M₁.image (Sym2.map emb_a) ∪ M₂.image (Sym2.map emb_s)).card =
            M₁.card + M₂.card := by
          rw [Finset.card_union_of_disjoint hdisj_img,
            Finset.card_image_of_injective M₁ (Sym2.map.injective emb_a.injective),
            Finset.card_image_of_injective M₂ (Sym2.map.injective emb_s.injective)]
        have h2_1 : 2 * M₁.card ≤ Fintype.card V_a :=
          two_mul_card_le_of_isMatching (mem_product.mp hP).left
        have h2_2 : 2 * M₂.card ≤ Fintype.card V_s :=
          two_mul_card_le_of_isMatching (mem_product.mp hP).right
        dsimp only
        change (-1 : ℝ) ^ M₁.card • Polynomial.X ^ (Fintype.card V_a - 2 * M₁.card) *
          (-1 : ℝ) ^ M₂.card • Polynomial.X ^ (Fintype.card V_s - 2 * M₂.card) =
          (-1 : ℝ) ^ _ • Polynomial.X ^ (Fintype.card V_all - 2 * _)
        rw [hcard_u, hcard_sum, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
          Polynomial.smul_eq_C_mul, pow_add, map_mul,
          show Fintype.card V_a + Fintype.card V_s - 2 * (M₁.card + M₂.card) =
            (Fintype.card V_a - 2 * M₁.card) + (Fintype.card V_s - 2 * M₂.card) by omega,
          pow_add]
        ring
  have hiso_univ : G ≃g G.induce {x : V | π x ∈ (univ : Finset ι)} :=
    { toFun := fun x => ⟨x, mem_univ (π x)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  rw [Cslib.Ramanujan.matchingPoly_congr_iso hiso_univ, hfin univ]

/-- First vertex of a simple path starting at `u` is `u`. -/
private theorem IsSimplePathFrom.head_eq {V : Type*} {G : SimpleGraph V} {u : V} {l : List V}
    (h : IsSimplePathFrom G u l) : l.head? = some u := by
  induction h with
  | base => rfl
  | @snoc l' _ _ hp _ _ _ ih =>
    cases l' with
    | nil => exact absurd rfl hp.ne_nil
    | cons a t => simpa using ih

private theorem isSimplePathFrom_cons_cons_adj_aux {V : Type*} {G : SimpleGraph V} {u v : V} :
    ∀ t : List V, IsSimplePathFrom G u (u :: v :: t) → G.Adj u v := by
  intro t
  induction t using List.reverseRecOn with
  | nil =>
    intro h
    have hsnoc : IsSimplePathFrom G u ([u] ++ [v]) := h
    obtain ⟨x, _, hlast, hadj, _⟩ := isSimplePathFrom_snoc_inv hsnoc (by simp)
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    rwa [← hlast] at hadj
  | append_singleton t' z ih =>
    intro h
    have hsnoc : IsSimplePathFrom G u ((u :: v :: t') ++ [z]) := by simpa using h
    obtain ⟨_, hp', _, _, _⟩ := isSimplePathFrom_snoc_inv hsnoc (by simp)
    exact ih hp'

private theorem isSimplePathFrom_cons_cons_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    {t : List V} (h : IsSimplePathFrom G u (u :: v :: t)) :
    G.Adj u v ∧ ∀ w ∈ v :: t, w ≠ u :=
  ⟨isSimplePathFrom_cons_cons_adj_aux t h,
    fun _ hw hwu => (List.nodup_cons.mp h.nodup).left (hwu ▸ hw)⟩

private theorem getLast?_cons_map_eq {α β : Type*} (u : β) (f : α → β) {l : List α} (hl : l ≠ []) :
    (u :: l.map f).getLast? = (l.getLast?).map f := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    rw [List.map_cons, List.getLast?_cons_cons, ← List.map_cons, List.getLast?_map]

private theorem list_map_prefix_iff_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) (a b : List α) :
    List.map f a <+: List.map f b ↔ a <+: b := by
  constructor
  · rintro ⟨t, ht⟩
    have h1 : a = b.take a.length := by
      apply List.map_injective_iff.mpr hf
      rw [List.map_take, ← ht]
      conv_rhs => rw [← List.length_map (f := f)]
      exact List.take_left.symm
    rw [h1]
    exact List.take_prefix a.length b
  · exact fun h => h.map f

/-- Decomposition of non-root paths in `pathTreeFinset G u` as `u :: q.map Subtype.val` where
`q ∈ pathTreeFinset (G \ {u}) v` for a unique neighbor `v ∈ G.neighborFinset u`. -/
private theorem isSimplePathFrom_cons_iff {V : Type*}
    {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    {q : List {w : V | w ≠ u}} (hq_head : q.head? = some ⟨v, huv.ne.symm⟩) :
    IsSimplePathFrom G u (u :: q.map Subtype.val) ↔
      IsSimplePathFrom (G.induce {w : V | w ≠ u}) ⟨v, huv.ne.symm⟩ q := by
  constructor
  · intro hp
    induction q using List.reverseRecOn with
    | nil => simp at hq_head
    | append_singleton q' z ih =>
      by_cases hq'0 : q' = []
      · subst hq'0
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hq_head
        subst hq_head
        exact .base
      · have hq'_head : q'.head? = some ⟨v, huv.ne.symm⟩ := by
          cases q' with
          | nil => exact absurd rfl hq'0
          | cons a t => simpa using hq_head
        have hsnoc : IsSimplePathFrom G u ((u :: q'.map Subtype.val) ++ [z.val]) := by
          simpa [List.map_append] using hp
        obtain ⟨x, hp', hlast_u, hadj_xz, hnot_z⟩ := isSimplePathFrom_snoc_inv hsnoc (by simp)
        rw [getLast?_cons_map_eq u Subtype.val hq'0] at hlast_u
        have hlast_q' : ∃ x' : {w : V | w ≠ u}, q'.getLast? = some x' ∧ x'.val = x := by
          rcases h : q'.getLast? with _ | x'
          · rw [h] at hlast_u; simp at hlast_u
          · rw [h] at hlast_u
            simp only [Option.map_some, Option.some.injEq] at hlast_u
            exact ⟨x', rfl, hlast_u⟩
        obtain ⟨x', hx'_last, rfl⟩ := hlast_q'
        have hz_not : z ∉ q' := fun hz =>
          hnot_z (List.mem_cons_of_mem u (List.mem_map_of_mem hz))
        exact .snoc (ih hq'_head hp') hx'_last hadj_xz hz_not
  · intro hq
    induction hq with
    | base =>
      have : [u, v] = [u] ++ [v] := rfl
      rw [List.map_singleton, this]
      exact .snoc .base rfl huv (by simp [huv.ne.symm])
    | @snoc l' x y hq' hlast hadj hnot ih =>
      have hl'_head : l'.head? = some ⟨v, huv.ne.symm⟩ := hq'.head_eq
      rw [List.map_append, List.map_singleton, ← List.cons_append]
      have hlast_u : (u :: List.map Subtype.val l').getLast? = some x.val := by
        rw [getLast?_cons_map_eq u Subtype.val hq'.ne_nil, hlast]; rfl
      have hnot_u : y.val ∉ u :: List.map Subtype.val l' := by
        simp only [List.mem_cons, List.mem_map, not_or]
        refine ⟨y.property, ?_⟩
        rintro ⟨z, hz, hval⟩
        exact hnot (Subtype.ext hval ▸ hz)
      exact .snoc (ih hl'_head) hlast_u hadj hnot_u

/-- Non-dependent second-vertex selector on `List V` (`v` on `x :: v :: t`, fallback `u`). -/
private def secondVertD {V : Type*} (u : V) (l : List V) : V :=
  (l.drop 1).headD u

/-- Extract the second vertex `v ∈ G.neighborFinset u` of a non-root path in `pathTreeFinset`. -/
private def nonRootSecondVert {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (p : {p : pathTreeFinset G u | p.val ≠ [u]}) :
    {v : V // v ∈ G.neighborFinset u} :=
  ⟨secondVertD u p.val.val, by
    have hp := (mem_pathTreeFinset_iff G u _).mp p.val.property
    cases hl : p.val.val with
    | nil => exact absurd hl hp.ne_nil
    | cons x rest =>
      have hh := hp.head_eq
      rw [hl, List.head?_cons, Option.some.injEq] at hh
      subst x
      cases rest with
      | nil => exact absurd hl p.property
      | cons v t =>
        rw [hl] at hp
        exact (SimpleGraph.mem_neighborFinset G u v).mpr (isSimplePathFrom_cons_cons_adj hp).left⟩

private theorem nonRootSecondVert_closed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    ⦃p₁ p₂ : {p : pathTreeFinset G u | p.val ≠ [u]}⦄
    (hadj : ((godsilPathTree G u).induce {p : pathTreeFinset G u | p.val ≠ [u]}).Adj p₁ p₂) :
    nonRootSecondVert G u p₁ = nonRootSecondVert G u p₂ := by
  have hlen2 : ∀ p : {p : pathTreeFinset G u | p.val ≠ [u]}, 2 ≤ p.val.val.length := fun p => by
    have hp := (mem_pathTreeFinset_iff G u _).mp p.val.property
    cases hl : p.val.val with
    | nil => exact absurd hl hp.ne_nil
    | cons x rest =>
      have hh := hp.head_eq
      rw [hl, List.head?_cons, Option.some.injEq] at hh
      subst hh
      cases rest with
      | nil => exact absurd hl p.property
      | cons y t => simp
  have hpre_eq : ∀ {a b : List V}, 2 ≤ a.length → a <+: b → secondVertD u a = secondVertD u b := by
    rintro (_ | ⟨x, _ | ⟨y, t⟩⟩) b hlen ⟨r, hr⟩
    · simp at hlen
    · simp at hlen
    · rw [← hr]; rfl
  ext1
  change secondVertD u p₁.val.val = secondVertD u p₂.val.val
  change (godsilPathTree G u).Adj p₁.val p₂.val at hadj
  rcases hadj with ⟨_, hpre⟩ | ⟨_, hpre⟩
  · exact hpre_eq (hlen2 p₁) hpre
  · exact (hpre_eq (hlen2 p₂) hpre).symm

/-- Isomorphism between the `v`-fiber of `(godsilPathTree G u) \ {[u]}` and
`godsilPathTree (G \ {u}) v`. -/
private def godsilFiberIso {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (v : {v : V // v ∈ G.neighborFinset u}) :
    let G' := G.induce {w : V | w ≠ u}
    let huv : G.Adj u v.val := (SimpleGraph.mem_neighborFinset G u v.val).mp v.property
    let F_u := (godsilPathTree G u).induce {p : pathTreeFinset G u | p.val ≠ [u]}
    godsilPathTree G' ⟨v.val, huv.ne.symm⟩ ≃g
      F_u.induce {p | nonRootSecondVert G u p = v} := by
  intro G' huv F_u
  have hmem_cons : ∀ q : pathTreeFinset G' ⟨v.val, huv.ne.symm⟩,
      u :: q.val.map Subtype.val ∈ pathTreeFinset G u := fun q => by
    have hq := (mem_pathTreeFinset_iff G' _ q.val).mp q.property
    exact (mem_pathTreeFinset_iff G u _).mpr ((isSimplePathFrom_cons_iff huv hq.head_eq).mpr hq)
  have hne_root : ∀ q : pathTreeFinset G' ⟨v.val, huv.ne.symm⟩,
      u :: q.val.map Subtype.val ≠ [u] := fun q h => by
    have hq := (mem_pathTreeFinset_iff G' _ q.val).mp q.property
    have ht : q.val.map Subtype.val = [] := List.cons.inj h |>.right
    exact hq.ne_nil (List.map_eq_nil_iff.mp ht)
  have hsnd_eq : ∀ q : pathTreeFinset G' ⟨v.val, huv.ne.symm⟩,
      nonRootSecondVert G u
        ⟨⟨u :: q.val.map Subtype.val, hmem_cons q⟩, hne_root q⟩ = v := fun q => by
    have hq := (mem_pathTreeFinset_iff G' _ q.val).mp q.property
    obtain ⟨a, t, hq_eq⟩ := List.exists_cons_of_ne_nil hq.ne_nil
    have hh := hq.head_eq
    rw [hq_eq, List.head?_cons, Option.some.injEq] at hh
    subst a
    ext1
    change secondVertD u (u :: List.map Subtype.val q.val) = v.val
    rw [hq_eq]
    rfl
  have htail_ne_u : ∀ (p : {p : {p : pathTreeFinset G u | p.val ≠ [u]} |
      nonRootSecondVert G u p = v}) (w : V), w ∈ p.val.val.val.tail → w ≠ u := fun p w hw => by
    have hp := (mem_pathTreeFinset_iff G u _).mp p.val.val.property
    cases hl : p.val.val.val with
    | nil => exact absurd hl hp.ne_nil
    | cons x rest =>
      have hh := hp.head_eq
      rw [hl, List.head?_cons, Option.some.injEq] at hh
      subst x
      cases rest with
      | nil => exact absurd hl p.val.property
      | cons y t =>
        rw [hl] at hp
        rw [hl, List.tail_cons] at hw
        exact (isSimplePathFrom_cons_cons_adj hp).right w hw
  have hpmap_mem : ∀ p : {p : {p : pathTreeFinset G u | p.val ≠ [u]} |
      nonRootSecondVert G u p = v},
      p.val.val.val.tail.pmap (fun w hw => (⟨w, hw⟩ : {w : V | w ≠ u})) (htail_ne_u p) ∈
        pathTreeFinset G' ⟨v.val, huv.ne.symm⟩ := fun p => by
    have hp := (mem_pathTreeFinset_iff G u _).mp p.val.val.property
    have hv_eq : secondVertD u p.val.val.val = v.val := congrArg Subtype.val p.property
    let q_list : List {w : V | w ≠ u} :=
      p.val.val.val.tail.pmap (fun w hw => ⟨w, hw⟩) (htail_ne_u p)
    have hmap_tail : q_list.map Subtype.val = p.val.val.val.tail := by
      dsimp only [q_list]
      rw [List.map_pmap, List.pmap_eq_map, List.map_id']
    change q_list ∈ _
    cases hl : p.val.val.val with
    | nil => exact absurd hl hp.ne_nil
    | cons x rest =>
      have hh := hp.head_eq
      rw [hl, List.head?_cons, Option.some.injEq] at hh
      subst x
      cases rest with
      | nil => exact absurd hl p.val.property
      | cons y t =>
        rw [hl] at hv_eq hmap_tail
        simp only [secondVertD, List.drop_one, List.tail_cons, List.headD_cons] at hv_eq
        subst y
        have hmap_q : q_list.map Subtype.val = v.val :: t := hmap_tail
        have hhead_q : q_list.head? = some ⟨v.val, huv.ne.symm⟩ := by
          have h1 := congrArg List.head? hmap_q
          rcases hqh : q_list with _ | ⟨a, _⟩
          · simp [hqh] at hmap_q
          · rw [hqh] at h1
            simp only [List.map_cons, List.head?_cons, Option.some.injEq] at h1
            simp only [List.head?_cons, Option.some.injEq]
            exact Subtype.ext h1
        rw [hl, ← hmap_q] at hp
        exact (mem_pathTreeFinset_iff G' _ _).mpr
          ((isSimplePathFrom_cons_iff huv hhead_q).mp hp)
  refine
    { toFun := fun q => ⟨⟨⟨u :: q.val.map Subtype.val, hmem_cons q⟩, hne_root q⟩, hsnd_eq q⟩
      invFun := fun p =>
        ⟨p.val.val.val.tail.pmap (fun w hw => ⟨w, hw⟩) (htail_ne_u p), hpmap_mem p⟩
      left_inv := fun q => by
        ext1
        dsimp only
        have h : ∀ (L : List {w : V | w ≠ u}) (H : ∀ w ∈ L.map Subtype.val, w ≠ u),
            (L.map Subtype.val).pmap (fun w hw => (⟨w, hw⟩ : {w : V | w ≠ u})) H = L := by
          intro L
          induction L with
          | nil => intro _; rfl
          | cons a t ih =>
            intro H
            simp only [List.map_cons, List.pmap, Subtype.eta, List.cons.injEq, true_and]
            exact ih _
        exact h q.val _
      right_inv := fun p => by
        ext1; ext1; ext1
        dsimp only
        have hp := (mem_pathTreeFinset_iff G u _).mp p.val.val.property
        have hmap_pmap : ∀ (L : List V) (H : ∀ w ∈ L, w ≠ u),
            (L.pmap (fun w hw => (⟨w, hw⟩ : {w : V | w ≠ u})) H).map Subtype.val = L := by
          intro L
          induction L with
          | nil => intro _; rfl
          | cons a t ih => intro H; simp only [List.pmap, List.map_cons, ih]
        rw [hmap_pmap]
        cases hl : p.val.val.val with
        | nil => exact absurd hl hp.ne_nil
        | cons x rest =>
          have hh := hp.head_eq
          rw [hl, List.head?_cons, Option.some.injEq] at hh
          subst hh
          rfl
      map_rel_iff' := fun {q₁ q₂} => by
        change (godsilPathTree G u).Adj ⟨u :: q₁.val.map Subtype.val, _⟩
            ⟨u :: q₂.val.map Subtype.val, _⟩ ↔
          (godsilPathTree G' _).Adj q₁ q₂
        dsimp only [godsilPathTree]
        rw [List.length_cons, List.length_cons, List.length_map, List.length_map,
          List.cons_prefix_cons, List.cons_prefix_cons,
          list_map_prefix_iff_of_injective Subtype.val_injective,
          list_map_prefix_iff_of_injective Subtype.val_injective]
        simp only [Nat.add_right_cancel_iff, true_and] }

private theorem godsilFiberIso_apply_list {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (v : {v : V // v ∈ G.neighborFinset u})
    (q : pathTreeFinset (G.induce {w : V | w ≠ u})
      ⟨v.val, ((SimpleGraph.mem_neighborFinset G u v.val).mp v.property).ne.symm⟩) :
    (godsilFiberIso G u v q).val.val.val = u :: q.val.map Subtype.val :=
  rfl

private theorem godsil_matchingPoly_del_root_and_child {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (w₀ : W)
    (v₀ : {v : W // v ∈ H.neighborFinset w₀}) :
    let H' := H.induce {v : W | v ≠ w₀}
    let T_0 := godsilPathTree H w₀
    let r_0 : pathTreeFinset H w₀ := ⟨[w₀], (mem_pathTreeFinset_iff H w₀ [w₀]).mpr .base⟩
    let child (v : {v : W // v ∈ H.neighborFinset w₀}) : pathTreeFinset H w₀ :=
      ⟨[w₀, v.val], (mem_pathTreeFinset_iff H w₀ _).mpr
        (.snoc .base rfl ((SimpleGraph.mem_neighborFinset H w₀ v.val).mp v.property)
          (by simp [((SimpleGraph.mem_neighborFinset H w₀ v.val).mp v.property).ne.symm]))⟩
    let T' (v : {v : W // v ∈ H.neighborFinset w₀}) :=
      godsilPathTree H' ⟨v.val, ((SimpleGraph.mem_neighborFinset H w₀ v.val).mp v.property).ne.symm⟩
    let F' (v : {v : W // v ∈ H.neighborFinset w₀}) :=
      (T' v).induce {q | q.val ≠ [⟨v.val,
        ((SimpleGraph.mem_neighborFinset H w₀ v.val).mp v.property).ne.symm⟩]}
    Cslib.Ramanujan.matchingPoly (T_0.induce {p | p ≠ r_0 ∧ p ≠ child v₀}) =
      Cslib.Ramanujan.matchingPoly (F' v₀) *
        ∏ v ∈ (univ : Finset {v : W // v ∈ H.neighborFinset w₀}).erase v₀,
          Cslib.Ramanujan.matchingPoly (T' v) := by
  classical
  intro H' T_0 r_0 child T' F'
  let N_0 := {v : W // v ∈ H.neighborFinset w₀}
  let G_del2 := T_0.induce {p | p ≠ r_0 ∧ p ≠ child v₀}
  let π₂ (p : {p : pathTreeFinset H w₀ | p ≠ r_0 ∧ p ≠ child v₀}) : N_0 :=
    nonRootSecondVert H w₀ ⟨p.val, fun h => p.property.left (Subtype.ext h)⟩
  have hπ₂_closed : ∀ ⦃a b⦄, G_del2.Adj a b → π₂ a = π₂ b := fun a b hadj =>
    nonRootSecondVert_closed H w₀ hadj
  have hprod := matchingPoly_eq_prod_fibers G_del2 π₂ hπ₂_closed
  rw [hprod, ← Finset.mul_prod_erase univ _ (mem_univ v₀)]
  have hfirst : Cslib.Ramanujan.matchingPoly (G_del2.induce {x | π₂ x = v₀}) =
      Cslib.Ramanujan.matchingPoly (F' v₀) := by
    symm
    let iso0 := godsilFiberIso H w₀ v₀
    have hto_ne_r0 : ∀ q : {q // q.val ≠ [⟨v₀.val,
        ((SimpleGraph.mem_neighborFinset H w₀ v₀.val).mp v₀.property).ne.symm⟩]},
        (iso0 q.val).val.val ≠ r_0 := fun q h =>
      (iso0 q.val).val.property (congrArg Subtype.val h)
    have hto_ne_c0 : ∀ q : {q // q.val ≠ [⟨v₀.val,
        ((SimpleGraph.mem_neighborFinset H w₀ v₀.val).mp v₀.property).ne.symm⟩]},
        (iso0 q.val).val.val ≠ child v₀ := fun q h => by
      have hval := congrArg Subtype.val h
      rw [godsilFiberIso_apply_list] at hval
      dsimp only [child] at hval
      have htl := (List.cons.inj hval).right
      cases hq : q.val.val with
      | nil => exact absurd hq ((mem_pathTreeFinset_iff H' _ _).mp q.val.property).ne_nil
      | cons a t =>
        rw [hq] at htl
        simp only [List.map_cons, List.cons.injEq] at htl
        have ht0 : t = [] := List.map_eq_nil_iff.mp htl.right
        subst ht0
        exact q.property (hq.trans (congrArg (· :: []) (Subtype.ext htl.left)))
    have hinv_ne : ∀ p : {p : {p | p ≠ r_0 ∧ p ≠ child v₀} | π₂ p = v₀},
        (iso0.symm ⟨⟨p.val.val, fun h => p.val.property.left (Subtype.ext h)⟩,
          p.property⟩).val ≠
          [⟨v₀.val, ((SimpleGraph.mem_neighborFinset H w₀ v₀.val).mp v₀.property).ne.symm⟩] :=
        fun p h => by
      apply p.val.property.right
      ext1
      have hr := congrArg (fun z => z.val.val.val)
        (iso0.apply_symm_apply ⟨⟨p.val.val, fun h0 => p.val.property.left (Subtype.ext h0)⟩,
          p.property⟩)
      dsimp only at hr
      rw [← hr, godsilFiberIso_apply_list, h]
      rfl
    exact Cslib.Ramanujan.matchingPoly_congr_iso
      { toFun := fun q => ⟨⟨(iso0 q.val).val.val, hto_ne_r0 q, hto_ne_c0 q⟩,
          (iso0 q.val).property⟩
        invFun := fun p =>
          ⟨iso0.symm ⟨⟨p.val.val, fun h => p.val.property.left (Subtype.ext h)⟩, p.property⟩,
            hinv_ne p⟩
        left_inv := fun q => Subtype.ext (iso0.left_inv q.val)
        right_inv := fun p => by
          ext1; ext1
          exact congrArg (fun z => z.val.val)
            (iso0.right_inv ⟨⟨p.val.val, _⟩, p.property⟩)
        map_rel_iff' := fun {q₁ q₂} => iso0.map_rel_iff }
  have hrest : ∀ v ∈ (univ : Finset N_0).erase v₀,
      Cslib.Ramanujan.matchingPoly (G_del2.induce {x | π₂ x = v}) =
        Cslib.Ramanujan.matchingPoly (T' v) := by
    intro v hv
    have hv_ne : v ≠ v₀ := Finset.ne_of_mem_erase hv
    symm
    let iso_v := godsilFiberIso H w₀ v
    have hto_ne_c : ∀ q, (iso_v q).val.val ≠ child v₀ := fun q h => by
      have hlist := congrArg Subtype.val h
      rw [godsilFiberIso_apply_list] at hlist
      have hsnd := congrArg (secondVertD w₀) hlist
      have h1 : secondVertD w₀ (iso_v q).val.val.val = v.val :=
        congrArg Subtype.val (iso_v q).property
      rw [godsilFiberIso_apply_list] at h1
      have h2 : secondVertD w₀ (child v₀).val = v₀.val := rfl
      exact hv_ne (Subtype.ext (h1.symm.trans (hsnd.trans h2)))
    exact Cslib.Ramanujan.matchingPoly_congr_iso
      { toFun := fun q =>
          ⟨⟨(iso_v q).val.val,
            fun h => (iso_v q).val.property (congrArg Subtype.val h),
            hto_ne_c q⟩,
            (iso_v q).property⟩
        invFun := fun p =>
          iso_v.symm ⟨⟨p.val.val, fun h => p.val.property.left (Subtype.ext h)⟩, p.property⟩
        left_inv := fun q => iso_v.left_inv q
        right_inv := fun p => by
          ext1; ext1
          exact congrArg (fun z => z.val.val)
            (iso_v.right_inv ⟨⟨p.val.val, _⟩, p.property⟩)
        map_rel_iff' := iso_v.map_rel_iff }
  rw [hfirst, Finset.prod_congr rfl hrest]

/-- Path-tree ratio identity by strong induction on `|W|`. -/
private theorem godsil_matchingPoly_mul_eq_ind :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (w₀ : W),
      Fintype.card W = n →
      Cslib.Ramanujan.matchingPoly H *
          Cslib.Ramanujan.matchingPoly
            ((godsilPathTree H w₀).induce {p : pathTreeFinset H w₀ | p.val ≠ [w₀]}) =
        Cslib.Ramanujan.matchingPoly (H.induce {v : W | v ≠ w₀}) *
          Cslib.Ramanujan.matchingPoly (godsilPathTree H w₀) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ H _ w₀ hcard
    classical
    let H' := H.induce {v : W | v ≠ w₀}
    let T_0 := godsilPathTree H w₀
    let F_0 := T_0.induce {p : pathTreeFinset H w₀ | p.val ≠ [w₀]}
    let r_0 : pathTreeFinset H w₀ := ⟨[w₀], (mem_pathTreeFinset_iff H w₀ [w₀]).mpr .base⟩
    let N_0 := {v : W // v ∈ H.neighborFinset w₀}
    have hcard_H' : Fintype.card {v : W | v ≠ w₀} < n := by
      rw [← hcard]
      exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
        fun hsurj => by obtain ⟨v, hv⟩ := hsurj w₀; exact v.property hv
    let T' (v : N_0) :=
      godsilPathTree H' ⟨v.val, ((SimpleGraph.mem_neighborFinset H w₀ v.val).mp v.property).ne.symm⟩
    let F' (v : N_0) :=
      (T' v).induce {q | q.val ≠ [⟨v.val,
        ((SimpleGraph.mem_neighborFinset H w₀ v.val).mp v.property).ne.symm⟩]}
    have hF0_prod : Cslib.Ramanujan.matchingPoly F_0 =
        ∏ v : N_0, Cslib.Ramanujan.matchingPoly (T' v) := by
      rw [matchingPoly_eq_prod_fibers F_0 (nonRootSecondVert H w₀) (nonRootSecondVert_closed H w₀)]
      exact Finset.prod_congr rfl fun v _ =>
        (Cslib.Ramanujan.matchingPoly_congr_iso (godsilFiberIso H w₀ v)).symm
    let child (v : N_0) : pathTreeFinset H w₀ :=
      ⟨[w₀, v.val], (mem_pathTreeFinset_iff H w₀ _).mpr
        (.snoc .base rfl ((SimpleGraph.mem_neighborFinset H w₀ v.val).mp v.property)
          (by simp [((SimpleGraph.mem_neighborFinset H w₀ v.val).mp v.property).ne.symm]))⟩
    have hchild_inj : Function.Injective child := fun v₁ v₂ h => by
      have := congrArg Subtype.val h
      simp only [child, List.cons.injEq, true_and] at this
      exact Subtype.ext this.left
    have hnb_r0 : T_0.neighborFinset r_0 = (univ : Finset N_0).image child := by
      ext p
      simp only [SimpleGraph.mem_neighborFinset, mem_image, mem_univ, true_and]
      constructor
      · intro hadj
        rcases hadj with ⟨hlen, hpre⟩ | ⟨hlen, _⟩
        · obtain ⟨y, hy⟩ := prefix_len_add_one_eq_append hlen hpre
          have hp_path := (mem_pathTreeFinset_iff H w₀ p.val).mp p.property
          dsimp only [r_0] at hy
          rw [hy] at hp_path
          obtain ⟨x, _, hlast, hadj_xy, _⟩ := isSimplePathFrom_snoc_inv hp_path (by simp)
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst x
          refine ⟨⟨y, (SimpleGraph.mem_neighborFinset H w₀ y).mpr hadj_xy⟩, ?_⟩
          ext1; exact hy.symm
        · have hp_pos := ((mem_pathTreeFinset_iff H w₀ p.val).mp p.property).length_pos
          have hr_len : r_0.val.length = 1 := rfl
          omega
      · rintro ⟨v, rfl⟩
        exact Or.inl ⟨rfl, ⟨[v.val], rfl⟩⟩
    have hT0_del1 : Cslib.Ramanujan.matchingPoly (T_0.induce {p | p ≠ r_0}) =
        Cslib.Ramanujan.matchingPoly F_0 :=
      Cslib.Ramanujan.matchingPoly_congr_iso
        { toFun := fun p => ⟨p.val, fun h => p.property (Subtype.ext h)⟩
          invFun := fun p => ⟨p.val, fun h => p.property (congrArg Subtype.val h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
    have hT0_rec : Cslib.Ramanujan.matchingPoly T_0 =
        Polynomial.X * Cslib.Ramanujan.matchingPoly F_0 -
        ∑ v₀ : N_0, Cslib.Ramanujan.matchingPoly (F' v₀) *
          ∏ v ∈ (univ : Finset N_0).erase v₀, Cslib.Ramanujan.matchingPoly (T' v) := by
      rw [Cslib.Ramanujan.matchingPoly_eq_sub_sum T_0 r_0, hT0_del1, hnb_r0,
        Finset.sum_image (fun a _ b _ h => hchild_inj h)]
      have hsum_eq :
          ∑ v₀ : N_0, Cslib.Ramanujan.matchingPoly (T_0.induce {p | p ≠ r_0 ∧ p ≠ child v₀}) =
          ∑ v₀ : N_0, Cslib.Ramanujan.matchingPoly (F' v₀) *
            ∏ v ∈ (univ : Finset N_0).erase v₀, Cslib.Ramanujan.matchingPoly (T' v) :=
        Finset.sum_congr rfl fun v₀ _ => by
          simpa only [T_0, r_0, child, T', F', H'] using
            godsil_matchingPoly_del_root_and_child H w₀ v₀
      rw [hsum_eq]
    have hH_rec : Cslib.Ramanujan.matchingPoly H =
        Polynomial.X * Cslib.Ramanujan.matchingPoly H' -
        ∑ v₀ : N_0, Cslib.Ramanujan.matchingPoly (H.induce {w : W | w ≠ w₀ ∧ w ≠ v₀.val}) := by
      rw [Cslib.Ramanujan.matchingPoly_eq_sub_sum H w₀]
      congr 1
      exact (Finset.sum_coe_sort (H.neighborFinset w₀)
        (fun x => Cslib.Ramanujan.matchingPoly (H.induce {w : W | w ≠ w₀ ∧ w ≠ x}))).symm
    have hsum_mul :
        (∑ v₀ : N_0, Cslib.Ramanujan.matchingPoly (H.induce {w : W | w ≠ w₀ ∧ w ≠ v₀.val})) *
          Cslib.Ramanujan.matchingPoly F_0 =
        Cslib.Ramanujan.matchingPoly H' *
          ∑ v₀ : N_0, Cslib.Ramanujan.matchingPoly (F' v₀) *
            ∏ v ∈ (univ : Finset N_0).erase v₀, Cslib.Ramanujan.matchingPoly (T' v) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₀ _ => ?_
      have hv₀_adj := (SimpleGraph.mem_neighborFinset H w₀ v₀.val).mp v₀.property
      let v₀' : {v : W | v ≠ w₀} := ⟨v₀.val, hv₀_adj.ne.symm⟩
      have hih := ih _ hcard_H' H' v₀' rfl
      have hiso_H2 : H'.induce {z : {v : W | v ≠ w₀} | z ≠ v₀'} ≃g
          H.induce {w : W | w ≠ w₀ ∧ w ≠ v₀.val} :=
        { toFun := fun z => ⟨z.val.val, z.val.property, fun h => z.property (Subtype.ext h)⟩
          invFun := fun w => ⟨⟨w.val, w.property.left⟩,
            fun h => w.property.right (congrArg Subtype.val h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      rw [Cslib.Ramanujan.matchingPoly_congr_iso hiso_H2] at hih
      change _ = Cslib.Ramanujan.matchingPoly H' *
        (Cslib.Ramanujan.matchingPoly (F' v₀) * _)
      rw [← mul_assoc, hih, hF0_prod,
        ← Finset.mul_prod_erase univ _ (mem_univ v₀)]
      ring
    rw [hH_rec, hT0_rec, sub_mul, mul_sub, hsum_mul]
    ring

private theorem godsil_matchingPoly_dvd_ind :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (w₀ : W),
      Fintype.card W = n → H.Connected →
      Cslib.Ramanujan.matchingPoly H ∣
        Cslib.Ramanujan.matchingPoly (godsilPathTree H w₀) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ H _ w₀ hcard hconn
    classical
    let H' := H.induce {v : W | v ≠ w₀}
    let T_0 := godsilPathTree H w₀
    let F_0 := T_0.induce {p : pathTreeFinset H w₀ | p.val ≠ [w₀]}
    let N_0 := {v : W // v ∈ H.neighborFinset w₀}
    let T' (v : N_0) :=
      godsilPathTree H' ⟨v.val, ((SimpleGraph.mem_neighborFinset H w₀ v.val).mp v.property).ne.symm⟩
    have hF0_prod : Cslib.Ramanujan.matchingPoly F_0 =
        ∏ v : N_0, Cslib.Ramanujan.matchingPoly (T' v) := by
      rw [matchingPoly_eq_prod_fibers F_0 (nonRootSecondVert H w₀) (nonRootSecondVert_closed H w₀)]
      exact Finset.prod_congr rfl fun v _ =>
        (Cslib.Ramanujan.matchingPoly_congr_iso (godsilFiberIso H w₀ v)).symm
    let : Fintype H'.ConnectedComponent := Fintype.ofFinite H'.ConnectedComponent
    have hH'_prod : Cslib.Ramanujan.matchingPoly H' =
        ∏ c : H'.ConnectedComponent,
          Cslib.Ramanujan.matchingPoly (H'.induce {x | H'.connectedComponentMk x = c}) :=
      matchingPoly_eq_prod_fibers H' H'.connectedComponentMk
        fun _ _ hadj => SimpleGraph.ConnectedComponent.sound hadj.reachable
    have hex_nb_in_cc : ∀ c : H'.ConnectedComponent,
        ∃ v : N_0,
          H'.connectedComponentMk
            ⟨v.val, ((SimpleGraph.mem_neighborFinset H w₀ v.val).mp v.property).ne.symm⟩ = c := by
      intro c
      obtain ⟨z, rfl⟩ := c.exists_rep
      have hwalk_nb : ∀ {a b : W} (_ : H.Walk a b), b = w₀ → ∀ (ha : a ≠ w₀),
          ∃ v : N_0,
            H'.Reachable ⟨a, ha⟩
              ⟨v.val, ((SimpleGraph.mem_neighborFinset H w₀ v.val).mp v.property).ne.symm⟩ := by
        intro a b w_ab
        induction w_ab with
        | nil =>
          intro hbw ha
          exact absurd hbw ha
        | cons hadj_ay' w_rest ih_w =>
          rename_i a y' b
          intro hbw ha
          by_cases hy' : y' = w₀
          · subst y'
            exact ⟨⟨a, (SimpleGraph.mem_neighborFinset H w₀ a).mpr hadj_ay'.symm⟩,
              SimpleGraph.Reachable.refl _⟩
          · obtain ⟨v, hreach⟩ := ih_w hbw hy'
            have hadj' : H'.Adj ⟨a, ha⟩ ⟨y', hy'⟩ := hadj_ay'
            exact ⟨v, hadj'.reachable.trans hreach⟩
      obtain ⟨w_zw⟩ := hconn z.val w₀
      obtain ⟨v, hreach⟩ := hwalk_nb w_zw rfl z.property
      exact ⟨v, (SimpleGraph.ConnectedComponent.sound hreach).symm⟩
    choose rep_nb hrep_cc using hex_nb_in_cc
    have hrep_inj : Function.Injective rep_nb := fun c₁ c₂ h => by
      rw [← hrep_cc c₁, ← hrep_cc c₂, h]
    have hcc_dvd : ∀ c : H'.ConnectedComponent,
        Cslib.Ramanujan.matchingPoly (H'.induce {x | H'.connectedComponentMk x = c}) ∣
          Cslib.Ramanujan.matchingPoly (T' (rep_nb c)) := by
      intro c
      let H_c := H'.induce {x | H'.connectedComponentMk x = c}
      let v_c := rep_nb c
      let v_c' : {v : W | v ≠ w₀} :=
        ⟨v_c.val, ((SimpleGraph.mem_neighborFinset H w₀ v_c.val).mp v_c.property).ne.symm⟩
      let v_cc : {x : {v : W | v ≠ w₀} | H'.connectedComponentMk x = c} := ⟨v_c', hrep_cc c⟩
      have hHc_card : Fintype.card {x : {v : W | v ≠ w₀} | H'.connectedComponentMk x = c} < n := by
        rw [← hcard]
        exact Fintype.card_lt_of_injective_not_surjective
          (fun x => x.val.val)
          (fun _ _ h => Subtype.ext (Subtype.ext h))
          fun hsurj => by obtain ⟨x, hx⟩ := hsurj w₀; exact x.val.property hx
      have hHc_conn : H_c.Connected := by
        refine @SimpleGraph.Connected.mk _ H_c (fun a b => ?_) ⟨v_cc⟩
        have hreach' : H'.Reachable a.val b.val :=
          SimpleGraph.ConnectedComponent.exact (a.property.trans b.property.symm)
        obtain ⟨w⟩ := hreach'
        have hlift : ∀ {x y : {v : W | v ≠ w₀}} (_ : H'.Walk x y)
            (hx : H'.connectedComponentMk x = c) (hy : H'.connectedComponentMk y = c),
            H_c.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
          intro x y w₀_p
          induction w₀_p with
          | nil => intro _ _; exact SimpleGraph.Reachable.refl _
          | cons hadj_xz _ ih_p =>
            rename_i x z y _
            intro hx hy
            have hz : H'.connectedComponentMk z = c :=
              (SimpleGraph.ConnectedComponent.sound hadj_xz.reachable).symm.trans hx
            have hadj_c : H_c.Adj ⟨x, hx⟩ ⟨z, hz⟩ := hadj_xz
            exact hadj_c.reachable.trans (ih_p hz hy)
        exact hlift w a.property b.property
      have hdvd_c := ih _ hHc_card H_c v_cc rfl hHc_conn
      have hstay_cc : ∀ {q : List {v : W | v ≠ w₀}},
          IsSimplePathFrom H' v_c' q → ∀ z ∈ q, H'.connectedComponentMk z = c := by
        intro q hq
        induction hq with
        | base =>
          intro z hz
          rw [List.mem_singleton.mp hz]
          exact hrep_cc c
        | @snoc l' x y _ hlast hadj_xy _ ih_q =>
          intro z hz
          rcases List.mem_append.mp hz with hzl | hzy
          · exact ih_q z hzl
          · rw [List.mem_singleton.mp hzy]
            have hx_c : H'.connectedComponentMk x = c := ih_q x (List.mem_of_getLast? hlast)
            exact (SimpleGraph.ConnectedComponent.sound hadj_xy.reachable).symm.trans hx_c
      have hpath_iff : ∀ (q : List {x : {v : W | v ≠ w₀} | H'.connectedComponentMk x = c}),
          IsSimplePathFrom H_c v_cc q ↔ IsSimplePathFrom H' v_c' (q.map Subtype.val) := by
        intro q
        constructor
        · intro hq
          induction hq with
          | base => exact .base
          | @snoc l' x y _ hlast hadj hnot ih_q =>
            rw [List.map_append, List.map_singleton]
            have hlast' : (l'.map Subtype.val).getLast? = some x.val := by
              rw [List.getLast?_map, hlast]; rfl
            have hnot' : y.val ∉ l'.map Subtype.val := by
              intro hmem
              obtain ⟨z, hz, hval⟩ := List.mem_map.mp hmem
              exact hnot (Subtype.ext hval ▸ hz)
            exact .snoc ih_q hlast' hadj hnot'
        · intro hq
          induction q using List.reverseRecOn with
          | nil => exact absurd rfl hq.ne_nil
          | append_singleton q' z ih_q =>
            by_cases hq'0 : q' = []
            · subst hq'0
              have hh := hq.head_eq
              simp only [List.nil_append, List.map_singleton, List.head?_cons,
                Option.some.injEq] at hh
              have hz_eq : z = v_cc := Subtype.ext hh
              subst hz_eq
              exact .base
            · rw [List.map_append, List.map_singleton] at hq
              obtain ⟨x, hq', hlast_m, hadj_xz, hnot_m⟩ :=
                isSimplePathFrom_snoc_inv hq (by simp [hq'0])
              rw [List.getLast?_map] at hlast_m
              have hlast_q' : ∃ x' : {x : {v : W | v ≠ w₀} | H'.connectedComponentMk x = c},
                  q'.getLast? = some x' ∧ x'.val = x := by
                rcases h : q'.getLast? with _ | x'
                · rw [h] at hlast_m; simp at hlast_m
                · rw [h] at hlast_m
                  simp only [Option.map_some, Option.some.injEq] at hlast_m
                  exact ⟨x', rfl, hlast_m⟩
              obtain ⟨x', hx'_last, rfl⟩ := hlast_q'
              have hz_not : z ∉ q' := fun hz => hnot_m (List.mem_map_of_mem hz)
              exact .snoc (ih_q hq') hx'_last hadj_xz hz_not
      let iso_cc : godsilPathTree H_c v_cc ≃g T' v_c :=
        { toFun := fun q => ⟨q.val.map Subtype.val,
            (mem_pathTreeFinset_iff H' _ _).mpr
              ((hpath_iff q.val).mp ((mem_pathTreeFinset_iff H_c _ _).mp q.property))⟩
          invFun := fun p => ⟨p.val.pmap (fun z hz => ⟨z, hz⟩)
              (hstay_cc ((mem_pathTreeFinset_iff H' _ _).mp p.property)),
            (mem_pathTreeFinset_iff H_c _ _).mpr (by
              let ql := p.val.pmap (fun z hz => (⟨z, hz⟩ : {x | H'.connectedComponentMk x = c}))
                (hstay_cc ((mem_pathTreeFinset_iff H' _ _).mp p.property))
              have hm : ql.map Subtype.val = p.val := by
                have haux : ∀ (L : List {v : W | v ≠ w₀})
                    (H0 : ∀ z ∈ L, H'.connectedComponentMk z = c),
                    (L.pmap (fun z hz => (⟨z, hz⟩ : {x | H'.connectedComponentMk x = c})) H0).map
                      Subtype.val = L := by
                  intro L
                  induction L with
                  | nil => intro _; rfl
                  | cons a t iht => intro H0; simp only [List.pmap, List.map_cons, iht]
                exact haux p.val _
              exact (hpath_iff ql).mpr (hm ▸ (mem_pathTreeFinset_iff H' _ _).mp p.property))⟩
          left_inv := fun q => by
            ext1; dsimp only
            have haux : ∀ (L : List {x : {v : W | v ≠ w₀} | H'.connectedComponentMk x = c})
                (H0 : ∀ z ∈ L.map Subtype.val, H'.connectedComponentMk z = c),
                (L.map Subtype.val).pmap (fun z hz => ⟨z, hz⟩) H0 = L := by
              intro L
              induction L with
              | nil => intro _; rfl
              | cons a t iht =>
                intro H0
                simp only [List.map_cons, List.pmap, Subtype.eta, List.cons.injEq, true_and]
                exact iht _
            exact haux q.val _
          right_inv := fun p => by
            ext1; dsimp only
            have haux : ∀ (L : List {v : W | v ≠ w₀})
                (H0 : ∀ z ∈ L, H'.connectedComponentMk z = c),
                (L.pmap (fun z hz => (⟨z, hz⟩ : {x | H'.connectedComponentMk x = c})) H0).map
                  Subtype.val = L := by
              intro L
              induction L with
              | nil => intro _; rfl
              | cons a t iht => intro H0; simp only [List.pmap, List.map_cons, iht]
            exact haux p.val _
          map_rel_iff' := fun {q₁ q₂} => by
            change (godsilPathTree H' _).Adj ⟨q₁.val.map Subtype.val, _⟩
                ⟨q₂.val.map Subtype.val, _⟩ ↔
              (godsilPathTree H_c v_cc).Adj q₁ q₂
            dsimp only [godsilPathTree]
            rw [List.length_map, List.length_map,
              list_map_prefix_iff_of_injective Subtype.val_injective,
              list_map_prefix_iff_of_injective Subtype.val_injective] }
      rwa [Cslib.Ramanujan.matchingPoly_congr_iso iso_cc] at hdvd_c
    have hH'_dvd_F0 : Cslib.Ramanujan.matchingPoly H' ∣ Cslib.Ramanujan.matchingPoly F_0 := by
      rw [hH'_prod, hF0_prod]
      let f_cc : H'.ConnectedComponent → Polynomial ℝ := fun c =>
        Cslib.Ramanujan.matchingPoly (H'.induce {x | H'.connectedComponentMk x = c})
      let g_cc : N_0 → Polynomial ℝ := fun v => Cslib.Ramanujan.matchingPoly (T' v)
      have hdvd_img : (∏ c : H'.ConnectedComponent, f_cc c) ∣
          ∏ c : H'.ConnectedComponent, g_cc (rep_nb c) :=
        Finset.prod_dvd_prod_of_dvd f_cc (fun c => g_cc (rep_nb c)) fun c _ => hcc_dvd c
      have himg_eq : (∏ c : H'.ConnectedComponent, g_cc (rep_nb c)) =
          ∏ v ∈ (univ : Finset H'.ConnectedComponent).image rep_nb, g_cc v :=
        (Finset.prod_image fun a _ b _ h => hrep_inj h).symm
      rw [himg_eq] at hdvd_img
      exact dvd_trans hdvd_img
        (Finset.prod_dvd_prod_of_subset _ univ g_cc (subset_univ _))
    obtain ⟨Q, hQ⟩ := hH'_dvd_F0
    have hmul_id := godsil_matchingPoly_mul_eq_ind (Fintype.card W) H w₀ rfl
    change Cslib.Ramanujan.matchingPoly H * Cslib.Ramanujan.matchingPoly F_0 =
      Cslib.Ramanujan.matchingPoly H' * Cslib.Ramanujan.matchingPoly T_0 at hmul_id
    rw [hQ] at hmul_id
    have hH'_nz : Cslib.Ramanujan.matchingPoly H' ≠ 0 :=
      (matchingPoly_monic_and_natDegree H').left.ne_zero
    have hcancel : Cslib.Ramanujan.matchingPoly H * Q = Cslib.Ramanujan.matchingPoly T_0 := by
      apply mul_left_cancel₀ hH'_nz
      calc Cslib.Ramanujan.matchingPoly H' * (Cslib.Ramanujan.matchingPoly H * Q)
          = Cslib.Ramanujan.matchingPoly H * (Cslib.Ramanujan.matchingPoly H' * Q) := by ring
        _ = Cslib.Ramanujan.matchingPoly H' * Cslib.Ramanujan.matchingPoly T_0 := hmul_id
    exact ⟨Q, hcancel.symm⟩

/-- Path-tree ratio identity and connected divisibility (Godsil 1981, Section 2). -/
theorem godsil_matchingPoly_mul_eq_and_dvd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    Cslib.Ramanujan.matchingPoly G *
        Cslib.Ramanujan.matchingPoly
          ((godsilPathTree G u).induce {p : pathTreeFinset G u | p.val ≠ [u]}) =
      Cslib.Ramanujan.matchingPoly (G.induce {v : V | v ≠ u}) *
        Cslib.Ramanujan.matchingPoly (godsilPathTree G u) ∧
    (G.Connected →
      Cslib.Ramanujan.matchingPoly G ∣ Cslib.Ramanujan.matchingPoly (godsilPathTree G u)) :=
  ⟨godsil_matchingPoly_mul_eq_ind (Fintype.card V) G u rfl,
   godsil_matchingPoly_dvd_ind (Fintype.card V) G u rfl⟩

/-! #### Pure-polynomial recurrence interlacing lemma for Heilmann–Lieb -/

private theorem interlaces_self_mul_X_sub_C {q : Polynomial ℝ} (hq : IsRealRooted q) (a : ℝ) :
    Interlaces q ((Polynomial.X - Polynomial.C a) * q) := by
  have hlin : IsRealRooted (Polynomial.X - Polynomial.C a) := ⟨Polynomial.monic_X_sub_C a, by simp⟩
  have hm := hlin.left.mul hq.left
  have hp_rr : IsRealRooted ((Polynomial.X - Polynomial.C a) * q) := ⟨hm, by
    rw [Polynomial.roots_mul hm.ne_zero, Multiset.card_add, hlin.right, hq.right,
      Polynomial.natDegree_mul hlin.left.ne_zero hq.left.ne_zero]⟩
  have hdeg : q.natDegree + 1 = ((Polynomial.X - Polynomial.C a) * q).natDegree := by
    rw [Polynomial.natDegree_mul hlin.left.ne_zero hq.left.ne_zero, Polynomial.natDegree_X_sub_C,
      add_comm]
  rw [interlaces_iff_countRootsLe hq hp_rr hdeg]
  intro x
  rw [countRootsLe_mul hm.ne_zero x]
  have hc_le1 : countRootsLe (Polynomial.X - Polynomial.C a) x ≤ 1 :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (by simp)
  omega

/-- Pure-polynomial recurrence interlacing theorem: if every `R v` (`v ∈ S`) interlaces `Q`, then
`Q` interlaces `(X - C a) * Q - ∑ v ∈ S, R v`! -/
private theorem interlaces_X_sub_C_mul_sub_sum :
    ∀ (m : ℕ) {Q : Polynomial ℝ} {ι : Type*} (S : Finset ι) (R : ι → Polynomial ℝ) (a : ℝ),
      IsRealRooted Q → Q.natDegree = m →
      (∀ v ∈ S, Interlaces (R v) Q) →
      Interlaces Q ((Polynomial.X - Polynomial.C a) * Q - ∑ v ∈ S, R v) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Q ι S R a hQ hQ_deg hR
    by_cases hS_emp : S = ∅
    · subst hS_emp
      rw [Finset.sum_empty, sub_zero]
      exact interlaces_self_mul_X_sub_C hQ a
    · have hS_ne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hS_emp
      obtain ⟨v₀, hv₀⟩ := hS_ne
      have hm_pos : 1 ≤ m := by
        have := (hR v₀ hv₀).right.right.left
        omega
      set P : Polynomial ℝ := (Polynomial.X - Polynomial.C a) * Q - ∑ v ∈ S, R v
      have hsum_lt : (∑ v ∈ S, R v).natDegree < m + 1 := by
        refine (Polynomial.natDegree_sum_le S R).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨by omega, fun v hv => ?_⟩
        dsimp only [Function.comp_apply]
        have := (hR v hv).right.right.left
        omega
      have hXQ_mon : ((Polynomial.X - Polynomial.C a) * Q).Monic :=
        (Polynomial.monic_X_sub_C a).mul hQ.left
      have hXQ_deg : ((Polynomial.X - Polynomial.C a) * Q).natDegree = m + 1 := by
        rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero hQ.left.ne_zero,
          Polynomial.natDegree_X_sub_C, hQ_deg, add_comm]
      have hP_deg : P.natDegree = m + 1 := by
        dsimp only [P]
        rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact hXQ_deg
        · rw [Polynomial.natDegree_neg, hXQ_deg]; exact hsum_lt
      have hP_mon : P.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg]
        dsimp only [P]
        rw [Polynomial.coeff_sub, ← hXQ_deg, hXQ_mon.coeff_natDegree, hXQ_deg,
          Polynomial.coeff_eq_zero_of_natDegree_lt hsum_lt, sub_zero]
      by_cases hshared : ∃ k < m, ∀ v ∈ S, (R v).IsRoot (orderedRoot Q k)
      · obtain ⟨k₀, hk₀, hall_root⟩ := hshared
        set r := orderedRoot Q k₀
        have hr_Q : Q.IsRoot r :=
          (Polynomial.mem_roots hQ.left.ne_zero).mp
            (mem_roots_orderedRoot hQ (hQ_deg.symm ▸ hk₀))
        obtain ⟨Q', hQ_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hr_Q
        have hQ'_mon : Q'.Monic :=
          (Polynomial.monic_X_sub_C r).of_mul_monic_left (hQ_eq ▸ hQ.left)
        have hQ'_rr : IsRealRooted Q' :=
          (isRealRooted_of_dvd hQ hQ'_mon
            ⟨Polynomial.X - Polynomial.C r, by rw [mul_comm, ← hQ_eq]⟩).left
        have hQ'_deg : Q'.natDegree = m - 1 := by
          have hd := hQ_deg
          rw [hQ_eq, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r).ne_zero hQ'_mon.ne_zero,
            Polynomial.natDegree_X_sub_C] at hd
          omega
        classical
        have hR_div : ∀ v : ι, ∃ Rv' : Polynomial ℝ,
            (v ∈ S → R v = (Polynomial.X - Polynomial.C r) * Rv' ∧ Interlaces Rv' Q') := by
          intro v
          by_cases hv : v ∈ S
          · obtain ⟨Rv', hRv_eq⟩ := Polynomial.dvd_iff_isRoot.mpr (hall_root v hv)
            have hint' : Interlaces Rv' Q' :=
              interlaces_of_mul_X_sub_C r (by rw [← hRv_eq, ← hQ_eq]; exact hR v hv)
            exact ⟨Rv', fun _ => ⟨hRv_eq, hint'⟩⟩
          · exact ⟨0, fun h => absurd h hv⟩
        choose R' hR'_spec using hR_div
        have hint_step := ih (m - 1) (by omega) S R' a hQ'_rr hQ'_deg
          (fun v hv => (hR'_spec v hv).right)
        have hP_fact : P = (Polynomial.X - Polynomial.C r) *
            ((Polynomial.X - Polynomial.C a) * Q' - ∑ v ∈ S, R' v) := by
          dsimp only [P]
          have hsum_eq : ∑ v ∈ S, R v = (Polynomial.X - Polynomial.C r) * ∑ v ∈ S, R' v := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun v hv => (hR'_spec v hv).left
          rw [hQ_eq, hsum_eq]
          ring
        rw [hQ_eq, hP_fact]
        exact interlaces_mul_X_sub_C hint_step r
      · push Not at hshared
        have hstrict_Q : ∀ k, k + 1 < m → orderedRoot Q k < orderedRoot Q (k + 1) := by
          intro k hk
          refine lt_of_le_of_ne (orderedRoot_mono hQ (Nat.le_succ k) (hQ_deg ▸ hk)) fun heq => ?_
          obtain ⟨vw, hvw_S, hvw_not⟩ := hshared k (by omega)
          have hRv_deg : (R vw).natDegree = m - 1 := by
            have := (hR vw hvw_S).right.right.left; omega
          have h1 := (hR vw hvw_S).right.right.right k (by omega)
          have hpin : orderedRoot (R vw) k = orderedRoot Q k := by linarith
          have hmem := mem_roots_orderedRoot (hR vw hvw_S).left (k := k) (by omega)
          rw [hpin] at hmem
          exact hvw_not ((Polynomial.mem_roots (hR vw hvw_S).left.left.ne_zero).mp hmem)
        have hsign_Q : ∀ k < m, 0 < (-1 : ℝ) ^ (m - k) * P.eval (orderedRoot Q k) := by
          intro k hk
          obtain ⟨vw, hvw_S, hvw_not⟩ := hshared k hk
          have hQ0 : Q.eval (orderedRoot Q k) = 0 :=
            (Polynomial.mem_roots hQ.left.ne_zero).mp
              (mem_roots_orderedRoot hQ (hQ_deg.symm ▸ hk))
          have hP_ev : P.eval (orderedRoot Q k) = -∑ v ∈ S, (R v).eval (orderedRoot Q k) := by
            dsimp only [P]
            rw [Polynomial.eval_sub, Polynomial.eval_mul, hQ0, mul_zero, zero_sub,
              ← Polynomial.coe_evalRingHom, map_sum]
          have hflip_sum : (-1 : ℝ) ^ (m - k) * P.eval (orderedRoot Q k) =
              ∑ v ∈ S, (-1 : ℝ) ^ (m - 1 - k) * (R v).eval (orderedRoot Q k) := by
            rw [hP_ev, mul_neg, show m - k = (m - 1 - k) + 1 by omega, pow_succ, mul_neg_one,
              neg_mul, neg_neg, Finset.mul_sum]
          rw [hflip_sum]
          have hterm_ge : ∀ v ∈ S, 0 ≤ (-1 : ℝ) ^ (m - 1 - k) * (R v).eval (orderedRoot Q k) := by
            intro v hv
            have hRv_deg : (R v).natDegree = m - 1 := by
              have := (hR v hv).right.right.left; omega
            refine eval_sign_nonneg_of_orderedRoot (hR v hv).left hRv_deg
              (fun j hj => ?_) (fun j hj1 hj2 => ?_)
            · have hj_lt : j < (R v).natDegree := by omega
              exact ((hR v hv).right.right.right j hj_lt).right.trans
                (orderedRoot_mono hQ (by omega : j + 1 ≤ k) (by omega))
            · have hj_lt : j < (R v).natDegree := by omega
              exact (orderedRoot_mono hQ hj1 (by omega)).trans
                ((hR v hv).right.right.right j hj_lt).left
          have hterm_pos : 0 < (-1 : ℝ) ^ (m - 1 - k) * (R vw).eval (orderedRoot Q k) := by
            refine lt_of_le_of_ne (hterm_ge vw hvw_S) (Ne.symm fun h0 => ?_)
            rcases mul_eq_zero.mp h0 with hp0 | hr0
            · exact pow_ne_zero _ (by norm_num) hp0
            · exact hvw_not hr0
          exact Finset.sum_pos' hterm_ge ⟨vw, hvw_S, hterm_pos⟩
        let S_coeff : ℝ := ∑ i ∈ range (m + 1), |P.coeff i|
        have hS_nn : 0 ≤ S_coeff := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hP_asymp : ∀ x : ℝ, 1 ≤ |x| →
            |P.eval x - x ^ (m + 1)| ≤ S_coeff * |x| ^ m := by
          intro x hx
          have hev : P.eval x - x ^ (m + 1) = ∑ i ∈ range (m + 1), P.coeff i * x ^ i := by
            rw [Polynomial.eval_eq_sum_range, hP_deg, Finset.sum_range_succ, ← hP_deg,
              hP_mon.coeff_natDegree, one_mul, hP_deg, add_sub_cancel_right]
          rw [hev]
          calc |∑ i ∈ range (m + 1), P.coeff i * x ^ i|
              ≤ ∑ i ∈ range (m + 1), |P.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i ∈ range (m + 1), |P.coeff i| * |x| ^ m := Finset.sum_le_sum fun i hi => by
                rw [abs_mul, abs_pow]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ hx (Nat.le_of_lt_succ (mem_range.mp hi))) (abs_nonneg _)
            _ = S_coeff * |x| ^ m := (Finset.sum_mul _ _ _).symm
        let U : ℝ := max (max (orderedRoot Q (m - 1) + 1) 1) (S_coeff + 2)
        have hU_gt : orderedRoot Q (m - 1) < U := by
          have := (le_max_left (orderedRoot Q (m - 1) + 1) 1).trans
            (le_max_left (max (orderedRoot Q (m - 1) + 1) 1) (S_coeff + 2))
          linarith
        have hU1 : 1 ≤ U := (le_max_right _ 1).trans (le_max_left _ _)
        have hUS : S_coeff + 2 ≤ U := le_max_right _ _
        have hU_pos_ev : 0 < P.eval U := by
          have hUp : 0 < U := by linarith
          have hbd := hP_asymp U (by rwa [abs_of_nonneg hUp.le])
          rw [abs_of_nonneg hUp.le] at hbd
          have hlt : S_coeff * U ^ m < U ^ (m + 1) := by
            rw [pow_succ']
            exact mul_lt_mul_of_pos_right (by linarith) (pow_pos hUp m)
          linarith [(abs_le.mp hbd).left]
        let M_neg : ℝ := max (max (-orderedRoot Q 0 + 1) 1) (S_coeff + 2)
        have hM_gt : -orderedRoot Q 0 + 1 ≤ M_neg := (le_max_left _ 1).trans (le_max_left _ _)
        have hM1 : 1 ≤ M_neg := (le_max_right _ 1).trans (le_max_left _ _)
        have hMS : S_coeff + 2 ≤ M_neg := le_max_right _ _
        let L₀ : ℝ := -M_neg
        have hL₀_lt : L₀ < orderedRoot Q 0 := by dsimp [L₀]; linarith
        have hL₀_pos_ev : 0 < (-1 : ℝ) ^ (m + 1) * P.eval L₀ := by
          have hMp : 0 < M_neg := by linarith
          have hbd := hP_asymp L₀ (by dsimp [L₀]; rwa [abs_neg, abs_of_nonneg hMp.le])
          dsimp only [L₀] at hbd
          rw [abs_neg, abs_of_nonneg hMp.le] at hbd
          have hlt : S_coeff * M_neg ^ m < M_neg ^ (m + 1) := by
            rw [pow_succ']
            exact mul_lt_mul_of_pos_right (by linarith) (pow_pos hMp m)
          have h1 : (-1 : ℝ) ^ (m + 1) * (-M_neg) ^ (m + 1) = M_neg ^ (m + 1) := by
            rw [← mul_pow]; ring
          have h2 : |(-1 : ℝ) ^ (m + 1) * (P.eval (-M_neg) - (-M_neg) ^ (m + 1))| ≤
              S_coeff * M_neg ^ m := by
            rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have hleft := (abs_le.mp h2).left
          dsimp only [L₀]
          linarith
        let pts : Fin (m + 2) → ℝ := fun j =>
          if j.val = 0 then L₀
          else if j.val < m + 1 then orderedRoot Q (j.val - 1)
          else U
        have hpts_strict : StrictMono pts := Fin.strictMono_iff_lt_succ.mpr fun j => by
          by_cases hj0 : j.val = 0
          · simp only [pts, Fin.val_castSucc, Fin.val_succ, hj0, ite_true, Nat.zero_add,
              one_ne_zero, ite_false, show 1 < m + 1 by omega, Nat.sub_self]
            exact hL₀_lt
          · by_cases hj_lt : j.val + 1 < m + 1
            · simp only [pts, Fin.val_castSucc, Fin.val_succ, hj0, ite_false,
                show j.val < m + 1 by omega, Nat.succ_ne_zero, hj_lt, ite_true]
              rw [show j.val + 1 - 1 = (j.val - 1) + 1 by omega]
              exact hstrict_Q (j.val - 1) (by omega)
            · have hjeq : j.val = m := by omega
              dsimp only [pts, Fin.val_castSucc, Fin.val_succ]
              rw [ite_eq_right hj0, ite_eq_left (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), hjeq]
              exact hU_gt
        have hpts_sign : ∀ j : Fin (m + 2), 0 < (-1 : ℝ) ^ (m + 1 - j.val) * P.eval (pts j) := by
          intro j
          by_cases hj0 : j.val = 0
          · simp only [pts, hj0, ite_true, Nat.sub_zero]; exact hL₀_pos_ev
          · by_cases hj_lt : j.val < m + 1
            · simp only [pts, hj0, hj_lt, ite_false, ite_true,
                show m + 1 - j.val = m - (j.val - 1) by omega]
              exact hsign_Q (j.val - 1) (by omega)
            · have hjeq : j.val = m + 1 := by omega
              dsimp only [pts]
              rw [ite_eq_right hj0, ite_eq_right hj_lt, hjeq, Nat.sub_self, pow_zero, one_mul]
              exact hU_pos_ev
        have hex_xi : ∀ j : Fin (m + 1),
            ∃ ξ ∈ Set.Ioo (pts j.castSucc) (pts j.succ), P.eval ξ = 0 := by
          intro j
          have hlt := hpts_strict (Fin.castSucc_lt_succ (i := j))
          have hs1 := hpts_sign j.castSucc
          have hs2 := hpts_sign j.succ
          rw [show m + 1 - j.castSucc.val = (m + 1 - j.succ.val) + 1 by
            simp [Fin.val_castSucc, Fin.val_succ]; omega, pow_succ, mul_assoc] at hs1
          have hmul_neg : P.eval (pts j.castSucc) * P.eval (pts j.succ) < 0 := by
            have hmul := mul_pos hs1 hs2
            have hsq : (-1 : ℝ) ^ (m + 1 - j.succ.val) * (-1 : ℝ) ^ (m + 1 - j.succ.val) = 1 := by
              rw [← mul_pow]; norm_num
            have hid : ((-1 : ℝ) ^ (m + 1 - j.succ.val) * (-1 * P.eval (pts j.castSucc))) *
                ((-1 : ℝ) ^ (m + 1 - j.succ.val) * P.eval (pts j.succ)) =
                -(P.eval (pts j.castSucc) * P.eval (pts j.succ)) := by
              calc _ = ((-1 : ℝ) ^ (m + 1 - j.succ.val) * (-1 : ℝ) ^ (m + 1 - j.succ.val)) *
                    (-(P.eval (pts j.castSucc) * P.eval (pts j.succ))) := by ring
                _ = _ := by rw [hsq, one_mul]
            rw [hid] at hmul; linarith
          have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc (pts j.castSucc) (pts j.succ)) :=
            P.continuous.continuousOn
          rcases lt_trichotomy (P.eval (pts j.castSucc)) 0 with hn | hz | hp
          · exact intermediate_value_Ioo hlt.le hcont ⟨hn, by nlinarith⟩
          · rw [hz, zero_mul] at hmul_neg; linarith
          · exact intermediate_value_Ioo' hlt.le hcont ⟨by nlinarith, hp⟩
        choose ξ hξ_ioo hξ_zero using hex_xi
        have hξ_strict : StrictMono ξ := fun i j hij =>
          (hξ_ioo i).right.trans
            (lt_of_le_of_lt (hpts_strict.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hij)))
              (hξ_ioo j).left)
        have hP_roots : P.roots = Multiset.ofList (List.ofFn ξ) := by
          have hnd : (List.ofFn ξ).Nodup := List.nodup_ofFn.mpr hξ_strict.injective
          have hsub : Multiset.ofList (List.ofFn ξ) ≤ P.roots := by
            rw [Multiset.le_iff_count]
            intro x
            by_cases hx : x ∈ List.ofFn ξ
            · rw [Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr hnd)
                (Multiset.mem_coe.mpr hx)]
              obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
              exact Multiset.one_le_count_iff_mem.mpr
                ((Polynomial.mem_roots hP_mon.ne_zero).mpr (hξ_zero j))
            · rw [Multiset.count_eq_zero.mpr (by simpa using hx)]; exact Nat.zero_le _
          have hc_le : P.roots.card ≤ m + 1 := (Polynomial.card_roots' P).trans_eq hP_deg
          exact (Multiset.eq_of_le_of_card_le hsub (by simpa [List.length_ofFn] using hc_le)).symm
        have hP_rr : IsRealRooted P :=
          ⟨hP_mon, by rw [hP_roots, Multiset.coe_card, List.length_ofFn, hP_deg]⟩
        have hP_ord : orderedRoots P = List.ofFn ξ := by
          have hperm : (orderedRoots P).Perm (List.ofFn ξ) := by
            rw [← Multiset.coe_eq_coe, orderedRoots, Multiset.sort_eq, hP_roots]
          have hpair_xi : (List.ofFn ξ).Pairwise (· ≤ ·) :=
            List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
              simp only [List.getElem_ofFn]; exact hξ_strict.monotone (Fin.mk_le_mk.mpr hij.le)
          exact hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
            (Multiset.pairwise_sort _ _) hpair_xi
        have hP_get : ∀ j : Fin (m + 1), orderedRoot P j.val = ξ j := fun j => by
          rw [orderedRoot, hP_ord, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
          simp [j.isLt]
        refine ⟨hQ, hP_rr, by omega, fun k hk => ?_⟩
        have hk' : k < m := hQ_deg ▸ hk
        have h1 := hP_get ⟨k, by omega⟩
        have h2 := hP_get ⟨k + 1, by omega⟩
        have hi1 := (hξ_ioo ⟨k, by omega⟩).right
        have hi2 := (hξ_ioo ⟨k + 1, by omega⟩).left
        simp only [pts, Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, ite_false,
          show k + 1 < m + 1 by omega, ite_true, Nat.add_sub_cancel] at hi1 hi2
        exact ⟨by linarith, by linarith⟩

private theorem matchingPoly_isRealRooted_and_interlaces_ind :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n →
      IsRealRooted (Cslib.Ramanujan.matchingPoly H) ∧
      ∀ u : W, Interlaces (Cslib.Ramanujan.matchingPoly (H.induce {v : W | v ≠ u}))
        (Cslib.Ramanujan.matchingPoly H) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ H _ hcard
    by_cases hn0 : n = 0
    · have hemp : IsEmpty W := Fintype.card_eq_zero_iff.mp (hcard.trans hn0)
      obtain ⟨hm, hd0⟩ := matchingPoly_monic_and_natDegree H
      rw [Fintype.card_eq_zero] at hd0
      have heq1 := Polynomial.eq_one_of_monic_natDegree_zero hm hd0
      exact ⟨heq1 ▸ ⟨Polynomial.monic_one, by simp⟩, fun u => hemp.elim u⟩
    · have hinter : ∀ u : W,
          Interlaces (Cslib.Ramanujan.matchingPoly (H.induce {v : W | v ≠ u}))
            (Cslib.Ramanujan.matchingPoly H) := by
        intro u
        let H' := H.induce {v : W | v ≠ u}
        have hc' : Fintype.card {v : W | v ≠ u} = n - 1 := by
          classical
          have heq : (univ.filter fun v : W => v ≠ u) = univ.erase u := by ext v; simp
          change Fintype.card {v : W // v ≠ u} = _
          rw [Fintype.card_subtype, heq, card_erase_of_mem (mem_univ u), card_univ, hcard]
        obtain ⟨hH'_rr, hH'_inter⟩ := ih (n - 1) (by omega) H' hc'
        have hH'_deg : (Cslib.Ramanujan.matchingPoly H').natDegree = n - 1 :=
          (matchingPoly_monic_and_natDegree H').right.trans hc'
        have hrec := Cslib.Ramanujan.matchingPoly_eq_sub_sum H u
        have hX0 : Polynomial.X * Cslib.Ramanujan.matchingPoly H' =
            (Polynomial.X - Polynomial.C 0) * Cslib.Ramanujan.matchingPoly H' := by simp
        rw [hX0] at hrec
        rw [hrec]
        refine interlaces_X_sub_C_mul_sub_sum (n - 1) (H.neighborFinset u)
          (fun v => Cslib.Ramanujan.matchingPoly (H.induce {w : W | w ≠ u ∧ w ≠ v})) 0
          hH'_rr hH'_deg fun v hv => ?_
        have huv := (SimpleGraph.mem_neighborFinset H u v).mp hv
        let v' : {w : W | w ≠ u} := ⟨v, huv.ne.symm⟩
        have hiso : H'.induce {z : {w : W | w ≠ u} | z ≠ v'} ≃g
            H.induce {w : W | w ≠ u ∧ w ≠ v} :=
          { toFun := fun z => ⟨z.val.val, z.val.property, fun h => z.property (Subtype.ext h)⟩
            invFun := fun w => ⟨⟨w.val, w.property.left⟩,
              fun h => w.property.right (congrArg Subtype.val h)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        rw [← Cslib.Ramanujan.matchingPoly_congr_iso hiso]
        exact hH'_inter v'
      have hne_W : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨u₀⟩ := hne_W
      exact ⟨(hinter u₀).right.left, hinter⟩

end GodsilRatioAndInterlacing

/-- Real-rootedness and vertex-deletion interlacing of `matchingPoly G`
(Heilmann–Lieb 1972; Godsil 1981). -/
theorem matchingPoly_isRealRooted_and_interlaces {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsRealRooted (Cslib.Ramanujan.matchingPoly G) ∧
    (Cslib.Ramanujan.matchingPoly G).natDegree = Fintype.card V ∧
    ∀ u : V, Interlaces (Cslib.Ramanujan.matchingPoly (G.induce {v : V | v ≠ u}))
      (Cslib.Ramanujan.matchingPoly G) := by
  obtain ⟨hrr, hinter⟩ := matchingPoly_isRealRooted_and_interlaces_ind (Fintype.card V) G rfl
  exact ⟨hrr, (matchingPoly_monic_and_natDegree G).right, hinter⟩

/-- Strict two-sided `|r| < 2 √(d - 1)` confinement for all roots of `matchingPoly G` (`2 ≤ d`). -/
theorem abs_lt_two_mul_sqrt_of_mem_roots_matchingPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d)
    {r : ℝ} (hr : r ∈ (Cslib.Ramanujan.matchingPoly G).roots) :
    |r| < 2 * Real.sqrt ((d : ℝ) - 1) :=
  abs_lt_two_mul_sqrt_of_mem_roots_matchingPoly_aux G hd hdeg hr

/-! ### Section 4: Regularity-Free Edge-Signing Interlacing Family -/

section RegularityFreeEdgeSigning

/-- Regularity-free real-rootedness of product-weighted signed adjacency characteristic polynomials:
for EVERY simple graph `G`, EVERY edge enumeration `eEquiv : Fin m ≃ E(G)`, and EVERY edge
probability vector `t : Fin m → [0, 1]`, the weighted sum of `(signedAdjMatrix G σ).charpoly` is
real-rooted of degree `Fintype.card V`. -/
private theorem weighted_signedAdj_isRealRooted {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (eEquiv : Fin m ≃ {e : Sym2 V // e ∈ G.edgeFinset})
    (t : Fin m → ℝ) (ht0 : ∀ j, 0 ≤ t j) (ht1 : ∀ j, t j ≤ 1) :
    let extSign (σ : Fin m → Bool) (e : Sym2 V) : Bool :=
      if h : e ∈ G.edgeFinset then σ (eEquiv.symm ⟨e, h⟩) else false
    let W_poly : Polynomial ℝ :=
      ∑ σ : Fin m → Bool,
        Polynomial.C (∏ j : Fin m, if σ j then t j else 1 - t j) *
          (Cslib.Ramanujan.signedAdjMatrix G (extSign σ)).charpoly
    IsRealRooted W_poly ∧ W_poly.natDegree = Fintype.card V := by
  intro extSign W_poly
  let E := {e : Sym2 V // e ∈ G.edgeFinset}
  let tE : E → ℝ := fun e => t (eEquiv.symm e)
  obtain ⟨hmon, hdeg, hroots⟩ := Cslib.Ramanujan.weighted_signedAdj_charpoly_roots_card G tE
    (fun e => ht0 (eEquiv.symm e)) (fun e => ht1 (eEquiv.symm e))
  have hW_eq : W_poly = ∑ s : E → Bool,
      Polynomial.C (∏ e : E, if s e then tE e else 1 - tE e) *
        (Cslib.Ramanujan.signedAdjMatrix G
          (fun e => if h : e ∈ G.edgeFinset then s ⟨e, h⟩ else false)).charpoly := by
    dsimp only [W_poly]
    refine Fintype.sum_equiv (Equiv.arrowCongr eEquiv (Equiv.refl Bool)) _ _ fun σ => ?_
    congr 2
    refine Fintype.prod_equiv eEquiv _ _ fun j => ?_
    simp [tE]
  rw [hW_eq]
  exact ⟨⟨hmon, hroots.trans hdeg.symm⟩, hdeg⟩

end RegularityFreeEdgeSigning

/-- Regularity-free uniform edge-signing interlacing family
[Marcus, Spielman, and Srivastava, Section 5][MarcusSpielmanSrivastava2015]. -/
theorem signedAdj_charpoly_isInterlacingFamily {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (eEquiv : Fin m ≃ {e : Sym2 V // e ∈ G.edgeFinset}) :
    IsInterlacingFamily (fun _ : Fin m => Bool) (fun _ _ => (1 / 2 : ℝ))
      (fun σ => (Cslib.Ramanujan.signedAdjMatrix G
        (fun e => if h : e ∈ G.edgeFinset then σ (eEquiv.symm ⟨e, h⟩) else false)).charpoly)
      (Fintype.card V) := by
  let extSign (σ : Fin m → Bool) (e : Sym2 V) : Bool :=
    if h : e ∈ G.edgeFinset then σ (eEquiv.symm ⟨e, h⟩) else false
  let f (σ : Fin m → Bool) : Polynomial ℝ :=
    (Cslib.Ramanujan.signedAdjMatrix G (extSign σ)).charpoly
  let W_fn (t : Fin m → ℝ) : Polynomial ℝ :=
    ∑ σ : Fin m → Bool, Polynomial.C (∏ j : Fin m, if σ j then t j else 1 - t j) * f σ
  refine ⟨fun _ _ => by norm_num, fun _ => by norm_num, fun σ => ?_, fun r hr τ => ?_⟩
  · -- Deterministic leaf `σ` corresponds to `t j := if σ j then 1 else 0`.
    let t_det : Fin m → ℝ := fun j => if σ j then 1 else 0
    have ht0 : ∀ j, 0 ≤ t_det j := fun j => by
      dsimp only [t_det]; cases σ j <;> norm_num
    have ht1 : ∀ j, t_det j ≤ 1 := fun j => by
      dsimp only [t_det]; cases σ j <;> norm_num
    obtain ⟨hrr, hdeg⟩ := weighted_signedAdj_isRealRooted G eEquiv t_det ht0 ht1
    have hW_eq : W_fn t_det = f σ := by
      dsimp only [W_fn]
      rw [Finset.sum_eq_single σ]
      · have hp1 : (∏ j : Fin m, if σ j then t_det j else 1 - t_det j) = 1 :=
          Finset.prod_eq_one fun j _ => by dsimp only [t_det]; cases σ j <;> norm_num
        rw [hp1, map_one, one_mul]
      · intro σ' _ hne
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
        have hp0 : (∏ j : Fin m, if σ' j then t_det j else 1 - t_det j) = 0 :=
          Finset.prod_eq_zero (mem_univ j₀) (by
            dsimp only [t_det]
            cases h1 : σ' j₀ <;> cases h2 : σ j₀ <;> simp_all)
        rw [hp0, map_zero, zero_mul]
      · intro hnot; exact absurd (mem_univ σ) hnot
    change IsRealRooted (f σ) ∧ (f σ).natDegree = Fintype.card V
    exact hW_eq ▸ ⟨hrr, hdeg⟩
  · -- Internal node `(r, τ)`: `prefixAvgPoly ... (extendPrefix hr τ a) = W_fn (t_child a)`.
    let t_param (s_r : ℝ) (j : Fin m) : ℝ :=
      if hlt : j.val < r then if τ ⟨j.val, hlt⟩ then 1 else 0
      else if j.val = r then s_r
      else 1 / 2
    have hprefix_eq : ∀ a : Bool,
        prefixAvgPoly (fun _ : Fin m => Bool) (fun _ _ => (1 / 2 : ℝ)) f
          (Nat.succ_le_of_lt hr) (extendPrefix (S := fun _ : Fin m => Bool) hr τ a) =
        W_fn (t_param (if a then 1 else 0)) := by
      intro a
      dsimp only [prefixAvgPoly, W_fn]
      let τ1 := extendPrefix (S := fun _ : Fin m => Bool) hr τ a
      -- Restrict `σ : Fin m → Bool` to `{σ | ∀ j < r + 1, σ j = τ1 j}` (bijects with `rest`).
      let embedRest (rest : {j : Fin m // r + 1 ≤ j.val} → Bool) : Fin m → Bool :=
        fun j => if h : j.val < r + 1 then τ1 ⟨j.val, h⟩ else rest ⟨j, Nat.le_of_not_lt h⟩
      have hemb_inj : Function.Injective embedRest := fun r₁ r₂ heq => by
        funext j
        have hj := congrFun heq j.val
        have hnot : ¬(j.val.val < r + 1) := Nat.not_lt.mpr j.property
        simp only [embedRest, dite_eq_right hnot] at hj
        exact hj
      rw [← Finset.sum_subset (s₁ := univ.image embedRest) (subset_univ _) ?_,
        Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
      · refine Finset.sum_congr rfl fun rest _ => ?_
        congr 2
        let S_low : Finset (Fin m) := univ.filter fun j => j.val < r + 1
        let S_hi : Finset (Fin m) := univ.filter fun j => r + 1 ≤ j.val
        have hdisj : Disjoint S_low S_hi := Finset.disjoint_left.mpr fun j h1 h2 => by
          have := (mem_filter.mp h1).right; have := (mem_filter.mp h2).right; omega
        have hunion : S_low ∪ S_hi = univ := by
          ext j; simp only [S_low, S_hi, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
        conv_rhs => rw [← hunion, Finset.prod_union hdisj]
        have hlow1 : (∏ j ∈ S_low,
            if embedRest rest j then t_param (if a then 1 else 0) j
            else 1 - t_param (if a then 1 else 0) j) = 1 := by
          refine Finset.prod_eq_one fun j hj => ?_
          have hj_lt1 : j.val < r + 1 := (mem_filter.mp hj).right
          simp only [embedRest, t_param, dite_eq_left hj_lt1]
          by_cases hj_lt : j.val < r
          · have hτ1 : τ1 ⟨j.val, hj_lt1⟩ = τ ⟨j.val, hj_lt⟩ := by simp [τ1, extendPrefix, hj_lt]
            simp only [dite_eq_left hj_lt, hτ1]
            cases τ ⟨j.val, hj_lt⟩ <;> norm_num
          · have hj_eq : j.val = r := by omega
            have hτ1 : τ1 ⟨j.val, hj_lt1⟩ = a := by simp [τ1, extendPrefix, hj_lt]
            simp only [dite_eq_right hj_lt, ite_eq_left hj_eq, hτ1]
            cases a <;> norm_num
        rw [hlow1, one_mul]
        refine Finset.prod_bij (fun j _ => j.val)
          (fun j _ => mem_filter.mpr ⟨mem_univ _, j.property⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun j hj => ⟨⟨j, (mem_filter.mp hj).right⟩, mem_univ _, rfl⟩)
          (fun j _ => ?_)
        have hj_ge1 : r + 1 ≤ j.val.val := j.property
        simp only [embedRest, t_param,
          dite_eq_right (by omega : ¬(j.val.val < r + 1)),
          dite_eq_right (by omega : ¬(j.val.val < r)),
          ite_eq_right (by omega : j.val.val ≠ r)]
        cases rest j <;> norm_num
      · intro σ _ hnot_img
        have hex_bad : ∃ j : Fin m, ∃ hj : j.val < r + 1, σ j ≠ τ1 ⟨j.val, hj⟩ := by
          by_contra hall_ok
          push Not at hall_ok
          apply hnot_img
          refine mem_image.mpr ⟨fun j => σ j.val, mem_univ _, ?_⟩
          funext j
          dsimp only [embedRest]
          by_cases hj : j.val < r + 1
          · rw [dite_eq_left hj, hall_ok j hj]
          · rw [dite_eq_right hj]
        obtain ⟨j₀, hj₀, hne₀⟩ := hex_bad
        have hp0 : (∏ j : Fin m, if σ j then t_param (if a then 1 else 0) j
            else 1 - t_param (if a then 1 else 0) j) = 0 := by
          refine Finset.prod_eq_zero (mem_univ j₀) ?_
          dsimp only [t_param]
          by_cases hlt : j₀.val < r
          · rw [dite_eq_left hlt]
            have hτ1 : τ1 ⟨j₀.val, hj₀⟩ = τ ⟨j₀.val, hlt⟩ := by simp [τ1, extendPrefix, hlt]
            rw [hτ1] at hne₀
            cases h1 : σ j₀ <;> cases h2 : τ ⟨j₀.val, hlt⟩ <;> simp_all
          · have heq : j₀.val = r := by omega
            rw [dite_eq_right hlt, ite_eq_left heq]
            have hτ1 : τ1 ⟨j₀.val, hj₀⟩ = a := by simp [τ1, extendPrefix, hlt]
            rw [hτ1] at hne₀
            cases h1 : σ j₀ <;> cases h2 : a <;> simp_all
        rw [hp0, map_zero, zero_mul]
    have hW_affine : ∀ s_r : ℝ,
        Polynomial.C (1 - s_r) * W_fn (t_param 0) + Polynomial.C s_r * W_fn (t_param 1) =
          W_fn (t_param s_r) := fun s_r => by
      dsimp only [W_fn]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← add_mul, ← map_mul, ← map_mul, ← map_add]
      congr 2
      let j_r : Fin m := ⟨r, hr⟩
      rw [← Finset.mul_prod_erase univ _ (mem_univ j_r),
        ← Finset.mul_prod_erase univ _ (mem_univ j_r),
        ← Finset.mul_prod_erase univ _ (mem_univ j_r)]
      have hrest : ∀ (v : ℝ) (j : Fin m), j ∈ (univ : Finset (Fin m)).erase j_r →
          (if σ j then t_param v j else 1 - t_param v j) =
            (if σ j then t_param s_r j else 1 - t_param s_r j) := fun v j hj => by
        have hne : j.val ≠ r := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
        dsimp only [t_param]
        by_cases hlt : j.val < r <;> simp [hlt, hne]
      rw [Finset.prod_congr rfl (hrest 0), Finset.prod_congr rfl (hrest 1)]
      have hjr_val : ∀ v : ℝ, t_param v j_r = v := fun v => by simp [t_param, j_r]
      rw [hjr_val 0, hjr_val 1, hjr_val s_r]
      cases σ j_r <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> ring
    have hchild_rr : ∀ a : Bool,
        IsRealRooted (W_fn (t_param (if a then 1 else 0))) ∧
        (W_fn (t_param (if a then 1 else 0))).natDegree = Fintype.card V := fun a =>
      weighted_signedAdj_isRealRooted G eEquiv _
        (fun j => by dsimp only [t_param]; split_ifs <;> norm_num)
        (fun j => by dsimp only [t_param]; split_ifs <;> norm_num)
    let ps (a : Bool) :=
      prefixAvgPoly (fun _ : Fin m => Bool) (fun _ _ => (1 / 2 : ℝ)) f
        (Nat.succ_le_of_lt hr) (extendPrefix (S := fun _ : Fin m => Bool) hr τ a)
    change HasCommonInterlacer ps
    rw [hasCommonInterlacer_iff_convex_isRealRooted ps
      (fun a => by dsimp only [ps]; rw [hprefix_eq a]; exact (hchild_rr a).right)]
    intro α hα_nn hα_pos
    rw [Fintype.sum_bool] at hα_pos ⊢
    set S_α := α true + α false
    let s_r := α true / S_α
    have hsr0 : 0 ≤ s_r := div_nonneg (hα_nn true) hα_pos.le
    have hsr1 : s_r ≤ 1 := (div_le_one hα_pos).mpr (by linarith [hα_nn false])
    have h1_sr : 1 - s_r = α false / S_α := by
      dsimp only [s_r]
      rw [sub_eq_iff_eq_add, ← add_div, add_comm, div_self hα_pos.ne']
    have hcomb_eq : Polynomial.C S_α⁻¹ * ∑ i : Bool, Polynomial.C (α i) * ps i =
        W_fn (t_param s_r) := by
      rw [Fintype.sum_bool]
      dsimp only [ps]
      rw [hprefix_eq true, hprefix_eq false]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [← hW_affine s_r, h1_sr]
      have h1 : Polynomial.C S_α⁻¹ * Polynomial.C (α false) = Polynomial.C (α false / S_α) := by
        rw [← map_mul, inv_mul_eq_div]
      have h2 : Polynomial.C S_α⁻¹ * Polynomial.C (α true) = Polynomial.C s_r := by
        dsimp only [s_r]; rw [← map_mul, inv_mul_eq_div]
      calc Polynomial.C S_α⁻¹ * (Polynomial.C (α true) * W_fn (t_param 1) +
              Polynomial.C (α false) * W_fn (t_param 0))
          = (Polynomial.C S_α⁻¹ * Polynomial.C (α false)) * W_fn (t_param 0) +
            (Polynomial.C S_α⁻¹ * Polynomial.C (α true)) * W_fn (t_param 1) := by ring
        _ = Polynomial.C (α false / S_α) * W_fn (t_param 0) +
            Polynomial.C s_r * W_fn (t_param 1) := by rw [h1, h2]
    rw [hcomb_eq]
    exact (weighted_signedAdj_isRealRooted G eEquiv (t_param s_r)
      (fun j => by dsimp only [t_param]; split_ifs <;> linarith)
      (fun j => by dsimp only [t_param]; split_ifs <;> linarith)).left

/-- Regularity-free strict `< 2 √(d - 1)` signing theorem
[Marcus, Spielman, and Srivastava, Section 5][MarcusSpielmanSrivastava2015]. -/
theorem exists_signing_charpoly_roots_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d) :
    ∃ s : Sym2 V → Bool,
      (∀ r ∈ (Cslib.Ramanujan.signedAdjMatrix G s).charpoly.roots,
        r < 2 * Real.sqrt ((d : ℝ) - 1)) ∧
      (Nonempty (G.Coloring Bool) →
        ∀ r ∈ (Cslib.Ramanujan.signedAdjMatrix G s).charpoly.roots,
          |r| < 2 * Real.sqrt ((d : ℝ) - 1)) := by
  by_cases hV0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    refine ⟨fun _ => false, ?_, ?_⟩
    · intro r hr
      have h1 : (Cslib.Ramanujan.signedAdjMatrix G (fun _ => false)).charpoly = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero
          (Cslib.Ramanujan.signedAdjMatrix G _).charpoly_monic
          ((Cslib.Ramanujan.signedAdjMatrix G _).charpoly_natDegree_eq_dim.trans hV0)
      rw [h1, Polynomial.roots_one] at hr
      exact absurd hr (Multiset.notMem_zero r)
    · intro _ r hr
      have h1 : (Cslib.Ramanujan.signedAdjMatrix G (fun _ => false)).charpoly = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero
          (Cslib.Ramanujan.signedAdjMatrix G _).charpoly_monic
          ((Cslib.Ramanujan.signedAdjMatrix G _).charpoly_natDegree_eq_dim.trans hV0)
      rw [h1, Polynomial.roots_one] at hr
      exact absurd hr (Multiset.notMem_zero r)
  · classical
    let E := {e : Sym2 V // e ∈ G.edgeFinset}
    let m := Fintype.card E
    let eEquiv : Fin m ≃ E := (Fintype.equivFin E).symm
    let extSign (σ : Fin m → Bool) (e : Sym2 V) : Bool :=
      if h : e ∈ G.edgeFinset then σ (eEquiv.symm ⟨e, h⟩) else false
    let f (σ : Fin m → Bool) : Polynomial ℝ :=
      (Cslib.Ramanujan.signedAdjMatrix G (extSign σ)).charpoly
    have hfam := signedAdj_charpoly_isInterlacingFamily G eEquiv
    have hn1 : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hV0
    obtain ⟨⟨σ, hσ_max⟩, _⟩ := hfam.exists_leaf_maxRoot_le_and_minRoot_ge
    -- Identify `expectedPoly` with `matchingPoly G` via Godsil–Gutman.
    have hexp_eq : expectedPoly (fun _ : Fin m => Bool) (fun _ _ => (1 / 2 : ℝ)) f =
        Cslib.Ramanujan.matchingPoly G := by
      dsimp only [expectedPoly]
      have hprod_c : (∏ _j : Fin m, (1 / 2 : ℝ)) = (1 / 2 : ℝ) ^ G.edgeFinset.card := by
        rw [Finset.prod_const, card_fin, show m = G.edgeFinset.card by simp [m, E]]
      simp only [hprod_c]
      rw [← Finset.mul_sum, ← Cslib.Ramanujan.expected_charpoly_signedAdj_eq_matchingPoly G]
      congr 1
      refine Fintype.sum_equiv (Equiv.arrowCongr eEquiv (Equiv.refl Bool)) _ _ fun s => ?_
      dsimp only [f, extSign]
      congr 2
    rw [hexp_eq] at hσ_max
    obtain ⟨hmp_rr, hmp_deg, _⟩ := matchingPoly_isRealRooted_and_interlaces G
    have hmax_mem : maxRoot (Cslib.Ramanujan.matchingPoly G) ∈
        (Cslib.Ramanujan.matchingPoly G).roots :=
      (mem_roots_minRoot_and_maxRoot hmp_rr (hmp_deg ▸ hn1)).right.left
    have hmax_lt : maxRoot (Cslib.Ramanujan.matchingPoly G) < 2 * Real.sqrt ((d : ℝ) - 1) :=
      (abs_lt.mp (abs_lt_two_mul_sqrt_of_mem_roots_matchingPoly G hd hdeg hmax_mem)).right
    have hupper : ∀ r ∈ (f σ).roots, r < 2 * Real.sqrt ((d : ℝ) - 1) := fun r hr =>
      lt_of_le_of_lt ((minRoot_le_and_le_maxRoot hr).right.trans hσ_max) hmax_lt
    refine ⟨extSign σ, hupper, fun ⟨c⟩ r hr => ?_⟩
    rw [abs_lt]
    refine ⟨?_, hupper r hr⟩
    have hneg :=
      hupper (-r) (Cslib.Ramanujan.neg_mem_roots_signedAdj_of_coloring G (extSign σ) c hr)
    linarith

/-! ### Section 5: Strict `< 2 √(d - 1)` Bipartite Ramanujan `2`-Lifts -/

/-- Strict bipartite Ramanujan predicate (`γ < 2 √(d - 1)` on all nontrivial modes). -/
@[expose] def IsStrictRamanujanBipartite {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  G.IsRegularOfDegree d ∧
  ∃ (c : G.Coloring Bool) (γ : ℝ),
    0 ≤ γ ∧ γ < 2 * Real.sqrt ((d : ℝ) - 1) ∧
    ∀ f : V → ℝ,
      (∑ v : V, f v = 0) →
      (∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0) →
      |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ γ * (f ⬝ᵥ f)

private theorem eval_charpoly_eq_det_scalar_sub_gsr {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (μ : ℝ) :
    A.charpoly.eval μ = (Matrix.scalar V μ - A).det := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  change Polynomial.evalRingHom μ _ = _
  rw [RingHom.map_det]
  congr 1; apply Matrix.ext; intro u v
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, map_sub]
  by_cases huv : u = v <;> simp [huv]

private theorem eigenvalue_mem_charpoly_roots_gsr {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : V) :
    hA.eigenvalues i ∈ A.charpoly.roots := by
  let b := hA.eigenvectorBasis
  rw [Polynomial.mem_roots A.charpoly_monic.ne_zero]
  have heig : A *ᵥ (b i).ofLp = (hA.eigenvalues i) • (b i).ofLp := hA.mulVec_eigenvectorBasis i
  have hker : (Matrix.scalar V (hA.eigenvalues i) - A) *ᵥ (b i).ofLp = 0 := by
    ext v
    simp [Matrix.sub_mulVec, Matrix.scalar_apply, heig]
  have hv_ne : (b i).ofLp ≠ 0 := by
    intro h0
    have hn : ‖b i‖ = 1 := b.orthonormal.1 i
    have hb0 : b i = 0 := by ext v; exact congrFun h0 v
    rw [hb0, norm_zero] at hn
    exact zero_ne_one hn
  have hdet : (Matrix.scalar V (hA.eigenvalues i) - A).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨(b i).ofLp, hv_ne, hker⟩
  exact (eval_charpoly_eq_det_scalar_sub_gsr A (hA.eigenvalues i)).trans hdet

private theorem abs_dotProduct_mulVec_le_of_eigenvalues_gsr {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {B : ℝ}
    (hval_le : ∀ i : V, |hA.eigenvalues i| ≤ B) (f : V → ℝ) :
    |f ⬝ᵥ (A *ᵥ f)| ≤ B * (f ⬝ᵥ f) := by
  let b := hA.eigenvectorBasis
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 f
  let coeff : V → ℝ := fun i => @inner ℝ _ _ (b i) x
  have hx_eq : x = ∑ i : V, coeff i • b i := (b.sum_repr' x).symm
  have hf_eq : f = ∑ i : V, coeff i • (b i).ofLp := by
    ext v
    have := congrArg (fun y : EuclideanSpace ℝ V => y.ofLp v) hx_eq
    simpa [x] using this
  have horth : ∀ i j : V, (b i).ofLp ⬝ᵥ (b j).ofLp = if i = j then 1 else 0 := by
    intro i j
    have h1 : @inner ℝ _ _ (b i) (b j) = (b i).ofLp ⬝ᵥ (b j).ofLp := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [← h1]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    · simp only [hij, ↓reduceIte]
      exact b.orthonormal.2 hij
  have hnorm_eq : f ⬝ᵥ f = ∑ i : V, (coeff i) ^ 2 := by
    conv_lhs => rw [hf_eq]
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, horth]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  have hquad_eq : f ⬝ᵥ (A *ᵥ f) = ∑ i : V, hA.eigenvalues i * (coeff i) ^ 2 := by
    have hAb : ∀ i : V, A *ᵥ (b i).ofLp = hA.eigenvalues i • (b i).ofLp :=
      fun i => hA.mulVec_eigenvectorBasis i
    conv_lhs => rw [hf_eq]
    rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [hAb, dotProduct_smul, smul_eq_mul, horth]
    simp [sq, mul_comm, mul_left_comm]
  rw [hquad_eq, hnorm_eq, Finset.mul_sum]
  calc |∑ i : V, hA.eigenvalues i * coeff i ^ 2|
      ≤ ∑ i : V, |hA.eigenvalues i * coeff i ^ 2| :=
        Finset.abs_sum_le_sum_abs (fun i => hA.eigenvalues i * coeff i ^ 2) Finset.univ
    _ = ∑ i : V, |hA.eigenvalues i| * coeff i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg (coeff i))]
    _ ≤ ∑ i : V, B * coeff i ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hval_le i) (sq_nonneg _)

private theorem exists_strict_quad_bound_of_charpoly_roots_lt_gsr {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsSymm) {B : ℝ}
    (hroots : ∀ r ∈ A.charpoly.roots, |r| < B) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < B ∧ ∀ f : V → ℝ, |f ⬝ᵥ (A *ᵥ f)| ≤ γ * (f ⬝ᵥ f) := by
  have hH : A.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  let γ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : V => |hH.eigenvalues i|
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hγ_nn : 0 ≤ γ :=
    (abs_nonneg (hH.eigenvalues v₀)).trans
      (Finset.le_sup' (fun i : V => |hH.eigenvalues i|) (Finset.mem_univ v₀))
  have hγ_lt : γ < B :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ =>
      hroots (hH.eigenvalues i) (eigenvalue_mem_charpoly_roots_gsr hH i)
  exact ⟨γ, hγ_nn, hγ_lt, abs_dotProduct_mulVec_le_of_eigenvalues_gsr hH
    fun i => Finset.le_sup' (fun j : V => |hH.eigenvalues j|) (Finset.mem_univ i)⟩

section StrictRamanujanLifts

private theorem isRamanujanBipartite_of_strict {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (h : IsStrictRamanujanBipartite G d) :
    Cslib.Ramanujan.IsRamanujanBipartite G d := by
  obtain ⟨hreg, c, γ, _, hγ_lt, hquad⟩ := h
  refine ⟨hreg, c, fun f hf1 hf2 => (hquad f hf1 hf2).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hγ_lt.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

/-- `twoLift` preserves `IsStrictRamanujanBipartite` (`2 ≤ d`). -/
private theorem isStrictRamanujanBipartite_twoLift {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d)
    (hR : IsStrictRamanujanBipartite G d) :
    ∃ s : Sym2 V → Bool, ∀ [DecidableRel (Cslib.Ramanujan.twoLift G s).Adj],
      IsStrictRamanujanBipartite (Cslib.Ramanujan.twoLift G s) d := by
  classical
  obtain ⟨hreg, c, γ_G, hγG_nn, hγG_lt, hquad⟩ := hR
  obtain ⟨s, _, hs_bip⟩ := exists_signing_charpoly_roots_lt G hd2 (fun v => (hreg v).le)
  obtain ⟨γ_s, _, hγs_lt, hAs_bound⟩ :=
    exists_strict_quad_bound_of_charpoly_roots_lt_gsr
      (Cslib.Ramanujan.signedAdjMatrix_isSymm G s) (hs_bip ⟨c⟩)
  refine ⟨s, fun {_} => ?_⟩
  let γ' : ℝ := max γ_G γ_s
  have hquad' : ∀ f : V → ℝ, (∑ v : V, f v = 0) →
      (∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0) →
      |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ γ' * (f ⬝ᵥ f) := fun f hf1 hf2 =>
    (hquad f hf1 hf2).trans
      (mul_le_mul_of_nonneg_right (le_max_left γ_G γ_s)
        (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
  have hAs' : ∀ g : V → ℝ, |g ⬝ᵥ (Cslib.Ramanujan.signedAdjMatrix G s *ᵥ g)| ≤ γ' * (g ⬝ᵥ g) :=
    fun g => (hAs_bound g).trans
      (mul_le_mul_of_nonneg_right (le_max_right γ_G γ_s)
        (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
  obtain ⟨hreg_lift, c_lift, hquad_lift⟩ :=
    Cslib.Ramanujan.twoLift_bipartite_rayleigh_bound G hreg c hquad' s hAs'
  exact ⟨hreg_lift, c_lift, γ', le_trans hγG_nn (le_max_left _ _), max_lt hγG_lt hγs_lt, hquad_lift⟩

private theorem isStrictRamanujanBipartite_completeBipartite {d : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin d) (Fin d)).Adj] (hd3 : 3 ≤ d) :
    IsStrictRamanujanBipartite (completeBipartiteGraph (Fin d) (Fin d)) d := by
  have hreg : (completeBipartiteGraph (Fin d) (Fin d)).IsRegularOfDegree d := fun u => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    conv_rhs => rw [← Fintype.card_fin d, ← card_univ]
    cases u with
    | inl i =>
      refine Finset.card_bij
        (fun (v : Fin d ⊕ Fin d) _ => match v with | Sum.inl j => j | Sum.inr j => j)
        (fun _ _ => mem_univ _)
        (fun v₁ hv₁ v₂ hv₂ h => by
          rw [SimpleGraph.mem_neighborFinset] at hv₁ hv₂
          cases v₁ <;> cases v₂
          · simp [completeBipartiteGraph] at hv₁
          · simp [completeBipartiteGraph] at hv₁
          · simp [completeBipartiteGraph] at hv₂
          · exact congrArg Sum.inr h)
        (fun j _ => ⟨Sum.inr j, by
          rw [SimpleGraph.mem_neighborFinset]; simp [completeBipartiteGraph], rfl⟩)
    | inr i =>
      refine Finset.card_bij
        (fun (v : Fin d ⊕ Fin d) _ => match v with | Sum.inl j => j | Sum.inr j => j)
        (fun _ _ => mem_univ _)
        (fun v₁ hv₁ v₂ hv₂ h => by
          rw [SimpleGraph.mem_neighborFinset] at hv₁ hv₂
          cases v₁ <;> cases v₂
          · exact congrArg Sum.inl h
          · simp [completeBipartiteGraph] at hv₂
          · simp [completeBipartiteGraph] at hv₁
          · simp [completeBipartiteGraph] at hv₁)
        (fun j _ => ⟨Sum.inl j, by
          rw [SimpleGraph.mem_neighborFinset]; simp [completeBipartiteGraph], rfl⟩)
  let c : (completeBipartiteGraph (Fin d) (Fin d)).Coloring Bool :=
    SimpleGraph.Coloring.mk Sum.isLeft fun {u v} h => by
      cases u <;> cases v <;> simp [completeBipartiteGraph] at h ⊢
  have hB_pos : 0 < 2 * Real.sqrt ((d : ℝ) - 1) := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  refine ⟨hreg, c, 0, le_rfl, hB_pos, fun f hf1 hf2 => ?_⟩
  have hsum_add : (∑ i : Fin d, f (Sum.inl i)) + (∑ i : Fin d, f (Sum.inr i)) = 0 := by
    simpa [Fintype.sum_sum_type] using hf1
  have hsum_sub : (∑ i : Fin d, f (Sum.inl i)) - (∑ i : Fin d, f (Sum.inr i)) = 0 := by
    have hsplit : (∑ i : Fin d, f (Sum.inl i)) - (∑ i : Fin d, f (Sum.inr i)) =
        ∑ u : Fin d ⊕ Fin d, (if c u then (1 : ℝ) else -1) * f u := by
      rw [Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        change f (Sum.inl i) = (if true then (1 : ℝ) else -1) * f (Sum.inl i)
        simp
      · refine Finset.sum_congr rfl fun i _ => ?_
        change -f (Sum.inr i) = (if false then (1 : ℝ) else -1) * f (Sum.inr i)
        simp
    exact hsplit.trans hf2
  have hL : ∑ i : Fin d, f (Sum.inl i) = 0 := by linarith
  have hR : ∑ i : Fin d, f (Sum.inr i) = 0 := by linarith
  have hqf : f ⬝ᵥ ((completeBipartiteGraph (Fin d) (Fin d)).adjMatrix ℝ *ᵥ f) =
      2 * (∑ i : Fin d, f (Sum.inl i)) * (∑ j : Fin d, f (Sum.inr j)) := by
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply, Fintype.sum_sum_type]
    simp only [completeBipartiteGraph, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl,
      Sum.isRight_inr, Bool.false_eq_true, true_and, false_and, or_false, false_or, ite_true,
      ite_false, zero_mul, one_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  rw [hqf, hL, mul_zero, zero_mul, abs_zero, zero_mul]

private theorem isStrictRamanujanBipartite_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (iso : G ≃g H) {d : ℕ} (hR : IsStrictRamanujanBipartite G d) :
    IsStrictRamanujanBipartite H d := by
  classical
  obtain ⟨hreg, c, γ, hγ0, hγ_lt, hquad⟩ := hR
  have hregH : H.IsRegularOfDegree d := fun w => by
    rw [← hreg (iso.symm w), ← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    have himg : H.neighborFinset w = (G.neighborFinset (iso.symm w)).image iso := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, mem_image]
      exact ⟨fun hy => ⟨iso.symm y, (iso.map_rel_iff (a := iso.symm w) (b := iso.symm y)).mp
          (by simpa using hy), iso.apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ => hxy ▸ (by simpa using (iso.map_rel_iff.mpr hx))⟩
    rw [himg, Finset.card_image_of_injective _ iso.injective]
  let cH : H.Coloring Bool :=
    SimpleGraph.Coloring.mk (fun w => c (iso.symm w)) fun h =>
      c.valid (iso.symm.map_rel_iff.mpr h)
  refine ⟨hregH, cH, γ, hγ0, hγ_lt, fun f hf1 hf2 => ?_⟩
  let g : V → ℝ := fun v => f (iso v)
  have hg1 : ∑ v : V, g v = 0 :=
    (Fintype.sum_equiv iso.toEquiv g f fun _ => rfl).trans hf1
  have hg2 : ∑ v : V, (if c v then (1 : ℝ) else -1) * g v = 0 :=
    (Fintype.sum_equiv iso.toEquiv _ _ fun v => by
      change (if c v then (1 : ℝ) else -1) * f (iso v) =
        (if c (iso.symm (iso v)) then (1 : ℝ) else -1) * f (iso v)
      simp).trans hf2
  have hnorm : f ⬝ᵥ f = g ⬝ᵥ g :=
    (Fintype.sum_equiv iso.toEquiv (fun v => g v * g v) (fun w => f w * f w) fun _ => rfl).symm
  have hqf : f ⬝ᵥ (H.adjMatrix ℝ *ᵥ f) = g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) := by
    symm
    refine Fintype.sum_equiv iso.toEquiv _ _ fun v => ?_
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, g]
    congr 1
    exact Fintype.sum_equiv iso.toEquiv _ _ fun v' => by simp [iso.map_rel_iff]
  rw [hqf, hnorm]
  exact hquad g hg1 hg2

private theorem exists_strict_ramanujan_iter {d : ℕ} (hd3 : 3 ≤ d) :
    ∀ j : ℕ, ∃ (G : SimpleGraph (Fin (2 ^ (j + 1) * d))) (_ : DecidableRel G.Adj),
      IsStrictRamanujanBipartite G d
  | 0 => by
    classical
    have hcard : Fintype.card (Fin d ⊕ Fin d) = 2 ^ (0 + 1) * d := by
      simp [Fintype.card_sum, two_mul]
    let e : (Fin d ⊕ Fin d) ≃ Fin (2 ^ (0 + 1) * d) := (Fintype.equivFin _).trans (finCongr hcard)
    let G₀ : SimpleGraph (Fin (2 ^ (0 + 1) * d)) :=
      (completeBipartiteGraph (Fin d) (Fin d)).map e.toEmbedding
    let iso : completeBipartiteGraph (Fin d) (Fin d) ≃g G₀ :=
      SimpleGraph.Iso.map e (completeBipartiteGraph (Fin d) (Fin d))
    exact ⟨G₀, inferInstance,
      isStrictRamanujanBipartite_congr iso (isStrictRamanujanBipartite_completeBipartite hd3)⟩
  | j + 1 => by
    classical
    obtain ⟨G, _, hR⟩ := exists_strict_ramanujan_iter hd3 j
    have : Nonempty (Fin (2 ^ (j + 1) * d)) :=
      Fin.pos_iff_nonempty.mp (mul_pos (pow_pos (by norm_num) _) (by omega))
    obtain ⟨s, hs⟩ := isStrictRamanujanBipartite_twoLift G (by omega) hR
    have hcard : Fintype.card (Fin (2 ^ (j + 1) * d) × Fin 2) = 2 ^ (j + 2) * d := by
      simp [Fintype.card_prod, pow_succ]; ring
    let e : (Fin (2 ^ (j + 1) * d) × Fin 2) ≃ Fin (2 ^ (j + 2) * d) :=
      (Fintype.equivFin _).trans (finCongr hcard)
    let G₁ : SimpleGraph (Fin (2 ^ (j + 2) * d)) :=
      (Cslib.Ramanujan.twoLift G s).map e.toEmbedding
    let iso : Cslib.Ramanujan.twoLift G s ≃g G₁ :=
      SimpleGraph.Iso.map e (Cslib.Ramanujan.twoLift G s)
    exact ⟨G₁, inferInstance, isStrictRamanujanBipartite_congr iso hs⟩

end StrictRamanujanLifts

/-- Infinite connected strictly Ramanujan (`< 2 √(d - 1)`) bipartite family (`3 ≤ d`). -/
theorem exists_strict_bipartite_ramanujan_family {d : ℕ} (hd3 : 3 ≤ d) (k : ℕ) :
    ∃ (G : SimpleGraph (Fin (2 ^ (k + 1) * d))) (_ : DecidableRel G.Adj),
      G.Connected ∧ IsStrictRamanujanBipartite G d ∧ Cslib.Ramanujan.IsRamanujanBipartite G d := by
  obtain ⟨G, hdec, hstrict⟩ := exists_strict_ramanujan_iter hd3 k
  have hram : Cslib.Ramanujan.IsRamanujanBipartite G d := isRamanujanBipartite_of_strict hstrict
  have : Nonempty (Fin (2 ^ (k + 1) * d)) :=
    Fin.pos_iff_nonempty.mp (mul_pos (pow_pos (by norm_num) _) (by omega))
  exact ⟨G, hdec, Cslib.Ramanujan.connected_of_isRamanujanBipartite G hd3 hram, hstrict, hram⟩

end Cslib.InterlacingFamilies
