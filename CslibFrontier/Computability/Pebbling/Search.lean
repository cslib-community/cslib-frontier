/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.Pebbling.Basic
public import CslibFrontier.Computability.Pebbling.Pyramid
import Mathlib.Data.Finset.SDiff

/-!
# Pebbling search problems and black pebbling lower bounds

For a directed graph `G` with distinguished target vertex `t`, the *pebbling search problem*
`PebblingSearch G t` takes a Boolean labeling `z : V → Bool` and asks for a vertex witnessing a
falsified pebbling axiom: either the sink clause (`v = t ∧ z t = true`), or a propagation/source
clause (`z v = false ∧ ∀ u, G.Adj u v → z u = true`) [RazMcKenzie1999],
[GoosPitassiWatson2018], [Nordstrom2015Survey].

When `G.Adj` is well-founded (in particular on every finite DAG such as `pyramid h`),
`PebblingSearch G t` is total (`exists_pebblingSearch_of_wellFounded`). Conversely, every
deterministic decision tree `T : DecisionTree V V` solving `PebblingSearch G t` simulates a valid
black-pebbling run of `t` with at most `T.depth + 1` pebbles
(`blackPebblable_of_solves_pebblingSearch`): at each queried vertex `w`, run the `false`-branch
pebbling (stopping early if it reaches `S₀ ∪ {t}`), otherwise keep the newly placed pebble on `w`,
erase temporary pebbles outside `S₁ ∪ {w}`, and run the `true`-branch pebbling. Combining this with
Cook's pyramid pebbling bound (`blackPebblingPrice_pyramid_top`, [Cook1974]) yields
`h + 1 ≤ T.depth` for every decision tree solving `PebblingSearch (pyramid h) (PyramidVertex.top h)`
when `h ≠ 0`.

## Main definitions

* `Cslib.Pebbling.PebblingSearch`: the pebbling falsified-clause search relation on a digraph.

## Main results

* `Cslib.Pebbling.exists_pebblingSearch_of_wellFounded`: totality on well-founded digraphs.
* `Cslib.Pebbling.wellFounded_pyramid`: `pyramid h` has well-founded predecessor relation.
* `Cslib.Pebbling.blackPebblable_of_solves_pebblingSearch`: a decision tree of depth `d` solving
  `PebblingSearch G t` yields a black pebbling of `t` using at most `d + 1` pebbles.
* `Cslib.Pebbling.blackPebblingPrice_le_of_solves_pebblingSearch`:
  `blackPebblingPrice G t ≤ T.depth + 1`.
* `Cslib.Pebbling.le_depth_of_solves_pebblingSearch_pyramid`: for `h ≠ 0`, every decision tree
  solving `PebblingSearch (pyramid h) (PyramidVertex.top h)` has depth at least `h + 1`.

## References

* [S. A. Cook, *An observation on time-storage trade off*][Cook1974]
* [R. Raz and P. McKenzie, *Separation of the Monotone NC Hierarchy*][RazMcKenzie1999]
* [M. Göös, T. Pitassi, and T. Watson, *Deterministic Communication vs. Partition
  Number*][GoosPitassiWatson2018]
* [J. Nordström, *New wine into old wineskins*][Nordstrom2015Survey]
-/

public section

namespace Cslib.Pebbling

open Finset

/-! ## Pebbling search relation -/

/-- The pebbling search relation on a directed graph `G` with sink `t`: given a Boolean labeling
`z : V → Bool`, vertex `v` witnesses either a falsified sink axiom (`v = t ∧ z t = true`) or a
falsified source/propagation axiom (`z v = false ∧ ∀ u, G.Adj u v → z u = true`). -/
@[expose] def PebblingSearch {V : Type*} (G : Digraph V) (t : V) (z : V → Bool) (v : V) : Prop :=
  (v = t ∧ z t = true) ∨ (z v = false ∧ ∀ u, G.Adj u v → z u = true)

private theorem exists_false_minimal_of_wellFounded {V : Type*} {G : Digraph V}
    (hwf : WellFounded G.Adj) {z : V → Bool} {v : V} (hv : z v = false) :
    ∃ w : V, z w = false ∧ ∀ u, G.Adj u w → z u = true := by
  induction v using hwf.induction with
  | h v ih =>
    by_cases hall : ∀ u, G.Adj u v → z u = true
    · exact ⟨v, hv, hall⟩
    · push Not at hall
      obtain ⟨u, huv, hu⟩ := hall
      exact ih u huv (Bool.eq_false_iff.2 hu)

/-- On any digraph with well-founded predecessor relation, `PebblingSearch G t` is total. -/
theorem exists_pebblingSearch_of_wellFounded {V : Type*} {G : Digraph V}
    (hwf : WellFounded G.Adj) (t : V) (z : V → Bool) :
    ∃ v : V, PebblingSearch G t z v := by
  cases ht : z t with
  | true => exact ⟨t, Or.inl ⟨rfl, ht⟩⟩
  | false =>
    obtain ⟨w, hw, hall⟩ := exists_false_minimal_of_wellFounded hwf ht
    exact ⟨w, Or.inr ⟨hw, hall⟩⟩

/-- The predecessor relation of `pyramid h` is well-founded (levels strictly increase). -/
theorem wellFounded_pyramid (h : ℕ) : WellFounded (pyramid h).Adj :=
  Subrelation.wf
    (fun {u v} huv => by
      rw [pyramid_adj] at huv
      change u.level < v.level
      omega)
    (InvImage.wf PyramidVertex.level wellFounded_lt)

/-! ## Decision tree to black pebbling simulation -/

private theorem exists_mTr_of_solves_pebblingSearch {V : Type*} [DecidableEq V]
    {G : Digraph V} {t : V} :
    ∀ (T : DecisionTree V V) (S₁ S₀ : Finset V),
      Disjoint S₁ S₀ →
      (∀ z : V → Bool, (∀ v ∈ S₁, z v = true) → (∀ v ∈ S₀, z v = false) →
        PebblingSearch G t z (T.eval z)) →
      ∃ (ms : List (Move V)) (C : Finset V),
        (blackPebbleGame G (S₁.card + T.depth + 1)).MTr S₁ ms C ∧
          S₁ ⊆ C ∧ ∃ v ∈ C, v ∈ S₀ ∨ v = t
  | .leaf v, S₁, S₀, hdisj, hsol => by
    have h1 := hsol (fun w => decide (w ∈ S₁))
      (fun w hw => by simp only [hw, decide_true])
      (fun w hw => by
        have hnot : w ∉ S₁ := Finset.disjoint_right.1 hdisj hw
        simp only [hnot, decide_false])
    simp only [DecisionTree.eval_leaf, DecisionTree.depth_leaf, add_zero] at h1 ⊢
    rcases h1 with ⟨rfl, ht⟩ | ⟨_, hpred⟩
    · have htS₁ : v ∈ S₁ := by simpa only [decide_eq_true_eq] using ht
      exact ⟨[], S₁, .refl, Subset.rfl, v, htS₁, Or.inr rfl⟩
    · have hpred' : ∀ u, G.Adj u v → u ∈ S₁ := fun u hu => by
        simpa only [decide_eq_true_eq] using hpred u hu
      have h2 := hsol (fun w => decide (w ∉ S₀))
        (fun w hw => by
          have hnot : w ∉ S₀ := Finset.disjoint_left.1 hdisj hw
          simp only [hnot, not_false_eq_true, decide_true])
        (fun w hw => by simp only [hw, not_true_eq_false, decide_false])
      simp only [DecisionTree.eval_leaf] at h2
      have hv_target : v ∈ S₀ ∨ v = t := by
        rcases h2 with ⟨rfl, _⟩ | ⟨hv0, _⟩
        · exact Or.inr rfl
        · exact Or.inl (by simpa only [decide_eq_false_iff_not, not_not] using hv0)
      have hcard : (insert v S₁).card ≤ S₁.card + 1 := Finset.card_insert_le v S₁
      refine ⟨[.place v], insert v S₁, .stepL ⟨.place hpred', hcard⟩ .refl,
        Finset.subset_insert v S₁, v, Finset.mem_insert_self v S₁, hv_target⟩
  | .node w t₀ t₁, S₁, S₀, hdisj, hsol => by
    by_cases hw1 : w ∈ S₁
    · obtain ⟨ms, C, htr, hsub, hmem⟩ := exists_mTr_of_solves_pebblingSearch t₁ S₁ S₀ hdisj
        (fun z hz1 hz0 => by
          have h := hsol z hz1 hz0
          simpa only [DecisionTree.eval_node, hz1 w hw1, Bool.cond_true] using h)
      have hle : S₁.card + t₁.depth + 1 ≤ S₁.card + (DecisionTree.node w t₀ t₁).depth + 1 := by
        simp only [DecisionTree.depth_node]
        omega
      exact ⟨ms, C, blackPebbleGame_mTr_mono hle htr, hsub, hmem⟩
    · by_cases hw0 : w ∈ S₀
      · obtain ⟨ms, C, htr, hsub, hmem⟩ := exists_mTr_of_solves_pebblingSearch t₀ S₁ S₀ hdisj
          (fun z hz1 hz0 => by
            have h := hsol z hz1 hz0
            simpa only [DecisionTree.eval_node, hz0 w hw0, Bool.cond_false] using h)
        have hle : S₁.card + t₀.depth + 1 ≤ S₁.card + (DecisionTree.node w t₀ t₁).depth + 1 := by
          simp only [DecisionTree.depth_node]
          omega
        exact ⟨ms, C, blackPebbleGame_mTr_mono hle htr, hsub, hmem⟩
      · have hdisj0 : Disjoint S₁ (insert w S₀) :=
          Finset.disjoint_insert_right.2 ⟨hw1, hdisj⟩
        obtain ⟨ms₀, C₀, htr₀, hsub₀, v, hvC₀, hv⟩ :=
          exists_mTr_of_solves_pebblingSearch t₀ S₁ (insert w S₀) hdisj0
            (fun z hz1 hz0 => by
              have hzw : z w = false := hz0 w (Finset.mem_insert_self w S₀)
              have h := hsol z hz1 (fun u hu => hz0 u (Finset.mem_insert_of_mem hu))
              simpa only [DecisionTree.eval_node, hzw, Bool.cond_false] using h)
        have hle₀ : S₁.card + t₀.depth + 1 ≤ S₁.card + (DecisionTree.node w t₀ t₁).depth + 1 := by
          simp only [DecisionTree.depth_node]
          omega
        have htr₀' := blackPebbleGame_mTr_mono hle₀ htr₀
        rcases hv with hvw0 | rfl
        · rcases Finset.mem_insert.1 hvw0 with rfl | hvS₀
          · have hsub_w : insert v S₁ ⊆ C₀ := Finset.insert_subset hvC₀ hsub₀
            have hC₀_card : C₀.card ≤ S₁.card + (DecisionTree.node v t₀ t₁).depth + 1 :=
              card_le_of_blackPebbleGame_mTr htr₀' (by omega)
            obtain ⟨ms_clean, htr_clean⟩ :=
              exists_blackPebbleGame_mTr_sdiff (G := G) hC₀_card (C₀ \ insert v S₁)
            rw [Finset.sdiff_sdiff_eq_self hsub_w] at htr_clean
            have hdisj1 : Disjoint (insert v S₁) S₀ :=
              Finset.disjoint_insert_left.2 ⟨hw0, hdisj⟩
            obtain ⟨ms₁, C₁, htr₁, hsub₁, hmem₁⟩ :=
              exists_mTr_of_solves_pebblingSearch t₁ (insert v S₁) S₀ hdisj1
                (fun z hz1 hz0 => by
                  have hzv : z v = true := hz1 v (Finset.mem_insert_self v S₁)
                  have h := hsol z (fun u hu => hz1 u (Finset.mem_insert_of_mem hu)) hz0
                  simpa only [DecisionTree.eval_node, hzv, Bool.cond_true] using h)
            have hle₁ : (insert v S₁).card + t₁.depth + 1 ≤
                S₁.card + (DecisionTree.node v t₀ t₁).depth + 1 := by
              rw [Finset.card_insert_of_notMem hw1, DecisionTree.depth_node]
              omega
            have htr₁' := blackPebbleGame_mTr_mono hle₁ htr₁
            exact ⟨ms₀ ++ ms_clean ++ ms₁, C₁,
              LTS.MTr.comp _ (LTS.MTr.comp _ htr₀' htr_clean) htr₁',
              (Finset.subset_insert v S₁).trans hsub₁, hmem₁⟩
          · exact ⟨ms₀, C₀, htr₀', hsub₀, v, hvC₀, Or.inl hvS₀⟩
        · exact ⟨ms₀, C₀, htr₀', hsub₀, v, hvC₀, Or.inr rfl⟩

/-- **Decision-tree to black-pebbling simulation**: if a deterministic decision tree `T` solves
`PebblingSearch G t` on every Boolean labeling, then `t` is black-pebblable in `G` with at most
`T.depth + 1` pebbles. -/
theorem blackPebblable_of_solves_pebblingSearch {V : Type*} [DecidableEq V]
    {G : Digraph V} {t : V} {T : DecisionTree V V}
    (hT : ∀ z : V → Bool, PebblingSearch G t z (T.eval z)) :
    BlackPebblable G (T.depth + 1) t := by
  obtain ⟨ms, C, htr, -, v, hvC, hv⟩ :=
    exists_mTr_of_solves_pebblingSearch (G := G) (t := t) T ∅ ∅ (Finset.disjoint_empty_left ∅)
      (fun z _ _ => hT z)
  have hvt : v = t := hv.resolve_left (Finset.notMem_empty v)
  subst hvt
  refine ⟨ms, C, ?_, hvC⟩
  simpa only [Finset.card_empty, zero_add] using htr

/-- The black pebbling price of `t` is at most `T.depth + 1` for every decision tree `T` solving
`PebblingSearch G t`. -/
theorem blackPebblingPrice_le_of_solves_pebblingSearch {V : Type*} [DecidableEq V]
    {G : Digraph V} {t : V} {T : DecisionTree V V}
    (hT : ∀ z : V → Bool, PebblingSearch G t z (T.eval z)) :
    blackPebblingPrice G t ≤ T.depth + 1 :=
  blackPebblingPrice_le (blackPebblable_of_solves_pebblingSearch hT)

/-- **Pyramid pebbling search query lower bound**: for every `h ≠ 0`, every deterministic decision
tree solving `PebblingSearch (pyramid h) (PyramidVertex.top h)` has depth at least `h + 1`
(by `blackPebblable_of_solves_pebblingSearch` and Cook's theorem `blackPebblingPrice_pyramid_top`).
-/
theorem le_depth_of_solves_pebblingSearch_pyramid {h : ℕ} (hh : h ≠ 0)
    {T : DecisionTree (PyramidVertex h) (PyramidVertex h)}
    (hT : ∀ z : PyramidVertex h → Bool,
      PebblingSearch (pyramid h) (PyramidVertex.top h) z (T.eval z)) :
    h + 1 ≤ T.depth := by
  have hpeb := blackPebblable_of_solves_pebblingSearch hT
  have hcook := PyramidVertex.le_of_blackPebblable (h := h) (v := PyramidVertex.top h) hh hpeb
  simp only [PyramidVertex.top_level] at hcook
  omega

end Cslib.Pebbling
