/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ErdosStoneMoonMoserAndCaroWei
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Verification tests for `ErdosStoneMoonMoserAndCaroWei`

Strictly zero-`Real`, zero-`Complex`, zero-`native_decide`, zero-`sorry` non-vacuity checks and
exhaustive `#guard_msgs` standard-axiom checks covering all public theorems in
`Cslib.SimpleGraph.ErdosStoneMoonMoser`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.ErdosStoneMoonMoserAndCaroWei

open Cslib.SimpleGraph.ErdosStoneMoonMoser
open scoped BigOperators _root_.SimpleGraph

/-! ### 1. Caro–Wei rational bounds, Mathlib bridges, and equality `iff` witnesses -/

example :
    maxIndepCard (⊥ : SimpleGraph Empty) = 0 ∧
    maxCliqueCard (⊥ : SimpleGraph Empty) = 0 ∧
    (⊥ : SimpleGraph Empty).indepNum = 0 ∧
    (⊥ : SimpleGraph Empty).cliqueNum = 0 ∧
    ∑ v : Empty, (((⊥ : SimpleGraph Empty).degree v + 1 : ℚ))⁻¹ =
      (maxIndepCard (⊥ : SimpleGraph Empty) : ℚ) ∧
    ∑ v : Empty, ((Fintype.card Empty - (⊥ : SimpleGraph Empty).degree v : ℚ))⁻¹ =
      (maxCliqueCard (⊥ : SimpleGraph Empty) : ℚ) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [← maxIndepCard_eq_indepNum]; decide
  · rw [← maxCliqueCard_eq_cliqueNum]; decide
  · exact (caro_wei_eq_maxIndepCard_iff (⊥ : SimpleGraph Empty)).mpr (fun u => u.elim)
  · exact (caro_wei_eq_maxCliqueCard_iff (⊥ : SimpleGraph Empty)).mpr
      SimpleGraph.IsCompleteMultipartite.bot

example :
    (∃ S : Finset (Fin 5), (SimpleGraph.cycleGraph 5).IsIndepSet (S : Set (Fin 5)) ∧ S.card = 2) ∧
    (∃ C : Finset (Fin 5), (SimpleGraph.cycleGraph 5).IsClique (C : Set (Fin 5)) ∧ C.card = 2) ∧
    (SimpleGraph.cycleGraph 5).indepNum = 2 ∧
    (SimpleGraph.cycleGraph 5).cliqueNum = 2 ∧
    ∑ v : Fin 5, (((SimpleGraph.cycleGraph 5).degree v + 1 : ℚ))⁻¹ <
      (maxIndepCard (SimpleGraph.cycleGraph 5) : ℚ) := by
  have hspec := maxIndepCard_and_maxCliqueCard_spec (SimpleGraph.cycleGraph 5)
  have hα : maxIndepCard (SimpleGraph.cycleGraph 5) = 2 := by decide
  have hω : maxCliqueCard (SimpleGraph.cycleGraph 5) = 2 := by decide
  have hle := caro_wei_le_maxIndepCard (SimpleGraph.cycleGraph 5)
  have hne : ∑ v : Fin 5, (((SimpleGraph.cycleGraph 5).degree v + 1 : ℚ))⁻¹ ≠
      (maxIndepCard (SimpleGraph.cycleGraph 5) : ℚ) := by
    intro heq
    have htrans := (caro_wei_eq_maxIndepCard_iff (SimpleGraph.cycleGraph 5)).mp heq
    have h02 : (SimpleGraph.cycleGraph 5).Adj 0 2 :=
      htrans 0 1 2 (by decide) (by decide) (by decide)
    exact (by decide : ¬ (SimpleGraph.cycleGraph 5).Adj 0 2) h02
  exact ⟨hα ▸ hspec.left, hω ▸ hspec.right.right.left,
    (maxIndepCard_eq_indepNum _).symm.trans hα,
    (maxCliqueCard_eq_cliqueNum _).symm.trans hω,
    lt_of_le_of_ne hle hne⟩

example :
    ∑ v : Fin 6, (((moonMoserIndepGraph 6).degree v + 1 : ℚ))⁻¹ =
      (maxIndepCard (moonMoserIndepGraph 6) : ℚ) ∧
    maxIndepCard (moonMoserIndepGraph 6) = 2 := by
  refine ⟨(caro_wei_eq_maxIndepCard_iff (moonMoserIndepGraph 6)).mpr ?_, by decide⟩
  intro u v w huv hvw huw
  exact ⟨huw, huv.right.trans hvw.right⟩

example :
    ∑ v : Fin 6, ((Fintype.card (Fin 6) - (moonMoserExtremalGraph 6).degree v : ℚ))⁻¹ =
      (maxCliqueCard (moonMoserExtremalGraph 6) : ℚ) ∧
    maxCliqueCard (moonMoserExtremalGraph 6) = 2 := by
  refine ⟨(caro_wei_eq_maxCliqueCard_iff (moonMoserExtremalGraph 6)).mpr ?_, by decide⟩
  refine ⟨fun u v w hnuv hnvw => ?_⟩
  have h1 : moonMoserPart 6 u = moonMoserPart 6 v := by
    by_contra hne; exact hnuv hne
  have h2 : moonMoserPart 6 v = moonMoserPart 6 w := by
    by_contra hne; exact hnvw hne
  intro hadj
  exact hadj (h1.trans h2)

example :
    ∑ v : Fin 5, ((Fintype.card (Fin 5) - (SimpleGraph.cycleGraph 5).degree v : ℚ))⁻¹ ≤
      (maxCliqueCard (SimpleGraph.cycleGraph 5) : ℚ) :=
  caro_wei_le_maxCliqueCard (SimpleGraph.cycleGraph 5)

/-! ### 2. Erdős degree majorization and rigidity witnesses -/

private lemma cliqueFree3_of_no_triangle {V : Type} (G : SimpleGraph V)
    (hno : ∀ x y z : V, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)) : G.CliqueFree 3 := by
  let _ : DecidableEq V := Classical.decEq V
  intro s ⟨hs_cl, hs_card⟩
  have hmem : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b := hs_cl
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs_card
  have h1 := hmem a (by simp only [Finset.mem_insert, true_or]) b
    (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) hab
  have h2 := hmem a (by simp only [Finset.mem_insert, true_or]) c
    (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]) hac
  have h3 := hmem b (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) c
    (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]) hbc
  exact hno a b c ⟨h1, h2, h3⟩

private lemma cycleGraph5_cliqueFree3 : (SimpleGraph.cycleGraph 5).CliqueFree 3 :=
  cliqueFree3_of_no_triangle (SimpleGraph.cycleGraph 5) (by decide)

example :
    (∃ c : Fin 5 → Fin 2,
      ∀ v : Fin 5, (SimpleGraph.cycleGraph 5).degree v ≤
        ((⊤ : SimpleGraph (Fin 2)).comap c).degree v) ∧
    (∃ c : Fin 6 → Fin 2, SimpleGraph.turanGraph 6 2 = (⊤ : SimpleGraph (Fin 2)).comap c) := by
  obtain ⟨c5, hle5, _⟩ := erdos_degree_majorization (SimpleGraph.cycleGraph 5)
    (by decide : 1 ≤ 2) cycleGraph5_cliqueFree3
  have h6cf : (SimpleGraph.turanGraph 6 2).CliqueFree 3 :=
    SimpleGraph.turanGraph_cliqueFree (by decide : 0 < 2)
  obtain ⟨c6, hle6, hrig6⟩ := erdos_degree_majorization (SimpleGraph.turanGraph 6 2)
    (by decide : 1 ≤ 2) h6cf
  have hmp_cf : ((⊤ : SimpleGraph (Fin 2)).comap c6).CliqueFree 3 := by
    intro s ⟨hs_cl, hs_card⟩
    obtain ⟨a, b, hab, hce⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun x : {x // x ∈ s} => c6 x.val)
      (by rw [Fintype.card_fin, Fintype.card_coe, hs_card]; omega)
    exact hs_cl a.property b.property (fun h => hab (Subtype.ext h)) hce
  have hmp_le : ((⊤ : SimpleGraph (Fin 2)).comap c6).edgeFinset.card ≤
      SimpleGraph.turanNumber (Fintype.card (Fin 6)) 2 := hmp_cf.card_edgeFinset_le
  have hsum_eq : ∑ v : Fin 6, (SimpleGraph.turanGraph 6 2).degree v =
      ∑ v : Fin 6, ((⊤ : SimpleGraph (Fin 2)).comap c6).degree v := by
    have h1 := (SimpleGraph.turanGraph 6 2).sum_degrees_eq_twice_card_edges
    have h2 := ((⊤ : SimpleGraph (Fin 2)).comap c6).sum_degrees_eq_twice_card_edges
    have hsum_le : ∑ v : Fin 6, (SimpleGraph.turanGraph 6 2).degree v ≤
        ∑ v : Fin 6, ((⊤ : SimpleGraph (Fin 2)).comap c6).degree v :=
      Finset.sum_le_sum fun v _ => hle6 v
    have h6eq : (SimpleGraph.turanGraph 6 2).edgeFinset.card = 9 := by decide
    have ht6 : SimpleGraph.turanNumber (Fintype.card (Fin 6)) 2 = 9 := by
      rw [Fintype.card_fin, SimpleGraph.turanNumber_two]; decide
    omega
  have hdeq : ∀ v : Fin 6, (SimpleGraph.turanGraph 6 2).degree v =
      ((⊤ : SimpleGraph (Fin 2)).comap c6).degree v :=
    fun v => (Finset.sum_eq_sum_iff_of_le (fun w _ => hle6 w)).mp hsum_eq v (Finset.mem_univ v)
  exact ⟨⟨c5, hle5⟩, ⟨c6, hrig6 hdeq⟩⟩

/-! ### 3. Moon–Moser bounds, `Maximal` bridges, `n = 3k` uniqueness, `n = 4` non-uniqueness -/

example :
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map moonMoserBound =
      [1, 1, 2, 3, 4, 6, 9, 12, 18, 27, 36] := by
  decide

example :
    Maximal (SimpleGraph.cycleGraph 5).IsClique (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) ∧
    Maximal (SimpleGraph.cycleGraph 5).IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) ∧
    (maximalCliquesFinset (SimpleGraph.cycleGraph 5)).card ≤ moonMoserBound 5 ∧
    (maximalIndepFinset (SimpleGraph.cycleGraph 5)).card ≤ moonMoserBound 5 :=
  ⟨(mem_maximalCliquesFinset_iff (SimpleGraph.cycleGraph 5) {0, 1}).mp (by decide),
   (mem_maximalIndepFinset_iff (SimpleGraph.cycleGraph 5) {0, 2}).mp (by decide),
   card_maximalCliquesFinset_le (SimpleGraph.cycleGraph 5),
   card_maximalIndepFinset_le (SimpleGraph.cycleGraph 5)⟩

example :
    (maximalCliquesFinset (moonMoserExtremalGraph 6)).card = 9 ∧
    (maximalIndepFinset (moonMoserIndepGraph 6)).card = 9 ∧
    (maximalCliquesFinset (moonMoserExtremalGraph 7)).card = 12 := by
  have h6 := card_maximalCliquesFinset_extremal 6
  have h7 := card_maximalCliquesFinset_extremal 7
  exact ⟨h6.left, h6.right.left, h7.left⟩

example :
    Nonempty (SimpleGraph.turanGraph 6 2 ≃g moonMoserExtremalGraph 6) ∧
    Nonempty ((SimpleGraph.turanGraph 6 2)ᶜ ≃g moonMoserIndepGraph 6) := by
  have hcl : (maximalCliquesFinset (SimpleGraph.turanGraph 6 2)).card = moonMoserBound (3 * 2) := by
    decide
  have hiso_cl := ((card_maximalCliquesFinset_eq_iff_iso (SimpleGraph.turanGraph 6 2) (k := 2)
    (by decide) (Fintype.card_fin 6)).left).mp hcl
  let _ : DecidableRel (SimpleGraph.turanGraph 6 2)ᶜ.Adj :=
    fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ (SimpleGraph.turanGraph 6 2).Adj u v))
  have hind : (maximalIndepFinset (SimpleGraph.turanGraph 6 2)ᶜ).card = moonMoserBound (3 * 2) := by
    decide
  have hiso_ind := ((card_maximalCliquesFinset_eq_iff_iso (SimpleGraph.turanGraph 6 2)ᶜ (k := 2)
    (by decide) (Fintype.card_fin 6)).right).mp hind
  exact ⟨hiso_cl, hiso_ind⟩

example :
    (maximalCliquesFinset (moonMoserExtremalGraph 4)).card = 4 ∧
    (maximalCliquesFinset (SimpleGraph.turanGraph 4 2)).card = 4 ∧
    IsEmpty (moonMoserExtremalGraph 4 ≃g SimpleGraph.turanGraph 4 2) :=
  exists_noniso_moonMoser_four

/-! ### 4. Quantitative pure-`ℚ` Erdős–Stone and Erdős–Simonovits witnesses -/

example : erdosStoneThreshold 1 1 (1 / 4) = 256 := by
  unfold erdosStoneThreshold erdosStoneMinDegThreshold
  have h : (2 : ℚ) / min ((1 / 4 : ℚ) / 2) (((4 * 1 : ℕ) : ℚ)⁻¹) = (16 : ℕ) := by norm_num
  rw [h, Nat.ceil_natCast]
  rfl

example :
    let N₀ := erdosStoneThreshold 2 3 (1 / 10)
    1 ≤ N₀ ∧
    (SimpleGraph.turanGraph (3 * N₀) 3).CliqueFree 4 ∧
    SimpleGraph.completeEquipartiteGraph 3 3 ⊑ SimpleGraph.turanGraph (3 * N₀) 3 := by
  intro N₀
  have hN₀ : 1 ≤ N₀ := one_le_erdosStoneThreshold (r := 2) (t := 3) (by decide) (by decide)
    (by norm_num : (0 : ℚ) < 1 / 10)
  have hcf : (SimpleGraph.turanGraph (3 * N₀) 3).CliqueFree 4 :=
    SimpleGraph.turanGraph_cliqueFree (by decide : 0 < 3)
  have hturan : (SimpleGraph.turanGraph (3 * N₀) 3).edgeFinset.card = 3 * N₀ ^ 2 := by
    change SimpleGraph.turanNumber (3 * N₀) 3 = 3 * N₀ ^ 2
    rw [SimpleGraph.turanNumber_three]
    have hmul : (3 * N₀) ^ 2 = 3 * (3 * N₀ ^ 2) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  have hdens :
      (1 - (2 : ℚ)⁻¹ + (1 / 10 : ℚ)) * ((Fintype.card (Fin (3 * N₀)) : ℚ) ^ 2) ≤
        2 * ((SimpleGraph.turanGraph (3 * N₀) 3).edgeFinset.card : ℚ) := by
    rw [Fintype.card_fin, hturan]
    push_cast
    nlinarith [sq_nonneg (N₀ : ℚ)]
  exact ⟨hN₀, hcf, erdos_stone_quantitative (r := 2) (t := 3) (by decide) (by decide)
    (by norm_num : (0 : ℚ) < 1 / 10) (SimpleGraph.turanGraph (3 * N₀) 3)
    (by rw [Fintype.card_fin]; omega) hdens⟩

private def cycle5Col3 : Fin 5 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2

private lemma cycle5_colorable3 : (SimpleGraph.cycleGraph 5).Colorable 3 :=
  ⟨SimpleGraph.Coloring.mk cycle5Col3 (fun {u v} hadj => by
    fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide)⟩

private lemma cycle5_not_colorable2 : ¬ (SimpleGraph.cycleGraph 5).Colorable 2 := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  have h23 : c 2 ≠ c 3 := c.valid (by decide)
  have h34 : c 3 ≠ c 4 := c.valid (by decide)
  have h40 : c 4 ≠ c 0 := c.valid (by decide)
  generalize c 0 = a0, c 1 = a1, c 2 = a2, c 3 = a3, c 4 = a4 at h01 h12 h23 h34 h40
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> fin_cases a4 <;>
    simp_all only [ne_eq, not_true_eq_false]

example :
    (∃ M : ℕ, 10 ≤ M ∧
      (SimpleGraph.cycleGraph 5).Free (SimpleGraph.turanGraph M 2) ∧
      (1 - (2 : ℚ)⁻¹) * ((M : ℚ) ^ 2) - (2 : ℚ) ≤
        2 * (SimpleGraph.turanNumber M 2 : ℚ) ∧
      2 * (SimpleGraph.turanNumber M 2 : ℚ) <
        (1 - (2 : ℚ)⁻¹ + (1 / 10 : ℚ)) * ((M : ℚ) ^ 2) ∧
      (1 - (2 : ℚ)⁻¹ + (1 / 10 : ℚ)) * ((M : ℚ) ^ 2) < (M : ℚ) * ((M : ℚ) - 1)) ∧
    ((SimpleGraph.cycleGraph 5).Free (SimpleGraph.turanGraph 10 2) ∧
      (1 - (2 : ℚ)⁻¹) * ((10 : ℚ) ^ 2) - (2 : ℚ) ≤
        2 * (SimpleGraph.turanNumber 10 2 : ℚ)) := by
  have hp := erdos_simonovits_chromatic_pincer.{0, 0} (SimpleGraph.cycleGraph 5) (r := 2)
    (by decide) cycle5_colorable3 cycle5_not_colorable2
  obtain ⟨N₀, _, hup⟩ := hp.left (1 / 10) (by norm_num)
  set M : ℕ := max N₀ 10
  have hlow := hp.right M
  have hlt := hup (SimpleGraph.turanGraph M 2) (by rw [Fintype.card_fin]; exact le_max_left _ _)
    hlow.left
  rw [Fintype.card_fin] at hlt
  have hM10 : (10 : ℚ) ≤ (M : ℚ) := by exact_mod_cast le_max_right N₀ 10
  have htriv : (1 - (2 : ℚ)⁻¹ + (1 / 10 : ℚ)) * ((M : ℚ) ^ 2) < (M : ℚ) * ((M : ℚ) - 1) := by
    nlinarith
  exact ⟨⟨M, le_max_right _ _, hlow.left, hlow.right, hlt, htriv⟩, hp.right 10⟩

/-! ### 5. Wenger girth-`8` witnesses over `ZMod 2`, `ZMod 3`, and `ℚ` -/

example :
    (wengerC6Graph ℚ).Adj (false, (0, 0, 0)) (true, (0, 0, 0)) ∧
    (wengerC6Graph ℚ).Adj (true, (0, 0, 0)) (false, (0, 0, 0)) ∧
    ¬ (wengerC6Graph ℚ).Adj (false, (0, 0, 0)) (false, (1, 0, 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [wengerC6Graph_adj_false_true]; norm_num
  · rw [wengerC6Graph_adj_true_false]; norm_num
  · exact wengerC6Graph_adj_same false _ _

example :
    Fintype.card (Bool × (ZMod 2 × ZMod 2 × ZMod 2)) = 16 ∧
    (∀ v : Bool × (ZMod 2 × ZMod 2 × ZMod 2), (wengerC6Graph (ZMod 2)).degree v = 2) ∧
    (wengerC6Graph (ZMod 2)).edgeFinset.card = 16 ∧
    (wengerC6Graph (ZMod 2)).IsBipartite ∧
    (wengerC6Graph (ZMod 2)).egirth = 8 ∧
    (wengerC6Graph (ZMod 2)).girth = 8 ∧
    SimpleGraph.cycleGraph 8 ⊑ wengerC6Graph (ZMod 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨hV, hdeg, hedge⟩ := wengerC6Graph_card_deg_and_edges (ZMod 2)
  have hg := wengerC6Graph_bipartite_and_exact_girth_eight (ZMod 2)
  rw [ZMod.card 2] at hV hdeg hedge
  exact ⟨hV, hdeg, hedge, hg.left, hg.right.left, hg.right.right.left, hg.right.right.right.right⟩

example :
    Fintype.card (Bool × (ZMod 3 × ZMod 3 × ZMod 3)) = 54 ∧
    (∀ v : Bool × (ZMod 3 × ZMod 3 × ZMod 3), (wengerC6Graph (ZMod 3)).degree v = 3) ∧
    (wengerC6Graph (ZMod 3)).edgeFinset.card = 81 ∧
    (wengerC6Graph (ZMod 3)).IsBipartite ∧
    (wengerC6Graph (ZMod 3)).girth = 8 ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ 7 → (SimpleGraph.cycleGraph k).Free (wengerC6Graph (ZMod 3))) ∧
    SimpleGraph.cycleGraph 8 ⊑ wengerC6Graph (ZMod 3) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hV, hdeg, hedge⟩ := wengerC6Graph_card_deg_and_edges (ZMod 3)
  have hg := wengerC6Graph_bipartite_and_exact_girth_eight (ZMod 3)
  rw [ZMod.card 3] at hV hdeg hedge
  exact ⟨hV, hdeg, hedge, hg.left, hg.right.right.left, hg.right.right.right.left,
    hg.right.right.right.right⟩

example :
    (wengerC6Graph ℚ).IsBipartite ∧
    (wengerC6Graph ℚ).egirth = 8 ∧
    (wengerC6Graph ℚ).girth = 8 ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ 7 → (SimpleGraph.cycleGraph k).Free (wengerC6Graph ℚ)) ∧
    SimpleGraph.cycleGraph 8 ⊑ wengerC6Graph ℚ :=
  wengerC6Graph_bipartite_and_exact_girth_eight ℚ

/-! ### 6. Exhaustive standard-axiom checks on all 23 public theorems -/

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.maxIndepCard_and_maxCliqueCard_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms maxIndepCard_and_maxCliqueCard_spec

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.maxIndepCard_eq_indepNum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms maxIndepCard_eq_indepNum

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.maxCliqueCard_eq_cliqueNum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms maxCliqueCard_eq_cliqueNum

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.caro_wei_le_maxIndepCard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms caro_wei_le_maxIndepCard

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.caro_wei_le_maxCliqueCard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms caro_wei_le_maxCliqueCard

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.caro_wei_eq_maxIndepCard_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms caro_wei_eq_maxIndepCard_iff

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.caro_wei_eq_maxCliqueCard_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms caro_wei_eq_maxCliqueCard_iff

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.erdos_degree_majorization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms erdos_degree_majorization

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.mem_maximalCliquesFinset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_maximalCliquesFinset_iff

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.mem_maximalIndepFinset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_maximalIndepFinset_iff

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.card_maximalIndepFinset_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_maximalIndepFinset_le

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.card_maximalCliquesFinset_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_maximalCliquesFinset_le

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.card_maximalCliquesFinset_extremal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_maximalCliquesFinset_extremal

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.card_maximalCliquesFinset_eq_iff_iso' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_maximalCliquesFinset_eq_iff_iso

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.exists_noniso_moonMoser_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_noniso_moonMoser_four

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.one_le_erdosStoneThreshold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_le_erdosStoneThreshold

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.erdos_stone_quantitative' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms erdos_stone_quantitative

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.erdos_simonovits_chromatic_pincer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms erdos_simonovits_chromatic_pincer

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.wengerC6Graph_adj_false_true' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms wengerC6Graph_adj_false_true

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.wengerC6Graph_adj_true_false' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms wengerC6Graph_adj_true_false

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.wengerC6Graph_adj_same' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms wengerC6Graph_adj_same

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.wengerC6Graph_card_deg_and_edges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wengerC6Graph_card_deg_and_edges

/--
info: 'Cslib.SimpleGraph.ErdosStoneMoonMoser.wengerC6Graph_bipartite_and_exact_girth_eight'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wengerC6Graph_bipartite_and_exact_girth_eight

end CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.ErdosStoneMoonMoserAndCaroWei
