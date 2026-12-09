/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SetFamily.HiltonMilnerGreeneKleitmanAndBaranyai

/-!
# Tests for `HiltonMilnerGreeneKleitmanAndBaranyai`

Zero-`Real` verification (`assert_not_exists Real`), `@[expose]` definitional transparency checks,
concrete finite non-vacuous instantiations across Greene–Kleitman & Dilworth duality, Erdős–Ko–Rado
star rigidity and `n = 2 * k` non-star equality, Cross-Intersecting & Hilton–Milner, Katona
binomial-ratio and unweighted shadow (including non-degenerate `t = 1, ℓ = k - 1`) and exact
`t`-intersecting (both parities), Frankl–Füredi–Alon weighted `t`-threshold skew Bollobás &
strict skew-vs-symmetric separations, and Baranyai's `K_6^{(2)}` / `K_6^{(3)}` `1`-factorizations,
plus `#guard_msgs` standard-axiom verification on all 22 public declarations.
-/

assert_not_exists Real

public section

namespace CslibFrontierTests.HiltonMilnerGreeneKleitmanAndBaranyai

open Finset Cslib.Combinatorics.ExtremalSetFamily

/-! ### 1. `@[expose]` Definitional Transparency Checks -/

/-- Definitional `@[expose]` check for `starUniformFamily`. -/
example : starUniformFamily 5 2 (0 : Fin 5) =
    (univ.powersetCard 2).filter (fun A : Finset (Fin 5) => (0 : Fin 5) ∈ A) :=
  rfl

/-- Definitional `@[expose]` check for `katonaBound` (even and odd parities). -/
example : katonaBound 4 2 = 5 ∧ katonaBound 5 2 = 10 := by
  decide

/-- Definitional `@[expose]` check for `hiltonMilnerFamily` (`n = 5, k = 2`, size `3`). -/
example : (hiltonMilnerFamily 5 2).card = 3 := by
  decide

/-! ### 2. Concrete Non-Vacuous Instantiations -/

/-- Greene–Kleitman & Dilworth duality on the `4`-element Boolean lattice `Bool × Bool` (`k = 2`
gives `U.card = 3`, `k = 1` gives width `2`). -/
example :
    (∃ (U : Finset (Bool × Bool)) (𝒞 : Finset (Finset (Bool × Bool))),
      IsKAntichainFamily 2 U ∧ IsPosetChainPartition 𝒞 ∧
      U.card = ∑ C ∈ 𝒞, min C.card 2) ∧
    (∃ (A : Finset (Bool × Bool)) (𝒞 : Finset (Finset (Bool × Bool))),
      IsAntichain (· ≤ ·) (A : Set (Bool × Bool)) ∧ IsPosetChainPartition 𝒞 ∧ A.card = 𝒞.card) :=
  ⟨(greene_kleitman_duality (Bool × Bool) 2).right,
   (dilworth_chainPartition_duality (Bool × Bool)).right⟩

/-- Direct Erdős–Ko–Rado bound on `starUniformFamily 5 2 0` (`card ≤ C(4, 1) = 4`). -/
example : (starUniformFamily 5 2 0).card ≤ 4 :=
  erdos_ko_rado_card_le (n := 5) (k := 2) (by decide) (by decide)
    (fun A hA => (mem_filter.mp hA).left)
    (fun A hA B hB => Finset.card_pos.mpr ⟨0, mem_inter.mpr ⟨(mem_filter.mp hA).right,
      (mem_filter.mp hB).right⟩⟩)

/-- Cross-intersecting Hilton–Milner exactness at `(n = 5, k = 2)` (`C(5, 2) - C(3, 2) + 1 = 8`). -/
example :
    ∃ ℰ₀ ℰ₁ : Finset (Finset (Fin 5)),
      ℰ₀ ⊆ univ.powersetCard 2 ∧ ℰ₁ ⊆ univ.powersetCard 2 ∧
      ℰ₀.Nonempty ∧ ℰ₁.Nonempty ∧
      (∀ A ∈ ℰ₀, ∀ B ∈ ℰ₁, (A ∩ B).Nonempty) ∧
      ℰ₀.card + ℰ₁.card = 8 :=
  (cross_intersecting_hilton_milner (n := 5) (k := 2) (by decide) (by decide)).right

/-- Hilton–Milner exactness at `(n = 7, k = 3)`: `HM(7, 3) = C(6, 2) - C(3, 2) + 1 = 13 < 15`. -/
example :
    hiltonMilnerFamily 7 3 ⊆ univ.powersetCard 3 ∧
    IsTIntersecting 1 (hiltonMilnerFamily 7 3) ∧
    (hiltonMilnerFamily 7 3).card = 13 := by
  obtain ⟨_, _, hsub, hint, _, hcard⟩ :=
    hilton_milner_card_le_and_attained (n := 7) (k := 3) (by decide) (by decide)
  exact ⟨hsub, hint, hcard.trans (by decide)⟩

/-- EKR star rigidity at `(n = 5, k = 2)` vs. non-star EKR-extremal family at `(n = 4, k = 2)`. -/
example :
    (∀ ℱ : Finset (Finset (Fin 5)), ℱ ⊆ univ.powersetCard 2 → IsTIntersecting 1 ℱ →
      (ℱ.card = 4 ↔ ∃ x : Fin 5, ℱ = starUniformFamily 5 2 x)) ∧
    (∃ ℱ : Finset (Finset (Fin 4)), ℱ ⊆ univ.powersetCard 2 ∧ IsTIntersecting 1 ℱ ∧
      ℱ.card = 3 ∧ ∀ x : Fin 4, ∃ A ∈ ℱ, x ∉ A) := by
  have h := erdos_ko_rado_eq_iff_isStar_and_two_mul_counterexample
  exact ⟨fun ℱ hu hi => by simpa using h.left (n := 5) (k := 2) (by decide) (by decide) hu hi,
    by simpa using h.right (k := 2) (by decide)⟩

/-- Katona (1964, Thm. 2) binomial-ratio and unweighted shadow bounds on `2`-intersecting `3`-sets
of `Fin 5` containing `{0, 1}` (`ℓ = 2`, ratio `C(4, 2) / C(4, 3) = 6 / 4`) and non-degenerate
`1`-intersecting `3`-sets `starUniformFamily 5 3 0` at `t = 1, ℓ = k - 1 = 2`. -/
example :
    (let 𝒢 : Finset (Finset (Fin 5)) :=
      (univ.powersetCard 3).filter (fun A => (0 : Fin 5) ∈ A ∧ (1 : Fin 5) ∈ A)
     𝒢.card * 6 ≤ (layerShadow 2 𝒢).card * 4 ∧ 𝒢.card ≤ (layerShadow 2 𝒢).card) ∧
    ((starUniformFamily 5 3 0).card * 10 ≤ (layerShadow 2 (starUniformFamily 5 3 0)).card * 10 ∧
     (starUniformFamily 5 3 0).card ≤ (layerShadow 2 (starUniformFamily 5 3 0)).card) := by
  constructor
  · intro 𝒢
    have hu : 𝒢 ⊆ univ.powersetCard 3 := fun A hA => (mem_filter.mp hA).left
    have hi : IsTIntersecting 2 𝒢 := fun A hA B hB => by
      have hsub : ({0, 1} : Finset (Fin 5)) ⊆ A ∩ B := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact mem_inter.mpr ⟨(mem_filter.mp hA).right.left, (mem_filter.mp hB).right.left⟩
        · rw [mem_singleton.mp hx']
          exact mem_inter.mpr ⟨(mem_filter.mp hA).right.right, (mem_filter.mp hB).right.right⟩
      exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 5)).card).trans (Finset.card_le_card hsub)
    exact ⟨katona_shadow_binomial_ratio_le (n := 5) (k := 3) (t := 2) (ℓ := 2)
        (by decide) (by decide) (by decide) (by decide) hu hi,
      katona_shadow_card_le (n := 5) (k := 3) (t := 2) (ℓ := 2)
        (by decide) (by decide) (by decide) (by decide) hu hi⟩
  · have hu : starUniformFamily 5 3 0 ⊆ univ.powersetCard 3 := fun A hA => (mem_filter.mp hA).left
    have hi : IsTIntersecting 1 (starUniformFamily 5 3 0) := fun A hA B hB =>
      Finset.card_pos.mpr ⟨0, mem_inter.mpr ⟨(mem_filter.mp hA).right, (mem_filter.mp hB).right⟩⟩
    exact ⟨katona_shadow_binomial_ratio_le (n := 5) (k := 3) (t := 1) (ℓ := 2)
        (by decide) (by decide) (by decide) (by decide) hu hi,
      katona_shadow_card_le (n := 5) (k := 3) (t := 1) (ℓ := 2)
        (by decide) (by decide) (by decide) (by decide) hu hi⟩

/-- Katona exact `t`-intersecting theorem at even `(n = 4, t = 2)` (bound `5`) and odd
`(n = 5, t = 2)` (bound `10`). -/
example :
    IsTIntersecting 2 (katonaExtremalFamily 4 2) ∧ (katonaExtremalFamily 4 2).card = 5 ∧
    IsTIntersecting 2 (katonaExtremalFamily 5 2) ∧ (katonaExtremalFamily 5 2).card = 10 := by
  obtain ⟨_, hint4, hcard4⟩ :=
    katona_t_intersecting_theorem (n := 4) (t := 2) (by decide) (by decide)
  obtain ⟨_, hint5, hcard5⟩ :=
    katona_t_intersecting_theorem (n := 5) (t := 2) (by decide) (by decide)
  exact ⟨hint4, hcard4.trans (by decide), hint5, hcard5.trans (by decide)⟩

/-- Direct weighted `t`-threshold skew Bollobás instantiation (`a = 2, b = 2, t = 1`). -/
example :
    let A : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then {0, 1} else {0, 2}
    let B : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then {0, 2} else {0, 1}
    ∑ i : Fin 2, ((2 - max (A i).card 1) + (2 - max (B i).card 1)).choose (2 - max (A i).card 1) ≤
      2 := by
  intro A B
  have h := sum_choose_le_of_skew_card_inter_gt (ι := Fin 2) (α := Fin 3)
    (A := A) (B := B) (a := 2) (b := 2) (t := 1) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simpa using h

/-- Alon–Füredi `t`-threshold extremal family (`a = 3, b = 3, t = 1`, size `C(4, 2) = 6`) and
strict skew-vs-symmetric LYM `= 2` separation at `a = 2, b = 2`. -/
example :
    (∃ A B : Fin 6 → Finset (Fin 5),
      (∀ i, (A i).card = 3 ∧ (B i).card = 3 ∧ (A i ∩ B i).card = 1) ∧
      (∀ i j, i < j → 1 < (A i ∩ B j).card)) ∧
    (∃ A B : Fin 2 → Finset (Fin 2),
      (∀ i, (A i).card ≤ 2 ∧ (B i).card ≤ 2 ∧ Disjoint (A i) (B i)) ∧
      (∀ i j, i < j → (A i ∩ B j).Nonempty) ∧
      (∑ i : Fin 2, (((((A i).card + (B i).card).choose (A i).card : ℕ) : ℚ))⁻¹ = 2)) := by
  obtain ⟨_, hcor⟩ := skew_bollobas_alon_furedi_corollaries.{0, 0}
  exact ⟨(hcor (a := 3) (b := 3) (t := 1) (by decide) (by decide)).right,
    (exists_skew_not_symm_extremal_and_lym_violation (a := 2) (b := 2)
      (by decide) (by decide)).right⟩

/-- Baranyai complete hypergraph `1`-factorization of `K_6^{(2)}` (`5` factors of `3` edges) and
`K_6^{(3)}` (`10` factors of `2` edges). -/
example :
    (∃ F : Fin 5 → Finset (Finset (Fin 6)),
      (∀ i, IsHypergraphOneFactor 6 2 (F i) ∧ (F i).card = 3) ∧
      Pairwise (fun i j => Disjoint (F i) (F j)) ∧
      univ.biUnion F = univ.powersetCard 2) ∧
    (∃ F : Fin 10 → Finset (Finset (Fin 6)),
      (∀ i, IsHypergraphOneFactor 6 3 (F i) ∧ (F i).card = 2) ∧
      Pairwise (fun i j => Disjoint (F i) (F j)) ∧
      univ.biUnion F = univ.powersetCard 3) :=
  ⟨baranyai_complete_hypergraph_factorization (n := 6) (k := 2)
      (by decide) (by decide) (by decide),
   baranyai_complete_hypergraph_factorization (n := 6) (k := 3)
      (by decide) (by decide) (by decide)⟩

/-! ### 3. Standard-Axiom Guards (`22 / 22` Public Declarations) -/

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.IsPosetChainPartition' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsPosetChainPartition

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.IsKAntichainFamily' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsKAntichainFamily

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.IsTIntersecting' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsTIntersecting

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.starUniformFamily' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms starUniformFamily

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.hiltonMilnerFamily' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hiltonMilnerFamily

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.layerShadow' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms layerShadow

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.katonaBound' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms katonaBound

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.katonaExtremalFamily' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms katonaExtremalFamily

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.IsHypergraphOneFactor' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsHypergraphOneFactor

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.greene_kleitman_duality' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms greene_kleitman_duality

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.dilworth_chainPartition_duality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dilworth_chainPartition_duality

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.erdos_ko_rado_card_le' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms erdos_ko_rado_card_le

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.cross_intersecting_hilton_milner' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cross_intersecting_hilton_milner

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.hilton_milner_card_le_and_attained' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilton_milner_card_le_and_attained

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.erdos_ko_rado_eq_iff_isStar_and_two_mul_counterexample'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms erdos_ko_rado_eq_iff_isStar_and_two_mul_counterexample

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.katona_shadow_binomial_ratio_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms katona_shadow_binomial_ratio_le

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.katona_shadow_card_le' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms katona_shadow_card_le

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.katona_t_intersecting_theorem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms katona_t_intersecting_theorem

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.sum_choose_le_of_skew_card_inter_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_choose_le_of_skew_card_inter_gt

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.skew_bollobas_alon_furedi_corollaries' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms skew_bollobas_alon_furedi_corollaries

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.exists_skew_not_symm_extremal_and_lym_violation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_skew_not_symm_extremal_and_lym_violation

/--
info: 'Cslib.Combinatorics.ExtremalSetFamily.baranyai_complete_hypergraph_factorization' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms baranyai_complete_hypergraph_factorization

end CslibFrontierTests.HiltonMilnerGreeneKleitmanAndBaranyai
