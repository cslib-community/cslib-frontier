/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic

/-!
# Concrete non-vacuity and axiom-guard tests for `HoffmanSingletonMooreAndFriendship`

Exercises all 20 public theorems of
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship` on closed,
concrete, non-vacuous witnesses under ordinary `import` and `assert_not_exists Real`, and guards
the axiom footprints of all 20 public theorems within `{propext, Classical.choice, Quot.sound}`.
-/

assert_not_exists Real

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Combinatorics.HoffmanSingletonMooreAndFriendship

open Cslib.Combinatorics.MooreAndFriendship

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem card_zmod5_mod4 : Fintype.card (ZMod 5) % 4 = 1 := by
  rw [ZMod.card 5]

private theorem five_le_card_zmod5 : 5 ≤ Fintype.card (ZMod 5) := by
  rw [ZMod.card 5]

private theorem card_zmod13_mod4 : Fintype.card (ZMod 13) % 4 = 1 := by
  rw [ZMod.card 13]

private theorem five_le_card_zmod13 : 5 ≤ Fintype.card (ZMod 13) := by
  rw [ZMod.card 13]; decide

/-! ### 1. Moore bounds and odd-cycle equality witnesses -/

example : mooreBound 7 2 = 50 := by
  rw [mooreBound_two (by decide : 1 ≤ 7)]
  decide

example : Fintype.card (Fin 5) ≤ mooreBound 2 2 := by
  have hodd := card_cycleGraph_odd_eq_mooreBound (d := 2) (by decide)
  have hdeg : ∀ v : Fin 5, (SimpleGraph.cycleGraph 5).degree v ≤ 2 := by
    intro v; revert v; decide
  exact card_le_mooreBound_of_forall_edist_le (SimpleGraph.cycleGraph 5) 0 hdeg (hodd.right 0)

example : Fintype.card HoffmanSingletonVertex ≤ 7 ^ 2 + 1 := by
  obtain ⟨hmoore, _, _, hdiam⟩ := isMooreGraphGirthFive_hoffmanSingletonGraph
  exact card_le_sq_add_one_of_forall_edist_le_two hoffmanSingletonGraph (by decide)
    (.inl (0, 0)) (fun v => (hmoore.regular v).le) (hdiam (.inl (0, 0)))

example : Fintype.card (Fin 7) = mooreBound 2 3 ∧
    ∀ u v : Fin 7, (SimpleGraph.cycleGraph 7).edist u v ≤ 3 :=
  card_cycleGraph_odd_eq_mooreBound (d := 3) (by decide)

/-! ### 2. Strongly regular graph tiers, complement, Bose–Mesner, and Paley witnesses -/

example : IsStronglyRegular petersenMooreGraphᶜ 10 6 3 4 := by
  have hSRG := (isMooreGraphGirthFive_iff_isStronglyRegular petersenMooreGraph 3).mp
    isMooreGraphGirthFive_petersenMooreGraph.left
  exact (hSRG.right.degree_mul_eq_and_compl (by decide) (by decide)).right.right.right.right

example :
    (SimpleGraph.cycleGraph 5).adjMatrix ℤ * (SimpleGraph.cycleGraph 5).adjMatrix ℤ =
      ((2 : ℤ) - (1 : ℤ)) • (1 : Matrix (Fin 5) (Fin 5) ℤ) +
        ((0 : ℤ) - (1 : ℤ)) • (SimpleGraph.cycleGraph 5).adjMatrix ℤ +
        (1 : ℤ) • Matrix.of fun _ _ : Fin 5 => (1 : ℤ) := by
  have hSRG := (isMooreGraphGirthFive_iff_isStronglyRegular (SimpleGraph.cycleGraph 5) 2).mp
    isMooreGraphGirthFive_cycleGraph_five
  exact hSRG.right.adjMatrix_sq_eq ℤ

example : 1 ≤ srgDiscriminant 7 0 1 ∧
    ((¬ IsSquare (srgDiscriminant 7 0 1) ∧
        srgTraceOrth 50 7 0 1 = 0 ∧ 50 = 4 * 1 + 1 ∧ 7 = 2 * 1 ∧ 0 + 1 = 1) ∨
      ∃ d mp mm : ℕ, 1 ≤ d ∧ 1 ≤ mp ∧ 1 ≤ mm ∧
        (d : ℤ) ^ 2 = srgDiscriminant 7 0 1 ∧
        mp + mm = 50 - 1 ∧
        (d : ℤ) * ((mp : ℤ) - (mm : ℤ)) = srgTraceOrth 50 7 0 1) :=
  isMooreGraphGirthFive_hoffmanSingletonGraph.right.left.rationality_and_multiplicity_integrality
    (by decide) (by decide) (by decide)

example :
    let r : ℤ := ((0 : ℤ) - (1 : ℤ) + (5 : ℤ)) / 2
    let s : ℤ := ((0 : ℤ) - (1 : ℤ) - (5 : ℤ)) / 2
    2 * r = (0 : ℤ) - (1 : ℤ) + (5 : ℤ) ∧
      2 * s = (0 : ℤ) - (1 : ℤ) - (5 : ℤ) ∧
      (r + 1) * ((7 : ℤ) + r + 2 * r * s) ≤ ((7 : ℤ) + r) * (s + 1) ^ 2 ∧
      (s + 1) * ((7 : ℤ) + s + 2 * r * s) ≤ ((7 : ℤ) + s) * (r + 1) ^ 2 :=
  isMooreGraphGirthFive_hoffmanSingletonGraph.right.left.scott_krein_bounds
    (by decide) (by decide) (by decide) (d := 5) (by decide) (by decide)

example : ∃ a b : ℕ, a ^ 2 + b ^ 2 = 13 := by
  have hP13 := isStronglyRegular_paleySRGGraph (ZMod 13) card_zmod13_mod4 five_le_card_zmod13
  rw [ZMod.card 13] at hP13
  exact hP13.conference_exists_sq_add_sq (mu := 3) (by decide)

example :
    IsStronglyRegular (paleySRGGraph (ZMod 5) card_zmod5_mod4) 5 2 0 1 ∧
    IsStronglyRegular (paleySRGGraph (ZMod 13) card_zmod13_mod4) 13 6 2 3 ∧
    ¬ IsStronglyRegular petersenMooreGraph 22 7 0 3 ∧
    ¬ IsStronglyRegular petersenMooreGraph 9 4 0 3 ∧
    ¬ IsStronglyRegular petersenMooreGraph 28 9 0 4 ∧
    ¬ IsStronglyRegular petersenMooreGraph 28 18 12 10 ∧
    ¬ IsStronglyRegular petersenMooreGraph 21 10 4 5 ∧
    ¬ IsStronglyRegular petersenMooreGraph 33 16 7 8 := by
  have hP5 := isStronglyRegular_paleySRGGraph (ZMod 5) card_zmod5_mod4 five_le_card_zmod5
  have hP13 := isStronglyRegular_paleySRGGraph (ZMod 13) card_zmod13_mod4 five_le_card_zmod13
  rw [ZMod.card 5] at hP5
  rw [ZMod.card 13] at hP13
  have hobs := not_exists_isStronglyRegular_obstruction_witnesses
    PetersenMooreVertex petersenMooreGraph
  exact ⟨hP5, hP13, hobs.left, hobs.right.left, hobs.right.right.left,
    hobs.right.right.right.left, hobs.right.right.right.right.left,
    hobs.right.right.right.right.right⟩

/-! ### 3. Moore graph classification, local characterization, and `C_5`, Petersen, `HoSi` -/

example :
    (SimpleGraph.cycleGraph 5).CliqueFree 3 ∧
    (∀ u : Fin 5, ∃ w : Fin 5, w ≠ u ∧ ¬ (SimpleGraph.cycleGraph 5).Adj u w) ∧
    (∀ u w : Fin 5, u ≠ w → ¬ (SimpleGraph.cycleGraph 5).Adj u w →
      commonNeighborCard (SimpleGraph.cycleGraph 5) u w = 1) ∧
    petersenMooreGraph.edgeFinset.card = 15 ∧
    hoffmanSingletonGraph.edgeFinset.card = 175 ∧
    (7 = 2 ∨ 7 = 3 ∨ 7 = 7 ∨ 7 = 57) :=
  let hloc := (exists_isMooreGraphGirthFive_iff_local (SimpleGraph.cycleGraph 5)).mp
    ⟨2, isMooreGraphGirthFive_cycleGraph_five⟩
  ⟨hloc.left, hloc.right.left, hloc.right.right,
    isMooreGraphGirthFive_petersenMooreGraph.right,
    isMooreGraphGirthFive_hoffmanSingletonGraph.right.right.left,
    (hoffman_singleton_classification isMooreGraphGirthFive_hoffmanSingletonGraph.left).left⟩

/-! ### 4. Friendship Theorem and windmill witnesses -/

example :
    IsFriendshipGraph (windmillGraph 0) ∧
    IsWindmillGraph (windmillGraph 4) ∧
    Odd (Fintype.card (Fin 9)) :=
  ⟨isFriendshipGraph_windmillGraph 0,
    (erdos_renyi_sos_friendship_iff (windmillGraph 4)).mp (isFriendshipGraph_windmillGraph 4),
    (isFriendshipGraph_windmillGraph 4).odd_card⟩

/-! ### 5. Axiom-footprint guards on all 20 public theorems -/

/--
info: 'Cslib.Combinatorics.MooreAndFriendship.mooreBound_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mooreBound_two

/--
info: 'Cslib.Combinatorics.MooreAndFriendship.card_le_mooreBound_of_forall_edist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_le_mooreBound_of_forall_edist_le

/--
info: 'Cslib.Combinatorics.MooreAndFriendship.card_le_sq_add_one_of_forall_edist_le_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_le_sq_add_one_of_forall_edist_le_two

/--
info: 'Cslib.Combinatorics.MooreAndFriendship.card_cycleGraph_odd_eq_mooreBound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_cycleGraph_odd_eq_mooreBound

/--
info: 'Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular.degree_mul_eq_and_compl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsStronglyRegular.degree_mul_eq_and_compl

/--
info: 'Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular.adjMatrix_sq_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsStronglyRegular.adjMatrix_sq_eq

/--
info:
'Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular.rationality_and_multiplicity_integrality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsStronglyRegular.rationality_and_multiplicity_integrality

/--
info: 'Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular.scott_krein_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsStronglyRegular.scott_krein_bounds

/--
info: 'Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular.conference_exists_sq_add_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsStronglyRegular.conference_exists_sq_add_sq

/--
info: 'Cslib.Combinatorics.MooreAndFriendship.not_exists_isStronglyRegular_obstruction_witnesses'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_exists_isStronglyRegular_obstruction_witnesses

/--
info: 'Cslib.Combinatorics.MooreAndFriendship.isStronglyRegular_paleySRGGraph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isStronglyRegular_paleySRGGraph

/--
info: 'Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_iff_isStronglyRegular'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMooreGraphGirthFive_iff_isStronglyRegular

/--
info: 'Cslib.Combinatorics.MooreAndFriendship.exists_isMooreGraphGirthFive_iff_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_isMooreGraphGirthFive_iff_local

/--
info: 'Cslib.Combinatorics.MooreAndFriendship.hoffman_singleton_classification'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hoffman_singleton_classification

/--
info: 'Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_cycleGraph_five'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMooreGraphGirthFive_cycleGraph_five

/--
info: 'Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_petersenMooreGraph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMooreGraphGirthFive_petersenMooreGraph

/--
info: 'Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_hoffmanSingletonGraph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMooreGraphGirthFive_hoffmanSingletonGraph

/--
info: 'Cslib.Combinatorics.MooreAndFriendship.erdos_renyi_sos_friendship_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms erdos_renyi_sos_friendship_iff

/--
info: 'Cslib.Combinatorics.MooreAndFriendship.IsFriendshipGraph.odd_card'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsFriendshipGraph.odd_card

/--
info: 'Cslib.Combinatorics.MooreAndFriendship.isFriendshipGraph_windmillGraph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isFriendshipGraph_windmillGraph

end CslibFrontierTests.Foundations.Combinatorics.HoffmanSingletonMooreAndFriendship
