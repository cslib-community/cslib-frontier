/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.SL2FpFaithfulDim
import CslibFrontier.Foundations.GroupTheory.SL2FpWeilRep

/-!
# Concrete `#guard_msgs` Checks for `SL2FpFaithfulDim`

Plain-`import` client driver verifying:
1. `p = 7` (`7 % 4 = 3`): `D_faith(SL₂(𝔽₇)) = 4`.
2. `p = 3` (`3 % 4 = 3`): `D_faith(SL₂(𝔽₃)) = 2`.
3. `p = 11` (`11 % 4 = 3`): `D_faith(SL₂(𝔽₁₁)) = 6`.
4. `p = 5` (`5 % 4 = 1 ≠ 3`): excluded by `p % 4 = 3`, and explicitly certified
   `D_faith(SL₂(𝔽₅)) = 2 ≠ 3`, alongside `p = 13 → 6`.
5. Concrete client instantiations of the `p = 5` odd Weil witness (`dim = 2`) and `p = 7`
   lower bound, plus exhaustive `#print axioms` checks across all public theorems.
-/

namespace CslibFrontierTests.Foundations.GroupTheory.SL2FpFaithfulDim

open Cslib.GroupTheory

/-- info: Cslib.GroupTheory.sl2MinFaithfulIrrepDim_seven : sl2MinFaithfulIrrepDim 7 = 4 -/
#guard_msgs in
#check sl2MinFaithfulIrrepDim_seven

/-- info: Cslib.GroupTheory.sl2MinFaithfulIrrepDim_five : sl2MinFaithfulIrrepDim 5 = 2 -/
#guard_msgs in
#check sl2MinFaithfulIrrepDim_five

/-- info: 4 -/
#guard_msgs in
#eval (7 + 1) / 2

/-- Concrete non-vacuity check at `p = 3`: `D_faith(SL₂(𝔽₃)) = 2`. -/
public theorem test_p3_dfaith_two : sl2MinFaithfulIrrepDim 3 = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact sl2MinFaithfulIrrepDim_eq_half_add_one 3 (by decide)

/-- Concrete non-vacuity check at `p = 11`: `D_faith(SL₂(𝔽₁₁)) = 6`. -/
public theorem test_p11_dfaith_six : sl2MinFaithfulIrrepDim 11 = 6 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact sl2MinFaithfulIrrepDim_eq_half_add_one 11 (by decide)

/-- Concrete non-vacuity check at `p = 13`: `D_faith(SL₂(𝔽₁₃)) = 6`. -/
public theorem test_p13_dfaith_six : sl2MinFaithfulIrrepDim 13 = 6 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact sl2MinFaithfulIrrepDim_eq_half_sub_one 13 (by decide)

/-- Matched failing control: `p = 5` is excluded by `p % 4 = 3` (since `5 % 4 = 1`). -/
public theorem test_p5_excluded_by_mod4 : 5 % 4 ≠ 3 := by decide

/-- Exact `p = 5` dichotomy witness: `D_faith(SL₂(𝔽₅)) ≠ 3` (it equals `2`). -/
public theorem test_p5_dfaith_ne_three : sl2MinFaithfulIrrepDim 5 ≠ 3 := by
  rw [sl2MinFaithfulIrrepDim_five]; decide

/-- Concrete witness check: `SL₂(𝔽₅)` admits a faithful `2`-dimensional representation with
`ρ (-1) = -id`. -/
public theorem test_p5_weilOdd_witness :
    ∃ ρ : Representation ℂ (SL2ZMod 5) (Fin 2 → ℂ),
      Function.Injective ρ ∧ ∀ v, ρ (-1) v = -v := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact exists_weilOdd_faithful_rep 5 (by decide)

/-- Concrete witness check: every finite-dimensional representation of `SL₂(𝔽₇)` with `ρ (-1) ≠ 1`
has dimension at least `4`. -/
public theorem test_p7_neg_one_lower_bound {V : Type} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : Representation ℂ (SL2ZMod 7) V) (hneg : ρ (-1) ≠ 1) :
    4 ≤ Module.finrank ℂ V := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact finrank_ge_half_add_one_of_neg_one_ne (p := 7) (by decide) ρ hneg

/--
error: Tactic `decide` proved that the proposition
  5 % 4 = 3
is false
-/
#guard_msgs in
example : sl2MinFaithfulIrrepDim 5 = 3 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact sl2MinFaithfulIrrepDim_eq_half_add_one 5 (by decide)

/--
info: 'Cslib.GroupTheory.finrank_ge_half_add_one_of_neg_one_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finrank_ge_half_add_one_of_neg_one_ne

/--
info: 'Cslib.GroupTheory.sl2MinFaithfulIrrepDim_eq_half_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sl2MinFaithfulIrrepDim_eq_half_add_one

/--
info: 'Cslib.GroupTheory.sl2MinFaithfulIrrepDim_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sl2MinFaithfulIrrepDim_seven

/--
info: 'Cslib.GroupTheory.sl2MinFaithfulIrrepDim_eq_half_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sl2MinFaithfulIrrepDim_eq_half_sub_one

/--
info: 'Cslib.GroupTheory.sl2MinFaithfulIrrepDim_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sl2MinFaithfulIrrepDim_five

/--
info: 'Cslib.GroupTheory.exists_quadPrincipal_eigenspace_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_quadPrincipal_eigenspace_split

/--
info: 'Cslib.GroupTheory.exists_weilOdd_faithful_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_weilOdd_faithful_rep

/--
info: 'Cslib.GroupTheory.sl2_exists_commutator_eq_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sl2_exists_commutator_eq_neg_one

/--
info: 'Cslib.GroupTheory.sl2_neg_one_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sl2_neg_one_ne_one

/--
info: 'Cslib.GroupTheory.transportRep_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms transportRep_injective

/--
info: 'Cslib.GroupTheory.quadCharComplex_isQuadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms quadCharComplex_isQuadratic

/--
info: 'Cslib.GroupTheory.quadCharComplex_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms quadCharComplex_sq

/--
info: 'Cslib.GroupTheory.quadCharComplex_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms quadCharComplex_ne_one

end CslibFrontierTests.Foundations.GroupTheory.SL2FpFaithfulDim
