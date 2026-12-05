/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests of candidate modules)

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.LinearAccessConcrete
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-!
# Concrete Privacy and Reconstruction Tests for Linear and Access-Structure Secret Sharing

Finite-field witnesses exercising
`CslibFrontier/Crypto/Protocols/SecretSharing/LinearAccessConcrete.lean` with zero `False` or
refutable premises:

1. **Blakley `(2, 3)` over `ZMod 7`:** `0`-error privacy on `{0}` and exact `1`-advantage /
   `¬ IndistinguishableWithin` refutation at `ε = 1 / 2` on `{0, 2}` via
   `blakleyReconstructDistinguisher`.
2. **Massey `[4, 2]` MDS code over `ZMod 5`:** dual-code `0`-error privacy on `{1}` and exact
   `1`-advantage / refutation at `ε = 1 / 2` on `{0, 2}` with explicit weights `w = (4, 2)`.
3. **Benaloh–Leichter `(P0 ∧ P1) ∨ (P2 ∧ P3)` over `ZMod 7`:** `0`-error privacy on `{0, 2}` and
   exact `1`-advantage / refutation at `ε = 1 / 2` on `{2, 3}`.
4. **Conjunctive & Disjunctive Shamir compartments (`(t₀ = 1, n₀ = 3)`, `(t₁ = 2, n₁ = 4)` over
   `ZMod 7`):** `0`-error privacy on unauthorized slices and exact `1`-advantage / refutations on
   authorized slices.
-/

public section

open scoped Matrix NNReal

namespace CslibFrontierTests.Crypto.ConcreteLinearAccessSS

open Cslib Cslib.Crypto Cslib.Circuits.Boolean
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Blakley `(2, 3)` over `ZMod 7` -/

/-- Normals `(1, 1), (1, 2), (1, 3)` for `(2, 3)` Blakley secret sharing over `ZMod 7`. -/
@[expose] def normal23 : Fin 3 → Fin 2 → ZMod 7
  | 0 => ![1, 1]
  | 1 => ![1, 2]
  | 2 => ![1, 3]

/-- `(2, 3)` `BlakleyParams` witness over `ZMod 7`. -/
@[expose] noncomputable def params23 : BlakleyParams (ZMod 7) 1 3 where
  normal := normal23
  det_isUnit S hS := by
    refine IsUnit.mk0 _ ?_
    have hpair : ∀ a b : Fin 3, a < b → (Matrix.of ![normal23 a, normal23 b]).det ≠ 0 := by
      decide
    have hmat :
        blakleySubmatrix normal23 S hS =
          Matrix.of ![normal23 (S.orderIsoOfFin hS 0).val,
            normal23 (S.orderIsoOfFin hS 1).val] := by
      ext i j
      fin_cases i <;> rfl
    rw [hmat]
    exact hpair _ _ ((S.orderIsoOfFin hS).strictMono (by decide))
  tail_linearIndependent :=
    blakleyTailLinearIndependent_of_card_eq (by omega) fun T hT => by
      refine IsUnit.mk0 _ ?_
      have hsingle : ∀ a : Fin 3, (Matrix.of ![Fin.tail (normal23 a)]).det ≠ 0 := by decide
      have hmat :
          blakleyTailSubmatrix normal23 T hT =
            Matrix.of ![Fin.tail (normal23 (T.orderIsoOfFin hT 0).val)] := by
        ext i j
        fin_cases i
        rfl
      rw [hmat]
      exact hsingle _

theorem blakley_singleton_privacy
    (Within : ℕ → ℕ → (∀ _ : ℕ, (↥({0} : Finset (Fin 3)) → ZMod 7) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (blakleyViewGame (fun _ => params23) (fun _ => {0}) (fun _ => 0))
      (blakleyViewGame (fun _ => params23) (fun _ => {0}) (fun _ => 5))
      Within (fun _ _ => 0) :=
  blakleyView_indistinguishableWithin (fun _ => params23) (fun _ => {0}) (fun _ => by decide)
    (fun _ => 0) (fun _ => 5) Within

theorem blakley_pair_advantage_and_refutation :
    Game.advantage
      (blakleyViewGame (fun _ => params23) (fun _ => {0, 2}) (fun _ => 0)
        (blakleyReconstructDistinguisher (fun _ => params23) (fun _ => {0, 2})
          (fun _ => by decide) (fun _ => 0)) 0)
      (blakleyViewGame (fun _ => params23) (fun _ => {0, 2}) (fun _ => 5)
        (blakleyReconstructDistinguisher (fun _ => params23) (fun _ => {0, 2})
          (fun _ => by decide) (fun _ => 0)) 0) = 1 ∧
    ¬ Game.IndistinguishableWithin
        (blakleyViewGame (fun _ => params23) (fun _ => {0, 2}) (fun _ => 0))
        (blakleyViewGame (fun _ => params23) (fun _ => {0, 2}) (fun _ => 5))
        (fun (_ _ : ℕ) D => D = blakleyReconstructDistinguisher (fun _ => params23)
          (fun _ => {0, 2}) (fun _ => by decide) (fun _ => 0))
        (fun _ _ => 1 / 2) := by
  refine ⟨advantage_blakleyViewGame_reconstruct (fun _ => params23) (fun _ => {0, 2})
      (fun _ => by decide) (fun _ => 0) (fun _ => 5) 0 (by decide),
    not_blakleyView_indistinguishableWithin (fun _ => params23) (fun _ => {0, 2})
      (fun _ => by decide) (fun _ => 0) (fun _ => 5)
      (fun (_ _ : ℕ) D => D = blakleyReconstructDistinguisher (fun _ => params23)
        (fun _ => {0, 2}) (fun _ => by decide) (fun _ => 0))
      (fun _ _ => 1 / 2) (κ₀ := 0) (r₀ := 0) rfl (by decide) (by norm_num)⟩

/-! ### 2. Massey `[4, 2]` MDS code over `ZMod 5` -/

/-- Generator matrix `![![1, 1, 1, 1], ![0, 1, 2, 3]]` over `ZMod 5`. -/
@[expose] def mds42 : Matrix (Fin 2) (Fin 4) (ZMod 5) :=
  !![1, 1, 1, 1; 0, 1, 2, 3]

theorem mds42_target_ne_zero : masseyTargetCol mds42 ≠ 0 := by
  intro h
  have h0 : masseyTargetCol mds42 0 = (0 : Fin 2 → ZMod 5) 0 := congrFun h 0
  revert h0
  decide

/-- Reconstruction weights `(0 ↦ 4, 2 ↦ 2)` mod `5` for coalition `{0, 2}` under `mds42`. -/
@[expose] def mds42Weights02 : ↥({0, 2} : Finset (Fin 3)) → ZMod 5
  | ⟨0, _⟩ => 4
  | ⟨2, _⟩ => 2

private theorem mds42_weights02_sum :
    ∑ i : ↥({0, 2} : Finset (Fin 3)),
      mds42Weights02 i • masseyPartyCol mds42 i.val = masseyTargetCol mds42 := by
  ext r
  fin_cases r <;> decide

theorem massey_singleton_privacy
    (Within : ℕ → ℕ →
      (∀ _ : ℕ, ((i : ↥({1} : Finset (Fin 3))) →
        LinearShare (masseyMSP mds42 mds42_target_ne_zero) i.val) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (masseyViewGame (fun _ => mds42) (fun _ => mds42_target_ne_zero) (fun _ => {1})
        (fun _ => 1))
      (masseyViewGame (fun _ => mds42) (fun _ => mds42_target_ne_zero) (fun _ => {1})
        (fun _ => 3))
      Within (fun _ _ => 0) :=
  masseyView_indistinguishableWithin_of_no_dualCodeword
    (fun _ => mds42) (fun _ => mds42_target_ne_zero) (fun _ => {1})
    (fun _ c hc hsub => by
      have h0 : c 0 = 1 := hc.2
      have hmul : (mds42 *ᵥ c) 0 = 0 := congrFun hc.1 0
      have hmul1 : (mds42 *ᵥ c) 1 = 0 := congrFun hc.1 1
      have hc1 : c 1 = 0 := by
        by_contra hne
        have hmem : (0 : Fin 3) ∈ masseyDualSupport c := mem_masseyDualSupport.mpr hne
        exact absurd (hsub hmem) (by decide)
      have hc3 : c 3 = 0 := by
        by_contra hne
        have hmem : (2 : Fin 3) ∈ masseyDualSupport c := mem_masseyDualSupport.mpr hne
        exact absurd (hsub hmem) (by decide)
      simp only [Matrix.mulVec, dotProduct, mds42, Fin.sum_univ_four, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
        at hmul hmul1
      rw [h0, hc1, hc3] at hmul hmul1
      have h21 : c 2 = -1 := eq_neg_of_add_eq_zero_right (by simpa using hmul)
      have h22 : (2 : ZMod 5) * c 2 = 0 := by simpa using hmul1
      rw [h21] at h22
      revert h22; decide)
    (fun _ => 1) (fun _ => 3) Within

theorem massey_pair_advantage_and_refutation :
    Game.advantage
      (masseyViewGame (fun _ => mds42) (fun _ => mds42_target_ne_zero) (fun _ => {0, 2})
        (fun _ => 1)
        (masseyReconstructDistinguisher (fun _ => mds42) (fun _ => mds42_target_ne_zero)
          (fun _ => {0, 2}) (fun _ => mds42Weights02) (fun _ => 1)) 0)
      (masseyViewGame (fun _ => mds42) (fun _ => mds42_target_ne_zero) (fun _ => {0, 2})
        (fun _ => 3)
        (masseyReconstructDistinguisher (fun _ => mds42) (fun _ => mds42_target_ne_zero)
          (fun _ => {0, 2}) (fun _ => mds42Weights02) (fun _ => 1)) 0) = 1 ∧
    ¬ Game.IndistinguishableWithin
        (masseyViewGame (fun _ => mds42) (fun _ => mds42_target_ne_zero) (fun _ => {0, 2})
          (fun _ => 1))
        (masseyViewGame (fun _ => mds42) (fun _ => mds42_target_ne_zero) (fun _ => {0, 2})
          (fun _ => 3))
        (fun (_ _ : ℕ) D => D = masseyReconstructDistinguisher (fun _ => mds42)
          (fun _ => mds42_target_ne_zero) (fun _ => {0, 2}) (fun _ => mds42Weights02)
          (fun _ => 1))
        (fun _ _ => 1 / 2) :=
  ⟨advantage_masseyViewGame_reconstruct (fun _ => mds42) (fun _ => mds42_target_ne_zero)
      (fun _ => {0, 2}) (fun _ => mds42Weights02) (fun _ => mds42_weights02_sum)
      (fun _ => 1) (fun _ => 3) 0 (by decide),
    not_masseyView_indistinguishableWithin (fun _ => mds42) (fun _ => mds42_target_ne_zero)
      (fun _ => {0, 2}) (fun _ => mds42Weights02) (fun _ => mds42_weights02_sum)
      (fun _ => 1) (fun _ => 3)
      (fun (_ _ : ℕ) D => D = masseyReconstructDistinguisher (fun _ => mds42)
        (fun _ => mds42_target_ne_zero) (fun _ => {0, 2}) (fun _ => mds42Weights02)
        (fun _ => 1))
      (fun _ _ => 1 / 2) (κ₀ := 0) (r₀ := 0) rfl (by decide) (by norm_num)⟩

/-! ### 3. Benaloh–Leichter formula `(P0 ∧ P1) ∨ (P2 ∧ P3)` over `ZMod 7` -/

/-- Four-party monotone formula `(P0 ∧ P1) ∨ (P2 ∧ P3)`. -/
@[expose] def twoPairFormula : PosFormula 4 :=
  ((PosFormula.var 0).and (.var 1)).or ((PosFormula.var 2).and (.var 3))

theorem benaloh_leichter_privacy_and_refutation
    (Within : ℕ → ℕ → (∀ _ : ℕ, ((p : ↥({0, 2} : Finset (Fin 4))) →
      BenalohLeichter.Share (ZMod 7) p.val twoPairFormula) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
        (benalohLeichterViewGame (G := fun _ => ZMod 7) (fun _ => twoPairFormula)
          (fun _ => {0, 2}) (fun _ => 0))
        (benalohLeichterViewGame (G := fun _ => ZMod 7) (fun _ => twoPairFormula)
          (fun _ => {0, 2}) (fun _ => 6))
        Within (fun _ _ => 0) ∧
    Game.advantage
      (benalohLeichterViewGame (G := fun _ => ZMod 7) (fun _ => twoPairFormula)
        (fun _ => {2, 3}) (fun _ => 0)
        (benalohLeichterReconstructDistinguisher (G := fun _ => ZMod 7) (fun _ => twoPairFormula)
          (fun _ => {2, 3}) (fun _ => 0)) 0)
      (benalohLeichterViewGame (G := fun _ => ZMod 7) (fun _ => twoPairFormula)
        (fun _ => {2, 3}) (fun _ => 6)
        (benalohLeichterReconstructDistinguisher (G := fun _ => ZMod 7) (fun _ => twoPairFormula)
          (fun _ => {2, 3}) (fun _ => 0)) 0) = 1 ∧
    ¬ Game.IndistinguishableWithin
        (benalohLeichterViewGame (G := fun _ => ZMod 7) (fun _ => twoPairFormula)
          (fun _ => {2, 3}) (fun _ => 0))
        (benalohLeichterViewGame (G := fun _ => ZMod 7) (fun _ => twoPairFormula)
          (fun _ => {2, 3}) (fun _ => 6))
        (fun (_ _ : ℕ) D => D = benalohLeichterReconstructDistinguisher (G := fun _ => ZMod 7)
          (fun _ => twoPairFormula) (fun _ => {2, 3}) (fun _ => 0))
        (fun _ _ => 1 / 2) :=
  ⟨benalohLeichterView_indistinguishableWithin (fun _ => twoPairFormula) (fun _ => {0, 2})
      (fun _ => by decide) (fun _ => 0) (fun _ => 6) Within,
    advantage_benalohLeichterViewGame_reconstruct (fun _ => twoPairFormula) (fun _ => {2, 3})
      (fun _ => by decide) (fun _ => 0) (fun _ => 6) 0 (by decide),
    not_benalohLeichterView_indistinguishableWithin (fun _ => twoPairFormula) (fun _ => {2, 3})
      (fun _ => by decide) (fun _ => 0) (fun _ => 6)
      (fun (_ _ : ℕ) D => D = benalohLeichterReconstructDistinguisher (G := fun _ => ZMod 7)
        (fun _ => twoPairFormula) (fun _ => {2, 3}) (fun _ => 0))
      (fun _ _ => 1 / 2) (κ₀ := 0) (r₀ := 0) rfl (by decide) (by norm_num)⟩

/-! ### 4. Conjunctive and Disjunctive Compartments over `ZMod 7` -/

/-- Compartment sizes `(n₀ = 3, n₁ = 4)`. -/
abbrev asymSizes : Fin 2 → ℕ
  | 0 => 3
  | 1 => 4

/-- Shamir parameters `(t₀ = 1, n₀ = 3)` and `(t₁ = 2, n₁ = 4)` over `ZMod 7`. -/
@[expose] def compParams7 : ∀ j : Fin 2, Shamir.Params (ZMod 7) (Fin (asymSizes j))
  | 0 =>
    { threshold := 1
      threshold_lt_card := by decide
      point i := (i.val + 1 : ZMod 7)
      point_injective := by decide
      point_nonzero := by decide }
  | 1 =>
    { threshold := 2
      threshold_lt_card := by decide
      point i := (i.val + 1 : ZMod 7)
      point_injective := by decide
      point_nonzero := by decide }

/-- Unauthorized coalition missing threshold in compartment `1` under `compParams7`. -/
@[expose] def conjUnauthCoalition : Finset (Compartment.Member asymSizes) :=
  {⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 1⟩}

/-- Conjunctive-authorized coalition meeting both thresholds under `compParams7`. -/
@[expose] def conjAuthCoalition : Finset (Compartment.Member asymSizes) :=
  {⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩}

/-- Coalition unauthorized in every compartment under `compParams7`. -/
@[expose] def disjUnauthCoalition : Finset (Compartment.Member asymSizes) :=
  {⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩}

/-- Disjunctive-authorized coalition meeting compartment `0` threshold under `compParams7`. -/
@[expose] def disjAuthCoalition : Finset (Compartment.Member asymSizes) :=
  {⟨0, 0⟩, ⟨0, 2⟩}

theorem conj_compartment_privacy_and_refutation
    (Within : ℕ → ℕ → (∀ _ : ℕ, (↥conjUnauthCoalition → ZMod 7) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
        (conjCompartmentViewGame (fun _ => compParams7) (fun _ => conjUnauthCoalition)
          (fun _ => 2))
        (conjCompartmentViewGame (fun _ => compParams7) (fun _ => conjUnauthCoalition)
          (fun _ => 4))
        Within (fun _ _ => 0) ∧
    Game.advantage
      (conjCompartmentViewGame (fun _ => compParams7) (fun _ => conjAuthCoalition) (fun _ => 2)
        (conjCompartmentReconstructDistinguisher (fun _ => compParams7) (fun _ => conjAuthCoalition)
          (fun _ => 2)) 0)
      (conjCompartmentViewGame (fun _ => compParams7) (fun _ => conjAuthCoalition) (fun _ => 4)
        (conjCompartmentReconstructDistinguisher (fun _ => compParams7) (fun _ => conjAuthCoalition)
          (fun _ => 2)) 0) = 1 ∧
    ¬ Game.IndistinguishableWithin
        (conjCompartmentViewGame (fun _ => compParams7) (fun _ => conjAuthCoalition) (fun _ => 2))
        (conjCompartmentViewGame (fun _ => compParams7) (fun _ => conjAuthCoalition) (fun _ => 4))
        (fun (_ _ : ℕ) D => D = conjCompartmentReconstructDistinguisher (fun _ => compParams7)
          (fun _ => conjAuthCoalition) (fun _ => 2))
        (fun _ _ => 1 / 2) :=
  ⟨conjCompartmentView_indistinguishableWithin (fun _ => compParams7) (fun _ => conjUnauthCoalition)
      (fun _ => ⟨1, by decide⟩) (fun _ => 2) (fun _ => 4) Within,
    advantage_conjCompartmentViewGame_reconstruct (fun _ => compParams7)
      (fun _ => conjAuthCoalition)
      (fun _ j => by fin_cases j <;> decide) (fun _ => 2) (fun _ => 4) 0 (by decide),
    not_conjCompartmentView_indistinguishableWithin (fun _ => compParams7)
      (fun _ => conjAuthCoalition) (fun _ j => by fin_cases j <;> decide) (fun _ => 2)
      (fun _ => 4)
      (fun (_ _ : ℕ) D => D = conjCompartmentReconstructDistinguisher (fun _ => compParams7)
        (fun _ => conjAuthCoalition) (fun _ => 2))
      (fun _ _ => 1 / 2) (κ₀ := 0) (r₀ := 0) rfl (by decide) (by norm_num)⟩

theorem disj_compartment_privacy_and_refutation
    (Within : ℕ → ℕ → (∀ _ : ℕ, (↥disjUnauthCoalition → ZMod 7) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
        (disjCompartmentViewGame (fun _ => compParams7) (fun _ => disjUnauthCoalition)
          (fun _ => 1))
        (disjCompartmentViewGame (fun _ => compParams7) (fun _ => disjUnauthCoalition)
          (fun _ => 6))
        Within (fun _ _ => 0) ∧
    Game.advantage
      (disjCompartmentViewGame (fun _ => compParams7) (fun _ => disjAuthCoalition) (fun _ => 1)
        (disjCompartmentReconstructDistinguisher (fun _ => compParams7) (fun _ => disjAuthCoalition)
          (fun _ => 1)) 0)
      (disjCompartmentViewGame (fun _ => compParams7) (fun _ => disjAuthCoalition) (fun _ => 6)
        (disjCompartmentReconstructDistinguisher (fun _ => compParams7) (fun _ => disjAuthCoalition)
          (fun _ => 1)) 0) = 1 ∧
    ¬ Game.IndistinguishableWithin
        (disjCompartmentViewGame (fun _ => compParams7) (fun _ => disjAuthCoalition) (fun _ => 1))
        (disjCompartmentViewGame (fun _ => compParams7) (fun _ => disjAuthCoalition) (fun _ => 6))
        (fun (_ _ : ℕ) D => D = disjCompartmentReconstructDistinguisher (fun _ => compParams7)
          (fun _ => disjAuthCoalition) (fun _ => 1))
        (fun _ _ => 1 / 2) :=
  ⟨disjCompartmentView_indistinguishableWithin (fun _ => compParams7) (fun _ => disjUnauthCoalition)
      (fun _ j => by fin_cases j <;> decide) (fun _ => 1) (fun _ => 6) Within,
    advantage_disjCompartmentViewGame_reconstruct (fun _ => compParams7)
      (fun _ => disjAuthCoalition)
      (fun _ => ⟨0, by decide⟩) (fun _ => 1) (fun _ => 6) 0 (by decide),
    not_disjCompartmentView_indistinguishableWithin (fun _ => compParams7)
      (fun _ => disjAuthCoalition) (fun _ => ⟨0, by decide⟩) (fun _ => 1) (fun _ => 6)
      (fun (_ _ : ℕ) D => D = disjCompartmentReconstructDistinguisher (fun _ => compParams7)
        (fun _ => disjAuthCoalition) (fun _ => 1))
      (fun _ _ => 1 / 2) (κ₀ := 0) (r₀ := 0) rfl (by decide) (by norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteLinearAccessSS
