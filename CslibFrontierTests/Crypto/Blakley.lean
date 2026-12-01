/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.Blakley
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-!
# Blakley Geometric Hyperplane Secret Sharing: Concrete Witnesses

Concrete checked instances and negative witnesses for
`CslibFrontier.Crypto.Protocols.SecretSharing.Blakley`:

* `(2, 3)` Blakley scheme (`t = 1, n = 3`) over `ZMod 7` with normals
  `(1, 1), (1, 2), (1, 3)`:
  - All `2 × 2` submatrices are invertible (`IsUnit det`) and all `1`-element tails are nonzero.
  - Exact point & secret reconstruction on `{0, 2}` and `{0, 1, 2}`, additive/scalar
    homomorphisms, exact uniform view distribution on `{1}`, vanishing mutual information, and
    `blakleyMSP_accessStructure`.
* `(3, 4)` Blakley scheme (`t = 2, n = 4`) over `ZMod 11` with Vandermonde normals
  `(1, x, x^2)` for `x ∈ {1, 2, 3, 4}`:
  - All `3 × 3` submatrices and `2 × 2` tail submatrices are invertible (`det ≠ 0`).
  - Exact reconstruction on `{0, 2, 3}`, hyperplane intersection uniqueness, and uniform view
    distribution on `{1, 3}`.
* Negative witnesses:
  - Dependent normals `(1, 1)` and `(2, 2)` over `ZMod 7` make two points with different secrets
    (`1 ≠ 0`) yield identical shares for all parties.
  - A normal equal to `e₀ = (1, 0)` over `ZMod 7` leaks the secret deterministically from a
    single share (`viewDistOf ... {0} 0 ≠ viewDistOf ... {0} 1`).
-/

public section

namespace CslibFrontierTests.Crypto.Blakley

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ### `(2, 3)` Blakley scheme over `ZMod 7` -/

/-- Normal vectors for a `(2, 3)` Blakley scheme over `ZMod 7`: `(1, 1), (1, 2), (1, 3)`. -/
@[expose] def normal23 : Fin 3 → Fin 2 → ZMod 7
  | 0 => ![1, 1]
  | 1 => ![1, 2]
  | 2 => ![1, 3]

/-- Bundled `(2, 3)` Blakley parameters over `ZMod 7`. -/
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

theorem blakley23_reconstruct_02 (r : Fin 1 → ZMod 7) (s : ZMod 7) :
    blakleyReconstruct params23 {0, 2}
        (fun i => blakleyShare params23 r s i.val) = s :=
  blakleyReconstruct_share_eq params23 (by decide) r s

theorem blakley23_reconstruct_all (r : Fin 1 → ZMod 7) (s : ZMod 7) :
    blakleyReconstruct params23 {0, 1, 2}
        (fun i => blakleyShare params23 r s i.val) = s :=
  blakleyReconstruct_share_eq params23 (by decide) r s

theorem blakley23_add (r₁ r₂ : Fin 1 → ZMod 7) (s₁ s₂ : ZMod 7) (i : Fin 3) :
    blakleyShare params23 (r₁ + r₂) (s₁ + s₂) i =
      blakleyShare params23 r₁ s₁ i + blakleyShare params23 r₂ s₂ i :=
  blakleyShare_add params23 r₁ r₂ s₁ s₂ i

theorem blakley23_uniform_view (s : ZMod 7) :
    AccessStructure.viewDistOf (PMF.uniformOfFintype (Fin 1 → ZMod 7))
        (blakleyShare params23) {1} s =
      PMF.uniformOfFintype (↥({1} : Finset (Fin 3)) → ZMod 7) :=
  blakley_viewDist_eq_uniform params23 {1} (by decide) s

theorem blakley23_mutualInfo_zero (prior : PMF (ZMod 7)) :
    mutualInfo (jointSecretView (PMF.uniformOfFintype (Fin 1 → ZMod 7))
      (blakleyShare params23) {1} prior) = 0 :=
  blakleyUniform_mutualInfo_eq_zero params23 prior (by decide)

theorem blakley23_msp_accessStructure :
    (blakleyMSP params23).accessStructure = AccessStructure.threshold (Fin 3) 2 :=
  blakleyMSP_accessStructure params23

/-! ### `(3, 4)` Blakley scheme over `ZMod 11` -/

/-- Vandermonde normal vectors for a `(3, 4)` Blakley scheme over `ZMod 11`: `(1, x, x^2)` for
`x ∈ {1, 2, 3, 4}`. -/
@[expose] def normal34 : Fin 4 → Fin 3 → ZMod 11
  | 0 => ![1, 1, 1]
  | 1 => ![1, 2, 4]
  | 2 => ![1, 3, 9]
  | 3 => ![1, 4, 5]

/-- Bundled `(3, 4)` Blakley parameters over `ZMod 11`. -/
@[expose] noncomputable def params34 : BlakleyParams (ZMod 11) 2 4 where
  normal := normal34
  det_isUnit S hS := by
    refine IsUnit.mk0 _ ?_
    have htriple :
        ∀ a b c : Fin 4, a < b → b < c →
          (Matrix.of ![normal34 a, normal34 b, normal34 c]).det ≠ 0 := by
      decide
    have hmat :
        blakleySubmatrix normal34 S hS =
          Matrix.of ![normal34 (S.orderIsoOfFin hS 0).val,
            normal34 (S.orderIsoOfFin hS 1).val,
            normal34 (S.orderIsoOfFin hS 2).val] := by
      ext i j
      fin_cases i <;> rfl
    rw [hmat]
    exact htriple _ _ _ ((S.orderIsoOfFin hS).strictMono (by decide))
      ((S.orderIsoOfFin hS).strictMono (by decide))
  tail_linearIndependent :=
    blakleyTailLinearIndependent_of_card_eq (by omega) fun T hT => by
      refine IsUnit.mk0 _ ?_
      have hpair :
          ∀ a b : Fin 4, a < b →
            (Matrix.of ![Fin.tail (normal34 a), Fin.tail (normal34 b)]).det ≠ 0 := by
        decide
      have hmat :
          blakleyTailSubmatrix normal34 T hT =
            Matrix.of ![Fin.tail (normal34 (T.orderIsoOfFin hT 0).val),
              Fin.tail (normal34 (T.orderIsoOfFin hT 1).val)] := by
        ext i j
        fin_cases i <;> rfl
      rw [hmat]
      exact hpair _ _ ((T.orderIsoOfFin hT).strictMono (by decide))

theorem blakley34_reconstruct_023 (r : Fin 2 → ZMod 11) (s : ZMod 11) :
    blakleyReconstruct params34 {0, 2, 3}
        (fun i => blakleyShare params34 r s i.val) = s :=
  blakleyReconstruct_share_eq params34 (by decide) r s

theorem blakley34_point_unique (r : Fin 2 → ZMod 11) (s : ZMod 11) {p : Fin 3 → ZMod 11}
    (hp : ∀ i ∈ ({0, 2, 3} : Finset (Fin 4)),
      dotProduct (params34.normal i) p = blakleyShare params34 r s i) :
    p = blakleyMkPoint s r :=
  blakleyPoint_unique params34 (S := {0, 2, 3}) (by decide) r s hp

theorem blakley34_uniform_view (s : ZMod 11) :
    AccessStructure.viewDistOf (PMF.uniformOfFintype (Fin 2 → ZMod 11))
        (blakleyShare params34) {1, 3} s =
      PMF.uniformOfFintype (↥({1, 3} : Finset (Fin 4)) → ZMod 11) :=
  blakley_viewDist_eq_uniform params34 {1, 3} (by decide) s

/-! ### Negative witnesses -/

/-- Negative witness 1: linearly dependent normals `![1, 1]` and `![2, 2]` over `ZMod 7` allow two
points with distinct secrets (`1 ≠ 0`) to have identical hyperplane inner products. -/
theorem dependent_normals_ambiguous_secret :
    let depNormal : Fin 2 → Fin 2 → ZMod 7 := fun
      | 0 => ![1, 1]
      | 1 => ![2, 2]
    let p₀ := blakleyMkPoint (1 : ZMod 7) (fun _ => 0)
    let p₁ := blakleyMkPoint (0 : ZMod 7) (fun _ => 1)
    p₀ 0 ≠ p₁ 0 ∧ ∀ i : Fin 2, dotProduct (depNormal i) p₀ = dotProduct (depNormal i) p₁ := by
  decide

/-- Negative witness 2: when a party's normal vector equals `e₀ = ![1, 0]` (violating
`tail_linearIndependent`), that single party's share leaks the secret deterministically under
uniform randomness. -/
theorem e0_normal_leaks_secret :
    let badShare : (Fin 1 → ZMod 7) → ZMod 7 → Fin 1 → ZMod 7 :=
      fun r s _ => dotProduct ![1, 0] (blakleyMkPoint s r)
    AccessStructure.viewDistOf (PMF.uniformOfFintype (Fin 1 → ZMod 7)) badShare {0} 0 ≠
      AccessStructure.viewDistOf (PMF.uniformOfFintype (Fin 1 → ZMod 7)) badShare {0} 1 := by
  intro badShare h
  have hval := congrArg (fun d => d (fun _ => (0 : ZMod 7))) h
  have h0 :
      (AccessStructure.viewDistOf (PMF.uniformOfFintype (Fin 1 → ZMod 7)) badShare {0} 0)
          (fun _ => 0) = 1 := by
    have hconst : (fun r : Fin 1 → ZMod 7 => fun i : ↥({0} : Finset (Fin 1)) =>
        badShare r 0 i.val) =
        Function.const (Fin 1 → ZMod 7) (fun _ : ↥({0} : Finset (Fin 1)) => (0 : ZMod 7)) := by
      ext r i
      simp [badShare, blakleyMkPoint, dotProduct, Fin.sum_univ_two]
    change ((PMF.uniformOfFintype (Fin 1 → ZMod 7)).map
        (fun r : Fin 1 → ZMod 7 => fun i : ↥({0} : Finset (Fin 1)) => badShare r 0 i.val))
        (fun _ => 0) = 1
    rw [hconst, PMF.map_const, PMF.pure_apply]
    split_ifs with heq
    · rfl
    · exact absurd rfl heq
  have h1 :
      (AccessStructure.viewDistOf (PMF.uniformOfFintype (Fin 1 → ZMod 7)) badShare {0} 1)
          (fun _ => 0) = 0 := by
    have hconst : (fun r : Fin 1 → ZMod 7 => fun i : ↥({0} : Finset (Fin 1)) =>
        badShare r 1 i.val) =
        Function.const (Fin 1 → ZMod 7) (fun _ : ↥({0} : Finset (Fin 1)) => (1 : ZMod 7)) := by
      ext r i
      simp [badShare, blakleyMkPoint, dotProduct, Fin.sum_univ_two]
    change ((PMF.uniformOfFintype (Fin 1 → ZMod 7)).map
        (fun r : Fin 1 → ZMod 7 => fun i : ↥({0} : Finset (Fin 1)) => badShare r 1 i.val))
        (fun _ => 0) = 0
    rw [hconst, PMF.map_const, PMF.pure_apply]
    have hne : (fun _ : ↥({0} : Finset (Fin 1)) => (0 : ZMod 7)) ≠ fun _ => 1 := by
      intro heq
      have hc := congrFun heq ⟨0, by decide⟩
      revert hc; decide
    split_ifs with heq
    · exact absurd heq hne
    · rfl
  rw [h0, h1] at hval
  exact one_ne_zero hval

end CslibFrontierTests.Crypto.Blakley
