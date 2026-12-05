/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Lattice.GIVP.Concrete
import CslibFrontier.Probability.PMF.Uniform

/-!
# Checked Finite Lattice Instantiations for `GDD`, `GIVP`, and `IncGDD`

Non-vacuous finite client tests on `ℤ²` and `ℤ³` lattices verifying the public interface of
`CslibFrontier/Crypto/Computational/Lattice/GIVP/Concrete.lean`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteLatticeGivp

open Cslib Cslib.Crypto Cslib.Crypto.Game Module
open scoped ENNReal NNReal

/-- Non-trivial target distribution on `ℤ²` (`![1/2, 1/2]` and `![3/2, -5/2]`). -/
private noncomputable def sampleGDDCornersZ2 : ℕ → PMF (Submodule ℤ (Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  fun _ => (Cslib.Probability.PMF.uniformOfFintype Bool).map fun b =>
    (stdSupLattice 1, if b then ![1 / 2, 1 / 2] else ![3 / 2, -5 / 2])

/-- `stdGDDSolver 1` solves `GDD^1_{1/2}` on `sampleGDDCornersZ2` with probability `1` and refutes
`ε = 3 / 4`. -/
example (κ : ℕ) :
    Game.succProbability (gddGame (fun _ => 1) (1 / 2) sampleGDDCornersZ2
      (stdGDDSolver 1) κ) = 1 ∧
    ¬ Game.SuccWithin (gddGame (fun _ => 1) (1 / 2) sampleGDDCornersZ2)
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 3 / 4) := by
  have hL : ∀ L t, (L, t) ∈ (sampleGDDCornersZ2 κ).support → L = stdSupLattice 1 := by
    intro L t hmem
    rw [sampleGDDCornersZ2, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨b, _, hb⟩
    exact (Prod.ext_iff.mp hb).1.symm
  refine ⟨succProbability_gddGame_stdSupLattice sampleGDDCornersZ2 κ hL (by norm_num), ?_⟩
  exact not_gddGame_succWithin_stdSupLattice (fun _ _ _ => True)
    (fun (_ : ℕ) (_ : Unit) => 3 / 4) hL (by norm_num) (κ := κ) (r := ()) trivial (by norm_num)

/-- Monotonicity (`γ = 1 / 2 ≤ 1`) and parameter-scaling (`φ _ = 1 ≤ 2 * (1 / 2)`) transfers
for `gddGame` on `sampleGDDCornersZ2`. -/
example {Resource : Type}
    (Within : ℕ → Resource → GDDSolver (Fin 2 → ℝ) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (h : Game.SuccWithin (gddGame (fun _ => 1 / 2) (1 * 2) sampleGDDCornersZ2) Within ε) :
    Game.SuccWithin (gddGame (fun _ => 1) (1 / 2) sampleGDDCornersZ2) Within ε :=
  gddGame_succWithin_mono (by norm_num) (fun _ _ _ _ => by norm_num)
    (gddGame_succWithin_of_param_le (c := 2) zero_le_one (fun _ _ _ _ => by norm_num) h)

/-- `stdGIVPSolver 2` solves `GIVP^1_1` on `ℤ³` (`stdSupLattice 2`) with exact probability `1`,
refuting `ε = 1 / 2`. -/
example (κ : ℕ) :
    Game.succProbability
      (givpGame (fun _ => 1) 1 (fun _ => PMF.pure (stdSupLattice 2)) (stdGIVPSolver 2) κ) = 1 ∧
    ¬ Game.SuccWithin (givpGame (fun _ => 1) 1 (fun _ => PMF.pure (stdSupLattice 2)))
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2) :=
  ⟨succProbability_givpGame_stdSupLattice κ (by norm_num),
    not_givpGame_succWithin_stdSupLattice (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2)
      (by norm_num) (κ := κ) (r := ()) trivial (by norm_num)⟩

/-- Monotonicity (`γ = 1 ≤ 2`) and parameter-scaling (`φ _ = 1 ≤ 2 * (1 / 2)`) transfers for
`givpGame` on `ℤ³`. -/
example {Resource : Type}
    (Within : ℕ → Resource → GIVPSolver (Fin 3 → ℝ) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (h : Game.SuccWithin
      (givpGame (fun _ => 1 / 2) (2 * 2) (fun _ => PMF.pure (stdSupLattice 2))) Within ε) :
    Game.SuccWithin (givpGame (fun _ => 1) 1 (fun _ => PMF.pure (stdSupLattice 2))) Within ε :=
  givpGame_succWithin_mono (by norm_num) (fun _ _ _ => by norm_num)
    (givpGame_succWithin_of_param_le (c := 2) (by norm_num) (fun _ _ _ => by norm_num) h)

/-- Basis-revealing `GIVP` solver `revealBasisSolver` refutation on `ℤ³`. -/
example (κ : ℕ) :
    let pair : Σ L : Submodule ℤ (Fin 3 → ℝ), Fin (finrank ℤ L) → (Fin 3 → ℝ) :=
      ⟨stdSupLattice 2, fun i => Pi.basisFun ℝ (Fin 3) (Fin.cast (finrank_stdSupLattice 2) i)⟩
    ¬ Game.SuccWithin (revealedGIVPGame (fun _ => 1) 1 (fun _ => PMF.pure pair))
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2) := by
  intro pair
  refine not_revealedGIVPGame_succWithin (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2)
    (fun p hp => ?_) (κ := κ) (r := ()) trivial (by norm_num)
  have hpeq : p = pair := by simpa using hp
  rw [hpeq]
  exact ⟨(Pi.basisFun ℝ (Fin 3)).linearIndependent.comp _ (Fin.cast_injective _),
    fun _ => Submodule.subset_span ⟨_, rfl⟩,
    fun i => by simp [pair, Pi.basisFun_apply, Pi.norm_single]⟩

/-- `IncGDD` monotonicity (`g' = 8 ≤ 16 = g`), `stdIncGDDSolver 1` exact `= 1` on `ℤ²`, and
`zeroIncGDDSolver` exact `= 1` at `t = 0`. -/
example (κ : ℕ) :
    let e0 : Fin 2 → ℝ := Pi.single 0 1
    let e1 : Fin 2 → ℝ := Pi.single 1 1
    let S : Fin (finrank ℤ (stdSupLattice 1)) → (Fin 2 → ℝ) :=
      fun i => if (Fin.cast (finrank_stdSupLattice 1) i).val = 0 then e0 else e1
    let inst1 : IncGDDInstance (Fin 2 → ℝ) := ⟨stdSupLattice 1, S, ![1 / 2, -1 / 2], 1 / 2⟩
    let inst0 : IncGDDInstance (Fin 2 → ℝ) := ⟨stdSupLattice 1, S, 0, 1⟩
    Game.succProbability (incGDDGame 8 (fun _ => PMF.pure inst1) (stdIncGDDSolver 1) κ) = 1 ∧
    ¬ Game.SuccWithin (incGDDGame 8 (fun _ => PMF.pure inst1))
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2) ∧
    Game.succProbability (incGDDGame 8 (fun _ => PMF.pure inst0)
      (zeroIncGDDSolver (Fin 2 → ℝ)) κ) = 1 := by
  intro e0 e1 S inst1 inst0
  have hi1 : ∀ inst ∈ (PMF.pure inst1).support,
      inst.L = stdSupLattice 1 ∧ (1 / 2 : ℝ) ≤ inst.r := by
    intro inst hinst
    have heq : inst = inst1 := by simpa using hinst
    subst heq
    exact ⟨rfl, le_rfl⟩
  have hi0 : ∀ inst ∈ (PMF.pure inst0).support, ‖inst.t‖ ≤ inst.r := by
    intro inst hinst
    have heq : inst = inst0 := by simpa using hinst
    subst heq
    simp [inst0]
  refine ⟨succProbability_incGDDGame_stdSupLattice (fun _ => PMF.pure inst1) κ (by norm_num) hi1,
    ?_, succProbability_incGDDGame_zero (fun _ => PMF.pure inst0) κ (by norm_num) hi0⟩
  intro h8
  have h16 : Game.SuccWithin (incGDDGame 16 (fun _ => PMF.pure inst1))
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2) :=
    incGDDGame_succWithin_mono_g (by norm_num : (0 : ℝ) < 8) (by norm_num : (8 : ℝ) ≤ 16) h8
  have hnot := not_incGDDGame_succWithin_stdSupLattice (g := 16)
    (sampleIncGDD := fun _ => PMF.pure inst1) (fun _ _ _ => True)
    (fun (_ : ℕ) (_ : Unit) => 1 / 2) (by norm_num) hi1 (κ := κ) (r := ()) trivial (by norm_num)
  exact hnot h16

end CslibFrontierTests.Crypto.ConcreteLatticeGivp
