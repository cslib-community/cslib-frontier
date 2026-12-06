/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Lattice.GIVP.Concrete
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Uniform

/-!
# Checked Finite Lattice Instantiations for `GDD`, `GIVP`, and `IncGDD`

Non-vacuous finite client tests on `ℤ²` and `ℤ³` lattices verifying the public interface of
`CslibFrontier/Crypto/Computational/Lattice/GIVP/Concrete.lean`, including malformed-input
boundaries (dense `⊤ ⊂ ℝ`, rank-`1` axis lattice `ℤ × {0} ⊂ ℝ²`, `g = 0`, `S = 0`, and non-strict
radius `r ≤ γ · φ(L)`) and a local candidate-family-echoing `GIVP` test fixture.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteLatticeGivp

open Cslib Cslib.Crypto Cslib.Crypto.Game Module
open scoped ENNReal NNReal

/-- Local test record pairing a lattice `L` with a revealed candidate family `S`. -/
private structure RevealedGIVPInstance (E : Type*) [AddCommGroup E] where
  L : Submodule ℤ E
  S : Fin (finrank ℤ L) → E

/-- Local test solver interface consuming `RevealedGIVPInstance E`. -/
private abbrev RevealedGIVPSolver (E : Type*) [AddCommGroup E] : Type _ :=
  ℕ → (inst : RevealedGIVPInstance E) → PMF (Fin (finrank ℤ inst.L) → E)

/-- Local test game revealing `(L, S)` directly to `solver`. -/
private noncomputable def revealedGIVPGame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (sampleInst : ℕ → PMF (RevealedGIVPInstance E))
    (solver : RevealedGIVPSolver E) (κ : ℕ) : Game :=
  (sampleInst κ).bind fun inst => (solver κ inst).map fun v =>
    @decide (IsValidLattice inst.L ∧ GIVP.IsSolution φ γ inst.L v) (Classical.propDecidable _)

/-- Local echo solver returning `inst.S` verbatim. -/
private noncomputable def revealCandidateSolver (E : Type*) [AddCommGroup E] :
    RevealedGIVPSolver E :=
  fun _ inst => PMF.pure inst.S

/-- Non-trivial target distribution on `ℤ²` (`![1/2, 1/2]` and `![3/2, -5/2]`). -/
private noncomputable def sampleGDDCornersZ2 : ℕ → PMF (GDDInstance (Fin 2 → ℝ)) :=
  fun _ => (Cslib.Probability.PMF.uniformOfFintype Bool).map fun b =>
    ⟨stdSupLattice 1, if b then ![1 / 2, 1 / 2] else ![3 / 2, -5 / 2]⟩

/-- The dense real submodule `⊤ : Submodule ℤ ℝ` is not a discrete lattice. -/
private theorem not_isValidLattice_top_real : ¬ IsValidLattice (⊤ : Submodule ℤ ℝ) := by
  intro h
  have hopen : IsOpen ({(0 : (⊤ : Submodule ℤ ℝ))} : Set (⊤ : Submodule ℤ ℝ)) :=
    @isOpen_discrete _ _ h.discrete _
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hopen 0 (Set.mem_singleton 0)
  have hpt : (⟨ε / 2, Submodule.mem_top⟩ : (⊤ : Submodule ℤ ℝ)) ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    simp [abs_of_pos (half_pos hεpos), half_lt_self hεpos]
  have heq : (⟨ε / 2, Submodule.mem_top⟩ : (⊤ : Submodule ℤ ℝ)) = 0 := by
    simpa using hball hpt
  have h0 : ε / 2 = 0 := congrArg Subtype.val heq
  linarith

/-- `stdGDDSolver 1` solves `GDD^1_{1/2}` on `sampleGDDCornersZ2` with probability `1` and refutes
`ε = 3 / 4`. -/
example (κ : ℕ) :
    Game.succProbability (gddGame (fun _ => 1) (1 / 2) sampleGDDCornersZ2
      (stdGDDSolver 1) κ) = 1 ∧
    ¬ Game.SuccWithin (gddGame (fun _ => 1) (1 / 2) sampleGDDCornersZ2)
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 3 / 4) := by
  have hL : ∀ inst ∈ (sampleGDDCornersZ2 κ).support, inst.L = stdSupLattice 1 := by
    intro inst hmem
    rw [sampleGDDCornersZ2, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨b, _, hb⟩
    exact congrArg GDDInstance.L hb.symm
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
  gddGame_succWithin_mono (by norm_num) (fun _ _ _ => by norm_num)
    (gddGame_succWithin_of_param_le (c := 2) zero_le_one (fun _ _ _ => by norm_num) h)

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

/-- Candidate-family-revealing `GIVP` echo fixture on `ℤ³`: a test game whose input already
carries a valid `GIVP` witness `inst.S` lets `revealCandidateSolver` succeed with probability `1`
and conditionally refutes `Game.SuccWithin` below `1`. -/
example (κ : ℕ) :
    let pair : RevealedGIVPInstance (Fin 3 → ℝ) :=
      ⟨stdSupLattice 2, fun i => Pi.basisFun ℝ (Fin 3) (Fin.cast (finrank_stdSupLattice 2) i)⟩
    Game.succProbability (revealedGIVPGame (fun _ => 1) 1 (fun _ => PMF.pure pair)
      (revealCandidateSolver (Fin 3 → ℝ)) κ) = 1 ∧
    ¬ Game.SuccWithin (revealedGIVPGame (fun _ => 1) 1 (fun _ => PMF.pure pair))
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2) := by
  intro pair
  have h1 : Game.succProbability (revealedGIVPGame (fun _ => 1) 1 (fun _ => PMF.pure pair)
      (revealCandidateSolver (Fin 3 → ℝ)) κ) = 1 := by
    dsimp only [revealedGIVPGame]
    refine succProbability_bind_eq_one_of_forall _ (revealCandidateSolver (Fin 3 → ℝ) κ) _ ?_
    intro p hp v hv
    have hpeq : p = pair := by simpa using hp
    have hveq : v = p.S := by simpa [revealCandidateSolver] using hv
    rw [hveq, hpeq]
    exact ⟨isValidLattice_stdSupLattice 2,
      (Pi.basisFun ℝ (Fin 3)).linearIndependent.comp _ (Fin.cast_injective _),
      fun _ => Submodule.subset_span ⟨_, rfl⟩,
      fun i => by simp [pair, Pi.basisFun_apply, Pi.norm_single]⟩
  refine ⟨h1, fun hsec => ?_⟩
  have hle : (1 : ℝ≥0∞) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    simpa [h1] using hsec κ () (revealCandidateSolver (Fin 3 → ℝ)) trivial
  exact not_le_of_gt (by norm_num : ((1 / 2 : ℝ≥0) : ℝ≥0∞) < 1) hle

/-- `IncGDD` monotonicity (`g' = 8 ≤ 16 = g`), `incGDDSolverOfGDD (stdGDDSolver 1)` exact `= 1`
on `ℤ²`, and `zeroIncGDDSolver` exact `= 1` at `t = 0`. -/
example (κ : ℕ) :
    let S : Fin (finrank ℤ (stdSupLattice 1)) → (Fin 2 → ℝ) :=
      fun i => Pi.basisFun ℝ (Fin 2) (Fin.cast (finrank_stdSupLattice 1) i)
    let inst1 : IncGDDInstance (Fin 2 → ℝ) := ⟨stdSupLattice 1, S, ![1 / 2, -1 / 2], 1⟩
    let inst0 : IncGDDInstance (Fin 2 → ℝ) := ⟨stdSupLattice 1, S, 0, 1⟩
    Game.succProbability (incGDDGame (fun _ => 1) (1 / 2) 8 (fun _ => PMF.pure inst1)
      (incGDDSolverOfGDD (stdGDDSolver 1)) κ) = 1 ∧
    ¬ Game.SuccWithin (incGDDGame (fun _ => 1) (1 / 2) 8 (fun _ => PMF.pure inst1))
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2) ∧
    Game.succProbability (incGDDGame (fun _ => 1) (1 / 2) 8 (fun _ => PMF.pure inst0)
      (zeroIncGDDSolver (Fin 2 → ℝ)) κ) = 1 := by
  intro S inst1 inst0
  have hS_indep : LinearIndependent ℝ S :=
    (Pi.basisFun ℝ (Fin 2)).linearIndependent.comp _ (Fin.cast_injective _)
  have hS_mem : ∀ i, S i ∈ stdSupLattice 1 := fun _ => Submodule.subset_span ⟨_, rfl⟩
  have hval1 : IncGDD.IsValidInstance (fun _ => 1) (1 / 2) inst1.L inst1.S inst1.r :=
    ⟨hS_indep, hS_mem, by norm_num [inst1]⟩
  have hval0 : IncGDD.IsValidInstance (fun _ => 1) (1 / 2) inst0.L inst0.S inst0.r :=
    ⟨hS_indep, hS_mem, by norm_num [inst0]⟩
  have hi1 : ∀ inst ∈ (PMF.pure inst1).support,
      inst.L = stdSupLattice 1 ∧ IncGDD.IsValidInstance (fun _ => 1) (1 / 2) inst.L inst.S inst.r ∧
        (1 / 2 : ℝ) ≤ inst.r := by
    intro inst hinst
    have heq : inst = inst1 := by simpa using hinst
    subst heq
    exact ⟨rfl, hval1, by norm_num [inst1]⟩
  have hi0 : ∀ inst ∈ (PMF.pure inst0).support,
      IsValidLattice inst.L ∧ IncGDD.IsValidInstance (fun _ => 1) (1 / 2) inst.L inst.S inst.r ∧
        ‖inst.t‖ ≤ inst.r := by
    intro inst hinst
    have heq : inst = inst0 := by simpa using hinst
    subst heq
    exact ⟨isValidLattice_stdSupLattice 1, hval0, by simp [inst0]⟩
  refine ⟨succProbability_incGDDGame_stdSupLattice (fun _ => PMF.pure inst1) κ (by norm_num) hi1,
    ?_, succProbability_incGDDGame_zero (fun _ => PMF.pure inst0) κ (by norm_num) hi0⟩
  intro h8
  have h16 : Game.SuccWithin (incGDDGame (fun _ => 1) (1 / 2) 16 (fun _ => PMF.pure inst1))
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2) :=
    incGDDGame_succWithin_mono_g (by norm_num : (0 : ℝ) < 8) (by norm_num : (8 : ℝ) ≤ 16) h8
  exact not_incGDDGame_succWithin_stdSupLattice (g := 16) (fun _ _ _ => True)
    (fun (_ : ℕ) (_ : Unit) => 1 / 2) (by norm_num) hi1 (κ := κ) (r := ()) trivial (by norm_num)
    h16

/-- Direct `gddGame_succWithin_of_incGDD` instantiation lifts valid-`IncGDD` hardness to the
`(L, t)` marginal `gddGame`. -/
example {SourceResource TargetResource : Type}
    {sampleIncGDD : ℕ → PMF (IncGDDInstance (Fin 2 → ℝ))}
    (hval : ∀ κ inst, inst ∈ (sampleIncGDD κ).support →
      IncGDD.IsValidInstance (fun _ => 1) (1 / 2) inst.L inst.S inst.r)
    {WithinInc : ℕ → SourceResource → IncGDDSolver (Fin 2 → ℝ) → Prop}
    {WithinGDD : ℕ → TargetResource → GDDSolver (Fin 2 → ℝ) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hInc : Game.SuccWithin (incGDDGame (fun _ => 1) (1 / 2) 8 sampleIncGDD) WithinInc ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ κ res solver, WithinGDD κ res solver →
      WithinInc κ (mapRes κ res) (incGDDSolverOfGDD solver)) :
    Game.SuccWithin
      (gddGame (fun _ => 1) (1 / 2) (fun κ => (sampleIncGDD κ).map IncGDDInstance.toGDDInstance))
      WithinGDD (fun κ res => ε κ (mapRes κ res)) :=
  gddGame_succWithin_of_incGDD (by norm_num) hval hInc mapRes hwithin

/-- Malformed-input and partial-rank domain boundaries: `S = 0`, non-strict radius `r ≤ γ * φ L`,
`g = 0` on an otherwise valid and solved `IncGDDInstance`, non-discrete
`L = (⊤ : Submodule ℤ ℝ)` at `γ = -1` in `givpGame`, and the partial-rank axis lattice
`ℤ × {0} ⊂ ℝ²` at solved target `t = 0` in `gddGame` all have exact success probability `0`. -/
example (κ : ℕ) (solverG : GIVPSolver ℝ) :
    let S : Fin (finrank ℤ (stdSupLattice 1)) → (Fin 2 → ℝ) :=
      fun i => Pi.basisFun ℝ (Fin 2) (Fin.cast (finrank_stdSupLattice 1) i)
    let badZeroS : IncGDDInstance (Fin 2 → ℝ) := ⟨stdSupLattice 1, (fun _ => 0), 0, 1⟩
    let badRadius : IncGDDInstance (Fin 2 → ℝ) := ⟨stdSupLattice 1, S, 0, 1 / 2⟩
    let validInst : IncGDDInstance (Fin 2 → ℝ) := ⟨stdSupLattice 1, S, 0, 1⟩
    let axisZ1R2 : Submodule ℤ (Fin 2 → ℝ) :=
      Submodule.span ℤ {Pi.single (0 : Fin 2) (1 : ℝ)}
    Game.succProbability (incGDDGame (fun _ => 0) 1 8 (fun _ => PMF.pure badZeroS)
      (zeroIncGDDSolver (Fin 2 → ℝ)) κ) = 0 ∧
    Game.succProbability (incGDDGame (fun _ => 1) (1 / 2) 8 (fun _ => PMF.pure badRadius)
      (zeroIncGDDSolver (Fin 2 → ℝ)) κ) = 0 ∧
    (IsValidLattice validInst.L ∧
      IncGDD.IsValidInstance (fun _ => 1) (1 / 2) validInst.L validInst.S validInst.r ∧
      IncGDD.IsSolution 0 validInst.L validInst.S validInst.t validInst.r 0 ∧
      Game.succProbability (incGDDGame (fun _ => 1) (1 / 2) 0 (fun _ => PMF.pure validInst)
        (zeroIncGDDSolver (Fin 2 → ℝ)) κ) = 0) ∧
    Game.succProbability (givpGame (fun _ => 1) (-1) (fun _ => PMF.pure (⊤ : Submodule ℤ ℝ))
      solverG κ) = 0 ∧
    ¬ IsValidLattice axisZ1R2 ∧
    (GDD.IsSolution (fun _ => 1) (1 / 2) axisZ1R2 0 0 ∧
      Game.succProbability (gddGame (fun _ => 1) (1 / 2)
        (fun _ => PMF.pure ⟨axisZ1R2, 0⟩) (fun _ _ => PMF.pure 0) κ) = 0) := by
  intro S badZeroS badRadius validInst axisZ1R2
  have hS_indep : LinearIndependent ℝ S :=
    (Pi.basisFun ℝ (Fin 2)).linearIndependent.comp _ (Fin.cast_injective _)
  have hS_mem : ∀ i, S i ∈ stdSupLattice 1 := fun _ => Submodule.subset_span ⟨_, rfl⟩
  have hbadS : ¬ IncGDD.IsValidInstance (fun _ => 0) 1 badZeroS.L badZeroS.S badZeroS.r := by
    intro hv
    have hi : 0 < finrank ℤ (stdSupLattice 1) := by simp [finrank_stdSupLattice]
    exact hv.linearIndependent.ne_zero ⟨0, hi⟩ rfl
  have hbadR :
      ¬ IncGDD.IsValidInstance (fun _ => 1) (1 / 2) badRadius.L badRadius.S badRadius.r := by
    intro hv
    have hlt := hv.radius_gt
    norm_num [badRadius] at hlt
  have hvalidInst :
      IncGDD.IsValidInstance (fun _ => 1) (1 / 2) validInst.L validInst.S validInst.r :=
    ⟨hS_indep, hS_mem, by norm_num [validInst]⟩
  have hsolZeroG : IncGDD.IsSolution 0 validInst.L validInst.S validInst.t validInst.r 0 :=
    ⟨validInst.L.zero_mem, by norm_num [validInst]⟩
  have hbadAxis : ¬ IsValidLattice axisZ1R2 := by
    intro hlat
    have hmem : Pi.single (1 : Fin 2) (1 : ℝ) ∈ (⊤ : Submodule ℝ (Fin 2 → ℝ)) :=
      Submodule.mem_top
    rw [← hlat.span_top] at hmem
    have hle : Submodule.span ℝ (axisZ1R2 : Set (Fin 2 → ℝ)) ≤
        Submodule.span ℝ ({Pi.single (0 : Fin 2) (1 : ℝ)} : Set (Fin 2 → ℝ)) := by
      refine Submodule.span_le.2 fun y hy => ?_
      rcases Submodule.mem_span_singleton.1 hy with ⟨k, rfl⟩
      rw [← Int.cast_smul_eq_zsmul ℝ k]
      exact Submodule.smul_mem (Submodule.span ℝ _) (k : ℝ) (Submodule.subset_span rfl)
    rcases Submodule.mem_span_singleton.1 (hle hmem) with ⟨c, hc⟩
    have h1 := congrFun hc 1
    simp at h1
  have hsolAxis : GDD.IsSolution (fun _ => 1) (1 / 2) axisZ1R2 0 0 :=
    ⟨axisZ1R2.zero_mem, by norm_num⟩
  refine ⟨?_, ?_, ⟨isValidLattice_stdSupLattice 1, hvalidInst, hsolZeroG, ?_⟩, ?_, hbadAxis,
    ⟨hsolAxis, ?_⟩⟩
  · simp [incGDDGame, hbadS, Game.succProbability]
  · simp only [incGDDGame, PMF.pure_bind, hbadR, and_false, false_and, decide_false,
      Game.succProbability]
    simp
  · simp [incGDDGame, Game.succProbability]
  · simp [givpGame, not_isValidLattice_top_real, Game.succProbability]
  · simp [gddGame, hbadAxis, Game.succProbability]

end CslibFrontierTests.Crypto.ConcreteLatticeGivp
