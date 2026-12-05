/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Computational.Lattice.GIVP.Concrete
public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map

/-!
# Concrete Security Bounds and Refutations for SVP, GapSVP, SIVP, and HSVP

This module lifts `Cslib.Crypto.SVP`, `Cslib.Crypto.GapSVP`, `Cslib.Crypto.SIVP`, and
`Cslib.Crypto.HSVP` from `CslibFrontier/Crypto/Computational/Lattice/ShortestVector.lean` to
concrete `Game.SuccWithin` experiments, reductions, impossibilities, and exact refutations over
arbitrary `{Within}` predicates:

* Concrete experiments `svpGame`, `gapSVPGame`, `sivpGame`, and `hsvpGame`.
* Reduction `gapSVPOfSVP` using `GapSVP.decideOfSVP` and `GapSVP.isCorrect_decideOfSVP`, lifting
  concrete `Game.SuccWithin` hardness from `GapSVP` to `SVP` (`svpGame_succWithin_of_gapSVP`),
  and from `HSVP_{γ√n}` to `SVP_γ` (`svpGame_succWithin_of_hsvp`).
* Factor-monotonicity transfers (`svpGame_succWithin_mono`, `sivpGame_succWithin_mono`,
  `hsvpGame_succWithin_mono`).
* Zero-error impossibility below `γ < 1` on discrete lattices (`svpGame_succWithin_zero_of_lt_one`,
  `sivpGame_succWithin_zero_of_lt_one`).
* Exact `= 1` standard-lattice `ℤ^{n+1}` (`stdSupLattice n`) SVP and `GapSVP` solver refutations
  (`stdSVPSolver`, `not_svpGame_succWithin_stdSupLattice`,
  `not_gapSVPGame_succWithin_stdSupLattice`) plus `3/4`-reduced basis attack
  (`reducedBasisSVPSolver`) over arbitrary `{Within}`.
-/

@[expose] public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.Game ZLattice Module
open scoped ENNReal NNReal

section Games

/-- Randomized concrete `SVP_γ` solver receiving `κ` and lattice `L`. -/
abbrev SVPSolver (E : Type*) [AddCommGroup E] : Type _ :=
  ℕ → Submodule ℤ E → PMF E

/-- Randomized concrete `GapSVP_γ` decider receiving `κ`, lattice `L`, and radius `d`. -/
abbrev GapSVPDecider (E : Type*) [AddCommGroup E] : Type _ :=
  ℕ → Submodule ℤ E → ℝ → PMF Bool

/-- Randomized concrete `HSVP_γ` solver in `EuclideanSpace ℝ ι`. -/
abbrev HSVPSolver (ι : Type*) : Type _ :=
  ℕ → Submodule ℤ (EuclideanSpace ℝ ι) → PMF (EuclideanSpace ℝ ι)

/-- Concrete `SVP_γ` success game against lattice sampler `sampleL`. -/
noncomputable def svpGame {E : Type*} [NormedAddCommGroup E]
    (γ : ℝ) (sampleL : ℕ → PMF (Submodule ℤ E)) (solver : SVPSolver E) (κ : ℕ) : Game :=
  (sampleL κ).bind fun L => (solver κ L).map fun v =>
    @decide (SVP.IsSolution γ L v) (Classical.propDecidable _)

/-- Concrete `GapSVP_γ` success game against `(L, d)` challenge sampler `sampleGap`. -/
noncomputable def gapSVPGame {E : Type*} [NormedAddCommGroup E]
    (γ : ℝ) (sampleGap : ℕ → PMF (Submodule ℤ E × ℝ))
    (decider : GapSVPDecider E) (κ : ℕ) : Game :=
  (sampleGap κ).bind fun p => (decider κ p.1 p.2).map fun b =>
    @decide (GapSVP.IsCorrect γ p.1 p.2 b) (Classical.propDecidable _)

/-- Concrete `SIVP_γ` success game against lattice sampler `sampleL`. -/
noncomputable abbrev sivpGame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ) (sampleL : ℕ → PMF (Submodule ℤ E)) (solver : GIVPSolver E) (κ : ℕ) : Game :=
  givpGame (fun L => successiveMinimum L (finrank ℤ L)) γ sampleL solver κ

/-- Concrete Hermite `HSVP_γ` success game in `EuclideanSpace ℝ ι`. -/
noncomputable def hsvpGame {ι : Type*} [Fintype ι]
    (γ : ℝ) (sampleL : ℕ → PMF (Submodule ℤ (EuclideanSpace ℝ ι)))
    (solver : HSVPSolver ι) (κ : ℕ) : Game :=
  (sampleL κ).bind fun L => (solver κ L).map fun v =>
    @decide (HSVP.IsSolution γ L v) (Classical.propDecidable _)

end Games

section MonotonicityAndReductions

/-- Monotonicity of concrete `Game.SuccWithin` for `SVP_γ`: hardness at `γ'` transfers to
`γ ≤ γ'` via `SVP.IsSolution.mono`. -/
theorem svpGame_succWithin_mono {E Resource : Type*} [NormedAddCommGroup E]
    {γ γ' : ℝ} {sampleL : ℕ → PMF (Submodule ℤ E)}
    {Within : ℕ → Resource → SVPSolver E → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hγ : γ ≤ γ')
    (h : Game.SuccWithin (svpGame γ' sampleL) Within ε) :
    Game.SuccWithin (svpGame γ sampleL) Within ε := by
  intro κ r solver hW
  refine le_trans ?_ (h κ r solver hW)
  dsimp only [svpGame]
  refine succProbability_bind_le_of_imp (sampleL κ) (solver κ) _ _ ?_
  intro L _ _ _ hv
  exact hv.mono hγ

/-- Monotonicity of concrete `Game.SuccWithin` for `SIVP_γ` via `SIVP.IsSolution.mono`. -/
theorem sivpGame_succWithin_mono {E Resource : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ γ' : ℝ} {sampleL : ℕ → PMF (Submodule ℤ E)}
    {Within : ℕ → Resource → GIVPSolver E → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hγ : γ ≤ γ')
    (h : Game.SuccWithin (sivpGame γ' sampleL) Within ε) :
    Game.SuccWithin (sivpGame γ sampleL) Within ε := by
  intro κ r solver hW
  refine le_trans ?_ (h κ r solver hW)
  dsimp only [sivpGame, givpGame]
  refine succProbability_bind_le_of_imp (sampleL κ) (solver κ) _ _ ?_
  intro L _ _ _ hv
  exact SIVP.IsSolution.mono hv hγ

/-- Monotonicity of concrete `Game.SuccWithin` for `HSVP_γ` (using `covolume_nonneg` on
full-rank discrete lattices or explicitly nonnegative covolume). -/
theorem hsvpGame_succWithin_mono {ι Resource : Type*} [Fintype ι]
    {γ γ' : ℝ} {sampleL : ℕ → PMF (Submodule ℤ (EuclideanSpace ℝ ι))}
    {Within : ℕ → Resource → HSVPSolver ι → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hγ : γ ≤ γ')
    (hcov : ∀ κ L, L ∈ (sampleL κ).support → 0 ≤ covolume L)
    (h : Game.SuccWithin (hsvpGame γ' sampleL) Within ε) :
    Game.SuccWithin (hsvpGame γ sampleL) Within ε := by
  intro κ r solver hW
  refine le_trans ?_ (h κ r solver hW)
  dsimp only [hsvpGame]
  refine succProbability_bind_le_of_imp (sampleL κ) (solver κ) _ _ ?_
  intro L hL v _ hv
  refine ⟨hv.mem, hv.ne_zero, hv.norm_le.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hγ (Real.rpow_nonneg (hcov κ L hL) _)

/-- Standard reduction from `GapSVP_γ` to `SVP_γ`: run the `SVP` solver on `L` and apply
`GapSVP.decideOfSVP γ d` to the returned vector. -/
noncomputable def gapSVPOfSVP {E : Type*} [NormedAddCommGroup E] (γ : ℝ)
    (solver : SVPSolver E) : GapSVPDecider E :=
  fun κ L d => (solver κ L).map (GapSVP.decideOfSVP γ d)

private theorem succProbability_svpGame_le_gapSVPGame {E : Type*} [NormedAddCommGroup E]
    {γ : ℝ} (hγ : 0 ≤ γ) (sampleGap : ℕ → PMF (Submodule ℤ E × ℝ))
    (solver : SVPSolver E) (κ : ℕ) :
    Game.succProbability (svpGame γ (fun κ => (sampleGap κ).map Prod.fst) solver κ) ≤
      Game.succProbability (gapSVPGame γ sampleGap (gapSVPOfSVP γ solver) κ) := by
  have h1 : svpGame γ (fun κ => (sampleGap κ).map Prod.fst) solver κ =
      (sampleGap κ).bind fun p => (solver κ p.1).map fun v =>
        @decide (SVP.IsSolution γ p.1 v) (Classical.propDecidable _) := by
    dsimp only [svpGame]
    rw [PMF.bind_map]
    rfl
  have h2 : gapSVPGame γ sampleGap (gapSVPOfSVP γ solver) κ =
      (sampleGap κ).bind fun p => (solver κ p.1).map fun v =>
        @decide (GapSVP.IsCorrect γ p.1 p.2 (GapSVP.decideOfSVP γ p.2 v))
          (Classical.propDecidable _) := by
    dsimp only [gapSVPGame, gapSVPOfSVP]
    congr 1
    funext p
    rw [PMF.map_comp]
    rfl
  rw [h1, h2]
  refine succProbability_bind_le_of_imp (sampleGap κ) (fun p => solver κ p.1) _ _ ?_
  intro p _ v _ hv
  exact GapSVP.isCorrect_decideOfSVP hγ hv p.2

/-- **Concrete `GapSVP_γ`-to-`SVP_γ` reduction transfer (`Game.SuccWithin`).** If `GapSVP_γ` is
`(SourceWithin, ε)`-hard on `sampleGap` and `gapSVPOfSVP γ` maps `TargetWithin` into
`SourceWithin` via `mapRes`, then `SVP_γ` is `(TargetWithin, fun κ r => ε κ (mapRes κ r))`-hard on
the lattice marginal `(sampleGap κ).map Prod.fst`. -/
theorem svpGame_succWithin_of_gapSVP {E SourceResource TargetResource : Type*}
    [NormedAddCommGroup E] {γ : ℝ} (hγ : 0 ≤ γ)
    {sampleGap : ℕ → PMF (Submodule ℤ E × ℝ)}
    {SourceWithin : ℕ → SourceResource → GapSVPDecider E → Prop}
    {TargetWithin : ℕ → TargetResource → SVPSolver E → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hgap : Game.SuccWithin (gapSVPGame γ sampleGap) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hmap : ∀ κ r solver, TargetWithin κ r solver →
      SourceWithin κ (mapRes κ r) (gapSVPOfSVP γ solver)) :
    Game.SuccWithin (svpGame γ (fun κ => (sampleGap κ).map Prod.fst))
      TargetWithin (fun κ r => ε κ (mapRes κ r)) := by
  simpa [one_mul, add_zero] using
    Game.SuccWithin.of_reduction hgap (gapSVPOfSVP γ) mapRes
      (fun _ _ => 1) (fun _ _ => 0) hmap fun κ r solver _ => by
        simpa using succProbability_svpGame_le_gapSVPGame hγ sampleGap solver κ

/-- Concrete `HSVP_{γ√n}`-to-`SVP_γ` reduction transfer in `EuclideanSpace ℝ ι` (`n ≥ 1`):
whenever every supported lattice is full-rank and discrete, Minkowski's bound
(`SVP.IsSolution.hsvp`) transfers `Game.SuccWithin` hardness from `HSVP_{γ√n}` to `SVP_γ`. -/
theorem svpGame_succWithin_of_hsvp {ι Resource : Type*} [Fintype ι] [Nonempty ι]
    {γ : ℝ} (hγ : 0 ≤ γ)
    {sampleL : ℕ → PMF (Submodule ℤ (EuclideanSpace ℝ ι))}
    {Within : ℕ → Resource → SVPSolver (EuclideanSpace ℝ ι) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hdisc : ∀ κ L, L ∈ (sampleL κ).support → DiscreteTopology L)
    (hlat : ∀ κ (L : Submodule ℤ (EuclideanSpace ℝ ι)) [DiscreteTopology L],
      L ∈ (sampleL κ).support → IsZLattice ℝ L)
    (hhsvp : Game.SuccWithin (hsvpGame (γ * Real.sqrt (Fintype.card ι)) sampleL) Within ε) :
    Game.SuccWithin (svpGame γ sampleL) Within ε := by
  intro κ r solver hW
  refine le_trans ?_ (hhsvp κ r solver hW)
  dsimp only [svpGame, hsvpGame]
  refine succProbability_bind_le_of_imp (sampleL κ) (solver κ) _ _ ?_
  intro L hL v _ hv
  have : DiscreteTopology L := hdisc κ L hL
  have : IsZLattice ℝ L := hlat κ L hL
  exact SVP.IsSolution.hsvp hγ hv

end MonotonicityAndReductions

section Impossibility

/-- Zero-error impossibility of `SVP_γ` for `γ < 1` on discrete lattices over arbitrary
`{Within}`. -/
theorem svpGame_succWithin_zero_of_lt_one {E Resource : Type*}
    [NormedAddCommGroup E] [ProperSpace E]
    {γ : ℝ} (hγ : γ < 1) (sampleL : ℕ → PMF (Submodule ℤ E))
    (hdisc : ∀ κ L, L ∈ (sampleL κ).support → DiscreteTopology L)
    (Within : ℕ → Resource → SVPSolver E → Prop) :
    Game.SuccWithin (svpGame γ sampleL) Within (fun _ _ => 0) := by
  intro κ _ solver _
  have h0 : Game.succProbability (svpGame γ sampleL solver κ) = 0 := by
    dsimp only [svpGame]
    refine succProbability_bind_eq_zero_of_forall_not (sampleL κ) (solver κ) _ ?_
    intro L hL v _ hv
    have : DiscreteTopology L := hdisc κ L hL
    exact not_le_of_gt hγ hv.one_le
  simp [h0]

/-- Zero-error impossibility of `SIVP_γ` for `γ < 1` on full-rank discrete lattices in positive
dimension over arbitrary `{Within}`. -/
theorem sivpGame_succWithin_zero_of_lt_one {E Resource : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
    (hn : 0 < finrank ℝ E) {γ : ℝ} (hγ : γ < 1)
    (sampleL : ℕ → PMF (Submodule ℤ E))
    (hdisc : ∀ κ L, L ∈ (sampleL κ).support → DiscreteTopology L)
    (hlat : ∀ κ (L : Submodule ℤ E) [DiscreteTopology L],
      L ∈ (sampleL κ).support → IsZLattice ℝ L)
    (Within : ℕ → Resource → GIVPSolver E → Prop) :
    Game.SuccWithin (sivpGame γ sampleL) Within (fun _ _ => 0) := by
  intro κ _ solver _
  have h0 : Game.succProbability (sivpGame γ sampleL solver κ) = 0 := by
    dsimp only [sivpGame, givpGame]
    refine succProbability_bind_eq_zero_of_forall_not (sampleL κ) (solver κ) _ ?_
    intro L hL v _ hv
    have : DiscreteTopology L := hdisc κ L hL
    have : IsZLattice ℝ L := hlat κ L hL
    exact not_le_of_gt hγ (SIVP.IsSolution.one_le hv hn)
  simp [h0]

end Impossibility

section StandardLatticeAndLLLRefutations

/-- The first minimum of `stdSupLattice n` (`ℤ^{n+1}` in supremum norm) is exact `1`. -/
theorem minimum_stdSupLattice (n : ℕ) : minimum (stdSupLattice n) = 1 := by
  have hsingle : ‖(Pi.single 0 (1 : ℝ) : Fin (n + 1) → ℝ)‖ = 1 := by
    rw [Pi.norm_single, norm_one]
  refine le_antisymm ?_ ?_
  · rw [← hsingle]
    exact minimum_le_norm (single_mem_stdSupLattice n 0) (by simp)
  · exact (le_minimum_iff (stdSupLattice_ne_bot n)).2 fun _ => one_le_norm_stdSupLattice

/-- Constant `SVP` solver returning `Pi.single 0 1` on `Fin (n + 1) → ℝ`. -/
noncomputable def stdSVPSolver (n : ℕ) : SVPSolver (Fin (n + 1) → ℝ) :=
  fun _ _ => PMF.pure (Pi.single 0 1)

/-- `stdSVPSolver n` solves `SVP_γ` on `stdSupLattice n` with exact probability `1` for every
`1 ≤ γ`. -/
theorem succProbability_svpGame_stdSupLattice {n : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) (κ : ℕ) :
    Game.succProbability
      (svpGame γ (fun _ => PMF.pure (stdSupLattice n)) (stdSVPSolver n) κ) = 1 := by
  dsimp only [svpGame]
  refine succProbability_bind_eq_one_of_forall _ (stdSVPSolver n κ) _ ?_
  intro L hL v hv
  have hLeq : L = stdSupLattice n := by simpa using hL
  have hveq : v = Pi.single 0 (1 : ℝ) := by simpa [stdSVPSolver] using hv
  subst hLeq hveq
  have hv1 : SVP.IsSolution 1 (stdSupLattice n) (Pi.single 0 1) :=
    ⟨single_mem_stdSupLattice n 0, by simp, by
      rw [Pi.norm_single, norm_one, minimum_stdSupLattice, one_mul]⟩
  exact hv1.mono hγ

/-- Exact `= 1` `SVP` solver refutation on `stdSupLattice n` over arbitrary `{Within}`. -/
theorem not_svpGame_succWithin_stdSupLattice {Resource : Type*} {n : ℕ} {γ : ℝ}
    (hγ : 1 ≤ γ)
    (Within : ℕ → Resource → SVPSolver (Fin (n + 1) → ℝ) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ : ℕ} {r : Resource}
    (hA : Within κ r (stdSVPSolver n)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (svpGame γ (fun _ => PMF.pure (stdSupLattice n))) Within ε := by
  intro hsec
  have h1 : (1 : ℝ≥0) ≤ ε κ r := by
    calc (1 : ℝ≥0) = Game.succProbability
          (svpGame γ (fun _ => PMF.pure (stdSupLattice n)) (stdSVPSolver n) κ) :=
          (succProbability_svpGame_stdSupLattice hγ κ).symm
      _ ≤ ε κ r := hsec κ r (stdSVPSolver n) hA
  exact not_le_of_gt hε h1

/-- Via `gapSVPOfSVP`, `stdSVPSolver n` solves `GapSVP_γ` with probability `1` on every challenge
distribution `sampleGap` supported on `stdSupLattice n` (even mixing YES and NO promise
instances) whenever `1 ≤ γ`. -/
theorem succProbability_gapSVPGame_stdSupLattice {n : ℕ} {γ : ℝ} (hγ : 1 ≤ γ)
    (sampleGap : ℕ → PMF (Submodule ℤ (Fin (n + 1) → ℝ) × ℝ)) (κ : ℕ)
    (hL : ∀ L d, (L, d) ∈ (sampleGap κ).support → L = stdSupLattice n) :
    Game.succProbability
      (gapSVPGame γ sampleGap (gapSVPOfSVP γ (stdSVPSolver n)) κ) = 1 := by
  dsimp only [gapSVPGame]
  refine succProbability_bind_eq_one_of_forall (sampleGap κ)
    (fun p => gapSVPOfSVP γ (stdSVPSolver n) κ p.1 p.2) _ ?_
  intro p hp b hb
  dsimp only [gapSVPOfSVP, stdSVPSolver] at hb
  simp only [PMF.pure_map, PMF.mem_support_pure_iff] at hb
  have hpeq : p.1 = stdSupLattice n := hL p.1 p.2 hp
  rw [hb, hpeq]
  have hv1 : SVP.IsSolution 1 (stdSupLattice n) (Pi.single 0 1) :=
    ⟨single_mem_stdSupLattice n 0, by simp, by
      rw [Pi.norm_single, norm_one, minimum_stdSupLattice, one_mul]⟩
  exact GapSVP.isCorrect_decideOfSVP (by linarith) (hv1.mono hγ) p.2

/-- Exact `= 1` `GapSVP` solver refutation on `stdSupLattice n` over arbitrary `{Within}` via
`gapSVPOfSVP`. -/
theorem not_gapSVPGame_succWithin_stdSupLattice {Resource : Type*} {n : ℕ} {γ : ℝ}
    (hγ : 1 ≤ γ)
    {sampleGap : ℕ → PMF (Submodule ℤ (Fin (n + 1) → ℝ) × ℝ)}
    (Within : ℕ → Resource → GapSVPDecider (Fin (n + 1) → ℝ) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ : ℕ} {r : Resource}
    (hL : ∀ L d, (L, d) ∈ (sampleGap κ).support → L = stdSupLattice n)
    (hA : Within κ r (gapSVPOfSVP γ (stdSVPSolver n))) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (gapSVPGame γ sampleGap) Within ε := by
  intro hsec
  have h1 : (1 : ℝ≥0) ≤ ε κ r := by
    calc (1 : ℝ≥0) = Game.succProbability
          (gapSVPGame γ sampleGap (gapSVPOfSVP γ (stdSVPSolver n)) κ) :=
          (succProbability_gapSVPGame_stdSupLattice hγ sampleGap κ hL).symm
      _ ≤ ε κ r := hsec κ r (gapSVPOfSVP γ (stdSVPSolver n)) hA
  exact not_le_of_gt hε h1

/-- Constant `SVP` solver returning the first vector `b 0` of a family `b`. -/
noncomputable def reducedBasisSVPSolver {E : Type*} [AddCommGroup E] {n : ℕ}
    (b : Fin (n + 1) → E) : SVPSolver E :=
  fun _ _ => PMF.pure (b 0)

/-- Any `3/4`-reduced basis `b` with `b 0 ≠ 0` solves `SVP_γ` on `span ℤ (range b)` with exact
probability `1` whenever `(√2) ^ n ≤ γ`. -/
theorem succProbability_svpGame_isReduced {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {b : Fin (n + 1) → E}
    (hb : Algorithms.LatticeReduction.IsReduced (3 / 4) b) (hb0 : b 0 ≠ 0)
    {γ : ℝ} (hγ : Real.sqrt 2 ^ n ≤ γ) (κ : ℕ) :
    Game.succProbability
      (svpGame γ (fun _ => PMF.pure (Submodule.span ℤ (Set.range b)))
        (reducedBasisSVPSolver b) κ) = 1 := by
  dsimp only [svpGame]
  refine succProbability_bind_eq_one_of_forall _ (reducedBasisSVPSolver b κ) _ ?_
  intro L hL v hv
  have hLeq : L = Submodule.span ℤ (Set.range b) := by simpa using hL
  have hveq : v = b 0 := by simpa [reducedBasisSVPSolver] using hv
  subst hLeq hveq
  exact (SVP.isSolution_of_isReduced hb hb0).mono hγ

end StandardLatticeAndLLLRefutations

end Cslib.Crypto
