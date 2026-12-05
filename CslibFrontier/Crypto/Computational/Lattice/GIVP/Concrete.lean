/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Computational.Lattice.GIVP
public import Mathlib.LinearAlgebra.StdBasis
import CslibFrontier.Crypto.Game.Order
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Concrete Security Bounds and Refutations for GDD, GIVP, and IncGDD

This module lifts the lattice problem predicates `Cslib.Crypto.GDD.IsSolution`,
`Cslib.Crypto.GIVP.IsSolution`, and `Cslib.Crypto.IncGDD.IsSolution` from
`CslibFrontier/Crypto/Computational/Lattice/GIVP.lean` ([MicciancioRegev2007], Definitions 2.6, 2.7,
and 5.6) to concrete resource-indexed `Game.SuccWithin` experiments with valid challenge domain
checks (`IsValidLattice` and `IncGDD.IsValidInstance`), together with exact probability-`1`
refutations over arbitrary `{Within}` admissibility predicates:

* Valid positive-rank discrete lattice promise `IsValidLattice` (requiring discrete subspace
  topology, finite free `ℤ`-module structure, and positive rank `0 < finrank ℤ L`, excluding
  degenerate rank-`0` or dense submodules such as `⊤ ⊂ ℝ`), and named challenge records
  `GDDInstance`, `IncGDDInstance`, and `RevealedGIVPInstance`.
* Concrete experiments `gddGame`, `givpGame`, `incGDDGame`, and candidate-family-revealing
  `revealedGIVPGame`, returning `false` on challenges outside the valid domain (`IsValidLattice`
  for all games, plus `IncGDD.IsValidInstance` for `incGDDGame`).
* Monotonicity, parameter-scaling, and `IncGDD`-to-`GDD` `Game.SuccWithin` transfers
  (`gddGame_succWithin_mono`, `gddGame_succWithin_of_param_le`, `givpGame_succWithin_mono`,
  `givpGame_succWithin_of_param_le`, `incGDDGame_succWithin_mono_g`, `gddGame_succWithin_of_incGDD`,
  via `incGDDSolverOfGDD` and `Game.SuccWithin.of_reduction`).
* Standard `ℤ^{n+1}` lattice `stdSupLattice` (`isValidLattice_stdSupLattice`), rounding solvers
  (`stdGDDSolver`, `stdIncGDDSolver`), standard-basis solver `stdGIVPSolver`, zero-target solver
  `zeroIncGDDSolver`, and candidate-family-echoing solver `revealCandidateSolver` refuting naive
  `Game.SuccWithin` bounds below `1` over arbitrary `{Within}`.

## Main definitions

* `Cslib.Crypto.IsValidLattice`, `Cslib.Crypto.GDDInstance`, `Cslib.Crypto.IncGDDInstance`,
  `Cslib.Crypto.RevealedGIVPInstance`: valid discrete lattice predicate and challenge records.
* `Cslib.Crypto.GDDSolver`, `Cslib.Crypto.GIVPSolver`, `Cslib.Crypto.IncGDDSolver`,
  `Cslib.Crypto.RevealedGIVPSolver`: solver interfaces.
* `Cslib.Crypto.gddGame`, `Cslib.Crypto.givpGame`, `Cslib.Crypto.incGDDGame`,
  `Cslib.Crypto.revealedGIVPGame`, `Cslib.Crypto.incGDDSolverOfGDD`: concrete lattice search games
  and solver reduction.
* `Cslib.Crypto.stdSupLattice`, `Cslib.Crypto.roundVecSup`, `Cslib.Crypto.stdGDDSolver`,
  `Cslib.Crypto.stdGIVPSolver`, `Cslib.Crypto.revealCandidateSolver`,
  `Cslib.Crypto.stdIncGDDSolver`, `Cslib.Crypto.zeroIncGDDSolver`: standard-lattice witness and
  concrete attack solvers.

## Main results

* `Cslib.Crypto.gddGame_succWithin_mono`, `Cslib.Crypto.gddGame_succWithin_of_param_le`,
  `Cslib.Crypto.givpGame_succWithin_mono`, `Cslib.Crypto.givpGame_succWithin_of_param_le`,
  `Cslib.Crypto.incGDDGame_succWithin_mono_g`, `Cslib.Crypto.gddGame_succWithin_of_incGDD`:
  concrete `Game.SuccWithin` monotonicity, parameter-scaling, and `IncGDD`-to-`GDD` transfers.
* `Cslib.Crypto.isValidLattice_stdSupLattice`,
  `Cslib.Crypto.not_gddGame_succWithin_stdSupLattice`,
  `Cslib.Crypto.not_givpGame_succWithin_stdSupLattice`,
  `Cslib.Crypto.not_revealedGIVPGame_succWithin`,
  `Cslib.Crypto.not_incGDDGame_succWithin_stdSupLattice`,
  `Cslib.Crypto.succProbability_incGDDGame_zero`: exact probability-`1` attacks and refutations.

## References

* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], Definitions 2.6, 2.7, and 5.6.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.Game Module
open scoped ENNReal NNReal

section Games

/-- Validity promise for a discrete positive-rank lattice `L : Submodule ℤ E`: `L` carries the
discrete subspace topology, is finitely generated and free over `ℤ`, and has `0 < finrank ℤ L`
(excluding dense submodules such as `⊤ ⊂ ℝ` and degenerate rank-`0` submodules). -/
structure IsValidLattice {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) :
    Prop where
  /-- Subspace topology on `L` is discrete. -/
  discrete : DiscreteTopology L
  /-- `L` is finitely generated over `ℤ`. -/
  finite : Module.Finite ℤ L
  /-- `L` is free over `ℤ`. -/
  free : Module.Free ℤ L
  /-- `L` has positive rank over `ℤ`. -/
  rank_pos : 0 < finrank ℤ L

/-- Named challenge instance `(L, t)` for `GDD^φ_γ`. -/
structure GDDInstance (E : Type*) [AddCommGroup E] where
  /-- Challenge lattice. -/
  L : Submodule ℤ E
  /-- Target point in `E`. -/
  t : E

/-- Named challenge instance `(L, S, t, r)` for `IncGDD^φ_{γ, g}`. -/
structure IncGDDInstance (E : Type*) [AddCommGroup E] where
  /-- Challenge lattice. -/
  L : Submodule ℤ E
  /-- Full-rank independent family in `L`. -/
  S : Fin (finrank ℤ L) → E
  /-- Target point in `E`. -/
  t : E
  /-- Radius bound `r`. -/
  r : ℝ

/-- Forget the basis `S` and radius `r` to obtain the underlying `GDD` challenge `(L, t)`. -/
@[expose] def IncGDDInstance.toGDDInstance {E : Type*} [AddCommGroup E]
    (inst : IncGDDInstance E) : GDDInstance E :=
  ⟨inst.L, inst.t⟩

/-- Named challenge instance `(L, S)` for candidate-family-revealing `GIVP^φ_γ`, pairing a
lattice `L` with a revealed candidate family `S : Fin (finrank ℤ L) → E` (an independent lattice
family in `L`, not necessarily a `ℤ`-basis of `L`). -/
structure RevealedGIVPInstance (E : Type*) [AddCommGroup E] where
  /-- Challenge lattice. -/
  L : Submodule ℤ E
  /-- Revealed candidate family of `finrank ℤ L` vectors in `E`. -/
  S : Fin (finrank ℤ L) → E

/-- Randomized concrete `GDD^φ_γ` solver receiving security parameter `κ` and challenge
`inst : GDDInstance E`. -/
abbrev GDDSolver (E : Type*) [AddCommGroup E] : Type _ :=
  ℕ → GDDInstance E → PMF E

/-- Randomized concrete `GIVP^φ_γ` solver receiving security parameter `κ` and lattice `L`,
returning `finrank ℤ L` candidate vectors. -/
abbrev GIVPSolver (E : Type*) [AddCommGroup E] : Type _ :=
  ℕ → (L : Submodule ℤ E) → PMF (Fin (finrank ℤ L) → E)

/-- Randomized concrete `IncGDD^φ_{γ, g}` solver receiving security parameter `κ` and challenge
`inst : IncGDDInstance E`, returning a candidate vector `x : E`. -/
abbrev IncGDDSolver (E : Type*) [AddCommGroup E] : Type _ :=
  ℕ → IncGDDInstance E → PMF E

/-- Candidate-family-revealing `GIVP^φ_γ` solver receiving security parameter `κ` and challenge
`inst : RevealedGIVPInstance E`. -/
abbrev RevealedGIVPSolver (E : Type*) [AddCommGroup E] : Type _ :=
  ℕ → (inst : RevealedGIVPInstance E) → PMF (Fin (finrank ℤ inst.L) → E)

/-- Concrete `GDD^φ_γ` success game against challenge sampler `sampleGDD`: requires the sampled
challenge lattice `inst.L` to satisfy `IsValidLattice` in addition to `GDD.IsSolution`. -/
@[expose] noncomputable def gddGame {E : Type*} [NormedAddCommGroup E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (sampleGDD : ℕ → PMF (GDDInstance E))
    (solver : GDDSolver E) (κ : ℕ) : Game :=
  (sampleGDD κ).bind fun inst => (solver κ inst).map fun x =>
    @decide (IsValidLattice inst.L ∧ GDD.IsSolution φ γ inst.L inst.t x)
      (Classical.propDecidable _)

/-- Concrete `GIVP^φ_γ` success game against lattice sampler `sampleL`: requires the sampled
lattice `L` to satisfy `IsValidLattice` in addition to `GIVP.IsSolution`. -/
@[expose] noncomputable def givpGame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (sampleL : ℕ → PMF (Submodule ℤ E))
    (solver : GIVPSolver E) (κ : ℕ) : Game :=
  (sampleL κ).bind fun L => (solver κ L).map fun v =>
    @decide (IsValidLattice L ∧ GIVP.IsSolution φ γ L v) (Classical.propDecidable _)

/-- Concrete `IncGDD^φ_{γ, g}` success game against instance sampler `sampleIncGDD`: requires both
the valid-lattice promise (`IsValidLattice inst.L`) and the valid-instance promise
(`IncGDD.IsValidInstance φ γ inst.L inst.S inst.r`) in addition to `IncGDD.IsSolution`. -/
@[expose] noncomputable def incGDDGame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ g : ℝ) (sampleIncGDD : ℕ → PMF (IncGDDInstance E))
    (solver : IncGDDSolver E) (κ : ℕ) : Game :=
  (sampleIncGDD κ).bind fun inst => (solver κ inst).map fun x =>
    @decide (IsValidLattice inst.L ∧ IncGDD.IsValidInstance φ γ inst.L inst.S inst.r ∧
      IncGDD.IsSolution g inst.L inst.S inst.t inst.r x) (Classical.propDecidable _)

end Games

section Transfers

/-- Monotonicity of concrete `Game.SuccWithin` for `GDD^φ_γ`: hardening at larger `γ'` implies
hardening at smaller `γ` whenever `0 ≤ φ inst.L` on supported instances. -/
theorem gddGame_succWithin_mono {E Resource : Type*} [NormedAddCommGroup E]
    {φ : Submodule ℤ E → ℝ} {γ γ' : ℝ} {sampleGDD : ℕ → PMF (GDDInstance E)}
    {Within : ℕ → Resource → GDDSolver E → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hγ : γ ≤ γ')
    (hφ : ∀ κ inst, inst ∈ (sampleGDD κ).support → 0 ≤ φ inst.L)
    (h : Game.SuccWithin (gddGame φ γ' sampleGDD) Within ε) :
    Game.SuccWithin (gddGame φ γ sampleGDD) Within ε := by
  intro κ r solver hW
  refine le_trans ?_ (h κ r solver hW)
  dsimp only [gddGame]
  refine succProbability_bind_le_of_imp (sampleGDD κ) (solver κ) _ _ ?_
  intro inst hinst _ _ ⟨hv, hx⟩
  exact ⟨hv, hx.mono (hφ κ inst hinst) hγ⟩

/-- Parameter-scaling `Game.SuccWithin` transfer for `GDD`: if `φ inst.L ≤ c * ψ inst.L` on
supported instances and `0 ≤ γ`, hardness of `GDD^ψ_{γ * c}` implies hardness of `GDD^φ_γ`. -/
theorem gddGame_succWithin_of_param_le {E Resource : Type*} [NormedAddCommGroup E]
    {φ ψ : Submodule ℤ E → ℝ} {γ c : ℝ} {sampleGDD : ℕ → PMF (GDDInstance E)}
    {Within : ℕ → Resource → GDDSolver E → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hγ : 0 ≤ γ)
    (hφψ : ∀ κ inst, inst ∈ (sampleGDD κ).support → φ inst.L ≤ c * ψ inst.L)
    (h : Game.SuccWithin (gddGame ψ (γ * c) sampleGDD) Within ε) :
    Game.SuccWithin (gddGame φ γ sampleGDD) Within ε := by
  intro κ r solver hW
  refine le_trans ?_ (h κ r solver hW)
  dsimp only [gddGame]
  refine succProbability_bind_le_of_imp (sampleGDD κ) (solver κ) _ _ ?_
  intro inst hinst x _ ⟨hv, hx⟩
  refine ⟨hv, hx.mem, hx.dist_le.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hφψ κ inst hinst) hγ

/-- Monotonicity of concrete `Game.SuccWithin` for `GIVP^φ_γ` in `γ`. -/
theorem givpGame_succWithin_mono {E Resource : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Submodule ℤ E → ℝ} {γ γ' : ℝ} {sampleL : ℕ → PMF (Submodule ℤ E)}
    {Within : ℕ → Resource → GIVPSolver E → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hγ : γ ≤ γ')
    (hφ : ∀ κ L, L ∈ (sampleL κ).support → 0 ≤ φ L)
    (h : Game.SuccWithin (givpGame φ γ' sampleL) Within ε) :
    Game.SuccWithin (givpGame φ γ sampleL) Within ε := by
  intro κ r solver hW
  refine le_trans ?_ (h κ r solver hW)
  dsimp only [givpGame]
  refine succProbability_bind_le_of_imp (sampleL κ) (solver κ) _ _ ?_
  intro L hL _ _ ⟨hlat, hv⟩
  exact ⟨hlat, hv.mono (hφ κ L hL) hγ⟩

/-- Parameter-scaling `Game.SuccWithin` transfer for `GIVP` via `GIVP.IsSolution.of_param_le`. -/
theorem givpGame_succWithin_of_param_le {E Resource : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ ψ : Submodule ℤ E → ℝ} {γ c : ℝ} {sampleL : ℕ → PMF (Submodule ℤ E)}
    {Within : ℕ → Resource → GIVPSolver E → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hγ : 0 ≤ γ)
    (hφψ : ∀ κ L, L ∈ (sampleL κ).support → φ L ≤ c * ψ L)
    (h : Game.SuccWithin (givpGame ψ (γ * c) sampleL) Within ε) :
    Game.SuccWithin (givpGame φ γ sampleL) Within ε := by
  intro κ r solver hW
  refine le_trans ?_ (h κ r solver hW)
  dsimp only [givpGame]
  refine succProbability_bind_le_of_imp (sampleL κ) (solver κ) _ _ ?_
  intro L hL _ _ ⟨hlat, hv⟩
  exact ⟨hlat, hv.of_param_le hγ (hφψ κ L hL)⟩

/-- Decreasing `g` relaxes `IncGDD` (`‖S‖ / g + r` grows when `0 < g' ≤ g`), preserving
`IncGDD.IsSolution`. -/
theorem incGDD_isSolution_mono_g {E : Type*} [NormedAddCommGroup E]
    {g g' : ℝ} {L : Submodule ℤ E} {S : Fin (finrank ℤ L) → E} {t : E}
    {x₀ : E} {r₀ : ℝ}
    (hx : IncGDD.IsSolution g L S t r₀ x₀) (hg' : 0 < g') (hg : g' ≤ g) :
    IncGDD.IsSolution g' L S t r₀ x₀ := by
  refine ⟨hx.mem, hx.dist_le.trans ?_⟩
  exact add_le_add (div_le_div_of_nonneg_left (norm_nonneg S) hg' hg) le_rfl

/-- Concrete `Game.SuccWithin` monotonicity for `IncGDD` in `g`: hardness of `IncGDD` with smaller
denominator `g'` implies hardness with larger denominator `g`. -/
theorem incGDDGame_succWithin_mono_g {E Resource : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Submodule ℤ E → ℝ} {γ g g' : ℝ} {sampleIncGDD : ℕ → PMF (IncGDDInstance E)}
    {Within : ℕ → Resource → IncGDDSolver E → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hg' : 0 < g') (hg : g' ≤ g)
    (h : Game.SuccWithin (incGDDGame φ γ g' sampleIncGDD) Within ε) :
    Game.SuccWithin (incGDDGame φ γ g sampleIncGDD) Within ε := by
  intro κ r solver hW
  refine le_trans ?_ (h κ r solver hW)
  dsimp only [incGDDGame]
  refine succProbability_bind_le_of_imp (sampleIncGDD κ) (solver κ) _ _ ?_
  intro inst _ _ _ ⟨hlat, hval, hx⟩
  exact ⟨hlat, hval, incGDD_isSolution_mono_g hx hg' hg⟩

/-- Every `GDD^φ_γ` solution also solves `IncGDD` on valid instances with `r > γ * φ L` and
`0 < g`. -/
theorem incGDD_isSolution_of_gdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Submodule ℤ E → ℝ} {γ g : ℝ} {L : Submodule ℤ E} {S : Fin (finrank ℤ L) → E}
    {t : E} {r : ℝ} {x : E}
    (hval : IncGDD.IsValidInstance φ γ L S r) (hg : 0 < g)
    (hx : GDD.IsSolution φ γ L t x) :
    IncGDD.IsSolution g L S t r x := by
  refine ⟨hx.mem, hx.dist_le.trans ?_⟩
  have hdiv : 0 ≤ ‖S‖ / g := div_nonneg (norm_nonneg S) hg.le
  linarith [hval.radius_gt]

/-- Lift a `GDDSolver E` to an `IncGDDSolver E` by ignoring the auxiliary family `S` and radius `r`
of an `IncGDDInstance`. -/
@[expose] def incGDDSolverOfGDD {E : Type*} [AddCommGroup E] (solver : GDDSolver E) :
    IncGDDSolver E :=
  fun κ inst => solver κ inst.toGDDInstance

/-- Concrete reduction from `IncGDD^φ_{γ, g}` to `GDD^φ_γ` on the `(L, t)` marginal
`sampleIncGDD κ |>.map IncGDDInstance.toGDDInstance`: lifting a `GDDSolver` via
`incGDDSolverOfGDD` (ignoring `S` and `r`) transfers `(WithinInc, ε)`-hardness of valid `IncGDD`
instances (via `Game.SuccWithin.of_reduction`) to `(WithinGDD, fun κ res => ε κ (mapRes κ res))`
on `gddGame`. -/
theorem gddGame_succWithin_of_incGDD {E SourceResource TargetResource : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Submodule ℤ E → ℝ} {γ g : ℝ}
    {sampleIncGDD : ℕ → PMF (IncGDDInstance E)}
    {WithinInc : ℕ → SourceResource → IncGDDSolver E → Prop}
    {WithinGDD : ℕ → TargetResource → GDDSolver E → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hg : 0 < g)
    (hval : ∀ κ inst, inst ∈ (sampleIncGDD κ).support →
      IncGDD.IsValidInstance φ γ inst.L inst.S inst.r)
    (hInc : Game.SuccWithin (incGDDGame φ γ g sampleIncGDD) WithinInc ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ κ res solver, WithinGDD κ res solver →
      WithinInc κ (mapRes κ res) (incGDDSolverOfGDD solver)) :
    Game.SuccWithin
      (gddGame φ γ (fun κ => (sampleIncGDD κ).map IncGDDInstance.toGDDInstance))
      WithinGDD (fun κ res => ε κ (mapRes κ res)) := by
  simpa only [one_mul, add_zero] using
    Game.SuccWithin.of_reduction hInc incGDDSolverOfGDD mapRes (fun _ _ => 1) (fun _ _ => 0)
      hwithin fun κ _ solver _ => by
        simp only [gddGame, incGDDGame, incGDDSolverOfGDD, one_mul, add_zero]
        simpa [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind] using
          succProbability_bind_le_of_imp (sampleIncGDD κ)
            (fun inst => solver κ inst.toGDDInstance) _ _ fun inst hinst x _ ⟨hlat, hx⟩ =>
            ⟨hlat, hval κ inst hinst, incGDD_isSolution_of_gdd (hval κ inst hinst) hg hx⟩

end Transfers

section StandardLatticeRefutations

private theorem not_succWithin_of_eq_one {Adversary Resource : Type*}
    {game : Adversary → ℕ → Game} {Within : ℕ → Resource → Adversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource} {solver : Adversary}
    (h1 : Game.succProbability (game solver κ) = 1)
    (hA : Within κ r solver) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin game Within ε :=
  fun hsec => not_le_of_gt hε (h1 ▸ hsec κ r solver hA)

/-- The standard integer lattice `ℤ^{n+1}` in `Fin (n + 1) → ℝ` with supremum norm. -/
noncomputable abbrev stdSupLattice (n : ℕ) : Submodule ℤ (Fin (n + 1) → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin (n + 1))))

/-- Rank of `stdSupLattice n` over `ℤ` is `n + 1`. -/
theorem finrank_stdSupLattice (n : ℕ) : finrank ℤ (stdSupLattice n) = n + 1 := by
  simpa [stdSupLattice] using
    finrank_span_eq_card ((Pi.basisFun ℝ (Fin (n + 1))).linearIndependent.restrict_scalars' ℤ)

/-- The basis vector `Pi.single i 1` lies in `stdSupLattice n`. -/
theorem single_mem_stdSupLattice (n : ℕ) (i : Fin (n + 1)) :
    (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) ∈ stdSupLattice n :=
  Submodule.subset_span ⟨i, by simp⟩

/-- `stdSupLattice n` is nonzero. -/
theorem stdSupLattice_ne_bot (n : ℕ) : stdSupLattice n ≠ ⊥ :=
  (Submodule.ne_bot_iff _).2 ⟨_, single_mem_stdSupLattice n 0, by simp⟩

/-- Every nonzero vector in `stdSupLattice n` has supremum norm at least `1`. -/
theorem one_le_norm_stdSupLattice {n : ℕ} {v : Fin (n + 1) → ℝ}
    (hv : v ∈ stdSupLattice n) (hv0 : v ≠ 0) : 1 ≤ ‖v‖ := by
  obtain ⟨i, _⟩ := Function.ne_iff.mp hv0
  obtain ⟨k, hk⟩ := ((Pi.basisFun ℝ (Fin (n + 1))).mem_span_iff_repr_mem ℤ v).1 hv i
  simp only [Pi.basisFun_repr, algebraMap_int_eq, eq_intCast] at hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp_all
  calc (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    _ = ‖v i‖ := by rw [hk, Real.norm_eq_abs]
    _ ≤ ‖v‖ := norm_le_pi_norm v i

/-- `stdSupLattice n` satisfies `IsValidLattice`. -/
theorem isValidLattice_stdSupLattice (n : ℕ) : IsValidLattice (stdSupLattice n) := by
  let b : Basis (Fin (n + 1)) ℤ (stdSupLattice n) :=
    Basis.span ((Pi.basisFun ℝ (Fin (n + 1))).linearIndependent.restrict_scalars' ℤ)
  refine ⟨?_, Module.Finite.of_basis b, Module.Free.of_basis b, ?_⟩
  · refine discreteTopology_iff_isOpen_singleton.mpr fun ⟨x, hx⟩ =>
      Metric.isOpen_singleton_iff.mpr ⟨1, zero_lt_one, fun ⟨y, hy⟩ hxy => Subtype.ext ?_⟩
    by_contra hne
    have hge := one_le_norm_stdSupLattice ((stdSupLattice n).sub_mem hy hx) (sub_ne_zero.2 hne)
    exact not_lt_of_ge hge (by simpa [Subtype.dist_eq, dist_eq_norm] using hxy)
  · rw [finrank_stdSupLattice]
    exact Nat.succ_pos n

/-- Coordinatewise nearest-integer rounding in `Fin (n + 1) → ℝ`. -/
@[expose] noncomputable def roundVecSup (n : ℕ) (t : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => (round (t i) : ℝ)

/-- Every rounded vector lies in `stdSupLattice n`. -/
theorem roundVecSup_mem_stdSupLattice (n : ℕ) (t : Fin (n + 1) → ℝ) :
    roundVecSup n t ∈ stdSupLattice n :=
  ((Pi.basisFun ℝ (Fin (n + 1))).mem_span_iff_repr_mem ℤ (roundVecSup n t)).2 fun i =>
    ⟨round (t i), by simp [roundVecSup]⟩

/-- Nearest-integer rounding stays within supremum distance `1 / 2` of any target `t`. -/
theorem norm_roundVecSup_sub_le (n : ℕ) (t : Fin (n + 1) → ℝ) :
    ‖roundVecSup n t - t‖ ≤ 1 / 2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, roundVecSup]
  simpa [abs_sub_comm] using abs_sub_round (t i)

/-- Coordinatewise-rounding `GDD` solver on `Fin (n + 1) → ℝ`. -/
@[expose] noncomputable def stdGDDSolver (n : ℕ) : GDDSolver (Fin (n + 1) → ℝ) :=
  fun _ inst => PMF.pure (roundVecSup n inst.t)

/-- `stdGDDSolver n` achieves exact probability `1` on any `(stdSupLattice n, t)` sampler
whenever `1 / 2 ≤ γ * φ (stdSupLattice n)`. -/
theorem succProbability_gddGame_stdSupLattice {n : ℕ}
    {φ : Submodule ℤ (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ}
    (sampleGDD : ℕ → PMF (GDDInstance (Fin (n + 1) → ℝ)))
    (κ : ℕ)
    (hL : ∀ inst ∈ (sampleGDD κ).support, inst.L = stdSupLattice n)
    (hbound : (1 / 2 : ℝ) ≤ γ * φ (stdSupLattice n)) :
    Game.succProbability (gddGame φ γ sampleGDD (stdGDDSolver n) κ) = 1 := by
  dsimp only [gddGame]
  refine succProbability_bind_eq_one_of_forall (sampleGDD κ) (stdGDDSolver n κ) _ ?_
  intro inst hinst x hx
  have hx' : x = roundVecSup n inst.t := by simpa [stdGDDSolver] using hx
  subst hx'
  rw [hL inst hinst]
  exact ⟨isValidLattice_stdSupLattice n,
    roundVecSup_mem_stdSupLattice n inst.t, (norm_roundVecSup_sub_le n inst.t).trans hbound⟩

/-- Exact `GDD` refutation over arbitrary `{Within}` on `stdSupLattice n`. -/
theorem not_gddGame_succWithin_stdSupLattice {Resource : Type*} {n : ℕ}
    {φ : Submodule ℤ (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ}
    {sampleGDD : ℕ → PMF (GDDInstance (Fin (n + 1) → ℝ))}
    (Within : ℕ → Resource → GDDSolver (Fin (n + 1) → ℝ) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ : ℕ} {r : Resource}
    (hL : ∀ inst ∈ (sampleGDD κ).support, inst.L = stdSupLattice n)
    (hbound : (1 / 2 : ℝ) ≤ γ * φ (stdSupLattice n))
    (hA : Within κ r (stdGDDSolver n)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (gddGame φ γ sampleGDD) Within ε :=
  not_succWithin_of_eq_one (succProbability_gddGame_stdSupLattice sampleGDD κ hL hbound) hA hε

/-- Standard-basis `GIVP` solver outputting the canonical basis of `stdSupLattice n` whenever the
input lattice has rank `n + 1`. -/
@[expose] noncomputable def stdGIVPSolver (n : ℕ) : GIVPSolver (Fin (n + 1) → ℝ) :=
  fun _ L => PMF.pure <|
    let _ := Classical.propDecidable (finrank ℤ L = n + 1)
    if h : finrank ℤ L = n + 1 then
      fun i => Pi.basisFun ℝ (Fin (n + 1)) (Fin.cast h i)
    else
      fun _ => 0

/-- `stdGIVPSolver n` solves `GIVP^φ_γ` on `stdSupLattice n` with probability `1` whenever
`1 ≤ γ * φ (stdSupLattice n)`. -/
theorem succProbability_givpGame_stdSupLattice {n : ℕ}
    {φ : Submodule ℤ (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ} (κ : ℕ)
    (hbound : (1 : ℝ) ≤ γ * φ (stdSupLattice n)) :
    Game.succProbability
      (givpGame φ γ (fun _ => PMF.pure (stdSupLattice n)) (stdGIVPSolver n) κ) = 1 := by
  dsimp only [givpGame]
  refine succProbability_bind_eq_one_of_forall _ (stdGIVPSolver n κ) _ ?_
  intro L hL v hv
  have hLeq : L = stdSupLattice n := by simpa using hL
  subst hLeq
  have hv_eq : v = fun i => Pi.basisFun ℝ (Fin (n + 1)) (Fin.cast (finrank_stdSupLattice n) i) := by
    have hrk := finrank_stdSupLattice n
    simpa [stdGIVPSolver, hrk] using hv
  rw [hv_eq]
  refine ⟨isValidLattice_stdSupLattice n,
    (Pi.basisFun ℝ (Fin (n + 1))).linearIndependent.comp _ (Fin.cast_injective _),
    fun i => Submodule.subset_span ⟨_, rfl⟩, fun i => ?_⟩
  simpa [Pi.norm_single] using hbound

/-- Exact `GIVP` refutation over arbitrary `{Within}` on `stdSupLattice n`. -/
theorem not_givpGame_succWithin_stdSupLattice {Resource : Type*} {n : ℕ}
    {φ : Submodule ℤ (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ}
    (Within : ℕ → Resource → GIVPSolver (Fin (n + 1) → ℝ) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ : ℕ} {r : Resource}
    (hbound : (1 : ℝ) ≤ γ * φ (stdSupLattice n))
    (hA : Within κ r (stdGIVPSolver n)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (givpGame φ γ (fun _ => PMF.pure (stdSupLattice n))) Within ε :=
  not_succWithin_of_eq_one (succProbability_givpGame_stdSupLattice κ hbound) hA hε

/-- Candidate-family-revealing `GIVP^φ_γ` success game against `(L, S)` challenge sampler
`sampleInst`: enforces `IsValidLattice inst.L` alongside `GIVP.IsSolution φ γ inst.L v`. -/
@[expose] noncomputable def revealedGIVPGame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (sampleInst : ℕ → PMF (RevealedGIVPInstance E))
    (solver : RevealedGIVPSolver E) (κ : ℕ) : Game :=
  (sampleInst κ).bind fun inst => (solver κ inst).map fun v =>
    @decide (IsValidLattice inst.L ∧ GIVP.IsSolution φ γ inst.L v) (Classical.propDecidable _)

/-- Candidate-family-echoing solver returning `inst.S` verbatim. -/
@[expose] noncomputable def revealCandidateSolver (E : Type*) [AddCommGroup E] :
    RevealedGIVPSolver E :=
  fun _ inst => PMF.pure inst.S

/-- Whenever `inst.L` is a valid lattice and the revealed candidate family `inst.S` satisfies
`GIVP.IsSolution φ γ inst.L inst.S`, `revealCandidateSolver` succeeds with probability `1`. -/
theorem succProbability_revealedGIVPGame_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : Submodule ℤ E → ℝ} {γ : ℝ}
    (sampleInst : ℕ → PMF (RevealedGIVPInstance E)) (κ : ℕ)
    (hsol : ∀ inst ∈ (sampleInst κ).support,
      IsValidLattice inst.L ∧ GIVP.IsSolution φ γ inst.L inst.S) :
    Game.succProbability (revealedGIVPGame φ γ sampleInst (revealCandidateSolver E) κ) = 1 := by
  dsimp only [revealedGIVPGame]
  refine succProbability_bind_eq_one_of_forall (sampleInst κ) (revealCandidateSolver E κ) _ ?_
  intro inst hi v hv
  have hveq : v = inst.S := by simpa [revealCandidateSolver] using hv
  rw [hveq]
  exact hsol inst hi

/-- Candidate-family-revealing `GIVP` refutation over arbitrary `{Within}` for any ambient space
`E`. -/
theorem not_revealedGIVPGame_succWithin {E Resource : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : Submodule ℤ E → ℝ} {γ : ℝ}
    {sampleInst : ℕ → PMF (RevealedGIVPInstance E)}
    (Within : ℕ → Resource → RevealedGIVPSolver E → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ : ℕ} {r : Resource}
    (hsol : ∀ inst ∈ (sampleInst κ).support,
      IsValidLattice inst.L ∧ GIVP.IsSolution φ γ inst.L inst.S)
    (hA : Within κ r (revealCandidateSolver E)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (revealedGIVPGame φ γ sampleInst) Within ε :=
  not_succWithin_of_eq_one (succProbability_revealedGIVPGame_eq_one sampleInst κ hsol) hA hε

/-- Coordinatewise-rounding `IncGDD` solver on `Fin (n + 1) → ℝ`. -/
@[expose] noncomputable def stdIncGDDSolver (n : ℕ) : IncGDDSolver (Fin (n + 1) → ℝ) :=
  fun _ inst => PMF.pure (roundVecSup n inst.t)

/-- `stdIncGDDSolver n` solves `IncGDD^φ_{γ, g}` with probability `1` on any valid-instance
sampler supported on `stdSupLattice n` with `0 < g` and `1 / 2 ≤ inst.r`. -/
theorem succProbability_incGDDGame_stdSupLattice {n : ℕ}
    {φ : Submodule ℤ (Fin (n + 1) → ℝ) → ℝ} {γ g : ℝ}
    (sampleIncGDD : ℕ → PMF (IncGDDInstance (Fin (n + 1) → ℝ))) (κ : ℕ)
    (hg : 0 < g)
    (hinst : ∀ inst ∈ (sampleIncGDD κ).support,
      inst.L = stdSupLattice n ∧ IncGDD.IsValidInstance φ γ inst.L inst.S inst.r ∧
        (1 / 2 : ℝ) ≤ inst.r) :
    Game.succProbability (incGDDGame φ γ g sampleIncGDD (stdIncGDDSolver n) κ) = 1 := by
  dsimp only [incGDDGame]
  refine succProbability_bind_eq_one_of_forall (sampleIncGDD κ) (stdIncGDDSolver n κ) _ ?_
  intro inst hi x hx
  have hxeq : x = roundVecSup n inst.t := by simpa [stdIncGDDSolver] using hx
  subst hxeq
  obtain ⟨hL, hval, hr⟩ := hinst inst hi
  refine ⟨hL ▸ isValidLattice_stdSupLattice n, hval,
    hL ▸ roundVecSup_mem_stdSupLattice n inst.t, ?_⟩
  have hdiv : 0 ≤ ‖inst.S‖ / g := div_nonneg (norm_nonneg _) hg.le
  linarith [norm_roundVecSup_sub_le n inst.t]

/-- Exact `IncGDD` refutation over arbitrary `{Within}` on `stdSupLattice n`. -/
theorem not_incGDDGame_succWithin_stdSupLattice {Resource : Type*} {n : ℕ}
    {φ : Submodule ℤ (Fin (n + 1) → ℝ) → ℝ} {γ g : ℝ}
    {sampleIncGDD : ℕ → PMF (IncGDDInstance (Fin (n + 1) → ℝ))}
    (Within : ℕ → Resource → IncGDDSolver (Fin (n + 1) → ℝ) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ : ℕ} {r : Resource}
    (hg : 0 < g)
    (hinst : ∀ inst ∈ (sampleIncGDD κ).support,
      inst.L = stdSupLattice n ∧ IncGDD.IsValidInstance φ γ inst.L inst.S inst.r ∧
        (1 / 2 : ℝ) ≤ inst.r)
    (hA : Within κ r (stdIncGDDSolver n)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (incGDDGame φ γ g sampleIncGDD) Within ε :=
  not_succWithin_of_eq_one (succProbability_incGDDGame_stdSupLattice sampleIncGDD κ hg hinst) hA hε

/-- Constant `0` solver for valid `IncGDD` instances whose target satisfies `‖inst.t‖ ≤ inst.r`. -/
@[expose] noncomputable def zeroIncGDDSolver (E : Type*) [AddCommGroup E] : IncGDDSolver E :=
  fun _ _ => PMF.pure 0

/-- `zeroIncGDDSolver` succeeds with probability `1` whenever `0 < g` and supported instances
satisfy `IsValidLattice inst.L`, `IncGDD.IsValidInstance φ γ inst.L inst.S inst.r`, and
`‖inst.t‖ ≤ inst.r`. -/
theorem succProbability_incGDDGame_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Submodule ℤ E → ℝ} {γ g : ℝ}
    (sampleIncGDD : ℕ → PMF (IncGDDInstance E)) (κ : ℕ) (hg : 0 < g)
    (hinst : ∀ inst ∈ (sampleIncGDD κ).support,
      IsValidLattice inst.L ∧ IncGDD.IsValidInstance φ γ inst.L inst.S inst.r ∧
        ‖inst.t‖ ≤ inst.r) :
    Game.succProbability (incGDDGame φ γ g sampleIncGDD (zeroIncGDDSolver E) κ) = 1 := by
  dsimp only [incGDDGame]
  refine succProbability_bind_eq_one_of_forall (sampleIncGDD κ) (zeroIncGDDSolver E κ) _ ?_
  intro inst hi x hx
  have hxeq : x = 0 := by simpa [zeroIncGDDSolver] using hx
  subst hxeq
  obtain ⟨hlat, hval, ht⟩ := hinst inst hi
  refine ⟨hlat, hval, inst.L.zero_mem, ?_⟩
  have hdiv : 0 ≤ ‖inst.S‖ / g := div_nonneg (norm_nonneg _) hg.le
  have h0 : ‖(0 : E) - inst.t‖ = ‖inst.t‖ := by simp
  linarith

end StandardLatticeRefutations

end Cslib.Crypto
