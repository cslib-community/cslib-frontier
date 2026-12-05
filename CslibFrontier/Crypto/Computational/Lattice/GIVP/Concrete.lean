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
public import Mathlib.Algebra.Module.ZLattice.Basic
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Concrete Security Bounds and Refutations for GDD, GIVP, and IncGDD

This module lifts the lattice problem predicates `Cslib.Crypto.GDD.IsSolution`,
`Cslib.Crypto.GIVP.IsSolution`, and `Cslib.Crypto.IncGDD.IsSolution` from
`CslibFrontier/Crypto/Computational/Lattice/GIVP.lean` to concrete resource-indexed
`Game.SuccWithin` experiments together with exact probability-`1` refutations over arbitrary
`{Within}` admissibility predicates:

* Concrete experiments `gddGame`, `givpGame`, `incGDDGame`, `incGDDFailGame`, and basis-revealing
  `revealedGIVPGame`.
* Monotonicity and parameter-scaling `Game.SuccWithin` transfers (`gddGame_succWithin_mono`,
  `gddGame_succWithin_of_param_le`, `givpGame_succWithin_mono`, `givpGame_succWithin_of_param_le`,
  `incGDDGame_succWithin_mono_g`, `gddGame_succWithin_of_incGDD`).
* Standard `ℤⁿ` lattice `stdSupLattice`, coordinatewise rounding solvers (`stdGDDSolver`,
  `stdIncGDDSolver`), standard-basis solver `stdGIVPSolver`, zero-target solver `zeroIncGDDSolver`,
  and basis-revealing solver `revealBasisSolver` refuting naive `Game.SuccWithin` bounds below `1`
  over arbitrary `{Within}`.
-/

@[expose] public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.Game Module
open scoped ENNReal NNReal

section ConcreteHelpers

/-- Pointwise implication on supported `(a, b)` pairs transfers `Game.succProbability` across a
dependent two-stage `PMF.bind`/`PMF.map` experiment. -/
theorem succProbability_bind_le_of_imp {α : Type*} {β : α → Type*}
    (μ : PMF α) (f : ∀ a, PMF (β a)) (p q : ∀ a, β a → Prop)
    (hpq : ∀ a ∈ μ.support, ∀ b ∈ (f a).support, p a b → q a b) :
    Game.succProbability (μ.bind fun a => (f a).map fun b =>
        @decide (p a b) (Classical.propDecidable _)) ≤
      Game.succProbability (μ.bind fun a => (f a).map fun b =>
        @decide (q a b) (Classical.propDecidable _)) := by
  refine Game.succProbability_mono ?_
  simp only [PMF.bind_apply, PMF.map_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun b => ?_) (by positivity)
    by_cases hb : b ∈ (f a).support
    · by_cases hp : p a b
      · have hq : q a b := hpq a ha b hb hp
        simp [hp, hq]
      · simp [hp]
    · have h0 : (f a) b = 0 := not_not.mp (mt (PMF.mem_support_iff _ _).mpr hb)
      simp [h0]
  · have h0 : μ a = 0 := not_not.mp (mt (PMF.mem_support_iff _ _).mpr ha)
    simp [h0]

/-- When a predicate fails on every supported outcome of a dependent two-stage experiment, its
success probability equals `0`. -/
theorem succProbability_bind_eq_zero_of_forall_not {α : Type*} {β : α → Type*}
    (μ : PMF α) (f : ∀ a, PMF (β a)) (p : ∀ a, β a → Prop)
    (hnp : ∀ a ∈ μ.support, ∀ b ∈ (f a).support, ¬ p a b) :
    Game.succProbability (μ.bind fun a => (f a).map fun b =>
        @decide (p a b) (Classical.propDecidable _)) = 0 := by
  have h0 : (μ.bind fun a => (f a).map fun b =>
      @decide (p a b) (Classical.propDecidable _)) true = 0 := by
    simp only [PMF.bind_apply, PMF.map_apply, tsum_eq_zero_iff, mul_eq_zero]
    intro a
    by_cases ha : a ∈ μ.support
    · right
      intro b
      by_cases hb : b ∈ (f a).support
      · simp [hnp a ha b hb]
      · simp [not_not.mp (mt (PMF.mem_support_iff _ _).mpr hb)]
    · left
      exact not_not.mp (mt (PMF.mem_support_iff _ _).mpr ha)
  simp [Game.succProbability, h0]

/-- When a predicate holds for every supported outcome of a dependent two-stage experiment, its
success probability equals `1`. -/
theorem succProbability_bind_eq_one_of_forall {α : Type*} {β : α → Type*}
    (μ : PMF α) (f : ∀ a, PMF (β a)) (p : ∀ a, β a → Prop)
    (hp : ∀ a ∈ μ.support, ∀ b ∈ (f a).support, p a b) :
    Game.succProbability (μ.bind fun a => (f a).map fun b =>
        @decide (p a b) (Classical.propDecidable _)) = 1 := by
  let g : Game := μ.bind fun a => (f a).map fun b => @decide (p a b) (Classical.propDecidable _)
  have hf0 : g false = 0 := by
    simp only [g, PMF.bind_apply, PMF.map_apply, tsum_eq_zero_iff, mul_eq_zero]
    intro a
    by_cases ha : a ∈ μ.support
    · right
      intro b
      by_cases hb : b ∈ (f a).support
      · simp [hp a ha b hb]
      · simp [not_not.mp (mt (PMF.mem_support_iff _ _).mpr hb)]
    · left
      exact not_not.mp (mt (PMF.mem_support_iff _ _).mpr ha)
  have hfail : Game.failProbability g = 0 := by simp [Game.failProbability, hf0]
  have hsum := Game.succProbability_add_failProbability g
  rw [hfail, add_zero] at hsum
  exact hsum

end ConcreteHelpers

section Games

/-- Randomized concrete `GDD^φ_γ` solver receiving security parameter `κ`, lattice `L`, and target
vector `t`. -/
abbrev GDDSolver (E : Type*) [AddCommGroup E] : Type _ :=
  ℕ → Submodule ℤ E → E → PMF E

/-- Randomized concrete `GIVP^φ_γ` solver receiving security parameter `κ` and lattice `L`,
returning `finrank ℤ L` candidate vectors. -/
abbrev GIVPSolver (E : Type*) [AddCommGroup E] : Type _ :=
  ℕ → (L : Submodule ℤ E) → PMF (Fin (finrank ℤ L) → E)

/-- Input instance `(L, S, t, r)` to `IncGDD^φ_{γ, g}`. -/
structure IncGDDInstance (E : Type*) [AddCommGroup E] where
  /-- Ambient lattice. -/
  L : Submodule ℤ E
  /-- Full-rank independent set in `L`. -/
  S : Fin (finrank ℤ L) → E
  /-- Target point in `E`. -/
  t : E
  /-- Radius bound `r`. -/
  r : ℝ

/-- Randomized concrete `IncGDD^φ_{γ, g}` solver returning a candidate vector `x : E`. -/
abbrev IncGDDSolver (E : Type*) [AddCommGroup E] : Type _ :=
  ℕ → (L : Submodule ℤ E) → (Fin (finrank ℤ L) → E) → E → ℝ → PMF E

/-- Concrete `GDD^φ_γ` success game against challenge sampler `sampleGDD`. -/
noncomputable def gddGame {E : Type*} [NormedAddCommGroup E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (sampleGDD : ℕ → PMF (Submodule ℤ E × E))
    (solver : GDDSolver E) (κ : ℕ) : Game :=
  (sampleGDD κ).bind fun p => (solver κ p.1 p.2).map fun x =>
    @decide (GDD.IsSolution φ γ p.1 p.2 x) (Classical.propDecidable _)

/-- Concrete `GIVP^φ_γ` success game against lattice sampler `sampleL`. -/
noncomputable def givpGame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (sampleL : ℕ → PMF (Submodule ℤ E))
    (solver : GIVPSolver E) (κ : ℕ) : Game :=
  (sampleL κ).bind fun L => (solver κ L).map fun v =>
    @decide (GIVP.IsSolution φ γ L v) (Classical.propDecidable _)

/-- Concrete `IncGDD_g` success game against instance sampler `sampleIncGDD`. -/
noncomputable def incGDDGame {E : Type*} [NormedAddCommGroup E]
    (g : ℝ) (sampleIncGDD : ℕ → PMF (IncGDDInstance E))
    (solver : IncGDDSolver E) (κ : ℕ) : Game :=
  (sampleIncGDD κ).bind fun inst =>
    (solver κ inst.L inst.S inst.t inst.r).map fun x =>
      @decide (IncGDD.IsSolution g inst.L inst.S inst.t inst.r x) (Classical.propDecidable _)

/-- Concrete `IncGDD^φ_{γ, g}` failure game: succeeds (returns `true`) when the sampled instance
is valid (`IncGDD.IsValidInstance`) and the solver fails to satisfy `IncGDD.IsSolution`. -/
noncomputable def incGDDFailGame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ g : ℝ) (sampleIncGDD : ℕ → PMF (IncGDDInstance E))
    (solver : IncGDDSolver E) (κ : ℕ) : Game :=
  (sampleIncGDD κ).bind fun inst =>
    (solver κ inst.L inst.S inst.t inst.r).map fun x =>
      @decide (IncGDD.IsValidInstance φ γ inst.L inst.S inst.r ∧
        ¬ IncGDD.IsSolution g inst.L inst.S inst.t inst.r x) (Classical.propDecidable _)

end Games

section Transfers

/-- Monotonicity of concrete `Game.SuccWithin` for `GDD^φ_γ`: hardening at larger `γ'` implies
hardening at smaller `γ` whenever `0 ≤ φ L` on supported lattices. -/
theorem gddGame_succWithin_mono {E Resource : Type*} [NormedAddCommGroup E]
    {φ : Submodule ℤ E → ℝ} {γ γ' : ℝ} {sampleGDD : ℕ → PMF (Submodule ℤ E × E)}
    {Within : ℕ → Resource → GDDSolver E → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hγ : γ ≤ γ')
    (hφ : ∀ κ L t, (L, t) ∈ (sampleGDD κ).support → 0 ≤ φ L)
    (h : Game.SuccWithin (gddGame φ γ' sampleGDD) Within ε) :
    Game.SuccWithin (gddGame φ γ sampleGDD) Within ε := by
  intro κ r solver hW
  refine le_trans ?_ (h κ r solver hW)
  dsimp only [gddGame]
  refine succProbability_bind_le_of_imp (sampleGDD κ) (fun p => solver κ p.1 p.2) _ _ ?_
  intro p hp _ _ hx
  exact hx.mono (hφ κ p.1 p.2 hp) hγ

/-- Parameter-scaling `Game.SuccWithin` transfer for `GDD`: if `φ L ≤ c * ψ L` on supported
instances and `0 ≤ γ`, hardness of `GDD^ψ_{γ * c}` implies hardness of `GDD^φ_γ`. -/
theorem gddGame_succWithin_of_param_le {E Resource : Type*} [NormedAddCommGroup E]
    {φ ψ : Submodule ℤ E → ℝ} {γ c : ℝ} {sampleGDD : ℕ → PMF (Submodule ℤ E × E)}
    {Within : ℕ → Resource → GDDSolver E → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hγ : 0 ≤ γ)
    (hφψ : ∀ κ L t, (L, t) ∈ (sampleGDD κ).support → φ L ≤ c * ψ L)
    (h : Game.SuccWithin (gddGame ψ (γ * c) sampleGDD) Within ε) :
    Game.SuccWithin (gddGame φ γ sampleGDD) Within ε := by
  intro κ r solver hW
  refine le_trans ?_ (h κ r solver hW)
  dsimp only [gddGame]
  refine succProbability_bind_le_of_imp (sampleGDD κ) (fun p => solver κ p.1 p.2) _ _ ?_
  intro p hp x _ hx
  refine ⟨hx.mem, hx.dist_le.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hφψ κ p.1 p.2 hp) hγ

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
  intro L hL _ _ hv
  exact hv.mono (hφ κ L hL) hγ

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
  intro L hL _ _ hv
  exact hv.of_param_le hγ (hφψ κ L hL)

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
theorem incGDDGame_succWithin_mono_g {E Resource : Type*} [NormedAddCommGroup E]
    {g g' : ℝ} {sampleIncGDD : ℕ → PMF (IncGDDInstance E)}
    {Within : ℕ → Resource → IncGDDSolver E → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hg' : 0 < g') (hg : g' ≤ g)
    (h : Game.SuccWithin (incGDDGame g' sampleIncGDD) Within ε) :
    Game.SuccWithin (incGDDGame g sampleIncGDD) Within ε := by
  intro κ r solver hW
  refine le_trans ?_ (h κ r solver hW)
  dsimp only [incGDDGame]
  refine succProbability_bind_le_of_imp (sampleIncGDD κ)
    (fun inst => solver κ inst.L inst.S inst.t inst.r) _ _ ?_
  intro inst _ _ _ hx
  refine ⟨hx.mem, hx.dist_le.trans ?_⟩
  exact add_le_add (div_le_div_of_nonneg_left (norm_nonneg inst.S) hg' hg) le_rfl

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

/-- An `IncGDDSolver` reduces to a `GDDSolver` when wrapped against an `(S, r)` instance sampler;
on fixed-margin distributions, solving `GDD^φ_γ` on valid `(L, S, r)` instances solves `IncGDD_g`
for `0 < g`, transferring `IncGDD` `SuccWithin` hardness to `GDD`. -/
theorem gddGame_succWithin_of_incGDD {E Resource : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : Submodule ℤ E → ℝ} {γ g : ℝ}
    {sampleIncGDD : ℕ → PMF (IncGDDInstance E)}
    {SourceWithin TargetWithin : ℕ → Resource → IncGDDSolver E → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hg : 0 < g)
    (hval : ∀ κ inst, inst ∈ (sampleIncGDD κ).support →
      IncGDD.IsValidInstance φ γ inst.L inst.S inst.r)
    (hInc : Game.SuccWithin (incGDDGame g sampleIncGDD) SourceWithin ε)
    (hsub : ∀ κ r solver, TargetWithin κ r solver → SourceWithin κ r solver) :
    Game.SuccWithin
      (fun solver κ => (sampleIncGDD κ).bind fun inst =>
        (solver κ inst.L inst.S inst.t inst.r).map fun x =>
          @decide (GDD.IsSolution φ γ inst.L inst.t x) (Classical.propDecidable _))
      TargetWithin ε := by
  intro κ r solver hW
  refine le_trans ?_ (hInc κ r solver (hsub κ r solver hW))
  dsimp only
  refine succProbability_bind_le_of_imp (sampleIncGDD κ)
    (fun inst => solver κ inst.L inst.S inst.t inst.r) _ _ ?_
  intro inst hinst x _ hx
  exact incGDD_isSolution_of_gdd (hval κ inst hinst) hg hx

end Transfers

section StandardLatticeRefutations

/-- The standard integer lattice `ℤ^{n+1}` in `Fin (n + 1) → ℝ` with supremum norm. -/
noncomputable abbrev stdSupLattice (n : ℕ) : Submodule ℤ (Fin (n + 1) → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin (n + 1))))

/-- Rank of `stdSupLattice n` over `ℤ` is `n + 1`. -/
theorem finrank_stdSupLattice (n : ℕ) : finrank ℤ (stdSupLattice n) = n + 1 := by
  let b : Basis (Fin (n + 1)) ℤ (stdSupLattice n) :=
    Basis.span ((Pi.basisFun ℝ (Fin (n + 1))).linearIndependent.restrict_scalars' ℤ)
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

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
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  obtain ⟨k, hk⟩ := ((Pi.basisFun ℝ (Fin (n + 1))).mem_span_iff_repr_mem ℤ v).1 hv i
  simp only [Pi.basisFun_repr, algebraMap_int_eq, eq_intCast] at hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp_all
  calc (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    _ = ‖v i‖ := by rw [hk, Real.norm_eq_abs]
    _ ≤ ‖v‖ := norm_le_pi_norm v i

/-- Coordinatewise nearest-integer rounding in `Fin (n + 1) → ℝ`. -/
noncomputable def roundVecSup (n : ℕ) (t : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => (round (t i) : ℝ)

/-- Every rounded vector lies in `stdSupLattice n`. -/
theorem roundVecSup_mem_stdSupLattice (n : ℕ) (t : Fin (n + 1) → ℝ) :
    roundVecSup n t ∈ stdSupLattice n := by
  have heq : roundVecSup n t =
      ∑ i : Fin (n + 1), round (t i) • (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) := by
    ext j
    simp [roundVecSup, zsmul_eq_mul, Pi.single_apply]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (single_mem_stdSupLattice n i)

/-- Nearest-integer rounding stays within supremum distance `1 / 2` of any target `t`. -/
theorem norm_roundVecSup_sub_le (n : ℕ) (t : Fin (n + 1) → ℝ) :
    ‖roundVecSup n t - t‖ ≤ 1 / 2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, roundVecSup]
  simpa [abs_sub_comm] using abs_sub_round (t i)

/-- Coordinatewise-rounding `GDD` solver on `Fin (n + 1) → ℝ`. -/
noncomputable def stdGDDSolver (n : ℕ) : GDDSolver (Fin (n + 1) → ℝ) :=
  fun _ _ t => PMF.pure (roundVecSup n t)

/-- `stdGDDSolver n` achieves exact probability `1` on any `(stdSupLattice n, t)` sampler
whenever `1 / 2 ≤ γ * φ (stdSupLattice n)`. -/
theorem succProbability_gddGame_stdSupLattice {n : ℕ}
    {φ : Submodule ℤ (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ}
    (sampleGDD : ℕ → PMF (Submodule ℤ (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)))
    (κ : ℕ)
    (hL : ∀ L t, (L, t) ∈ (sampleGDD κ).support → L = stdSupLattice n)
    (hbound : (1 / 2 : ℝ) ≤ γ * φ (stdSupLattice n)) :
    Game.succProbability (gddGame φ γ sampleGDD (stdGDDSolver n) κ) = 1 := by
  dsimp only [gddGame]
  refine succProbability_bind_eq_one_of_forall (sampleGDD κ)
    (fun p => stdGDDSolver n κ p.1 p.2) _ ?_
  intro p hp x hx
  have hx' : x = roundVecSup n p.2 := by simpa [stdGDDSolver] using hx
  subst hx'
  rw [hL p.1 p.2 hp]
  exact ⟨roundVecSup_mem_stdSupLattice n p.2, (norm_roundVecSup_sub_le n p.2).trans hbound⟩

/-- Exact `GDD` refutation over arbitrary `{Within}` on `stdSupLattice n`. -/
theorem not_gddGame_succWithin_stdSupLattice {Resource : Type*} {n : ℕ}
    {φ : Submodule ℤ (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ}
    {sampleGDD : ℕ → PMF (Submodule ℤ (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))}
    (Within : ℕ → Resource → GDDSolver (Fin (n + 1) → ℝ) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ : ℕ} {r : Resource}
    (hL : ∀ L t, (L, t) ∈ (sampleGDD κ).support → L = stdSupLattice n)
    (hbound : (1 / 2 : ℝ) ≤ γ * φ (stdSupLattice n))
    (hA : Within κ r (stdGDDSolver n)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (gddGame φ γ sampleGDD) Within ε := by
  intro hsec
  have h1 : (1 : ℝ≥0) ≤ ε κ r := by
    calc (1 : ℝ≥0) = Game.succProbability (gddGame φ γ sampleGDD (stdGDDSolver n) κ) :=
          (succProbability_gddGame_stdSupLattice sampleGDD κ hL hbound).symm
      _ ≤ ε κ r := hsec κ r (stdGDDSolver n) hA
  exact not_le_of_gt hε h1

/-- Standard-basis `GIVP` solver outputting the canonical basis of `stdSupLattice n` whenever the
input lattice has rank `n + 1`. -/
noncomputable def stdGIVPSolver (n : ℕ) : GIVPSolver (Fin (n + 1) → ℝ) :=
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
  refine ⟨(Pi.basisFun ℝ (Fin (n + 1))).linearIndependent.comp _ (Fin.cast_injective _),
    fun i => Submodule.subset_span ⟨_, rfl⟩, fun i => ?_⟩
  simpa [Pi.norm_single] using hbound

/-- Exact `GIVP` refutation over arbitrary `{Within}` on `stdSupLattice n`. -/
theorem not_givpGame_succWithin_stdSupLattice {Resource : Type*} {n : ℕ}
    {φ : Submodule ℤ (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ}
    (Within : ℕ → Resource → GIVPSolver (Fin (n + 1) → ℝ) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ : ℕ} {r : Resource}
    (hbound : (1 : ℝ) ≤ γ * φ (stdSupLattice n))
    (hA : Within κ r (stdGIVPSolver n)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (givpGame φ γ (fun _ => PMF.pure (stdSupLattice n))) Within ε := by
  intro hsec
  have h1 : (1 : ℝ≥0) ≤ ε κ r := by
    calc (1 : ℝ≥0) = Game.succProbability
          (givpGame φ γ (fun _ => PMF.pure (stdSupLattice n)) (stdGIVPSolver n) κ) :=
          (succProbability_givpGame_stdSupLattice κ hbound).symm
      _ ≤ ε κ r := hsec κ r (stdGIVPSolver n) hA
  exact not_le_of_gt hε h1

/-- Basis-revealing `GIVP` solver receiving `(L, B)` and returning the revealed basis `B`. -/
abbrev RevealedGIVPSolver (E : Type*) [AddCommGroup E] : Type _ :=
  ℕ → (p : Σ L : Submodule ℤ E, Fin (finrank ℤ L) → E) → PMF (Fin (finrank ℤ p.1) → E)

/-- Basis-revealing `GIVP^φ_γ` game on a sampler of lattice-basis pairs `(L, B)`. -/
noncomputable def revealedGIVPGame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (samplePair : ℕ → PMF (Σ L : Submodule ℤ E, Fin (finrank ℤ L) → E))
    (solver : RevealedGIVPSolver E) (κ : ℕ) : Game :=
  (samplePair κ).bind fun p => (solver κ p).map fun v =>
    @decide (GIVP.IsSolution φ γ p.1 v) (Classical.propDecidable _)

/-- Trivial basis-echoing solver returning `p.2` verbatim. -/
noncomputable def revealBasisSolver (E : Type*) [AddCommGroup E] : RevealedGIVPSolver E :=
  fun _ p => PMF.pure p.2

/-- Whenever the revealed pair `(L, B)` solves `GIVP^φ_γ`, `revealBasisSolver` succeeds with
probability `1`. -/
theorem succProbability_revealedGIVPGame_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : Submodule ℤ E → ℝ} {γ : ℝ}
    (samplePair : ℕ → PMF (Σ L : Submodule ℤ E, Fin (finrank ℤ L) → E)) (κ : ℕ)
    (hsol : ∀ p ∈ (samplePair κ).support, GIVP.IsSolution φ γ p.1 p.2) :
    Game.succProbability (revealedGIVPGame φ γ samplePair (revealBasisSolver E) κ) = 1 := by
  dsimp only [revealedGIVPGame]
  refine succProbability_bind_eq_one_of_forall (samplePair κ)
    (fun p => revealBasisSolver E κ p) _ ?_
  intro p hp v hv
  have hveq : v = p.2 := by simpa [revealBasisSolver] using hv
  rw [hveq]
  exact hsol p hp

/-- Basis-revealing `GIVP` refutation over arbitrary `{Within}` for any ambient space `E`. -/
theorem not_revealedGIVPGame_succWithin {E Resource : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : Submodule ℤ E → ℝ} {γ : ℝ}
    {samplePair : ℕ → PMF (Σ L : Submodule ℤ E, Fin (finrank ℤ L) → E)}
    (Within : ℕ → Resource → RevealedGIVPSolver E → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ : ℕ} {r : Resource}
    (hsol : ∀ p ∈ (samplePair κ).support, GIVP.IsSolution φ γ p.1 p.2)
    (hA : Within κ r (revealBasisSolver E)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (revealedGIVPGame φ γ samplePair) Within ε := by
  intro hsec
  have h1 : (1 : ℝ≥0) ≤ ε κ r := by
    calc (1 : ℝ≥0) = Game.succProbability
          (revealedGIVPGame φ γ samplePair (revealBasisSolver E) κ) :=
          (succProbability_revealedGIVPGame_eq_one samplePair κ hsol).symm
      _ ≤ ε κ r := hsec κ r (revealBasisSolver E) hA
  exact not_le_of_gt hε h1

/-- Coordinatewise-rounding `IncGDD` solver on `Fin (n + 1) → ℝ`. -/
noncomputable def stdIncGDDSolver (n : ℕ) : IncGDDSolver (Fin (n + 1) → ℝ) :=
  fun _ _ _ t _ => PMF.pure (roundVecSup n t)

/-- `stdIncGDDSolver n` solves `IncGDD` with probability `1` on any sampler supported on
`stdSupLattice n` with `0 < g` and `1 / 2 ≤ inst.r`. -/
theorem succProbability_incGDDGame_stdSupLattice {n : ℕ} {g : ℝ}
    (sampleIncGDD : ℕ → PMF (IncGDDInstance (Fin (n + 1) → ℝ))) (κ : ℕ)
    (hg : 0 < g)
    (hinst : ∀ inst ∈ (sampleIncGDD κ).support,
      inst.L = stdSupLattice n ∧ (1 / 2 : ℝ) ≤ inst.r) :
    Game.succProbability (incGDDGame g sampleIncGDD (stdIncGDDSolver n) κ) = 1 := by
  dsimp only [incGDDGame]
  refine succProbability_bind_eq_one_of_forall (sampleIncGDD κ)
    (fun inst => stdIncGDDSolver n κ inst.L inst.S inst.t inst.r) _ ?_
  intro inst hi x hx
  have hxeq : x = roundVecSup n inst.t := by simpa [stdIncGDDSolver] using hx
  subst hxeq
  obtain ⟨hL, hr⟩ := hinst inst hi
  refine ⟨hL ▸ roundVecSup_mem_stdSupLattice n inst.t, ?_⟩
  have hdiv : 0 ≤ ‖inst.S‖ / g := div_nonneg (norm_nonneg _) hg.le
  linarith [norm_roundVecSup_sub_le n inst.t]

/-- Exact `IncGDD` refutation over arbitrary `{Within}` on `stdSupLattice n`. -/
theorem not_incGDDGame_succWithin_stdSupLattice {Resource : Type*} {n : ℕ} {g : ℝ}
    {sampleIncGDD : ℕ → PMF (IncGDDInstance (Fin (n + 1) → ℝ))}
    (Within : ℕ → Resource → IncGDDSolver (Fin (n + 1) → ℝ) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ : ℕ} {r : Resource}
    (hg : 0 < g)
    (hinst : ∀ inst ∈ (sampleIncGDD κ).support,
      inst.L = stdSupLattice n ∧ (1 / 2 : ℝ) ≤ inst.r)
    (hA : Within κ r (stdIncGDDSolver n)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (incGDDGame g sampleIncGDD) Within ε := by
  intro hsec
  have h1 : (1 : ℝ≥0) ≤ ε κ r := by
    calc (1 : ℝ≥0) = Game.succProbability (incGDDGame g sampleIncGDD (stdIncGDDSolver n) κ) :=
          (succProbability_incGDDGame_stdSupLattice sampleIncGDD κ hg hinst).symm
      _ ≤ ε κ r := hsec κ r (stdIncGDDSolver n) hA
  exact not_le_of_gt hε h1

/-- Constant `0` solver for `IncGDD` instances whose target satisfies `‖t‖ ≤ inst.r`. -/
noncomputable def zeroIncGDDSolver (E : Type*) [AddCommGroup E] : IncGDDSolver E :=
  fun _ _ _ _ _ => PMF.pure 0

/-- `zeroIncGDDSolver` succeeds with probability `1` whenever `0 < g` and `‖inst.t‖ ≤ inst.r`
on support. -/
theorem succProbability_incGDDGame_zero {E : Type*} [NormedAddCommGroup E] {g : ℝ}
    (sampleIncGDD : ℕ → PMF (IncGDDInstance E)) (κ : ℕ) (hg : 0 < g)
    (hinst : ∀ inst ∈ (sampleIncGDD κ).support, ‖inst.t‖ ≤ inst.r) :
    Game.succProbability (incGDDGame g sampleIncGDD (zeroIncGDDSolver E) κ) = 1 := by
  dsimp only [incGDDGame]
  refine succProbability_bind_eq_one_of_forall (sampleIncGDD κ)
    (fun inst => zeroIncGDDSolver E κ inst.L inst.S inst.t inst.r) _ ?_
  intro inst hi x hx
  have hxeq : x = 0 := by simpa [zeroIncGDDSolver] using hx
  subst hxeq
  refine ⟨inst.L.zero_mem, ?_⟩
  have hdiv : 0 ≤ ‖inst.S‖ / g := div_nonneg (norm_nonneg _) hg.le
  have h0 : ‖(0 : E) - inst.t‖ = ‖inst.t‖ := by simp
  linarith [hinst inst hi]

end StandardLatticeRefutations

end Cslib.Crypto
