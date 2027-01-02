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
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Resource-Parametric Transfers and Conditional Refutations for `GDD`, `GIVP`, and `IncGDD`

This module defines concrete search-game interfaces and **original resource-parametric
`Game.SuccWithin` transfers and conditional refutations** lifting
`Cslib.Crypto.GDD.IsSolution`, `Cslib.Crypto.GIVP.IsSolution`, and
`Cslib.Crypto.IncGDD.IsSolution` from `CslibFrontier/Crypto/Computational/Lattice/GIVP.lean`
([MicciancioRegev2007], Definitions 2.6, 2.7, and 5.6).

## Framing and scope

* **Resource-parametric transfers, not machine-encoded reductions:**
  `gddGame_succWithin_of_incGDD` proves that marginal `gddGame` success is bounded by
  `incGDDGame` success via `incGDDSolverOfGDD` and `Game.SuccWithin.of_reduction` with
  multiplicative factor `1` and additive error `0`, taking arbitrary caller-supplied `mapRes` and
  `hwithin`. Neither the statement nor the proof fixes a lattice/machine representation or bounds
  runtime or query overhead (cf. `#4088`, `#5285`).
* **Conditional exact-`1` refutations:** `not_gddGame_succWithin_stdSupLattice`,
  `not_givpGame_succWithin_stdSupLattice`, and `not_incGDDGame_succWithin_stdSupLattice` are
  conditioned on a resource hypothesis `hA : Within κ r solver` admitting the displayed
  deterministic solver at `(κ, r)`.

## Lattice domain and parameter conventions relative to `[MicciancioRegev2007]`

* **Full-rank discrete lattice promise on the sampler domain (`IsValidLattice`, `ValidGDDSampler`,
  `ValidGIVPSampler`, `ValidIncGDDSampler`):** Following [MicciancioRegev2007] §2 footnote 7, every
  game requires `IsValidLattice`, enforcing `DiscreteTopology L`, full real span
  `Submodule.span ℝ (L : Set E) = ⊤` (matching Mathlib's `IsZLattice ℝ L`), `Module.Finite ℤ L`, and
  `0 < finrank ℤ L` (`Module.Free ℤ L` follows automatically from `finite` and `ℤ`-torsion-freeness
  via `Module.free_of_finite_type_torsion_free'`). This excludes dense submodules (`⊤ ⊂ ℝ`),
  rank-`0` submodules, and partial-rank submodules (such as `ℤ × {0} ⊂ ℝ²`) whose real span omits
  valid targets `t : E`. Validity is enforced on the sampler and parameter types
  (`ValidGDDSampler`, `ValidGIVPSampler`, `ValidIncGDDSampler`, and `g : { g : ℝ // 0 < g }`)
  rather than conjoined inside the solver win condition, preserving promise polarity: invalid
  samplers or `g ≤ 0` can neither vacuously satisfy `Game.SuccWithin ... (fun _ _ => 0)` nor yield
  spurious `succProbability = 1` refutations.
* **Ambient space, norm, absent basis encoding, and real parameters:** Unlike
  [MicciancioRegev2007] Definitions 2.6, 2.7, and 5.6 (lattices in `ℝⁿ` with Euclidean `ℓ₂` norm
  represented by concrete basis matrices), games parameterize over any real normed vector space
  `[NormedAddCommGroup E] [NormedSpace ℝ E]` (witnessed on `Fin (n + 1) → ℝ` with the `Pi`
  supremum norm), receive `L : Submodule ℤ E` directly without fixing a basis encoding, accept
  real `γ : ℝ`, enforce `r > γ · φ(L)` on the sampler domain via `ValidIncGDDSampler` and
  `IncGDD.IsValidInstance`, and in `incGDDGame` enforce `0 < g` on the parameter type
  `{ g : ℝ // 0 < g }` (excluding `g ≤ 0`, avoiding Lean's `‖S‖ / 0 = 0` junk value in
  `IncGDD.IsSolution 0` where the condition would otherwise collapse to `x ∈ L ∧ ‖x - t‖ ≤ r`).

## Main definitions

* `Cslib.Crypto.IsValidLattice`, `Cslib.Crypto.GDDInstance`, `Cslib.Crypto.IncGDDInstance`:
  full-rank discrete lattice promise and challenge records (`IncGDDInstance.toGDDInstance`).
* `Cslib.Crypto.ValidGDDSampler`, `Cslib.Crypto.ValidGIVPSampler`,
  `Cslib.Crypto.ValidGIVPSampler.pure`, `Cslib.Crypto.ValidIncGDDSampler`,
  `Cslib.Crypto.ValidIncGDDSampler.toGDD`: domain-validated challenge samplers enforcing
  `IsValidLattice` (and `IncGDD.IsValidInstance` for `IncGDD`) on every supported instance.
* `Cslib.Crypto.GDDSolver`, `Cslib.Crypto.GIVPSolver`, `Cslib.Crypto.IncGDDSolver`: solver
  interfaces.
* `Cslib.Crypto.gddGame`, `Cslib.Crypto.givpGame`, `Cslib.Crypto.incGDDGame`,
  `Cslib.Crypto.incGDDSolverOfGDD`: concrete lattice search games and solver lift.
* `Cslib.Crypto.stdSupLattice`, `Cslib.Crypto.roundVecSup`, `Cslib.Crypto.stdGDDSolver`,
  `Cslib.Crypto.stdGIVPSolver`, `Cslib.Crypto.zeroIncGDDSolver`: standard-lattice witness and
  concrete attack solvers (with `incGDDSolverOfGDD (stdGDDSolver n)` serving as the lifted
  incremental rounding solver).

## Main results

* `Cslib.Crypto.ValidGDDSampler.not_mem_support_of_not_valid`,
  `Cslib.Crypto.ValidGIVPSampler.not_mem_support_of_not_valid`: domain-exclusion lemmas certifying
  that invalid lattices cannot lie in the support of validated `GDD` or `GIVP` samplers.
* `Cslib.Crypto.gddGame_succWithin_mono`, `Cslib.Crypto.gddGame_succWithin_of_param_le`,
  `Cslib.Crypto.givpGame_succWithin_mono`, `Cslib.Crypto.givpGame_succWithin_of_param_le`,
  `Cslib.Crypto.incGDDGame_succWithin_mono_g`, `Cslib.Crypto.gddGame_succWithin_of_incGDD`:
  resource-parametric `Game.SuccWithin` monotonicity, parameter-scaling, and `IncGDD`-to-`GDD`
  transfers.
* `Cslib.Crypto.isValidLattice_stdSupLattice`,
  `Cslib.Crypto.not_gddGame_succWithin_stdSupLattice`,
  `Cslib.Crypto.not_givpGame_succWithin_stdSupLattice`,
  `Cslib.Crypto.not_incGDDGame_succWithin_stdSupLattice`,
  `Cslib.Crypto.succProbability_incGDDGame_zero`: exact probability-`1` solvers and conditional
  refutations.

## References

* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], §2 footnote 7 and Definitions 2.6, 2.7, and 5.6.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.Game Module
open scoped NNReal

section Games

/-- Full-rank discrete positive-rank lattice promise for `L : Submodule ℤ E` inside a real normed
space `E`: `L` carries the discrete subspace topology, spans all of `E` over `ℝ` (corresponding to
Mathlib's `IsZLattice ℝ L` and [MicciancioRegev2007] §2 footnote 7's full-rank restriction), is
finitely generated over `ℤ` (hence automatically `ℤ`-free via
`Module.free_of_finite_type_torsion_free'`), and has `0 < finrank ℤ L`. This excludes dense
submodules (`⊤ ⊂ ℝ`), rank-`0` submodules, and proper-subspace lattices (such as
`ℤ × {0} ⊂ ℝ²`). -/
structure IsValidLattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) : Prop where
  /-- Subspace topology on `L` is discrete. -/
  discrete : DiscreteTopology L
  /-- `L` spans the ambient space `E` over `ℝ`. -/
  span_top : Submodule.span ℝ (L : Set E) = ⊤
  /-- `L` is finitely generated over `ℤ`. -/
  finite : Module.Finite ℤ L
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

/-- Forget the candidate family `S` and radius `r` to obtain the underlying `GDD` challenge
`(L, t)`. -/
@[expose] def IncGDDInstance.toGDDInstance {E : Type*} [AddCommGroup E]
    (inst : IncGDDInstance E) : GDDInstance E :=
  ⟨inst.L, inst.t⟩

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

/-- Domain-validated `GDD` challenge sampler: every `(L, t)` in the support at every security
parameter `κ` satisfies `IsValidLattice L`. -/
structure ValidGDDSampler (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Distribution over `GDDInstance E` indexed by security parameter `κ`. -/
  sample : ℕ → PMF (GDDInstance E)
  /-- Every supported challenge lattice satisfies the full-rank discrete lattice promise. -/
  valid_lattice : ∀ κ inst, inst ∈ (sample κ).support → IsValidLattice inst.L

/-- No challenge with an invalid lattice can lie in the support of a `ValidGDDSampler`. -/
theorem ValidGDDSampler.not_mem_support_of_not_valid {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (sampleGDD : ValidGDDSampler E) {κ : ℕ} {inst : GDDInstance E}
    (hbad : ¬ IsValidLattice inst.L) : inst ∉ (sampleGDD.sample κ).support :=
  fun hmem => hbad (sampleGDD.valid_lattice κ inst hmem)

/-- Domain-validated `GIVP` lattice sampler: every lattice `L` in the support at every security
parameter `κ` satisfies `IsValidLattice L`. -/
structure ValidGIVPSampler (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Distribution over lattices `L : Submodule ℤ E` indexed by security parameter `κ`. -/
  sample : ℕ → PMF (Submodule ℤ E)
  /-- Every supported lattice satisfies the full-rank discrete lattice promise. -/
  valid_lattice : ∀ κ L, L ∈ (sample κ).support → IsValidLattice L

/-- No invalid lattice can lie in the support of a `ValidGIVPSampler`. -/
theorem ValidGIVPSampler.not_mem_support_of_not_valid {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (sampleL : ValidGIVPSampler E) {κ : ℕ} {L : Submodule ℤ E}
    (hbad : ¬ IsValidLattice L) : L ∉ (sampleL.sample κ).support :=
  fun hmem => hbad (sampleL.valid_lattice κ L hmem)

/-- Constant `ValidGIVPSampler` emitting a single validated lattice `L` at every security
parameter. -/
@[expose] noncomputable def ValidGIVPSampler.pure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Submodule ℤ E) (hL : IsValidLattice L) : ValidGIVPSampler E where
  sample _ := PMF.pure L
  valid_lattice _ _ hL' := ((PMF.mem_support_pure_iff _ _).mp hL').symm ▸ hL

/-- Domain-validated `IncGDD^φ_γ` instance sampler: every `(L, S, t, r)` in the support at every
security parameter `κ` satisfies both `IsValidLattice L` and `IncGDD.IsValidInstance φ γ L S r`. -/
structure ValidIncGDDSampler {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ) where
  /-- Distribution over `IncGDDInstance E` indexed by security parameter `κ`. -/
  sample : ℕ → PMF (IncGDDInstance E)
  /-- Every supported instance lattice satisfies the full-rank discrete lattice promise. -/
  valid_lattice : ∀ κ inst, inst ∈ (sample κ).support → IsValidLattice inst.L
  /-- Every supported instance satisfies `IncGDD.IsValidInstance φ γ`. -/
  valid_instance : ∀ κ inst, inst ∈ (sample κ).support →
    IncGDD.IsValidInstance φ γ inst.L inst.S inst.r

/-- Marginalize a `ValidIncGDDSampler` onto `(L, t)` challenges via
`IncGDDInstance.toGDDInstance`, preserving the `IsValidLattice` domain invariant. -/
@[expose] noncomputable def ValidIncGDDSampler.toGDD {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : Submodule ℤ E → ℝ} {γ : ℝ} (S : ValidIncGDDSampler φ γ) :
    ValidGDDSampler E where
  sample κ := (S.sample κ).map IncGDDInstance.toGDDInstance
  valid_lattice κ _ hinst :=
    let ⟨i, hi, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hinst
    heq ▸ S.valid_lattice κ i hi

/-- Concrete `GDD^φ_γ` success game against a domain-validated challenge sampler `sampleGDD` in
ambient real normed space `E` (without basis encoding): `sampleGDD` enforces `IsValidLattice` on
its support, and the solver win condition is purely `GDD.IsSolution`. -/
@[expose] noncomputable def gddGame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (sampleGDD : ValidGDDSampler E)
    (solver : GDDSolver E) (κ : ℕ) : Game :=
  (sampleGDD.sample κ).bind fun inst => (solver κ inst).map fun x =>
    @decide (GDD.IsSolution φ γ inst.L inst.t x) (Classical.propDecidable _)

/-- Concrete `GIVP^φ_γ` success game against a domain-validated lattice sampler `sampleL` in
ambient real normed space `E` (without basis encoding): `sampleL` enforces `IsValidLattice` on its
support, and the solver win condition is purely `GIVP.IsSolution`. -/
@[expose] noncomputable def givpGame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (sampleL : ValidGIVPSampler E)
    (solver : GIVPSolver E) (κ : ℕ) : Game :=
  (sampleL.sample κ).bind fun L => (solver κ L).map fun v =>
    @decide (GIVP.IsSolution φ γ L v) (Classical.propDecidable _)

/-- Concrete `IncGDD^φ_{γ, g}` success game against a domain-validated instance sampler
`sampleIncGDD` and strictly positive denominator `g : { g : ℝ // 0 < g }` in ambient real normed
space `E`: `sampleIncGDD` enforces `IsValidLattice inst.L` and
`IncGDD.IsValidInstance φ γ inst.L inst.S inst.r` on its support, `g.property` excludes `g ≤ 0`
(preventing Lean's `‖S‖ / 0 = 0` collapse), and the solver win condition is purely
`IncGDD.IsSolution`. -/
@[expose] noncomputable def incGDDGame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ) (g : { g : ℝ // 0 < g })
    (sampleIncGDD : ValidIncGDDSampler φ γ)
    (solver : IncGDDSolver E) (κ : ℕ) : Game :=
  (sampleIncGDD.sample κ).bind fun inst => (solver κ inst).map fun x =>
    @decide (IncGDD.IsSolution g.val inst.L inst.S inst.t inst.r x) (Classical.propDecidable _)

end Games

section Transfers

/-- Resource-parametric monotonicity of `Game.SuccWithin` for `GDD^φ_γ`: hardening at larger `γ'`
implies hardening at smaller `γ` whenever `0 ≤ φ inst.L` on supported instances. -/
theorem gddGame_succWithin_mono {E Resource : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Submodule ℤ E → ℝ} {γ γ' : ℝ} {sampleGDD : ValidGDDSampler E}
    {Within : ℕ → Resource → GDDSolver E → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hγ : γ ≤ γ')
    (hφ : ∀ κ inst, inst ∈ (sampleGDD.sample κ).support → 0 ≤ φ inst.L)
    (h : Game.SuccWithin (gddGame φ γ' sampleGDD) Within ε) :
    Game.SuccWithin (gddGame φ γ sampleGDD) Within ε := by
  intro κ r solver hW
  refine le_trans ?_ (h κ r solver hW)
  dsimp only [gddGame]
  refine succProbability_bind_le_of_imp (sampleGDD.sample κ) (solver κ) _ _ ?_
  intro inst hinst _ _ hx
  exact hx.mono (hφ κ inst hinst) hγ

/-- Resource-parametric parameter-scaling `Game.SuccWithin` transfer for `GDD`: if
`φ inst.L ≤ c * ψ inst.L` on supported instances and `0 ≤ γ`, hardness of `GDD^ψ_{γ * c}` implies
hardness of `GDD^φ_γ`. -/
theorem gddGame_succWithin_of_param_le {E Resource : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ ψ : Submodule ℤ E → ℝ} {γ c : ℝ} {sampleGDD : ValidGDDSampler E}
    {Within : ℕ → Resource → GDDSolver E → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hγ : 0 ≤ γ)
    (hφψ : ∀ κ inst, inst ∈ (sampleGDD.sample κ).support → φ inst.L ≤ c * ψ inst.L)
    (h : Game.SuccWithin (gddGame ψ (γ * c) sampleGDD) Within ε) :
    Game.SuccWithin (gddGame φ γ sampleGDD) Within ε := by
  intro κ r solver hW
  refine le_trans ?_ (h κ r solver hW)
  dsimp only [gddGame]
  refine succProbability_bind_le_of_imp (sampleGDD.sample κ) (solver κ) _ _ ?_
  intro inst hinst _ _ hx
  refine ⟨hx.mem, hx.dist_le.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hφψ κ inst hinst) hγ

/-- Resource-parametric monotonicity of `Game.SuccWithin` for `GIVP^φ_γ` in `γ`. -/
theorem givpGame_succWithin_mono {E Resource : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Submodule ℤ E → ℝ} {γ γ' : ℝ} {sampleL : ValidGIVPSampler E}
    {Within : ℕ → Resource → GIVPSolver E → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hγ : γ ≤ γ')
    (hφ : ∀ κ L, L ∈ (sampleL.sample κ).support → 0 ≤ φ L)
    (h : Game.SuccWithin (givpGame φ γ' sampleL) Within ε) :
    Game.SuccWithin (givpGame φ γ sampleL) Within ε := by
  intro κ r solver hW
  refine le_trans ?_ (h κ r solver hW)
  dsimp only [givpGame]
  refine succProbability_bind_le_of_imp (sampleL.sample κ) (solver κ) _ _ ?_
  intro L hL _ _ hv
  exact hv.mono (hφ κ L hL) hγ

/-- Resource-parametric parameter-scaling `Game.SuccWithin` transfer for `GIVP` via
`GIVP.IsSolution.of_param_le`. -/
theorem givpGame_succWithin_of_param_le {E Resource : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ ψ : Submodule ℤ E → ℝ} {γ c : ℝ} {sampleL : ValidGIVPSampler E}
    {Within : ℕ → Resource → GIVPSolver E → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hγ : 0 ≤ γ)
    (hφψ : ∀ κ L, L ∈ (sampleL.sample κ).support → φ L ≤ c * ψ L)
    (h : Game.SuccWithin (givpGame ψ (γ * c) sampleL) Within ε) :
    Game.SuccWithin (givpGame φ γ sampleL) Within ε := by
  intro κ r solver hW
  refine le_trans ?_ (h κ r solver hW)
  dsimp only [givpGame]
  refine succProbability_bind_le_of_imp (sampleL.sample κ) (solver κ) _ _ ?_
  intro L hL _ _ hv
  exact hv.of_param_le hγ (hφψ κ L hL)

/-- Decreasing `g` relaxes `IncGDD` (`‖S‖ / g + r` grows when `0 < g' ≤ g`), preserving
`IncGDD.IsSolution`. -/
private theorem incGDD_isSolution_mono_g {E : Type*} [NormedAddCommGroup E]
    {g g' : ℝ} {L : Submodule ℤ E} {S : Fin (finrank ℤ L) → E} {t : E}
    {x₀ : E} {r₀ : ℝ}
    (hx : IncGDD.IsSolution g L S t r₀ x₀) (hg' : 0 < g') (hg : g' ≤ g) :
    IncGDD.IsSolution g' L S t r₀ x₀ := by
  refine ⟨hx.mem, hx.dist_le.trans ?_⟩
  exact add_le_add (div_le_div_of_nonneg_left (norm_nonneg S) hg' hg) le_rfl

/-- Resource-parametric `Game.SuccWithin` monotonicity for `IncGDD` in `g`: hardness of `IncGDD`
with smaller positive denominator `g'` implies hardness with larger denominator `g'.val ≤ g.val`. -/
theorem incGDDGame_succWithin_mono_g {E Resource : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Submodule ℤ E → ℝ} {γ : ℝ} {g g' : { g : ℝ // 0 < g }}
    {sampleIncGDD : ValidIncGDDSampler φ γ}
    {Within : ℕ → Resource → IncGDDSolver E → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hg : g'.val ≤ g.val)
    (h : Game.SuccWithin (incGDDGame φ γ g' sampleIncGDD) Within ε) :
    Game.SuccWithin (incGDDGame φ γ g sampleIncGDD) Within ε := by
  intro κ r solver hW
  refine le_trans ?_ (h κ r solver hW)
  dsimp only [incGDDGame]
  refine succProbability_bind_le_of_imp (sampleIncGDD.sample κ) (solver κ) _ _ ?_
  intro inst _ _ _ hx
  exact incGDD_isSolution_mono_g hx g'.property hg

/-- Every `GDD^φ_γ` solution also solves `IncGDD` on valid instances with `r > γ * φ L` and
`0 < g`. -/
private theorem incGDD_isSolution_of_gdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

/-- Resource-parametric conditional transfer step from `IncGDD^φ_{γ, g}` to `GDD^φ_γ` on the
`(L, t)` marginal `sampleIncGDD.toGDD`: lifting a `GDDSolver` via `incGDDSolverOfGDD` bounds
target `gddGame` success by `1 * ε κ (mapRes κ res) + 0` via `Game.SuccWithin.of_reduction`.
Because `mapRes` and the solver admissibility bridge `hwithin` are supplied abstractly as
hypotheses, neither the statement nor the proof fixes a machine encoding or accounts for runtime or
query overhead (`#5285`). -/
theorem gddGame_succWithin_of_incGDD {E SourceResource TargetResource : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Submodule ℤ E → ℝ} {γ : ℝ}
    {g : { g : ℝ // 0 < g }} {sampleIncGDD : ValidIncGDDSampler φ γ}
    {WithinInc : ℕ → SourceResource → IncGDDSolver E → Prop}
    {WithinGDD : ℕ → TargetResource → GDDSolver E → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hInc : Game.SuccWithin (incGDDGame φ γ g sampleIncGDD) WithinInc ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ κ res solver, WithinGDD κ res solver →
      WithinInc κ (mapRes κ res) (incGDDSolverOfGDD solver)) :
    Game.SuccWithin (gddGame φ γ sampleIncGDD.toGDD) WithinGDD
      (fun κ res => ε κ (mapRes κ res)) := by
  simpa only [one_mul, add_zero] using
    Game.SuccWithin.of_reduction hInc incGDDSolverOfGDD mapRes (fun _ _ => 1) (fun _ _ => 0)
      hwithin fun κ _ solver _ => by
        simp only [gddGame, incGDDGame, ValidIncGDDSampler.toGDD, incGDDSolverOfGDD, one_mul,
          add_zero]
        simpa [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind,
          IncGDDInstance.toGDDInstance] using
          succProbability_bind_le_of_imp (sampleIncGDD.sample κ)
            (fun inst => solver κ ⟨inst.L, inst.t⟩) _ _ fun inst hinst _ _ hx =>
            incGDD_isSolution_of_gdd (sampleIncGDD.valid_instance κ inst hinst) g.property hx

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

/-- `stdSupLattice n` satisfies `IsValidLattice`, reusing Mathlib's
`ZSpan.discreteTopology_pi_basisFun` and `ZSpan.span_top`. -/
theorem isValidLattice_stdSupLattice (n : ℕ) : IsValidLattice (stdSupLattice n) := by
  let b : Basis (Fin (n + 1)) ℤ (stdSupLattice n) :=
    Basis.span ((Pi.basisFun ℝ (Fin (n + 1))).linearIndependent.restrict_scalars' ℤ)
  refine ⟨ZSpan.discreteTopology_pi_basisFun, ZSpan.span_top (Pi.basisFun ℝ (Fin (n + 1))),
    Module.Finite.of_basis b, ?_⟩
  rw [finrank_stdSupLattice]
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
    (sampleGDD : ValidGDDSampler (Fin (n + 1) → ℝ))
    (κ : ℕ)
    (hL : ∀ inst ∈ (sampleGDD.sample κ).support, inst.L = stdSupLattice n)
    (hbound : (1 / 2 : ℝ) ≤ γ * φ (stdSupLattice n)) :
    Game.succProbability (gddGame φ γ sampleGDD (stdGDDSolver n) κ) = 1 := by
  dsimp only [gddGame]
  refine succProbability_bind_eq_one_of_forall (sampleGDD.sample κ) (stdGDDSolver n κ) _ ?_
  intro inst hinst x hx
  have hx' : x = roundVecSup n inst.t := by simpa [stdGDDSolver] using hx
  subst hx'
  rw [hL inst hinst]
  exact ⟨roundVecSup_mem_stdSupLattice n inst.t, (norm_roundVecSup_sub_le n inst.t).trans hbound⟩

/-- Conditional `GDD` refutation on `stdSupLattice n`: whenever `Within κ r` admits
`stdGDDSolver n`, no `Game.SuccWithin` bound with `ε κ r < 1` can hold. -/
theorem not_gddGame_succWithin_stdSupLattice {Resource : Type*} {n : ℕ}
    {φ : Submodule ℤ (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ}
    {sampleGDD : ValidGDDSampler (Fin (n + 1) → ℝ)}
    (Within : ℕ → Resource → GDDSolver (Fin (n + 1) → ℝ) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ : ℕ} {r : Resource}
    (hL : ∀ inst ∈ (sampleGDD.sample κ).support, inst.L = stdSupLattice n)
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
      (givpGame φ γ (ValidGIVPSampler.pure (stdSupLattice n) (isValidLattice_stdSupLattice n))
        (stdGIVPSolver n) κ) = 1 := by
  dsimp only [givpGame, ValidGIVPSampler.pure]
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

/-- Conditional `GIVP` refutation on `stdSupLattice n`: whenever `Within κ r` admits
`stdGIVPSolver n`, no `Game.SuccWithin` bound with `ε κ r < 1` can hold. -/
theorem not_givpGame_succWithin_stdSupLattice {Resource : Type*} {n : ℕ}
    {φ : Submodule ℤ (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ}
    (Within : ℕ → Resource → GIVPSolver (Fin (n + 1) → ℝ) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ : ℕ} {r : Resource}
    (hbound : (1 : ℝ) ≤ γ * φ (stdSupLattice n))
    (hA : Within κ r (stdGIVPSolver n)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin
        (givpGame φ γ (ValidGIVPSampler.pure (stdSupLattice n) (isValidLattice_stdSupLattice n)))
        Within ε :=
  not_succWithin_of_eq_one (succProbability_givpGame_stdSupLattice κ hbound) hA hε

/-- Lifting `stdGDDSolver n` via `incGDDSolverOfGDD` solves `IncGDD^φ_{γ, g}` with probability
`1` on any validated instance sampler supported on `stdSupLattice n` with `1 / 2 ≤ inst.r`. -/
theorem succProbability_incGDDGame_stdSupLattice {n : ℕ}
    {φ : Submodule ℤ (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ} {g : { g : ℝ // 0 < g }}
    (sampleIncGDD : ValidIncGDDSampler φ γ) (κ : ℕ)
    (hinst : ∀ inst ∈ (sampleIncGDD.sample κ).support,
      inst.L = stdSupLattice n ∧ (1 / 2 : ℝ) ≤ inst.r) :
    Game.succProbability
      (incGDDGame φ γ g sampleIncGDD (incGDDSolverOfGDD (stdGDDSolver n)) κ) = 1 := by
  dsimp only [incGDDGame]
  refine succProbability_bind_eq_one_of_forall (sampleIncGDD.sample κ)
    (incGDDSolverOfGDD (stdGDDSolver n) κ) _ ?_
  intro inst hi x hx
  have hxeq : x = roundVecSup n inst.t := by
    simpa [incGDDSolverOfGDD, stdGDDSolver, IncGDDInstance.toGDDInstance] using hx
  subst hxeq
  obtain ⟨hL, hr⟩ := hinst inst hi
  refine ⟨hL ▸ roundVecSup_mem_stdSupLattice n inst.t, ?_⟩
  have hdiv : 0 ≤ ‖inst.S‖ / g.val := div_nonneg (norm_nonneg _) g.property.le
  linarith [norm_roundVecSup_sub_le n inst.t]

/-- Conditional `IncGDD` refutation on `stdSupLattice n`: whenever `Within κ r` admits the lifted
rounding solver `incGDDSolverOfGDD (stdGDDSolver n)`, no `Game.SuccWithin` bound with `ε κ r < 1`
can hold. -/
theorem not_incGDDGame_succWithin_stdSupLattice {Resource : Type*} {n : ℕ}
    {φ : Submodule ℤ (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ} {g : { g : ℝ // 0 < g }}
    {sampleIncGDD : ValidIncGDDSampler φ γ}
    (Within : ℕ → Resource → IncGDDSolver (Fin (n + 1) → ℝ) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ : ℕ} {r : Resource}
    (hinst : ∀ inst ∈ (sampleIncGDD.sample κ).support,
      inst.L = stdSupLattice n ∧ (1 / 2 : ℝ) ≤ inst.r)
    (hA : Within κ r (incGDDSolverOfGDD (stdGDDSolver n))) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (incGDDGame φ γ g sampleIncGDD) Within ε :=
  not_succWithin_of_eq_one (succProbability_incGDDGame_stdSupLattice sampleIncGDD κ hinst) hA hε

/-- Constant `0` solver for valid `IncGDD` instances whose target satisfies `‖inst.t‖ ≤ inst.r`. -/
@[expose] noncomputable def zeroIncGDDSolver (E : Type*) [AddCommGroup E] : IncGDDSolver E :=
  fun _ _ => PMF.pure 0

/-- `zeroIncGDDSolver` succeeds with probability `1` on any validated `IncGDD` instance sampler
whose supported targets satisfy `‖inst.t‖ ≤ inst.r`. -/
theorem succProbability_incGDDGame_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Submodule ℤ E → ℝ} {γ : ℝ} {g : { g : ℝ // 0 < g }}
    (sampleIncGDD : ValidIncGDDSampler φ γ) (κ : ℕ)
    (hinst : ∀ inst ∈ (sampleIncGDD.sample κ).support, ‖inst.t‖ ≤ inst.r) :
    Game.succProbability (incGDDGame φ γ g sampleIncGDD (zeroIncGDDSolver E) κ) = 1 := by
  dsimp only [incGDDGame]
  refine succProbability_bind_eq_one_of_forall (sampleIncGDD.sample κ) (zeroIncGDDSolver E κ) _ ?_
  intro inst hi x hx
  have hxeq : x = 0 := by simpa [zeroIncGDDSolver] using hx
  subst hxeq
  have ht := hinst inst hi
  refine ⟨inst.L.zero_mem, ?_⟩
  have hdiv : 0 ≤ ‖inst.S‖ / g.val := div_nonneg (norm_nonneg _) g.property.le
  have h0 : ‖(0 : E) - inst.t‖ = ‖inst.t‖ := by simp
  linarith

end StandardLatticeRefutations

end Cslib.Crypto
