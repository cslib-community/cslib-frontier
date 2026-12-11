/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.VectorField
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.Dynamics
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import Mathlib.Data.Set.Finite.List

/-!
# Continuous-time computation and the classes `CLOG` and `CP`

This module defines the continuous-time dynamical computation model and the logarithmic-time and
polynomial-time classes `CLOG` and `CP` of
[Ben-Hur, Siegelmann, and Fishman, §§4 and 7][BenHurSiegelmannFishman2002].

## Model overview

A `ContinuousTimeSystem enc D β` solves a function `f : α → β` (or decides a language `A : Set α`
via `Turing.MultiTapeTM.indicator A`) on instances encoded by `enc : α ↪ List Bool`:

1. **Polynomial coordinates and uniform elementary vector field.** Each instance `a` has a
   structural size `k = shape a`, polynomially many real state coordinates `dim k > 0`, and
   polynomially many binary-encoded rational input parameters `params a : Fin (paramDim k) → ℚ`.
   The vector field `field k` satisfies `IsElementaryFamily` (fixed finite rational constants,
   uniformly bounded algebraic degree and monomial coefficients, and `NoParamMultiplier`), ruling
   out input-dependent fast-clock multipliers, and obeys the uniformity discipline `D`.
2. **NC initialization.** The rational initial state `init a : Fin (dim k) → ℚ` is bit-computable
   in `D.initClass` (`LogspaceUniformNCAll` for the source's `NC` condition).
3. **ODE flow, forward-invariant attracting region, and readout.** The trajectory `trajectory a`
   solves the autonomous ODE `dγ/dt = evalField (field k) (params a) (γ t)` starting from
   `init a` inside a forward-invariant exponentially attracting region `region a` for the fixed
   point `attractor a`. The output readout map `readout k` is constant with value `f a` on the
   precision neighborhood `Metric.closedBall (attractor a) (precision a)`.
4. **Characteristic-time normalization.** A fixed reference instance `ref : α` has a Hurwitz-stable
   Jacobian at `attractor ref`, fixing the strictly positive characteristic time
   `refCharacteristicTime = τ_ref > 0`. The normalized halting time of `a` is
   `haltingTime / τ_ref`, which is invariant under any global positive scalar rescaling `F ↦ c • F`
   (`normalizedHaltingTime_rescale_invariant`).

## Uniformity variants for `CLOG`

[Ben-Hur, Siegelmann, and Fishman, §7][BenHurSiegelmannFishman2002] suggest `AC⁰` operations as an
example of the stronger uniformity required for logarithmic continuous time, while the
[Complexity Zoo](https://complexityzoo.net/Complexity_Zoo:C#clog) summarizes the requirement as an
`NC¹` formula. Both are formalized explicitly:

* `CLOGAC0` / `FCLOGAC0` use `ac0Discipline` (`LogspaceUniformAC 0` + constant unbounded-sum
  algebraic depth, with `NC` initialization);
* `CLOG` / `FCLOG` use `nc1Discipline` (`LogspaceUniformNC 1` + `O(log k)` fan-in-two algebraic
  depth, with `NC` initialization);
* `CP` / `FCP` use `cpDiscipline` and polynomial normalized halting time.

Logarithmic time is measured against `Real.log (L + 2)` in the encoded input bit-length
`L = (enc a).length`, keeping the logarithm strictly positive (`≥ log 2 > 0`) for all `L : ℕ`.

## Main definitions

* `Cslib.Complexity.ContinuousTime.ContinuousTimeSystem`: a continuous-time dynamical computation
  with uniform elementary vector field, `NC` initialization, attracting region, readout, and
  fixed Hurwitz-stable reference instance.
* `Cslib.Complexity.ContinuousTime.ContinuousTimeSystem.refCharacteristicTime`,
  `normalizedHaltingTime`, `worstCaseNormalizedTime`, `ComputesFun`.
* `Cslib.Complexity.FCTIME`, `Cslib.Complexity.CTIME`: parametric continuous-time classes.
* `Cslib.Complexity.FCLOGAC0`, `Cslib.Complexity.CLOGAC0`: §7 `AC⁰`-uniform logarithmic classes.
* `Cslib.Complexity.FCLOG`, `Cslib.Complexity.CLOG`: `NC¹`-formula logarithmic classes.
* `Cslib.Complexity.FCP`, `Cslib.Complexity.CP`: continuous polynomial-time classes.

## Main results

* `Cslib.Complexity.ContinuousTime.normalizedHaltingTime_rescale_invariant`: exact invariance of
  normalized halting time under positive global scalar rescaling `F ↦ c • F`.
* `Cslib.Complexity.ContinuousTime.ContinuousTimeSystem.ComputesFun.readout_trajectory_eq`:
  after the halting time, the readout of the trajectory equals the target output.
* `Cslib.Complexity.FCTIME_mono`, `Cslib.Complexity.CTIME_mono`: monotonicity in the time bound.
* `Cslib.Complexity.FCLOGAC0_subset_FCLOG`, `Cslib.Complexity.CLOGAC0_subset_CLOG`:
  §7 `AC⁰`-uniform `CLOG` embeds in `NC¹`-formula `CLOG`.
* `Cslib.Complexity.FCLOG_subset_FCP`, `Cslib.Complexity.CLOG_subset_CP`: **`CLOG ⊆ CP`**.

## References

* [A. Ben-Hur, H. T. Siegelmann, S. Fishman, *A Theory of Complexity for Continuous Time Systems*,
  §§4 and 7][BenHurSiegelmannFishman2002]
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits.Boolean Turing.MultiTapeTM

/-- **Scale-invariance of normalized halting time** ([BenHurSiegelmannFishman2002], §4):
rescaling both the trajectory vector field and the reference vector field by the same global
constant `c > 0` leaves the ratio `haltingTime / characteristicTime` unchanged. -/
theorem normalizedHaltingTime_rescale_invariant {d dRef : ℕ}
    {γ : ℝ → (Fin d → ℝ)} {H : Set (Fin d → ℝ)}
    (hne : {T : ℝ | EntersAndStays γ H T}.Nonempty)
    {FRef : (Fin dRef → ℝ) → (Fin dRef → ℝ)} {xRef : Fin dRef → ℝ}
    (hDiff : DifferentiableAt ℝ FRef xRef)
    (hStable : IsHurwitzStable (jacobianMatrix FRef xRef))
    {c : ℝ} (hc : 0 < c) :
    haltingTime (fun t => γ (c * t)) H /
        characteristicTime (jacobianMatrix (fun y => c • FRef y) xRef)
          (by rw [jacobianMatrix_smul hDiff c]; exact hStable.smul hc) =
      haltingTime γ H / characteristicTime (jacobianMatrix FRef xRef) hStable := by
  have hjac : jacobianMatrix (fun y => c • FRef y) xRef = c • jacobianMatrix FRef xRef :=
    jacobianMatrix_smul hDiff c
  have htau :
      characteristicTime (jacobianMatrix (fun y => c • FRef y) xRef)
        (by rw [hjac]; exact hStable.smul hc) =
      characteristicTime (jacobianMatrix FRef xRef) hStable / c := by
    have hcongr :
        characteristicTime (jacobianMatrix (fun y => c • FRef y) xRef)
          (by rw [hjac]; exact hStable.smul hc) =
        characteristicTime (c • jacobianMatrix FRef xRef) (hStable.smul hc) := by
      congr 1
    rw [hcongr, characteristicTime_smul hStable hc]
  rw [haltingTime_rescale hne hc, htau, div_div_div_cancel_right₀ hc.ne']

/-- A continuous-time dynamical system solving a problem on instances `α` (encoded by `enc`)
with outputs in `β`, under uniformity discipline `D` ([BenHurSiegelmannFishman2002], §§4, 7). -/
structure ContinuousTimeSystem {α : Type} (enc : α ↪ List Bool)
    (D : UniformityDiscipline) (β : Type) where
  /-- Structural size `k = shape a` indexing the ODE dimension and formula family. -/
  shape : α → ℕ
  /-- State-space dimension `dim k` (strictly positive, polynomially bounded in `k`). -/
  dim : ℕ → ℕ
  /-- Every state space has at least one coordinate. -/
  dim_pos : ∀ k, 0 < dim k
  /-- State-space dimension grows polynomially in `k`. -/
  dim_poly : PolynomiallyBounded dim
  /-- Number of rational input parameters `paramDim k`. -/
  paramDim : ℕ → ℕ
  /-- Parameter count grows polynomially in `k`. -/
  paramDim_poly : PolynomiallyBounded paramDim
  /-- Binary-encoded rational (or integer) input parameters extracted from `a`. -/
  params : ∀ a, Fin (paramDim (shape a)) → ℚ
  /-- Uniform vector field formula on `dim k` coordinates and `paramDim k` parameters. -/
  field : ∀ k, VectorFieldFormula (dim k) (paramDim k)
  /-- Elementary-formula restriction preventing input-dependent fast-clock multipliers. -/
  elementary : IsElementaryFamily field
  /-- Uniform extraction of `shape a` in unary within `D.paramClass`. -/
  shape_uniform : BitComputableIn D.paramClass enc encUnary shape
  /-- Uniform extraction of the rational parameters `params a` within `D.paramClass`. -/
  params_uniform : BitComputableIn D.paramClass enc encRatList (fun a => List.ofFn (params a))
  /-- Uniform generation of the vector field formula within `D.fieldClass`. -/
  field_uniform : BitComputableIn D.fieldClass encUnary encFieldSpec
    (fun k => ⟨dim k, paramDim k, field k⟩)
  /-- Algebraic formula depth bound required by `D`. -/
  formula_depth : D.HasFormulaDepth field
  /-- Rational initial state `x₀(a)`. -/
  init : ∀ a, Fin (dim (shape a)) → ℚ
  /-- Initialization condition (the source's `NC` condition when `D.initClass` is `NC`). -/
  init_uniform : BitComputableIn D.initClass enc encRatList (fun a => List.ofFn (init a))
  /-- Input-dependent attracting fixed point `x*(a)`. -/
  attractor : ∀ a, Fin (dim (shape a)) → ℝ
  /-- Forward-invariant attracting region `R(a)`. -/
  region : ∀ a, Set (Fin (dim (shape a)) → ℝ)
  /-- Initial state lies inside the attracting region. -/
  init_mem_region : ∀ a, (fun i => (init a i : ℝ)) ∈ region a
  /-- `region a` is forward-invariant and exponentially attracted to `attractor a`. -/
  attracts : ∀ a, AttractsExponentiallyOn (evalField (field (shape a)) (params a))
    (region a) (attractor a)
  /-- Precision radius `ε(a) > 0` defining the halting neighborhood around `attractor a`. -/
  precision : α → ℝ
  /-- Precision radius is strictly positive. -/
  precision_pos : ∀ a, 0 < precision a
  /-- Designated ODE trajectory starting at `init a`. -/
  trajectory : ∀ a, ℝ → (Fin (dim (shape a)) → ℝ)
  /-- `trajectory a` solves the ODE for `field (shape a)` from `init a`. -/
  isTrajectory : ∀ a, IsODETrajectory (evalField (field (shape a)) (params a))
    (fun i => (init a i : ℝ)) (trajectory a)
  /-- Map from phase space to output values `β`. -/
  readout : ∀ k, (Fin (dim k) → ℝ) → β
  /-- Fixed reference instance setting the characteristic time unit `τ_ref`. -/
  ref : α
  /-- Hurwitz stability of the Jacobian at the reference instance's attractor. -/
  refStable : IsHurwitzStable
    (jacobianMatrix (evalField (field (shape ref)) (params ref)) (attractor ref))

namespace ContinuousTimeSystem

variable {α β : Type} {enc : α ↪ List Bool} {D : UniformityDiscipline}

/-- The precision neighborhood `Metric.closedBall (S.attractor a) (S.precision a)`. -/
@[expose] def haltingRegion (S : ContinuousTimeSystem enc D β) (a : α) :
    Set (Fin (S.dim (S.shape a)) → ℝ) :=
  Metric.closedBall (S.attractor a) (S.precision a)

/-- Raw halting time of `S` on instance `a`. -/
@[expose] noncomputable def haltingTimeAt (S : ContinuousTimeSystem enc D β) (a : α) : ℝ :=
  haltingTime (S.trajectory a) (S.haltingRegion a)

/-- The entry-and-stay set for `S.trajectory a` in `S.haltingRegion a` is nonempty on every
instance `a`. -/
theorem nonempty_entersAndStays (S : ContinuousTimeSystem enc D β) (a : α) :
    {T : ℝ | EntersAndStays (S.trajectory a) (S.haltingRegion a) T}.Nonempty :=
  nonempty_entersAndStays_of_convergesExponentially
    ((S.attracts a).exponential _ (S.init_mem_region a) (S.trajectory a) (S.isTrajectory a))
    (S.precision_pos a)

/-- The trajectory enters and stays in the halting region for all `t ≥ S.haltingTimeAt a`. -/
theorem entersAndStays_haltingTimeAt (S : ContinuousTimeSystem enc D β) (a : α) :
    EntersAndStays (S.trajectory a) (S.haltingRegion a) (S.haltingTimeAt a) :=
  entersAndStays_haltingTime_of_closed (S.isTrajectory a).continuousOn Metric.isClosed_closedBall
    (S.nonempty_entersAndStays a)

/-- Characteristic time `τ_ref > 0` determined by the Jacobian at the attractor of the fixed
reference instance `S.ref`. -/
@[expose] noncomputable def refCharacteristicTime (S : ContinuousTimeSystem enc D β) : ℝ :=
  characteristicTime
    (jacobianMatrix (evalField (S.field (S.shape S.ref)) (S.params S.ref)) (S.attractor S.ref))
    S.refStable

/-- The reference characteristic time `τ_ref` is strictly positive. -/
theorem refCharacteristicTime_pos (S : ContinuousTimeSystem enc D β) :
    0 < S.refCharacteristicTime :=
  characteristicTime_pos S.refStable

/-- Normalized halting time `t_halt(a) / τ_ref` of instance `a` measured in units of the fixed
reference instance's characteristic time. -/
@[expose] noncomputable def normalizedHaltingTime (S : ContinuousTimeSystem enc D β) (a : α) : ℝ :=
  S.haltingTimeAt a / S.refCharacteristicTime

/-- The normalized halting time is always nonnegative. -/
theorem normalizedHaltingTime_nonneg (S : ContinuousTimeSystem enc D β) (a : α) :
    0 ≤ S.normalizedHaltingTime a :=
  div_nonneg (haltingTime_nonneg _ _) S.refCharacteristicTime_pos.le

/-- Worst-case normalized halting time over all instances whose encoding has bit length `L`
(returning `0` when no instance has encoded length `L`, matching the nonnegative floor). -/
@[expose] noncomputable def worstCaseNormalizedTime (S : ContinuousTimeSystem enc D β) (L : ℕ) :
    ℝ :=
  sSup ((S.normalizedHaltingTime '' {a : α | (enc a).length = L}) ∪ {0})

private theorem finite_normalizedTimes_at_length (S : ContinuousTimeSystem enc D β) (L : ℕ) :
    ((S.normalizedHaltingTime '' {a : α | (enc a).length = L}) ∪ {0}).Finite := by
  have hfin : {a : α | (enc a).length = L}.Finite :=
    (List.finite_length_eq Bool L).preimage_embedding enc
  exact (hfin.image S.normalizedHaltingTime).union (Set.finite_singleton 0)

/-- The worst-case normalized halting time at any bit length `L` is nonnegative. -/
theorem worstCaseNormalizedTime_nonneg (S : ContinuousTimeSystem enc D β) (L : ℕ) :
    0 ≤ S.worstCaseNormalizedTime L :=
  le_csSup (S.finite_normalizedTimes_at_length L).bddAbove (Set.mem_union_right _ rfl)

/-- Every instance `a` has normalized halting time at most the worst-case time at bit length
`(enc a).length`. -/
theorem normalizedHaltingTime_le_worstCaseNormalizedTime (S : ContinuousTimeSystem enc D β)
    (a : α) :
    S.normalizedHaltingTime a ≤ S.worstCaseNormalizedTime (enc a).length :=
  le_csSup (S.finite_normalizedTimes_at_length (enc a).length).bddAbove
    (Set.mem_union_left _ ⟨a, rfl, rfl⟩)

/-- A nonnegative envelope `B : ℕ → ℝ` bounds the worst-case normalized halting time at every bit
length `L` iff it bounds `S.normalizedHaltingTime a` for every instance `a`. -/
theorem worstCaseNormalizedTime_le_iff (S : ContinuousTimeSystem enc D β) {B : ℕ → ℝ}
    (hB : ∀ L, 0 ≤ B L) :
    (∀ L, S.worstCaseNormalizedTime L ≤ B L) ↔
      ∀ a, S.normalizedHaltingTime a ≤ B (enc a).length := by
  constructor
  · intro h a
    exact (S.normalizedHaltingTime_le_worstCaseNormalizedTime a).trans (h (enc a).length)
  · intro h L
    refine csSup_le (Set.singleton_nonempty 0 |>.mono Set.subset_union_right) ?_
    rintro r (⟨a, ha, rfl⟩ | rfl)
    · rw [← ha]
      exact h a
    · exact hB L

/-- `S` computes `f : α → β` when the readout map returns `f a` throughout the entire precision
neighborhood `Metric.closedBall (S.attractor a) (S.precision a)` on every instance `a`. -/
@[expose] def ComputesFun (S : ContinuousTimeSystem enc D β) (f : α → β) : Prop :=
  ∀ a, ∀ x ∈ S.haltingRegion a, S.readout (S.shape a) x = f a

/-- At the attractor itself, the readout returns `f a`. -/
theorem ComputesFun.readout_attractor_eq {S : ContinuousTimeSystem enc D β} {f : α → β}
    (hS : S.ComputesFun f) (a : α) :
    S.readout (S.shape a) (S.attractor a) = f a :=
  hS a (S.attractor a) (Metric.mem_closedBall_self (S.precision_pos a).le)

/-- Once `t ≥ S.haltingTimeAt a`, the readout of `S.trajectory a t` equals `f a`. -/
theorem ComputesFun.readout_trajectory_eq {S : ContinuousTimeSystem enc D β} {f : α → β}
    (hS : S.ComputesFun f) (a : α) {t : ℝ} (ht : S.haltingTimeAt a ≤ t) :
    S.readout (S.shape a) (S.trajectory a t) = f a :=
  hS a _ ((S.entersAndStays_haltingTimeAt a).2 t ht)

/-- Embed an `ac0Discipline` continuous-time system into `nc1Discipline` without changing its
dynamics, attractors, trajectories, or normalized halting times. -/
def toNC1 (S : ContinuousTimeSystem enc ac0Discipline β) :
    ContinuousTimeSystem enc nc1Discipline β where
  shape := S.shape
  dim := S.dim
  dim_pos := S.dim_pos
  dim_poly := S.dim_poly
  paramDim := S.paramDim
  paramDim_poly := S.paramDim_poly
  params := S.params
  field := S.field
  elementary := S.elementary
  shape_uniform := S.shape_uniform.of_ac0_to_nc1
  params_uniform := S.params_uniform.of_ac0_to_nc1
  field_uniform := S.field_uniform.of_ac0_to_nc1
  formula_depth := hasFormulaDepth_nc1_of_ac0 S.formula_depth <| by
    obtain ⟨p, hp, hlen⟩ := S.field_uniform.polyOutLen
    exact ⟨p, hp, fun k => by simpa using hlen k⟩
  init := S.init
  init_uniform := S.init_uniform
  attractor := S.attractor
  region := S.region
  init_mem_region := S.init_mem_region
  attracts := S.attracts
  precision := S.precision
  precision_pos := S.precision_pos
  trajectory := S.trajectory
  isTrajectory := S.isTrajectory
  readout := S.readout
  ref := S.ref
  refStable := S.refStable

/-- Embed an `nc1Discipline` continuous-time system into `cpDiscipline` without changing its
dynamics or normalized halting times. -/
def toCP (S : ContinuousTimeSystem enc nc1Discipline β) :
    ContinuousTimeSystem enc cpDiscipline β where
  shape := S.shape
  dim := S.dim
  dim_pos := S.dim_pos
  dim_poly := S.dim_poly
  paramDim := S.paramDim
  paramDim_poly := S.paramDim_poly
  params := S.params
  field := S.field
  elementary := S.elementary
  shape_uniform := S.shape_uniform.of_nc1_to_nc
  params_uniform := S.params_uniform.of_nc1_to_nc
  field_uniform := S.field_uniform.of_nc1_to_nc
  formula_depth := hasFormulaDepth_cp_of_nc1 S.formula_depth
  init := S.init
  init_uniform := S.init_uniform
  attractor := S.attractor
  region := S.region
  init_mem_region := S.init_mem_region
  attracts := S.attracts
  precision := S.precision
  precision_pos := S.precision_pos
  trajectory := S.trajectory
  isTrajectory := S.isTrajectory
  readout := S.readout
  ref := S.ref
  refStable := S.refStable

/-- `toNC1` preserves normalized halting times identically. -/
theorem normalizedHaltingTime_toNC1 (S : ContinuousTimeSystem enc ac0Discipline β) (a : α) :
    S.toNC1.normalizedHaltingTime a = S.normalizedHaltingTime a := by
  rfl

/-- `toCP` preserves normalized halting times identically. -/
theorem normalizedHaltingTime_toCP (S : ContinuousTimeSystem enc nc1Discipline β) (a : α) :
    S.toCP.normalizedHaltingTime a = S.normalizedHaltingTime a := by
  rfl

end ContinuousTimeSystem

end Cslib.Complexity.ContinuousTime

namespace Cslib.Complexity

open Cslib.Complexity.ContinuousTime Turing.MultiTapeTM

variable {α β : Type}

/-! ### Continuous-time complexity classes: `FCTIME`, `CTIME`, `CLOG`, and `CP` -/

/-- Functions `f : α → β` computed by a `ContinuousTimeSystem` under uniformity discipline `D`
whose worst-case normalized halting time at input bit-length `L` is `O(T L)`, i.e. bounded by
`C₁ * T L + C₂` for constants `C₁, C₂ ≥ 0`. -/
@[expose] def FCTIME (enc : α ↪ List Bool) (D : UniformityDiscipline) (T : ℕ → ℝ) :
    Set (α → β) :=
  {f | ∃ (S : ContinuousTimeSystem enc D β) (C₁ C₂ : ℝ),
    0 ≤ C₁ ∧ 0 ≤ C₂ ∧ S.ComputesFun f ∧
    ∀ a : α, S.normalizedHaltingTime a ≤ C₁ * T (enc a).length + C₂}

/-- Decision problems `A : Set α` decided by a `ContinuousTimeSystem` under discipline `D` in
normalized time `O(T L)` (computing `Turing.MultiTapeTM.indicator A : α → Bool`). -/
@[expose] def CTIME (enc : α ↪ List Bool) (D : UniformityDiscipline) (T : ℕ → ℝ) :
    Set (Set α) :=
  {A | indicator A ∈ FCTIME enc D T}

/-- Monotonicity of `FCTIME` under affine domination `T₁ L ≤ C * T₂ L + C` (`C ≥ 0`). -/
theorem FCTIME_mono_of_le_mul_add {enc : α ↪ List Bool} {D : UniformityDiscipline}
    {T₁ T₂ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ L, T₁ L ≤ C * T₂ L + C) :
    FCTIME (β := β) enc D T₁ ⊆ FCTIME enc D T₂ := by
  rintro f ⟨S, C₁, C₂, hC₁, hC₂, hcomp, htime⟩
  refine ⟨S, C₁ * C, C₁ * C + C₂, mul_nonneg hC₁ hC, by positivity, hcomp, fun a => ?_⟩
  have h1 := htime a
  have h2 := mul_le_mul_of_nonneg_left (h (enc a).length) hC₁
  linarith

/-- Monotonicity of `CTIME` under affine domination `T₁ L ≤ C * T₂ L + C` (`C ≥ 0`). -/
theorem CTIME_mono_of_le_mul_add {enc : α ↪ List Bool} {D : UniformityDiscipline}
    {T₁ T₂ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ L, T₁ L ≤ C * T₂ L + C) :
    CTIME enc D T₁ ⊆ CTIME enc D T₂ :=
  fun _ hA => FCTIME_mono_of_le_mul_add hC h hA

/-- **Function `CLOG` under §7 `AC⁰` uniformity** ([BenHurSiegelmannFishman2002], §7):
functions computed by `ac0Discipline` continuous-time systems with normalized halting time
`O(log (L + 2))` in the input bit-length `L`. -/
@[expose] noncomputable def FCLOGAC0 (enc : α ↪ List Bool) : Set (α → β) :=
  FCTIME enc ac0Discipline fun L => Real.log ((L : ℝ) + 2)

/-- **Decision `CLOG` under §7 `AC⁰` uniformity** ([BenHurSiegelmannFishman2002], §7). -/
@[expose] noncomputable def CLOGAC0 (enc : α ↪ List Bool) : Set (Set α) :=
  CTIME enc ac0Discipline fun L => Real.log ((L : ℝ) + 2)

/-- **Function `CLOG`** ([BenHurSiegelmannFishman2002], §§4 and 7;
[Complexity Zoo](https://complexityzoo.net/Complexity_Zoo:C#clog)):
functions computed by `nc1Discipline` continuous-time systems (`NC¹`-formula vector fields with
`NC` initialization) with normalized halting time `O(log (L + 2))` in the input bit-length `L`. -/
@[expose] noncomputable def FCLOG (enc : α ↪ List Bool) : Set (α → β) :=
  FCTIME enc nc1Discipline fun L => Real.log ((L : ℝ) + 2)

/-- **Continuous logarithmic time `CLOG`** ([BenHurSiegelmannFishman2002], §§4 and 7;
[Complexity Zoo](https://complexityzoo.net/Complexity_Zoo:C#clog)). -/
@[expose] noncomputable def CLOG (enc : α ↪ List Bool) : Set (Set α) :=
  CTIME enc nc1Discipline fun L => Real.log ((L : ℝ) + 2)

/-- **Function `CP`** ([BenHurSiegelmannFishman2002], §4): functions computed by `cpDiscipline`
continuous-time systems with normalized halting time polynomial in input bit-length `L`. -/
@[expose] def FCP (enc : α ↪ List Bool) : Set (α → β) :=
  ⋃ k : ℕ, FCTIME enc cpDiscipline fun L => (((L : ℝ) + 1) ^ k)

/-- **Continuous polynomial time `CP`** ([BenHurSiegelmannFishman2002], §4). -/
@[expose] def CP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k : ℕ, CTIME enc cpDiscipline fun L => (((L : ℝ) + 1) ^ k)

/-- **§7 `AC⁰`-uniform `FCLOG` embeds in `NC¹`-formula `FCLOG`.** -/
theorem FCLOGAC0_subset_FCLOG {enc : α ↪ List Bool} :
    FCLOGAC0 (β := β) enc ⊆ FCLOG enc := by
  rintro f ⟨S, C₁, C₂, hC₁, hC₂, hcomp, htime⟩
  exact ⟨S.toNC1, C₁, C₂, hC₁, hC₂, hcomp, htime⟩

/-- **§7 `AC⁰`-uniform `CLOG` embeds in `NC¹`-formula `CLOG`.** -/
theorem CLOGAC0_subset_CLOG {enc : α ↪ List Bool} :
    CLOGAC0 enc ⊆ CLOG enc :=
  fun _ hA => FCLOGAC0_subset_FCLOG hA

/-- **`FCLOG ⊆ FCP`**: logarithmic normalized halting time is polynomial. -/
theorem FCLOG_subset_FCP {enc : α ↪ List Bool} :
    FCLOG (β := β) enc ⊆ FCP enc := by
  rintro f ⟨S, C₁, C₂, hC₁, hC₂, hcomp, htime⟩
  refine Set.mem_iUnion.mpr ⟨1, S.toCP, C₁, C₂, hC₁, hC₂, hcomp, fun a => ?_⟩
  have hlog : Real.log (((enc a).length : ℝ) + 2) ≤ (((enc a).length : ℝ) + 1) ^ 1 := by
    rw [pow_one]
    have hpos : (0 : ℝ) < ((enc a).length : ℝ) + 2 := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hmul := mul_le_mul_of_nonneg_left hlog hC₁
  rw [ContinuousTimeSystem.normalizedHaltingTime_toCP]
  dsimp only
  linarith [htime a]

/-- **`CLOG ⊆ CP`**: continuous logarithmic time is contained in continuous polynomial time
([BenHurSiegelmannFishman2002], §7). -/
theorem CLOG_subset_CP {enc : α ↪ List Bool} :
    CLOG enc ⊆ CP enc := by
  intro A hA
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (FCLOG_subset_FCP hA)
  exact Set.mem_iUnion.mpr ⟨k, hk⟩

end Cslib.Complexity
