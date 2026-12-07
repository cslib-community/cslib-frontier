/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.StateTransition
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Basic.ENNReal.Basic
import CslibFrontier.DataStructure.StateTransition.ExpectedAmortized
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Generic Seed-Coupled Randomized State-Transition Certificates

Model-independent core shared by seed-coupled randomized data-structure certificates (Cell-Probe,
fixed-capacity Word-RAM, and Resizable Word-RAM), mirroring the deterministic
`Cslib.DataStructure.StateTransitionImpl` and `Cslib.DataStructure.Amortized` hierarchy.

## Main definitions

* `CoupledRepr`, `SeedConstraint`, `SingleStateSupport`, `ValidStepSeq`, `AmortizedSeq`:
  coupled-state coordinate views, unconditional/state-conditional seed-marginal bounds,
  single-state concentration guards, trajectory admissibility, and amortized-sequence bounds.

## Main results

* `map_bind_map_eq`, `tsum_bind_map_amortized`: kernel-transport laws.
* `step_ofFn`, `step_ofDet`: functional-specification lifting and deterministic step embedding.
* `steps_expected_amortized`, `steps_expected_amortized_of_single`,
  `steps_expected_amortized_ofFn`, `execSteps_toOfFn_step`, `init_amortized_le`: expected-amortized
  sequence telescopes, relational-to-functional step projection, and initialization composition.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 17][CLRS2009]
* [M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomization and Probabilistic
  Techniques in Algorithms and Data Analysis*, Sections 2.1 and 2.3][MitzenmacherUpfal2017]
-/

public section

namespace Cslib.DataStructure.SeedCoupled

open Cslib.Probability
open scoped ENNReal

universe u v z s w c o_u

/-! ### Coupled state coordinates, seed constraints, and single-state concentration -/

/-- Coordinates identifying a coupled state type `Coupled` with `(seed, state, machine)` triples. -/
structure CoupledRepr (Coupled : Type c) (Seed : Type s) (State : Type u) (Machine : Type w) :
    Type (max c s u w) where
  /-- Latent random seed component. -/
  seed : Coupled → Seed
  /-- Abstract specification state component. -/
  state : Coupled → State
  /-- Concrete machine state component. -/
  machine : Coupled → Machine
  /-- Assemble a coupled state from `(seed, state, machine)`. -/
  build : Seed → State → Machine → Coupled
  /-- `seed` recovers the first argument of `build`. -/
  seed_build : ∀ θ st m, seed (build θ st m) = θ := by intros; rfl
  /-- `state` recovers the second argument of `build`. -/
  state_build : ∀ θ st m, state (build θ st m) = st := by intros; rfl
  /-- `machine` recovers the third argument of `build`. -/
  machine_build : ∀ θ st m, machine (build θ st m) = m := by intros; rfl
  /-- Every coupled state equals `build` of its three coordinates. -/
  eta : ∀ t, build (seed t) (state t) (machine t) = t := by rintro ⟨_, _, _⟩; rfl

namespace CoupledRepr

variable {Coupled : Type c} {Seed : Type s} {State : Type u} {Machine : Type w}
  (R : CoupledRepr Coupled Seed State Machine)

/-- Project a coupled state to `(seed, machine)`, forgetting the abstract state. -/
@[expose] def proj (t : Coupled) : Seed × Machine := (R.seed t, R.machine t)

/-- Lift `(seed, machine)` into `Coupled` at a fixed abstract state `st`. -/
@[expose] def lift (st : State) (p : Seed × Machine) : Coupled := R.build p.1 st p.2

@[simp] theorem seed_lift (st : State) (p : Seed × Machine) : R.seed (R.lift st p) = p.1 :=
  R.seed_build p.1 st p.2

@[simp] theorem state_lift (st : State) (p : Seed × Machine) : R.state (R.lift st p) = st :=
  R.state_build p.1 st p.2

@[simp] theorem machine_lift (st : State) (p : Seed × Machine) : R.machine (R.lift st p) = p.2 :=
  R.machine_build p.1 st p.2

theorem map_proj_lift (st : State) (ν : PMF (Seed × Machine)) :
    (ν.map (R.lift st)).map R.proj = ν := by
  rw [PMF.map_comp]
  exact (congrArg (ν.map ·) (funext fun p =>
    Prod.ext (R.seed_lift st p) (R.machine_lift st p))).trans (PMF.map_id ν)

end CoupledRepr

/-- Seed-marginal density discipline for coupled distributions: `unconditional` bounds every `ν`;
`stateConditional` bounds `ν` whenever its support lies on a single abstract state `st`. -/
inductive SeedConstraint (Seed : Type s) (State : Type u) : Type (max s u) where
  /-- State-independent seed law enforced unconditionally on every coupled distribution. -/
  | unconditional (law : PMF Seed) (slack : ℝ≥0∞)
  /-- State-indexed seed law enforced on distributions supported on a single abstract state. -/
  | stateConditional (law : State → PMF Seed) (slack : ℝ≥0∞)

namespace SeedConstraint

variable {Seed : Type s} {State : Type u}

/-- Reference seed law at abstract state `st`. -/
@[expose] def lawAt : SeedConstraint Seed State → State → PMF Seed
  | .unconditional law _, _ => law
  | .stateConditional law _, st => law st

/-- Pointwise multiplicative density slack factor. -/
@[expose] def slack : SeedConstraint Seed State → ℝ≥0∞
  | .unconditional _ slack => slack
  | .stateConditional _ slack => slack

/-- The seed-marginal invariant imposed by `sc` on a distribution `ν : PMF α`. -/
@[expose] def Holds {α : Type*} (sc : SeedConstraint Seed State)
    (seedOf : α → Seed) (stateOf : α → State) (ν : PMF α) : Prop :=
  match sc with
  | .unconditional law slack => ∀ θ, (ν.map seedOf) θ ≤ slack * law θ
  | .stateConditional law slack =>
      ∀ st, (∀ t ∈ ν.support, stateOf t = st) → ∀ θ, (ν.map seedOf) θ ≤ slack * law st θ

theorem Holds.map {α β : Type*} {sc : SeedConstraint Seed State}
    {seedA : α → Seed} {stateA : α → State} {seedB : β → Seed} {stateB : β → State}
    {ν : PMF α} (g : α → β) (hseed_g : ∀ a, seedB (g a) = seedA a)
    (hstate_g : ∀ a, stateB (g a) = stateA a)
    (h : sc.Holds seedA stateA ν) : sc.Holds seedB stateB (ν.map g) := by
  have hmap : (ν.map g).map seedB = ν.map seedA :=
    (PMF.map_comp ..).trans (congrArg (ν.map ·) (funext hseed_g))
  cases sc with
  | unconditional _ _ =>
    intro θ
    rw [hmap]
    exact h θ
  | stateConditional _ _ =>
    intro st hst θ
    rw [hmap]
    refine h st (fun a ha => ?_) θ
    rw [← hstate_g a]
    exact hst (g a) ((PMF.mem_support_map_iff _ _ _).mpr ⟨a, ha, rfl⟩)

theorem holds_iff_of_single {α : Type*} (sc : SeedConstraint Seed State)
    {seedOf : α → Seed} {stateOf : α → State} {ν : PMF α} {st : State}
    (hst : ∀ t ∈ ν.support, stateOf t = st) :
    sc.Holds seedOf stateOf ν ↔ ∀ θ, (ν.map seedOf) θ ≤ sc.slack * sc.lawAt st θ := by
  cases sc with
  | unconditional _ _ => exact Iff.rfl
  | stateConditional _ _ =>
    refine ⟨fun h => h st hst, fun h st' hst' θ => ?_⟩
    obtain ⟨t₀, ht₀⟩ := ν.support_nonempty
    obtain rfl : st' = st := (hst' t₀ ht₀).symm.trans (hst t₀ ht₀)
    exact h θ

theorem holds_unit {α : Type*} {sc : SeedConstraint Unit State} (hs : sc.slack = 1)
    (seedOf : α → Unit) (stateOf : α → State) (ν : PMF α) : sc.Holds seedOf stateOf ν := by
  have hone (p : PMF Unit) : p () = 1 := by
    simpa only [tsum_eq_single () fun u hu => absurd (Subsingleton.elim u ()) hu] using p.tsum_coe
  cases sc with
  | unconditional law slack =>
    intro ⟨⟩
    dsimp only [SeedConstraint.slack] at hs
    rw [hs, one_mul, hone law]
    exact (ν.map seedOf).coe_le_one ()
  | stateConditional law slack =>
    intro st _ ⟨⟩
    dsimp only [SeedConstraint.slack] at hs
    rw [hs, one_mul, hone (law st)]
    exact (ν.map seedOf).coe_le_one ()

end SeedConstraint

/-- Single-state concentration guard: whenever `singleState` holds, `ν` is supported on a single
abstract state. -/
@[expose] def SingleStateSupport {α : Type*} {State : Type u}
    (stateOf : α → State) (singleState : Prop) (ν : PMF α) : Prop :=
  singleState → ∃ st, ∀ t ∈ ν.support, stateOf t = st

theorem SingleStateSupport.map {α β : Type*} {State : Type u}
    {stateA : α → State} {stateB : β → State} {singleState : Prop} {ν : PMF α}
    (g : α → β) (hg : ∀ a, stateB (g a) = stateA a)
    (h : SingleStateSupport stateA singleState ν) :
    SingleStateSupport stateB singleState (ν.map g) := fun hs =>
  let ⟨st, hst⟩ := h hs
  ⟨st, fun _ hb =>
    let ⟨a, ha, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
    heq ▸ (hg a).trans (hst a ha)⟩

theorem SingleStateSupport.of_const {α : Type*} {State : Type u}
    {stateOf : α → State} (singleState : Prop) {ν : PMF α} (st : State)
    (h : ∀ t ∈ ν.support, stateOf t = st) : SingleStateSupport stateOf singleState ν :=
  fun _ => ⟨st, h⟩

/-! ### Kernel transport lemmas -/

/-- Pushing a lifted kernel `a ↦ (μ (proj a)).map (lift a)` forward along `f` equals pushing
`(ν.map proj).bind μ` forward along `g`, whenever `f (lift a c) = g c`. -/
theorem map_bind_map_eq {α β γ δ ε : Type*} (ν : PMF α) (proj : α → β)
    (μ : β → PMF γ) (lift : α → γ → δ) (f : δ → ε) (g : γ → ε)
    (hfg : ∀ a c, f (lift a c) = g c) :
    (ν.bind fun a => (μ (proj a)).map (lift a)).map f = ((ν.map proj).bind μ).map g := by
  rw [PMF.map_bind, PMF.map_bind, PMF.bind_map]
  refine congrArg (ν.bind ·) (funext fun a => ?_)
  exact (PMF.map_comp ..).trans (congrArg ((μ (proj a)).map ·) (funext (hfg a)))

/-- Expected-amortized left-hand side transports identically across a projected-and-lifted
kernel. -/
theorem tsum_bind_map_amortized {α β γ δ : Type*} (ν : PMF α) (proj : α → β)
    (μ : β → PMF γ) (lift : α → γ → δ)
    (T : β → ℝ≥0∞) (T' : α → ℝ≥0∞) (Φ : γ → ℝ≥0∞) (Φ' : δ → ℝ≥0∞)
    (hT : ∀ a ∈ ν.support, T' a = T (proj a))
    (hΦ : ∀ a ∈ ν.support, ∀ c ∈ (μ (proj a)).support, Φ' (lift a c) = Φ c) :
    (∑' a, ν a * (T' a + ∑' d, ((μ (proj a)).map (lift a)) d * Φ' d)) =
      ∑' b, (ν.map proj) b * (T b + ∑' c, μ b c * Φ c) := by
  rw [Probability.PMF.tsum_map_mul]
  refine Probability.PMF.tsum_mul_congr_support ν fun a ha => ?_
  rw [hT a ha, Probability.PMF.tsum_map_mul]
  exact congrArg (T (proj a) + ·) (Probability.PMF.tsum_mul_congr_support _ (hΦ a ha))

/-! ### Functional step lifting (`step_ofFn`) and deterministic step embedding (`step_ofDet`) -/

section StepLifting

variable {D : StateTransitionSpec.{u, v, z}}
  {Seed : Type s} {Machine : Type w} {Coupled : Type c} {Out : Type o_u}

/-- Lift a single-state functional `step_exec` proof on `PMF (Seed × Machine)` (under
`[D.HasStepFn stepFn]`) to the relational coupled `step_exec` obligation with `singleState := True`.
-/
theorem step_ofFn {stepFn : (st : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn]
    (R : CoupledRepr Coupled Seed D.State Machine) (sc : SeedConstraint Seed D.State)
    (potential : Seed → Machine → ℕ) (charge : D.State → D.Op → ℕ) (o : D.Op)
    (outSeed : Out → Seed) (outState : Out → D.State) (outMachine : Out → Machine)
    (liftOut : D.State → Seed × Machine → Out)
    (Pre : D.State → Seed × Machine → Prop)
    (DetStep : D.State → Seed × Machine → PMF (Seed × Machine) → ℝ≥0∞ → Prop)
    (RelStep : Coupled → PMF Out → ℝ≥0∞ → Prop)
    (hlift_step : ∀ {st : D.State} {t : Coupled} {μ_p : PMF (Seed × Machine)} {T_p : ℝ≥0∞},
      R.state t = st → DetStep st (R.proj t) μ_p T_p → RelStep t (μ_p.map (liftOut st)) T_p)
    (ν : PMF Coupled) (hsingle : SingleStateSupport R.state True ν)
    (hseed : sc.Holds R.seed R.state ν)
    (hsupp : ∀ t ∈ ν.support, D.valid (R.state t) o ∧ Pre (R.state t) (R.proj t))
    (hf_step : ∀ (st : D.State) (ν_det : PMF (Seed × Machine)),
      D.valid st o →
      (∀ θ, (ν_det.map Prod.fst) θ ≤ sc.slack * sc.lawAt st θ) →
      (∀ p ∈ ν_det.support, Pre st p) →
      ∃ (μ_det : Seed × Machine → PMF (Seed × Machine)) (T_det : Seed × Machine → ℝ≥0∞),
        (∀ p ∈ ν_det.support, DetStep st p (μ_det p) (T_det p)) ∧
        (∀ θ', ((ν_det.bind μ_det).map Prod.fst) θ' ≤ sc.slack * sc.lawAt (D.stepFn st o).1 θ') ∧
        (∑' p, ν_det p * (T_det p + ∑' q, μ_det p q * (potential q.1 q.2 : ℝ≥0∞))) ≤
          (charge st o : ℝ≥0∞) + ∑' p, ν_det p * (potential p.1 p.2 : ℝ≥0∞))
    (hseed_out : ∀ st q, outSeed (liftOut st q) = q.1 := by intros; rfl)
    (hstate_out : ∀ st q, outState (liftOut st q) = (D.stepFn st o).1 := by intros; rfl)
    (hmachine_out : ∀ st q, outMachine (liftOut st q) = q.2 := by intros; rfl) :
    ∃ (μ_step : Coupled → PMF Out) (T_step : Coupled → ℝ≥0∞),
      (∀ t ∈ ν.support, RelStep t (μ_step t) (T_step t)) ∧
      sc.Holds outSeed outState (ν.bind μ_step) ∧
      SingleStateSupport outState True (ν.bind μ_step) ∧
      (∑' t, ν t * (T_step t +
          ∑' q, μ_step t q * (potential (outSeed q) (outMachine q) : ℝ≥0∞))) ≤
        ∑' t, ν t * ((charge (R.state t) o : ℝ≥0∞) +
          (potential (R.seed t) (R.machine t) : ℝ≥0∞)) := by
  obtain ⟨st, hst⟩ := hsingle trivial
  obtain ⟨t₀, ht₀⟩ := ν.support_nonempty
  let ν_det : PMF (Seed × Machine) := ν.map R.proj
  have hseed_det : ∀ θ, (ν_det.map Prod.fst) θ ≤ sc.slack * sc.lawAt st θ := fun θ => by
    rw [PMF.map_comp]
    exact (sc.holds_iff_of_single hst).mp hseed θ
  have hsupp_det : ∀ p ∈ ν_det.support, Pre st p := fun _ hp =>
    let ⟨t, ht, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    heq ▸ hst t ht ▸ (hsupp t ht).2
  obtain ⟨μ_det, T_det, hstep_det, hseed_det', hamort_det⟩ :=
    hf_step st ν_det (hst t₀ ht₀ ▸ (hsupp t₀ ht₀).1) hseed_det hsupp_det
  let μ_step : Coupled → PMF Out := fun t => (μ_det (R.proj t)).map (liftOut st)
  have hstate_post : ∀ q ∈ (ν.bind μ_step).support, outState q = (D.stepFn st o).1 :=
    Cslib.Probability.PMF.forall_mem_support_bind.mpr fun _ _ _ hq =>
      let ⟨p, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      heq ▸ hstate_out st p
  refine ⟨μ_step, fun t => T_det (R.proj t),
    fun t ht => hlift_step (hst t ht)
      (hstep_det (R.proj t) ((PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩)),
    (sc.holds_iff_of_single hstate_post).mpr fun θ' => by
      rw [map_bind_map_eq ν R.proj μ_det (fun _ => liftOut st) outSeed Prod.fst
        (fun _ => hseed_out st)]
      exact hseed_det' θ',
    .of_const True _ hstate_post, ?_⟩
  rw [tsum_bind_map_amortized ν R.proj μ_det (fun _ => liftOut st) T_det (fun t => T_det (R.proj t))
    (fun q => (potential q.1 q.2 : ℝ≥0∞))
    (fun q => (potential (outSeed q) (outMachine q) : ℝ≥0∞))
    (fun _ _ => rfl) (fun _ _ q _ => by rw [hseed_out, hmachine_out])]
  refine hamort_det.trans_eq ?_
  rw [Probability.PMF.tsum_map_mul]
  exact (Probability.PMF.tsum_mul_add_of_support ν fun t ht => by rw [hst t ht]).symm

/-- Embed a deterministic amortized single-step proof into the seed-coupled randomized step
obligation with `Seed := Unit`, `seedLaw := PMF.pure ()`, and `seedSlack := 1`. -/
theorem step_ofDet (R : CoupledRepr Coupled Unit D.State Machine)
    (sc : SeedConstraint Unit D.State) (hs : sc.slack = 1)
    (outSeed : Out → Unit) (outState : Out → D.State) (outMachine : Out → Machine)
    (potential : Machine → ℕ) (charge : D.State → D.Op → ℕ) (o : D.Op)
    (mkOut : D.State → Machine → D.Result o → Out)
    (fallback : Coupled → Out) (Pre : D.State → Machine → Prop)
    (DetCond : D.State → Machine → Machine → D.State → D.Result o → ℕ → Prop)
    (ν : PMF Coupled) (hsupp : ∀ t ∈ ν.support, Pre (R.state t) (R.machine t))
    (hdet : ∀ {st : D.State} {m : Machine}, Pre st m →
      ∃ (y : Machine) (st' : D.State) (a : D.Result o) (n : ℕ),
        DetCond st m y st' a n ∧ n + potential y ≤ charge st o + potential m)
    (hmachine_out : ∀ st' y a, outMachine (mkOut st' y a) = y := by intros; rfl) :
    ∃ (μ_step : Coupled → PMF Out) (T_step : Coupled → ℝ≥0∞),
      (∀ t ∈ ν.support, ∃ (y : Machine) (st' : D.State) (a : D.Result o) (n : ℕ),
        μ_step t = PMF.pure (mkOut st' y a) ∧ T_step t = (n : ℝ≥0∞) ∧
        DetCond (R.state t) (R.machine t) y st' a n) ∧
      sc.Holds outSeed outState (ν.bind μ_step) ∧
      SingleStateSupport outState False (ν.bind μ_step) ∧
      (∑' t, ν t * (T_step t +
          ∑' q, μ_step t q * (potential (outMachine q) : ℝ≥0∞))) ≤
        ∑' t, ν t * ((charge (R.state t) o : ℝ≥0∞) + (potential (R.machine t) : ℝ≥0∞)) := by
  classical
  have hwit : ∀ t : Coupled,
      ∃ (out : Out) (n : ℕ),
        t ∈ ν.support → ∃ y st' a,
          out = mkOut st' y a ∧ DetCond (R.state t) (R.machine t) y st' a n ∧
          n + potential y ≤ charge (R.state t) o + potential (R.machine t) := fun t => by
    by_cases ht : t ∈ ν.support
    · obtain ⟨y, st', a, n, hcond, hpot⟩ := hdet (hsupp t ht)
      exact ⟨mkOut st' y a, n, fun _ => ⟨y, st', a, rfl, hcond, hpot⟩⟩
    · exact ⟨fallback t, 0, fun h => absurd h ht⟩
  choose out n hspec using hwit
  refine ⟨fun t => PMF.pure (out t), fun t => (n t : ℝ≥0∞), fun t ht => ?_,
    SeedConstraint.holds_unit hs _ _ _, nofun,
    Probability.PMF.tsum_mul_mono_support ν fun t ht => ?_⟩
  · obtain ⟨y, st', a, hout, hcond, _⟩ := hspec t ht
    exact ⟨y, st', a, n t, hout ▸ rfl, rfl, hcond⟩
  · obtain ⟨y, st', a, hout, _, hpot⟩ := hspec t ht
    simp only [Probability.PMF.tsum_pure_mul, hout, hmachine_out]
    exact_mod_cast hpot

end StepLifting

/-! ### Generic expected-amortized sequence telescopes -/

/-- Demonic trajectory admissibility along `ops`: at every reachable state, both `D.valid` and
`stepPre` hold. -/
@[expose] def ValidStepSeq (D : StateTransitionSpec.{u, v, z})
    (stepPre : D.State → D.Op → Prop) : D.State → List D.Op → Prop
  | _, [] => True
  | st, o :: os =>
    D.valid st o ∧ stepPre st o ∧ ∀ st' a, D.step st o st' a → ValidStepSeq D stepPre st' os

theorem validStepSeq_iff_validOpSeq (D : StateTransitionSpec.{u, v, z})
    {stepPre : D.State → D.Op → Prop} (hpre : ∀ st o, stepPre st o)
    (st : D.State) (ops : List D.Op) :
    ValidStepSeq D stepPre st ops ↔ D.ValidOpSeq st ops := by
  induction ops generalizing st with
  | nil => exact Iff.rfl
  | cons o os ih =>
    simp only [ValidStepSeq, StateTransitionSpec.ValidOpSeq, hpre, true_and]
    exact and_congr_right fun _ => forall₃_congr fun st' _ _ => ih st'

section SequenceTelescope

variable {D : StateTransitionSpec.{u, v, z}}
  {Seed : Type s} {Machine : Type w} {Coupled : Type c}
  (R : CoupledRepr Coupled Seed D.State Machine) (sc : SeedConstraint Seed D.State)
  (rep : Seed → D.State → Machine → Prop) (potential : Seed → Machine → ℕ)
  (exec : List D.Op → PMF Coupled → PMF Coupled → ℝ≥0∞ → ℝ≥0∞ → Prop)

/-- Expected-amortized sequence telescope conclusion on `ops` starting from `ν` with initial
expected potential `Φ₀`. -/
abbrev AmortizedSeq (ops : List D.Op) (ν : PMF Coupled) (Φ₀ : ℝ≥0∞) : Prop :=
  ∃ (ν_final : PMF Coupled) (T_ops C_ops : ℝ≥0∞),
    exec ops ν ν_final T_ops C_ops ∧
    sc.Holds R.seed R.state ν_final ∧
    (∀ q ∈ ν_final.support, rep (R.seed q) (R.state q) (R.machine q)) ∧
    T_ops + (∑' q, ν_final q * (potential (R.seed q) (R.machine q) : ℝ≥0∞)) ≤ C_ops + Φ₀

/-- **Generic multi-operation expected-amortized telescope (`steps_expected_amortized`).**
Telescopes a seed-coupled single-step certificate along any trajectory-admissible operation list
`ops` via `expectedAmortizedSequence`, directly constructing the model's native `exec`. -/
theorem steps_expected_amortized (singleState : Prop) (charge : D.State → D.Op → ℕ)
    (prepare : D.Op → Machine → Machine) (stepPre : D.State → D.Op → Prop)
    (argPre : D.Op → Machine → Prop)
    (StepCond : (o : D.Op) → Coupled → PMF Coupled → ℝ≥0∞ → Prop)
    (hstep_post : ∀ {o t μ_t T_t}, StepCond o t μ_t T_t →
      ∀ q ∈ μ_t.support, ∃ a : D.Result o,
        D.step (R.state t) o (R.state q) a ∧ rep (R.seed q) (R.state q) (R.machine q))
    (hprep_rep : ∀ {θ st o x}, rep θ st x → D.valid st o → rep θ st (prepare o x))
    (hprep_pot : ∀ {θ st o x}, rep θ st x → potential θ (prepare o x) = potential θ x)
    (hprep_arg : ∀ o x, argPre o (prepare o x))
    (hstep_exec : ∀ (o : D.Op) (ν : PMF Coupled),
      SingleStateSupport R.state singleState ν → sc.Holds R.seed R.state ν →
      (∀ t ∈ ν.support,
        D.valid (R.state t) o ∧ rep (R.seed t) (R.state t) (R.machine t) ∧
        argPre o (R.machine t) ∧ stepPre (R.state t) o) →
      ∃ (μ_step : Coupled → PMF Coupled) (T_step : Coupled → ℝ≥0∞),
        (∀ t ∈ ν.support, StepCond o t (μ_step t) (T_step t)) ∧
        sc.Holds R.seed R.state (ν.bind μ_step) ∧
        SingleStateSupport R.state singleState (ν.bind μ_step) ∧
        (∑' t, ν t * (T_step t + ∑' q, μ_step t q * (potential (R.seed q) (R.machine q) : ℝ≥0∞))) ≤
          ∑' t, ν t * ((charge (R.state t) o : ℝ≥0∞) +
            (potential (R.seed t) (R.machine t) : ℝ≥0∞)))
    (empty : ∀ ν, exec [] ν ν 0 0)
    (extend : ∀ {o os ν ν_final} {μ_op : Coupled → PMF Coupled} {T_op : Coupled → ℝ≥0∞}
      {T_rest C_rest : ℝ≥0∞},
      (∀ t ∈ ν.support,
        StepCond o (R.build (R.seed t) (R.state t) (prepare o (R.machine t))) (μ_op t) (T_op t)) →
      exec os (ν.bind μ_op) ν_final T_rest C_rest →
      exec (o :: os) ν ν_final
        ((∑' t, ν t * T_op t) + T_rest)
        ((∑' t, ν t * (charge (R.state t) o : ℝ≥0∞)) + C_rest))
    (ops : List D.Op) (ν : PMF Coupled)
    (hv : ∀ t ∈ ν.support, ValidStepSeq D stepPre (R.state t) ops)
    (hseed : sc.Holds R.seed R.state ν)
    (hrep : ∀ t ∈ ν.support, rep (R.seed t) (R.state t) (R.machine t))
    (hsingle : SingleStateSupport R.state singleState ν) :
    AmortizedSeq R sc rep potential exec ops ν
      (∑' t, ν t * (potential (R.seed t) (R.machine t) : ℝ≥0∞)) := by
  let inv (rem : List D.Op) (μ : PMF Coupled) : Prop :=
    (∀ t ∈ μ.support, ValidStepSeq D stepPre (R.state t) rem) ∧
    sc.Holds R.seed R.state μ ∧
    (∀ t ∈ μ.support, rep (R.seed t) (R.state t) (R.machine t)) ∧
    SingleStateSupport R.state singleState μ
  have advance : ∀ o os μ, inv (o :: os) μ →
      ∃ ν₁ T₁ C₁, inv os ν₁ ∧
        T₁ + (∑' q, ν₁ q * (potential (R.seed q) (R.machine q) : ℝ≥0∞)) ≤
          C₁ + ∑' t, μ t * (potential (R.seed t) (R.machine t) : ℝ≥0∞) ∧
        ∀ ν_final T_rest C_rest, exec os ν₁ ν_final T_rest C_rest →
          exec (o :: os) μ ν_final (T₁ + T_rest) (C₁ + C_rest) := by
    rintro o os μ ⟨hv_μ, hseed_μ, hrep_μ, hsingle_μ⟩
    let prepMap (t : Coupled) : Coupled := R.build (R.seed t) (R.state t) (prepare o (R.machine t))
    let μ_prep : PMF Coupled := μ.map prepMap
    have hseed_p (t : Coupled) : R.seed (prepMap t) = R.seed t := R.seed_build ..
    have hstate_p (t : Coupled) : R.state (prepMap t) = R.state t := R.state_build ..
    have hmach_p (t : Coupled) : R.machine (prepMap t) = prepare o (R.machine t) :=
      R.machine_build ..
    have hsupp_prep : ∀ t' ∈ μ_prep.support,
        D.valid (R.state t') o ∧ rep (R.seed t') (R.state t') (R.machine t') ∧
        argPre o (R.machine t') ∧ stepPre (R.state t') o := fun _ ht' => by
      obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht'
      rw [hseed_p, hstate_p, hmach_p]
      obtain ⟨hvo, hpre_o, _⟩ := hv_μ t ht
      exact ⟨hvo, hprep_rep (hrep_μ t ht) hvo, hprep_arg o _, hpre_o⟩
    obtain ⟨μ_step, T_step, hstep, hseed₁, hsingle₁, hamort₁⟩ :=
      hstep_exec o μ_prep (hsingle_μ.map prepMap hstate_p)
        (hseed_μ.map prepMap hseed_p hstate_p) hsupp_prep
    let μ_op (t : Coupled) := μ_step (prepMap t)
    let T_op (t : Coupled) := T_step (prepMap t)
    let ν₁ : PMF Coupled := μ.bind μ_op
    have hν₁_eq : ν₁ = μ_prep.bind μ_step := (PMF.bind_map μ prepMap μ_step).symm
    have hmem_prep {t} (ht : t ∈ μ.support) : prepMap t ∈ μ_prep.support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩
    have hnext₁ : ∀ q ∈ ν₁.support,
        ValidStepSeq D stepPre (R.state q) os ∧ rep (R.seed q) (R.state q) (R.machine q) :=
      Cslib.Probability.PMF.forall_mem_support_bind.mpr fun t ht q hq => by
        obtain ⟨a, hstep_a, hrep_q⟩ := hstep_post (hstep (prepMap t) (hmem_prep ht)) q hq
        rw [hstate_p] at hstep_a
        obtain ⟨_, _, hv_rest⟩ := hv_μ t ht
        exact ⟨hv_rest _ a hstep_a, hrep_q⟩
    refine ⟨ν₁, ∑' t, μ t * T_op t, ∑' t, μ t * (charge (R.state t) o : ℝ≥0∞),
      ⟨fun q hq => (hnext₁ q hq).1, hν₁_eq ▸ hseed₁, fun q hq => (hnext₁ q hq).2,
        hν₁_eq ▸ hsingle₁⟩, ?_,
      fun _ _ _ hrest => extend (fun t ht => hstep (prepMap t) (hmem_prep ht)) hrest⟩
    exact Cslib.DataStructure.expectedAmortizedStep_precompose μ prepMap μ_step T_step
      (fun t => (charge (R.state t) o : ℝ≥0∞))
      (fun t => (potential (R.seed t) (R.machine t) : ℝ≥0∞))
      (fun t ht => by rw [hseed_p, hstate_p, hmach_p, hprep_pot (hrep_μ t ht)]) hamort₁
  obtain ⟨ν_final, T_ops, C_ops, hex, ⟨_, hseed_f, hrep_f, _⟩, hamort⟩ :=
    Cslib.DataStructure.expectedAmortizedSequence
      (fun μ => ∑' q, μ q * (potential (R.seed q) (R.machine q) : ℝ≥0∞))
      inv exec empty advance ops ν ⟨hv, hseed, hrep, hsingle⟩
  exact ⟨ν_final, T_ops, C_ops, hex, hseed_f, hrep_f, hamort⟩

/-- Lift a single-state distribution `ν : PMF (Seed × Machine)` at abstract state `st` to
`ν.map (R.lift st)` and apply a relational sequence telescope `hsteps`. -/
theorem steps_expected_amortized_of_single (singleState : Prop) {st : D.State} (ops : List D.Op)
    (ν : PMF (Seed × Machine))
    (hseed : ∀ θ, (ν.map Prod.fst) θ ≤ sc.slack * sc.lawAt st θ)
    (hrep : ∀ p ∈ ν.support, rep p.1 st p.2)
    (hsteps : ∀ (ν_rel : PMF Coupled),
      (∀ t ∈ ν_rel.support, R.state t = st) → sc.Holds R.seed R.state ν_rel →
      (∀ t ∈ ν_rel.support, rep (R.seed t) (R.state t) (R.machine t)) →
      SingleStateSupport R.state singleState ν_rel →
      AmortizedSeq R sc rep potential exec ops ν_rel
        (∑' t, ν_rel t * (potential (R.seed t) (R.machine t) : ℝ≥0∞))) :
    let ν_rel : PMF Coupled := ν.map (R.lift st)
    (∀ t ∈ ν_rel.support, R.state t = st) ∧
    AmortizedSeq R sc rep potential exec ops ν_rel (∑' p, ν p * (potential p.1 p.2 : ℝ≥0∞)) := by
  let ν_rel : PMF Coupled := ν.map (R.lift st)
  have hst : ∀ t ∈ ν_rel.support, R.state t = st := fun _ ht =>
    let ⟨p, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    heq ▸ R.state_lift st p
  have hseed_rel : sc.Holds R.seed R.state ν_rel :=
    (sc.holds_iff_of_single hst).mpr fun θ => by
      dsimp only [ν_rel]
      rw [PMF.map_comp]
      exact (congrArg (fun f => (ν.map f) θ) (funext (R.seed_lift st))).trans_le (hseed θ)
  have hrep_rel : ∀ t ∈ ν_rel.support, rep (R.seed t) (R.state t) (R.machine t) := fun _ ht => by
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    simpa only [R.seed_lift, R.state_lift, R.machine_lift] using hrep p hp
  obtain ⟨ν_final, T_ops, C_ops, hex, hseed_f, hrep_f, hamort⟩ :=
    hsteps ν_rel hst hseed_rel hrep_rel (.of_const singleState st hst)
  have hpot₀ : (∑' t, ν_rel t * (potential (R.seed t) (R.machine t) : ℝ≥0∞)) =
      ∑' p, ν p * (potential p.1 p.2 : ℝ≥0∞) :=
    (Probability.PMF.tsum_map_mul ν (R.lift st) _).trans
      (tsum_congr fun p => by rw [R.seed_lift, R.machine_lift])
  exact ⟨hst, ν_final, T_ops, C_ops, hex, hseed_f, hrep_f, hpot₀ ▸ hamort⟩

/-- Specialize a relational sequence telescope `hsteps` and projection `toOfFn` to a functional
specification `[D.HasStepFn stepFn]` over `PMF (Seed × Machine)`. -/
theorem steps_expected_amortized_ofFn {stepFn : (st : D.State) → (o : D.Op) → D.State × D.Result o}
    [D.HasStepFn stepFn] (singleState : Prop) (charge : D.State → D.Op → ℕ)
    (execOfFn : D.State → List D.Op → PMF (Seed × Machine) → PMF (Seed × Machine) → ℝ≥0∞ → Prop)
    {st : D.State} (ops : List D.Op) (ν : PMF (Seed × Machine))
    (hseed : ∀ θ, (ν.map Prod.fst) θ ≤ sc.slack * sc.lawAt st θ)
    (hrep : ∀ p ∈ ν.support, rep p.1 st p.2)
    (hsteps : ∀ (ν_rel : PMF Coupled),
      (∀ t ∈ ν_rel.support, R.state t = st) → sc.Holds R.seed R.state ν_rel →
      (∀ t ∈ ν_rel.support, rep (R.seed t) (R.state t) (R.machine t)) →
      SingleStateSupport R.state singleState ν_rel →
      AmortizedSeq R sc rep potential exec ops ν_rel
        (∑' t, ν_rel t * (potential (R.seed t) (R.machine t) : ℝ≥0∞)))
    (toOfFn : ∀ {ν_rel ν_final T_ops C_ops},
      exec ops ν_rel ν_final T_ops C_ops → (∀ t ∈ ν_rel.support, R.state t = st) →
      execOfFn st ops (ν_rel.map R.proj) (ν_final.map R.proj) T_ops ∧
      C_ops = (D.totalCost charge st ops : ℝ≥0∞) ∧
      ∀ q ∈ ν_final.support, R.state q = (D.run st ops).1) :
    ∃ (ν_final : PMF (Seed × Machine)) (T_ops : ℝ≥0∞),
      execOfFn st ops ν ν_final T_ops ∧
      (∀ θ, (ν_final.map Prod.fst) θ ≤ sc.slack * sc.lawAt (D.run st ops).1 θ) ∧
      (∀ p ∈ ν_final.support, rep p.1 (D.run st ops).1 p.2) ∧
      T_ops + (∑' q, ν_final q * (potential q.1 q.2 : ℝ≥0∞)) ≤
        (D.totalCost charge st ops : ℝ≥0∞) + ∑' p, ν p * (potential p.1 p.2 : ℝ≥0∞) := by
  obtain ⟨hs₀, ν_final_rel, T_ops, _, hex_rel, hseed_f, hrep_f, hamort⟩ :=
    steps_expected_amortized_of_single R sc rep potential exec singleState ops ν hseed hrep hsteps
  obtain ⟨hex_det, rfl, hs_final⟩ := toOfFn hex_rel hs₀
  refine ⟨ν_final_rel.map R.proj, T_ops, R.map_proj_lift st ν ▸ hex_det, fun θ => ?_,
    fun _ hp => ?_, by rwa [Probability.PMF.tsum_map_mul]⟩
  · rw [PMF.map_comp]
    exact (sc.holds_iff_of_single hs_final).mp hseed_f θ
  · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact hs_final q hq ▸ hrep_f q hq

end SequenceTelescope

/-- Project a single relational step `(μ_step, T_step)` on a distribution `ν_rel : PMF Coupled`
concentrated on a single abstract state `st` down to `PMF (Seed × Machine)` under
`[D.HasStepFn stepFn]`, sharing the bind, expected-time, expected-charge, and post-state
calculations of `ExecSteps.toOfFn` across models. -/
theorem execSteps_toOfFn_step {D : StateTransitionSpec.{u, v, z}}
    {stepFn : (st : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn]
    {Seed : Type s} {Machine : Type w} {Coupled : Type c}
    (R : CoupledRepr Coupled Seed D.State Machine) {st : D.State} {o : D.Op}
    (ν_rel : PMF Coupled) (μ_step : Coupled → PMF Coupled) (T_step : Coupled → ℝ≥0∞)
    (charge : D.State → D.Op → ℕ)
    (StepExec : Machine → PMF Machine → ℝ≥0∞ → Prop)
    (Post : Machine → Seed × Machine → D.Result o → D.State → Prop)
    (hs : ∀ t ∈ ν_rel.support, R.state t = st)
    (hstep : ∀ t ∈ ν_rel.support,
      StepExec (R.machine t) ((μ_step t).map R.machine) (T_step t) ∧
      ∀ q ∈ (μ_step t).support, ∃ a : D.Result o,
        D.step (R.state t) o (R.state q) a ∧ Post (R.machine t) (R.proj q) a (R.state q)) :
    let μ_det : Seed × Machine → PMF (Seed × Machine) := fun p => (μ_step (R.lift st p)).map R.proj
    let T_det : Seed × Machine → ℝ≥0∞ := fun p => T_step (R.lift st p)
    (∀ q ∈ (ν_rel.bind μ_step).support, R.state q = (D.stepFn st o).1) ∧
    ((ν_rel.map R.proj).bind μ_det = (ν_rel.bind μ_step).map R.proj) ∧
    ((∑' p, (ν_rel.map R.proj) p * T_det p) = ∑' t, ν_rel t * T_step t) ∧
    ((∑' t, ν_rel t * (charge (R.state t) o : ℝ≥0∞)) = (charge st o : ℝ≥0∞)) ∧
    (∀ p ∈ (ν_rel.map R.proj).support,
      StepExec p.2 ((μ_det p).map Prod.snd) (T_det p) ∧
      ∀ q ∈ (μ_det p).support, Post p.2 q (D.stepFn st o).2 (D.stepFn st o).1) := by
  intro μ_det T_det
  have hlift_proj : ∀ t ∈ ν_rel.support, R.lift st (R.proj t) = t := fun t ht => by
    dsimp only [CoupledRepr.lift, CoupledRepr.proj]
    rw [← hs t ht]
    exact R.eta t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Cslib.Probability.PMF.forall_mem_support_bind.mpr fun t ht q hq => ?_
    obtain ⟨a, hstep_a, _⟩ := (hstep t ht).2 q hq
    rw [hs t ht] at hstep_a
    exact congrArg Prod.fst ((D.step_iff_stepFn st o (R.state q) a).mp hstep_a)
  · rw [PMF.bind_map, PMF.map_bind]
    exact Probability.PMF.bind_congr_on_support ν_rel _ _ fun t ht =>
      congrArg (fun x => (μ_step x).map R.proj) (hlift_proj t ht)
  · rw [Probability.PMF.tsum_map_mul]
    exact Probability.PMF.tsum_mul_congr_support ν_rel fun t ht =>
      congrArg T_step (hlift_proj t ht)
  · exact Probability.PMF.tsum_mul_eq_const_of_support ν_rel fun t ht => by rw [hs t ht]
  · intro p hp
    obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    obtain ⟨he_rel, hq_rel⟩ := hstep t ht
    have hlift_eq := hlift_proj t ht
    refine ⟨?_, fun q hq => ?_⟩
    · dsimp only [μ_det, T_det]
      rw [hlift_eq, PMF.map_comp]
      exact he_rel
    · dsimp only [μ_det] at hq
      rw [hlift_eq] at hq
      obtain ⟨q_rel, hq_mem, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      obtain ⟨a, hstep_a, hpost⟩ := hq_rel q_rel hq_mem
      rw [hs t ht] at hstep_a
      obtain ⟨hs', ha⟩ := Prod.ext_iff.mp ((D.step_iff_stepFn st o (R.state q_rel) a).mp hstep_a)
      exact hs' ▸ ha ▸ hpost

/-- Combine an initial potential upper bound `Φ(p) ≤ initPotential` on `ν₀.support` with a sequence
amortization inequality `T_ops + Φ_final ≤ C_ops + E_{ν₀}[Φ]` to obtain the end-to-end bound
`initTime + T_ops + Φ_final ≤ initTime + initPotential + C_ops`. -/
theorem init_amortized_le {α : Type*} {initTime T_ops C_ops Φ_final : ℝ≥0∞} {initPotential : ℕ}
    (ν₀ : PMF α) (pot : α → ℕ)
    (hpot₀ : ∀ p ∈ ν₀.support, pot p ≤ initPotential)
    (hamort : T_ops + Φ_final ≤ C_ops + ∑' p, ν₀ p * (pot p : ℝ≥0∞)) :
    initTime + T_ops + Φ_final ≤ initTime + (initPotential : ℝ≥0∞) + C_ops := by
  rw [add_assoc, add_assoc, add_comm (initPotential : ℝ≥0∞)]
  exact add_le_add le_rfl (hamort.trans (add_le_add le_rfl
    (Probability.PMF.tsum_mul_le_of_support ν₀ fun p hp => Nat.cast_le.mpr (hpot₀ p hp))))

end Cslib.DataStructure.SeedCoupled
