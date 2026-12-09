/-
Copyright (c) 2026 Samuel Schlesinger, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.ObliviousSequence
public import CslibFrontier.DataStructure.StateTransition.SeedCoupled
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Shared Oblivious-Sequence Records and Seed-Coupled Lifting

Machine-independent state, step-outcome, and transcript records for multi-operation distributional
execution of `Cslib.DataStructure.ObliviousSequenceSpec`, together with the generic embedding of a
seed-coupled relational `ExecSteps` telescope into `StateTransitionSpec.toObliviousSequenceSpec`.
Shared by the fixed-capacity and resizable randomized Word-RAM `ObliviousSequenceImpl` modules.

## Main definitions

* `LatentState`, `StepOutcome`, `SeqOutcome`, `SeqOutcome.ofLatentState`, `SeqOutcome.appendStep`:
  machine-polymorphic latent-state, single-step outcome, and accumulated-transcript records.
* `TraceLatent`, `TraceInitInv`: coupled `(seed, state, trace)` latent state and initial
  distributional invariant for lifting a relational state-transition certificate to an
  oblivious-sequence certificate.

## Main results

* `traceInitInv_map_init`: establishes `TraceInitInv` on an initialized `PMF (Seed × Machine)`.
* `toOblivious_steps_exec`: lifts a relational `ExecSteps` expected-amortized telescope into a
  model's oblivious-sequence execution relation, certifying both
  `(D.toObliviousSequenceSpec s₀).Contract` and the state-independent `opCharge` bound.

## References

* [M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomization and Probabilistic
  Techniques in Algorithms and Data Analysis*, Section 2.1][MitzenmacherUpfal2017]
-/

public section

namespace Cslib.DataStructure.SeedCoupled

open Cslib.Probability
open scoped ENNReal

universe u v z s w

/-! ### Machine-polymorphic oblivious-sequence execution records -/

/-- Coupled latent state and concrete machine state. -/
structure LatentState (Latent : Type z) (Machine : Type w) : Type (max z w) where
  /-- Internal latent state (such as a hash seed or coupled relational state). -/
  latent : Latent
  /-- Concrete machine state. -/
  data : Machine

/-- Outcome of a single oblivious operation step: updated latent state, updated concrete machine
state, and decoded operation observation. -/
structure StepOutcome (Latent : Type z) (α : Type v) (Machine : Type w) : Type (max v z w) where
  /-- Updated internal latent state. -/
  latent : Latent
  /-- Updated concrete machine state. -/
  data : Machine
  /-- Decoded observation returned by the operation. -/
  result : α

/-- Outcome of a multi-operation oblivious sequence: current latent state, concrete machine state,
and accumulated input-output transcript `List (Sigma Result)`. -/
structure SeqOutcome (Latent : Type z) {Op : Type u} (Result : Op → Type v) (Machine : Type w) :
    Type (max u v z w) where
  /-- Current internal latent state. -/
  latent : Latent
  /-- Current concrete machine state. -/
  data : Machine
  /-- Accumulated input-output transcript of operations executed so far. -/
  transcript : List (Sigma Result)

/-- Initialize a `SeqOutcome` from a `LatentState` with an empty transcript `[]`. -/
@[expose] def SeqOutcome.ofLatentState {Latent : Type z} {Op : Type u}
    {Result : Op → Type v} {Machine : Type w}
    (t : LatentState Latent Machine) : SeqOutcome Latent Result Machine where
  latent := t.latent
  data := t.data
  transcript := []

/-- Append a single operation outcome `q : StepOutcome Latent (Result o) Machine` to `t`. -/
@[expose] def SeqOutcome.appendStep {Latent : Type z} {Op : Type u}
    {Result : Op → Type v} {Machine : Type w}
    (t : SeqOutcome Latent Result Machine) (o : Op) (q : StepOutcome Latent (Result o) Machine) :
    SeqOutcome Latent Result Machine where
  latent := q.latent
  data := q.data
  transcript := t.transcript ++ [⟨o, q.result⟩]

/-! ### Lifting relational `ExecSteps` to `toObliviousSequenceSpec` -/

/-- Coupled latent seed, current abstract state, and accumulated relational transcript prefix for
embedding a seed-coupled state-transition certificate into an oblivious-sequence certificate. -/
structure TraceLatent (D : StateTransitionSpec.{u, v, z}) (Seed : Type s) :
    Type (max u v z s) where
  /-- Latent random seed from the underlying state-transition certificate. -/
  seed : Seed
  /-- Current abstract state of `D`. -/
  state : D.State
  /-- Relational execution transcript accumulated since the initial state. -/
  trace : D.Transcript

/-- Initial distributional invariant for embedding a seed-coupled state-transition certificate at
`s₀` into an oblivious-sequence certificate over `TraceLatent D Seed`. -/
@[expose] def TraceInitInv {D : StateTransitionSpec.{u, v, z}} {Seed : Type s} {Machine : Type w}
    (s₀ : D.State) (sc : SeedConstraint Seed D.State)
    (rep : Seed → D.State → Machine → Prop) (potential : Seed → Machine → ℕ) (initPotential : ℕ)
    (ν₀ : PMF (LatentState (TraceLatent D Seed) Machine)) : Prop :=
  (∀ θ, (ν₀.map fun t => t.latent.seed) θ ≤ sc.slack * sc.lawAt s₀ θ) ∧
  ∀ t ∈ ν₀.support,
    t.latent.state = s₀ ∧ t.latent.trace = [] ∧
    rep t.latent.seed s₀ t.data ∧ potential t.latent.seed t.data ≤ initPotential

/-- Lifting an initial coupled distribution `ν₀ : PMF (Seed × Machine)` with empty transcript `[]`
at abstract state `s₀` satisfies `TraceInitInv`. -/
theorem traceInitInv_map_init {D : StateTransitionSpec.{u, v, z}}
    {Seed : Type s} {Machine : Type w}
    {s₀ : D.State} {sc : SeedConstraint Seed D.State}
    {rep : Seed → D.State → Machine → Prop} {potential : Seed → Machine → ℕ} {initPotential : ℕ}
    {ν₀ : PMF (Seed × Machine)}
    (hseed : ∀ θ, (ν₀.map Prod.fst) θ ≤ sc.slack * sc.lawAt s₀ θ)
    (hsupp : ∀ p ∈ ν₀.support, rep p.1 s₀ p.2 ∧ potential p.1 p.2 ≤ initPotential) :
    TraceInitInv s₀ sc rep potential initPotential
      (ν₀.map fun p => (⟨⟨p.1, s₀, []⟩, p.2⟩ : LatentState (TraceLatent D Seed) Machine)) := by
  refine ⟨fun θ => by rw [PMF.map_comp]; exact hseed θ, fun _ ht => ?_⟩
  obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
  exact ⟨rfl, rfl, hsupp p hp⟩

private def projSeq {D : StateTransitionSpec.{u, v, z}} {Seed : Type s} {Machine : Type w}
    (t : SeqOutcome (TraceLatent D Seed) D.Result Machine) :
    CoupledState Seed D.State Machine :=
  ⟨t.latent.seed, t.latent.state, t.data⟩

section ToOblivious

variable {D : StateTransitionSpec.{u, v, z}} {Seed : Type s} {Machine : Type w} {s₀ : D.State}
  {charge : D.State → D.Op → ℕ}
  {stepExec : D.State → D.Op → Machine → PMF Machine → ℝ≥0∞ → Prop}
  {post : (o : D.Op) → Machine → Seed → D.State → Machine → D.Result o → Prop}
  {rep : Seed → D.State → Machine → Prop}
  (decode : (o : D.Op) → Machine → Option (D.Result o))
  (opCharge : D.Op → ℕ)
  (hcharge : ∀ st o, D.valid st o → charge st o ≤ opCharge o)
  (hpost : ∀ {o x θ' st' y a}, post o x θ' st' y a → decode o y = some a ∧ rep θ' st' y)
  (oblExec : List D.Op → List D.Op →
    PMF (SeqOutcome (TraceLatent D Seed) D.Result Machine) →
    PMF (SeqOutcome (TraceLatent D Seed) D.Result Machine) → ℝ≥0∞ → Prop)
  (oblStep : List D.Op → D.Op → Machine → PMF Machine → ℝ≥0∞ → Prop)
  (oblPost : List D.Op → (o : D.Op) → Machine → Machine → D.Result o → Prop)
  (empty : ∀ prefOps ν, oblExec prefOps [] ν ν 0)
  (extend : ∀ {prefOps o os ν ν_final}
    {μ_step : SeqOutcome (TraceLatent D Seed) D.Result Machine →
      PMF (StepOutcome (TraceLatent D Seed) (D.Result o) Machine)}
    {T_step : SeqOutcome (TraceLatent D Seed) D.Result Machine → ℝ≥0∞} {T_rest : ℝ≥0∞},
    (∀ t ∈ ν.support,
      oblStep prefOps o t.data ((μ_step t).map StepOutcome.data) (T_step t) ∧
      ∀ q ∈ (μ_step t).support, oblPost prefOps o t.data q.data q.result) →
    oblExec (prefOps ++ [o]) os (ν.bind fun t => (μ_step t).map (t.appendStep o)) ν_final T_rest →
    oblExec prefOps (o :: os) ν ν_final ((∑' t, ν t * T_step t) + T_rest))
  (hlift_exec : ∀ {tr st o θ x μ T},
    D.ValidTranscript s₀ tr st → D.valid st o → rep θ st x →
    stepExec st o x μ T → oblStep tr.ops o x μ T)
  (hlift_post : ∀ {tr : D.Transcript} {o x θ' st' y a},
    D.ValidTranscript s₀ (tr ++ [⟨o, a, st'⟩]) st' →
    post o x θ' st' y a → oblPost tr.ops o x y a)

include hcharge hpost empty extend hlift_exec hlift_post in
private theorem execSteps_toOblivious
    {remOps : List D.Op} {ν_rel ν_final_rel : PMF (CoupledState Seed D.State Machine)}
    {T_ops C_ops : ℝ≥0∞}
    (hex : ExecSteps charge stepExec post remOps ν_rel ν_final_rel T_ops C_ops)
    (prefOps : List D.Op) (ν : PMF (SeqOutcome (TraceLatent D Seed) D.Result Machine))
    (hproj : ν.map projSeq = ν_rel)
    (hsupp : ∀ t ∈ ν.support,
      t.latent.trace.ops = prefOps ∧ t.latent.trace.labels = t.transcript ∧
      D.ValidTranscript s₀ t.latent.trace t.latent.state ∧
      D.ValidOpSeq t.latent.state remOps ∧ rep t.latent.seed t.latent.state t.data) :
    ∃ ν_final : PMF (SeqOutcome (TraceLatent D Seed) D.Result Machine),
      oblExec prefOps remOps ν ν_final T_ops ∧
      (∀ t ∈ ν_final.support,
        t.latent.trace.ops = prefOps ++ remOps ∧ t.latent.trace.labels = t.transcript ∧
        D.ValidTranscript s₀ t.latent.trace t.latent.state) ∧
      C_ops ≤ (((remOps.map opCharge).sum : ℕ) : ℝ≥0∞) := by
  induction hex generalizing prefOps ν with
  | nil _ =>
    refine ⟨ν, empty prefOps ν, fun t ht => ?_, zero_le⟩
    obtain ⟨hops, hlbl, htr, _⟩ := hsupp t ht
    exact ⟨hops.trans (List.append_nil _).symm, hlbl, htr⟩
  | @cons o os ν_rel ν_final_rel μ_rel T_rel T_rest C_rest hstep _ ih =>
    subst hproj
    have hmem : ∀ t ∈ ν.support, projSeq t ∈ (ν.map projSeq).support :=
      fun t ht => (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩
    have h_a_nonempty : Nonempty (D.Result o) := by
      obtain ⟨t₀, ht₀⟩ := ν.support_nonempty
      obtain ⟨q₀, hq₀⟩ := (μ_rel (projSeq t₀)).support_nonempty
      exact ((hstep _ (hmem t₀ ht₀)).2 q₀ hq₀).nonempty
    let outOf (q : CoupledState Seed D.State Machine) : D.Result o :=
      (decode o q.data).getD (Classical.choice h_a_nonempty)
    let liftStep (t : SeqOutcome (TraceLatent D Seed) D.Result Machine)
        (q : CoupledState Seed D.State Machine) :
        StepOutcome (TraceLatent D Seed) (D.Result o) Machine :=
      ⟨⟨q.seed, q.state, t.latent.trace ++ [⟨o, outOf q, q.state⟩]⟩, q.data, outOf q⟩
    let μ_step (t : SeqOutcome (TraceLatent D Seed) D.Result Machine) :=
      (μ_rel (projSeq t)).map (liftStep t)
    let ν₁ := ν.bind fun t => (μ_step t).map (t.appendStep o)
    have hproj₁ : ν₁.map projSeq = (ν.map projSeq).bind μ_rel := by
      simp only [ν₁, μ_step, PMF.map_bind, PMF.bind_map, PMF.map_comp]
      exact congrArg (ν.bind ·) (funext fun t => PMF.map_id (μ_rel (projSeq t)))
    have hsupp₁ : ∀ u ∈ ν₁.support,
        u.latent.trace.ops = prefOps ++ [o] ∧ u.latent.trace.labels = u.transcript ∧
        D.ValidTranscript s₀ u.latent.trace u.latent.state ∧
        D.ValidOpSeq u.latent.state os ∧ rep u.latent.seed u.latent.state u.data := by
      simp only [ν₁, μ_step, Probability.PMF.forall_mem_support_bind, PMF.support_map,
        Set.forall_mem_image]
      intro t ht q hq
      obtain ⟨hops_t, hlbl_t, htr_t, hv_t, _⟩ := hsupp t ht
      obtain ⟨a, hstep_a, hp_a⟩ := (hstep _ (hmem t ht)).2 q hq
      obtain ⟨hdec_a, hrep_q⟩ := hpost hp_a
      refine ⟨by simp [SeqOutcome.appendStep, liftStep, hops_t],
        by simp [SeqOutcome.appendStep, liftStep, hlbl_t], ?_, hv_t.2 q.state a hstep_a, hrep_q⟩
      simpa only [SeqOutcome.appendStep, liftStep, outOf, hdec_a, Option.getD_some] using
        htr_t.append (.cons ⟨o, a, q.state⟩ hv_t.1 hstep_a (.nil q.state))
    obtain ⟨ν_final, hex_rest, htr_final, hC_rest⟩ := ih (prefOps ++ [o]) ν₁ hproj₁ hsupp₁
    refine ⟨ν_final, ?_, fun t ht => (htr_final t ht).imp_left fun h => by simp [h], ?_⟩
    · rw [Probability.PMF.tsum_map_mul]
      refine extend (μ_step := μ_step) (T_step := fun t => T_rel (projSeq t))
        (fun t ht => ?_) hex_rest
      obtain ⟨hops_t, _, htr_t, hv_t, hrep_t⟩ := hsupp t ht
      obtain ⟨he_rel, hq_rel⟩ := hstep _ (hmem t ht)
      refine ⟨?_, fun u hu => ?_⟩
      · dsimp only [μ_step]
        rw [PMF.map_comp, ← hops_t]
        exact hlift_exec htr_t hv_t.1 hrep_t he_rel
      · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hu
        obtain ⟨a, hstep_a, hp_a⟩ := hq_rel q hq
        have hout : outOf q = a := by simp [outOf, (hpost hp_a).1]
        dsimp only [liftStep]
        rw [hout, ← hops_t]
        exact hlift_post (htr_t.append (.cons ⟨o, a, q.state⟩ hv_t.1 hstep_a (.nil q.state))) hp_a
    · rw [List.map_cons, List.sum_cons, Nat.cast_add, Probability.PMF.tsum_map_mul]
      exact add_le_add (Probability.PMF.tsum_mul_le_of_support ν fun t ht =>
        Nat.cast_le.mpr (hcharge _ o (hsupp t ht).2.2.2.1.1)) hC_rest

include hcharge hpost empty extend hlift_exec hlift_post in
/-- Lift a relational `ExecSteps` expected-amortized telescope from a `TraceInitInv` initial
distribution into a model's oblivious-sequence execution relation `oblExec`, proving the zero-error
transcript contract `(D.toObliviousSequenceSpec s₀).Contract ops` and the expected-cost bound
`initPotential + (ops.map opCharge).sum`. -/
theorem toOblivious_steps_exec
    {sc : SeedConstraint Seed D.State} {singleState : Prop}
    {potential : Seed → Machine → ℕ} {initPotential : ℕ}
    (ops : List D.Op) (ν₀ : PMF (LatentState (TraceLatent D Seed) Machine))
    (hv : D.ValidOpSeq s₀ ops)
    (hinv : TraceInitInv s₀ sc rep potential initPotential ν₀)
    (hsteps : ∀ (ν_rel : PMF (CoupledState Seed D.State Machine)),
      (∀ t ∈ ν_rel.support, t.state = s₀) →
      sc.Holds CoupledState.seed CoupledState.state ν_rel →
      (∀ t ∈ ν_rel.support, rep t.seed t.state t.data) →
      SingleStateSupport CoupledState.state singleState ν_rel →
      AmortizedSeq sc rep potential (ExecSteps charge stepExec post) ops ν_rel
        (∑' t, ν_rel t * (potential t.seed t.data : ℝ≥0∞))) :
    ∃ (ν_final : PMF (SeqOutcome (TraceLatent D Seed) D.Result Machine)) (T_ops : ℝ≥0∞),
      oblExec [] ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      (D.toObliviousSequenceSpec s₀).Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_ops ≤ (initPotential : ℝ≥0∞) + ((ops.map opCharge).sum : ℝ≥0∞) := by
  obtain ⟨hseed₀, hsupp₀⟩ := hinv
  let ν_seq : PMF (SeqOutcome (TraceLatent D Seed) D.Result Machine) :=
    ν₀.map SeqOutcome.ofLatentState
  let ν_rel : PMF (CoupledState Seed D.State Machine) := ν_seq.map projSeq
  have hsupp_seq : ∀ t ∈ ν_seq.support,
      t.latent.trace.ops = [] ∧ t.latent.trace.labels = t.transcript ∧
      D.ValidTranscript s₀ t.latent.trace t.latent.state ∧
      D.ValidOpSeq t.latent.state ops ∧ rep t.latent.seed t.latent.state t.data := by
    intro _ ht
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    obtain ⟨hs_u, htr_u, hrep_u, _⟩ := hsupp₀ u hu
    dsimp only [SeqOutcome.ofLatentState]
    rw [hs_u, htr_u]
    exact ⟨rfl, rfl, .nil s₀, hv, hrep_u⟩
  have hs₀ : ∀ t ∈ ν_rel.support, t.state = s₀ := by
    simp only [ν_rel, ν_seq, PMF.support_map, Set.forall_mem_image]
    exact fun v hv_m => (hsupp₀ v hv_m).1
  have hseed_rel : sc.Holds CoupledState.seed CoupledState.state ν_rel :=
    (sc.holds_iff_of_single hs₀).mpr fun θ => by
      dsimp only [ν_rel, ν_seq]
      rw [PMF.map_comp, PMF.map_comp]
      exact hseed₀ θ
  have hrep_rel : ∀ t ∈ ν_rel.support, rep t.seed t.state t.data := fun _ ht => by
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    exact (hsupp_seq u hu).2.2.2.2
  obtain ⟨_, T_ops, C_ops, hex_rel, _, _, hamort⟩ :=
    hsteps ν_rel hs₀ hseed_rel hrep_rel (fun _ => ⟨s₀, hs₀⟩)
  obtain ⟨ν_final, hex, htr_final, hC_ops⟩ :=
    execSteps_toOblivious (s₀ := s₀) (rep := rep) decode opCharge hcharge @hpost
      oblExec oblStep oblPost empty @extend @hlift_exec @hlift_post hex_rel [] ν_seq rfl hsupp_seq
  have hpot₀ : (∑' t, ν_rel t * (potential t.seed t.data : ℝ≥0∞)) ≤ (initPotential : ℝ≥0∞) := by
    dsimp only [ν_rel, ν_seq]
    rw [Probability.PMF.tsum_map_mul, Probability.PMF.tsum_map_mul]
    exact Probability.PMF.tsum_mul_le_of_support ν₀ fun u hu =>
      Nat.cast_le.mpr (hsupp₀ u hu).2.2.2
  refine ⟨ν_final, T_ops, hex, fun out hout => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hout
    obtain ⟨hops_q, hlbl_q, htr_q⟩ := htr_final q hq
    exact ⟨q.latent.trace, q.latent.state, hops_q.trans (List.nil_append _), hlbl_q, htr_q⟩
  · rw [add_comm]
    exact le_self_add.trans (hamort.trans (add_le_add hC_ops hpot₀))

end ToOblivious

end Cslib.DataStructure.SeedCoupled
