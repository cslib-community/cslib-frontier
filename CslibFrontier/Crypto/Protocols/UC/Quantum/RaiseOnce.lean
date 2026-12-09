/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Invariant
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Bad flags with several raise points, each raised at most once

A bad event `bad s := ∃ i ∈ I, flag i s` on the state of a machine `M` with imports, run in front
of every closed `H`. Each flag `i` has a raise point: from a state where it is down and *armed*,
the raising activation has the shape `p >>= fun c => sample (μ c) >>= k c`, and it ends with the
flag up only if `B c x` holds for the sampled `x`, with `μ c {x | B c x} ≤ δ` for every `c`. The
raise disarms the flag, every other activation keeps it down, and nothing re-arms it. The
hypotheses need only hold on states with an invariant `Inv` (`QMachine.Preserves`). Then
`Pr[bad (M's final state)] ≤ Σ_{i ∈ I} δ i` (`QMachine.succProbability_comp_bad_le`).

The proof is a supermartingale argument: the potential `1` on raised states, `δ` on armed ones,
`0` elsewhere (and `⊤` off the invariant) does not grow in expectation under any activation,
against any stateful oracle (`QMachine.Supermartingale`), hence not along any run
(`QMachine.runState_supermart`).

## Main definitions

* `QMachine.Supermartingale M Φ`: every activation of `M`, against every stateful oracle, does not
  increase the expectation of `Φ` on `M`'s state.
* `QMachine.RaisesOnce M Inv armed flag δ`: the hypotheses of one raise point.
* `raisePot`, `raisePotInv`: the potential of a raise point.

## Main results

* `Cslib.ProbOracleComp.runWith_supermart`: a stateful oracle whose calls do not increase a
  potential in expectation does not increase it along a run.
* `QMachine.Supermartingale.comp`, `QMachine.runState_supermart`,
  `QMachine.runState_comp_supermart`: supermartingales through composition and along runs.
* `QMachine.RaisesOnce.supermartingale`: the potential of a raise point.
* `QMachine.prob_flag_le`, `QMachine.prob_comp_flag_le`: one flag.
* `QMachine.succProbability_bad_le`, `QMachine.succProbability_comp_bad_le`: several flags, summed.
-/

public section

open scoped ENNReal NNReal

open Cslib.Probability.PMF (tsum_bind_mul tsum_map_mul tsum_pure_mul tsum_mul_const
  tsum_mul_mono_support tsum_mul_le_of_support toOuterMeasure_le_one
  toOuterMeasure_eq_tsum_mul_indicator bind_pure_decide_apply_true)

namespace Cslib.ProbOracleComp

variable {Query τ α : Type} {spec : Query → Type}

/-- **A run against a stateful oracle whose calls do not increase `Φ` in expectation** does not
increase it. -/
theorem runWith_supermart (o : (q : Query) → StateT τ PMF (spec q)) (Φ : τ → ℝ≥0∞)
    (ho : ∀ q t, ∑' y, o q t y * Φ y.2 ≤ Φ t) (Z : ProbOracleComp spec α) (t : τ) :
    ∑' y, runWith o Z t y * Φ y.2 ≤ Φ t := by
  induction Z using ProbOracleComp.induction generalizing t with
  | pure a =>
    rw [runWith_pure, tsum_pure_mul]
  | sample_bind n cont ih =>
    rw [runWith_sample_bind, tsum_bind_mul]
    exact tsum_mul_le_of_support _ fun i _ => ih i t
  | query_bind q cont ih =>
    rw [runWith_bind, runWith_query, tsum_bind_mul]
    exact (tsum_mul_mono_support _ fun x _ => ih x.1 x.2).trans (ho q t)

end Cslib.ProbOracleComp

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {O OA OP : Type} {ιI ιJ ιE : Type} {LI : ιI → Type} {I : ιI → Type}
  {LJ : ιJ → Type} {J : ιJ → Type} {LE : ιE → Type} {E : ιE → Type} {α : Type}

/-! ### The potential of a raise point -/

open Classical in
/-- The potential of a raise point: `1` raised, `δ` armed, `0` otherwise. -/
noncomputable def raisePot {σ : Type} (armed flag : σ → Prop) (δ : ℝ≥0∞) (s : σ) : ℝ≥0∞ :=
  if flag s then 1 else if armed s then δ else 0

open Classical in
/-- The potential of a raise point on the states `Inv`, `⊤` off the invariant. -/
noncomputable def raisePotInv {σ : Type} (Inv armed flag : σ → Prop) (δ : ℝ≥0∞) (s : σ) :
    ℝ≥0∞ :=
  if Inv s then raisePot armed flag δ s else ⊤

private theorem raisePot_le_one {σ : Type} {armed flag : σ → Prop} {δ : ℝ≥0∞} (hδ : δ ≤ 1)
    (s : σ) : raisePot armed flag δ s ≤ 1 := by
  unfold raisePot
  split_ifs <;> simp [hδ]

/-- On the states `Inv`, a raised flag has potential `1`. -/
private theorem indicator_le_raisePotInv {σ : Type} {Inv armed flag : σ → Prop} {δ : ℝ≥0∞}
    {s : σ} (hs : Inv s) : {s | flag s}.indicator 1 s ≤ raisePotInv Inv armed flag δ s := by
  by_cases hf : flag s
  · simp [raisePotInv, raisePot, hs, hf]
  · simp [hf]

/-- A bound in `ℝ≥0∞` on the probability of `true` bounds the success probability. -/
private theorem succProbability_le_of {g : Crypto.Game} {δ : ℝ≥0} (h : g true ≤ δ) :
    Crypto.Game.succProbability g ≤ δ :=
  (ENNReal.toNNReal_mono ENNReal.coe_ne_top h).trans_eq (ENNReal.toNNReal_coe δ)

namespace QMachine

/-! ### Supermartingales -/

/-- **`Φ` is a supermartingale of `M`**: every activation of `M`, against every stateful oracle
answering its device operations and import calls, ends in states whose expected `Φ` is at most
`Φ` of the starting state. -/
@[expose] def Supermartingale (M : QMachine O LI I LE E) (Φ : M.State → ℝ≥0∞) : Prop :=
  ∀ (q : ιE) (s : M.State) {τ : Type}
    (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) LI I x)) (t : τ),
    ∑' x, ProbOracleComp.runWith oracle ((M.handle q).run s) t x * Φ (activationState x) ≤ Φ s

/-- **Supermartingales pass through composition**, on the outer machine's component. -/
theorem Supermartingale.comp {M : QMachine OA LJ J LE E} {Φ : M.State → ℝ≥0∞}
    (h : M.Supermartingale Φ) (H : QMachine OP LI I LJ J) :
    (M.comp H).Supermartingale fun s => Φ s.1 := by
  rintro q ⟨sM, sH⟩ τ o t
  obtain ⟨o', ho'⟩ := runWith_comp_handle_outer M H q sM sH o t
  rw [ho', tsum_map_mul]
  exact h q sM o' (sH, t)

section Run

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **The expected potential of the final state** of a closed machine is at most that of its
initial state. -/
theorem runState_supermart [Wires O]
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) {Φ : M.State → ℝ≥0∞}
    (h : M.Supermartingale Φ) (Z : ProbOracleComp (QPorts WZ LE E) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ∑' x, M.runState Z ρ x * Φ x.2 ≤ ∑' s, M.init.eval s * Φ s := by
  rw [QMachine.runState_eq_closedCall, tsum_bind_mul]
  refine tsum_mul_mono_support _ fun s _ => ?_
  rw [tsum_map_mul]
  refine ProbOracleComp.runWith_supermart (QMachine.closedCall M WZ Ref) (fun st => Φ st.1) ?_ Z _
  rintro (op | ⟨i, e⟩) st
  · rw [QMachine.closedCall_inl, tsum_map_mul]
    exact (tsum_mul_const _ (Φ st.1)).le
  · rw [QMachine.closedCall_inr_eq_map, tsum_map_mul]
    exact h i st.1 _ st.2

/-- **The expected potential of the outer machine's final state** in a composition with a closed
machine is at most that of its initial state. -/
theorem runState_comp_supermart [Wires OA] [Wires OP] (M : QMachine OA LJ J LE E)
    (H : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty LJ J) {Φ : M.State → ℝ≥0∞}
    (h : M.Supermartingale Φ) (Z : ProbOracleComp (QPorts WZ LE E) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ∑' x, (M.comp H).runState Z ρ x * Φ (outerState x) ≤ ∑' s, M.init.eval s * Φ s := by
  refine (runState_supermart (M.comp H) (h.comp H) Z ρ).trans_eq ?_
  rw [comp_init_eval, tsum_bind_mul]
  simp only [tsum_map_mul]
  exact tsum_mul_const _ _

end Run

/-! ### One raise point -/

/-- **One raise point**, on the states `Inv`. `flag` is down at `init`, and `Inv` holds there and
is preserved. From a state `Inv` with the flag down, an activation either

* keeps the flag down on every possible result, and does not arm it; or
* starts from an armed state and has the shape `p >>= fun c => sample (μ c) >>= k c`, where
  `μ c {x | B c x} ≤ δ` for every `c`, and every possible result of `k c x` is disarmed, with the
  flag up only if `B c x`.

The bad predicate `B c` may depend on `c`, a value produced earlier in the same activation. -/
structure RaisesOnce (M : QMachine O LI I LE E) (Inv armed flag : M.State → Prop) (δ : ℝ≥0∞) :
    Prop where
  /-- `Inv` holds, and the flag is down, at `init`. -/
  init : ∀ s ∈ M.init.eval.support, Inv s ∧ ¬flag s
  /-- `Inv` is preserved. -/
  inv : M.Preserves Inv
  /-- Every activation from a state `Inv` with the flag down keeps it down without arming it, or
  is the raise point. -/
  step : ∀ q s, Inv s → ¬flag s →
    (∀ x ∈ OracleComp.support ((M.handle q).run s), ¬flag x.2 ∧ (armed x.2 → armed s)) ∨
    (armed s ∧ ∃ (γ β : Type) (p : ProbOracleComp (QPorts (O ⊕ LE q) LI I) γ)
      (μ : γ → ProbComp β) (B : γ → β → Prop)
      (k : γ → β → ProbOracleComp (QPorts (O ⊕ LE q) LI I) (E q × M.State)),
      (M.handle q).run s = (p >>= fun c => ProbOracleComp.sample (μ c) >>= k c) ∧
      (∀ c, (μ c).eval.toOuterMeasure {x | B c x} ≤ δ) ∧
      ∀ c x, ∀ y ∈ OracleComp.support (k c x), ¬armed y.2 ∧ (flag y.2 → B c x))

/-- **The potential of a raise point is a supermartingale** (for `δ ≤ 1`). -/
theorem RaisesOnce.supermartingale {M : QMachine O LI I LE E} {Inv armed flag : M.State → Prop}
    {δ : ℝ≥0∞} (h : M.RaisesOnce Inv armed flag δ) (hδ : δ ≤ 1) :
    M.Supermartingale (raisePotInv Inv armed flag δ) := by
  intro q s τ o t
  by_cases hs : Inv s
  swap
  · simp [raisePotInv, hs]
  have hsupp : ∀ x ∈ (ProbOracleComp.runWith o ((M.handle q).run s) t).support,
      raisePotInv Inv armed flag δ x.1.2 = raisePot armed flag δ x.1.2 := fun x hx => by
    simp [raisePotInv, h.inv q s hs o t x hx]
  rw [Cslib.Probability.PMF.tsum_mul_congr_support _ hsupp]
  have hS : raisePotInv Inv armed flag δ s = raisePot armed flag δ s := by simp [raisePotInv, hs]
  rw [hS]
  by_cases hf : flag s
  · have h1 : raisePot armed flag δ s = 1 := by simp [raisePot, hf]
    rw [h1]
    exact tsum_mul_le_of_support _ fun x _ => raisePot_le_one hδ _
  rcases h.step q s hs hf with hkeep | ⟨ha, γ, β, p, μ, B, k, hk, hμ, hB⟩
  · refine tsum_mul_le_of_support _ fun x hx => ?_
    obtain ⟨hfx, hax⟩ := hkeep x.1 (ProbOracleComp.mem_support_of_mem o (s := t) (s' := x.2) hx)
    by_cases ha : armed s
    · simp only [raisePot, hfx, hf, ha, ite_false, ite_true]
      split_ifs <;> simp
    · have hax' : ¬armed x.1.2 := fun h' => ha (hax h')
      simp [raisePot, hfx, hax']
  · have hδs : raisePot armed flag δ s = δ := by simp [raisePot, hf, ha]
    rw [hδs, hk, ProbOracleComp.runWith_bind, tsum_bind_mul]
    refine tsum_mul_le_of_support _ fun z _ => ?_
    rw [ProbOracleComp.runWith_sample_bind, tsum_bind_mul]
    refine le_trans ?_ (hμ z.1)
    rw [toOuterMeasure_eq_tsum_mul_indicator]
    refine tsum_mul_mono_support _ fun x _ => ?_
    refine tsum_mul_le_of_support _ fun y hy => ?_
    obtain ⟨hay, hfy⟩ :=
      hB z.1 x y.1 (ProbOracleComp.mem_support_of_mem o (s := z.2) (s' := y.2) hy)
    by_cases hfy' : flag y.1.2
    · simp [raisePot, hfy', Set.indicator, hfy hfy']
    · simp [raisePot, hfy', hay]

/-- At `init`, the potential is at most `δ`. -/
private theorem raisePotInv_init {M : QMachine O LI I LE E} {Inv armed flag : M.State → Prop}
    {δ : ℝ≥0∞} (h : M.RaisesOnce Inv armed flag δ) :
    ∑' s, M.init.eval s * raisePotInv Inv armed flag δ s ≤ δ := by
  refine tsum_mul_le_of_support _ fun s hs => ?_
  obtain ⟨hi, hf⟩ := h.init s hs
  simp only [raisePotInv, hi, ite_true, raisePot, hf, ite_false]
  split_ifs <;> simp

section Run

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **One raise point, closed machine**: the probability that the flag is up in the final state
is at most `δ`. -/
theorem prob_flag_le [Wires O]
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    {Inv armed flag : M.State → Prop} {δ : ℝ≥0∞} (h : M.RaisesOnce Inv armed flag δ)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (M.runState Z ρ).toOuterMeasure {x | flag x.2} ≤ δ := by
  by_cases hδ : δ ≤ 1
  swap
  · exact (toOuterMeasure_le_one _ _).trans (le_of_not_ge hδ)
  rw [toOuterMeasure_eq_tsum_mul_indicator]
  have hinv := runState_support_inv M Inv (fun s hs => (h.init s hs).1) h.inv Z ρ
  refine le_trans ?_ ((runState_supermart M (h.supermartingale hδ) Z ρ).trans
    (raisePotInv_init h))
  refine tsum_mul_mono_support _ fun x hx => ?_
  exact indicator_le_raisePotInv (s := x.2) (hinv x hx)

/-- **One raise point, through composition**: for every closed `H`, the probability that the flag
of the outer machine is up in the final state is at most `δ`. -/
theorem prob_comp_flag_le [Wires OA] [Wires OP] (M : QMachine OA LJ J LE E)
    (H : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty LJ J)
    {Inv armed flag : M.State → Prop} {δ : ℝ≥0∞} (h : M.RaisesOnce Inv armed flag δ)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ((M.comp H).runState Z ρ).toOuterMeasure {x | flag (outerState x)} ≤ δ := by
  by_cases hδ : δ ≤ 1
  swap
  · exact (toOuterMeasure_le_one _ _).trans (le_of_not_ge hδ)
  rw [toOuterMeasure_eq_tsum_mul_indicator]
  have hinv := runState_comp_support_inv M H Inv (fun s hs => (h.init s hs).1) h.inv Z ρ
  refine le_trans ?_ ((runState_comp_supermart M H (h.supermartingale hδ) Z ρ).trans
    (raisePotInv_init h))
  refine tsum_mul_mono_support _ fun x hx => ?_
  exact indicator_le_raisePotInv (s := x.2.1) (hinv x hx)

/-- **Several raise points, closed machine**: if every flag `i ∈ I` has a raise point with bound
`δ i` (each on its own invariant `Inv i`), and `bad` implies some flag, then the probability that
the final state is bad is at most `Σ_{i ∈ I} δ i`. -/
theorem succProbability_bad_le [Wires O]
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) {ι : Type} (Is : Finset ι)
    (Inv armed flag : ι → M.State → Prop) (δ : ι → ℝ≥0)
    (h : ∀ i ∈ Is, M.RaisesOnce (Inv i) (armed i) (flag i) (δ i)) (bad : M.State → Prop)
    [DecidablePred bad] (hbad : ∀ s, bad s → ∃ i ∈ Is, flag i s)
    (Z : ProbOracleComp (QPorts WZ LE E) Bool) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    Crypto.Game.succProbability ((M.runState Z ρ).map fun x => decide (bad x.2)) ≤
      ∑ i ∈ Is, δ i := by
  refine succProbability_le_of ?_
  rw [PMF.map, Function.comp_def,
    bind_pure_decide_apply_true _ (fun x : Bool × M.State => bad x.2)]
  push_cast
  calc (M.runState Z ρ).toOuterMeasure {x | bad x.2}
      ≤ (M.runState Z ρ).toOuterMeasure (⋃ i ∈ Is, {x | flag i x.2}) := by
        refine MeasureTheory.measure_mono fun x hx => ?_
        obtain ⟨i, hi, hf⟩ := hbad x.2 hx
        exact Set.mem_biUnion hi hf
    _ ≤ ∑ i ∈ Is, (M.runState Z ρ).toOuterMeasure {x | flag i x.2} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Is, (δ i : ℝ≥0∞) :=
        Finset.sum_le_sum fun i hi => prob_flag_le M (h i hi) Z ρ

/-- **Several raise points, through composition**: for every closed `H`, if every flag `i ∈ I` of
the outer machine `M` has a raise point with bound `δ i`, and `bad` implies some flag, then the
probability that `M`'s final state is bad is at most `Σ_{i ∈ I} δ i`. This bounds the right side
of the identical-until-bad lemma through composition
(`QMachine.advantage_run_comp_le_of_identicalUntilBad`). -/
theorem succProbability_comp_bad_le [Wires OA] [Wires OP] (M : QMachine OA LJ J LE E)
    (H : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty LJ J) {ι : Type} (Is : Finset ι)
    (Inv armed flag : ι → M.State → Prop) (δ : ι → ℝ≥0)
    (h : ∀ i ∈ Is, M.RaisesOnce (Inv i) (armed i) (flag i) (δ i)) (bad : M.State → Prop)
    [DecidablePred bad] (hbad : ∀ s, bad s → ∃ i ∈ Is, flag i s)
    (Z : ProbOracleComp (QPorts WZ LE E) Bool) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    Crypto.Game.succProbability
        (((M.comp H).runState Z ρ).map fun x => decide (bad (outerState x))) ≤
      ∑ i ∈ Is, δ i := by
  refine succProbability_le_of ?_
  rw [PMF.map, Function.comp_def,
    bind_pure_decide_apply_true _ (fun x : Bool × (M.State × H.State) => bad x.2.1)]
  push_cast
  calc ((M.comp H).runState Z ρ).toOuterMeasure {x | bad x.2.1}
      ≤ ((M.comp H).runState Z ρ).toOuterMeasure (⋃ i ∈ Is, {x | flag i x.2.1}) := by
        refine MeasureTheory.measure_mono fun x hx => ?_
        obtain ⟨i, hi, hf⟩ := hbad x.2.1 hx
        exact Set.mem_biUnion hi hf
    _ ≤ ∑ i ∈ Is, ((M.comp H).runState Z ρ).toOuterMeasure {x | flag i x.2.1} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Is, (δ i : ℝ≥0∞) :=
        Finset.sum_le_sum fun i hi => prob_comp_flag_le M H (h i hi) Z ρ

end Run

end QMachine

end Cslib.Crypto.Protocols.UC.Quantum
