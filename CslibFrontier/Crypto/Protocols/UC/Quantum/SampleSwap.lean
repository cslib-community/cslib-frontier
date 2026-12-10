/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ClosedRun
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Swapping a sample costs its total variation

Two closed machines on one state, with one initial law, whose activations differ only in the law
of what they sample, are told apart by every program with advantage at most the total variation
that the run accumulates. This is the twin, for statistical distance, of the observational step of
`QMachine.run_eq_of_kernel`: the hypotheses are per activation and stated against every stateful
oracle, so the activations between the swapped ones may act on the device; the proof carries the
device state through an induction on the program.

**Potentials.** The distance accumulated along a run is measured by a potential `g` on the
machine's state. From each state `s`, the two activations of `q` are within statistical distance
`δ q s` (`Cslib.Probability.CloseTo`), and the first activation raises `g` by at least `δ q s`:
`g s + δ q s ≤ g s'` for every state `s'` it can reach. Then every event has probabilities within
`𝔼 g` under the two runs, where `𝔼 g` is the expectation of `g` at the final state of the first
machine's run (`QMachine.runState`) (`QMachine.run_le_run_add_of_potential`,
`QMachine.abs_sub_run_le_of_potential`). Activations that agree have `δ = 0` and need only not
decrease `g`. The expectation is taken on one side only.

**One classical swap.** The form used by a step that resamples once: the activations agree,
except from states that are not yet `fired`, where an activation may be a classical sample
(`ProbOracleComp.sample`) whose two laws are within `δ s` and which leads to `fired` states `s'`
with `δ s ≤ g s'`; and `g` does not decrease along any activation from a `fired` state. Then the
bound is `𝔼 g` over the first machine's final state (`QMachine.abs_sub_run_le_of_swapOnce`).

The induction itself is stated for any two stateful oracles
(`Cslib.OracleComp.toOuterMeasure_runWith_add_le_of_potential`,
`Cslib.ProbOracleComp.toOuterMeasure_runWith_add_le_of_potential`).

## Main results

* `Cslib.OracleComp.toOuterMeasure_runWith_add_le_of_potential`: two stateful oracles within
  statistical distance `δ q t` call by call, with a potential `G` that every call of the first
  oracle raises by `δ q t`, give runs whose event probabilities differ by at most the expected
  increase of `G`, measured on the first run.
* `Cslib.ProbOracleComp.toOuterMeasure_runWith_add_le_of_potential`: the same for programs with
  private samples.
* `QMachine.run_le_run_add_of_potential`, `QMachine.abs_sub_run_le_of_potential`: two closed
  machines on one state and one initial law, whose activations are within `δ q s` against every
  stateful oracle.
* `QMachine.abs_sub_run_le_of_swapOnce`: one classical sample swapped, at an activation that sets a
  flag.
-/

public section

open Cslib.Probability
open scoped ENNReal

/-! ### The induction, for two stateful oracles -/

namespace Cslib.OracleComp

variable {ι : Type} {spec : ι → Type} {τ α : Type}

/-- A returned value leaves the state unchanged. -/
private theorem runWith_freePure (h : (q : ι) → τ → PMF (spec q × τ)) (a : α) (t : τ) :
    runWith h (PFunctor.FreeM.pure a : OracleComp spec α) t = PMF.pure (a, t) :=
  rfl

/-- A call followed by a continuation. -/
private theorem runWith_liftBind (h : (q : ι) → τ → PMF (spec q × τ)) (q : ι)
    (cont : spec q → OracleComp spec α) (t : τ) :
    runWith h (PFunctor.FreeM.liftBind q cont : OracleComp spec α) t =
      (h q t).bind fun r => runWith h (cont r.1) r.2 :=
  rfl

/-- Every two laws are within statistical distance `1`. -/
private theorem closeTo_one {X : Type} (μ ν : PMF X) : CloseTo μ ν 1 :=
  fun E => (PMF.toOuterMeasure_le_one μ E).trans le_add_self

/-- Statistical distance bounds the gap of expectations of `[0, 1]`-valued functions. -/
private theorem tsum_mul_le_of_closeTo {X : Type} {μ ν : PMF X} {ε : ℝ≥0∞} (h : CloseTo μ ν ε)
    (f : X → ℝ≥0∞) (hf : ∀ x, f x ≤ 1) :
    ∑' x, μ x * f x ≤ ∑' x, ν x * f x + ε := by
  calc ∑' x, μ x * f x ≤ ∑' x, (ν x * f x + (μ x - ν x)) := by
        refine tsum_le_tsum fun x => ?_
        calc μ x * f x ≤ (ν x + (μ x - ν x)) * f x := mul_le_mul_left le_add_tsub _
          _ = ν x * f x + (μ x - ν x) * f x := add_mul _ _ _
          _ ≤ ν x * f x + (μ x - ν x) :=
            add_le_add le_rfl (mul_le_of_le_one_right zero_le (hf x))
    _ = ∑' x, ν x * f x + ∑' x, (μ x - ν x) := tsum_add
    _ ≤ ∑' x, ν x * f x + ε := add_le_add le_rfl (closeTo_iff_tsum_tsub_le.1 h)

/-- An expectation of a sum is the sum of the expectations. -/
private theorem tsum_mul_add {X : Type} (μ : PMF X) (A B : X → ℝ≥0∞) :
    ∑' x, μ x * (A x + B x) = ∑' x, μ x * A x + ∑' x, μ x * B x := by
  simp only [mul_add]
  exact tsum_add

/-- **Swapping answers costs their statistical distance, accumulated by a potential.** Let the
oracles `h₁` and `h₂` answer each call `q` from the state `t` with laws within statistical
distance `δ q t`, and let `G` be a potential that every answer of `h₁` raises by at least
`δ q t`. Then, for every program and every event `S` on its result and final state, the two runs
give `S` probabilities within the expected final potential of the first run, less the initial
potential. -/
theorem toOuterMeasure_runWith_add_le_of_potential {h₁ h₂ : (q : ι) → τ → PMF (spec q × τ)}
    (δ : (q : ι) → τ → ℝ≥0∞) (G : τ → ℝ≥0∞)
    (hclose : ∀ q t, CloseTo (h₁ q t) (h₂ q t) (δ q t))
    (hpot : ∀ q t x, x ∈ (h₁ q t).support → G t + δ q t ≤ G x.2)
    (Z : OracleComp spec α) (t : τ) (S : Set (α × τ)) :
    (runWith h₁ Z t).toOuterMeasure S + G t ≤
        (runWith h₂ Z t).toOuterMeasure S + ∑' x, runWith h₁ Z t x * G x.2 ∧
      (runWith h₂ Z t).toOuterMeasure S + G t ≤
        (runWith h₁ Z t).toOuterMeasure S + ∑' x, runWith h₁ Z t x * G x.2 := by
  induction Z generalizing t with
  | pure a =>
    rw [runWith_freePure, runWith_freePure, Cslib.Probability.PMF.tsum_pure_mul]
    exact ⟨le_rfl, le_rfl⟩
  | liftBind q cont ih =>
    rw [runWith_liftBind, runWith_liftBind, PMF.toOuterMeasure_bind_apply,
      PMF.toOuterMeasure_bind_apply, Cslib.Probability.PMF.tsum_bind_mul]
    set μ₁ := h₁ q t
    set μ₂ := h₂ q t
    set F₁ : spec q × τ → ℝ≥0∞ := fun r => (runWith h₁ (cont r.1) r.2).toOuterMeasure S
    set F₂ : spec q × τ → ℝ≥0∞ := fun r => (runWith h₂ (cont r.1) r.2).toOuterMeasure S
    set Ex : spec q × τ → ℝ≥0∞ := fun r => ∑' x, runWith h₁ (cont r.1) r.2 x * G x.2
    have hF₂ : ∀ r, F₂ r ≤ 1 := fun r => PMF.toOuterMeasure_le_one _ _
    have hG : G t + δ q t ≤ ∑' r, μ₁ r * G r.2 :=
      Cslib.Probability.PMF.le_tsum_mul_of_support μ₁ (hpot q t)
    constructor
    · -- Cap the distance at `1`, so that it can be cancelled.
      set δ' := min (δ q t) 1
      have hδ' : δ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
      have hclose' : CloseTo μ₁ μ₂ δ' := by
        rcases le_total (δ q t) 1 with h | h
        · rw [show δ' = δ q t from min_eq_left h]
          exact hclose q t
        · rw [show δ' = 1 from min_eq_right h]
          exact closeTo_one _ _
      refine ENNReal.le_of_add_le_add_right hδ' ?_
      calc ∑' r, μ₁ r * F₁ r + G t + δ' ≤ ∑' r, μ₁ r * F₁ r + ∑' r, μ₁ r * G r.2 := by
            rw [add_assoc]
            exact add_le_add le_rfl ((add_le_add le_rfl (min_le_left _ _)).trans hG)
        _ = ∑' r, μ₁ r * (F₁ r + G r.2) := (tsum_mul_add _ _ _).symm
        _ ≤ ∑' r, μ₁ r * (F₂ r + Ex r) :=
            tsum_le_tsum fun r => mul_le_mul_right (ih r.1 r.2).1 _
        _ = ∑' r, μ₁ r * F₂ r + ∑' r, μ₁ r * Ex r := tsum_mul_add _ _ _
        _ ≤ ∑' r, μ₂ r * F₂ r + δ' + ∑' r, μ₁ r * Ex r :=
            add_le_add (tsum_mul_le_of_closeTo hclose' F₂ hF₂) le_rfl
        _ = ∑' r, μ₂ r * F₂ r + ∑' r, μ₁ r * Ex r + δ' := add_right_comm _ _ _
    · calc ∑' r, μ₂ r * F₂ r + G t ≤ ∑' r, μ₁ r * F₂ r + δ q t + G t :=
            add_le_add (tsum_mul_le_of_closeTo (hclose q t).symm F₂ hF₂) le_rfl
        _ = ∑' r, μ₁ r * F₂ r + (G t + δ q t) := by rw [add_assoc, add_comm (δ q t)]
        _ ≤ ∑' r, μ₁ r * F₂ r + ∑' r, μ₁ r * G r.2 := add_le_add le_rfl hG
        _ = ∑' r, μ₁ r * (F₂ r + G r.2) := (tsum_mul_add _ _ _).symm
        _ ≤ ∑' r, μ₁ r * (F₁ r + Ex r) :=
            tsum_le_tsum fun r => mul_le_mul_right (ih r.1 r.2).2 _
        _ = ∑' r, μ₁ r * F₁ r + ∑' r, μ₁ r * Ex r := tsum_mul_add _ _ _

end Cslib.OracleComp

namespace Cslib.ProbOracleComp

variable {Query : Type} {spec : Query → Type} {τ α : Type}

/-- `OracleComp.toOuterMeasure_runWith_add_le_of_potential` for programs with private samples:
the samples are the same on both sides and keep the state. -/
theorem toOuterMeasure_runWith_add_le_of_potential {o₁ o₂ : (q : Query) → τ → PMF (spec q × τ)}
    (δ : (q : Query) → τ → ℝ≥0∞) (G : τ → ℝ≥0∞)
    (hclose : ∀ q t, CloseTo (o₁ q t) (o₂ q t) (δ q t))
    (hpot : ∀ q t x, x ∈ (o₁ q t).support → G t + δ q t ≤ G x.2)
    (Z : ProbOracleComp spec α) (t : τ) (S : Set (α × τ)) :
    (runWith o₁ Z t).toOuterMeasure S + G t ≤
        (runWith o₂ Z t).toOuterMeasure S + ∑' x, runWith o₁ Z t x * G x.2 ∧
      (runWith o₂ Z t).toOuterMeasure S + G t ≤
        (runWith o₁ Z t).toOuterMeasure S + ∑' x, runWith o₁ Z t x * G x.2 := by
  refine OracleComp.toOuterMeasure_runWith_add_le_of_potential
    (Sum.elim (fun _ _ => 0) δ) G ?_ ?_ Z t S
  · rintro (n | q) t
    · exact CloseTo.refl _
    · exact hclose q t
  · rintro (n | q) t x hx
    · change x ∈ ((ProbComp.unifOracle n).map (·, t)).support at hx
      obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
      exact (add_zero _).le
    · exact hpot q t x hx

end Cslib.ProbOracleComp

/-! ### Closed machines -/

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {O : Type} {ιE : Type} {LE : ιE → Type} {E : ιE → Type} {α : Type}

/-- Two values within `e` of each other, in either order, have real parts within `e.toReal`. -/
private theorem abs_toReal_sub_le_toReal {a b e : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (he : e ≠ ⊤)
    (hab : a ≤ b + e) (hba : b ≤ a + e) : |a.toReal - b.toReal| ≤ e.toReal := by
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, he⟩) hab
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, he⟩) hba
  rw [ENNReal.toReal_add hb he] at h1
  rw [ENNReal.toReal_add ha he] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

namespace QMachine

variable {WZ : Type} [Wires WZ] [Wires O] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **Swapping activations costs their statistical distance, accumulated by a potential.** Two
closed machines on one state `σ`, with one initial law. From each state `s`, the two activations
of `q`, run against every stateful oracle, are within statistical distance `δ q s`, and the first
activation raises the potential `g` by at least `δ q s` on every outcome. Then every event has
probabilities under the two runs within the expected potential at the final state of the first
machine's run, in both directions. Activations that agree have `δ q s = 0`. -/
theorem run_le_run_add_of_potential {σ : Type} {init : ProbComp σ}
    {h₁ h₂ : (q : ιE) →
      StateT σ (ProbOracleComp (QPorts (O ⊕ LE q) (fun _ : Empty => Empty) OracleSpec.empty)) (E q)}
    (δ : (q : ιE) → σ → ℝ≥0∞) (g : σ → ℝ≥0∞)
    (hclose : ∀ (q : ιE) (s : σ) {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ),
      CloseTo (ProbOracleComp.runWith oracle ((h₁ q).run s) t)
        (ProbOracleComp.runWith oracle ((h₂ q).run s) t) (δ q s))
    (hpot : ∀ (q : ιE) (s : σ) {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ) (x : (E q × σ) × τ),
      x ∈ (ProbOracleComp.runWith oracle ((h₁ q).run s) t).support →
        g s + δ q s ≤ g (activationState x))
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (S : Set α) :
    ((QMachine.mk σ init h₁).run Z ρ).toOuterMeasure S ≤
        ((QMachine.mk σ init h₂).run Z ρ).toOuterMeasure S +
          ∑' x, (QMachine.mk σ init h₁).runState Z ρ x * g x.2 ∧
      ((QMachine.mk σ init h₂).run Z ρ).toOuterMeasure S ≤
        ((QMachine.mk σ init h₁).run Z ρ).toOuterMeasure S +
          ∑' x, (QMachine.mk σ init h₁).runState Z ρ x * g x.2 := by
  set M₁ : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E := QMachine.mk σ init h₁
  set M₂ : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E := QMachine.mk σ init h₂
  set d₀ := zeroExtend ρ (Wires.card O)
  -- The distance of each closed call.
  have hclose' : ∀ (q : QOp WZ ⊕ (Σ i : ιE, LE i ↪ WZ))
      (st : σ × DeviceState (Wires.card (WZ ⊕ O)) Ref Unit),
      CloseTo (closedCall M₁ WZ Ref q st) (closedCall M₂ WZ Ref q st)
        (Sum.elim (fun _ _ => 0) (fun p st => δ p.1 st.1) q st) := by
    rintro (op | ⟨i, e⟩) ⟨s, d⟩
    · rw [closedCall_inl, closedCall_inl]
      exact CloseTo.refl _
    · rw [closedCall_inr_eq_map, closedCall_inr_eq_map]
      exact (hclose i s _ d).map _
  have hpot' : ∀ (q : QOp WZ ⊕ (Σ i : ιE, LE i ↪ WZ))
      (st : σ × DeviceState (Wires.card (WZ ⊕ O)) Ref Unit) x,
      x ∈ (closedCall M₁ WZ Ref q st).support →
        g st.1 + Sum.elim (fun _ _ => 0) (fun p st => δ p.1 st.1) q st ≤ g x.2.1 := by
    rintro (op | ⟨i, e⟩) ⟨s, d⟩ x hx
    · rw [closedCall_inl, PMF.mem_support_map_iff] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact (add_zero _).le
    · rw [closedCall_inr_eq_map, PMF.mem_support_map_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hpot i s _ d y hy
  have key := fun s S' => ProbOracleComp.toOuterMeasure_runWith_add_le_of_potential
    (Sum.elim (fun _ _ => 0) (fun p st => δ p.1 st.1)) (fun st => g st.1) hclose' hpot' Z
    (s, d₀) S'
  -- The runs, as mixtures over the initial state.
  have hrun : ∀ M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E,
      (M.run Z ρ).toOuterMeasure S = ∑' s, M.init.eval s *
        (ProbOracleComp.runWith (closedCall M WZ Ref) Z (s, d₀)).toOuterMeasure
          (Prod.fst ⁻¹' S) := by
    intro M
    rw [run_eq_closedCall, PMF.toOuterMeasure_bind_apply]
    simp only [PMF.toOuterMeasure_map_apply]
    rfl
  have hE : ∑' x, M₁.runState Z ρ x * g x.2 = ∑' s, init.eval s *
      ∑' x, ProbOracleComp.runWith (closedCall M₁ WZ Ref) Z (s, d₀) x * g x.2.1 := by
    rw [runState_eq_closedCall, Cslib.Probability.PMF.tsum_bind_mul]
    simp only [Cslib.Probability.PMF.tsum_map_mul]
    rfl
  rw [hrun M₁, hrun M₂, hE]
  change ∑' s, init.eval s * _ ≤ ∑' s, init.eval s * _ + _ ∧
    ∑' s, init.eval s * _ ≤ ∑' s, init.eval s * _ + _
  constructor
  · calc _ ≤ ∑' s, init.eval s *
            ((ProbOracleComp.runWith (closedCall M₁ WZ Ref) Z (s, d₀)).toOuterMeasure
              (Prod.fst ⁻¹' S) + g s) :=
          tsum_le_tsum fun s => mul_le_mul_right le_self_add _
      _ ≤ ∑' s, init.eval s *
            ((ProbOracleComp.runWith (closedCall M₂ WZ Ref) Z (s, d₀)).toOuterMeasure
              (Prod.fst ⁻¹' S) +
              ∑' x, ProbOracleComp.runWith (closedCall M₁ WZ Ref) Z (s, d₀) x * g x.2.1) :=
          tsum_le_tsum fun s => mul_le_mul_right (key s _).1 _
      _ = _ := by simp only [mul_add]; exact tsum_add
  · calc _ ≤ ∑' s, init.eval s *
            ((ProbOracleComp.runWith (closedCall M₂ WZ Ref) Z (s, d₀)).toOuterMeasure
              (Prod.fst ⁻¹' S) + g s) :=
          tsum_le_tsum fun s => mul_le_mul_right le_self_add _
      _ ≤ ∑' s, init.eval s *
            ((ProbOracleComp.runWith (closedCall M₁ WZ Ref) Z (s, d₀)).toOuterMeasure
              (Prod.fst ⁻¹' S) +
              ∑' x, ProbOracleComp.runWith (closedCall M₁ WZ Ref) Z (s, d₀) x * g x.2.1) :=
          tsum_le_tsum fun s => mul_le_mul_right (key s _).2 _
      _ = _ := by simp only [mul_add]; exact tsum_add

/-- **The real form of `run_le_run_add_of_potential`**: the probabilities of every event under the
two runs differ by at most the expected potential at the final state of the first machine's run,
when that expectation is finite. -/
theorem abs_sub_run_le_of_potential {σ : Type} {init : ProbComp σ}
    {h₁ h₂ : (q : ιE) →
      StateT σ (ProbOracleComp (QPorts (O ⊕ LE q) (fun _ : Empty => Empty) OracleSpec.empty)) (E q)}
    (δ : (q : ιE) → σ → ℝ≥0∞) (g : σ → ℝ≥0∞)
    (hclose : ∀ (q : ιE) (s : σ) {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ),
      CloseTo (ProbOracleComp.runWith oracle ((h₁ q).run s) t)
        (ProbOracleComp.runWith oracle ((h₂ q).run s) t) (δ q s))
    (hpot : ∀ (q : ιE) (s : σ) {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ) (x : (E q × σ) × τ),
      x ∈ (ProbOracleComp.runWith oracle ((h₁ q).run s) t).support →
        g s + δ q s ≤ g (activationState x))
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (S : Set α) (hfin : ∑' x, (QMachine.mk σ init h₁).runState Z ρ x * g x.2 ≠ ⊤) :
    |(((QMachine.mk σ init h₁).run Z ρ).toOuterMeasure S).toReal -
        (((QMachine.mk σ init h₂).run Z ρ).toOuterMeasure S).toReal| ≤
      (∑' x, (QMachine.mk σ init h₁).runState Z ρ x * g x.2).toReal := by
  obtain ⟨h₁₂, h₂₁⟩ := run_le_run_add_of_potential δ g hclose hpot Z ρ S
  exact abs_toReal_sub_le_toReal (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)
    hfin h₁₂ h₂₁

/-- **One classical sample swapped, at an activation that sets a flag.** Two closed machines on
one state `σ`, with one initial law. From each state, the two activations of `q` are equal, or the
state is not `fired` and both activations are classical samples (`ProbOracleComp.sample`) whose
laws are within statistical distance `δ s`, every outcome of the first of which is `fired` with
`δ s ≤ g` there. Along every activation of the first machine from a `fired` state, the state stays
`fired` and `g` does not decrease. Then every event has probabilities under the two runs within
the expectation of `g` at the final state of the first machine's run. -/
theorem abs_sub_run_le_of_swapOnce {σ : Type} {init : ProbComp σ}
    {h₁ h₂ : (q : ιE) →
      StateT σ (ProbOracleComp (QPorts (O ⊕ LE q) (fun _ : Empty => Empty) OracleSpec.empty)) (E q)}
    (fired : σ → Prop) (δ g : σ → ℝ≥0∞)
    (hstep : ∀ (q : ιE) (s : σ), (h₁ q).run s = (h₂ q).run s ∨
      ¬fired s ∧ ∃ p₁ p₂ : ProbComp (E q × σ),
        (h₁ q).run s = ProbOracleComp.sample p₁ ∧ (h₂ q).run s = ProbOracleComp.sample p₂ ∧
        CloseTo p₁.eval p₂.eval (δ s) ∧ ∀ x ∈ p₁.eval.support, fired x.2 ∧ δ s ≤ g x.2)
    (hkeep : ∀ (q : ιE) (s : σ), fired s → ∀ {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ) (x : (E q × σ) × τ),
      x ∈ (ProbOracleComp.runWith oracle ((h₁ q).run s) t).support →
        fired (activationState x) ∧ g s ≤ g (activationState x))
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (S : Set α) (hfin : ∑' x, (QMachine.mk σ init h₁).runState Z ρ x * g x.2 ≠ ⊤) :
    |(((QMachine.mk σ init h₁).run Z ρ).toOuterMeasure S).toReal -
        (((QMachine.mk σ init h₂).run Z ρ).toOuterMeasure S).toReal| ≤
      (∑' x, (QMachine.mk σ init h₁).runState Z ρ x * g x.2).toReal := by
  classical
  -- The potential counts only from `fired` states; the distance only at swapped activations.
  set g' : σ → ℝ≥0∞ := fun s => if fired s then g s else 0 with hg'
  set δ' : (q : ιE) → σ → ℝ≥0∞ := fun q s => if (h₁ q).run s = (h₂ q).run s then 0 else δ s
    with hδ'
  have hle : ∀ s, g' s ≤ g s := fun s => by
    by_cases h : fired s
    · simp only [hg', h, ite_true, le_refl]
    · simp only [hg', h, ite_false, zero_le]
  have hE : ∑' x, (QMachine.mk σ init h₁).runState Z ρ x * g' x.2 ≤
      ∑' x, (QMachine.mk σ init h₁).runState Z ρ x * g x.2 :=
    tsum_le_tsum fun x => mul_le_mul_right (hle _) _
  have hclose : ∀ (q : ιE) (s : σ) {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ),
      CloseTo (ProbOracleComp.runWith oracle ((h₁ q).run s) t)
        (ProbOracleComp.runWith oracle ((h₂ q).run s) t) (δ' q s) := by
    intro q s τ oracle t
    by_cases heq : (h₁ q).run s = (h₂ q).run s
    · rw [show δ' q s = 0 from ite_eq_left heq, heq]
      exact CloseTo.refl _
    · rcases hstep q s with h | ⟨-, p₁, p₂, e₁, e₂, hc, -⟩
      · exact absurd h heq
      rw [show δ' q s = δ s from ite_eq_right heq, e₁, e₂, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_sample]
      exact hc.map _
  have hpot : ∀ (q : ιE) (s : σ) {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ) (x : (E q × σ) × τ),
      x ∈ (ProbOracleComp.runWith oracle ((h₁ q).run s) t).support →
        g' s + δ' q s ≤ g' x.1.2 := by
    intro q s τ oracle t x hx
    by_cases heq : (h₁ q).run s = (h₂ q).run s
    · rw [show δ' q s = 0 from ite_eq_left heq, add_zero]
      by_cases hf : fired s
      · obtain ⟨hf', hgle⟩ := hkeep q s hf oracle t x hx
        simp only [hg', hf, hf', ite_true]
        exact hgle
      · simp only [hg', hf, ite_false, zero_le]
    · rcases hstep q s with h | ⟨hf, p₁, p₂, e₁, e₂, -, hsupp⟩
      · exact absurd h heq
      rw [show δ' q s = δ s from ite_eq_right heq]
      rw [e₁, ProbOracleComp.runWith_sample, PMF.mem_support_map_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨hf', hgle⟩ := hsupp y hy
      simp only [hg', hf, hf', ite_true, ite_false, zero_add]
      exact hgle
  exact (abs_sub_run_le_of_potential δ' g' hclose hpot Z ρ S (ne_top_of_le_ne_top hfin hE)).trans
    (ENNReal.toReal_mono hfin hE)

end QMachine

end Cslib.Crypto.Protocols.UC.Quantum
