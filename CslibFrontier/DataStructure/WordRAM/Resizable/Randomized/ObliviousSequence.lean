/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.WordRAM.Resizable.Randomized.StateTransition
public import CslibFrontier.DataStructure.StateTransition.ObliviousSequence
import CslibFrontier.Probability.PMF.Support

/-!
# Oblivious-Sequence Resizable Word RAM Implementation Certificates

Connects state-free oblivious-sequence specifications (`Cslib.DataStructure.ObliviousSequenceSpec`)
to randomized subroutines on the word-granular **Resizable Word RAM**
(`Cslib.WordRAM.Resizable.ExecRCodeDist` and `ExecRProgramDist`), accompanying the word-granular
resizable memory models of [LiLiangYuZhou2023Succincter], Section 2.1, and
[KuszmaulLiangZhou2026], Section 5.1, and adapting the bit-granular virtual-memory variant of
[LiLiangYuZhou2024], Section 3.2, at word granularity. Expected step times sum across
`ops : List S.Op` by linearity of expectation ([MitzenmacherUpfal2017], Section 2.1), tracking
trajectory-dependent resting (`spaceBound : List S.Op → ℕ`) and peak
(`peakSpaceBound : List S.Op → S.Op → ℕ`) word bounds while preserving caller memory `[0, base)`.

## Main definitions

* `Randomized.ObliviousPeakFits`: trajectory-relative peak-frontier admissibility along `ops`.
* `Randomized.ExecStepsBy`, `Randomized.ExecSteps`, `Randomized.ExecProgramSteps`: parameterized and
  `ExecRCodeDist`-specialized structured plus compiled flat-program (`ExecRProgramDist`)
  multi-operation oblivious execution relations (over the shared `SeedCoupled.LatentState`,
  `SeedCoupled.StepOutcome`, and `SeedCoupled.SeqOutcome` records).
* `Randomized.ObliviousSequenceImpl`: Resizable Word RAM implementation certificate for
  `S : ObliviousSequenceSpec`.
* `Randomized.StateTransitionImpl.toObliviousSequenceImpl`,
  `Randomized.StateTransitionImpl.toObliviousSequenceImplOfFn`: canonical embeddings of relational
  and functional `Resizable.Randomized.StateTransitionImpl` certificates into
  `ObliviousSequenceImpl` via `StateTransitionSpec.toObliviousSequenceSpec`.

## Main results

* `Randomized.ExecSteps.bounded`, `Randomized.ExecSteps.frontier_le`,
  `Randomized.ExecSteps.caller_mem`, `Randomized.ExecSteps.mapSimulates`: preservation of
  `RData.Bounded w`, resting frontier bounds, caller prefix `[0, base)`, and basis transport.
* `Randomized.ObliviousSequenceImpl.mapSimulates`, `Randomized.ObliviousSequenceImpl.toStandard`:
  basis transport from `Basis.exact` to `Basis.standard`.
* `Randomized.ObliviousSequenceImpl.seq_expected`,
  `Randomized.ExecSteps.toExecRProgramDist`,
  `Randomized.ObliviousSequenceImpl.seq_toExecRProgramDist`: end-to-end expected-time, resting/peak
  space, caller-prefix, and `S.Contract` theorems on `RCode` and compiled flat `RProgram`.
* `Randomized.not_execProgramSteps_halt`: `.halt`-rejection soundness check on `ExecProgramSteps`.

## References

* [MitzenmacherUpfal2017] Michael Mitzenmacher and Eli Upfal, *Probability and Computing*, 2nd ed.,
  Cambridge University Press, 2017, Section 2.1.
* [LiLiangYuZhou2023Succincter] Tianxiao Li, Jingxun Liang, Huacheng Yu, and Renfei Zhou, *Dynamic
  "Succincter"*, FOCS 2023, pp. 1715–1733 (`arXiv:2309.12950v1`, Section 2.1, PDF pp. 6–7 /
  printed pp. 5–6).
* [LiLiangYuZhou2024] Tianxiao Li, Jingxun Liang, Huacheng Yu, and Renfei Zhou, *Dynamic Dictionary
  with Subconstant Wasted Bits per Key*, SODA 2024 (`arXiv:2310.20536v1`, Section 3.2, PDF pp. 9–10
  / printed pp. 8–9).
* [KuszmaulLiangZhou2026] William Kuszmaul, Jingxun Liang, and Renfei Zhou, *Succinct Dynamic
  Rank/Select: Bypassing the Tree-Structure Bottleneck*, SODA 2026 (`arXiv:2510.19175v1`,
  Section 5.1, PDF pp. 16–20 / printed pp. 15–19).
-/

public section

open Cslib.WordRAM Cslib.WordRAM.Resizable Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.SeedCoupled (LatentState StepOutcome SeqOutcome TraceLatent TraceInitInv)
open scoped ENNReal

universe u v z

namespace Cslib.DataStructure.WordRAM.Resizable.Randomized

/-! ## Trajectory-relative peak-frontier admissibility -/

/-- Trajectory-relative peak-frontier admissibility along remaining oblivious operations `remOps`
after prefix `prefOps`. -/
@[expose] def ObliviousPeakFits {Op : Type u} (w base : ℕ)
    (peakSpaceBound : List Op → Op → ℕ) : List Op → List Op → Prop
  | _, [] => True
  | prefOps, o :: ops =>
    Fits w (base + peakSpaceBound prefOps o) ∧
      ObliviousPeakFits w base peakSpaceBound (prefOps ++ [o]) ops

@[simp]
theorem obliviousPeakFits_nil {Op : Type u} (w base : ℕ)
    (peakSpaceBound : List Op → Op → ℕ) (prefOps : List Op) :
    ObliviousPeakFits w base peakSpaceBound prefOps [] ↔ True := Iff.rfl

@[simp]
theorem obliviousPeakFits_cons {Op : Type u} (w base : ℕ)
    (peakSpaceBound : List Op → Op → ℕ) (prefOps : List Op) (o : Op) (ops : List Op) :
    ObliviousPeakFits w base peakSpaceBound prefOps (o :: ops) ↔
      Fits w (base + peakSpaceBound prefOps o) ∧
        ObliviousPeakFits w base peakSpaceBound (prefOps ++ [o]) ops := Iff.rfl

/-! ## Multi-operation distributional execution (`ExecSteps` and `ExecProgramSteps`) -/

/-- Parameterized multi-operation structured distributional execution across remaining operations
`remOps` after prefix `prefOps`, with per-operation execution judgment `step`. -/
inductive ExecStepsBy {B : Basis} {r_ds k_init : ℕ}
    (step : RCode B r_ds → RData r_ds → PMF (RData r_ds) → ℝ≥0∞ → ℕ → Prop)
    (P : SubroutineCode B r_ds k_init)
    (S : DataStructure.ObliviousSequenceSpec.{u, v})
    (Latent : Type z) (w base : ℕ)
    (spaceBound : List S.Op → ℕ)
    (peakSpaceBound : List S.Op → S.Op → ℕ)
    (encode : S.Op → Fin r_ds → ℕ)
    (decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)) :
    List S.Op → List S.Op → PMF (SeqOutcome Latent S.Result (RData r_ds)) →
      PMF (SeqOutcome Latent S.Result (RData r_ds)) → ℝ≥0∞ → Prop where
  | nil (prefOps : List S.Op) (ν : PMF (SeqOutcome Latent S.Result (RData r_ds))) :
      ExecStepsBy step P S Latent w base spaceBound peakSpaceBound encode decode prefOps [] ν ν 0
  | cons {prefOps : List S.Op} {o : S.Op} {ops : List S.Op}
      {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))}
      {μ_step : SeqOutcome Latent S.Result (RData r_ds) →
        PMF (StepOutcome Latent (S.Result o) (RData r_ds))}
      {T_step : SeqOutcome Latent S.Result (RData r_ds) → ℝ≥0∞} {T_rest : ℝ≥0∞} :
      (∀ t ∈ ν.support,
        t.data.Bounded w ∧
        (∀ i, P.input i = true → Fits w (encode o i)) ∧
        (P.prepare encode o t.data).Bounded w ∧
        step P.code (P.prepare encode o t.data)
          ((μ_step t).map StepOutcome.data) (T_step t) (base + peakSpaceBound prefOps o) ∧
        ∀ q ∈ (μ_step t).support,
          q.data.Bounded w ∧
          (base ≤ q.data.frontier ∧
            q.data.frontier ≤ base + spaceBound (prefOps ++ [o]) ∧
            q.data.regs P.baseReg = base) ∧
          decode o q.data.regs = some q.result ∧
          (∀ addr < base, q.data.mem addr = t.data.mem addr)) →
      ExecStepsBy step P S Latent w base spaceBound peakSpaceBound encode decode
        (prefOps ++ [o]) ops
        (ν.bind fun t => (μ_step t).map (t.appendStep o)) ν_final T_rest →
      ExecStepsBy step P S Latent w base spaceBound peakSpaceBound encode decode prefOps (o :: ops)
        ν ν_final ((∑' t, ν t * T_step t) + T_rest)

/-- Lift an `ExecStepsBy` derivation along a pointwise implication between step predicates. -/
theorem ExecStepsBy.mono_step {B : Basis} {r_ds k_init : ℕ}
    {step₁ step₂ : RCode B r_ds → RData r_ds → PMF (RData r_ds) → ℝ≥0∞ → ℕ → Prop}
    {P : SubroutineCode B r_ds k_init}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w base : ℕ}
    {spaceBound : List S.Op → ℕ} {peakSpaceBound : List S.Op → S.Op → ℕ}
    {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    {prefOps remOps : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))} {T_ops : ℝ≥0∞}
    (h : ExecStepsBy step₁ P S Latent w base spaceBound peakSpaceBound encode decode prefOps remOps
      ν ν_final T_ops)
    (himp : ∀ {c x μ T L}, step₁ c x μ T L → step₂ c x μ T L) :
    ExecStepsBy step₂ P S Latent w base spaceBound peakSpaceBound encode decode prefOps remOps
      ν ν_final T_ops := by
  induction h with
  | nil p ν => exact .nil p ν
  | cons hs _ ih =>
    exact .cons (fun t ht => let ⟨a, b, c, d, e⟩ := hs t ht; ⟨a, b, c, himp d, e⟩) ih

/-- Multi-operation structured distributional execution across remaining operations `remOps` after
prefix `prefOps`, instantiating `ExecStepsBy` with `ExecRCodeDist w`. -/
abbrev ExecSteps {B : Basis} {r_ds k_init : ℕ}
    (P : SubroutineCode B r_ds k_init)
    (S : DataStructure.ObliviousSequenceSpec.{u, v})
    (Latent : Type z) (w base : ℕ)
    (spaceBound : List S.Op → ℕ)
    (peakSpaceBound : List S.Op → S.Op → ℕ)
    (encode : S.Op → Fin r_ds → ℕ)
    (decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)) :
    List S.Op → List S.Op → PMF (SeqOutcome Latent S.Result (RData r_ds)) →
      PMF (SeqOutcome Latent S.Result (RData r_ds)) → ℝ≥0∞ → Prop :=
  ExecStepsBy (ExecRCodeDist w) P S Latent w base spaceBound peakSpaceBound encode decode

/-- Alias for `ExecStepsBy.nil` specialized to `ExecSteps`. -/
theorem ExecSteps.nil {B : Basis} {r_ds k_init : ℕ}
    {P : SubroutineCode B r_ds k_init}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w base : ℕ}
    {spaceBound : List S.Op → ℕ} {peakSpaceBound : List S.Op → S.Op → ℕ}
    {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    (prefOps : List S.Op) (ν : PMF (SeqOutcome Latent S.Result (RData r_ds))) :
    ExecSteps P S Latent w base spaceBound peakSpaceBound encode decode prefOps [] ν ν 0 :=
  ExecStepsBy.nil prefOps ν

/-- Alias for `ExecStepsBy.cons` specialized to `ExecSteps`. -/
theorem ExecSteps.cons {B : Basis} {r_ds k_init : ℕ}
    {P : SubroutineCode B r_ds k_init}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w base : ℕ}
    {spaceBound : List S.Op → ℕ} {peakSpaceBound : List S.Op → S.Op → ℕ}
    {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    {prefOps : List S.Op} {o : S.Op} {ops : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))}
    {μ_step : SeqOutcome Latent S.Result (RData r_ds) →
      PMF (StepOutcome Latent (S.Result o) (RData r_ds))}
    {T_step : SeqOutcome Latent S.Result (RData r_ds) → ℝ≥0∞} {T_rest : ℝ≥0∞}
    (hstep : ∀ t ∈ ν.support,
      t.data.Bounded w ∧
      (∀ i, P.input i = true → Fits w (encode o i)) ∧
      (P.prepare encode o t.data).Bounded w ∧
      ExecRCodeDist w P.code (P.prepare encode o t.data)
        ((μ_step t).map StepOutcome.data) (T_step t) (base + peakSpaceBound prefOps o) ∧
      ∀ q ∈ (μ_step t).support,
        q.data.Bounded w ∧
        (base ≤ q.data.frontier ∧
          q.data.frontier ≤ base + spaceBound (prefOps ++ [o]) ∧
          q.data.regs P.baseReg = base) ∧
        decode o q.data.regs = some q.result ∧
        (∀ addr < base, q.data.mem addr = t.data.mem addr))
    (hrest : ExecSteps P S Latent w base spaceBound peakSpaceBound encode decode
      (prefOps ++ [o]) ops
      (ν.bind fun t => (μ_step t).map (t.appendStep o)) ν_final T_rest) :
    ExecSteps P S Latent w base spaceBound peakSpaceBound encode decode prefOps (o :: ops)
      ν ν_final ((∑' t, ν t * T_step t) + T_rest) :=
  ExecStepsBy.cons hstep hrest

/-- `ExecSteps` preserves `RData.Bounded w` across all support states. -/
theorem ExecSteps.bounded {B : Basis} {r_ds k_init : ℕ}
    {P : SubroutineCode B r_ds k_init} {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w base : ℕ} {spaceBound : List S.Op → ℕ}
    {peakSpaceBound : List S.Op → S.Op → ℕ} {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    {prefOps remOps : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))} {T_ops : ℝ≥0∞}
    (h : ExecSteps P S Latent w base spaceBound peakSpaceBound encode decode prefOps remOps
      ν ν_final T_ops)
    (hbdd : ∀ t ∈ ν.support, t.data.Bounded w) :
    ∀ t ∈ ν_final.support, t.data.Bounded w := by
  induction h with
  | nil _ _ => exact hbdd
  | cons hstep _ ih =>
    refine ih (Cslib.Probability.PMF.forall_mem_support_bind.mpr fun t ht => ?_)
    rw [PMF.support_map, Set.forall_mem_image]
    exact fun q hq => ((hstep t ht).2.2.2.2 q hq).1

/-- `ExecSteps` establishes resting frontier bounds `base ≤ t.data.frontier ≤
base + spaceBound (prefOps ++ remOps)` and `t.data.regs P.baseReg = base` on `ν_final.support`. -/
theorem ExecSteps.frontier_le {B : Basis} {r_ds k_init : ℕ}
    {P : SubroutineCode B r_ds k_init} {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w base : ℕ} {spaceBound : List S.Op → ℕ}
    {peakSpaceBound : List S.Op → S.Op → ℕ} {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    {prefOps remOps : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))} {T_ops : ℝ≥0∞}
    (h : ExecSteps P S Latent w base spaceBound peakSpaceBound encode decode prefOps remOps
      ν ν_final T_ops)
    (hfr : ∀ t ∈ ν.support,
      base ≤ t.data.frontier ∧ t.data.frontier ≤ base + spaceBound prefOps ∧
        t.data.regs P.baseReg = base) :
    ∀ t ∈ ν_final.support,
      base ≤ t.data.frontier ∧ t.data.frontier ≤ base + spaceBound (prefOps ++ remOps) ∧
        t.data.regs P.baseReg = base := by
  induction h with
  | nil prefOps _ =>
    simpa only [List.append_nil] using hfr
  | cons hstep _ ih =>
    simpa only [List.append_assoc, List.singleton_append] using
      ih (Cslib.Probability.PMF.forall_mem_support_bind.mpr fun t ht => by
        rw [PMF.support_map, Set.forall_mem_image]
        exact fun q hq => ((hstep t ht).2.2.2.2 q hq).2.1)

/-- `ExecSteps` preserves caller memory `[0, base)` across all support states. -/
theorem ExecSteps.caller_mem {B : Basis} {r_ds k_init : ℕ}
    {P : SubroutineCode B r_ds k_init} {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w base : ℕ} {spaceBound : List S.Op → ℕ}
    {peakSpaceBound : List S.Op → S.Op → ℕ} {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    {prefOps remOps : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))} {T_ops : ℝ≥0∞}
    (h : ExecSteps P S Latent w base spaceBound peakSpaceBound encode decode prefOps remOps
      ν ν_final T_ops)
    {mem₀ : ℕ → ℕ} (h₀ : ∀ t ∈ ν.support, ∀ addr < base, t.data.mem addr = mem₀ addr) :
    ∀ t ∈ ν_final.support, ∀ addr < base, t.data.mem addr = mem₀ addr := by
  induction h with
  | nil _ _ => exact h₀
  | cons hstep _ ih =>
    refine ih (Cslib.Probability.PMF.forall_mem_support_bind.mpr fun t ht => ?_)
    rw [PMF.support_map, Set.forall_mem_image]
    exact fun q hq addr hlt => (((hstep t ht).2.2.2.2 q hq).2.2.2 addr hlt).trans (h₀ t ht addr hlt)

/-- Lift an `ExecSteps` derivation along a basis simulation `φ : B.Simulates B'`. -/
theorem ExecSteps.mapSimulates {B B' : Basis} {r_ds k_init : ℕ}
    (φ : B.Simulates B')
    {P : SubroutineCode B r_ds k_init} {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w base : ℕ} {spaceBound : List S.Op → ℕ}
    {peakSpaceBound : List S.Op → S.Op → ℕ} {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    {prefOps remOps : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))} {T_ops : ℝ≥0∞}
    (h : ExecSteps P S Latent w base spaceBound peakSpaceBound encode decode prefOps remOps
      ν ν_final T_ops) :
    ExecSteps (P.mapSimulates φ) S Latent w base spaceBound peakSpaceBound encode decode
      prefOps remOps ν ν_final T_ops := by
  induction h with
  | nil prefOps ν => exact .nil prefOps ν
  | cons hstep _ ih =>
    refine .cons (fun t ht => ?_) ih
    obtain ⟨hbdd, hfit, hprep, he, hq⟩ := hstep t ht
    exact ⟨hbdd, hfit, hprep, he.mapSimulates φ, hq⟩

/-- Multi-operation compiled flat-`RProgram` execution relation over `ExecRProgramDist`. -/
inductive ExecProgramSteps {B : Basis} {r_ds k_init : ℕ}
    (P : SubroutineCode B r_ds k_init)
    (S : DataStructure.ObliviousSequenceSpec.{u, v})
    (Latent : Type z) (w base : ℕ)
    (spaceBound : List S.Op → ℕ)
    (peakSpaceBound : List S.Op → S.Op → ℕ)
    (encode : S.Op → Fin r_ds → ℕ)
    (decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o))
    (p_op : RProgram B r_ds) (out : Fin r_ds) :
    List S.Op → List S.Op → PMF (SeqOutcome Latent S.Result (RData r_ds)) →
      PMF (SeqOutcome Latent S.Result (RData r_ds)) → ℝ≥0∞ → Prop where
  | nil (prefOps : List S.Op) (ν : PMF (SeqOutcome Latent S.Result (RData r_ds))) :
      ExecProgramSteps P S Latent w base spaceBound peakSpaceBound encode decode p_op out
        prefOps [] ν ν 0
  | cons {prefOps : List S.Op} {o : S.Op} {ops : List S.Op}
      {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))}
      {μ_step : SeqOutcome Latent S.Result (RData r_ds) →
        PMF (StepOutcome Latent (S.Result o) (RData r_ds))}
      {T_step : SeqOutcome Latent S.Result (RData r_ds) → ℝ≥0∞} {T_rest : ℝ≥0∞} :
      (∀ t ∈ ν.support,
        ExecRProgramDist w p_op out (P.prepare encode o t.data)
          ((μ_step t).map StepOutcome.data) (T_step t) (base + peakSpaceBound prefOps o) ∧
        ∀ q ∈ (μ_step t).support,
          q.data.Bounded w ∧
          (base ≤ q.data.frontier ∧
            q.data.frontier ≤ base + spaceBound (prefOps ++ [o]) ∧
            q.data.regs P.baseReg = base) ∧
          decode o q.data.regs = some q.result ∧
          (∀ addr < base, q.data.mem addr = t.data.mem addr)) →
      ExecProgramSteps P S Latent w base spaceBound peakSpaceBound encode decode p_op out
        (prefOps ++ [o]) ops (ν.bind fun t => (μ_step t).map (t.appendStep o)) ν_final T_rest →
      ExecProgramSteps P S Latent w base spaceBound peakSpaceBound encode decode p_op out
        prefOps (o :: ops) ν ν_final ((∑' t, ν t * T_step t) + T_rest)

/-- Compile a structured `ExecSteps` derivation to `ExecProgramSteps ... (P.opProg out) out`,
charging `+ 1` instruction per operation for the trailing `halt out`. -/
theorem ExecSteps.toExecRProgramDist {B : Basis} {r_ds k_init : ℕ}
    {P : SubroutineCode B r_ds k_init} {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w base : ℕ} {spaceBound : List S.Op → ℕ}
    {peakSpaceBound : List S.Op → S.Op → ℕ} {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    (out : Fin r_ds) {prefOps remOps : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))} {T_ops : ℝ≥0∞}
    (h : ExecSteps P S Latent w base spaceBound peakSpaceBound encode decode prefOps remOps
      ν ν_final T_ops) :
    ExecProgramSteps P S Latent w base spaceBound peakSpaceBound encode decode (P.opProg out) out
      prefOps remOps ν ν_final (T_ops + (remOps.length : ℝ≥0∞)) := by
  induction h with
  | nil prefOps ν => simpa using ExecProgramSteps.nil prefOps ν
  | @cons prefOps o ops ν ν_final μ_step T_step T_rest hstep _ ih =>
    rw [← StateTransitionImpl.tsum_add_one_add_length_cons ν T_step T_rest o ops]
    refine .cons (μ_step := μ_step) (T_step := fun t => T_step t + 1) (fun t ht => ?_) ih
    obtain ⟨_, _, _, he, hq⟩ := hstep t ht
    exact ⟨he.toExecRProgramDist out, hq⟩

/-- Every support state `t ∈ ν.support` extends to some final support state `u ∈ ν_final.support`
whose transcript has `t.transcript` as a prefix. -/
theorem ExecProgramSteps.transcript_prefix {B : Basis} {r_ds k_init : ℕ}
    {P : SubroutineCode B r_ds k_init} {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w base : ℕ} {spaceBound : List S.Op → ℕ}
    {peakSpaceBound : List S.Op → S.Op → ℕ} {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    {p_op : RProgram B r_ds} {out : Fin r_ds} {prefOps remOps : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))} {T_prog : ℝ≥0∞}
    (h : ExecProgramSteps P S Latent w base spaceBound peakSpaceBound encode decode p_op out
      prefOps remOps ν ν_final T_prog)
    {t : SeqOutcome Latent S.Result (RData r_ds)} (ht : t ∈ ν.support) :
    ∃ u ∈ ν_final.support, t.transcript <+: u.transcript := by
  induction h generalizing t with
  | nil _ _ => exact ⟨t, ht, List.prefix_refl _⟩
  | @cons _ o _ ν _ μ_step _ _ _ _ ih =>
    obtain ⟨q, hq⟩ := (μ_step t).support_nonempty
    obtain ⟨u, hu, hpref⟩ := ih (t := t.appendStep o q) <|
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨t, ht, (PMF.mem_support_map_iff _ _ _).mpr ⟨q, hq, rfl⟩⟩
    exact ⟨u, hu, (List.prefix_append t.transcript [⟨o, q.result⟩]).trans hpref⟩

/-- **`.halt`-rejection soundness check (`not_execProgramSteps_halt`):** a 1-instruction
`[.halt out]` stub cannot satisfy `ExecProgramSteps` on `(o :: ops)` whenever for some
`t ∈ ν.support`, no observation `a` decoded from `P.prepare encode o t.data` can appear at the next
position of `ν_final`'s transcripts (or when `P.prepare encode o t.data` violates the post-step
frontier bound). -/
theorem not_execProgramSteps_halt {B : Basis} {r_ds k_init : ℕ}
    {P : SubroutineCode B r_ds k_init} {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w base : ℕ} {spaceBound : List S.Op → ℕ}
    {peakSpaceBound : List S.Op → S.Op → ℕ} {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    (out : Fin r_ds) {prefOps : List S.Op} {o : S.Op} {ops : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))} {T_prog : ℝ≥0∞}
    {t : SeqOutcome Latent S.Result (RData r_ds)} (ht : t ∈ ν.support)
    (hbad : ∀ a,
      decode o (P.prepare encode o t.data).regs = some a →
      base ≤ (P.prepare encode o t.data).frontier →
      (P.prepare encode o t.data).frontier ≤ base + spaceBound (prefOps ++ [o]) →
      ∀ u ∈ ν_final.support, t.transcript ++ [⟨o, a⟩] <+: u.transcript → False) :
    ¬ExecProgramSteps P S Latent w base spaceBound peakSpaceBound encode decode [.halt out] out
      prefOps (o :: ops) ν ν_final T_prog := by
  intro h; cases h with
  | @cons _ _ _ _ _ μ_step _ _ hstep hrest =>
    obtain ⟨hprog, hq_all⟩ := hstep t ht
    obtain ⟨q, hq⟩ := (μ_step t).support_nonempty
    obtain ⟨_, ⟨hlo, hhi, _⟩, hdec, _⟩ := hq_all q hq
    by_cases hqd : q.data = P.prepare encode o t.data
    · rw [hqd] at hlo hhi hdec
      obtain ⟨u, hu, hpref⟩ := hrest.transcript_prefix (t := t.appendStep o q) <|
        (PMF.mem_support_bind_iff _ _ _).mpr
          ⟨t, ht, (PMF.mem_support_map_iff _ _ _).mpr ⟨q, hq, rfl⟩⟩
      exact hbad q.result hdec hlo hhi u hu hpref
    · exact not_execRProgramDist_halt ((PMF.mem_support_map_iff _ _ _).mpr ⟨q, hq, rfl⟩) hqd hprog

/-! ## `ObliviousSequenceImpl`: Resizable Word RAM implementation for an `ObliviousSequenceSpec` -/

/-- Reusable Resizable Word RAM subroutine implementation certificate for a randomized data
structure `P : SubroutineCode B r_ds k_init` realizing an oblivious-sequence specification
`S : DataStructure.ObliviousSequenceSpec` at word width `w`, base address `base`, and runtime
parameters `params`, with trajectory-dependent resting (`spaceBound : List S.Op → ℕ`) and peak
(`peakSpaceBound : List S.Op → S.Op → ℕ`) word bounds. -/
structure ObliviousSequenceImpl {B : Basis} {r_ds k_init : ℕ}
    (P : SubroutineCode B r_ds k_init)
    (S : DataStructure.ObliviousSequenceSpec.{u, v})
    (w base : ℕ) (params : Fin k_init → ℕ) : Type (max u v (z + 1)) where
  /-- Internal latent state type (such as a hash seed or coupled relational trace). -/
  Latent : Type z
  /-- Resting post-prefix word-footprint upper bound `x.frontier ≤ base + spaceBound prefOps`. -/
  spaceBound : List S.Op → ℕ
  /-- Peak intermediate word-footprint bound `y.frontier ≤ base + peakSpaceBound prefOps o`. -/
  peakSpaceBound : List S.Op → S.Op → ℕ
  /-- Expected instruction bound for `P.initCode`. -/
  initTime : ℝ≥0∞
  /-- Upper bound on initial concrete potential (`0` when unamortized). -/
  initPotential : ℕ := 0
  /-- Per-operation instruction charge. -/
  charge : S.Op → ℕ
  /-- Distributional invariant on the initial coupled distribution produced by `P.initCode`. -/
  initInv : PMF (LatentState Latent (RData r_ds)) → Prop
  /-- Standalone register encoding for argument delivery. -/
  encode : S.Op → Fin r_ds → ℕ
  /-- Output decoder reading typed operation observations from final registers. -/
  decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)
  /-- Initial distributions satisfying `initInv` are supported on word-bounded states. -/
  bounded : ∀ {ν : PMF (LatentState Latent (RData r_ds))}, initInv ν →
    ∀ t ∈ ν.support, t.data.Bounded w
  /-- Initial distributions satisfying `initInv` establish resting frontier bounds at `[]`. -/
  frontier_le : ∀ {ν : PMF (LatentState Latent (RData r_ds))}, initInv ν →
    ∀ t ∈ ν.support,
      base ≤ t.data.frontier ∧ t.data.frontier ≤ base + spaceBound [] ∧ t.data.regs P.baseReg = base
  /-- Distributional initialization of `P.initCode` from `x₀.frontier = base`, preserving caller
  memory `[0, base)`. -/
  init_exec : ∀ {x₀ : RData r_ds},
    x₀.Bounded w → x₀.frontier = base → (∀ j, x₀.regs (P.initParams j) = params j) →
    Fits w (base + spaceBound []) →
    ∃ ν₀ : PMF (LatentState Latent (RData r_ds)),
      ExecRCodeDist w P.initCode x₀ (ν₀.map LatentState.data) initTime (base + spaceBound []) ∧
      initInv ν₀ ∧
      ∀ t ∈ ν₀.support, ∀ addr < base, t.data.mem addr = x₀.mem addr
  /-- Multi-operation execution across any admissible oblivious sequence `ops : List S.Op` whose
  trajectory peaks fit in `w`-bit words (`ObliviousPeakFits w base peakSpaceBound [] ops`). -/
  steps_exec : ∀ (ops : List S.Op) (ν₀ : PMF (LatentState Latent (RData r_ds))),
    S.ValidOpSeq ops → ObliviousPeakFits w base peakSpaceBound [] ops → initInv ν₀ →
    ∃ (ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))) (T_ops : ℝ≥0∞),
      ExecSteps P S Latent w base spaceBound peakSpaceBound encode decode [] ops
        (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_ops ≤ (initPotential : ℝ≥0∞) + ((ops.map charge).sum : ℝ≥0∞)

namespace ObliviousSequenceImpl

variable {B B' : Basis} {r_ds k_init w base : ℕ}
  {P : SubroutineCode B r_ds k_init}
  {S : DataStructure.ObliviousSequenceSpec.{u, v}}
  {params : Fin k_init → ℕ}

/-- Total operation charge summed across `ops : List S.Op`. -/
@[expose] def totalCharge (C : ObliviousSequenceImpl.{u, v, z} P S w base params)
    (ops : List S.Op) : ℕ :=
  (ops.map C.charge).sum

@[simp]
theorem totalCharge_nil (C : ObliviousSequenceImpl.{u, v, z} P S w base params) :
    C.totalCharge [] = 0 := rfl

@[simp]
theorem totalCharge_cons (C : ObliviousSequenceImpl.{u, v, z} P S w base params)
    (o : S.Op) (ops : List S.Op) :
    C.totalCharge (o :: ops) = C.charge o + C.totalCharge ops := by
  simp [totalCharge]

/-- Specialization of `ExecSteps` from prefix `[]` to `C : ObliviousSequenceImpl`. -/
abbrev Steps (C : ObliviousSequenceImpl.{u, v, z} P S w base params) :
    List S.Op → PMF (SeqOutcome C.Latent S.Result (RData r_ds)) →
      PMF (SeqOutcome C.Latent S.Result (RData r_ds)) → ℝ≥0∞ → Prop :=
  ExecSteps P S C.Latent w base C.spaceBound C.peakSpaceBound C.encode C.decode []

/-- Specialization of `ExecProgramSteps` from prefix `[]` to `C : ObliviousSequenceImpl`. -/
abbrev ProgramSteps (C : ObliviousSequenceImpl.{u, v, z} P S w base params)
    (p_op : RProgram B r_ds) (out : Fin r_ds) :
    List S.Op → PMF (SeqOutcome C.Latent S.Result (RData r_ds)) →
      PMF (SeqOutcome C.Latent S.Result (RData r_ds)) → ℝ≥0∞ → Prop :=
  ExecProgramSteps P S C.Latent w base C.spaceBound C.peakSpaceBound C.encode C.decode p_op out []

/-- Transport an `ObliviousSequenceImpl` certificate along `φ : B.Simulates B'`. -/
@[expose]
def mapSimulates (φ : B.Simulates B')
    (C : ObliviousSequenceImpl.{u, v, z} P S w base params) :
    ObliviousSequenceImpl.{u, v, z} (P.mapSimulates φ) S w base params where
  Latent := C.Latent
  spaceBound := C.spaceBound
  peakSpaceBound := C.peakSpaceBound
  initTime := C.initTime
  initPotential := C.initPotential
  charge := C.charge
  initInv := C.initInv
  encode := C.encode
  decode := C.decode
  bounded := C.bounded
  frontier_le := C.frontier_le
  init_exec hx₀ hfr hpar hfit := by
    obtain ⟨ν₀, he, hinv, hcaller⟩ := C.init_exec hx₀ hfr hpar hfit
    exact ⟨ν₀, he.mapSimulates φ, hinv, hcaller⟩
  steps_exec ops ν₀ hv hfit hinv := by
    obtain ⟨ν_final, T_ops, hex, hcontract, hcost⟩ := C.steps_exec ops ν₀ hv hfit hinv
    exact ⟨ν_final, T_ops, hex.mapSimulates φ, hcontract, hcost⟩

/-- Lift an exact-basis `ObliviousSequenceImpl` certificate to `Basis.standard`. -/
abbrev toStandard {P : SubroutineCode .exact r_ds k_init}
    (C : ObliviousSequenceImpl.{u, v, z} P S w base params) :
    ObliviousSequenceImpl.{u, v, z} P.toStandard S w base params :=
  C.mapSimulates .exactStandard

/-- **End-to-end expected-time, trajectory-space, caller-prefix, and distributional correctness
theorem (`seq_expected`).** -/
theorem seq_expected (C : ObliviousSequenceImpl.{u, v, z} P S w base params)
    {x₀ : RData r_ds} (ops : List S.Op)
    (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = base)
    (hpar : ∀ j, x₀.regs (P.initParams j) = params j)
    (hfit₀ : Fits w (base + C.spaceBound []))
    (hv : S.ValidOpSeq ops) (hfit_ops : ObliviousPeakFits w base C.peakSpaceBound [] ops) :
    ∃ (ν₀ : PMF (LatentState C.Latent (RData r_ds)))
      (ν_final : PMF (SeqOutcome C.Latent S.Result (RData r_ds))) (T_ops : ℝ≥0∞),
      ExecRCodeDist w P.initCode x₀ (ν₀.map LatentState.data) C.initTime
        (base + C.spaceBound []) ∧
      (∀ t ∈ ν₀.support, ∀ addr < base, t.data.mem addr = x₀.mem addr) ∧
      C.Steps ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      (∀ t ∈ ν_final.support,
        t.data.Bounded w ∧
        (base ≤ t.data.frontier ∧ t.data.frontier ≤ base + C.spaceBound ops ∧
          t.data.regs P.baseReg = base) ∧
        (∀ addr < base, t.data.mem addr = x₀.mem addr)) ∧
      S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      C.initTime + T_ops ≤
        C.initTime + (C.initPotential : ℝ≥0∞) + (C.totalCharge ops : ℝ≥0∞) := by
  obtain ⟨ν₀, he_init, hinv, hcaller₀⟩ := C.init_exec hx₀ hfr₀ hpar hfit₀
  obtain ⟨ν_final, T_ops, hex, hcontract, hcost⟩ := C.steps_exec ops ν₀ hv hfit_ops hinv
  have hmap {Q : SeqOutcome C.Latent S.Result (RData r_ds) → Prop}
      (hQ : ∀ u ∈ ν₀.support, Q (.ofLatentState u)) (t)
      (ht : t ∈ (ν₀.map SeqOutcome.ofLatentState).support) : Q t :=
    ((PMF.mem_support_map_iff _ _ _).mp ht).elim fun u ⟨hu, h⟩ => h ▸ hQ u hu
  exact ⟨ν₀, ν_final, T_ops, he_init, hcaller₀, hex, fun t ht =>
    ⟨hex.bounded (hmap (C.bounded hinv)) t ht, hex.frontier_le (hmap (C.frontier_le hinv)) t ht,
      hex.caller_mem (hmap hcaller₀) t ht⟩,
    hcontract, by simpa only [add_assoc, totalCharge] using add_le_add le_rfl hcost⟩

/-- **End-to-end compiled flat-`RProgram` expected-time theorem (`seq_toExecRProgramDist`).** -/
theorem seq_toExecRProgramDist (C : ObliviousSequenceImpl.{u, v, z} P S w base params)
    (out : Fin r_ds) {x₀ : RData r_ds} (ops : List S.Op)
    (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = base)
    (hpar : ∀ j, x₀.regs (P.initParams j) = params j)
    (hfit₀ : Fits w (base + C.spaceBound []))
    (hv : S.ValidOpSeq ops) (hfit_ops : ObliviousPeakFits w base C.peakSpaceBound [] ops) :
    ∃ (ν₀ : PMF (LatentState C.Latent (RData r_ds)))
      (ν_final : PMF (SeqOutcome C.Latent S.Result (RData r_ds))) (T_prog : ℝ≥0∞),
      ExecRProgramDist w (P.initProg out) out x₀ (ν₀.map LatentState.data) (C.initTime + 1)
        (base + C.spaceBound []) ∧
      (∀ t ∈ ν₀.support, ∀ addr < base, t.data.mem addr = x₀.mem addr) ∧
      C.ProgramSteps (P.opProg out) out ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_prog ∧
      (∀ t ∈ ν_final.support,
        t.data.Bounded w ∧
        (base ≤ t.data.frontier ∧ t.data.frontier ≤ base + C.spaceBound ops ∧
          t.data.regs P.baseReg = base) ∧
        (∀ addr < base, t.data.mem addr = x₀.mem addr)) ∧
      S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      (C.initTime + 1) + T_prog ≤
        (C.initTime + 1) + (C.initPotential : ℝ≥0∞) +
          (C.totalCharge ops : ℝ≥0∞) + (ops.length : ℝ≥0∞) := by
  obtain ⟨ν₀, ν_final, T_ops, he_init, hcaller₀, hex, hfin, hcontract, hcost⟩ :=
    C.seq_expected ops hx₀ hfr₀ hpar hfit₀ hv hfit_ops
  refine ⟨ν₀, ν_final, T_ops + (ops.length : ℝ≥0∞),
    he_init.toExecRProgramDist out, hcaller₀, hex.toExecRProgramDist out, hfin, hcontract, ?_⟩
  calc (C.initTime + 1) + (T_ops + ↑ops.length)
      = (C.initTime + T_ops) + 1 + ↑ops.length := by ac_rfl
    _ ≤ (C.initTime + ↑C.initPotential + ↑(C.totalCharge ops)) + 1 + ↑ops.length :=
        add_le_add (add_le_add hcost le_rfl) le_rfl
    _ = (C.initTime + 1) + ↑C.initPotential + ↑(C.totalCharge ops) + ↑ops.length := by ac_rfl

end ObliviousSequenceImpl

/-- For a functional specification (`[D.HasStepFn stepFn]`), `ObliviousPeakFits` along the
canonical state trajectory `(D.run s₀ pref).1` agrees with `PeakFitsHistory`. -/
theorem obliviousPeakFits_iff_peakFitsHistory (D : StateTransitionSpec.{u, v, z})
    {stepFn : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn]
    (w base : ℕ) (peakSpaceBound : D.State → D.Op → ℕ)
    (s₀ : D.State) (prefOps remOps : List D.Op) :
    ObliviousPeakFits w base (fun pref o => peakSpaceBound (D.run s₀ pref).1 o) prefOps remOps ↔
      PeakFitsHistory w base peakSpaceBound (D.run s₀ prefOps).1 remOps := by
  induction remOps generalizing prefOps with
  | nil => exact Iff.rfl
  | cons o os ih =>
    have hrun : (D.run s₀ (prefOps ++ [o])).1 = (D.stepFn (D.run s₀ prefOps).1 o).1 := by
      rw [D.run_append]; rfl
    simp only [obliviousPeakFits_cons, peakFitsHistory_cons, ih (prefOps ++ [o]), hrun]

end Cslib.DataStructure.WordRAM.Resizable.Randomized

/-! ## Canonical Embedding of `StateTransitionImpl` into `ObliviousSequenceImpl` -/

namespace Cslib.DataStructure.WordRAM.Resizable.Randomized.StateTransitionImpl

open Cslib.WordRAM Cslib.WordRAM.Resizable Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.WordRAM.Resizable.Randomized

variable {B : Basis} {r_ds k_init w base : ℕ}
  {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
  {params : Fin k_init → ℕ} {s₀ : D.State}

private theorem peakFitsOpSeq_of_obliviousPeakFits (C : StateTransitionImpl P D w base params s₀)
    (seqPeakSpaceBound : List D.Op → D.Op → ℕ)
    (hpeak : ∀ (tr : D.Transcript) (s : D.State) (o : D.Op),
      D.ValidTranscript s₀ tr s → D.valid s o → C.peakSpaceBound s o ≤ seqPeakSpaceBound tr.ops o)
    {remOps : List D.Op} :
    ∀ (tr : D.Transcript) (s : D.State),
      D.ValidTranscript s₀ tr s → D.ValidOpSeq s remOps →
      ObliviousPeakFits w base seqPeakSpaceBound tr.ops remOps →
      PeakFitsOpSeq w base C.peakSpaceBound s remOps := by
  induction remOps with
  | nil => intros; trivial
  | cons o os ih =>
    intro tr s htr hv hfit
    refine ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_left (hpeak tr s o htr hv.1) base) hfit.1,
      fun s' a hstep => ?_⟩
    have htr' : D.ValidTranscript s₀ (tr ++ [⟨o, a, s'⟩]) s' :=
      htr.append (.cons ⟨o, a, s'⟩ hv.1 hstep (.nil s'))
    exact ih (tr ++ [⟨o, a, s'⟩]) s' htr' (hv.2 s' a hstep) (by simpa using hfit.2)

private theorem toObliviousSequenceImpl_init_exec (C : StateTransitionImpl P D w base params s₀)
    (seqSpaceBound : List D.Op → ℕ)
    (hspace : ∀ (tr : D.Transcript) (s : D.State),
      D.ValidTranscript s₀ tr s → C.spaceBound s ≤ seqSpaceBound tr.ops)
    {x₀ : RData r_ds} (hx₀ : x₀.Bounded w) (hfr : x₀.frontier = base)
    (hpar : ∀ j, x₀.regs (P.initParams j) = params j)
    (hfit : Fits w (base + seqSpaceBound [])) :
    ∃ ν₀ : PMF (LatentState (TraceLatent D C.Seed) (RData r_ds)),
      ExecRCodeDist w P.initCode x₀ (ν₀.map LatentState.data) C.initTime
        (base + seqSpaceBound []) ∧
      TraceInitInv s₀ (.stateConditional C.seedLaw C.seedSlack)
        C.rep C.potential C.initPotential ν₀ ∧
      ∀ t ∈ ν₀.support, ∀ addr < base, t.data.mem addr = x₀.mem addr := by
  have hspace₀ : base + C.spaceBound s₀ ≤ base + seqSpaceBound [] :=
    Nat.add_le_add_left (hspace [] s₀ (.nil s₀)) base
  obtain ⟨ν₀, he, hseed, hsupp⟩ := C.init_exec hx₀ hfr hpar (Nat.lt_of_le_of_lt hspace₀ hfit)
  refine ⟨ν₀.map fun p => ⟨⟨p.1, s₀, []⟩, p.2⟩,
    (he.mono_peak hspace₀).congr_dist (by rw [PMF.map_comp]; rfl) le_rfl,
    SeedCoupled.traceInitInv_map_init hseed fun p hp =>
      let ⟨hrep, hpot, _⟩ := hsupp p hp; ⟨hrep, hpot⟩,
    fun _ ht => ?_⟩
  obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
  exact (hsupp p hp).2.2

private theorem toObliviousSequenceImpl_steps_exec (C : StateTransitionImpl P D w base params s₀)
    (seqSpaceBound : List D.Op → ℕ) (seqPeakSpaceBound : List D.Op → D.Op → ℕ)
    (opCharge : D.Op → ℕ)
    (hspace : ∀ (tr : D.Transcript) (s : D.State),
      D.ValidTranscript s₀ tr s → C.spaceBound s ≤ seqSpaceBound tr.ops)
    (hpeak : ∀ (tr : D.Transcript) (s : D.State) (o : D.Op),
      D.ValidTranscript s₀ tr s → D.valid s o → C.peakSpaceBound s o ≤ seqPeakSpaceBound tr.ops o)
    (hcharge : ∀ s o, D.valid s o → C.charge s o ≤ opCharge o)
    (ops : List D.Op) (ν₀ : PMF (LatentState (TraceLatent D C.Seed) (RData r_ds)))
    (hv : (D.toObliviousSequenceSpec s₀).ValidOpSeq ops)
    (hfit_ops : ObliviousPeakFits w base seqPeakSpaceBound [] ops)
    (hinv : TraceInitInv s₀ (.stateConditional C.seedLaw C.seedSlack)
      C.rep C.potential C.initPotential ν₀) :
    ∃ (ν_final : PMF (SeqOutcome (TraceLatent D C.Seed) D.Result (RData r_ds))) (T_ops : ℝ≥0∞),
      Randomized.ExecSteps P (D.toObliviousSequenceSpec s₀) (TraceLatent D C.Seed) w base
        seqSpaceBound seqPeakSpaceBound C.encode C.decode [] ops
        (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      (D.toObliviousSequenceSpec s₀).Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_ops ≤ (C.initPotential : ℝ≥0∞) + ((ops.map opCharge).sum : ℝ≥0∞) := by
  have hfit₀ :=
    C.peakFitsOpSeq_of_obliviousPeakFits seqPeakSpaceBound hpeak [] s₀ (.nil s₀) hv hfit_ops
  exact SeedCoupled.toOblivious_steps_exec (singleState := C.singleState)
    opCharge hcharge (fun ⟨_, hrep', _⟩ => hrep')
    (Randomized.ExecSteps P (D.toObliviousSequenceSpec s₀) (TraceLatent D C.Seed) w base
      seqSpaceBound seqPeakSpaceBound C.encode C.decode)
    (fun pref o x μ T =>
      x.Bounded w ∧ (∀ i, P.input i = true → Fits w (C.encode o i)) ∧
      (P.prepare C.encode o x).Bounded w ∧
      ExecRCodeDist w P.code (P.prepare C.encode o x) μ T (base + seqPeakSpaceBound pref o))
    (fun pref o x y a =>
      y.Bounded w ∧
      (base ≤ y.frontier ∧ y.frontier ≤ base + seqSpaceBound (pref ++ [o]) ∧
        y.regs P.baseReg = base) ∧
      C.decode o y.regs = some a ∧ (∀ addr < base, y.mem addr = x.mem addr))
    (fun pref ν => .nil (S := D.toObliviousSequenceSpec s₀) pref ν)
    (fun hstep hrest => .cons (fun t ht =>
      let ⟨⟨hb, hf, hp, he⟩, hq⟩ := hstep t ht; ⟨hb, hf, hp, he, hq⟩) hrest)
    (fun htr hvo hr he =>
      ⟨C.bounded hr, C.arguments_fit _ hvo,
        P.prepare_bounded (C.bounded hr) (C.arguments_fit _ hvo),
        he.mono_peak (Nat.add_le_add_left (hpeak _ _ _ htr hvo) base)⟩)
    (fun {tr o _ _ s' _ _} htr' ⟨hdec, hr', hc⟩ => by
      obtain ⟨hlo, hhi, hb⟩ := C.frontier_le hr'
      have hs : C.spaceBound s' ≤ seqSpaceBound (tr.ops ++ [o]) := by simpa using hspace _ s' htr'
      exact ⟨C.bounded hr', ⟨hlo, hhi.trans (Nat.add_le_add_left hs base), hb⟩, hdec, hc⟩)
    ops ν₀ hv hinv
    fun ν_rel hs₀ hseed hrep hsingle =>
      C.steps_expected_amortized ops ν_rel (fun t ht => by rwa [hs₀ t ht])
        (fun t ht => by rwa [hs₀ t ht]) hseed hrep hsingle

/-- Canonical embedding of any relational
`Cslib.DataStructure.WordRAM.Resizable.Randomized.StateTransitionImpl` certificate into
`ObliviousSequenceImpl` realizing `D.toObliviousSequenceSpec s₀`, given trajectory-indexed resting
and peak word bounds (`seqSpaceBound`, `seqPeakSpaceBound`) and a state-independent operation
charge `opCharge : D.Op → ℕ`. -/
@[expose] noncomputable def toObliviousSequenceImpl (C : StateTransitionImpl P D w base params s₀)
    (seqSpaceBound : List D.Op → ℕ) (seqPeakSpaceBound : List D.Op → D.Op → ℕ)
    (opCharge : D.Op → ℕ := C.charge s₀)
    (hspace : ∀ (tr : D.Transcript) (s : D.State),
      D.ValidTranscript s₀ tr s → C.spaceBound s ≤ seqSpaceBound tr.ops)
    (hpeak : ∀ (tr : D.Transcript) (s : D.State) (o : D.Op),
      D.ValidTranscript s₀ tr s → D.valid s o → C.peakSpaceBound s o ≤ seqPeakSpaceBound tr.ops o)
    (hcharge : ∀ s o, D.valid s o → C.charge s o ≤ opCharge o := by intros; exact le_rfl) :
    ObliviousSequenceImpl.{v, z, max u v z} P (D.toObliviousSequenceSpec s₀) w base params where
  Latent := TraceLatent D C.Seed
  spaceBound := seqSpaceBound
  peakSpaceBound := seqPeakSpaceBound
  initTime := C.initTime
  initPotential := C.initPotential
  charge := opCharge
  initInv :=
    TraceInitInv s₀ (.stateConditional C.seedLaw C.seedSlack) C.rep C.potential C.initPotential
  encode := C.encode
  decode := C.decode
  bounded hinv _ ht := let ⟨_, _, hrep, _⟩ := hinv.2 _ ht; C.bounded hrep
  frontier_le hinv _ ht :=
    let ⟨_, _, hrep, _⟩ := hinv.2 _ ht
    let ⟨hlo, hhi, hbase⟩ := C.frontier_le hrep
    ⟨hlo, hhi.trans (Nat.add_le_add_left (hspace [] s₀ (.nil s₀)) base), hbase⟩
  init_exec hx₀ hfr hpar hfit := by
    exact C.toObliviousSequenceImpl_init_exec seqSpaceBound hspace hx₀ hfr hpar hfit
  steps_exec ops ν₀ hv hfit_ops hinv := by
    exact C.toObliviousSequenceImpl_steps_exec seqSpaceBound seqPeakSpaceBound opCharge
      hspace hpeak hcharge ops ν₀ hv hfit_ops hinv

/-- Canonical embedding of any functional
`Cslib.DataStructure.WordRAM.Resizable.Randomized.StateTransitionImpl` certificate
(`[D.HasStepFn stepFn]`) into `ObliviousSequenceImpl` using the exact canonical trajectory bounds
`pref ↦ C.spaceBound (D.run s₀ pref).1` and `(pref, o) ↦ C.peakSpaceBound (D.run s₀ pref).1 o`. -/
@[expose] noncomputable def toObliviousSequenceImplOfFn
    (C : StateTransitionImpl P D w base params s₀)
    {stepFn : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn]
    (opCharge : D.Op → ℕ := C.charge s₀)
    (hcharge : ∀ s o, D.valid s o → C.charge s o ≤ opCharge o := by intros; exact le_rfl) :
    ObliviousSequenceImpl.{v, z, max u v z} P (D.toObliviousSequenceSpec s₀) w base params :=
  C.toObliviousSequenceImpl
    (fun pref => C.spaceBound (D.run s₀ pref).1)
    (fun pref o => C.peakSpaceBound (D.run s₀ pref).1 o)
    opCharge
    (fun tr s htr => by
      obtain ⟨_, rfl, _⟩ := (D.validTranscript_iff_run s₀ tr s).mp htr; exact le_rfl)
    (fun tr s _ htr _ => by
      obtain ⟨_, rfl, _⟩ := (D.validTranscript_iff_run s₀ tr s).mp htr; exact le_rfl)
    hcharge

@[simp]
theorem toObliviousSequenceImplOfFn_spaceBound (C : StateTransitionImpl P D w base params s₀)
    {stepFn : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn]
    (opCharge) (hcharge) (pref : List D.Op) :
    (C.toObliviousSequenceImplOfFn opCharge hcharge).spaceBound pref =
      C.spaceBound (D.run s₀ pref).1 := rfl

@[simp]
theorem toObliviousSequenceImplOfFn_peakSpaceBound (C : StateTransitionImpl P D w base params s₀)
    {stepFn : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn]
    (opCharge) (hcharge) (pref : List D.Op) (o : D.Op) :
    (C.toObliviousSequenceImplOfFn opCharge hcharge).peakSpaceBound pref o =
      C.peakSpaceBound (D.run s₀ pref).1 o := rfl

@[simp]
theorem toObliviousSequenceImplOfFn_charge (C : StateTransitionImpl P D w base params s₀)
    {stepFn : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn]
    (opCharge) (hcharge) :
    (C.toObliviousSequenceImplOfFn opCharge hcharge).charge = opCharge := rfl

end Cslib.DataStructure.WordRAM.Resizable.Randomized.StateTransitionImpl
