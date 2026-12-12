/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.Resizable.RegisterReduce.Simulation
public import CslibFrontier.DataStructure.WordRAM.Resizable.Randomized.ObliviousSequence
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases

/-!
# Register-Count Reductions for Oblivious-Sequence Certificates

Lifts `reduceResizableSubroutineCode` from
`CslibFrontier.DataStructure.WordRAM.Resizable.RegisterReduce.Simulation` to oblivious-sequence
certificates (`Resizable.Randomized.ObliviousSequenceImpl`), preserving `Latent` and `S.Contract`
verbatim while shifting resting and peak space bounds by `+ (r_ds + 1)`.

## Main definitions

* `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.ExecStepsAbove`: lower-bounded
  specialization of `Resizable.Randomized.ExecStepsBy` for arbitrary relocatable `base`.
* `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.reduceResizableObliviousSequence`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.reduceResizableObliviousSequenceBaseZero`:
  oblivious-sequence `Resizable.Randomized.ObliviousSequenceImpl` register-count reductions.

## Main results

* `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.ExecStepsAbove.of_base_zero`: every
  `Resizable.Randomized.ExecSteps` automatically satisfies `ExecStepsAbove` at `base = 0`.

## Implementation notes

Multi-operation execution is lifted inductively over `ExecStepsAbove` by coupling each physical
`SeqOutcome` distribution `ν'` to its decoded virtual distribution via `decodeRPhys base r_ds`
while maintaining `ResRep base r_ds resBase w` and `base + (r_ds + 1) ≤ frontier` on support.
Unlike `StateTransition`, oblivious-sequence execution prepares input registers freshly on every
step via `SubroutineCode.prepare`, so `resPrepare_in_agree` discharges input-register consistency
without requiring `inRegs.Nodup`.
-/

public section

open scoped ENNReal

namespace Cslib.DataStructure.WordRAM.Resizable.RegisterReduce

open Cslib.WordRAM Cslib.WordRAM.RegisterReduce
open Cslib.WordRAM.Resizable Cslib.WordRAM.Resizable.RegisterReduce
open Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.WordRAM.RegisterReduce
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.SeedCoupled (LatentState StepOutcome SeqOutcome)
open Cslib.DataStructure.WordRAM.Resizable.Randomized (ObliviousPeakFits)

universe u v z

/-! ## Lower-bounded multi-operation execution (`ExecStepsAbove`) -/

/-- Multi-operation execution instantiating `Resizable.Randomized.ExecStepsBy` with
`ExecRCodeDistAbove w base`. -/
abbrev ExecStepsAbove {B : Basis} {r_ds k_init : ℕ}
    (P : SubroutineCode B r_ds k_init)
    (S : DataStructure.ObliviousSequenceSpec.{u, v})
    (Latent : Type z) (w base : ℕ)
    (spaceBound : List S.Op → ℕ) (peakSpaceBound : List S.Op → S.Op → ℕ)
    (encode : S.Op → Fin r_ds → ℕ)
    (decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)) :
    List S.Op → List S.Op → PMF (SeqOutcome Latent S.Result (RData r_ds)) →
      PMF (SeqOutcome Latent S.Result (RData r_ds)) → ℝ≥0∞ → Prop :=
  Randomized.ExecStepsBy (ExecRCodeDistAbove w base) P S Latent w base spaceBound peakSpaceBound
    encode decode

/-- Every `Resizable.Randomized.ExecSteps` automatically satisfies `ExecStepsAbove` at `base = 0`.
-/
theorem ExecStepsAbove.of_base_zero {B : Basis} {r_ds k_init w : ℕ}
    {P : SubroutineCode B r_ds k_init} {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {spaceBound : List S.Op → ℕ} {peakSpaceBound : List S.Op → S.Op → ℕ}
    {encode : S.Op → Fin r_ds → ℕ} {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    {prefOps remOps : List S.Op} {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))}
    {T : ℝ≥0∞}
    (h : Randomized.ExecSteps P S Latent w 0 spaceBound peakSpaceBound encode decode prefOps remOps
      ν ν_final T) :
    ExecStepsAbove P S Latent w 0 spaceBound peakSpaceBound encode decode prefOps remOps
      ν ν_final T :=
  h.mono_step .of_base_zero

/-! ## Inductive lifting of `ExecStepsAbove` and certificate reduction -/

private theorem peakFits_down {Op : Type u} {w base extra : ℕ} {peak : List Op → Op → ℕ}
    {pref ops : List Op} (h : ObliviousPeakFits w base (fun p o => peak p o + extra) pref ops) :
    ObliviousPeakFits w base peak pref ops := by
  induction ops generalizing pref with
  | nil => trivial
  | cons o rest ih =>
    refine ⟨h.1.of_le ?_, ih h.2⟩
    dsimp only
    omega

/-- Per-outcome invariants maintained after one lifted step of an oblivious operation sequence. -/
private structure OblivStepPost {r_ds k_init w base : ℕ}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}} {Latent : Type z}
    (inRegs outRegs : List (Fin r_ds)) (spaceBound : List S.Op → ℕ)
    (decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o))
    (p : List S.Op) (o : S.Op)
    (t' : SeqOutcome Latent S.Result (RData (resPhysRegs k_init inRegs.length outRegs.length)))
    (q' : StepOutcome Latent (S.Result o)
      (RData (resPhysRegs k_init inRegs.length outRegs.length))) : Prop where
  resRep : ResRep base r_ds resBase w q'.data
  frontier_ge : base + (r_ds + 1) ≤ q'.data.frontier
  frontier_le : q'.data.frontier ≤ base + (spaceBound (p ++ [o]) + (r_ds + 1))
  decode_eq :
    decodeOutPhys (resIndexedOut k_init inRegs.length outRegs) decode o q'.data.regs =
      some q'.result
  caller_mem : ∀ addr < base, q'.data.mem addr = t'.data.mem addr

/-- Bundled per-state execution and postcondition guarantees for one lifted oblivious step. -/
private structure OblivStepLift {B : Basis} {r_ds k_init w base : ℕ}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}} {Latent : Type z}
    (φ : exactAdditive.Simulates B) (P : SubroutineCode B r_ds k_init)
    (inRegs outRegs : List (Fin r_ds))
    (spaceBound : List S.Op → ℕ) (peakSpaceBound : List S.Op → S.Op → ℕ)
    (encode : S.Op → Fin r_ds → ℕ)
    (decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o))
    (p : List S.Op) (o : S.Op)
    (t' : SeqOutcome Latent S.Result (RData (resPhysRegs k_init inRegs.length outRegs.length)))
    (μ' : PMF (StepOutcome Latent (S.Result o)
      (RData (resPhysRegs k_init inRegs.length outRegs.length))))
    (T' : ℝ≥0∞) : Prop where
  bounded : t'.data.Bounded w
  arg_fits : ∀ i, (reduceResizableSubroutineCode φ P inRegs outRegs).input i = true →
    Fits w (encodePhys (resIndexedIn k_init outRegs.length inRegs) encode o i)
  prep_bounded :
    ((reduceResizableSubroutineCode φ P inRegs outRegs).prepare
      (encodePhys (resIndexedIn k_init outRegs.length inRegs) encode) o t'.data).Bounded w
  exec : ExecRCodeDist w (reduceResizableSubroutineCode φ P inRegs outRegs).code
    ((reduceResizableSubroutineCode φ P inRegs outRegs).prepare
      (encodePhys (resIndexedIn k_init outRegs.length inRegs) encode) o t'.data)
    (μ'.map StepOutcome.data) T' (base + (peakSpaceBound p o + (r_ds + 1)))
  post : ∀ q' ∈ μ'.support, OblivStepPost (w := w) (base := base) inRegs outRegs spaceBound decode
    p o t' q'

section Oblivious

variable {B : Basis} {r_ds k_init w base : ℕ}
variable {P : SubroutineCode B r_ds k_init} {S : DataStructure.ObliviousSequenceSpec.{u, v}}

private theorem lift_rexecSteps {Latent : Type z} (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (inRegs outRegs : List (Fin r_ds))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ v ∈ inRegs, P.input v = true)
    {spaceBound : List S.Op → ℕ} {peakSpaceBound : List S.Op → S.Op → ℕ}
    {encode : S.Op → Fin r_ds → ℕ} {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ v ∈ outRegs, r₁ v = r₂ v) → decode o r₁ = decode o r₂)
    {prefOps remOps : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))} {T_ops : ℝ≥0∞}
    (h : ExecStepsAbove P S Latent w base spaceBound peakSpaceBound encode decode prefOps remOps
      ν ν_final T_ops) :
    ∀ (ν' : PMF (SeqOutcome Latent S.Result
      (RData (resPhysRegs k_init inRegs.length outRegs.length)))),
      (ν'.map fun t' => (⟨t'.latent, decodeRPhys base r_ds t'.data, t'.transcript⟩ :
        SeqOutcome Latent S.Result (RData r_ds))) = ν →
      (∀ t' ∈ ν'.support, ResRep base r_ds resBase w t'.data ∧
        base + (r_ds + 1) ≤ t'.data.frontier) →
      ObliviousPeakFits w base (fun p o => peakSpaceBound p o + (r_ds + 1)) prefOps remOps →
      ∃ ν'_final : PMF (SeqOutcome Latent S.Result
          (RData (resPhysRegs k_init inRegs.length outRegs.length))),
        Randomized.ExecSteps (reduceResizableSubroutineCode φ P inRegs outRegs) S Latent w
          base (fun p => spaceBound p + (r_ds + 1)) (fun p o => peakSpaceBound p o + (r_ds + 1))
          (encodePhys (resIndexedIn k_init outRegs.length inRegs) encode)
          (decodeOutPhys (resIndexedOut k_init inRegs.length outRegs) decode)
          prefOps remOps ν' ν'_final
          ((dilation : ℝ≥0∞) * T_ops +
            ((remOps.length * callOverhead inRegs.length outRegs.length : ℕ) : ℝ≥0∞)) ∧
        ν'_final.map SeqOutcome.transcript = ν_final.map SeqOutcome.transcript := by
  let rp := resPhysRegs k_init inRegs.length outRegs.length
  let ip := resIndexedIn k_init outRegs.length inRegs
  let decSeq (t' : SeqOutcome Latent S.Result (RData rp)) :
      SeqOutcome Latent S.Result (RData r_ds) :=
    ⟨t'.latent, decodeRPhys base r_ds t'.data, t'.transcript⟩
  induction h with
  | nil p ν =>
    intro ν' hmap _ _
    refine ⟨ν', by simpa using Randomized.ExecSteps.nil p ν', ?_⟩
    rw [← hmap, PMF.map_comp]
    rfl
  | @cons p o rest ν ν_final μ_step T_step T_rest hstep _ ih =>
    intro ν' hmap hrep ⟨hfit_o, hpeak_rest⟩
    let P' := reduceResizableSubroutineCode φ P inRegs outRegs
    -- Phase 1: define the lifted single-step transition kernel `μ'` and coupled next distribution.
    let μ' (t' : SeqOutcome Latent S.Result (RData rp)) :=
      (μ_step (decSeq t')).map fun q =>
        (⟨q.latent, resExitRData k_init inRegs.length base outRegs
          (P'.prepare (encodePhys ip encode) o t'.data).regs q.data, q.result⟩ :
            StepOutcome Latent (S.Result o) (RData rp))
    let T' (t' : SeqOutcome Latent S.Result (RData rp)) : ℝ≥0∞ :=
      (dilation : ℝ≥0∞) * T_step (decSeq t') + (callOverhead inRegs.length outRegs.length : ℝ≥0∞)
    let ν'_next := ν'.bind fun t' => (μ' t').map (t'.appendStep o)
    have hmap_next : ν'_next.map decSeq = ν.bind fun t => (μ_step t).map (t.appendStep o) := by
      rw [← hmap]
      simp only [ν'_next, μ', PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
      exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun t' _ =>
        congrArg ((μ_step (decSeq t')).map ·)
          (funext fun q => by simp [decSeq, SeqOutcome.appendStep, decodeRPhys_resExitRData])
    have hfit' : Fits w (base + peakSpaceBound p o + (r_ds + 1)) := by
      simpa only [Nat.add_assoc] using hfit_o
    -- Phase 2: lift the single-step execution and postconditions pointwise on `ν'.support`.
    have hstep' : ∀ t' ∈ ν'.support,
        OblivStepLift (w := w) (base := base) φ P inRegs outRegs spaceBound peakSpaceBound
          encode decode p o t' (μ' t') (T' t') := by
      intro t' ht'
      obtain ⟨hr1, hge⟩ := hrep t' ht'
      obtain ⟨_, hfit_enc, _, hex, hqsupp⟩ :=
        hstep (decSeq t') (hmap ▸ (PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩)
      have harg_fits (i : Fin rp) (_ : P'.input i = true) :=
        encodePhys_fit hfit_enc (resIndexedIn_only P inRegs hin_only) i
      have hprep_rep := hr1.prepare P'
        (reduceResizableSubroutineCode_baseReg φ P inRegs outRegs ▸ P'.input_baseReg_false)
        (encodePhys ip encode) o harg_fits
      rw [← entryVirtRData_prepare φ P inRegs outRegs hin_cov hin_only encode base o t'.data] at hex
      obtain ⟨hw, hfr_supp⟩ := reduceResizableSubroutineCode_code_dist φ hArity inRegs outRegs
        hprep_rep.base_eq hge hfit' (fun _ h₁ _ h₂ heq =>
          resPrepare_in_agree φ P inRegs outRegs encode o t'.data h₁ h₂ heq) hex
      refine ⟨hr1.bounded, harg_fits, hprep_rep.bounded, ?_, fun q' hq' => ?_⟩
      · rw [← Nat.add_assoc]
        simpa only [μ', T', P', PMF.map_comp, Function.comp_def] using hw
      · supp_cases hq' [μ'] with ⟨q, hq, rfl⟩
        obtain ⟨hqb, ⟨hqlo, hqhi, _⟩, hqdec, hqcal⟩ := hqsupp q hq
        have hqpeak := (hfr_supp q.data ((PMF.mem_support_map_iff ..).mpr ⟨q, hq, rfl⟩)).2
        refine ⟨resExitRData_resRep outRegs hprep_rep.bounded.regs_fits
          hprep_rep.base_eq hqb hqlo (by fits), Nat.add_le_add_right hqlo _,
          (Nat.add_le_add_right hqhi _).trans_eq (Nat.add_assoc ..),
          (decodeOutPhys_resExitRData base outRegs hout_cov _ o q.data).trans hqdec,
          fun addr hlt => (resExitRData_mem_lt k_init inRegs.length base outRegs _ q.data hlt).trans
            (by simpa [decSeq, decodeRPhys, decodePhys, shiftAddr_lt hlt] using hqcal addr hlt)⟩
    -- Phase 3: apply the inductive hypothesis to the remaining suffix and combine expectations.
    obtain ⟨ν'_final, hrest, htr⟩ := ih ν'_next hmap_next (fun u hu => by
      supp_cases hu [ν'_next] with ⟨t', ht', q', hq', rfl⟩
      have hp := (hstep' t' ht').post q' hq'
      exact ⟨hp.resRep, hp.frontier_ge⟩) hpeak_rest
    refine ⟨ν'_final, ?_, htr⟩
    convert Randomized.ExecSteps.cons (fun t' ht' => by
      have hs := hstep' t' ht'
      refine ⟨hs.bounded, hs.arg_fits, hs.prep_bounded, hs.exec, fun q' hq' => ?_⟩
      have hp := hs.post q' hq'
      exact ⟨hp.resRep.bounded,
        ⟨Nat.le_trans (Nat.le_add_right _ _) hp.frontier_ge, hp.frontier_le,
          by simpa only [reduceResizableSubroutineCode_baseReg] using hp.resRep.base_eq⟩,
        hp.decode_eq, hp.caller_mem⟩) hrest using 1
    rw [← hmap, Cslib.Probability.PMF.tsum_map_mul,
      Cslib.Probability.PMF.tsum_mul_affine ν' (fun t' => T_step (decSeq t'))]
    simp only [List.length_cons, Nat.succ_mul, Nat.cast_add]
    ring

variable {params : Fin k_init → ℕ}

private theorem obliv_init_exec (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : Randomized.ObliviousSequenceImpl.{u, v, z} P S w base params)
    (inRegs outRegs : List (Fin r_ds))
    (hinit_above : ∀ {x₀ : RData r_ds},
      x₀.Bounded w → x₀.frontier = base → (∀ j, x₀.regs (P.initParams j) = params j) →
      Fits w (base + C.spaceBound []) →
      ∃ ν₀ : PMF (LatentState C.Latent (RData r_ds)),
        ExecRCodeDistAbove w base P.initCode x₀ (ν₀.map LatentState.data) C.initTime
          (base + C.spaceBound []) ∧
        C.initInv ν₀ ∧ ∀ t ∈ ν₀.support, ∀ addr < base, t.data.mem addr = x₀.mem addr)
    {x₀ : RData (resPhysRegs k_init inRegs.length outRegs.length)}
    (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = base)
    (hpar : ∀ j, x₀.regs (resInitParam j) = params j)
    (hfit : Fits w (base + (C.spaceBound [] + (r_ds + 1)))) :
    ∃ ν₀' : PMF (LatentState C.Latent (RData (resPhysRegs k_init inRegs.length outRegs.length))),
      ExecRCodeDist w (reduceResizableSubroutineCode φ P inRegs outRegs).initCode x₀
        (ν₀'.map LatentState.data) ((resInitOverhead r_ds : ℝ≥0∞) + (dilation : ℝ≥0∞) * C.initTime)
        (base + (C.spaceBound [] + (r_ds + 1))) ∧
      ((∀ t' ∈ ν₀'.support, ResRep base r_ds resBase w t'.data) ∧
        C.initInv (ν₀'.map fun t' => ⟨t'.latent, decodeRPhys base r_ds t'.data⟩)) ∧
      ∀ t' ∈ ν₀'.support, ∀ addr < base, t'.data.mem addr = x₀.mem addr := by
  have hzero : ∀ a, base ≤ a → x₀.mem a = 0 := fun a ha => hx₀.zero_above (hfr₀ ▸ ha)
  obtain ⟨ν₀, hnu_ex, hinv, hcal⟩ := hinit_above
    (initVirtRData_bounded P (fun j => hpar j ▸ hx₀.regs_fits _) (fun a _ => hx₀.mem_fits a)
      (hfr₀ ▸ hx₀.frontier_fits) hzero) rfl (initVirtRData_params P base params x₀.mem) (by fits)
  obtain ⟨hex, hfr_supp⟩ := reduceResizableSubroutineCode_initCode_dist φ hArity inRegs outRegs
    hfr₀ hzero hpar hfit hnu_ex
  refine ⟨ν₀.map fun t => ⟨t.latent, liftInitRData base x₀.regs t.data⟩,
    by simpa only [PMF.map_comp, Function.comp_def] using hex, ⟨fun t' ht' => ?_, ?_⟩,
    fun t' ht' addr hlt => ?_⟩
  · supp_cases ht' with ⟨t, ht, rfl⟩
    obtain ⟨hylo, hyhi⟩ := hfr_supp t.data ((PMF.mem_support_map_iff ..).mpr ⟨t, ht, rfl⟩)
    exact liftInitRData_resRep hx₀.regs_fits (C.bounded hinv t ht) hylo (by fits)
  · simpa only [PMF.map_comp, Function.comp_def, decodeRPhys_liftInitRData,
      show (fun t : LatentState C.Latent (RData r_ds) => t) = id from rfl, PMF.map_id] using hinv
  · supp_cases ht' with ⟨t, ht, rfl⟩
    exact (liftInitRData_mem_lt base x₀.regs t.data hlt).trans (hcal t ht addr hlt)

private theorem obliv_steps_exec (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : Randomized.ObliviousSequenceImpl.{u, v, z} P S w base params)
    (inRegs outRegs : List (Fin r_ds))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ v ∈ inRegs, P.input v = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ v ∈ outRegs, r₁ v = r₂ v) → C.decode o r₁ = C.decode o r₂)
    (hsteps_above : ∀ (ops : List S.Op) (ν₀ : PMF (LatentState C.Latent (RData r_ds))),
      S.ValidOpSeq ops → ObliviousPeakFits w base C.peakSpaceBound [] ops → C.initInv ν₀ →
      ∃ (ν_final : PMF (SeqOutcome C.Latent S.Result (RData r_ds))) (T_ops : ℝ≥0∞),
        ExecStepsAbove P S C.Latent w base C.spaceBound C.peakSpaceBound C.encode C.decode [] ops
          (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
        S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
        T_ops ≤ (C.initPotential : ℝ≥0∞) + ((ops.map C.charge).sum : ℝ≥0∞))
    (ops : List S.Op)
    (ν₀' : PMF (LatentState C.Latent (RData (resPhysRegs k_init inRegs.length outRegs.length))))
    (hv : S.ValidOpSeq ops)
    (hpeak : ObliviousPeakFits w base (fun p o => C.peakSpaceBound p o + (r_ds + 1)) [] ops)
    (hres_supp : ∀ t' ∈ ν₀'.support, ResRep base r_ds resBase w t'.data)
    (hinv_dec : C.initInv (ν₀'.map fun t' => ⟨t'.latent, decodeRPhys base r_ds t'.data⟩)) :
    ∃ (ν'_final : PMF (SeqOutcome C.Latent S.Result
        (RData (resPhysRegs k_init inRegs.length outRegs.length)))) (T_ops : ℝ≥0∞),
      Randomized.ExecSteps (reduceResizableSubroutineCode φ P inRegs outRegs) S C.Latent w base
        (fun p => C.spaceBound p + (r_ds + 1)) (fun p o => C.peakSpaceBound p o + (r_ds + 1))
        (encodePhys (resIndexedIn k_init outRegs.length inRegs) C.encode)
        (decodeOutPhys (resIndexedOut k_init inRegs.length outRegs) C.decode) [] ops
        (ν₀'.map SeqOutcome.ofLatentState) ν'_final T_ops ∧
      S.Contract ops (ν'_final.map SeqOutcome.transcript) ∧
      T_ops ≤ ((dilation * C.initPotential : ℕ) : ℝ≥0∞) +
        ((ops.map fun o => dilation * C.charge o +
          callOverhead inRegs.length outRegs.length).sum : ℝ≥0∞) := by
  obtain ⟨ν_final, T_ops, hex, hcon, hT⟩ := hsteps_above ops _ hv (peakFits_down hpeak) hinv_dec
  obtain ⟨ν'_final, hex', htr⟩ := lift_rexecSteps φ hArity inRegs outRegs hin_cov hin_only
    hout_cov hex (ν₀'.map SeqOutcome.ofLatentState)
    (by simp [PMF.map_comp, Function.comp_def, SeqOutcome.ofLatentState])
    (fun t' ht' => by
      supp_cases ht' with ⟨u, hu, rfl⟩
      have hr1 := hres_supp u hu
      have hlo := (C.frontier_le hinv_dec _ ((PMF.mem_support_map_iff ..).mpr ⟨u, hu, rfl⟩)).1
      exact ⟨hr1, hr1.base_add_slots_le hlo⟩)
    hpeak
  refine ⟨ν'_final, _, hex', htr ▸ hcon, ?_⟩
  rw [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate, smul_eq_mul,
    Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ← add_assoc]
  exact add_le_add ((mul_le_mul_right hT _).trans_eq (by rw [mul_add, Nat.cast_mul])) le_rfl

/-- Reduce any randomized `Resizable.Randomized.ObliviousSequenceImpl` certificate down to
`resPhysRegs k_init inRegs.length outRegs.length` registers (`1` persistent register `resBase`),
preserving `Latent` and `S.Contract` verbatim and shifting resting and peak bounds by
`+ (r_ds + 1)`. -/
@[expose] noncomputable def reduceResizableObliviousSequence (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : Randomized.ObliviousSequenceImpl.{u, v, z} P S w base params)
    (inRegs outRegs : List (Fin r_ds))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ v ∈ inRegs, P.input v = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ v ∈ outRegs, r₁ v = r₂ v) → C.decode o r₁ = C.decode o r₂)
    (hinit_above : ∀ {x₀ : RData r_ds},
      x₀.Bounded w → x₀.frontier = base → (∀ j, x₀.regs (P.initParams j) = params j) →
      Fits w (base + C.spaceBound []) →
      ∃ ν₀ : PMF (LatentState C.Latent (RData r_ds)),
        ExecRCodeDistAbove w base P.initCode x₀ (ν₀.map LatentState.data) C.initTime
          (base + C.spaceBound []) ∧
        C.initInv ν₀ ∧ ∀ t ∈ ν₀.support, ∀ addr < base, t.data.mem addr = x₀.mem addr)
    (hsteps_above : ∀ (ops : List S.Op) (ν₀ : PMF (LatentState C.Latent (RData r_ds))),
      S.ValidOpSeq ops → ObliviousPeakFits w base C.peakSpaceBound [] ops → C.initInv ν₀ →
      ∃ (ν_final : PMF (SeqOutcome C.Latent S.Result (RData r_ds))) (T_ops : ℝ≥0∞),
        ExecStepsAbove P S C.Latent w base C.spaceBound C.peakSpaceBound C.encode C.decode [] ops
          (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
        S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
        T_ops ≤ (C.initPotential : ℝ≥0∞) + ((ops.map C.charge).sum : ℝ≥0∞)) :
    Randomized.ObliviousSequenceImpl.{u, v, z}
      (reduceResizableSubroutineCode φ P inRegs outRegs) S w base params where
  Latent := C.Latent
  spaceBound p := C.spaceBound p + (r_ds + 1)
  peakSpaceBound p o := C.peakSpaceBound p o + (r_ds + 1)
  initTime := (resInitOverhead r_ds : ℝ≥0∞) + (dilation : ℝ≥0∞) * C.initTime
  initPotential := dilation * C.initPotential
  charge o := dilation * C.charge o + callOverhead inRegs.length outRegs.length
  initInv ν₀' :=
    (∀ t' ∈ ν₀'.support, ResRep base r_ds resBase w t'.data) ∧
      C.initInv (ν₀'.map fun t' => ⟨t'.latent, decodeRPhys base r_ds t'.data⟩)
  encode := encodePhys (resIndexedIn k_init outRegs.length inRegs) C.encode
  decode := decodeOutPhys (resIndexedOut k_init inRegs.length outRegs) C.decode
  bounded hinv t' ht' := (hinv.1 t' ht').bounded
  frontier_le hinv t' ht' := by
    obtain ⟨hlo, hhi, _⟩ := C.frontier_le hinv.2 ⟨t'.latent, decodeRPhys base r_ds t'.data⟩
      ((PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩)
    simpa only [reduceResizableSubroutineCode_baseReg] using (hinv.1 t' ht').frontier_le hlo hhi
  init_exec hx₀ hfr₀ hpar hfit := by
    rw [reduceResizableSubroutineCode_initParams] at hpar
    exact obliv_init_exec φ hArity C inRegs outRegs hinit_above hx₀ hfr₀ hpar hfit
  steps_exec ops ν₀' hv hpeak := fun ⟨hres_supp, hinv_dec⟩ => by
    exact obliv_steps_exec φ hArity C inRegs outRegs hin_cov hin_only hout_cov hsteps_above
      ops ν₀' hv hpeak hres_supp hinv_dec

/-- Zero-overhead `base = 0` specialization of `reduceResizableObliviousSequence` requiring no
`ExecRCodeDistAbove` / `ExecStepsAbove` proofs. -/
noncomputable abbrev reduceResizableObliviousSequenceBaseZero (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : Randomized.ObliviousSequenceImpl.{u, v, z} P S w 0 params)
    (inRegs outRegs : List (Fin r_ds))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ v ∈ inRegs, P.input v = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ v ∈ outRegs, r₁ v = r₂ v) → C.decode o r₁ = C.decode o r₂) :=
  reduceResizableObliviousSequence φ hArity C inRegs outRegs hin_cov hin_only hout_cov
    (fun hx₀ hfr hpar hfit =>
      let ⟨ν₀, he, hi, hc⟩ := C.init_exec hx₀ hfr hpar hfit
      ⟨ν₀, .of_base_zero he, hi, hc⟩)
    (fun ops ν₀ hv hp hi =>
      let ⟨νf, T, he, hc, hT⟩ := C.steps_exec ops ν₀ hv hp hi
      ⟨νf, T, .of_base_zero he, hc, hT⟩)

end Oblivious

end Cslib.DataStructure.WordRAM.Resizable.RegisterReduce
