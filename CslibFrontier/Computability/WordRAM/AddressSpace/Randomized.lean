/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Spec
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Probability.PMF.Event

/-!
# Adaptive-adversary clocked randomized execution for address-space-based word RAMs

This module adds clocked randomized operational semantics, syntactic `rand`-freeness predicates,
extended-nonnegative-real expected running time, and CPU-independent randomized solving contracts
for `Cslib.WordRAM.AddressSpace.Program`, reusing `Cslib.WordRAM.AddressSpace.Outcome` directly with
absorbing `.halt` and `.fault` outcomes. All definitions and theorems are universe-polymorphic over
`ι : Type*` via heterogeneous `PFunctor.FreeM.bind` in `stepRand`, except
`Cslib.WordRAM.AddressSpace.runRand_isQueryBounded_zero_of_isRandFree`, where
`OracleComp.IsQueryBounded` pins `ι` to `Type`.

On `Instr.rand dst src`, when the bound stored in `src` fits the CPU word width, `stepRand` draws
uniformly from the inclusive integer range `[0, regs src]` via `ProbComp.unifFin`, writes the sample
into `dst`, and advances the program counter by `1`. If the value in `src` does not fit the CPU word
width, `stepRand` transitions to the absorbing `.fault` outcome. Every non-`rand` instruction
delegates directly to `Cslib.WordRAM.AddressSpace.stepWith`, with fill words for `Instr.grow`
supplied by a time- and state-adaptive adversary (`Cslib.WordRAM.AddressSpace.Adv`).

Expected running time (`Cslib.WordRAM.AddressSpace.expectedTime`) sums `PMF.toOuterMeasure` of
`(Outcome.haltedSet ι r)ᶜ` (both `.next` and `.fault`) across all step horizons and takes the
supremum over all adaptive adversaries. Unlike `Cslib.WordRAM.expectedTime` and
`Cslib.WordRAM.Resizable.expectedTimeDemonic` (which sum only active running mass so faulting
contributes `0`), summing `(Outcome.haltedSet ι r)ᶜ` assigns `⊤` to faulting runs as well as
diverging runs, and agrees identically with summing active `.next` mass on every `RandFaultFree`
execution.

This module is original infrastructure for tracking issue `#13293` and stays independent of
`Cslib.DataStructure.StateTransitionSpec` and `Cslib.WordRAM.Resizable`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.Instr.IsRandFree`, `Cslib.WordRAM.AddressSpace.Program.IsRandFree`:
  syntactic absence predicates for `Instr.rand` with `Decidable` instances.
* `Cslib.WordRAM.AddressSpace.Adv`, `Cslib.WordRAM.AddressSpace.Adv.shift`: time- and state-adaptive
  growth fill adversaries and temporal shifting.
* `Cslib.WordRAM.AddressSpace.Outcome.Bounded`, `Cslib.WordRAM.AddressSpace.Outcome.haltedSet`:
  word-width boundedness and the halted event subset on `Cslib.WordRAM.AddressSpace.Outcome`.
* `Cslib.WordRAM.AddressSpace.stepRand`, `Cslib.WordRAM.AddressSpace.runRand`,
  `Cslib.WordRAM.AddressSpace.evalRand`: single-step and clocked randomized execution in `ProbComp`
  and `PMF`.
* `Cslib.WordRAM.AddressSpace.RandFaultFree`, `Cslib.WordRAM.AddressSpace.expectedTime`:
  adaptive-adversary fault freedom and worst-case expected step count in `ℝ≥0∞`.
* `Cslib.WordRAM.AddressSpace.Program.SolvesRandAt`,
  `Cslib.WordRAM.AddressSpace.CPUModel.SolvesRand`, `Cslib.WordRAM.AddressSpace.UniformSolvesRand`:
  randomized solving contracts over the unchanged CPU-independent
  `Cslib.WordRAM.AddressSpace.ProblemSpec`, with input admissibility on `UniformSolvesRand`.

## Main results

* `Cslib.WordRAM.AddressSpace.runRand_add`: additive composition of clocked runs with `Adv.shift`.
* `Cslib.WordRAM.AddressSpace.stepRand_bounded`, `Cslib.WordRAM.AddressSpace.runRand_bounded`:
  preservation of `Outcome.Bounded` on supported outcomes.
* `Cslib.WordRAM.AddressSpace.runRand_congr_adv`: adversary independence on `Program.IsGrowFree`
  programs.
* `Cslib.WordRAM.AddressSpace.runRand_eq_pure_halted_iff`: full two-way equivalence between pure
  halting across all adaptive adversaries and `DemonicHalts` on arbitrary programs.
* `Cslib.WordRAM.AddressSpace.runRand_isQueryBounded_zero_of_isRandFree`: zero oracle queries on
  `rand`-free programs.
* `Cslib.WordRAM.AddressSpace.runRand_weaken`, `Cslib.WordRAM.AddressSpace.runRand_mapOp`:
  invariance under address space capability weakening and basis homomorphisms.
* `Cslib.WordRAM.AddressSpace.expectedTime_le_of_halted`,
  `Cslib.WordRAM.AddressSpace.expectedTime_eq_top_of_fault`,
  `Cslib.WordRAM.AddressSpace.RandFaultFree.of_expectedTime_ne_top`,
  `Cslib.WordRAM.AddressSpace.RandFaultFree.expectedTime_eq_tsum_next`,
  `Cslib.WordRAM.AddressSpace.almostSurelyHalts_of_expectedTime_ne_top`: tail-sum bounds, divergence
  to `⊤` on fault, fault-freedom and active-mass sum characterization, and almost-sure halting from
  finite expected time.
* `Cslib.WordRAM.AddressSpace.RandFaultFree.runRand_mapSimulates`,
  `Cslib.WordRAM.AddressSpace.RandFaultFree.evalRand_mapSimulates`,
  `Cslib.WordRAM.AddressSpace.RandFaultFree.mapSimulates`,
  `Cslib.WordRAM.AddressSpace.RandFaultFree.expectedTime_mapSimulates`: invariance of fault-free
  randomized execution, fault freedom, and expected time along `Basis.Simulates`.
* `Cslib.WordRAM.AddressSpace.Program.SolvesRandAt.faultFree`,
  `Cslib.WordRAM.AddressSpace.Program.SolvesRandAt.of_haltedWithin`,
  `Cslib.WordRAM.AddressSpace.Program.SolvesAt.toSolvesRandAt`: derived fault freedom from
  almost-sure halting, finite-horizon constructor, and collapse of deterministic `Program.SolvesAt`
  into `Program.SolvesRandAt`.
* `Cslib.WordRAM.AddressSpace.Program.SolvesRandAt.mapSimulates`,
  `Cslib.WordRAM.AddressSpace.CPUModel.SolvesRand.mapSimulates`,
  `Cslib.WordRAM.AddressSpace.UniformSolvesRand.mapSimulates`,
  `Cslib.WordRAM.AddressSpace.Program.SolvesRandAt.mapOp`,
  `Cslib.WordRAM.AddressSpace.CPUModel.SolvesRand.mapOp`,
  `Cslib.WordRAM.AddressSpace.UniformSolvesRand.mapOp`,
  `Cslib.WordRAM.AddressSpace.Program.SolvesRandAt.weaken`,
  `Cslib.WordRAM.AddressSpace.CPUModel.SolvesRand.weaken`,
  `Cslib.WordRAM.AddressSpace.UniformSolvesRand.weaken`: zero-overhead transport of randomized
  solutions along `Basis.Simulates`, `Basis.Hom`, and pointwise `≤` on `AddressSpaceSig`.
-/

public section

open scoped ENNReal

namespace Cslib.WordRAM.AddressSpace

/-! ## Syntactic `rand`-freeness, adversaries, and outcome predicates -/

variable {ι : Type*} {σ σ₁ σ₂ : AddressSpaceSig ι} {B B' : Basis} {r : ℕ}

/-- An instruction is `rand`-free when it is not `Instr.rand`. -/
@[expose] def Instr.IsRandFree : Instr σ B r → Prop
  | .rand _ _ => False
  | _ => True

/-- Decidability of `Instr.IsRandFree`. -/
instance (i : Instr σ B r) : Decidable i.IsRandFree :=
  match i with
  | .rand _ _ => isFalse id
  | .op _ | .grow .. | .jump _ | .branch _ _ | .halt => isTrue trivial

/-- A program is `rand`-free when none of its instructions is `Instr.rand`. -/
@[expose] def Program.IsRandFree (p : Program σ B r) : Prop :=
  ∀ i ∈ p, i.IsRandFree

/-- Decidability of `Program.IsRandFree`. -/
instance (p : Program σ B r) : Decidable p.IsRandFree :=
  inferInstanceAs (Decidable (∀ i ∈ p, i.IsRandFree))

/-- Time- and state-adaptive adversary choosing fill words for `Instr.grow` from the step index,
current execution state, and grown address space index. -/
abbrev Adv (ι : Type*) (r : ℕ) := ℕ → State ι r → ι → ℕ

/-- Shift an adaptive adversary forward by `d` steps. -/
@[expose] def Adv.shift (d : ℕ) (adv : Adv ι r) : Adv ι r :=
  fun t s i => adv (t + d) s i

/-- Word-width boundedness lifted to execution outcomes. -/
@[expose] def Outcome.Bounded (w : ℕ) : Outcome ι r → Prop
  | .next s => s.data.Bounded w
  | .halt addressSpaces => addressSpaces.Bounded
  | .fault => True

/-- Cleanly halted execution outcomes. -/
@[expose] def Outcome.haltedSet (ι : Type*) (r : ℕ) : Set (Outcome ι r) :=
  {cfg | ∃ addressSpaces, cfg = .halt addressSpaces}

/-! ## Clocked randomized execution -/

/-- Execute one randomized step of `p` at CPU width `w` with growth fill selector `fill`.
When `p[s.pc]? = some (.rand dst src)` and `Fits w (s.data.regs src)`, samples uniformly from the
inclusive range `[0, s.data.regs src]` via `ProbComp.unifFin (s.data.regs src)`, stores the value
in `dst`, and advances `pc` by `1`. Faults if `¬Fits w (s.data.regs src)`. Every non-`rand`
instruction delegates directly to `stepWith w (fill s) p s`, and `.halt` and `.fault` outcomes are
absorbing. -/
@[expose] def stepRand [DecidableEq ι] (w : ℕ) (fill : State ι r → ι → ℕ)
    (p : Program σ B r) : Outcome ι r → ProbComp (Outcome ι r)
  | .next s =>
    match p[s.pc]? with
    | some (.rand dst src) =>
      if Fits w (s.data.regs src) then
        PFunctor.FreeM.bind (ProbComp.unifFin (s.data.regs src)) fun k =>
          pure (.next ⟨s.pc + 1, s.data.set dst k.val⟩)
      else
        pure .fault
    | _ => pure (stepWith w (fill s) p s)
  | cfg => pure cfg

/-- Clocked `T`-step randomized execution of `p` at CPU width `w` under adaptive adversary `adv`.
Step `0` queries `adv 0`, and each recursive step shifts `adv` forward by `1`. -/
@[expose] def runRand [DecidableEq ι] (w : ℕ) (adv : Adv ι r) (p : Program σ B r) :
    ℕ → Outcome ι r → ProbComp (Outcome ι r)
  | 0, cfg => pure cfg
  | T + 1, cfg => do
    let cfg' ← stepRand w (adv 0) p cfg
    runRand w (adv.shift 1) p T cfg'

/-- Outcome distribution produced by `runRand` after `T` steps starting from state `s`. -/
@[expose] noncomputable def evalRand [DecidableEq ι] (w : ℕ) (adv : Adv ι r)
    (p : Program σ B r) (T : ℕ) (s : State ι r) : PMF (Outcome ι r) :=
  (runRand w adv p T (.next s)).eval

private theorem stepRand_eq_stepWith [DecidableEq ι] {w : ℕ} {fill : State ι r → ι → ℕ}
    {p : Program σ B r} {s : State ι r} (h : ∀ dst src, p[s.pc]? ≠ some (.rand dst src)) :
    stepRand w fill p (.next s) = pure (stepWith w (fill s) p s) := by
  rcases hpc : p[s.pc]? with _ | (_ | _ | _ | _ | _ | ⟨dst, src⟩) <;>
    first | exact absurd hpc (h _ _) | simp only [stepRand, hpc]

/-- Halted outcomes remain fixed under clocked randomized execution. -/
@[simp] theorem runRand_halted [DecidableEq ι] (w : ℕ) (adv : Adv ι r) (p : Program σ B r)
    (T : ℕ) (addressSpaces : AddressSpaceStore ι) :
    runRand w adv p T (.halt addressSpaces) = pure (.halt addressSpaces) := by
  induction T generalizing adv with
  | zero => rfl
  | succ T ih => simp only [runRand, stepRand, pure_bind, ih]

/-- Fault outcomes remain fixed under clocked randomized execution. -/
@[simp] theorem runRand_faulted [DecidableEq ι] (w : ℕ) (adv : Adv ι r) (p : Program σ B r)
    (T : ℕ) :
    runRand w adv p T .fault = pure .fault := by
  induction T generalizing adv with
  | zero => rfl
  | succ T ih => simp only [runRand, stepRand, pure_bind, ih]

/-- Clocked randomized runs compose additively in `ProbComp`, shifting the adversary by `T₁`. -/
theorem runRand_add [DecidableEq ι] (w : ℕ) (adv : Adv ι r) (p : Program σ B r)
    (T₁ T₂ : ℕ) (cfg : Outcome ι r) :
    runRand w adv p (T₁ + T₂) cfg = (do
      let cfg' ← runRand w adv p T₁ cfg
      runRand w (adv.shift T₁) p T₂ cfg') := by
  induction T₁ generalizing adv cfg with
  | zero =>
    simp only [Nat.zero_add, runRand, pure_bind]
    rfl
  | succ T₁ ih =>
    rw [Nat.succ_add, runRand, runRand, bind_assoc]
    refine congrArg (stepRand w (adv 0) p cfg >>= ·) (funext fun cfg' => ?_)
    rw [ih]
    have hshift : (adv.shift 1).shift T₁ = adv.shift (T₁ + 1) := by
      funext t s i
      simp only [Adv.shift, Nat.add_assoc]
    rw [hshift]

/-! ## Boundedness, adversary independence, and deterministic collapse -/

/-- Every outcome in the support of a single `stepRand` preserves `Outcome.Bounded w`. -/
theorem stepRand_bounded [DecidableEq ι] {w : ℕ} {fill : State ι r → ι → ℕ}
    {p : Program σ B r} {cfg cfg' : Outcome ι r}
    (hcfg : cfg.Bounded w) (hmem : cfg' ∈ (stepRand w fill p cfg).support) :
    cfg'.Bounded w := by
  cases cfg with
  | halt _ | fault => exact (OracleComp.eq_of_mem_supportWith_pure hmem).symm ▸ hcfg
  | next s =>
    by_cases hr : ∃ dst src, p[s.pc]? = some (.rand dst src)
    · obtain ⟨dst, src, hpc⟩ := hr
      by_cases hfit : Fits w (s.data.regs src)
      · simp only [stepRand, hpc, hfit, ↓reduceIte] at hmem
        obtain ⟨k, -, hk⟩ := OracleComp.mem_supportWith_freeMBind_iff.mp hmem
        cases OracleComp.eq_of_mem_supportWith_pure hk
        refine ⟨fun j => ?_, hcfg.2⟩
        rcases eq_or_ne j dst with rfl | hne
        · simpa [Data.set] using hfit.of_le (Nat.le_of_lt_succ k.isLt)
        · simpa [Data.set, Function.update_of_ne hne] using hcfg.1 j
      · simp only [stepRand, hpc, hfit, ↓reduceIte] at hmem
        cases OracleComp.eq_of_mem_supportWith_pure hmem
        trivial
    · rw [stepRand_eq_stepWith fun dst src hpc => hr ⟨dst, src, hpc⟩] at hmem
      cases OracleComp.eq_of_mem_supportWith_pure hmem
      cases hstep : stepWith w (fill s) p s with
      | next s' => exact stepWith_bounded hcfg hstep
      | halt addressSpaces =>
        have hstore : addressSpaces = s.data.addressSpaces := by
          unfold stepWith at hstep
          rcases hpc : p[s.pc]? with _ | (_ | _ | _ | _ | _ | _)
          · simp [hpc] at hstep
          · simp only [hpc] at hstep
            split at hstep <;> cases hstep
          · simp only [hpc] at hstep
            split at hstep <;> cases hstep
          · simp [hpc] at hstep
          · simp [hpc] at hstep
          · simpa [hpc] using hstep.symm
          · simp [hpc] at hstep
        exact hstore ▸ hcfg.2
      | fault => trivial

/-- Every outcome in the support of `runRand` preserves `Outcome.Bounded w`. -/
theorem runRand_bounded [DecidableEq ι] {w T : ℕ} {adv : Adv ι r} {p : Program σ B r}
    {cfg cfg' : Outcome ι r}
    (hcfg : cfg.Bounded w) (hmem : cfg' ∈ (runRand w adv p T cfg).support) :
    cfg'.Bounded w := by
  induction T generalizing adv cfg with
  | zero => exact (OracleComp.eq_of_mem_supportWith_pure hmem).symm ▸ hcfg
  | succ T ih =>
    obtain ⟨mid, hmid, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hmem
    exact ih (stepRand_bounded hcfg hmid) hrest

/-- On a `grow`-free program, `runRand` is independent of the adaptive adversary. -/
theorem runRand_congr_adv [DecidableEq ι] (w : ℕ) (adv₁ adv₂ : Adv ι r)
    {p : Program σ B r} (hg : p.IsGrowFree) (T : ℕ) (cfg : Outcome ι r) :
    runRand w adv₁ p T cfg = runRand w adv₂ p T cfg := by
  induction T generalizing adv₁ adv₂ cfg with
  | zero => rfl
  | succ T ih =>
    have hstep : stepRand w (adv₁ 0) p cfg = stepRand w (adv₂ 0) p cfg := by
      cases cfg with
      | halt _ | fault => rfl
      | next s =>
        by_cases hr : ∃ dst src, p[s.pc]? = some (.rand dst src)
        · obtain ⟨dst, src, hpc⟩ := hr
          simp only [stepRand, hpc]
        · rw [stepRand_eq_stepWith fun d a hpc => hr ⟨d, a, hpc⟩,
            stepRand_eq_stepWith fun d a hpc => hr ⟨d, a, hpc⟩,
            stepWith_congr_fill (adv₁ 0 s) (adv₂ 0 s) hg s]
    simp only [runRand, hstep]
    exact congrArg (stepRand w (adv₂ 0) p cfg >>= ·) (funext (ih _ _))

private theorem runRand_eq_pure_halted_of_demonicHalts [DecidableEq ι] {w bound : ℕ}
    {p : Program σ B r} {s : State ι r} {post : AddressSpaceStore ι → Prop}
    (h : DemonicHalts w p s post bound) (adv : Adv ι r) :
    ∃ fin, post fin ∧ runRand w adv p bound (.next s) = pure (.halt fin) := by
  induction bound generalizing s adv with
  | zero => cases h
  | succ bound ih =>
    have hneRand {o : Outcome ι r} (hstep : stepWith w (adv 0 s) p s = o) (ho : o ≠ .fault)
        (dst src : Fin r) (hpc : p[s.pc]? = some (.rand dst src)) : False :=
      ho (by simpa [stepWith, hpc] using hstep.symm)
    rcases h.stepWith_cases (adv 0 s) with ⟨hhalt, hpost⟩ | ⟨s', hnext, hrest⟩
    · refine ⟨s.data.addressSpaces, hpost, ?_⟩
      rw [runRand, stepRand_eq_stepWith (hneRand hhalt (by simp)), hhalt, pure_bind, runRand_halted]
    · rw [runRand, stepRand_eq_stepWith (hneRand hnext (by simp)), hnext, pure_bind]
      exact ih hrest (adv.shift 1)

private def advPrepend (v : ℕ) (adv : Adv ι r) : Adv ι r
  | 0, _, _ => v
  | k + 1, s, i => adv k s i

private theorem shift_one_advPrepend (v : ℕ) (adv : Adv ι r) :
    (advPrepend v adv).shift 1 = adv := rfl

/-- Halting purely under every adaptive adversary in `bound` steps is equivalent to `DemonicHalts`
for every program `p`. -/
theorem runRand_eq_pure_halted_iff [DecidableEq ι] {w bound : ℕ}
    {p : Program σ B r} {s : State ι r} {post : AddressSpaceStore ι → Prop} :
    (∀ adv : Adv ι r, ∃ fin, post fin ∧
      runRand w adv p bound (.next s) = pure (.halt fin)) ↔
      DemonicHalts w p s post bound := by
  refine ⟨fun h => ?_, runRand_eq_pure_halted_of_demonicHalts⟩
  induction bound generalizing s with
  | zero =>
    obtain ⟨_, _, heq⟩ := h (fun _ _ _ => 0)
    cases (PFunctor.FreeM.pure_inj _ _).mp heq
  | succ bound ih =>
    have hfault (hnr : ∀ dst src, p[s.pc]? ≠ some (.rand dst src))
        (hf : stepWith w (fun _ => 0) p s = .fault) : False := by
      obtain ⟨_, _, heq⟩ := h (fun _ _ _ => 0)
      rw [runRand, stepRand_eq_stepWith hnr, hf, pure_bind, runRand_faulted] at heq
      cases (PFunctor.FreeM.pure_inj _ _).mp heq
    cases hpc : p[s.pc]? with
    | none => exact (hfault (by simp [hpc]) (by simp [stepWith, hpc])).elim
    | some instr =>
      cases instr with
      | halt =>
        obtain ⟨fin, hpost, heq⟩ := h (fun _ _ _ => 0)
        simp only [runRand, stepRand, stepWith, hpc, pure_bind, runRand_halted] at heq
        cases (PFunctor.FreeM.pure_inj _ _).mp heq
        exact .halt hpc hpost
      | op o =>
        cases heval : o.eval w s.data with
        | none => exact (hfault (by simp [hpc]) (by simp [stepWith, hpc, heval])).elim
        | some x =>
          refine .op hpc heval (ih fun adv => ?_)
          simpa [runRand, stepRand, stepWith, hpc, heval, advPrepend, shift_one_advPrepend] using
            h (advPrepend 0 adv)
      | grow d t ht =>
        by_cases hfit : Fits w ((s.data.addressSpaces t).frontier + 1)
        · refine .grow hpc hfit fun v t' hpush => ih fun adv => ?_
          obtain ⟨hv, rfl⟩ := AddressSpace.push?_eq_some.mp hpush
          have hmod : v % 2 ^ (s.data.addressSpaces t).width = v := Nat.mod_eq_of_lt hv
          simpa [runRand, stepRand, stepWith, hpc, hfit, hmod, advPrepend,
            shift_one_advPrepend] using h (advPrepend v adv)
        · exact (hfault (by simp [hpc]) (by simp [stepWith, hpc, hfit])).elim
      | jump target =>
        refine .jump hpc (ih fun adv => ?_)
        simpa [runRand, stepRand, stepWith, hpc, advPrepend, shift_one_advPrepend] using
          h (advPrepend 0 adv)
      | branch c target =>
        refine .branch hpc (ih fun adv => ?_)
        simpa [runRand, stepRand, stepWith, hpc, advPrepend, shift_one_advPrepend] using
          h (advPrepend 0 adv)
      | rand dst src =>
        obtain ⟨_, _, heq⟩ := h (fun _ _ _ => 0)
        by_cases hfit : Fits w (s.data.regs src)
        · simp only [runRand, stepRand, hpc, hfit, ↓reduceIte, ← PFunctor.FreeM.bind_eq_bind,
            PFunctor.FreeM.bind_assoc] at heq
          cases heq
        · simp only [runRand, stepRand, hpc, hfit, ↓reduceIte, pure_bind, runRand_faulted] at heq
          cases (PFunctor.FreeM.pure_inj _ _).mp heq

/-- On a `rand`-free program, clocked execution issues zero oracle queries. -/
theorem runRand_isQueryBounded_zero_of_isRandFree {ι : Type} [DecidableEq ι]
    {σ : AddressSpaceSig ι} {w T : ℕ}
    (adv : Adv ι r) {p : Program σ B r} (hr : p.IsRandFree) (cfg : Outcome ι r) :
    (runRand w adv p T cfg).IsQueryBounded 0 := by
  induction T generalizing adv cfg with
  | zero => exact .pure _ 0
  | succ T ih =>
    have hstep : (stepRand w (adv 0) p cfg).IsQueryBounded 0 := by
      cases cfg with
      | halt _ | fault => exact .pure _ 0
      | next s =>
        rw [stepRand_eq_stepWith fun _ _ hpc => hr _ (List.mem_of_getElem? hpc)]
        exact .pure _ 0
    simpa only [runRand, Nat.add_zero] using hstep.bind (ih (adv.shift 1))

/-! ## Capability weakening and basis homomorphism invariance -/

private theorem runRand_mapInstr [DecidableEq ι] {w : ℕ} {p : Program σ₁ B r}
    (f : Instr σ₁ B r → Instr σ₂ B' r)
    (hop : ∀ o x, ∃ o', f (.op o) = .op o' ∧ o'.eval w x = o.eval w x)
    (hgrow : ∀ d t ht, ∃ ht', f (.grow d t ht) = .grow d t ht')
    (hjump : ∀ target, f (.jump target) = .jump target)
    (hbranch : ∀ c target, f (.branch c target) = .branch c target)
    (hhalt : f .halt = .halt)
    (hrand : ∀ dst src, f (.rand dst src) = .rand dst src)
    (adv : Adv ι r) (T : ℕ) (cfg : Outcome ι r) :
    runRand w adv (p.map f) T cfg = runRand w adv p T cfg := by
  induction T generalizing adv cfg with
  | zero => rfl
  | succ T ih =>
    have hstep : stepRand w (adv 0) (p.map f) cfg = stepRand w (adv 0) p cfg := by
      cases cfg with
      | halt _ | fault => rfl
      | next s =>
        cases hpc : p[s.pc]? with
        | none => simp [stepRand, stepWith, hpc]
        | some i =>
          cases i with
          | op o =>
            obtain ⟨o', hf, he⟩ := hop o s.data
            simp [stepRand, stepWith, hpc, hf, he]
          | grow d t ht =>
            obtain ⟨_, hf⟩ := hgrow d t ht
            simp [stepRand, stepWith, hpc, hf]
          | jump target => simp [stepRand, stepWith, hpc, hjump target]
          | branch c target => simp [stepRand, stepWith, hpc, hbranch c target]
          | halt => simp [stepRand, stepWith, hpc, hhalt]
          | rand dst src => simp [stepRand, hpc, hrand dst src]
    simp only [runRand, hstep]
    exact congrArg (stepRand w (adv 0) p cfg >>= ·) (funext (ih _))

/-- Weakening a program's address space capability signature leaves `runRand` unchanged. -/
@[simp] theorem runRand_weaken [DecidableEq ι] (hσ : σ₁ ≤ σ₂) (w : ℕ) (adv : Adv ι r)
    (p : Program σ₁ B r) (T : ℕ) (cfg : Outcome ι r) :
    runRand w adv (p.weaken hσ) T cfg = runRand w adv p T cfg :=
  runRand_mapInstr (Instr.weaken hσ)
    (fun o x => ⟨o.weaken hσ, rfl, Op.eval_weaken hσ w o x⟩)
    (fun _ t ht =>
      let ⟨_, hgrow, _⟩ := hσ t
      ⟨hgrow ht, rfl⟩)
    (fun _ => rfl) (fun _ _ => rfl) rfl (fun _ _ => rfl) adv T cfg

/-- Translating a program along a basis homomorphism leaves `runRand` unchanged. -/
@[simp] theorem runRand_mapOp [DecidableEq ι] (φ : B.Hom B') (w : ℕ) (adv : Adv ι r)
    (p : Program σ B r) (T : ℕ) (cfg : Outcome ι r) :
    runRand w adv (p.mapOp φ) T cfg = runRand w adv p T cfg :=
  runRand_mapInstr (Instr.mapOp φ)
    (fun o x => ⟨o.mapOp φ, rfl, Op.eval_mapOp φ w o x⟩)
    (fun _ _ ht => ⟨ht, rfl⟩)
    (fun _ => rfl) (fun _ _ => rfl) rfl (fun _ _ => rfl) adv T cfg

/-! ## Fault-freedom, expected running time, and solving contracts -/

/-- Starting from `s`, randomized execution of `p` never reaches `.fault` under any adaptive
adversary or step horizon. -/
@[expose] def RandFaultFree [DecidableEq ι] (w : ℕ) (p : Program σ B r) (s : State ι r) : Prop :=
  ∀ (adv : Adv ι r) (t : ℕ), .fault ∉ (evalRand w adv p t s).support

/-- Worst-case adaptive-adversary expected running time of `p` from `s` at CPU width `w`, defined
as the supremum tail sum of `(Outcome.haltedSet ι r)ᶜ` probability mass across all step horizons.
Unlike `Cslib.WordRAM.expectedTime` and `Cslib.WordRAM.Resizable.expectedTimeDemonic` (which sum
only active running mass so faulting contributes `0`), summing `(Outcome.haltedSet ι r)ᶜ` assigns
`⊤` to faulting runs as well as diverging runs, and agrees identically with summing active `.next`
mass on every `RandFaultFree` execution. -/
@[expose] noncomputable def expectedTime [DecidableEq ι] (w : ℕ) (p : Program σ B r)
    (s : State ι r) : ℝ≥0∞ :=
  ⨆ adv : Adv ι r, ∑' t : ℕ,
    (evalRand w adv p t s).toOuterMeasure (Outcome.haltedSet ι r)ᶜ

private theorem runRand_eq_of_halted_at [DecidableEq ι] {w T t : ℕ} {adv : Adv ι r}
    {p : Program σ B r} {s : State ι r}
    (hhalt : ∀ cfg ∈ (evalRand w adv p T s).support, ∃ addressSpaces, cfg = .halt addressSpaces)
    (ht : T ≤ t) :
    runRand w adv p t (.next s) = runRand w adv p T (.next s) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = T + k := ⟨t - T, by omega⟩
  rw [runRand_add]
  refine (OracleComp.bind_congr_on_support fun cfg hmem => ?_).trans (bind_pure _)
  obtain ⟨addressSpaces, rfl⟩ := hhalt cfg (by simpa [evalRand, ProbComp.support_eval] using hmem)
  exact runRand_halted w (adv.shift T) p k addressSpaces

private theorem absorbing_mass_mono [DecidableEq ι] {w t₁ t₂ : ℕ} {adv : Adv ι r}
    {p : Program σ B r} {s : State ι r} {c : Outcome ι r}
    (habs : ∀ a k, runRand w a p k c = pure c) (hle : t₁ ≤ t₂) :
    evalRand w adv p t₁ s c ≤ evalRand w adv p t₂ s c := by
  obtain ⟨k, rfl⟩ : ∃ k, t₂ = t₁ + k := ⟨t₂ - t₁, by omega⟩
  simp only [evalRand, runRand_add, ProbComp.eval_bind, PMF.bind_apply]
  have hself : (runRand w adv p t₁ (.next s)).eval c *
      (runRand w (adv.shift t₁) p k c).eval c = (runRand w adv p t₁ (.next s)).eval c := by
    simp [habs]
  exact hself ▸ le_tsum (f := fun cfg =>
    (runRand w adv p t₁ (.next s)).eval cfg *
      (runRand w (adv.shift t₁) p k cfg).eval c) c

private theorem fault_le_nonHalted [DecidableEq ι] {w t : ℕ} {adv : Adv ι r}
    {p : Program σ B r} {s : State ι r} :
    evalRand w adv p t s .fault ≤
      (evalRand w adv p t s).toOuterMeasure (Outcome.haltedSet ι r)ᶜ := by
  rw [PMF.toOuterMeasure_apply]
  have hmem : (Outcome.fault : Outcome ι r) ∈ (Outcome.haltedSet ι r)ᶜ := fun ⟨_, h⟩ => by cases h
  exact (Set.indicator_of_mem hmem _).symm.trans_le
    (le_tsum (f := (Outcome.haltedSet ι r)ᶜ.indicator (evalRand w adv p t s)) Outcome.fault)

/-- If every supported outcome has halted by step `T` under every adaptive adversary, then
`expectedTime` is at most `T`. -/
theorem expectedTime_le_of_halted [DecidableEq ι] {w T : ℕ} {p : Program σ B r} {s : State ι r}
    (hhalt : ∀ (adv : Adv ι r) (cfg : Outcome ι r),
      cfg ∈ (evalRand w adv p T s).support → ∃ addressSpaces, cfg = .halt addressSpaces) :
    expectedTime w p s ≤ T := by
  refine iSup_le fun adv => ?_
  rw [tsum_eq_sum (s := Finset.range T)]
  · exact (Finset.sum_le_sum fun _ _ =>
      Cslib.Probability.PMF.toOuterMeasure_le_one _ _).trans_eq (by simp)
  · intro t ht
    have heq := runRand_eq_of_halted_at (hhalt adv) (Nat.le_of_not_lt (Finset.mem_range.not.mp ht))
    rw [evalRand, heq, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro cfg hmem hnh
    exact hnh (hhalt adv cfg hmem)

/-- Reaching `.fault` with positive probability under some adversary forces `expectedTime = ⊤`. -/
theorem expectedTime_eq_top_of_fault [DecidableEq ι] {w t₀ : ℕ} {adv : Adv ι r}
    {p : Program σ B r} {s : State ι r}
    (hf : .fault ∈ (evalRand w adv p t₀ s).support) :
    expectedTime w p s = ⊤ := by
  have hq : evalRand w adv p t₀ s .fault ≠ 0 := (PMF.mem_support_iff _ _).mp hf
  refine top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hq).ge.trans ?_)
  refine le_trans ?_ (le_iSup (fun a : Adv ι r => ∑' t : ℕ,
    (evalRand w a p t s).toOuterMeasure (Outcome.haltedSet ι r)ᶜ) adv)
  refine (tsum_le_tsum fun k => ?_).trans
    (tsum_comp_le_tsum_of_injective (add_left_injective t₀) _)
  exact (absorbing_mass_mono (runRand_faulted w · p) (Nat.le_add_left t₀ k)).trans
    fault_le_nonHalted

/-- Finite worst-case expected running time implies the execution is fault-free under every
adaptive adversary and step horizon. -/
theorem RandFaultFree.of_expectedTime_ne_top [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {s : State ι r} (hfin : expectedTime w p s ≠ ⊤) :
    RandFaultFree w p s :=
  fun _ _ hf => hfin (expectedTime_eq_top_of_fault hf)

/-- On a fault-free execution, `expectedTime` equals the worst-case tail sum of active `.next`
probability mass. -/
theorem RandFaultFree.expectedTime_eq_tsum_next [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {s : State ι r} (hff : RandFaultFree w p s) :
    expectedTime w p s =
      ⨆ adv : Adv ι r, ∑' t : ℕ,
        (evalRand w adv p t s).toOuterMeasure {cfg | ∃ u, cfg = .next u} := by
  refine iSup_congr fun adv => tsum_congr fun t => ?_
  simp only [PMF.toOuterMeasure_apply]
  refine tsum_congr fun cfg => ?_
  cases cfg with
  | next _ | halt _ => simp [Outcome.haltedSet]
  | fault =>
    have h0 : evalRand w adv p t s .fault = 0 :=
      not_ne_iff.mp ((PMF.mem_support_iff _ _).not.mp (hff adv t))
    simp [Outcome.haltedSet, h0]

/-- Translating a fault-free program along a basis simulation leaves clocked randomized execution
unchanged starting from `.next s`. -/
theorem RandFaultFree.runRand_mapSimulates [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {s : State ι r} (hff : RandFaultFree w p s) (φ : B.Simulates B')
    (adv : Adv ι r) (T : ℕ) :
    runRand w adv (p.mapSimulates φ) T (.next s) = runRand w adv p T (.next s) := by
  induction T generalizing adv s with
  | zero => rfl
  | succ T ih =>
    have hstep : stepRand w (adv 0) (p.mapSimulates φ) (.next s) =
        stepRand w (adv 0) p (.next s) := by
      cases hpc : p[s.pc]? with
      | none => simp [stepRand, stepWith, Program.mapSimulates, hpc]
      | some i =>
        cases i with
        | op o =>
          cases heval : o.eval w s.data with
          | none =>
            exfalso
            apply hff adv 1
            simp [evalRand, runRand, stepRand, stepWith, hpc, heval]
          | some x =>
            have heval' := Op.eval_mapSimulates_of_some φ heval
            simp [stepRand, stepWith, Program.mapSimulates, Instr.mapSimulates, hpc, heval, heval']
        | grow | jump | branch | halt | rand =>
          simp [stepRand, stepWith, Program.mapSimulates, Instr.mapSimulates, hpc]
    rw [runRand, runRand, hstep]
    refine OracleComp.bind_congr_on_support fun cfg hmem => ?_
    cases cfg with
    | halt _ => simp only [runRand_halted]
    | fault => simp only [runRand_faulted]
    | next s' =>
      refine ih (fun adv' t hf => ?_) (adv.shift 1)
      let advCombined : Adv ι r := fun
        | 0, u, i => adv 0 u i
        | k + 1, u, i => adv' k u i
      have hshift : advCombined.shift 1 = adv' := rfl
      have hf' : .fault ∈ (runRand w adv' p t (.next s')).support := by
        simpa [evalRand, ProbComp.support_eval] using hf
      apply hff advCombined (t + 1)
      rw [evalRand, ProbComp.support_eval, runRand]
      exact OracleComp.mem_supportWith_bind_iff.mpr ⟨.next s', hmem, hshift ▸ hf'⟩

/-- Translating a fault-free program along a basis simulation leaves `evalRand` unchanged. -/
theorem RandFaultFree.evalRand_mapSimulates [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {s : State ι r} (hff : RandFaultFree w p s) (φ : B.Simulates B')
    (adv : Adv ι r) (T : ℕ) :
    evalRand w adv (p.mapSimulates φ) T s = evalRand w adv p T s :=
  congrArg ProbComp.eval (hff.runRand_mapSimulates φ adv T)

/-- Translating a fault-free program along a basis simulation preserves `RandFaultFree`. -/
theorem RandFaultFree.mapSimulates [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {s : State ι r} (hff : RandFaultFree w p s) (φ : B.Simulates B') :
    RandFaultFree w (p.mapSimulates φ) s :=
  fun adv t hf => hff adv t (hff.evalRand_mapSimulates φ adv t ▸ hf)

/-- Translating a fault-free program along a basis simulation preserves `expectedTime`. -/
theorem RandFaultFree.expectedTime_mapSimulates [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {s : State ι r} (hff : RandFaultFree w p s) (φ : B.Simulates B') :
    expectedTime w (p.mapSimulates φ) s = expectedTime w p s := by
  simp only [expectedTime, hff.evalRand_mapSimulates φ]

/-- Finite worst-case expected running time implies almost-sure halting under every adaptive
adversary. -/
theorem almostSurelyHalts_of_expectedTime_ne_top [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {s : State ι r} (hfin : expectedTime w p s ≠ ⊤) (adv : Adv ι r) :
    (⨆ t : ℕ, (evalRand w adv p t s).toOuterMeasure (Outcome.haltedSet ι r)) = 1 := by
  refine le_antisymm (iSup_le fun _ => Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
    (tsub_eq_zero_iff_le.mp <| by_contra fun hne => hfin <| top_unique ?_)
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hne]
  refine (tsum_le_tsum fun t => tsub_le_iff_right.mpr ?_).trans
    (le_iSup (fun a : Adv ι r => ∑' t : ℕ,
      (evalRand w a p t s).toOuterMeasure (Outcome.haltedSet ι r)ᶜ) adv)
  have hpart := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal
    (evalRand w adv p t s) (Outcome.haltedSet ι r)
  rw [add_comm] at hpart
  exact hpart.ge.trans (add_le_add le_rfl (le_iSup (fun k =>
    (evalRand w adv p k s).toOuterMeasure (Outcome.haltedSet ι r)) t))

/-- Program `p` solves `spec` at CPU width `w` within expected time `time` when, from every bounded
address space store `s` meeting `spec.pre s`, execution has worst-case expected time at most
`time s`, halts almost surely under every adaptive adversary, and emits only halting address space
stores satisfying `spec.post s`. Fault freedom follows via `Program.SolvesRandAt.faultFree`. -/
@[expose] def Program.SolvesRandAt [DecidableEq ι] (w : ℕ) (p : Program σ B r)
    (spec : ProblemSpec σ) (time : AddressSpaceStore ι → ℝ≥0∞) : Prop :=
  ∀ s, s.Bounded → spec.pre s →
    expectedTime w p (.init s) ≤ time s ∧
    (∀ adv : Adv ι r,
      (⨆ t : ℕ, (evalRand w adv p t (.init s)).toOuterMeasure (Outcome.haltedSet ι r)) = 1) ∧
    ∀ (adv : Adv ι r) (t : ℕ) (fin : AddressSpaceStore ι),
      .halt fin ∈ (evalRand w adv p t (.init s)).support → spec.post s fin

/-- Almost-sure halting implies every execution of a `Program.SolvesRandAt` witness is fault-free,
even on inputs where `time s = ⊤`. -/
theorem Program.SolvesRandAt.faultFree [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {spec : ProblemSpec σ} {time : AddressSpaceStore ι → ℝ≥0∞}
    (h : p.SolvesRandAt w spec time) {s : AddressSpaceStore ι} (hb : s.Bounded)
    (hpre : spec.pre s) :
    RandFaultFree w p (.init s) := by
  obtain ⟨-, has, -⟩ := h s hb hpre
  intro adv t₀ hf
  let q := evalRand w adv p t₀ (.init s) .fault
  have hsum : (⨆ t : ℕ, (evalRand w adv p t (.init s)).toOuterMeasure (Outcome.haltedSet ι r)) +
      q ≤ 1 := by
    rw [ENNReal.iSup_add]
    refine iSup_le fun t => ?_
    let m := max t t₀
    have hh : (evalRand w adv p t (.init s)).toOuterMeasure (Outcome.haltedSet ι r) ≤
        (evalRand w adv p m (.init s)).toOuterMeasure (Outcome.haltedSet ι r) := by
      simp only [PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun cfg => ?_
      by_cases hcfg : cfg ∈ Outcome.haltedSet ι r
      · obtain ⟨addressSpaces, rfl⟩ := hcfg
        have hm : Outcome.halt addressSpaces ∈ Outcome.haltedSet ι r := ⟨addressSpaces, rfl⟩
        simpa only [Set.indicator_of_mem hm] using
          absorbing_mass_mono (s := .init s) (fun a k => runRand_halted w a p k addressSpaces)
            (le_max_left t t₀)
      · simp [hcfg]
    have hfm : q ≤ (evalRand w adv p m (.init s)).toOuterMeasure (Outcome.haltedSet ι r)ᶜ :=
      (absorbing_mass_mono (runRand_faulted w · p) (le_max_right t t₀)).trans fault_le_nonHalted
    exact (add_le_add hh hfm).trans_eq
      (Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal _ _)
  rw [has adv] at hsum
  have hq0 : q ≤ 0 := (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (by simpa using hsum)
  exact (PMF.mem_support_iff _ _).mp hf (nonpos_iff_eq_zero.mp hq0)

/-- `CPUModel` `M` solves `spec` in randomized expected time `time` if some program over its basis
and register count satisfies `Program.SolvesRandAt` at `M.wordWidth`. -/
@[expose] def CPUModel.SolvesRand [DecidableEq ι] (M : CPUModel)
    (spec : ProblemSpec σ) (time : AddressSpaceStore ι → ℝ≥0∞) : Prop :=
  ∃ p : Program σ M.basis M.regs, p.SolvesRandAt M.wordWidth spec time

/-- Every bounded address space store meeting `spec.pre` admits at least one CPU width under
`allowed`, and a single program over basis `B` and `r` registers solves `spec` in randomized
expected time `time w s` on all admitted `(w, s)` pairs. -/
@[expose] def UniformSolvesRand [DecidableEq ι] (B : Basis) (r : ℕ)
    (allowed : ℕ → AddressSpaceStore ι → Prop) (spec : ProblemSpec σ)
    (time : ℕ → AddressSpaceStore ι → ℝ≥0∞) : Prop :=
  (∀ s, s.Bounded → spec.pre s → ∃ w, allowed w s) ∧
    ∃ p : Program σ B r,
      ∀ w, p.SolvesRandAt w ⟨fun s => allowed w s ∧ spec.pre s, spec.post⟩ (time w)

/-- Certify `Program.SolvesRandAt` when every execution halts cleanly within `bound s` steps with an
address space store satisfying `spec.post s`. -/
theorem Program.SolvesRandAt.of_haltedWithin [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {spec : ProblemSpec σ} {bound : AddressSpaceStore ι → ℕ}
    (h : ∀ s, s.Bounded → spec.pre s → ∀ (adv : Adv ι r) (cfg : Outcome ι r),
      cfg ∈ (evalRand w adv p (bound s) (.init s)).support →
      ∃ fin, cfg = .halt fin ∧ spec.post s fin) :
    p.SolvesRandAt w spec (fun s => (bound s : ℝ≥0∞)) := by
  intro s hb hpre
  have hhalt : ∀ adv cfg, cfg ∈ (evalRand w adv p (bound s) (.init s)).support →
      ∃ fin, cfg = .halt fin := fun adv cfg hc =>
    let ⟨fin, hfin, _⟩ := h s hb hpre adv cfg hc
    ⟨fin, hfin⟩
  have htime : expectedTime w p (.init s) ≤ bound s := expectedTime_le_of_halted hhalt
  have hne : expectedTime w p (.init s) ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) htime
  refine ⟨htime, almostSurelyHalts_of_expectedTime_ne_top hne, fun adv t fin hfin => ?_⟩
  have hat : .halt fin ∈ (evalRand w adv p (bound s) (.init s)).support := by
    rcases le_total t (bound s) with hle | hle
    · obtain ⟨k, hk⟩ : ∃ k, bound s = t + k := ⟨bound s - t, by omega⟩
      rw [evalRand, ProbComp.support_eval, hk, runRand_add]
      exact OracleComp.mem_supportWith_bind_iff.mpr
        ⟨.halt fin, by simpa [evalRand, ProbComp.support_eval] using hfin, by simp⟩
    · rwa [evalRand, runRand_eq_of_halted_at (hhalt adv) hle] at hfin
  obtain ⟨fin', hfin', hpost⟩ := h s hb hpre adv _ hat
  cases hfin'
  exact hpost

/-- Lift a deterministic `Program.SolvesAt` witness directly into `Program.SolvesRandAt` without
altering the specification or numerical time bound. -/
theorem Program.SolvesAt.toSolvesRandAt [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {spec : ProblemSpec σ} {time : AddressSpaceStore ι → ℕ}
    (h : p.SolvesAt w spec time) :
    p.SolvesRandAt w spec (fun s => (time s : ℝ≥0∞)) :=
  Program.SolvesRandAt.of_haltedWithin fun s hb hpre adv cfg hcfg => by
    obtain ⟨fin, hpost, hrun⟩ := runRand_eq_pure_halted_iff.mpr (h s hb hpre) adv
    rw [evalRand, hrun, ProbComp.eval_pure] at hcfg
    exact ⟨fin, (PMF.mem_support_pure_iff _ _).mp hcfg, hpost⟩

/-- Transport `Program.SolvesRandAt` along a basis simulation with the same spec and time bound.
-/
theorem Program.SolvesRandAt.mapSimulates [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {spec : ProblemSpec σ} {time : AddressSpaceStore ι → ℝ≥0∞}
    (h : p.SolvesRandAt w spec time) (φ : B.Simulates B') :
    (p.mapSimulates φ).SolvesRandAt w spec time := by
  intro s hb hpre
  have hff := h.faultFree hb hpre
  simpa only [hff.expectedTime_mapSimulates φ, hff.evalRand_mapSimulates φ] using h s hb hpre

/-- Transport `CPUModel.SolvesRand` along a basis simulation with the same spec and time bound.
-/
theorem CPUModel.SolvesRand.mapSimulates [DecidableEq ι] {M : CPUModel}
    {spec : ProblemSpec σ} {time : AddressSpaceStore ι → ℝ≥0∞}
    (h : M.SolvesRand spec time) (φ : M.basis.Simulates B') :
    (⟨B', M.wordWidth, M.regs⟩ : CPUModel).SolvesRand spec time :=
  match h with
  | ⟨p, hp⟩ => ⟨p.mapSimulates φ, hp.mapSimulates φ⟩

/-- Transport `UniformSolvesRand` along a basis simulation with the same spec and time bound. -/
theorem UniformSolvesRand.mapSimulates [DecidableEq ι] {allowed : ℕ → AddressSpaceStore ι → Prop}
    {spec : ProblemSpec σ} {time : ℕ → AddressSpaceStore ι → ℝ≥0∞}
    (h : UniformSolvesRand B r allowed spec time) (φ : B.Simulates B') :
    UniformSolvesRand B' r allowed spec time :=
  match h with
  | ⟨hadm, p, hp⟩ => ⟨hadm, p.mapSimulates φ, fun w => (hp w).mapSimulates φ⟩

/-- Transport `Program.SolvesRandAt` along a basis homomorphism with the same spec and time
bound. -/
theorem Program.SolvesRandAt.mapOp [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {spec : ProblemSpec σ} {time : AddressSpaceStore ι → ℝ≥0∞}
    (h : p.SolvesRandAt w spec time) (φ : B.Hom B') :
    (p.mapOp φ).SolvesRandAt w spec time :=
  h.mapSimulates (.ofHom φ)

/-- Transport `CPUModel.SolvesRand` along a basis homomorphism with the same spec and time
bound. -/
theorem CPUModel.SolvesRand.mapOp [DecidableEq ι] {M : CPUModel}
    {spec : ProblemSpec σ} {time : AddressSpaceStore ι → ℝ≥0∞}
    (h : M.SolvesRand spec time) (φ : M.basis.Hom B') :
    (⟨B', M.wordWidth, M.regs⟩ : CPUModel).SolvesRand spec time :=
  h.mapSimulates (.ofHom φ)

/-- Transport `UniformSolvesRand` along a basis homomorphism with the same spec and time bound. -/
theorem UniformSolvesRand.mapOp [DecidableEq ι] {allowed : ℕ → AddressSpaceStore ι → Prop}
    {spec : ProblemSpec σ} {time : ℕ → AddressSpaceStore ι → ℝ≥0∞}
    (h : UniformSolvesRand B r allowed spec time) (φ : B.Hom B') :
    UniformSolvesRand B' r allowed spec time :=
  h.mapSimulates (.ofHom φ)

/-- Transport `Program.SolvesRandAt` along address-space-capability weakening without altering `pre`
or `post`. -/
theorem Program.SolvesRandAt.weaken [DecidableEq ι] {w : ℕ} {p : Program σ₁ B r}
    {spec : ProblemSpec σ₁} {time : AddressSpaceStore ι → ℝ≥0∞}
    (h : p.SolvesRandAt w spec time) (hσ : σ₁ ≤ σ₂) :
    (p.weaken hσ).SolvesRandAt w ⟨spec.pre, spec.post⟩ time := by
  simpa only [Program.SolvesRandAt, expectedTime, evalRand, runRand_weaken] using h

/-- Transport `CPUModel.SolvesRand` along address-space-capability weakening without altering `pre`
or `post`. -/
theorem CPUModel.SolvesRand.weaken [DecidableEq ι] {M : CPUModel}
    {spec : ProblemSpec σ₁} {time : AddressSpaceStore ι → ℝ≥0∞}
    (h : M.SolvesRand spec time) (hσ : σ₁ ≤ σ₂) :
    M.SolvesRand (⟨spec.pre, spec.post⟩ : ProblemSpec σ₂) time :=
  match h with
  | ⟨p, hp⟩ => ⟨p.weaken hσ, hp.weaken hσ⟩

/-- Transport `UniformSolvesRand` along address-space-capability weakening without altering `pre` or
`post`. -/
theorem UniformSolvesRand.weaken [DecidableEq ι] {allowed : ℕ → AddressSpaceStore ι → Prop}
    {spec : ProblemSpec σ₁} {time : ℕ → AddressSpaceStore ι → ℝ≥0∞}
    (h : UniformSolvesRand B r allowed spec time) (hσ : σ₁ ≤ σ₂) :
    UniformSolvesRand B r allowed (⟨spec.pre, spec.post⟩ : ProblemSpec σ₂) time :=
  match h with
  | ⟨hadm, p, hp⟩ => ⟨hadm, p.weaken hσ, fun w => (hp w).weaken hσ⟩

end Cslib.WordRAM.AddressSpace

end
