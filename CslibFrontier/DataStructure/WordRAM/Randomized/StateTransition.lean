/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.StateTransition.SeedCoupled
public import CslibFrontier.DataStructure.WordRAM.StateTransition
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases

/-!
# Composable Randomized Word-RAM State-Transition Implementations

This file extends the relational `Cslib.DataStructure.WordRAM.StateTransitionImpl` interface to
**randomized data structures and Las Vegas subroutines** on the Word-RAM — covering both structures
initialized from a random seed (such as universal hash tables, 2-choice hash tables, and cuckoo
hash tables) and structures whose operations make random choices via `Instr.rand` (such as treaps,
skip lists, reservoir samplers, or randomized rehashing); see [MitzenmacherUpfal2017], Sections 2.1,
2.3, and 2.4.

## Core design

A `Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl P D w base params s₀` couples machine
execution with a latent seed type `Seed : Type`, the relational abstract state `D.State`, and a
reference distribution `seedLaw : PMF Seed` up to a bounded density factor `seedSlack : ℝ≥0∞`:

1. **Seed-coupled representation (`rep θ s x`) and potential (`potential θ x`):**
   - Data structures without a persistent random seed set `Seed := Unit`, `seedLaw := PMF.pure ()`,
     and `seedSlack := 1` (in particular,
     `Cslib.DataStructure.WordRAM.StateTransitionImpl.toRandomized` embeds every relational
     `Cslib.DataStructure.WordRAM.StateTransitionImpl` directly).
   - Hash tables that resample their hash family on rare table-full events maintain a joint
     distribution whose marginal on `Seed` satisfies `(ν.map Prod.fst) θ ≤ seedSlack * seedLaw θ`.

2. **Distributional execution (`ExecCodeDist`):**
   - `setup_exec` and `step_exec` use `ExecCodeDist` from
     `CslibFrontier.Computability.WordRAM.Randomized.Expected`, which supports both bounded
     randomized code (`ExecRand`) and unbounded almost-surely terminating Las Vegas `while` loops
     (`ExecCodeDist.loop_geometric`).

3. **Addition-only `ℝ≥0∞` amortized-in-expectation bound:**
   - Every operation `o : D.Op` from a coupled state distribution
     `ν : PMF (CoupledState Seed D.State r_ds)` whose support states satisfy `D.valid t.state o`
     (and are concentrated on a single abstract state when `C.singleState` holds) produces a
     transition kernel
     `μ_step : CoupledState Seed D.State r_ds → PMF (CoupledState Seed D.State r_ds)` and expected
     step count `T_step : CoupledState Seed D.State r_ds → ℝ≥0∞` angelically realizing
     `D.step t.state o q.state a` on every branch, preserving single-state support (when
     `C.singleState` holds) and the seed-marginal bound, and satisfying
     (for `Φ(t) := potential t.seed t.data`)
     `∑' t, ν t * (T_step t + ∑' q, μ_step t q * Φ(q)) ≤ ∑' t, ν t * (charge t.state o + Φ(t))`.
   - General relational certificates (`singleState := False`, the default, including
     `Cslib.DataStructure.WordRAM.StateTransitionImpl.toRandomized`) apply to arbitrary
     branch-dependent state distributions `ν : PMF (CoupledState Seed D.State r_ds)`, whether `D`
     is deterministic or nondeterministic.
   - For functional specifications (`[D.HasStepFn f]`), `StateTransitionImpl.ofFn`
     (`singleState := True`), `step_exec_ofFn`, `frame_caller_dist_ofFn`, `code_rename_ofFn`,
     `call_rename_ofFn`, `ExecStepsOfFn`, `steps_expected_amortized_ofFn`, and
     `seq_expected_amortized_ofFn` specialize the interface to a single deterministic abstract state
     `s : D.State` and distribution `ν : PMF (Seed × Data r_ds)` (preventing adaptive correlation
     between `s` and the latent seed `θ` in oblivious-adversary structures).

The sequence theorems charge initialization and subroutine bodies for a fixed operation list.
`prepare` delivers each operation's arguments by a semantic register replacement; its encoding
and delivery, caller dispatch and a whole-client driver are not charged. Callers requiring native
argument preparation can use `call_rename` / `call_rename_ofFn`, whose `B_prep` explicitly charges
the preparation code. Compiling a standalone body adds the final halt separately via
`ExecCodeDist.program_halts`.

Observations use the supplied representation-relative decoder; its mathematical computation is
uncharged. These inline laws do not supply a native typed-output program. Native typed output
requires canonical result words, with any conversion justified by a paid
`Cslib.WordRAM.NativeResultRecoding` certificate.

## Main definitions

* `Cslib.DataStructure.WordRAM.Randomized.CoupledState`, `CoupledState.repr`: coupled latent seed,
  abstract specification state, and concrete Word-RAM state for relational randomized subroutine
  analysis, plus its generic `SeedCoupled` coordinate view.
* `Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl`: reusable randomized Word-RAM
  subroutine certificate for a relational specification `D : StateTransitionSpec`.
* `Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl.ofFn`: constructor for functional
  specifications `[D.HasStepFn f]`.
* `Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl.ExecSteps`, `ExecStepsOfFn`:
  multi-operation distributional execution traces across `ops : List D.Op`.
* `Cslib.DataStructure.WordRAM.StateTransitionImpl.toRandomized`: canonical embedding of any
  relational `Cslib.DataStructure.WordRAM.StateTransitionImpl` into
  `Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl`.
* `Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl.mapSimulates`, `toStandard`: basis
  transport from `Basis.exact` to `Basis.standard`.

## Main results

* `Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl.initFresh_exec`, `initFresh_rename`:
  expected-time initialization on fresh zeroed memory.
* `Cslib.WordRAM.SubroutineCode.zeroFillCode_exec`,
  `Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl.initClear_exec`, `initClear_rename`:
  expected-time initialization on arbitrary dirty memory.
* `Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl.code_rename`, `call_rename`,
  `code_rename_ofFn`, `call_rename_ofFn`: inline subroutine invocation on caller state space
  `Data r_caller` via register injection `f : Fin r_ds → Fin r_caller`.
* `Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl.frame_caller`, `frame_caller_dist`,
  `frame_caller_dist_ofFn`: preservation of `rep`, `potential`, and the coupled caller distribution
  across arbitrary deterministic or randomized caller steps that do not modify persistent DS
  registers (`P.input i = false`) or `[base, base + space)`.
* `Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl.steps_expected_amortized`,
  `seq_expected_amortized`, `steps_expected_amortized_ofFn`, `seq_expected_amortized_ofFn`:
  telescope theorems bounding initialization and expected body time across any admissible operation
  sequence `ops : List D.Op`.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 17][CLRS2009]
* [M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomization and Probabilistic
  Techniques in Algorithms and Data Analysis*][MitzenmacherUpfal2017], Sections 2.1, 2.3, and 2.4.
-/

@[expose] public section

namespace Cslib.DataStructure.WordRAM.Randomized

open Cslib.WordRAM
open scoped ENNReal

universe u v z

/-- Coupled latent seed, abstract specification state, and concrete Word-RAM state for
relational randomized subroutine analysis. -/
structure CoupledState (Seed : Type) (State : Type u) (r : ℕ) : Type u where
  /-- Latent random seed. -/
  seed : Seed
  /-- Abstract specification state. -/
  state : State
  /-- Concrete Word-RAM register and memory state. -/
  data : Data r

/-- Coordinate view of `CoupledState` for the generic `SeedCoupled` layer. -/
abbrev CoupledState.repr (Seed : Type) (State : Type u) (r : ℕ) :
    SeedCoupled.CoupledRepr (CoupledState Seed State r) Seed State (Data r) where
  seed := CoupledState.seed
  state := CoupledState.state
  machine := CoupledState.data
  build := CoupledState.mk

/-- Inline subroutine specification/resource certificate for a randomized
Word-RAM data structure `P` realizing a relational specification `D` at word width `w`, base
address `base`, runtime parameters `params`, and initial abstract state `s₀`. -/
structure StateTransitionImpl {B : Basis} {r_ds k_init : ℕ}
    (P : SubroutineCode B r_ds k_init) (D : StateTransitionSpec.{u, v, z})
    (w base : ℕ) (params : Fin k_init → ℕ) (s₀ : D.State) : Type (max u v z 1) where
  /-- Latent random seed type (use `Unit` when no persistent seed is needed). -/
  Seed : Type
  /-- Reference distribution over latent seeds. -/
  seedLaw : PMF Seed
  /-- Marginal density slack factor (`1` when the seed distribution is exact). -/
  seedSlack : ℝ≥0∞ := 1
  /-- The marginal density slack factor is finite. -/
  seedSlack_ne_top : seedSlack ≠ ⊤ := by simp
  /-- Contiguous memory footprint length `[base, base + space)`. -/
  space : ℕ
  /-- Worst-case instruction bound for `P.allocSpan`. -/
  spanTime : ℕ
  /-- Expected instruction bound for `P.initSetup`. -/
  setupTime : ℝ≥0∞
  /-- Upper bound on initial concrete potential after initialization. -/
  initPotential : ℕ
  /-- Amortized instruction charge per operation. -/
  charge : D.State → D.Op → ℕ
  /-- Seed-indexed representation invariant linking `Seed`, `D.State`, and `Data r_ds`. -/
  rep : Seed → D.State → Data r_ds → Prop
  /-- Seed-indexed nonnegative integer potential. -/
  potential : Seed → Data r_ds → ℕ
  /-- Standalone register encoding for argument delivery. -/
  encode : D.Op → Fin r_ds → ℕ
  /-- Partial argument-matching predicate for inline callers (refined by `encode`). -/
  argMatch : D.Op → (Fin r_ds → ℕ) → Prop
  /-- Output decoder reading typed operation observations from final registers. -/
  decode : (o : D.Op) → (Fin r_ds → ℕ) → Option (D.Result o)
  /-- Represented configurations are word-bounded. -/
  bounded : ∀ {θ s x}, rep θ s x → x.Bounded w
  /-- Standalone encoded arguments fit in `w`-bit words on admissible calls. -/
  arguments_fit : ∀ {s} (o), D.valid s o → ∀ i, P.input i = true → Fits w (encode o i)
  /-- Full standalone argument delivery satisfies `argMatch`. -/
  encode_matches : ∀ (o : D.Op) (regs : Fin r_ds → ℕ),
    argMatch o (fun i => if P.input i then encode o i else regs i)
  /-- `rep` depends only on persistent registers (`P.input i = false`) and `[base, base + space)`.
  -/
  rep_supported : ∀ {θ s x x'},
    (∀ i, P.input i = false → x'.regs i = x.regs i) →
    (∀ a ∈ (Block.mk base space).footprint, x'.mem a = x.mem a) →
    x'.Bounded w → rep θ s x → rep θ s x'
  /-- `potential` depends only on persistent registers and `[base, base + space)` under `rep`. -/
  potential_supported : ∀ {θ s x x'},
    (∀ i, P.input i = false → x'.regs i = x.regs i) →
    (∀ a ∈ (Block.mk base space).footprint, x'.mem a = x.mem a) →
    rep θ s x → potential θ x' = potential θ x
  /-- Distinctness of registers used by `zeroFillCode` relative to `baseReg` and `frontierReg`. -/
  clear_nodup : [P.curReg, P.zeroReg, P.oneReg, P.baseReg, P.frontierReg].Nodup
  /-- Initialization parameter registers are not overwritten by `zeroFillCode`. -/
  params_not_clear : ∀ j, P.initParams j ∉ [P.curReg, P.zeroReg, P.oneReg]
  /-- `P.incCur` increments `P.curReg` by `1` when `P.oneReg = 1` and the sum fits in `w` bits. -/
  incCur_eval : ∀ {x : Data r_ds}, x.regs P.oneReg = 1 → Fits w (x.regs P.curReg + 1) →
    P.incCur.eval w x = some (x.set P.curReg (x.regs P.curReg + 1))
  /-- Execution of `P.allocSpan`: records `baseReg = base` and advances `frontierReg`. -/
  span_exec : ∀ {x : Data r_ds},
    x.Bounded w → x.regs P.frontierReg = base → (∀ j, x.regs (P.initParams j) = params j) →
    ∃ x₁, ExecWithin w P.allocSpan x x₁ spanTime ∧ x₁.mem = x.mem ∧
      x₁.regs P.baseReg = base ∧ x₁.regs P.frontierReg = base + space ∧
      (∀ j, x₁.regs (P.initParams j) = params j)
  /-- Execution of `P.initSetup` once `[base, base + space)` holds zeros, producing a coupled
  distribution `ν₀ : PMF (Seed × Data r_ds)` whose seed marginal is bounded by
  `seedSlack * seedLaw`. -/
  setup_exec : ∀ {x₁ : Data r_ds},
    x₁.Bounded w → x₁.regs P.baseReg = base → x₁.regs P.frontierReg = base + space →
    (∀ j, x₁.regs (P.initParams j) = params j) →
    (∀ a ∈ (Block.mk base space).footprint, x₁.mem a = 0) →
    ∃ ν₀ : PMF (Seed × Data r_ds),
      ExecCodeDist w P.initSetup x₁ (ν₀.map Prod.snd) setupTime ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ seedSlack * seedLaw θ) ∧
      ∀ p ∈ ν₀.support,
        p.2.regs P.frontierReg = base + space ∧
        rep p.1 s₀ p.2 ∧
        potential p.1 p.2 ≤ initPotential ∧
        Modifies (Block.mk base space).footprint x₁.mem p.2.mem
  /-- Whether `step_exec` requires the pre-state distribution `ν` to be concentrated on a single
  abstract state `s : D.State` (`False` by default for general relational certificates, allowing
  branch-dependent state distributions even when `D` is deterministic; `True` for single-state
  functional certificates constructed via `StateTransitionImpl.ofFn`, where the oblivious adversary
  fixes a single abstract state `s` independent of the latent seed `θ` and every branch transitions
  to `(D.stepFn s o).1`). -/
  singleState : Prop := False
  /-- Coupled one-step execution of `P.code` for any operation `o` from a coupled distribution
  `ν : PMF (CoupledState Seed D.State r_ds)` (supported on a single abstract state when
  `singleState` holds) with seed marginal bounded by `seedSlack * seedLaw`: produces a transition
  kernel `μ_step` and expected step count `T_step` preserving single-state support (when
  `singleState` holds) and the seed-marginal bound, angelically realizing
  `D.step t.state o q.state a`, modifying only `[base, base + space)`, and satisfying the
  addition-only `ℝ≥0∞` amortized-in-expectation inequality. -/
  step_exec : ∀ (o : D.Op) (ν : PMF (CoupledState Seed D.State r_ds)),
    (singleState → ∃ s, ∀ t ∈ ν.support, t.state = s) →
    (∀ θ, (ν.map CoupledState.seed) θ ≤ seedSlack * seedLaw θ) →
    (∀ t ∈ ν.support, D.valid t.state o ∧ rep t.seed t.state t.data ∧ argMatch o t.data.regs) →
    ∃ (μ_step : CoupledState Seed D.State r_ds → PMF (CoupledState Seed D.State r_ds))
      (T_step : CoupledState Seed D.State r_ds → ℝ≥0∞),
      (∀ t ∈ ν.support,
        ExecCodeDist w P.code t.data ((μ_step t).map CoupledState.data) (T_step t) ∧
        ∀ q ∈ (μ_step t).support,
          ∃ a : D.Result o,
            D.step t.state o q.state a ∧
            decode o q.data.regs = some a ∧
            rep q.seed q.state q.data ∧
            Modifies (Block.mk base space).footprint t.data.mem q.data.mem) ∧
      (∀ θ', ((ν.bind μ_step).map CoupledState.seed) θ' ≤ seedSlack * seedLaw θ') ∧
      (singleState → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
      (∑' t, ν t * (T_step t + ∑' q, μ_step t q * (potential q.seed q.data : ℝ≥0∞))) ≤
        ∑' t, ν t * ((charge t.state o : ℝ≥0∞) + (potential t.seed t.data : ℝ≥0∞))

end Cslib.DataStructure.WordRAM.Randomized

namespace Cslib.DataStructure.WordRAM.StateTransitionImpl

open Cslib.WordRAM
open Cslib.DataStructure.WordRAM.Randomized (CoupledState)
open scoped ENNReal

universe u v z

variable {B : Basis} {r_ds k_init w base : ℕ}
  {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
  {params : Fin k_init → ℕ} {s₀ : D.State}

/-- Canonical embedding of any relational `Cslib.DataStructure.WordRAM.StateTransitionImpl`
certificate into `Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl` (`Seed := Unit`,
`seedLaw := PMF.pure ()`, `seedSlack := 1`). -/
noncomputable def toRandomized (C : StateTransitionImpl P D w base params s₀) :
    Randomized.StateTransitionImpl P D w base params s₀ where
  Seed := Unit
  seedLaw := PMF.pure ()
  seedSlack := 1
  space := C.space
  spanTime := C.spanTime
  setupTime := C.setupTime
  initPotential := C.initPotential
  charge := C.charge
  rep _ s x := C.rep s x
  potential _ x := C.potential x
  encode := C.encode
  argMatch := C.argMatch
  decode := C.decode
  bounded := C.bounded
  arguments_fit := C.arguments_fit
  encode_matches := C.encode_matches
  rep_supported := C.rep_supported
  potential_supported := C.potential_supported
  clear_nodup := C.clear_nodup
  params_not_clear := C.params_not_clear
  incCur_eval := C.incCur_eval
  span_exec := C.span_exec
  setup_exec hx₁ hb hfr hpar hz := by
    obtain ⟨y, he, hfr', hrep, hpot, hmod⟩ := C.setup_exec hx₁ hb hfr hpar hz
    refine ⟨PMF.pure ((), y), ?_, ?_, ?_⟩
    · simpa using ExecCodeDist.of_execWithin he
    · intro θ
      cases θ
      simp
    · intro p hp
      supp_cases hp
      exact ⟨hfr', hrep, hpot, hmod⟩
  step_exec o ν _ _ hsupp := by
    obtain ⟨μ_step, T_step, hstep, hseed, hsingle, hamort⟩ :=
      SeedCoupled.step_ofDet (CoupledState.repr Unit D.State r_ds)
        (.unconditional (PMF.pure ()) 1) rfl
        CoupledState.seed CoupledState.state CoupledState.data
        C.potential C.charge o (fun s' y _ => ⟨(), s', y⟩) id
        (fun s x => D.valid s o ∧ C.rep s x ∧ C.argMatch o x.regs)
        (fun s x y s' a n =>
          Exec w P.code x y n ∧ D.step s o s' a ∧ C.decode o y.regs = some a ∧
          C.rep s' y ∧ Modifies (Block.mk base C.space).footprint x.mem y.mem)
        ν hsupp fun ⟨hv, hrep, harg⟩ => by
          obtain ⟨y, s', a, n, he, hstep, hdec, hrep', hmod, hpot⟩ := C.step_exec o hrep hv harg
          exact ⟨y, s', a, n, ⟨he, hstep, hdec, hrep', hmod⟩, hpot⟩
    refine ⟨μ_step, T_step, fun t ht => ?_, hseed, hsingle, hamort⟩
    obtain ⟨y, s', a, n, hμ, hT, he, hstep_a, hdec, hrep', hmod⟩ := hstep t ht
    refine ⟨by simpa [hμ, hT] using ExecCodeDist.of_exec he, fun q hq => ?_⟩
    rw [hμ, PMF.mem_support_pure_iff] at hq
    exact hq ▸ ⟨a, hstep_a, hdec, hrep', hmod⟩

end Cslib.DataStructure.WordRAM.StateTransitionImpl

namespace Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl

open Cslib.WordRAM
open scoped ENNReal

universe u v z

variable {B B' : Basis} {r_ds r_caller k_init w base : ℕ}
  {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
  {params : Fin k_init → ℕ} {s₀ : D.State}

/-- Total expected instruction bound for `P.initFresh`. -/
def initTime (C : StateTransitionImpl P D w base params s₀) : ℝ≥0∞ :=
  (C.spanTime : ℝ≥0∞) + C.setupTime

/-- Construct a randomized `StateTransitionImpl` certificate for a functional specification
`[D.HasStepFn stepFn]`. -/
noncomputable abbrev ofFn {stepFn : (s : D.State) → (o : D.Op) → D.State × D.Result o}
    [D.HasStepFn stepFn]
    (Seed : Type) (seedLaw : PMF Seed) (seedSlack : ℝ≥0∞ := 1)
    (seedSlack_ne_top : seedSlack ≠ ⊤ := by simp)
    (space spanTime : ℕ) (setupTime : ℝ≥0∞) (initPotential : ℕ)
    (charge : D.State → D.Op → ℕ)
    (rep : Seed → D.State → Data r_ds → Prop)
    (potential : Seed → Data r_ds → ℕ)
    (encode : D.Op → Fin r_ds → ℕ)
    (argMatch : D.Op → (Fin r_ds → ℕ) → Prop)
    (decode : (o : D.Op) → (Fin r_ds → ℕ) → Option (D.Result o))
    (bounded : ∀ {θ s x}, rep θ s x → x.Bounded w)
    (arguments_fit : ∀ {s} (o), D.valid s o → ∀ i, P.input i = true → Fits w (encode o i))
    (encode_matches : ∀ (o : D.Op) (regs : Fin r_ds → ℕ),
      argMatch o (fun i => if P.input i then encode o i else regs i))
    (rep_supported : ∀ {θ s x x'},
      (∀ i, P.input i = false → x'.regs i = x.regs i) →
      (∀ a ∈ (Block.mk base space).footprint, x'.mem a = x.mem a) →
      x'.Bounded w → rep θ s x → rep θ s x')
    (potential_supported : ∀ {θ s x x'},
      (∀ i, P.input i = false → x'.regs i = x.regs i) →
      (∀ a ∈ (Block.mk base space).footprint, x'.mem a = x.mem a) →
      rep θ s x → potential θ x' = potential θ x)
    (clear_nodup : [P.curReg, P.zeroReg, P.oneReg, P.baseReg, P.frontierReg].Nodup)
    (params_not_clear : ∀ j, P.initParams j ∉ [P.curReg, P.zeroReg, P.oneReg])
    (incCur_eval : ∀ {x : Data r_ds}, x.regs P.oneReg = 1 → Fits w (x.regs P.curReg + 1) →
      P.incCur.eval w x = some (x.set P.curReg (x.regs P.curReg + 1)))
    (span_exec : ∀ {x : Data r_ds},
      x.Bounded w → x.regs P.frontierReg = base → (∀ j, x.regs (P.initParams j) = params j) →
      ∃ x₁, ExecWithin w P.allocSpan x x₁ spanTime ∧ x₁.mem = x.mem ∧
        x₁.regs P.baseReg = base ∧ x₁.regs P.frontierReg = base + space ∧
        (∀ j, x₁.regs (P.initParams j) = params j))
    (setup_exec : ∀ {x₁ : Data r_ds},
      x₁.Bounded w → x₁.regs P.baseReg = base → x₁.regs P.frontierReg = base + space →
      (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk base space).footprint, x₁.mem a = 0) →
      ∃ ν₀ : PMF (Seed × Data r_ds),
        ExecCodeDist w P.initSetup x₁ (ν₀.map Prod.snd) setupTime ∧
        (∀ θ, (ν₀.map Prod.fst) θ ≤ seedSlack * seedLaw θ) ∧
        ∀ p ∈ ν₀.support,
          p.2.regs P.frontierReg = base + space ∧
          rep p.1 s₀ p.2 ∧
          potential p.1 p.2 ≤ initPotential ∧
          Modifies (Block.mk base space).footprint x₁.mem p.2.mem)
    (step_exec : ∀ {s : D.State} (o : D.Op) (ν : PMF (Seed × Data r_ds)),
      D.valid s o →
      (∀ θ, (ν.map Prod.fst) θ ≤ seedSlack * seedLaw θ) →
      (∀ p ∈ ν.support, rep p.1 s p.2 ∧ argMatch o p.2.regs) →
      ∃ (μ_step : Seed × Data r_ds → PMF (Seed × Data r_ds))
        (T_step : Seed × Data r_ds → ℝ≥0∞),
        (∀ p ∈ ν.support,
          ExecCodeDist w P.code p.2 ((μ_step p).map Prod.snd) (T_step p) ∧
          ∀ q ∈ (μ_step p).support,
            decode o q.2.regs = some (D.stepFn s o).2 ∧
            rep q.1 (D.stepFn s o).1 q.2 ∧
            Modifies (Block.mk base space).footprint p.2.mem q.2.mem) ∧
        (∀ θ', ((ν.bind μ_step).map Prod.fst) θ' ≤ seedSlack * seedLaw θ') ∧
        (∑' p, ν p * (T_step p + ∑' q, μ_step p q * (potential q.1 q.2 : ℝ≥0∞))) ≤
          (charge s o : ℝ≥0∞) + ∑' p, ν p * (potential p.1 p.2 : ℝ≥0∞)) :
    StateTransitionImpl P D w base params s₀ where
  Seed := Seed
  seedLaw := seedLaw
  seedSlack := seedSlack
  seedSlack_ne_top := seedSlack_ne_top
  space := space
  spanTime := spanTime
  setupTime := setupTime
  initPotential := initPotential
  charge := charge
  rep := rep
  potential := potential
  encode := encode
  argMatch := argMatch
  decode := decode
  singleState := True
  bounded := bounded
  arguments_fit := arguments_fit
  encode_matches := encode_matches
  rep_supported := rep_supported
  potential_supported := potential_supported
  clear_nodup := clear_nodup
  params_not_clear := params_not_clear
  incCur_eval := incCur_eval
  span_exec := span_exec
  setup_exec := setup_exec
  step_exec o ν hsingle hseed hsupp :=
    SeedCoupled.step_ofFn (CoupledState.repr Seed D.State r_ds)
      (.unconditional seedLaw seedSlack) potential charge o
      CoupledState.seed CoupledState.state CoupledState.data
      (fun s q => ⟨q.1, (D.stepFn s o).1, q.2⟩)
      (fun s p => rep p.1 s p.2 ∧ argMatch o p.2.regs)
      (fun s p μ_p T_p =>
        ExecCodeDist w P.code p.2 (μ_p.map Prod.snd) T_p ∧
        ∀ q ∈ μ_p.support,
          decode o q.2.regs = some (D.stepFn s o).2 ∧
          rep q.1 (D.stepFn s o).1 q.2 ∧
          Modifies (Block.mk base space).footprint p.2.mem q.2.mem)
      (fun t μ_t T_t =>
        ExecCodeDist w P.code t.data (μ_t.map CoupledState.data) T_t ∧
        ∀ q ∈ μ_t.support,
          ∃ a : D.Result o,
            D.step t.state o q.state a ∧ decode o q.data.regs = some a ∧
            rep q.seed q.state q.data ∧
            Modifies (Block.mk base space).footprint t.data.mem q.data.mem)
      (fun hs ⟨he, hq⟩ =>
        ⟨he.congr_dist (by rw [PMF.map_comp]; rfl) le_rfl, fun _ hq' => by
          obtain ⟨q, hq_m, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq'
          obtain ⟨hdec, hrep', hmod⟩ := hq q hq_m
          exact ⟨(D.stepFn _ o).2, hs ▸ D.step_stepFn _ o, hdec, hrep', hmod⟩⟩)
      ν hsingle hseed hsupp fun _ ν_det hv hseed_d hsupp_d =>
        step_exec o ν_det hv hseed_d hsupp_d

/-- Push a relational one-operation certificate over the lift `ν.map fun p => ⟨p.1, s, p.2⟩` of a
`Seed × Data` distribution down to `Seed × Data` when `[D.HasStepFn stepFn]`. On the lift every
abstract state is `s`, so each relational step `D.step s o q.state a` pins
`(q.state, a) = D.stepFn s o` and the per-state charge is the constant `C.charge s o`. `Post` is the
per-output postcondition of the relational certificate and `F` wraps both sides of its
amortization bound. Shared by `step_exec_ofFn`, `code_rename_ofFn` and `call_rename_ofFn`. -/
private theorem ofFn_of_lift (C : StateTransitionImpl P D w base params s₀)
    {stepFn : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn]
    {r : ℕ} {s : D.State} {o : D.Op} {ν : PMF (C.Seed × Data r)} {c : Code B r}
    {Φ : C.Seed × Data r → ℝ≥0∞} {F : ℝ≥0∞ → ℝ≥0∞}
    (Post : C.Seed × Data r → C.Seed × Data r → D.Result o → D.State → Prop)
    {μ_rel : CoupledState C.Seed D.State r → PMF (CoupledState C.Seed D.State r)}
    {T_rel : CoupledState C.Seed D.State r → ℝ≥0∞}
    (hstep : ∀ p ∈ ν.support,
      ExecCodeDist w c p.2 ((μ_rel ⟨p.1, s, p.2⟩).map CoupledState.data) (T_rel ⟨p.1, s, p.2⟩) ∧
      ∀ q ∈ (μ_rel ⟨p.1, s, p.2⟩).support,
        ∃ a : D.Result o, D.step s o q.state a ∧ Post p (q.seed, q.data) a q.state)
    (hseed : ∀ θ, (((ν.map fun p => (⟨p.1, s, p.2⟩ : CoupledState C.Seed D.State r)).bind
      μ_rel).map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw θ)
    (hamort : (∑' t, (ν.map fun p => (⟨p.1, s, p.2⟩ : CoupledState C.Seed D.State r)) t *
        (T_rel t + ∑' q, μ_rel t q * Φ (q.seed, q.data))) ≤
      F (∑' t, (ν.map fun p => (⟨p.1, s, p.2⟩ : CoupledState C.Seed D.State r)) t *
        ((C.charge t.state o : ℝ≥0∞) + Φ (t.seed, t.data)))) :
    ∃ (μ : C.Seed × Data r → PMF (C.Seed × Data r)) (T : C.Seed × Data r → ℝ≥0∞),
      (∀ p ∈ ν.support,
        ExecCodeDist w c p.2 ((μ p).map Prod.snd) (T p) ∧
        ∀ q ∈ (μ p).support, Post p q (D.stepFn s o).2 (D.stepFn s o).1) ∧
      (∀ θ', ((ν.bind μ).map Prod.fst) θ' ≤ C.seedSlack * C.seedLaw θ') ∧
      (∑' p, ν p * (T p + ∑' q, μ p q * Φ q)) ≤ F ((C.charge s o : ℝ≥0∞) + ∑' p, ν p * Φ p) := by
  let lift : C.Seed × Data r → CoupledState C.Seed D.State r := fun p => ⟨p.1, s, p.2⟩
  let μ : C.Seed × Data r → PMF (C.Seed × Data r) :=
    fun p => (μ_rel (lift p)).map fun q => (q.seed, q.data)
  let T : C.Seed × Data r → ℝ≥0∞ := fun p => T_rel (lift p)
  refine ⟨μ, T, fun p hp => ?_, fun θ' => ?_, ?_⟩
  · obtain ⟨he, hq⟩ := hstep p hp
    refine ⟨he.congr_dist (by dsimp only [μ]; rw [PMF.map_comp]; rfl) le_rfl, fun q hq' => ?_⟩
    supp_cases hq' [μ] with ⟨⟨θ, s', x⟩, hq_mem, rfl⟩
    obtain ⟨a, hstep_a, hpost⟩ := hq _ hq_mem
    obtain ⟨rfl, rfl⟩ : s' = (D.stepFn s o).1 ∧ a = (D.stepFn s o).2 :=
      Prod.ext_iff.mp ((D.step_iff_stepFn s o s' a).mp hstep_a)
    exact hpost
  · rw [SeedCoupled.map_bind_map_eq ν lift μ_rel (fun _ q => (q.seed, q.data)) Prod.fst
      CoupledState.seed (fun _ _ => rfl)]
    exact hseed θ'
  · simp only [Cslib.Probability.PMF.tsum_map_mul] at hamort
    simp only [μ, T, lift, Cslib.Probability.PMF.tsum_map_mul]
    exact hamort.trans_eq
      (congrArg F (Cslib.Probability.PMF.tsum_mul_add_of_support ν fun _ _ => rfl))

/-- Deterministic one-step execution of `P.code` when `[D.HasStepFn stepFn]`. -/
theorem step_exec_ofFn (C : StateTransitionImpl P D w base params s₀)
    {stepFn : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn]
    {s : D.State} (o : D.Op) (ν : PMF (C.Seed × Data r_ds))
    (hv : D.valid s o)
    (hseed : ∀ θ, (ν.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ)
    (hsupp : ∀ p ∈ ν.support, C.rep p.1 s p.2 ∧ C.argMatch o p.2.regs) :
    ∃ (μ_step : C.Seed × Data r_ds → PMF (C.Seed × Data r_ds))
      (T_step : C.Seed × Data r_ds → ℝ≥0∞),
      (∀ p ∈ ν.support,
        ExecCodeDist w P.code p.2 ((μ_step p).map Prod.snd) (T_step p) ∧
        ∀ q ∈ (μ_step p).support,
          C.decode o q.2.regs = some (D.stepFn s o).2 ∧
          C.rep q.1 (D.stepFn s o).1 q.2 ∧
          Modifies (Block.mk base C.space).footprint p.2.mem q.2.mem) ∧
      (∀ θ', ((ν.bind μ_step).map Prod.fst) θ' ≤ C.seedSlack * C.seedLaw θ') ∧
      (∑' p, ν p * (T_step p + ∑' q, μ_step p q * (C.potential q.1 q.2 : ℝ≥0∞))) ≤
        (C.charge s o : ℝ≥0∞) + ∑' p, ν p * (C.potential p.1 p.2 : ℝ≥0∞) := by
  let lift : C.Seed × Data r_ds → CoupledState C.Seed D.State r_ds := fun p => ⟨p.1, s, p.2⟩
  let ν_rel : PMF (CoupledState C.Seed D.State r_ds) := ν.map lift
  obtain ⟨μ_rel, T_rel, hstep_rel, hseed_rel', _, hamort_rel⟩ :=
    C.step_exec o ν_rel (fun _ => ⟨s, fun _ ht => by supp_cases ht [ν_rel]; rfl⟩)
      (fun θ => by rw [PMF.map_comp]; exact hseed θ)
      (fun _ ht => by supp_cases ht [ν_rel] with ⟨p, hp, rfl⟩; exact ⟨hv, hsupp p hp⟩)
  exact C.ofFn_of_lift (F := id) (Φ := fun q => (C.potential q.1 q.2 : ℝ≥0∞))
    (fun p q a s' => C.decode o q.2.regs = some a ∧ C.rep q.1 s' q.2 ∧
      Modifies (Block.mk base C.space).footprint p.2.mem q.2.mem)
    (fun p hp => hstep_rel _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨p, hp, rfl⟩))
    hseed_rel' hamort_rel

/-! ### Projection 1: Basis lifting (`mapSimulates`, `toStandard`) -/

/-- Lift a randomized `StateTransitionImpl` certificate along any defined-evaluation basis
simulation. -/
def mapSimulates (φ : B.Simulates B') (C : StateTransitionImpl P D w base params s₀) :
    StateTransitionImpl (P.mapSimulates φ) D w base params s₀ where
  Seed := C.Seed
  seedLaw := C.seedLaw
  seedSlack := C.seedSlack
  seedSlack_ne_top := C.seedSlack_ne_top
  space := C.space
  spanTime := C.spanTime
  setupTime := C.setupTime
  initPotential := C.initPotential
  charge := C.charge
  rep := C.rep
  potential := C.potential
  encode := C.encode
  argMatch := C.argMatch
  decode := C.decode
  singleState := C.singleState
  bounded := C.bounded
  arguments_fit := C.arguments_fit
  encode_matches := C.encode_matches
  rep_supported := C.rep_supported
  potential_supported := C.potential_supported
  clear_nodup := C.clear_nodup
  params_not_clear := C.params_not_clear
  incCur_eval h1 hfit := Op.eval_mapSimulates_of_some φ (C.incCur_eval h1 hfit)
  span_exec hx hf hp :=
    let ⟨x₁, he, hm, hb, hfr, hpar⟩ := C.span_exec hx hf hp
    ⟨x₁, he.mapSimulates φ, hm, hb, hfr, hpar⟩
  setup_exec hx₁ hb hfr hpar hz :=
    let ⟨ν₀, he, hseed, hsupp⟩ := C.setup_exec hx₁ hb hfr hpar hz
    ⟨ν₀, he.mapSimulates φ, hseed, hsupp⟩
  step_exec o ν hsingle hseed hsupp :=
    let ⟨μ_step, T_step, hstep, hseed', hsingle', hamort⟩ :=
      C.step_exec o ν hsingle hseed hsupp
    ⟨μ_step, T_step,
      fun t ht => ⟨(hstep t ht).1.mapSimulates φ, (hstep t ht).2⟩,
      hseed', hsingle', hamort⟩

/-- Lift an exact-basis randomized `StateTransitionImpl` certificate to `Basis.standard`. -/
abbrev toStandard {P : SubroutineCode .exact r_ds k_init}
    (C : StateTransitionImpl P D w base params s₀) :
    StateTransitionImpl P.toStandard D w base params s₀ :=
  C.mapSimulates .exactStandard

/-! ### Projection 2: Fresh initialization and register relocation (`initFresh_exec`,
`initFresh_rename`) -/

/-- Execute `P.initFresh` on zeroed `[base, base + C.space)` in `C.initTime` expected
instructions. -/
theorem initFresh_exec (C : StateTransitionImpl P D w base params s₀) {x : Data r_ds}
    (hx : x.Bounded w) (hfr : x.regs P.frontierReg = base)
    (hpar : ∀ j, x.regs (P.initParams j) = params j)
    (hz : ∀ a ∈ (Block.mk base C.space).footprint, x.mem a = 0) :
    ∃ ν₀ : PMF (C.Seed × Data r_ds),
      ExecCodeDist w P.initFresh x (ν₀.map Prod.snd) C.initTime ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
      ∀ p ∈ ν₀.support,
        p.2.regs P.frontierReg = base + C.space ∧
        C.rep p.1 s₀ p.2 ∧
        C.potential p.1 p.2 ≤ C.initPotential ∧
        Modifies (Block.mk base C.space).footprint x.mem p.2.mem := by
  obtain ⟨x₁, he₁, hm₁, hb₁, hfr₁, hpar₁⟩ := C.span_exec hx hfr hpar
  have hx₁ : x₁.Bounded w := he₁.bounded hx
  have hz₁ : ∀ a ∈ (Block.mk base C.space).footprint, x₁.mem a = 0 := by
    intro a ha
    rw [hm₁]
    exact hz a ha
  obtain ⟨ν₀, he₂, hseed, hsupp⟩ := C.setup_exec hx₁ hb₁ hfr₁ hpar₁ hz₁
  rw [hm₁] at hsupp
  exact ⟨ν₀, (ExecCodeDist.of_execWithin he₁).seq_pure he₂, hseed, hsupp⟩

private theorem init_rename_of_exec (C : StateTransitionImpl P D w base params s₀)
    {c : Code B r_ds} {T : ℝ≥0∞} {f : Fin r_ds → Fin r_caller} (hf : f.Injective)
    {x : Data r_caller}
    (hex : ∃ ν₀ : PMF (C.Seed × Data r_ds),
      ExecCodeDist w c (x.comap f) (ν₀.map Prod.snd) T ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
      ∀ p ∈ ν₀.support,
        p.2.regs P.frontierReg = base + C.space ∧
        C.rep p.1 s₀ p.2 ∧
        C.potential p.1 p.2 ≤ C.initPotential ∧
        Modifies (Block.mk base C.space).footprint (x.comap f).mem p.2.mem) :
    ∃ ν₀ : PMF (C.Seed × Data r_caller),
      ExecCodeDist w (c.rename f) x (ν₀.map Prod.snd) T ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
      ∀ p ∈ ν₀.support,
        p.2.regs (f P.frontierReg) = base + C.space ∧
        C.rep p.1 s₀ (p.2.comap f) ∧
        C.potential p.1 (p.2.comap f) ≤ C.initPotential ∧
        Modifies (Block.mk base C.space).footprint x.mem p.2.mem ∧
        (∀ j ∉ Set.range f, p.2.regs j = x.regs j) := by
  obtain ⟨ν₀, he, hseed, hsupp⟩ := hex
  refine ⟨ν₀.map fun p => (p.1, p.2.extend f x), ?_, ?_, ?_⟩
  · have he' := he.rename hf
    refine he'.congr_dist ?_ le_rfl
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  · intro θ
    rw [PMF.map_comp]
    exact hseed θ
  · intro q hq
    supp_cases hq with ⟨p, hp, rfl⟩
    obtain ⟨hfr', hrep, hpot, hmod⟩ := hsupp p hp
    refine ⟨?_, ?_, ?_, hmod, fun j hj => Data.extend_regs_of_notMem p.2 x hj⟩
    · change ((p.2.extend f x).comap f).regs P.frontierReg = base + C.space
      rwa [Data.comap_extend hf]
    all_goals rwa [Data.comap_extend hf]

/-- Relocated fresh initialization along any injective register embedding `f`. -/
theorem initFresh_rename (C : StateTransitionImpl P D w base params s₀)
    {f : Fin r_ds → Fin r_caller} (hf : f.Injective) {x : Data r_caller}
    (hx : (x.comap f).Bounded w) (hfr : x.regs (f P.frontierReg) = base)
    (hpar : ∀ j, x.regs (f (P.initParams j)) = params j)
    (hz : ∀ a ∈ (Block.mk base C.space).footprint, x.mem a = 0) :
    ∃ ν₀ : PMF (C.Seed × Data r_caller),
      ExecCodeDist w (P.initFresh.rename f) x (ν₀.map Prod.snd) C.initTime ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
      ∀ p ∈ ν₀.support,
        p.2.regs (f P.frontierReg) = base + C.space ∧
        C.rep p.1 s₀ (p.2.comap f) ∧
        C.potential p.1 (p.2.comap f) ≤ C.initPotential ∧
        Modifies (Block.mk base C.space).footprint x.mem p.2.mem ∧
        (∀ j ∉ Set.range f, p.2.regs j = x.regs j) :=
  C.init_rename_of_exec hf (C.initFresh_exec hx hfr hpar hz)

/-! ### Projection 3: Generic `O(space)` dirty-memory initialization (`zeroFillCode_exec`,
`initClear_exec`, `initClear_rename`) -/

/-- Execute `P.initClear` on **arbitrary dirty memory** in
`C.initTime + (4 * C.space + 6 : ℕ)` expected instructions. -/
theorem initClear_exec (C : StateTransitionImpl P D w base params s₀) {x : Data r_ds}
    (hx : x.Bounded w) (hfr : x.regs P.frontierReg = base)
    (hpar : ∀ j, x.regs (P.initParams j) = params j) :
    ∃ ν₀ : PMF (C.Seed × Data r_ds),
      ExecCodeDist w P.initClear x (ν₀.map Prod.snd)
        (C.initTime + (4 * C.space + 6 : ℕ)) ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
      ∀ p ∈ ν₀.support,
        p.2.regs P.frontierReg = base + C.space ∧
        C.rep p.1 s₀ p.2 ∧
        C.potential p.1 p.2 ≤ C.initPotential ∧
        Modifies (Block.mk base C.space).footprint x.mem p.2.mem := by
  obtain ⟨x₁, he₁, hm₁, hb₁, hfr₁, hpar₁⟩ := C.span_exec hx hfr hpar
  obtain ⟨x₂, he₂, hx₂, hb₂, hfr₂, hpar₂, hz₂, hmod₂⟩ :=
    P.zeroFillCode_exec C.clear_nodup C.params_not_clear C.incCur_eval
      (he₁.bounded hx) hb₁ hfr₁ hpar₁
  obtain ⟨ν₀, he₃, hseed, hsupp⟩ := C.setup_exec hx₂ hb₂ hfr₂ hpar₂ hz₂
  rw [hm₁] at hmod₂
  have he_clear : ExecCodeDist w P.initClear x (ν₀.map Prod.snd)
      ((C.spanTime : ℝ≥0∞) + ((4 * C.space + 6 : ℕ) + C.setupTime)) :=
    (ExecCodeDist.of_execWithin he₁).seq_pure ((ExecCodeDist.of_execWithin he₂).seq_pure he₃)
  refine ⟨ν₀, he_clear.mono ?_, hseed, fun p hp => ?_⟩
  · unfold initTime
    exact le_of_eq (by ac_rfl)
  · obtain ⟨hfr₃, hrep, hpot, hmod₃⟩ := hsupp p hp
    have hmod : Modifies (Block.mk base C.space).footprint x.mem p.2.mem := by
      simpa only [Finset.union_self] using hmod₂.trans hmod₃
    exact ⟨hfr₃, hrep, hpot, hmod⟩

/-- Relocated `O(space)` dirty-memory initialization along any injective register embedding `f`. -/
theorem initClear_rename (C : StateTransitionImpl P D w base params s₀)
    {f : Fin r_ds → Fin r_caller} (hf : f.Injective) {x : Data r_caller}
    (hx : (x.comap f).Bounded w) (hfr : x.regs (f P.frontierReg) = base)
    (hpar : ∀ j, x.regs (f (P.initParams j)) = params j) :
    ∃ ν₀ : PMF (C.Seed × Data r_caller),
      ExecCodeDist w (P.initClear.rename f) x (ν₀.map Prod.snd)
        (C.initTime + (4 * C.space + 6 : ℕ)) ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
      ∀ p ∈ ν₀.support,
        p.2.regs (f P.frontierReg) = base + C.space ∧
        C.rep p.1 s₀ (p.2.comap f) ∧
        C.potential p.1 (p.2.comap f) ≤ C.initPotential ∧
        Modifies (Block.mk base C.space).footprint x.mem p.2.mem ∧
        (∀ j ∉ Set.range f, p.2.regs j = x.regs j) :=
  C.init_rename_of_exec hf (C.initClear_exec hx hfr hpar)

/-! ### Projection 4: Caller-to-DS bidirectional framing (`frame_caller`, `frame_caller_dist`,
`frame_caller_dist_ofFn`) -/

/-- Any caller state transition that preserves `(x'.comap f).Bounded w`, leaves persistent DS
registers (`P.input i = false`) unchanged, and writes only to a set `F` disjoint from
`[base, base + C.space)` preserves both `C.rep θ s (x'.comap f)` and
`C.potential θ (x'.comap f)`. -/
theorem frame_caller (C : StateTransitionImpl P D w base params s₀)
    {f : Fin r_ds → Fin r_caller} {θ : C.Seed} {s : D.State} {x x' : Data r_caller}
    {F : Finset ℕ}
    (hr : C.rep θ s (x.comap f))
    (hb' : (x'.comap f).Bounded w)
    (hreg : ∀ i, P.input i = false → x'.regs (f i) = x.regs (f i))
    (hdisj : Disjoint (Block.mk base C.space).footprint F)
    (hmem : Modifies F x.mem x'.mem) :
    C.rep θ s (x'.comap f) ∧ C.potential θ (x'.comap f) = C.potential θ (x.comap f) := by
  have hag : ∀ a ∈ (Block.mk base C.space).footprint, x'.mem a = x.mem a := fun a ha =>
    hmem a (fun hf => Finset.disjoint_left.mp hdisj ha hf)
  exact ⟨C.rep_supported (x := x.comap f) (x' := x'.comap f) hreg hag hb' hr,
    C.potential_supported (x := x.comap f) (x' := x'.comap f) hreg hag hr⟩

/-- Coupled caller distribution on `CoupledState C.Seed D.State r_caller` after a caller transition
kernel `μ_caller` that does not resample the DS seed or change the abstract DS state. -/
noncomputable def frameStateDist (C : StateTransitionImpl P D w base params s₀)
    (ν : PMF (CoupledState C.Seed D.State r_caller))
    (μ_caller : CoupledState C.Seed D.State r_caller → PMF (Data r_caller)) :
    PMF (CoupledState C.Seed D.State r_caller) :=
  ν.bind fun t => (μ_caller t).map fun x' => ⟨t.seed, t.state, x'⟩

@[simp]
theorem frameStateDist_map_seed (C : StateTransitionImpl P D w base params s₀)
    (ν : PMF (CoupledState C.Seed D.State r_caller))
    (μ_caller : CoupledState C.Seed D.State r_caller → PMF (Data r_caller)) :
    (C.frameStateDist ν μ_caller).map CoupledState.seed = ν.map CoupledState.seed := by
  unfold frameStateDist
  rw [PMF.map_bind, PMF.map]
  refine congrArg (ν.bind ·) (funext fun t => ?_)
  ext θ
  rw [PMF.map_comp]
  change ((μ_caller t).map (Function.const _ t.seed)) θ = PMF.pure t.seed θ
  simp

private theorem frame_caller_dist_gen (C : StateTransitionImpl P D w base params s₀)
    {α : Type*} {f : Fin r_ds → Fin r_caller} {F : Finset ℕ}
    (seedOf : α → C.Seed) (stateOf : α → D.State) (dataOf : α → Data r_caller)
    (withData : α → Data r_caller → α)
    {ν : PMF α} {μ_caller : α → PMF (Data r_caller)}
    (hseed_map : (ν.bind fun a => (μ_caller a).map (withData a)).map seedOf = ν.map seedOf)
    (hseed : ∀ θ, (ν.map seedOf) θ ≤ C.seedSlack * C.seedLaw θ)
    (hrep : ∀ a ∈ ν.support, C.rep (seedOf a) (stateOf a) ((dataOf a).comap f))
    (hdisj : Disjoint (Block.mk base C.space).footprint F)
    (hframe : ∀ a ∈ ν.support, ∀ x' ∈ (μ_caller a).support,
      (x'.comap f).Bounded w ∧
      (∀ i, P.input i = false → x'.regs (f i) = (dataOf a).regs (f i)) ∧
      Modifies F (dataOf a).mem x'.mem)
    (hseed_w : ∀ a x', seedOf (withData a x') = seedOf a := by intros; rfl)
    (hstate_w : ∀ a x', stateOf (withData a x') = stateOf a := by intros; rfl)
    (hdata_w : ∀ a x', dataOf (withData a x') = x' := by intros; rfl) :
    let ν' := ν.bind fun a => (μ_caller a).map (withData a)
    (∀ θ, (ν'.map seedOf) θ ≤ C.seedSlack * C.seedLaw θ) ∧
    (∀ q ∈ ν'.support, C.rep (seedOf q) (stateOf q) ((dataOf q).comap f)) ∧
    (∑' q, ν' q * (C.potential (seedOf q) ((dataOf q).comap f) : ℝ≥0∞)) =
      ∑' a, ν a * (C.potential (seedOf a) ((dataOf a).comap f) : ℝ≥0∞) := by
  intro ν'
  refine ⟨fun θ => by rw [hseed_map]; exact hseed θ, fun q hq => ?_, ?_⟩
  · supp_cases hq [ν'] with ⟨a, ha, x', hx', rfl⟩
    obtain ⟨hb', hreg, hmem⟩ := hframe a ha x' hx'
    rw [hseed_w, hstate_w, hdata_w]
    exact (C.frame_caller (hrep a ha) hb' hreg hdisj hmem).1
  · rw [Cslib.Probability.PMF.tsum_bind_mul]
    refine Cslib.Probability.PMF.tsum_mul_congr_support ν fun a ha => ?_
    rw [Cslib.Probability.PMF.tsum_map_mul]
    refine Cslib.Probability.PMF.tsum_mul_eq_const_of_support (μ_caller a) fun x' hx' => ?_
    obtain ⟨hb', hreg, hmem⟩ := hframe a ha x' hx'
    rw [hseed_w, hdata_w, (C.frame_caller (hrep a ha) hb' hreg hdisj hmem).2]

/-- Distributional caller framing: any deterministic or randomized caller transition kernel
`μ_caller` (including caller steps that execute `Instr.rand`) that preserves
`(x'.comap f).Bounded w`, leaves persistent DS registers (`P.input i = false`) unchanged, and
writes only to a set `F` disjoint from `[base, base + C.space)` preserves the coupled seed
marginal bound, `C.rep`, and expected potential under `C.frameStateDist ν μ_caller`. -/
theorem frame_caller_dist (C : StateTransitionImpl P D w base params s₀)
    {f : Fin r_ds → Fin r_caller}
    {ν : PMF (CoupledState C.Seed D.State r_caller)}
    {μ_caller : CoupledState C.Seed D.State r_caller → PMF (Data r_caller)}
    {F : Finset ℕ}
    (hseed : ∀ θ, (ν.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw θ)
    (hrep : ∀ t ∈ ν.support, C.rep t.seed t.state (t.data.comap f))
    (hdisj : Disjoint (Block.mk base C.space).footprint F)
    (hframe : ∀ t ∈ ν.support, ∀ x' ∈ (μ_caller t).support,
      (x'.comap f).Bounded w ∧
      (∀ i, P.input i = false → x'.regs (f i) = t.data.regs (f i)) ∧
      Modifies F t.data.mem x'.mem) :
    (∀ θ, ((C.frameStateDist ν μ_caller).map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw θ) ∧
    (∀ q ∈ (C.frameStateDist ν μ_caller).support, C.rep q.seed q.state (q.data.comap f)) ∧
    (∑' q, C.frameStateDist ν μ_caller q * (C.potential q.seed (q.data.comap f) : ℝ≥0∞)) =
      ∑' t, ν t * (C.potential t.seed (t.data.comap f) : ℝ≥0∞) :=
  C.frame_caller_dist_gen CoupledState.seed CoupledState.state CoupledState.data
    (fun t x' => ⟨t.seed, t.state, x'⟩) (C.frameStateDist_map_seed ν μ_caller)
    hseed hrep hdisj hframe

/-- Coupled caller distribution after a caller transition kernel `μ_caller` that does not resample
the DS seed `θ`. -/
noncomputable def frameDist (C : StateTransitionImpl P D w base params s₀)
    (ν : PMF (C.Seed × Data r_caller))
    (μ_caller : C.Seed × Data r_caller → PMF (Data r_caller)) :
    PMF (C.Seed × Data r_caller) :=
  ν.bind fun p => (μ_caller p).map fun x' => (p.1, x')

@[simp]
theorem frameDist_map_fst (C : StateTransitionImpl P D w base params s₀)
    (ν : PMF (C.Seed × Data r_caller))
    (μ_caller : C.Seed × Data r_caller → PMF (Data r_caller)) :
    (C.frameDist ν μ_caller).map Prod.fst = ν.map Prod.fst := by
  unfold frameDist
  rw [PMF.map_bind, PMF.map]
  refine congrArg (ν.bind ·) (funext fun p => ?_)
  ext θ
  rw [PMF.map_comp]
  simp

/-- Single-state distributional caller framing: any deterministic or randomized caller transition
kernel `μ_caller` that preserves `(x'.comap f).Bounded w`, leaves persistent DS registers
(`P.input i = false`) unchanged, and writes only to a set `F` disjoint from `[base, base + C.space)`
preserves the coupled seed marginal bound, `C.rep`, and expected potential under
`C.frameDist ν μ_caller`. -/
theorem frame_caller_dist_ofFn (C : StateTransitionImpl P D w base params s₀)
    {f : Fin r_ds → Fin r_caller} {s : D.State}
    {ν : PMF (C.Seed × Data r_caller)}
    {μ_caller : C.Seed × Data r_caller → PMF (Data r_caller)}
    {F : Finset ℕ}
    (hseed : ∀ θ, (ν.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ)
    (hrep : ∀ p ∈ ν.support, C.rep p.1 s (p.2.comap f))
    (hdisj : Disjoint (Block.mk base C.space).footprint F)
    (hframe : ∀ p ∈ ν.support, ∀ x' ∈ (μ_caller p).support,
      (x'.comap f).Bounded w ∧
      (∀ i, P.input i = false → x'.regs (f i) = p.2.regs (f i)) ∧
      Modifies F p.2.mem x'.mem) :
    (∀ θ, ((C.frameDist ν μ_caller).map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
    (∀ q ∈ (C.frameDist ν μ_caller).support, C.rep q.1 s (q.2.comap f)) ∧
    (∑' q, C.frameDist ν μ_caller q * (C.potential q.1 (q.2.comap f) : ℝ≥0∞)) =
      ∑' p, ν p * (C.potential p.1 (p.2.comap f) : ℝ≥0∞) :=
  C.frame_caller_dist_gen Prod.fst (fun _ => s) Prod.snd (fun p x' => (p.1, x'))
    (C.frameDist_map_fst ν μ_caller) hseed hrep hdisj hframe

/-! ### Projection 5: Relocated inline subroutine calls (`code_rename`, `call_rename`,
`code_rename_ofFn`, `call_rename_ofFn`) -/

/-- Execute `P.code.rename f` inline when arguments already match `(t.data.comap f).regs` on the
support of a coupled caller distribution `ν : PMF (CoupledState C.Seed D.State r_caller)`. -/
theorem code_rename (C : StateTransitionImpl P D w base params s₀)
    {f : Fin r_ds → Fin r_caller} (hf : f.Injective)
    (o : D.Op) (ν : PMF (CoupledState C.Seed D.State r_caller))
    (hseed : ∀ θ, (ν.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw θ)
    (hsupp : ∀ t ∈ ν.support,
      D.valid t.state o ∧ C.rep t.seed t.state (t.data.comap f) ∧
        C.argMatch o (t.data.comap f).regs)
    (hsingle : C.singleState → ∃ s, ∀ t ∈ ν.support, t.state = s := by intro h; cases h) :
    ∃ (μ_caller : CoupledState C.Seed D.State r_caller → PMF (CoupledState C.Seed D.State r_caller))
      (T_caller : CoupledState C.Seed D.State r_caller → ℝ≥0∞),
      (∀ t ∈ ν.support,
        ExecCodeDist w (P.code.rename f) t.data ((μ_caller t).map CoupledState.data) (T_caller t) ∧
        ∀ q ∈ (μ_caller t).support,
          ∃ a : D.Result o,
            D.step t.state o q.state a ∧
            C.decode o (q.data.comap f).regs = some a ∧
            C.rep q.seed q.state (q.data.comap f) ∧
            Modifies (Block.mk base C.space).footprint t.data.mem q.data.mem ∧
            (∀ j ∉ Set.range f, q.data.regs j = t.data.regs j)) ∧
      (∀ θ', ((ν.bind μ_caller).map CoupledState.seed) θ' ≤ C.seedSlack * C.seedLaw θ') ∧
      (∑' t, ν t *
          (T_caller t + ∑' q, μ_caller t q * (C.potential q.seed (q.data.comap f) : ℝ≥0∞))) ≤
        ∑' t, ν t *
          ((C.charge t.state o : ℝ≥0∞) + (C.potential t.seed (t.data.comap f) : ℝ≥0∞)) := by
  let proj : CoupledState C.Seed D.State r_caller → CoupledState C.Seed D.State r_ds :=
    fun t => ⟨t.seed, t.state, t.data.comap f⟩
  let ν_ds : PMF (CoupledState C.Seed D.State r_ds) := ν.map proj
  have hsupp_ds : ∀ t_ds ∈ ν_ds.support,
      D.valid t_ds.state o ∧ C.rep t_ds.seed t_ds.state t_ds.data ∧
        C.argMatch o t_ds.data.regs := fun _ ht_ds => by
    supp_cases ht_ds [ν_ds] with ⟨t, ht, rfl⟩
    exact hsupp t ht
  obtain ⟨μ_ds, T_ds, hstep_ds, hseed_ds', _, hamort_ds⟩ :=
    C.step_exec o ν_ds (SeedCoupled.SingleStateSupport.map proj (fun _ => rfl) hsingle)
      (fun θ => by rw [PMF.map_comp]; exact hseed θ) hsupp_ds
  let μ_caller :
      CoupledState C.Seed D.State r_caller → PMF (CoupledState C.Seed D.State r_caller) :=
    fun t => (μ_ds (proj t)).map fun q => ⟨q.seed, q.state, q.data.extend f t.data⟩
  let T_caller : CoupledState C.Seed D.State r_caller → ℝ≥0∞ := fun t => T_ds (proj t)
  refine ⟨μ_caller, T_caller, fun t ht => ?_, fun θ' => ?_, ?_⟩
  · obtain ⟨he_ds, hq_ds⟩ := hstep_ds (proj t) ((PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩)
    refine ⟨(he_ds.rename hf (x := t.data)).congr_dist
        (by dsimp only [μ_caller]; rw [PMF.map_comp, PMF.map_comp]; rfl) le_rfl,
      fun q hq => ?_⟩
    supp_cases hq [μ_caller] with ⟨q_ds, hq_mem, rfl⟩
    obtain ⟨a, hstep_a, hdec, hrep', hmod⟩ := hq_ds q_ds hq_mem
    refine ⟨a, hstep_a, ?_, ?_, hmod,
      fun j hj => Data.extend_regs_of_notMem q_ds.data t.data hj⟩ <;> rwa [Data.comap_extend hf]
  · rw [SeedCoupled.map_bind_map_eq ν proj μ_ds
      (fun t q => ⟨q.seed, q.state, q.data.extend f t.data⟩)
      CoupledState.seed CoupledState.seed (fun _ _ => rfl)]
    exact hseed_ds' θ'
  · dsimp only [μ_caller]
    rw [SeedCoupled.tsum_bind_map_amortized ν proj μ_ds
      (fun t q => CoupledState.mk q.seed q.state (q.data.extend f t.data))
      T_ds T_caller (fun q => (C.potential q.seed q.data : ℝ≥0∞))
      (fun q => (C.potential q.seed (q.data.comap f) : ℝ≥0∞))
      (fun _ _ => rfl) (fun _ _ _ _ => by rw [Data.comap_extend hf])]
    simpa only [ν_ds, Cslib.Probability.PMF.tsum_map_mul, proj] using hamort_ds

/-- Execute `P.code.rename f` inline for a functional specification `[D.HasStepFn stepFn]` when
arguments already match `(p.2.comap f).regs` on the support of a coupled caller distribution
`ν : PMF (C.Seed × Data r_caller)`. -/
theorem code_rename_ofFn (C : StateTransitionImpl P D w base params s₀)
    {stepFn : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn]
    {f : Fin r_ds → Fin r_caller} (hf : f.Injective)
    {s : D.State} (o : D.Op) (ν : PMF (C.Seed × Data r_caller))
    (hv : D.valid s o)
    (hseed : ∀ θ, (ν.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ)
    (hsupp : ∀ p ∈ ν.support, C.rep p.1 s (p.2.comap f) ∧ C.argMatch o (p.2.comap f).regs) :
    ∃ (μ_caller : C.Seed × Data r_caller → PMF (C.Seed × Data r_caller))
      (T_caller : C.Seed × Data r_caller → ℝ≥0∞),
      (∀ p ∈ ν.support,
        ExecCodeDist w (P.code.rename f) p.2 ((μ_caller p).map Prod.snd) (T_caller p) ∧
        ∀ q ∈ (μ_caller p).support,
          C.decode o (q.2.comap f).regs = some (D.stepFn s o).2 ∧
          C.rep q.1 (D.stepFn s o).1 (q.2.comap f) ∧
          Modifies (Block.mk base C.space).footprint p.2.mem q.2.mem ∧
          (∀ j ∉ Set.range f, q.2.regs j = p.2.regs j)) ∧
      (∀ θ', ((ν.bind μ_caller).map Prod.fst) θ' ≤ C.seedSlack * C.seedLaw θ') ∧
      (∑' p, ν p * (T_caller p + ∑' q, μ_caller p q * (C.potential q.1 (q.2.comap f) : ℝ≥0∞))) ≤
        (C.charge s o : ℝ≥0∞) + ∑' p, ν p * (C.potential p.1 (p.2.comap f) : ℝ≥0∞) := by
  let lift : C.Seed × Data r_caller → CoupledState C.Seed D.State r_caller := fun p => ⟨p.1, s, p.2⟩
  let ν_rel : PMF (CoupledState C.Seed D.State r_caller) := ν.map lift
  obtain ⟨μ_rel, T_rel, hcode_rel, hseed_rel', hamort_rel⟩ :=
    C.code_rename hf o ν_rel (fun θ => by rw [PMF.map_comp]; exact hseed θ)
      (fun _ ht => by supp_cases ht [ν_rel] with ⟨p, hp, rfl⟩; exact ⟨hv, hsupp p hp⟩)
      (fun _ => ⟨s, fun _ ht => by supp_cases ht [ν_rel]; rfl⟩)
  exact C.ofFn_of_lift (F := id) (Φ := fun q => (C.potential q.1 (q.2.comap f) : ℝ≥0∞))
    (fun p q a s' => C.decode o (q.2.comap f).regs = some a ∧ C.rep q.1 s' (q.2.comap f) ∧
      Modifies (Block.mk base C.space).footprint p.2.mem q.2.mem ∧
      ∀ j ∉ Set.range f, q.2.regs j = p.2.regs j)
    (fun p hp => hcode_rel _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨p, hp, rfl⟩))
    hseed_rel' hamort_rel

/-- Execute `.seq prep (P.code.rename f)` inline after a (deterministic or randomized) caller
argument-preparation block `prep` that preserves persistent DS registers and memory in
`[base, base + C.space)`. -/
theorem call_rename (C : StateTransitionImpl P D w base params s₀)
    {f : Fin r_ds → Fin r_caller} (hf : f.Injective)
    {prep : Code B r_caller} {B_prep : ℝ≥0∞}
    (o : D.Op) (ν : PMF (CoupledState C.Seed D.State r_caller))
    {μ_prep : CoupledState C.Seed D.State r_caller → PMF (Data r_caller)}
    {T_prep : CoupledState C.Seed D.State r_caller → ℝ≥0∞}
    (hseed : ∀ θ, (ν.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw θ)
    (hrep : ∀ t ∈ ν.support, D.valid t.state o ∧ C.rep t.seed t.state (t.data.comap f))
    (hprep : ∀ t ∈ ν.support,
      ExecCodeDist w prep t.data (μ_prep t) (T_prep t) ∧
      T_prep t ≤ B_prep ∧
      ∀ x' ∈ (μ_prep t).support,
        (x'.comap f).Bounded w ∧
        (∀ i, P.input i = false → x'.regs (f i) = t.data.regs (f i)) ∧
        (∀ a ∈ (Block.mk base C.space).footprint, x'.mem a = t.data.mem a) ∧
        C.argMatch o (x'.comap f).regs)
    (hsingle : C.singleState → ∃ s, ∀ t ∈ ν.support, t.state = s := by intro h; cases h) :
    ∃ (μ_call : CoupledState C.Seed D.State r_caller → PMF (CoupledState C.Seed D.State r_caller))
      (T_call : CoupledState C.Seed D.State r_caller → ℝ≥0∞),
      (∀ t ∈ ν.support,
        ExecCodeDist w (.seq prep (P.code.rename f)) t.data
          ((μ_call t).map CoupledState.data) (T_call t) ∧
        ∀ q ∈ (μ_call t).support,
          ∃ a : D.Result o,
            D.step t.state o q.state a ∧
            C.decode o (q.data.comap f).regs = some a ∧
            C.rep q.seed q.state (q.data.comap f) ∧
            ∃ x' ∈ (μ_prep t).support,
              Modifies (Block.mk base C.space).footprint x'.mem q.data.mem ∧
              ∀ j ∉ Set.range f, q.data.regs j = x'.regs j) ∧
      (∀ θ', ((ν.bind μ_call).map CoupledState.seed) θ' ≤ C.seedSlack * C.seedLaw θ') ∧
      (∑' t, ν t * (T_call t + ∑' q, μ_call t q * (C.potential q.seed (q.data.comap f) : ℝ≥0∞))) ≤
        B_prep + ∑' t, ν t * ((C.charge t.state o : ℝ≥0∞) +
          (C.potential t.seed (t.data.comap f) : ℝ≥0∞)) := by
  let ν_prep := C.frameStateDist ν μ_prep
  have hsingle_prep : C.singleState → ∃ s, ∀ t' ∈ ν_prep.support, t'.state = s := fun hd =>
    let ⟨s, hs⟩ := hsingle hd
    ⟨s, fun _ ht' => by
      supp_cases ht' [ν_prep, frameStateDist] with ⟨t, ht, _, _, rfl⟩
      exact hs t ht⟩
  have hsupp_prep : ∀ t' ∈ ν_prep.support,
      D.valid t'.state o ∧ C.rep t'.seed t'.state (t'.data.comap f) ∧
        C.argMatch o (t'.data.comap f).regs := fun _ ht' => by
    supp_cases ht' [ν_prep, frameStateDist] with ⟨t, ht, x', hx', rfl⟩
    obtain ⟨_, _, hfr_x'⟩ := hprep t ht
    obtain ⟨hb', hreg, hmem, harg⟩ := hfr_x' x' hx'
    exact ⟨(hrep t ht).1,
      C.rep_supported (x := t.data.comap f) (x' := x'.comap f) hreg hmem hb' (hrep t ht).2, harg⟩
  have hseed_prep : ∀ θ, (ν_prep.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw θ := by
    intro θ
    rw [C.frameStateDist_map_seed]
    exact hseed θ
  obtain ⟨μ_code, T_code, hcode, hseed_code, hamort_code⟩ :=
    C.code_rename hf o ν_prep hseed_prep hsupp_prep hsingle_prep
  let μ_call : CoupledState C.Seed D.State r_caller → PMF (CoupledState C.Seed D.State r_caller) :=
    fun t => (μ_prep t).bind fun x' => μ_code ⟨t.seed, t.state, x'⟩
  let T_call : CoupledState C.Seed D.State r_caller → ℝ≥0∞ :=
    fun t => T_prep t + ∑' x', μ_prep t x' * T_code ⟨t.seed, t.state, x'⟩
  have hmem_prep {t x'} (ht : t ∈ ν.support) (hx' : x' ∈ (μ_prep t).support) :
      ⟨t.seed, t.state, x'⟩ ∈ ν_prep.support :=
    (PMF.mem_support_bind_iff _ _ _).mpr ⟨t, ht, (PMF.mem_support_map_iff _ _ _).mpr ⟨x', hx', rfl⟩⟩
  refine ⟨μ_call, T_call, fun t ht => ?_, fun θ' => ?_, ?_⟩
  · obtain ⟨he_prep, _, _⟩ := hprep t ht
    have he_seq := he_prep.seq
      (μ₂ := fun x' => (μ_code ⟨t.seed, t.state, x'⟩).map CoupledState.data)
      (T₂ := fun x' => T_code ⟨t.seed, t.state, x'⟩)
      fun x' hx' => (hcode ⟨t.seed, t.state, x'⟩ (hmem_prep ht hx')).1
    refine ⟨he_seq.congr_dist (by simp only [μ_call, PMF.map_bind]) le_rfl, fun q hq => ?_⟩
    supp_cases hq [μ_call] with ⟨x', hx', hq_code⟩
    obtain ⟨a, hstep_a, hdec, hrep', hmod, hregs⟩ :=
      (hcode ⟨t.seed, t.state, x'⟩ (hmem_prep ht hx')).2 q hq_code
    exact ⟨a, hstep_a, hdec, hrep', x', hx', hmod, hregs⟩
  · have hbind_eq : ν.bind μ_call = ν_prep.bind μ_code := by
      simp only [ν_prep, frameStateDist, μ_call, PMF.bind_bind, PMF.bind_map]
      rfl
    rw [hbind_eq]
    exact hseed_code θ'
  · have hpot_prep :
        (∑' t', ν_prep t' * ((C.charge t'.state o : ℝ≥0∞) +
            (C.potential t'.seed (t'.data.comap f) : ℝ≥0∞))) =
          ∑' t, ν t * ((C.charge t.state o : ℝ≥0∞) +
            (C.potential t.seed (t.data.comap f) : ℝ≥0∞)) := by
      simp only [ν_prep, frameStateDist, Cslib.Probability.PMF.tsum_bind_mul,
        Cslib.Probability.PMF.tsum_map_mul]
      refine Cslib.Probability.PMF.tsum_mul_congr_support ν fun t ht =>
        Cslib.Probability.PMF.tsum_mul_eq_const_of_support (μ_prep t) fun x' hx' => ?_
      obtain ⟨_, _, hfr_x'⟩ := hprep t ht
      obtain ⟨_, hreg, hmem, _⟩ := hfr_x' x' hx'
      rw [C.potential_supported (x := t.data.comap f) (x' := x'.comap f) hreg hmem (hrep t ht).2]
    have hdecomp :
        (∑' t, ν t * (T_call t + ∑' q, μ_call t q * (C.potential q.seed (q.data.comap f) : ℝ≥0∞))) =
          (∑' t, ν t * T_prep t) +
            ∑' t', ν_prep t' *
              (T_code t' + ∑' q, μ_code t' q * (C.potential q.seed (q.data.comap f) : ℝ≥0∞)) := by
      have hmul (t : CoupledState C.Seed D.State r_caller) :
          ν t * (T_call t + ∑' q, μ_call t q * (C.potential q.seed (q.data.comap f) : ℝ≥0∞)) =
            ν t * T_prep t + ν t * ∑' x', μ_prep t x' *
              (T_code ⟨t.seed, t.state, x'⟩ +
                ∑' q, μ_code ⟨t.seed, t.state, x'⟩ q *
                  (C.potential q.seed (q.data.comap f) : ℝ≥0∞)) := by
        simp only [T_call, μ_call, Cslib.Probability.PMF.tsum_bind_mul, add_assoc, mul_add,
          ← tsum_add]
      simp_rw [hmul, tsum_add, ν_prep, frameStateDist, Cslib.Probability.PMF.tsum_bind_mul,
        Cslib.Probability.PMF.tsum_map_mul]
    rw [hdecomp, ← hpot_prep]
    exact add_le_add
      (Cslib.Probability.PMF.tsum_mul_le_of_support ν fun t ht => by
        obtain ⟨_, hB, _⟩ := hprep t ht
        exact hB) hamort_code

/-- Execute `.seq prep (P.code.rename f)` inline for a functional specification
`[D.HasStepFn stepFn]` after a caller argument-preparation block `prep` that preserves persistent
DS registers and memory in `[base, base + C.space)`. -/
theorem call_rename_ofFn (C : StateTransitionImpl P D w base params s₀)
    {stepFn : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn]
    {f : Fin r_ds → Fin r_caller} (hf : f.Injective)
    {s : D.State} {prep : Code B r_caller} {B_prep : ℝ≥0∞}
    (o : D.Op) (ν : PMF (C.Seed × Data r_caller))
    {μ_prep : C.Seed × Data r_caller → PMF (Data r_caller)}
    {T_prep : C.Seed × Data r_caller → ℝ≥0∞}
    (hv : D.valid s o)
    (hseed : ∀ θ, (ν.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ)
    (hrep : ∀ p ∈ ν.support, C.rep p.1 s (p.2.comap f))
    (hprep : ∀ p ∈ ν.support,
      ExecCodeDist w prep p.2 (μ_prep p) (T_prep p) ∧
      T_prep p ≤ B_prep ∧
      ∀ x' ∈ (μ_prep p).support,
        (x'.comap f).Bounded w ∧
        (∀ i, P.input i = false → x'.regs (f i) = p.2.regs (f i)) ∧
        (∀ a ∈ (Block.mk base C.space).footprint, x'.mem a = p.2.mem a) ∧
        C.argMatch o (x'.comap f).regs) :
    ∃ (μ_call : C.Seed × Data r_caller → PMF (C.Seed × Data r_caller))
      (T_call : C.Seed × Data r_caller → ℝ≥0∞),
      (∀ p ∈ ν.support,
        ExecCodeDist w (.seq prep (P.code.rename f)) p.2 ((μ_call p).map Prod.snd) (T_call p) ∧
        ∀ q ∈ (μ_call p).support,
          C.decode o (q.2.comap f).regs = some (D.stepFn s o).2 ∧
          C.rep q.1 (D.stepFn s o).1 (q.2.comap f) ∧
          ∃ x' ∈ (μ_prep p).support,
            Modifies (Block.mk base C.space).footprint x'.mem q.2.mem ∧
            ∀ j ∉ Set.range f, q.2.regs j = x'.regs j) ∧
      (∀ θ', ((ν.bind μ_call).map Prod.fst) θ' ≤ C.seedSlack * C.seedLaw θ') ∧
      (∑' p, ν p * (T_call p + ∑' q, μ_call p q * (C.potential q.1 (q.2.comap f) : ℝ≥0∞))) ≤
        B_prep + (C.charge s o : ℝ≥0∞) + ∑' p, ν p * (C.potential p.1 (p.2.comap f) : ℝ≥0∞) := by
  let lift : C.Seed × Data r_caller → CoupledState C.Seed D.State r_caller := fun p => ⟨p.1, s, p.2⟩
  let ν_rel : PMF (CoupledState C.Seed D.State r_caller) := ν.map lift
  obtain ⟨μ_rel, T_rel, hcall_rel, hseed_rel', hamort_rel⟩ :=
    C.call_rename hf o ν_rel (fun θ => by rw [PMF.map_comp]; exact hseed θ)
      (fun _ ht => by supp_cases ht [ν_rel] with ⟨p, hp, rfl⟩; exact ⟨hv, hrep p hp⟩)
      (μ_prep := fun t => μ_prep (t.seed, t.data)) (T_prep := fun t => T_prep (t.seed, t.data))
      (fun _ ht => by supp_cases ht [ν_rel] with ⟨p, hp, rfl⟩; exact hprep p hp)
      (fun _ => ⟨s, fun _ ht => by supp_cases ht [ν_rel]; rfl⟩)
  rw [add_assoc B_prep]
  exact C.ofFn_of_lift (F := (B_prep + ·)) (Φ := fun q => (C.potential q.1 (q.2.comap f) : ℝ≥0∞))
    (fun p q a s' => C.decode o (q.2.comap f).regs = some a ∧ C.rep q.1 s' (q.2.comap f) ∧
      ∃ x' ∈ (μ_prep p).support, Modifies (Block.mk base C.space).footprint x'.mem q.2.mem ∧
        ∀ j ∉ Set.range f, q.2.regs j = x'.regs j)
    (fun p hp => hcall_rel _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨p, hp, rfl⟩))
    hseed_rel' hamort_rel

/-! ### Projection 6: End-to-end expected-amortized sequence telescope (`steps_expected_amortized`,
`seq_expected_amortized`, `steps_expected_amortized_ofFn`, `seq_expected_amortized_ofFn`) -/

/-- Deliver externally encoded arguments, preserving maintained memory and persistent registers.
This mathematical register replacement is not a charged native instruction sequence. -/
def prepare (C : StateTransitionImpl P D w base params s₀) (o : D.Op) (x : Data r_ds) : Data r_ds :=
  P.prepare C.encode o x

theorem prepare_bounded (C : StateTransitionImpl P D w base params s₀)
    {o : D.Op} {x : Data r_ds} (hx : x.Bounded w)
    (ho : ∀ i, P.input i = true → Fits w (C.encode o i)) :
    (C.prepare o x).Bounded w :=
  P.prepare_bounded C.encode hx ho

theorem prepare_regs_of_not_input (C : StateTransitionImpl P D w base params s₀)
    {i : Fin r_ds} (hi : P.input i = false) (o : D.Op) (x : Data r_ds) :
    (C.prepare o x).regs i = x.regs i :=
  P.prepare_regs_of_not_input C.encode hi o x

@[simp] theorem prepare_mem (C : StateTransitionImpl P D w base params s₀)
    (o : D.Op) (x : Data r_ds) : (C.prepare o x).mem = x.mem := rfl

theorem prepare_rep (C : StateTransitionImpl P D w base params s₀)
    {θ : C.Seed} {s : D.State} {o : D.Op} {x : Data r_ds}
    (hr : C.rep θ s x) (hv : D.valid s o) :
    C.rep θ s (C.prepare o x) :=
  C.rep_supported
    (fun _ hi => C.prepare_regs_of_not_input hi o x)
    (fun _ _ => rfl)
    (C.prepare_bounded (C.bounded hr) (C.arguments_fit _ hv))
    hr

theorem prepare_potential (C : StateTransitionImpl P D w base params s₀)
    {θ : C.Seed} {s : D.State} {o : D.Op} {x : Data r_ds}
    (hr : C.rep θ s x) :
    C.potential θ (C.prepare o x) = C.potential θ x :=
  C.potential_supported
    (fun _ hi => C.prepare_regs_of_not_input hi o x)
    (fun _ _ => rfl)
    hr

theorem prepare_argMatch (C : StateTransitionImpl P D w base params s₀) (o : D.Op) (x : Data r_ds) :
    C.argMatch o (C.prepare o x).regs :=
  C.encode_matches o x.regs

/-- Inductive multi-operation distributional execution relation for a randomized subroutine `C`
over a relational specification `D`.
`C.ExecSteps ops ν ν_final T_ops C_ops` witnesses that starting from coupled distribution
`ν : PMF (CoupledState C.Seed D.State r_ds)`, executing each operation `o` in `ops` by delivering
arguments via `C.prepare o` and running `P.code` under `ExecCodeDist` produces the
final coupled distribution `ν_final`, angelically witnesses a valid transition `D.step s o s' a` and
decoded observation `C.decode o q.data.regs = some a` at every step, modifies memory only within
`[base, base + C.space)`, incurs total expected operation body cost `T_ops`, and accumulates total
expected operation charge `C_ops`. -/
inductive ExecSteps (C : StateTransitionImpl P D w base params s₀) :
    List D.Op → PMF (CoupledState C.Seed D.State r_ds) →
      PMF (CoupledState C.Seed D.State r_ds) → ℝ≥0∞ → ℝ≥0∞ → Prop where
  | nil (ν : PMF (CoupledState C.Seed D.State r_ds)) :
      C.ExecSteps [] ν ν 0 0
  | cons {o : D.Op} {ops : List D.Op}
      {ν ν_final : PMF (CoupledState C.Seed D.State r_ds)}
      {μ_step : CoupledState C.Seed D.State r_ds → PMF (CoupledState C.Seed D.State r_ds)}
      {T_step : CoupledState C.Seed D.State r_ds → ℝ≥0∞} {T_rest C_rest : ℝ≥0∞} :
      (∀ t ∈ ν.support,
        ExecCodeDist w P.code (C.prepare o t.data)
          ((μ_step t).map CoupledState.data) (T_step t) ∧
        ∀ q ∈ (μ_step t).support,
          ∃ a : D.Result o,
            D.step t.state o q.state a ∧
            C.decode o q.data.regs = some a ∧
            C.rep q.seed q.state q.data ∧
            Modifies (Block.mk base C.space).footprint t.data.mem q.data.mem) →
      C.ExecSteps ops (ν.bind μ_step) ν_final T_rest C_rest →
      C.ExecSteps (o :: ops) ν ν_final
        ((∑' t, ν t * T_step t) + T_rest)
        ((∑' t, ν t * (C.charge t.state o : ℝ≥0∞)) + C_rest)

/-- **Multi-operation expected-amortized telescope (`steps_expected_amortized`).**
From any coupled state distribution `ν : PMF (CoupledState C.Seed D.State r_ds)` satisfying the
seed-marginal bound, `C.rep t.seed t.state t.data`, and demonic admissibility
`D.ValidOpSeq t.state ops` on `ν.support`, executing `ops : List D.Op` produces a final coupled
distribution `ν_final`, total expected operation step count `T_ops : ℝ≥0∞`, and total expected
operation charge `C_ops : ℝ≥0∞` witnessing `C.ExecSteps ops ν ν_final T_ops C_ops` and satisfying
the addition-only `ℝ≥0∞` telescope inequality
`T_ops + ∑' q, ν_final q * Φ(q) ≤ C_ops + ∑' t, ν t * Φ(t)`. -/
theorem steps_expected_amortized (C : StateTransitionImpl P D w base params s₀)
    (ops : List D.Op) (ν : PMF (CoupledState C.Seed D.State r_ds))
    (hv : ∀ t ∈ ν.support, D.ValidOpSeq t.state ops)
    (hseed : ∀ θ, (ν.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw θ)
    (hrep : ∀ t ∈ ν.support, C.rep t.seed t.state t.data)
    (hsingle : C.singleState → ∃ s, ∀ t ∈ ν.support, t.state = s := by intro h; cases h) :
    ∃ (ν_final : PMF (CoupledState C.Seed D.State r_ds)) (T_ops C_ops : ℝ≥0∞),
      C.ExecSteps ops ν ν_final T_ops C_ops ∧
      (∀ θ, (ν_final.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw θ) ∧
      (∀ t ∈ ν_final.support, C.rep t.seed t.state t.data) ∧
      T_ops + (∑' q, ν_final q * (C.potential q.seed q.data : ℝ≥0∞)) ≤
        C_ops + ∑' t, ν t * (C.potential t.seed t.data : ℝ≥0∞) :=
  SeedCoupled.steps_expected_amortized (CoupledState.repr C.Seed D.State r_ds)
    (.unconditional C.seedLaw C.seedSlack) C.rep C.potential C.ExecSteps C.singleState C.charge
    C.prepare (fun _ _ => True) (fun o x => C.argMatch o x.regs)
    (fun o t μ_t T_t =>
      ExecCodeDist w P.code t.data (μ_t.map CoupledState.data) T_t ∧
      ∀ q ∈ μ_t.support, ∃ a : D.Result o,
        D.step t.state o q.state a ∧ C.decode o q.data.regs = some a ∧
        C.rep q.seed q.state q.data ∧
        Modifies (Block.mk base C.space).footprint t.data.mem q.data.mem)
    (fun h q hq => let ⟨a, hst, _, hrep', _⟩ := h.2 q hq; ⟨a, hst, hrep'⟩)
    C.prepare_rep C.prepare_potential C.prepare_argMatch
    (fun o ν hsingle hseed hsupp =>
      C.step_exec o ν hsingle hseed fun t ht => let ⟨hv, hr, ha, _⟩ := hsupp t ht; ⟨hv, hr, ha⟩)
    .nil .cons ops ν
    (fun t ht => (SeedCoupled.validStepSeq_iff_validOpSeq D (fun _ _ => trivial) _ _).mpr
      (hv t ht))
    hseed hrep hsingle

/-- **End-to-end expected-amortized theorem from fresh initialization (`seq_expected_amortized`).**
Starting from zeroed `[base, base + C.space)`, `P.initFresh` followed by any demonically admissible
operation sequence `ops : List D.Op` (`D.ValidOpSeq s₀ ops`) has total expected instruction cost
`C.initTime + T_ops` bounded by `C.initTime + C.initPotential + C_ops`. -/
theorem seq_expected_amortized (C : StateTransitionImpl P D w base params s₀)
    {x : Data r_ds} (ops : List D.Op)
    (hx : x.Bounded w) (hfr : x.regs P.frontierReg = base)
    (hpar : ∀ j, x.regs (P.initParams j) = params j)
    (hz : ∀ a ∈ (Block.mk base C.space).footprint, x.mem a = 0)
    (hv : D.ValidOpSeq s₀ ops) :
    ∃ (ν₀ : PMF (C.Seed × Data r_ds))
      (ν_final : PMF (CoupledState C.Seed D.State r_ds)) (T_ops C_ops : ℝ≥0∞),
      ExecCodeDist w P.initFresh x (ν₀.map Prod.snd) C.initTime ∧
      C.ExecSteps ops (ν₀.map fun p => ⟨p.1, s₀, p.2⟩) ν_final T_ops C_ops ∧
      (∀ θ, (ν_final.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw θ) ∧
      (∀ t ∈ ν_final.support, C.rep t.seed t.state t.data) ∧
      C.initTime + T_ops + (∑' q, ν_final q * (C.potential q.seed q.data : ℝ≥0∞)) ≤
        C.initTime + (C.initPotential : ℝ≥0∞) + C_ops := by
  obtain ⟨ν₀, he_init, hseed₀, hsupp₀⟩ := C.initFresh_exec hx hfr hpar hz
  obtain ⟨_, ν_final, T_ops, C_ops, hex, hseed_f, hrep_f, hamort⟩ :=
    SeedCoupled.steps_expected_amortized_of_single (CoupledState.repr C.Seed D.State r_ds)
      (.unconditional C.seedLaw C.seedSlack) C.rep C.potential C.ExecSteps C.singleState ops ν₀
      hseed₀ (fun p hp => let ⟨_, hr, _, _⟩ := hsupp₀ p hp; hr)
      (fun ν_rel hs₀ hseed_r hrep_r hsingle_r =>
        C.steps_expected_amortized ops ν_rel
          (fun t ht => Eq.mpr (congrArg (D.ValidOpSeq · ops) (hs₀ t ht)) hv)
          hseed_r hrep_r hsingle_r)
  exact ⟨ν₀, ν_final, T_ops, C_ops, he_init, hex, hseed_f, hrep_f,
    SeedCoupled.init_amortized_le ν₀ (fun p => C.potential p.1 p.2)
      (fun p hp => let ⟨_, _, hpot, _⟩ := hsupp₀ p hp; hpot) hamort⟩

/-- Inductive multi-operation distributional execution relation for a randomized subroutine `C`
over a functional specification `[D.HasStepFn stepFn]`. -/
inductive ExecStepsOfFn (C : StateTransitionImpl P D w base params s₀)
    {stepFn : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn] :
    D.State → List D.Op → PMF (C.Seed × Data r_ds) → PMF (C.Seed × Data r_ds) → ℝ≥0∞ → Prop where
  | nil (s : D.State) (ν : PMF (C.Seed × Data r_ds)) :
      C.ExecStepsOfFn s [] ν ν 0
  | cons {s : D.State} {o : D.Op} {ops : List D.Op}
      {ν ν_final : PMF (C.Seed × Data r_ds)}
      {μ_step : C.Seed × Data r_ds → PMF (C.Seed × Data r_ds)}
      {T_step : C.Seed × Data r_ds → ℝ≥0∞} {T_rest : ℝ≥0∞} :
      (∀ p ∈ ν.support,
        ExecCodeDist w P.code (C.prepare o p.2)
          ((μ_step p).map Prod.snd) (T_step p) ∧
        ∀ q ∈ (μ_step p).support,
          C.decode o q.2.regs = some (D.stepFn s o).2 ∧
          C.rep q.1 (D.stepFn s o).1 q.2 ∧
          Modifies (Block.mk base C.space).footprint p.2.mem q.2.mem) →
      C.ExecStepsOfFn (D.stepFn s o).1 ops (ν.bind μ_step) ν_final T_rest →
      C.ExecStepsOfFn s (o :: ops) ν ν_final ((∑' p, ν p * T_step p) + T_rest)

/-- Project a relational `ExecSteps` derivation to `ExecStepsOfFn` when `[D.HasStepFn stepFn]`
and the initial coupled distribution is supported on a single abstract state `s`. -/
theorem ExecSteps.toOfFn {C : StateTransitionImpl P D w base params s₀}
    {stepFn : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn]
    {s : D.State} {ops : List D.Op}
    {ν_rel ν_final : PMF (CoupledState C.Seed D.State r_ds)} {T_ops C_ops : ℝ≥0∞}
    (hex : C.ExecSteps ops ν_rel ν_final T_ops C_ops)
    (hs : ∀ t ∈ ν_rel.support, t.state = s) :
    C.ExecStepsOfFn s ops
      (ν_rel.map fun t => (t.seed, t.data))
      (ν_final.map fun t => (t.seed, t.data)) T_ops ∧
    C_ops = (D.totalCost C.charge s ops : ℝ≥0∞) ∧
    (∀ q ∈ ν_final.support, q.state = (D.run s ops).1) := by
  induction hex generalizing s with
  | nil ν_rel => exact ⟨ExecStepsOfFn.nil s _, by simp, hs⟩
  | @cons o ops ν_rel ν_final μ_step T_step T_rest C_rest hstep _ ih =>
    obtain ⟨hs₁, hbind, hT, hC, hstep_det⟩ :=
      SeedCoupled.execSteps_toOfFn_step (CoupledState.repr C.Seed D.State r_ds)
        ν_rel μ_step T_step C.charge
        (fun x μ T => ExecCodeDist w P.code (C.prepare o x) μ T)
        (fun x q a s' =>
          C.decode o q.2.regs = some a ∧ C.rep q.1 s' q.2 ∧
          Modifies (Block.mk base C.space).footprint x.mem q.2.mem)
        hs fun t ht =>
          let ⟨he, hq⟩ := hstep t ht
          ⟨he, fun q hq_m =>
            let ⟨a, hst, hdec, hrep', hmod⟩ := hq q hq_m
            ⟨a, hst, hdec, hrep', hmod⟩⟩
    obtain ⟨hex_rest_det, hC_rest, hs_final⟩ := ih hs₁
    exact ⟨hT ▸ ExecStepsOfFn.cons hstep_det (hbind ▸ hex_rest_det),
      by simp only [hC, hC_rest, StateTransitionSpec.totalCost_cons, Nat.cast_add],
      fun q hq => by simpa only [StateTransitionSpec.run_cons] using hs_final q hq⟩

/-- **Multi-operation expected-amortized telescope for functional specifications
(`steps_expected_amortized_ofFn`).** -/
theorem steps_expected_amortized_ofFn (C : StateTransitionImpl P D w base params s₀)
    {stepFn : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn]
    {s : D.State} (ops : List D.Op) (ν : PMF (C.Seed × Data r_ds))
    (hv : D.ValidHistory s ops)
    (hseed : ∀ θ, (ν.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ)
    (hrep : ∀ p ∈ ν.support, C.rep p.1 s p.2) :
    ∃ (ν_final : PMF (C.Seed × Data r_ds)) (T_ops : ℝ≥0∞),
      C.ExecStepsOfFn s ops ν ν_final T_ops ∧
      (∀ θ, (ν_final.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
      (∀ p ∈ ν_final.support, C.rep p.1 (D.run s ops).1 p.2) ∧
      T_ops + (∑' q, ν_final q * (C.potential q.1 q.2 : ℝ≥0∞)) ≤
        (D.totalCost C.charge s ops : ℝ≥0∞) + ∑' p, ν p * (C.potential p.1 p.2 : ℝ≥0∞) :=
  SeedCoupled.steps_expected_amortized_ofFn (CoupledState.repr C.Seed D.State r_ds)
    (.unconditional C.seedLaw C.seedSlack) C.rep C.potential C.ExecSteps C.singleState C.charge
    C.ExecStepsOfFn ops ν hseed hrep
    (fun ν_rel hs₀ hseed_r hrep_r hsingle_r =>
      C.steps_expected_amortized ops ν_rel
        (fun t ht => Eq.mpr (congrArg (D.ValidOpSeq · ops) (hs₀ t ht))
          ((D.validOpSeq_iff_validHistory s ops).mpr hv))
        hseed_r hrep_r hsingle_r)
    (fun h hs => h.toOfFn hs)

/-- **End-to-end expected-amortized theorem from fresh initialization for functional specifications
(`seq_expected_amortized_ofFn`).** -/
theorem seq_expected_amortized_ofFn (C : StateTransitionImpl P D w base params s₀)
    {stepFn : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn]
    {x : Data r_ds} (ops : List D.Op)
    (hx : x.Bounded w) (hfr : x.regs P.frontierReg = base)
    (hpar : ∀ j, x.regs (P.initParams j) = params j)
    (hz : ∀ a ∈ (Block.mk base C.space).footprint, x.mem a = 0)
    (hv : D.ValidHistory s₀ ops) :
    ∃ (ν₀ ν_final : PMF (C.Seed × Data r_ds)) (T_ops : ℝ≥0∞),
      ExecCodeDist w P.initFresh x (ν₀.map Prod.snd) C.initTime ∧
      C.ExecStepsOfFn s₀ ops ν₀ ν_final T_ops ∧
      (∀ θ, (ν_final.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
      (∀ p ∈ ν_final.support, C.rep p.1 (D.run s₀ ops).1 p.2) ∧
      C.initTime + T_ops + (∑' q, ν_final q * (C.potential q.1 q.2 : ℝ≥0∞)) ≤
        C.initTime + (C.initPotential : ℝ≥0∞) + (D.totalCost C.charge s₀ ops : ℝ≥0∞) := by
  obtain ⟨ν₀, he_init, hseed₀, hsupp₀⟩ := C.initFresh_exec hx hfr hpar hz
  obtain ⟨ν_final, T_ops, hex, hseed_final, hrep_final, hamort⟩ :=
    C.steps_expected_amortized_ofFn ops ν₀ hv hseed₀ fun p hp =>
      let ⟨_, hr, _, _⟩ := hsupp₀ p hp; hr
  exact ⟨ν₀, ν_final, T_ops, he_init, hex, hseed_final, hrep_final,
    SeedCoupled.init_amortized_le ν₀ (fun p => C.potential p.1 p.2)
      (fun p hp => let ⟨_, _, hpot, _⟩ := hsupp₀ p hp; hpot) hamort⟩

end Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl

end
