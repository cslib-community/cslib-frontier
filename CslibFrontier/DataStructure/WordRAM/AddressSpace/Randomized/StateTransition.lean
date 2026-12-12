/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.CodeDist
public import CslibFrontier.Computability.WordRAM.AddressSpace.MapPort
public import CslibFrontier.DataStructure.StateTransition.SeedCoupled
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.StateTransition
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases

/-!
# Randomized Three-Address-Space Word RAM State-Transition Implementations

This module defines seed-coupled expected-amortized certificates
(`Randomized.StateTransitionImpl`) over `ThreeAddressSpaceSig (.readWrite resizeMode)`, unifying
fixed-capacity (`.fixed`) and resizable (`.full`) randomized data structures behind one definition.
Structured steps execute via `Cslib.WordRAM.AddressSpace.CodeExecDist` (projected onto final
`AddressSpaceStore ThreeAddressSpacePort` distributions through `CodeExecStore`), share
`Cslib.DataStructure.SeedCoupled` for coupling and telescoping, and compile to flat
`Cslib.WordRAM.AddressSpace.ExecProgramDist` via `CodeExecDist.toExecProgramDist`.

Because `seedLaw : D.State → PMF Seed` may depend on the abstract state, the seed-marginal
assumption and guarantee of `step_exec` (and of `steps_expected_amortized` and
`seq_expected_amortized`) apply whenever the coupled distribution is supported on a single abstract
state `s`. Functional certificates built via `ofFn` set `singleState := True` so every reachable
distribution stays concentrated on one state; relational certificates default to
`singleState := False`, where the state-conditional marginal constraint becomes vacuous once a step
splits mass across multiple abstract states.

Original infrastructure for tracking issue `#13293`, with `ResizableSuccinct` as the planned
initial adopter. The core `CslibFrontier.Computability.WordRAM.AddressSpace` hierarchy remains
independent of `StateTransitionSpec`.

## Main definitions

* `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.CodeExecStore`: store-marginal projection of
  `CodeExecDist` starting from zeroed registers `Data.init`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.StateTransitionImpl`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.StateTransitionImpl.ofFn`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.StateTransitionImpl.mapSimulates`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.StateTransitionImpl.toStandard`: seed-coupled
  randomized certificate (with state-indexed `seedLaw`, bounded `seedSlack`, and optional
  `singleState`), functional constructor for `[D.HasStepFn stepFn]` (backed by the public helper
  `StateTransitionImpl.lift_step_ofFn` because `ofFn` is a public `abbrev`), and basis simulation
  transport (including `Basis.exact` to `Basis.standard`).
* `Cslib.DataStructure.WordRAM.AddressSpace.StateTransitionImpl.toRandomized`: canonical embedding
  of deterministic certificates with `Seed := Unit` and `seedSlack := 1`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.StateTransitionImpl.ExecSteps`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.StateTransitionImpl.ExecProgramSteps`:
  structured (`CodeExecStore`) and flat (`ExecProgramDist`) multi-operation execution relations
  specializing `SeedCoupled.ExecSteps`.

## Main results

* `Cslib.DataStructure.WordRAM.AddressSpace.statePort_inj`,
  `Cslib.DataStructure.WordRAM.AddressSpace.embedStore_callStore`,
  `Cslib.DataStructure.WordRAM.AddressSpace.embedStore_state_eq`,
  `Cslib.DataStructure.WordRAM.AddressSpace.embedPeak_state`: single-port `.state` embedding
  lemmas for lifting single-address-space programs onto `callStore` and `threeAddressSpacePeak`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.CodeExecStore.of_codeExecPeak`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.CodeExecStore.mono_peak`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.CodeExecStore.mapSimulates`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.CodeExecStore.toExecProgramDist`:
  deterministic lifting, peak weakening, basis transport, and compilation to `ExecProgramDist`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.StateTransitionImpl`:
  `steps_expected_amortized` and `seq_expected_amortized` provide trajectory-relative
  expected-amortized sequence bounds reusing `SeedCoupled`, bounding post-initialization operation
  time separately from `C.initTime` so bounds remain non-vacuous when `C.initTime = ⊤`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.StateTransitionImpl`:
  `ExecSteps.toExecProgramSteps`, `seq_toExecProgramDist`, and `not_execProgramSteps_halt` compile
  to flat `ExecProgramDist` (bounding compiled operation time separately from `C.initTime + 1`) and
  reject a trivial `[.halt]` operation stub.

## References

* [CLRS2009] Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest, and Clifford Stein,
  *Introduction to Algorithms*, 3rd ed., MIT Press, 2009, Chapter 17.
* [MitzenmacherUpfal2017] Michael Mitzenmacher and Eli Upfal, *Probability and Computing*, 2nd ed.,
  Cambridge University Press, 2017, Section 2.1.
-/

public section

open scoped ENNReal

namespace Cslib.DataStructure.WordRAM.AddressSpace

open Cslib.WordRAM Cslib.WordRAM.AddressSpace

/-- Embedding `Unit` onto the persistent `.state` port of `ThreeAddressSpacePort` is injective. -/
theorem statePort_inj : Function.Injective (fun () => ThreeAddressSpacePort.state) :=
  fun () () _ => rfl

private theorem not_mem_stateRange_input :
    ThreeAddressSpacePort.input ∉ Set.range (fun () => ThreeAddressSpacePort.state) :=
  fun ⟨_, h⟩ => nomatch h

private theorem not_mem_stateRange_output :
    ThreeAddressSpacePort.output ∉ Set.range (fun () => ThreeAddressSpacePort.state) :=
  fun ⟨_, h⟩ => nomatch h

/-- Extending `callStore stBank inp w outLen` along `.state` with `st'` replaces the `.state` bank
with `st'` while preserving `.input` and `.output`. -/
theorem embedStore_callStore (st' stBank inp : WordRAM.AddressSpace) (w outLen : ℕ) :
    Function.extend (fun () => ThreeAddressSpacePort.state)
      (fun _ => st') (callStore stBank inp w outLen) =
      callStore st' inp w outLen := by
  funext p
  rcases p with ⟨⟩ | ⟨⟩ | ⟨⟩
  · exact statePort_inj.extend_apply _ _ ()
  · exact Function.extend_apply' _ _ _ not_mem_stateRange_input
  · exact Function.extend_apply' _ _ _ not_mem_stateRange_output

/-- Extending `callStore stBank inp w outLen` along `.state` with `⟨w, stBank.frontier, stBank.mem⟩`
leaves the three-address-space store unchanged when `stBank.width = w`. -/
theorem embedStore_state_eq {stBank inp : WordRAM.AddressSpace} {w outLen : ℕ}
    (hw : stBank.width = w) :
    Function.extend (fun () => ThreeAddressSpacePort.state)
      (fun _ => ⟨w, stBank.frontier, stBank.mem⟩) (callStore stBank inp w outLen) =
      callStore stBank inp w outLen := by
  cases stBank
  cases hw
  exact embedStore_callStore ..

/-- Embedding a single-port peak bound `L_peak` onto `.state` of `callStore stBank inp w outLen`
yields `threeAddressSpacePeak L_peak inp.frontier outLen`. -/
theorem embedPeak_state (stBank inp : WordRAM.AddressSpace) (w L_peak outLen : ℕ) :
    embedPeak (fun () => ThreeAddressSpacePort.state) (callStore stBank inp w outLen)
      (fun _ => L_peak) = threeAddressSpacePeak L_peak inp.frontier outLen := by
  funext p
  rcases p with ⟨⟩ | ⟨⟩ | ⟨⟩
  · exact embedPeak_apply_self statePort_inj _ _ ()
  · exact embedPeak_apply_not_mem _ _ _ not_mem_stateRange_input
  · exact embedPeak_apply_not_mem _ _ _ not_mem_stateRange_output

end Cslib.DataStructure.WordRAM.AddressSpace

namespace Cslib.DataStructure.WordRAM.AddressSpace.Randomized

open Cslib.WordRAM Cslib.WordRAM.AddressSpace Cslib.DataStructure
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.SeedCoupled (CoupledState)

universe u v z

/-! ## Store-projected `CodeExecDist` judgment -/

/-- Existential projection of a `CodeExecDist` derivation starting at `Data.init init` onto its
halting `AddressSpaceStore` marginal `μ`, discarding transient CPU registers. -/
@[expose] def CodeExecStore {resizeMode : ResizeMode} {B : Basis} {r : ℕ} (w : ℕ)
    (c : Code (ThreeAddressSpaceSig (.readWrite resizeMode)) B r)
    (init : AddressSpaceStore ThreeAddressSpacePort)
    (peakBound : ThreeAddressSpacePort → ℕ) (T : ℝ≥0∞)
    (μ : PMF (AddressSpaceStore ThreeAddressSpacePort)) : Prop :=
  ∃ μ_data : PMF (Data ThreeAddressSpacePort r),
    CodeExecDist w c (.init init) peakBound T μ_data ∧
    μ_data.map Data.addressSpaces = μ

namespace CodeExecStore

variable {resizeMode : ResizeMode} {B B' : Basis} {r w : ℕ}
  {c : Code (ThreeAddressSpaceSig (.readWrite resizeMode)) B r}
  {init : AddressSpaceStore ThreeAddressSpacePort}
  {peakBound peak₁ peak₂ : ThreeAddressSpacePort → ℕ} {T : ℝ≥0∞}
  {μ : PMF (AddressSpaceStore ThreeAddressSpacePort)}

/-- Lift a deterministic `CodeExecPeak` derivation with pinned exit state `y` into `CodeExecStore`.
-/
theorem of_codeExecPeak {y : Data ThreeAddressSpacePort r} {n : ℕ}
    (h : CodeExecPeak w c (.init init) (fun z peak => z = y ∧ ∀ p, peak p ≤ peakBound p) n) :
    CodeExecStore w c init peakBound n (PMF.pure y.addressSpaces) :=
  ⟨PMF.pure y, .of_codeExecPeak h, PMF.pure_map Data.addressSpaces y⟩

/-- Enlarge the pointwise per-port peak-frontier bound in `CodeExecStore`. -/
theorem mono_peak (h : CodeExecStore w c init peak₁ T μ) (hp : ∀ p, peak₁ p ≤ peak₂ p) :
    CodeExecStore w c init peak₂ T μ :=
  let ⟨μ_data, hd, hmap⟩ := h
  ⟨μ_data, hd.mono_peak hp, hmap⟩

/-- Transport `CodeExecStore` along a defined-evaluation basis simulation `φ`. -/
theorem mapSimulates (φ : B.Simulates B') (h : CodeExecStore w c init peakBound T μ) :
    CodeExecStore w (c.mapSimulates φ) init peakBound T μ :=
  let ⟨μ_data, hd, hmap⟩ := h
  ⟨μ_data, hd.mapSimulates φ, hmap⟩

/-- Compile a structured `CodeExecStore` judgment via `Code.program` to flat `ExecProgramDist`,
charging `+ 1` step for the trailing `Instr.halt`. -/
theorem toExecProgramDist (h : CodeExecStore w c init peakBound T μ) :
    ExecProgramDist w c.program ⟨0, .init init⟩ peakBound (T + 1) μ :=
  let ⟨_, hd, hmap⟩ := h
  hmap ▸ hd.toExecProgramDist

end CodeExecStore

/-! ## Randomized seed-coupled `StateTransitionImpl` -/

/-- Seed-coupled expected-amortized certificate for `P : DSCode resizeMode B r` realizing
`D : StateTransitionSpec` at CPU register width `w`, persistent `.state` cell width `stateWidth`,
and initial abstract state `s₀`. -/
structure StateTransitionImpl {resizeMode : ResizeMode} {B : Basis} {r : ℕ}
    (P : DSCode resizeMode B r) (D : StateTransitionSpec.{u, v, z})
    (w stateWidth : ℕ) (s₀ : D.State) : Type (max u v z 1) where
  /-- Latent random seed type (such as hash-function keys or random coins). -/
  Seed : Type
  /-- Reference seed distribution indexed by the abstract specification state. -/
  seedLaw : D.State → PMF Seed
  /-- Pointwise multiplicative density slack relative to `seedLaw s`. -/
  seedSlack : ℝ≥0∞ := 1
  /-- The multiplicative seed-marginal slack is finite. -/
  seedSlack_ne_top : seedSlack ≠ ⊤
  /-- Resting post-operation `.state` frontier bound `st.frontier ≤ spaceBound s`. -/
  spaceBound : D.State → ℕ
  /-- Peak intermediate `.state` frontier bound visited while executing `o` from `s`. -/
  peakSpaceBound : D.State → D.Op → ℕ
  /-- Initial zero-filled `.state` frontier passed to `P.initCode`. -/
  initFrontier : ℕ := 0
  /-- Peak intermediate `.state` frontier bound visited while executing `P.initCode`. -/
  initPeak : ℕ := spaceBound s₀
  /-- Worst-case expected instruction bound for `P.initCode` (excluding trailing `Instr.halt`). -/
  initTime : ℝ≥0∞
  /-- Upper bound on initial concrete potential after initialization (`0` when unamortized). -/
  initPotential : ℕ := 0
  /-- Amortized instruction charge per operation (excluding trailing `Instr.halt`). -/
  charge : D.State → D.Op → ℕ
  /-- Representation invariant coupling latent seed, abstract state, and persistent `.state`. -/
  rep : Seed → D.State → WordRAM.AddressSpace → Prop
  /-- Nonnegative concrete potential on `(seed, state)` (`0` when worst-case expected). -/
  potential : Seed → WordRAM.AddressSpace → ℕ := fun _ _ => 0
  /-- Cell bit-width of the fresh zero-filled `.output` address space (defaults to `w`; set a
  `w`-independent width when using `¬P.ReadsWidth` if code may emit `Op.addressSpaceWidth`). -/
  outWidth : ℕ := w
  /-- Read-only `.input` address space supplied to `P.initCode`. -/
  initInput : WordRAM.AddressSpace
  /-- Frontier of the fresh zero-filled `.output` address space supplied to `P.initCode`. -/
  initOutLen : ℕ := 0
  /-- Read-only `.input` address space encoding operation `o`. -/
  encodeOp : D.Op → WordRAM.AddressSpace
  /-- Frontier of the fresh zero-filled `.output` address space allocated for operation `o`. -/
  outLen : D.Op → ℕ
  /-- Decoder extracting the typed result of operation `o` from the halting `.output` bank. -/
  decodeOp : (o : D.Op) → WordRAM.AddressSpace → Option (D.Result o)
  /-- The initialization `.input` address space is bounded. -/
  initInput_bounded : initInput.Bounded
  /-- Every admissible operation's encoded `.input` address space is bounded. -/
  encodeOp_bounded : ∀ {s} (o : D.Op), D.valid s o → (encodeOp o).Bounded
  /-- Represented `.state` banks are bounded and retain cell bit-width `stateWidth`. -/
  bounded : ∀ {θ s st}, rep θ s st → st.Bounded ∧ st.width = stateWidth
  /-- Represented `.state` banks satisfy the resting frontier bound `spaceBound s`. -/
  frontier_le : ∀ {θ s st}, rep θ s st → st.frontier ≤ spaceBound s
  /-- Distributional execution of `P.initCode` from zeroed registers when `Fits w initPeak`. -/
  init_exec : Fits w initPeak →
    ∃ ν₀ : PMF (Seed × AddressSpaceStore ThreeAddressSpacePort),
      CodeExecStore w P.initCode
        (callStore (zeroAddressSpace stateWidth initFrontier) initInput outWidth initOutLen)
        (threeAddressSpacePeak initPeak initInput.frontier initOutLen)
        initTime (ν₀.map Prod.snd) ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ seedSlack * seedLaw s₀ θ) ∧
      ∀ p ∈ ν₀.support,
        rep p.1 s₀ (p.2 .state) ∧ potential p.1 (p.2 .state) ≤ initPotential
  /-- Optional single-state concentration flag (`True` for functional specs built via `ofFn`).
  When `False`, distributions spread across several abstract states receive no seed-marginal bound
  from the state-conditional constraint in `step_exec`. -/
  singleState : Prop := False
  /-- Coupled one-step execution of `P.opCode` on operation `o` from a distribution `ν` over the
  persistent `.state` bank alone (preventing dependence on prior `.input` or `.output` banks). -/
  step_exec : ∀ (o : D.Op) (ν : PMF (CoupledState Seed D.State WordRAM.AddressSpace)),
    (singleState → ∃ s, ∀ t ∈ ν.support, t.state = s) →
    (∀ s, (∀ t ∈ ν.support, t.state = s) →
      ∀ θ, (ν.map CoupledState.seed) θ ≤ seedSlack * seedLaw s θ) →
    (∀ t ∈ ν.support,
      D.valid t.state o ∧ rep t.seed t.state t.data ∧ Fits w (peakSpaceBound t.state o)) →
    ∃ (μ_step : CoupledState Seed D.State WordRAM.AddressSpace →
        PMF (CoupledState Seed D.State (AddressSpaceStore ThreeAddressSpacePort)))
      (T_step : CoupledState Seed D.State WordRAM.AddressSpace → ℝ≥0∞),
      (∀ t ∈ ν.support,
        CodeExecStore w P.opCode
          (callStore t.data (encodeOp o) outWidth (outLen o))
          (threeAddressSpacePeak (peakSpaceBound t.state o) (encodeOp o).frontier (outLen o))
          (T_step t) ((μ_step t).map CoupledState.data) ∧
        ∀ q ∈ (μ_step t).support, ∃ a : D.Result o,
          D.step t.state o q.state a ∧
          decodeOp o (q.data .output) = some a ∧
          rep q.seed q.state (q.data .state)) ∧
      (∀ s', (∀ q ∈ (ν.bind μ_step).support, q.state = s') →
        ∀ θ', ((ν.bind μ_step).map CoupledState.seed) θ' ≤ seedSlack * seedLaw s' θ') ∧
      (singleState → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
      (∑' t, ν t * (T_step t + ∑' q, μ_step t q * (potential q.seed (q.data .state) : ℝ≥0∞))) ≤
        ∑' t, ν t * ((charge t.state o : ℝ≥0∞) + (potential t.seed t.data : ℝ≥0∞))

end Cslib.DataStructure.WordRAM.AddressSpace.Randomized

/-! ## Deterministic-to-randomized embedding (`toRandomized`) -/

namespace Cslib.DataStructure.WordRAM.AddressSpace.StateTransitionImpl

open Cslib.WordRAM Cslib.WordRAM.AddressSpace
open Cslib.DataStructure.SeedCoupled (CoupledState)

universe u v z

variable {resizeMode : ResizeMode} {B : Basis} {r w stateWidth : ℕ}
  {P : DSCode resizeMode B r} {D : StateTransitionSpec.{u, v, z}} {s₀ : D.State}

private theorem toRandomized_init_exec (C : StateTransitionImpl P D w stateWidth s₀)
    (hfit : Fits w C.initPeak) :
    ∃ ν₀ : PMF (Unit × AddressSpaceStore ThreeAddressSpacePort),
      Randomized.CodeExecStore w P.initCode
        (callStore (zeroAddressSpace stateWidth C.initFrontier) C.initInput C.outWidth C.initOutLen)
        (threeAddressSpacePeak C.initPeak C.initInput.frontier C.initOutLen)
        (C.initTime : ℝ≥0∞) (ν₀.map Prod.snd) ∧
      (∀ θ : Unit, (ν₀.map Prod.fst) θ ≤ 1 * PMF.pure () θ) ∧
      ∀ p ∈ ν₀.support, C.rep s₀ (p.2 .state) ∧ C.potential (p.2 .state) ≤ C.initPotential := by
  obtain ⟨y, he, hrep, hpot⟩ := C.init_exec hfit
  refine ⟨PMF.pure ((), y.addressSpaces), ?_, fun θ => ?_, fun p hp => ?_⟩
  · simpa only [PMF.pure_map] using Randomized.CodeExecStore.of_codeExecPeak he
  · cases θ
    simp only [PMF.pure_map, PMF.pure_apply_self, mul_one, le_refl]
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp
    exact ⟨hrep, hpot⟩

private theorem toRandomized_step_exec (C : StateTransitionImpl P D w stateWidth s₀)
    (o : D.Op) (ν : PMF (CoupledState Unit D.State WordRAM.AddressSpace))
    (hsupp : ∀ t ∈ ν.support,
      D.valid t.state o ∧ C.rep t.state t.data ∧ Fits w (C.peakSpaceBound t.state o)) :
    ∃ (μ_step : CoupledState Unit D.State WordRAM.AddressSpace →
        PMF (CoupledState Unit D.State (AddressSpaceStore ThreeAddressSpacePort)))
      (T_step : CoupledState Unit D.State WordRAM.AddressSpace → ℝ≥0∞),
      (∀ t ∈ ν.support,
        Randomized.CodeExecStore w P.opCode
          (callStore t.data (C.encodeOp o) C.outWidth (C.outLen o))
          (threeAddressSpacePeak (C.peakSpaceBound t.state o) (C.encodeOp o).frontier (C.outLen o))
          (T_step t) ((μ_step t).map CoupledState.data) ∧
        ∀ q ∈ (μ_step t).support, ∃ a : D.Result o,
          D.step t.state o q.state a ∧
          C.decodeOp o (q.data .output) = some a ∧
          C.rep q.state (q.data .state)) ∧
      (∀ s', (∀ q ∈ (ν.bind μ_step).support, q.state = s') →
        ∀ θ' : Unit, ((ν.bind μ_step).map CoupledState.seed) θ' ≤ 1 * PMF.pure () θ') ∧
      (False → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
      (∑' t, ν t * (T_step t + ∑' q, μ_step t q * (C.potential (q.data .state) : ℝ≥0∞))) ≤
        ∑' t, ν t * ((C.charge t.state o : ℝ≥0∞) + (C.potential t.data : ℝ≥0∞)) := by
  classical
  obtain ⟨t₀, ht₀⟩ := ν.support_nonempty
  obtain ⟨hv₀, hrep₀, hfit₀⟩ := hsupp t₀ ht₀
  obtain ⟨y₀, s'₀, _, _, _, _, _, _, _⟩ := C.step_exec o hrep₀ hv₀ hfit₀
  have hwit (t : CoupledState Unit D.State WordRAM.AddressSpace) :
      ∃ (q : CoupledState Unit D.State (AddressSpaceStore ThreeAddressSpacePort)) (n : ℕ),
        t ∈ ν.support → ∃ a : D.Result o,
          Randomized.CodeExecStore w P.opCode (C.opStore o t.data) (C.opPeakBound t.state o) n
            (PMF.pure q.data) ∧
          D.step t.state o q.state a ∧ C.decodeOp o (q.data .output) = some a ∧
          C.rep q.state (q.data .state) ∧
          n + C.potential (q.data .state) ≤ C.charge t.state o + C.potential t.data := by
    by_cases ht : t ∈ ν.support
    · obtain ⟨hv, hrep, hfit⟩ := hsupp t ht
      obtain ⟨y, s', a, n, he, hst, hdec, hrep', hpot⟩ := C.step_exec o hrep hv hfit
      exact ⟨⟨(), s', y.addressSpaces⟩, n, fun _ =>
        ⟨a, Randomized.CodeExecStore.of_codeExecPeak he, hst, hdec, hrep', hpot⟩⟩
    · exact ⟨⟨(), s'₀, y₀.addressSpaces⟩, 0, fun h => absurd h ht⟩
  choose q n hspec using hwit
  refine ⟨fun t => PMF.pure (q t), fun t => (n t : ℝ≥0∞), fun t ht => ?_,
    fun _ _ θ => by
      cases θ
      exact (PMF.coe_le_one _ _).trans (by simp),
    nofun, Cslib.Probability.PMF.tsum_mul_mono_support ν fun t ht => ?_⟩
  · obtain ⟨a, he, hst, hdec, hrep', _⟩ := hspec t ht
    exact ⟨by simpa only [PMF.pure_map, opStore, opPeakBound] using he, fun r hr =>
      (PMF.mem_support_pure_iff _ _).mp hr ▸ ⟨a, hst, hdec, hrep'⟩⟩
  · obtain ⟨_, _, _, _, _, hpot⟩ := hspec t ht
    dsimp only
    rw [Cslib.Probability.PMF.tsum_pure_mul]
    exact_mod_cast hpot

/-- Canonical embedding of a deterministic `AddressSpace.StateTransitionImpl` into
`Randomized.StateTransitionImpl` with `Seed := Unit`, `seedLaw := fun _ => PMF.pure ()`, and
`seedSlack := 1`. -/
@[expose] noncomputable def toRandomized (C : StateTransitionImpl P D w stateWidth s₀) :
    Randomized.StateTransitionImpl P D w stateWidth s₀ where
  Seed := Unit
  seedLaw _ := PMF.pure ()
  seedSlack := 1
  seedSlack_ne_top := ENNReal.one_ne_top
  spaceBound := C.spaceBound
  peakSpaceBound := C.peakSpaceBound
  initFrontier := C.initFrontier
  initPeak := C.initPeak
  initTime := C.initTime
  initPotential := C.initPotential
  charge := C.charge
  rep _ s st := C.rep s st
  potential _ st := C.potential st
  outWidth := C.outWidth
  initInput := C.initInput
  initOutLen := C.initOutLen
  encodeOp := C.encodeOp
  outLen := C.outLen
  decodeOp := C.decodeOp
  initInput_bounded := C.initInput_bounded
  encodeOp_bounded := C.encodeOp_bounded
  bounded := C.bounded
  frontier_le := C.frontier_le
  init_exec hfit := by exact C.toRandomized_init_exec hfit
  step_exec o ν _ _ hsupp := by exact C.toRandomized_step_exec o ν hsupp

end Cslib.DataStructure.WordRAM.AddressSpace.StateTransitionImpl

/-! ## `ofFn`, basis transport, sequence theorems, and flat compilation -/

namespace Cslib.DataStructure.WordRAM.AddressSpace.Randomized.StateTransitionImpl

open Cslib.WordRAM Cslib.WordRAM.AddressSpace Cslib.DataStructure
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.SeedCoupled (CoupledState)

universe u v z

variable {resizeMode : ResizeMode} {B B' : Basis} {r w stateWidth : ℕ}
  {P : DSCode resizeMode B r} {D : StateTransitionSpec.{u, v, z}} {s₀ : D.State}

/-- Initial three-address-space store passed to `P.initCode`. -/
@[expose] def initStore (C : StateTransitionImpl P D w stateWidth s₀) :
    AddressSpaceStore ThreeAddressSpacePort :=
  callStore (zeroAddressSpace stateWidth C.initFrontier) C.initInput C.outWidth C.initOutLen

/-- Per-port peak-frontier bound enforced during `P.initCode`. -/
@[expose] def initPeakBound (C : StateTransitionImpl P D w stateWidth s₀) :
    ThreeAddressSpacePort → ℕ :=
  threeAddressSpacePeak C.initPeak C.initInput.frontier C.initOutLen

/-- Three-address-space store passed to `P.opCode` for operation `o` from persistent state `st`. -/
@[expose] def opStore (C : StateTransitionImpl P D w stateWidth s₀) (o : D.Op)
    (st : WordRAM.AddressSpace) : AddressSpaceStore ThreeAddressSpacePort :=
  callStore st (C.encodeOp o) C.outWidth (C.outLen o)

/-- Per-port peak-frontier bound enforced during `P.opCode` for operation `o` from state `s`. -/
@[expose] def opPeakBound (C : StateTransitionImpl P D w stateWidth s₀) (s : D.State)
    (o : D.Op) : ThreeAddressSpacePort → ℕ :=
  threeAddressSpacePeak (C.peakSpaceBound s o) (C.encodeOp o).frontier (C.outLen o)

/-- Lift a single-state functional `step_exec` proof under `[D.HasStepFn stepFn]` to the relational
three-address-space `step_exec` obligation with `singleState := True`. -/
theorem lift_step_ofFn {stepFn : (s : D.State) → (o : D.Op) → D.State × D.Result o}
    [D.HasStepFn stepFn] {Seed : Type} {seedLaw : D.State → PMF Seed} {seedSlack : ℝ≥0∞}
    {peakSpaceBound : D.State → D.Op → ℕ} {charge : D.State → D.Op → ℕ}
    {rep : Seed → D.State → WordRAM.AddressSpace → Prop}
    {potential : Seed → WordRAM.AddressSpace → ℕ} {outWidth : ℕ}
    {encodeOp : D.Op → WordRAM.AddressSpace} {outLen : D.Op → ℕ}
    {decodeOp : (o : D.Op) → WordRAM.AddressSpace → Option (D.Result o)}
    (o : D.Op) (ν : PMF (CoupledState Seed D.State WordRAM.AddressSpace))
    (hsingle : SeedCoupled.SingleStateSupport CoupledState.state True ν)
    (hseed : (SeedCoupled.SeedConstraint.stateConditional seedLaw seedSlack).Holds
      CoupledState.seed CoupledState.state ν)
    (hsupp : ∀ t ∈ ν.support,
      D.valid t.state o ∧ rep t.seed t.state t.data ∧ Fits w (peakSpaceBound t.state o))
    (step_exec : ∀ {s : D.State} (ν_det : PMF (Seed × WordRAM.AddressSpace)),
      D.valid s o → Fits w (peakSpaceBound s o) →
      (∀ θ, (ν_det.map Prod.fst) θ ≤ seedSlack * seedLaw s θ) →
      (∀ p ∈ ν_det.support, rep p.1 s p.2) →
      ∃ (μ_det : Seed × WordRAM.AddressSpace →
          PMF (Seed × AddressSpaceStore ThreeAddressSpacePort))
        (T_det : Seed × WordRAM.AddressSpace → ℝ≥0∞),
        (∀ p ∈ ν_det.support,
          CodeExecStore w P.opCode (callStore p.2 (encodeOp o) outWidth (outLen o))
            (threeAddressSpacePeak (peakSpaceBound s o) (encodeOp o).frontier (outLen o))
            (T_det p) ((μ_det p).map Prod.snd) ∧
          ∀ q ∈ (μ_det p).support,
            decodeOp o (q.2 .output) = some (D.stepFn s o).2 ∧
            rep q.1 (D.stepFn s o).1 (q.2 .state)) ∧
        (∀ θ', ((ν_det.bind μ_det).map Prod.fst) θ' ≤ seedSlack * seedLaw (D.stepFn s o).1 θ') ∧
        (∑' p, ν_det p * (T_det p + ∑' q, μ_det p q * (potential q.1 (q.2 .state) : ℝ≥0∞))) ≤
          (charge s o : ℝ≥0∞) + ∑' p, ν_det p * (potential p.1 p.2 : ℝ≥0∞)) :
    ∃ (μ_step : CoupledState Seed D.State WordRAM.AddressSpace →
        PMF (CoupledState Seed D.State (AddressSpaceStore ThreeAddressSpacePort)))
      (T_step : CoupledState Seed D.State WordRAM.AddressSpace → ℝ≥0∞),
      (∀ t ∈ ν.support,
        CodeExecStore w P.opCode (callStore t.data (encodeOp o) outWidth (outLen o))
          (threeAddressSpacePeak (peakSpaceBound t.state o) (encodeOp o).frontier (outLen o))
          (T_step t) ((μ_step t).map CoupledState.data) ∧
        ∀ q ∈ (μ_step t).support, ∃ a : D.Result o,
          D.step t.state o q.state a ∧
          decodeOp o (q.data .output) = some a ∧
          rep q.seed q.state (q.data .state)) ∧
      (∀ s', (∀ q ∈ (ν.bind μ_step).support, q.state = s') →
        ∀ θ', ((ν.bind μ_step).map CoupledState.seed) θ' ≤ seedSlack * seedLaw s' θ') ∧
      (True → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
      (∑' t, ν t * (T_step t + ∑' q, μ_step t q * (potential q.seed (q.data .state) : ℝ≥0∞))) ≤
        ∑' t, ν t * ((charge t.state o : ℝ≥0∞) + (potential t.seed t.data : ℝ≥0∞)) := by
  obtain ⟨s, hs⟩ := hsingle trivial
  obtain ⟨t₀, ht₀⟩ := ν.support_nonempty
  obtain ⟨hv₀, _, hfit₀⟩ := hsupp t₀ ht₀
  obtain ⟨μ_det, T_det, hstep_det, hseed_det', hamort_det⟩ :=
    step_exec (ν.map CoupledState.proj) (hs t₀ ht₀ ▸ hv₀) (hs t₀ ht₀ ▸ hfit₀)
      (fun θ => by
        rw [PMF.map_comp]
        exact hseed s hs θ)
      (fun _ hp => by
        supp_cases hp with ⟨t, ht, heq⟩
        obtain ⟨_, hrep, _⟩ := hsupp t ht
        exact heq ▸ hs t ht ▸ hrep)
  let liftOut (q : Seed × AddressSpaceStore ThreeAddressSpacePort) :
      CoupledState Seed D.State (AddressSpaceStore ThreeAddressSpacePort) :=
    ⟨q.1, (D.stepFn s o).1, q.2⟩
  let μ_step (t : CoupledState Seed D.State WordRAM.AddressSpace) :=
    (μ_det t.proj).map liftOut
  have hstate_post : ∀ q ∈ (ν.bind μ_step).support, q.state = (D.stepFn s o).1 := by
    intro _ hq
    dsimp only [μ_step] at hq
    supp_cases hq
    rfl
  refine ⟨μ_step, fun t => T_det t.proj, fun t ht => ?_,
    fun s' hs' θ' => by
      obtain ⟨q₀, hq₀⟩ := (ν.bind μ_step).support_nonempty
      rw [← hs' q₀ hq₀, hstate_post q₀ hq₀, SeedCoupled.map_bind_map_eq ν CoupledState.proj
        μ_det (fun _ => liftOut) CoupledState.seed Prod.fst fun _ _ => rfl]
      exact hseed_det' θ',
    fun _ => ⟨_, hstate_post⟩, ?_⟩
  · obtain ⟨he, hq⟩ := hstep_det t.proj ((PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩)
    refine ⟨by rwa [hs t ht, PMF.map_comp], fun _ hq' => ?_⟩
    obtain ⟨q, hqm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq'
    obtain ⟨hdec, hrep'⟩ := hq q hqm
    exact ⟨(D.stepFn s o).2, (hs t ht).symm ▸ D.step_stepFn s o, hdec, hrep'⟩
  · rw [SeedCoupled.tsum_bind_map_amortized ν CoupledState.proj μ_det (fun _ => liftOut) T_det
      (fun t => T_det t.proj) (fun q => (potential q.1 (q.2 .state) : ℝ≥0∞))
      (fun q => (potential q.seed (q.data .state) : ℝ≥0∞)) (fun _ _ => rfl) fun _ _ _ _ => rfl]
    refine hamort_det.trans_eq ?_
    rw [Cslib.Probability.PMF.tsum_map_mul]
    exact (Cslib.Probability.PMF.tsum_mul_add_of_support ν fun t ht => by rw [hs t ht]).symm

/-- Construct a randomized `StateTransitionImpl` for a functional specification
(`[D.HasStepFn stepFn]`) with `singleState := True`. Defined as `abbrev` so `D.Result` reduces
transparently. -/
noncomputable abbrev ofFn {stepFn : (s : D.State) → (o : D.Op) → D.State × D.Result o}
    [D.HasStepFn stepFn]
    (Seed : Type) (seedLaw : D.State → PMF Seed) (seedSlack : ℝ≥0∞ := 1)
    (seedSlack_ne_top : seedSlack ≠ ⊤)
    (spaceBound : D.State → ℕ) (peakSpaceBound : D.State → D.Op → ℕ)
    (initFrontier : ℕ := 0) (initPeak : ℕ := spaceBound s₀)
    (initTime : ℝ≥0∞) (initPotential : ℕ := 0) (charge : D.State → D.Op → ℕ)
    (rep : Seed → D.State → WordRAM.AddressSpace → Prop)
    (potential : Seed → WordRAM.AddressSpace → ℕ := fun _ _ => 0)
    (outWidth : ℕ := w) (initInput : WordRAM.AddressSpace) (initOutLen : ℕ := 0)
    (encodeOp : D.Op → WordRAM.AddressSpace) (outLen : D.Op → ℕ)
    (decodeOp : (o : D.Op) → WordRAM.AddressSpace → Option (D.Result o))
    (initInput_bounded : initInput.Bounded)
    (encodeOp_bounded : ∀ {s} (o : D.Op), D.valid s o → (encodeOp o).Bounded)
    (bounded : ∀ {θ s st}, rep θ s st → st.Bounded ∧ st.width = stateWidth)
    (frontier_le : ∀ {θ s st}, rep θ s st → st.frontier ≤ spaceBound s)
    (init_exec : Fits w initPeak →
      ∃ ν₀ : PMF (Seed × AddressSpaceStore ThreeAddressSpacePort),
        CodeExecStore w P.initCode
          (callStore (zeroAddressSpace stateWidth initFrontier) initInput outWidth initOutLen)
          (threeAddressSpacePeak initPeak initInput.frontier initOutLen)
          initTime (ν₀.map Prod.snd) ∧
        (∀ θ, (ν₀.map Prod.fst) θ ≤ seedSlack * seedLaw s₀ θ) ∧
        ∀ p ∈ ν₀.support,
          rep p.1 s₀ (p.2 .state) ∧ potential p.1 (p.2 .state) ≤ initPotential)
    (step_exec : ∀ {s : D.State} (o : D.Op) (ν : PMF (Seed × WordRAM.AddressSpace)),
      D.valid s o → Fits w (peakSpaceBound s o) →
      (∀ θ, (ν.map Prod.fst) θ ≤ seedSlack * seedLaw s θ) →
      (∀ p ∈ ν.support, rep p.1 s p.2) →
      ∃ (μ_step : Seed × WordRAM.AddressSpace →
          PMF (Seed × AddressSpaceStore ThreeAddressSpacePort))
        (T_step : Seed × WordRAM.AddressSpace → ℝ≥0∞),
        (∀ p ∈ ν.support,
          CodeExecStore w P.opCode (callStore p.2 (encodeOp o) outWidth (outLen o))
            (threeAddressSpacePeak (peakSpaceBound s o) (encodeOp o).frontier (outLen o))
            (T_step p) ((μ_step p).map Prod.snd) ∧
          ∀ q ∈ (μ_step p).support,
            decodeOp o (q.2 .output) = some (D.stepFn s o).2 ∧
            rep q.1 (D.stepFn s o).1 (q.2 .state)) ∧
        (∀ θ', ((ν.bind μ_step).map Prod.fst) θ' ≤ seedSlack * seedLaw (D.stepFn s o).1 θ') ∧
        (∑' p, ν p * (T_step p + ∑' q, μ_step p q * (potential q.1 (q.2 .state) : ℝ≥0∞))) ≤
          (charge s o : ℝ≥0∞) + ∑' p, ν p * (potential p.1 p.2 : ℝ≥0∞)) :
    StateTransitionImpl P D w stateWidth s₀ where
  Seed := Seed
  seedLaw := seedLaw
  seedSlack := seedSlack
  seedSlack_ne_top := seedSlack_ne_top
  spaceBound := spaceBound
  peakSpaceBound := peakSpaceBound
  initFrontier := initFrontier
  initPeak := initPeak
  initTime := initTime
  initPotential := initPotential
  charge := charge
  rep := rep
  potential := potential
  outWidth := outWidth
  initInput := initInput
  initOutLen := initOutLen
  encodeOp := encodeOp
  outLen := outLen
  decodeOp := decodeOp
  initInput_bounded := initInput_bounded
  encodeOp_bounded := encodeOp_bounded
  bounded := bounded
  frontier_le := frontier_le
  init_exec := init_exec
  singleState := True
  step_exec o ν hsingle hseed hsupp :=
    lift_step_ofFn o ν hsingle hseed hsupp fun ν_det => step_exec o ν_det

/-- Transport a randomized `StateTransitionImpl` certificate along a basis simulation `φ`. -/
@[expose] def mapSimulates (φ : B.Simulates B')
    (C : StateTransitionImpl P D w stateWidth s₀) :
    StateTransitionImpl (P.mapSimulates φ) D w stateWidth s₀ where
  Seed := C.Seed
  seedLaw := C.seedLaw
  seedSlack := C.seedSlack
  seedSlack_ne_top := C.seedSlack_ne_top
  spaceBound := C.spaceBound
  peakSpaceBound := C.peakSpaceBound
  initFrontier := C.initFrontier
  initPeak := C.initPeak
  initTime := C.initTime
  initPotential := C.initPotential
  charge := C.charge
  rep := C.rep
  potential := C.potential
  outWidth := C.outWidth
  initInput := C.initInput
  initOutLen := C.initOutLen
  encodeOp := C.encodeOp
  outLen := C.outLen
  decodeOp := C.decodeOp
  initInput_bounded := C.initInput_bounded
  encodeOp_bounded := C.encodeOp_bounded
  bounded := C.bounded
  frontier_le := C.frontier_le
  init_exec hfit :=
    let ⟨ν₀, he, hseed, hsupp⟩ := C.init_exec hfit
    ⟨ν₀, he.mapSimulates φ, hseed, hsupp⟩
  singleState := C.singleState
  step_exec o ν hsingle hseed hsupp :=
    let ⟨μ_step, T_step, hstep, hseed', hsingle', hamort⟩ :=
      C.step_exec o ν hsingle hseed hsupp
    ⟨μ_step, T_step, fun t ht =>
      let ⟨he, hq⟩ := hstep t ht
      ⟨he.mapSimulates φ, hq⟩,
      hseed', hsingle', hamort⟩

/-- Transport an exact-basis randomized `StateTransitionImpl` certificate to `Basis.standard`. -/
abbrev toStandard {P : DSCode resizeMode .exact r}
    (C : StateTransitionImpl P D w stateWidth s₀) :
    StateTransitionImpl P.toStandard D w stateWidth s₀ :=
  C.mapSimulates .exactStandard

/-! ## Multi-operation execution, telescoping, and flat compilation -/

/-- Structured multi-operation distributional execution relation over `CodeExecStore`, specializing
`SeedCoupled.ExecSteps`. Each step rebuilds `.input` and `.output` fresh via `C.opStore`. -/
abbrev ExecSteps (C : StateTransitionImpl P D w stateWidth s₀) :
    List D.Op →
      PMF (CoupledState C.Seed D.State (AddressSpaceStore ThreeAddressSpacePort)) →
      PMF (CoupledState C.Seed D.State (AddressSpaceStore ThreeAddressSpacePort)) →
      ℝ≥0∞ → ℝ≥0∞ → Prop :=
  SeedCoupled.ExecSteps C.charge
    (fun s o store μ T => CodeExecStore w P.opCode (C.opStore o (store .state))
      (C.opPeakBound s o) T μ)
    (fun o _ θ' s' store' a =>
      C.decodeOp o (store' .output) = some a ∧ C.rep θ' s' (store' .state))

/-- Flat-program multi-operation distributional execution relation over `ExecProgramDist`,
specializing `SeedCoupled.ExecSteps`. -/
abbrev ExecProgramSteps (C : StateTransitionImpl P D w stateWidth s₀)
    (p_op : Program (ThreeAddressSpaceSig (.readWrite resizeMode)) B r) :
    List D.Op →
      PMF (CoupledState C.Seed D.State (AddressSpaceStore ThreeAddressSpacePort)) →
      PMF (CoupledState C.Seed D.State (AddressSpaceStore ThreeAddressSpacePort)) →
      ℝ≥0∞ → ℝ≥0∞ → Prop :=
  SeedCoupled.ExecSteps C.charge
    (fun s o store μ T => ExecProgramDist w p_op ⟨0, .init (C.opStore o (store .state))⟩
      (C.opPeakBound s o) T μ)
    (fun o _ θ' s' store' a =>
      C.decodeOp o (store' .output) = some a ∧ C.rep θ' s' (store' .state))

/-- Trajectory-relative multi-operation expected-amortized telescope delegating directly to
`SeedCoupled.steps_expected_amortized`. -/
theorem steps_expected_amortized (C : StateTransitionImpl P D w stateWidth s₀)
    (ops : List D.Op)
    (ν : PMF (CoupledState C.Seed D.State (AddressSpaceStore ThreeAddressSpacePort)))
    (hv : ∀ t ∈ ν.support, D.ValidOpSeq t.state ops)
    (hfit : ∀ t ∈ ν.support, PeakFitsOpSeq w C.peakSpaceBound t.state ops)
    (hseed : ∀ s, (∀ t ∈ ν.support, t.state = s) →
      ∀ θ, (ν.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw s θ)
    (hrep : ∀ t ∈ ν.support, C.rep t.seed t.state (t.data .state))
    (hsingle : C.singleState → ∃ s, ∀ t ∈ ν.support, t.state = s) :
    ∃ (ν_final : PMF (CoupledState C.Seed D.State (AddressSpaceStore ThreeAddressSpacePort)))
      (T_ops C_ops : ℝ≥0∞),
      C.ExecSteps ops ν ν_final T_ops C_ops ∧
      (∀ s_fin, (∀ q ∈ ν_final.support, q.state = s_fin) →
        ∀ θ, (ν_final.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw s_fin θ) ∧
      (∀ q ∈ ν_final.support, C.rep q.seed q.state (q.data .state)) ∧
      T_ops + (∑' q, ν_final q * (C.potential q.seed (q.data .state) : ℝ≥0∞)) ≤
        C_ops + ∑' t, ν t * (C.potential t.seed (t.data .state) : ℝ≥0∞) := by
  have hvalid : ∀ s os, D.ValidOpSeq s os → PeakFitsOpSeq w C.peakSpaceBound s os →
      SeedCoupled.ValidStepSeq D (fun st o => Fits w (C.peakSpaceBound st o)) s os := by
    intro s os
    induction os generalizing s with
    | nil => exact fun _ _ => trivial
    | cons o os ih =>
      exact fun ⟨hvo, hvr⟩ ⟨hfo, hfr⟩ =>
        ⟨hvo, hfo, fun s' a hs => ih s' (hvr s' a hs) (hfr s' a hs)⟩
  exact SeedCoupled.steps_expected_amortized
    (.stateConditional C.seedLaw C.seedSlack)
    (fun θ s store => C.rep θ s (store .state))
    (fun θ store => C.potential θ (store .state))
    C.ExecSteps C.singleState C.charge
    (fun _ store => store)
    (fun s o => Fits w (C.peakSpaceBound s o)) (fun _ _ => True)
    (fun o t μ_t T_t =>
      CodeExecStore w P.opCode (C.opStore o (t.data .state)) (C.opPeakBound t.state o)
        T_t (μ_t.map CoupledState.data) ∧
      ∀ q ∈ μ_t.support, ∃ a : D.Result o,
        D.step t.state o q.state a ∧
        C.decodeOp o (q.data .output) = some a ∧ C.rep q.seed q.state (q.data .state))
    (fun h q hq =>
      let ⟨a, hst, _, hrep'⟩ := h.2 q hq
      ⟨a, hst, hrep'⟩)
    (fun hr _ => hr) (fun _ => rfl) (fun _ _ => trivial)
    (fun o ν_s hsg hsd hsp => by
      let projState (t : CoupledState C.Seed D.State (AddressSpaceStore ThreeAddressSpacePort)) :
          CoupledState C.Seed D.State WordRAM.AddressSpace := ⟨t.seed, t.state, t.data .state⟩
      obtain ⟨μ_step, T_step, hs, hsd', hsg', ham⟩ :=
        C.step_exec o (ν_s.map projState)
          (hsg.map projState fun _ => rfl)
          (fun s hst θ => by
            rw [PMF.map_comp]
            exact hsd s (fun t ht => hst _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩)) θ)
          (fun _ ht => by
            obtain ⟨t, ht', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
            obtain ⟨h1, h2, _, h3⟩ := hsp t ht'
            exact ⟨h1, h2, h3⟩)
      exact ⟨fun t => μ_step (projState t), fun t => T_step (projState t),
        fun t ht => hs (projState t) ((PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩),
        by rwa [PMF.bind_map] at hsd', by rwa [PMF.bind_map] at hsg',
        by simpa only [projState, Cslib.Probability.PMF.tsum_map_mul] using ham⟩)
    .nil (fun hs hr => .cons hs hr) ops ν
    (fun t ht => hvalid t.state ops (hv t ht) (hfit t ht)) hseed hrep hsingle

/-- End-to-end expected-amortized sequence theorem combining `P.initCode` (bounded by `C.initTime`)
with `steps_expected_amortized` from `C.initStore`, stating the post-initialization operation-time
bound separately so it stays non-vacuous when `C.initTime = ⊤`. -/
theorem seq_expected_amortized (C : StateTransitionImpl P D w stateWidth s₀)
    (ops : List D.Op) (hfit₀ : Fits w C.initPeak)
    (hv : D.ValidOpSeq s₀ ops) (hfit_ops : PeakFitsOpSeq w C.peakSpaceBound s₀ ops) :
    ∃ (ν₀ : PMF (C.Seed × AddressSpaceStore ThreeAddressSpacePort))
      (ν_final : PMF (CoupledState C.Seed D.State (AddressSpaceStore ThreeAddressSpacePort)))
      (T_ops C_ops : ℝ≥0∞),
      CodeExecStore w P.initCode C.initStore C.initPeakBound C.initTime (ν₀.map Prod.snd) ∧
      (∀ p ∈ ν₀.support, C.rep p.1 s₀ (p.2 .state)) ∧
      C.ExecSteps ops (ν₀.map (CoupledState.lift s₀)) ν_final T_ops C_ops ∧
      (∀ s_fin, (∀ q ∈ ν_final.support, q.state = s_fin) →
        ∀ θ, (ν_final.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw s_fin θ) ∧
      (∀ q ∈ ν_final.support, C.rep q.seed q.state (q.data .state)) ∧
      T_ops + (∑' q, ν_final q * (C.potential q.seed (q.data .state) : ℝ≥0∞)) ≤
        (C.initPotential : ℝ≥0∞) + C_ops := by
  obtain ⟨ν₀, he_init, hseed₀, hsupp₀⟩ := C.init_exec hfit₀
  obtain ⟨_, ν_final, T_ops, C_ops, hex, hseed_f, hrep_f, hamort⟩ :=
    SeedCoupled.steps_expected_amortized_of_single
      (.stateConditional C.seedLaw C.seedSlack)
      (fun θ s store => C.rep θ s (store .state))
      (fun θ store => C.potential θ (store .state))
      C.ExecSteps C.singleState ops ν₀ hseed₀ (fun p hp => (hsupp₀ p hp).1)
      (fun ν_rel hs₀ hseed_r hrep_r hsingle_r =>
        C.steps_expected_amortized ops ν_rel
          (fun t ht => (hs₀ t ht).symm ▸ hv)
          (fun t ht => (hs₀ t ht).symm ▸ hfit_ops)
          hseed_r hrep_r hsingle_r)
  refine ⟨ν₀, ν_final, T_ops, C_ops, he_init, fun p hp => (hsupp₀ p hp).1, hex, hseed_f, hrep_f, ?_⟩
  simpa only [zero_add] using SeedCoupled.init_amortized_le (initTime := 0) ν₀
    (fun p => C.potential p.1 (p.2 .state)) (fun p hp => (hsupp₀ p hp).2) hamort

/-- Compile a structured `C.ExecSteps` derivation to `C.ExecProgramSteps P.opProg`, adding `+ 1`
expected step per operation for the trailing `Instr.halt`. -/
theorem ExecSteps.toExecProgramSteps {C : StateTransitionImpl P D w stateWidth s₀}
    {ops : List D.Op}
    {ν ν_final : PMF (CoupledState C.Seed D.State (AddressSpaceStore ThreeAddressSpacePort))}
    {T_ops C_ops : ℝ≥0∞} (h : C.ExecSteps ops ν ν_final T_ops C_ops) :
    C.ExecProgramSteps P.opProg ops ν ν_final (T_ops + (ops.length : ℝ≥0∞)) C_ops := by
  induction h with
  | nil ν => simpa only [List.length_nil, Nat.cast_zero, add_zero] using SeedCoupled.ExecSteps.nil ν
  | @cons o ops ν _ μ_step T_step T_rest _ hstep _ ih =>
    have htime : (∑' t, ν t * (T_step t + 1)) + (T_rest + (ops.length : ℝ≥0∞)) =
        ((∑' t, ν t * T_step t) + T_rest) + ((o :: ops).length : ℝ≥0∞) := by
      simp_rw [mul_add, tsum_add, mul_one, ν.tsum_coe, List.length_cons, Nat.cast_add, Nat.cast_one]
      ac_rfl
    rw [← htime]
    exact .cons (μ_step := μ_step) (T_step := fun t => T_step t + 1)
      (fun t ht => ⟨(hstep t ht).1.toExecProgramDist, (hstep t ht).2⟩) ih

/-- End-to-end compiled flat-program expected-amortized sequence theorem over `ExecProgramDist`,
bounding compiled post-initialization operation time `T_prog` separately from `C.initTime + 1`. -/
theorem seq_toExecProgramDist (C : StateTransitionImpl P D w stateWidth s₀)
    (ops : List D.Op) (hfit₀ : Fits w C.initPeak)
    (hv : D.ValidOpSeq s₀ ops) (hfit_ops : PeakFitsOpSeq w C.peakSpaceBound s₀ ops) :
    ∃ (ν₀ : PMF (C.Seed × AddressSpaceStore ThreeAddressSpacePort))
      (ν_final : PMF (CoupledState C.Seed D.State (AddressSpaceStore ThreeAddressSpacePort)))
      (T_prog C_ops : ℝ≥0∞),
      ExecProgramDist w P.initProg ⟨0, .init C.initStore⟩ C.initPeakBound (C.initTime + 1)
        (ν₀.map Prod.snd) ∧
      (∀ p ∈ ν₀.support, C.rep p.1 s₀ (p.2 .state)) ∧
      C.ExecProgramSteps P.opProg ops (ν₀.map (CoupledState.lift s₀)) ν_final T_prog C_ops ∧
      (∀ q ∈ ν_final.support, C.rep q.seed q.state (q.data .state)) ∧
      T_prog + (∑' q, ν_final q * (C.potential q.seed (q.data .state) : ℝ≥0∞)) ≤
        (C.initPotential : ℝ≥0∞) + C_ops + (ops.length : ℝ≥0∞) := by
  obtain ⟨ν₀, ν_final, T_ops, C_ops, he_init, hinit_supp, hex, _, hfin_supp, hamort⟩ :=
    C.seq_expected_amortized ops hfit₀ hv hfit_ops
  refine ⟨ν₀, ν_final, T_ops + (ops.length : ℝ≥0∞), C_ops, he_init.toExecProgramDist,
    hinit_supp, hex.toExecProgramSteps, hfin_supp, ?_⟩
  rw [add_right_comm]
  exact add_le_add hamort le_rfl

/-- A trivial `[.halt]` operation program cannot satisfy `C.ExecProgramSteps` on `o :: ops` when
some supported configuration `t` admits no valid post-outcome agreeing with the zero-initialized
`.output` bank and unchanged `.state` bank. -/
theorem not_execProgramSteps_halt (C : StateTransitionImpl P D w stateWidth s₀)
    {o : D.Op} {ops : List D.Op}
    {ν ν_final : PMF (CoupledState C.Seed D.State (AddressSpaceStore ThreeAddressSpacePort))}
    {T_prog C_ops : ℝ≥0∞}
    {t : CoupledState C.Seed D.State (AddressSpaceStore ThreeAddressSpacePort)}
    (ht : t ∈ ν.support)
    (hbad : ∀ θ' s' a, D.step t.state o s' a →
      ¬(C.decodeOp o (zeroAddressSpace C.outWidth (C.outLen o)) = some a ∧
        C.rep θ' s' (t.data .state))) :
    ¬C.ExecProgramSteps [.halt] (o :: ops) ν ν_final T_prog C_ops := by
  intro h
  cases h with
  | @cons _ _ _ _ μ_step _ _ _ hstep _ =>
    obtain ⟨hprog, hq_all⟩ := hstep t ht
    obtain ⟨q, hq⟩ := (μ_step t).support_nonempty
    obtain ⟨a, hstep_a, hdec, hrep⟩ := hq_all q hq
    by_cases hqd : q.data = C.opStore o (t.data .state)
    · rw [hqd] at hdec hrep
      exact hbad q.seed q.state a hstep_a ⟨hdec, hrep⟩
    · exact not_execProgramDist_halt ((PMF.mem_support_map_iff _ _ _).mpr ⟨q, hq, rfl⟩) hqd hprog

end Cslib.DataStructure.WordRAM.AddressSpace.Randomized.StateTransitionImpl

end
