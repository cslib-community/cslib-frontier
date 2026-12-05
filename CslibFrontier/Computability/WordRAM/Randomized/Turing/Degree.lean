/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Turing.Overhead
public import CslibFrontier.Computability.WordRAM.NativeDegree
public import CslibFrontier.Computability.WordRAM.Randomized.Defs
public import CslibFrontier.Computability.WordRAM.Randomized.SampleBits
public import CslibFrontier.Computability.GenericRAM.Simulation.Degree
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Option
public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.RunsWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.EncLen

/-!
# Finite configurations, fair-coin simulation, and explicit degree bounds

Internal finite-configuration machinery supporting
`CslibFrontier.Computability.WordRAM.Randomized.Turing`.

## Main definitions

* `Cslib.WordRAM.FiniteRandCfg`: finite simulation configuration (`faulted`, `running`, `halted`),
  preserving the `encSilentOption (encProd (encSilentOption encNat) (FiniteState.encoding
  B.encoding))` binary layout.
* `Cslib.WordRAM.LoopState`: clocked simulation loop state carrying remaining steps, word size,
  modular sampling precision, and current `FiniteRandCfg`.
* `Cslib.WordRAM.IsDyadicBound`, `Cslib.WordRAM.RandDyadicBounds`: dyadic-query predicate and
  per-program execution bound for exact `prec = 0` simulation.
* `Cslib.WordRAM.runRandSim`: fair-coin modular-sampling simulator replacing `ProbComp.unifFin n`
  with `ProbComp.sampleModNat (n.size + prec) (n + 1)`.

## Main results

* `Cslib.WordRAM.eval_runRandSim_zero_eq_evalRand`: exact agreement with `evalRand` when
  `prec = 0` and every `unifFin` query is dyadic (`IsDyadicBound`).
* `Cslib.WordRAM.closeTo_evalRand_runRandSim`: all-event statistical closeness within
  `R / 2 ^ prec` for any `R`-query randomized Word-RAM program.
* `Cslib.WordRAM.runRandSim_computesInTimeOn`: uniformly clocked fair-coin `ComputesInTimeOn`
  simulation certificate on bounded `LoopState` configurations.
-/

public section

namespace Cslib.WordRAM

open Turing.MultiTapeTM Turing.MultiTapePTM Cslib.GenericRAM Cslib.Probability
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ## Finite randomized configurations -/

section FiniteCfg

variable {B : Basis} {r : ℕ}

private def finiteToWordData (fs : FiniteState B.genericModel r) : Data r :=
  ⟨fs.regs, fun a => SparseMemory.read fs.default a fs.memory⟩

private def finiteToWordState (fs : FiniteState B.genericModel r) : State r :=
  ⟨fs.pc, finiteToWordData fs⟩

private theorem finiteToWordState_toGeneric (fs : FiniteState B.genericModel r) :
    (finiteToWordState fs).toGeneric B = fs.denote :=
  rfl

@[simp]
private theorem finiteToWordState_initState (words : List ℕ) :
    finiteToWordState (initState B r words) = State.init words := by
  ext <;> simp [finiteToWordState, finiteToWordData, initState, FiniteState.initConst,
    FiniteState.init, State.init, Data.init, read_initMemory]

/-- Finite simulation configuration for a randomized word RAM. -/
inductive FiniteRandCfg (B : Basis) (r : ℕ) where
  /-- Faulted execution state. -/
  | faulted
  /-- Active execution state with finite registers and sparse memory. -/
  | running (state : FiniteState B.genericModel r)
  /-- Halted configuration carrying scalar output `val` and final finite state. -/
  | halted (val : ℕ) (state : FiniteState B.genericModel r)

private def FiniteRandCfg.toOption :
    FiniteRandCfg B r ≃ Option (Option ℕ × FiniteState B.genericModel r) where
  toFun
    | .faulted => none
    | .running fs => some (none, fs)
    | .halted v fs => some (some v, fs)
  invFun
    | none => .faulted
    | some (none, fs) => .running fs
    | some (some v, fs) => .halted v fs
  left_inv cfg := by cases cfg <;> rfl
  right_inv opt := by rcases opt with _ | ⟨_ | v, fs⟩ <;> rfl

/-- Binary encoding of a finite randomized configuration, preserving the silent-option layout. -/
noncomputable def FiniteRandCfg.encoding (B : Basis) (r : ℕ) : FiniteRandCfg B r ↪ List Bool :=
  FiniteRandCfg.toOption.toEmbedding.trans
    (encSilentOption (encProd (encSilentOption encNat) (FiniteState.encoding B.encoding)))

/-- Denotation of a finite randomized configuration as a total `WordRAM.RandCfg`. -/
def FiniteRandCfg.denote : FiniteRandCfg B r → RandCfg r
  | .faulted => .faulted
  | .running fs => .running (finiteToWordState fs)
  | .halted v fs => .halted v (finiteToWordData fs)

@[simp]
theorem FiniteRandCfg.denote_running_initState (words : List ℕ) :
    (FiniteRandCfg.running (initState B r words)).denote = .running (State.init words) := by
  simp [FiniteRandCfg.denote]

/-- Totalized scalar output of a finite randomized configuration (`0` when not halted). -/
@[expose] def FiniteRandCfg.outputD : FiniteRandCfg B r → ℕ
  | .halted v _ => v
  | _ => 0

/-- Totalized scalar output of a `RandCfg` (`0` when not halted). -/
@[expose] def RandCfg.outputD : RandCfg r → ℕ
  | .halted v _ => v
  | _ => 0

@[simp]
theorem FiniteRandCfg.outputD_denote (cfg : FiniteRandCfg B r) :
    cfg.denote.outputD = cfg.outputD := by
  cases cfg <;> rfl

/-- Word, label, and sparse-memory bounds on a finite randomized configuration. -/
@[expose] def FiniteRandCfg.BoundedIn (w L E : ℕ) : FiniteRandCfg B r → Prop
  | .faulted => True
  | .running fs => WordBounded w fs ∧ fs.pc ≤ L ∧ (SparseMemory.entries fs.memory).length ≤ E
  | .halted v fs =>
    v < 2 ^ w ∧ WordBounded w fs ∧ fs.pc ≤ L ∧ (SparseMemory.entries fs.memory).length ≤ E

/-- Number of sparse-memory entries carried by a finite randomized configuration (`0` on fault). -/
@[expose] def FiniteRandCfg.entryCount : FiniteRandCfg B r → ℕ
  | .faulted => 0
  | .running fs => (SparseMemory.entries fs.memory).length
  | .halted _ fs => (SparseMemory.entries fs.memory).length

/-- Every `BoundedIn w L E` configuration satisfies `BoundedIn w L cfg.entryCount` with
`cfg.entryCount ≤ E`. -/
theorem FiniteRandCfg.boundedIn_entryCount {w L E : ℕ} {cfg : FiniteRandCfg B r}
    (h : cfg.BoundedIn w L E) :
    cfg.BoundedIn w L cfg.entryCount ∧ cfg.entryCount ≤ E := by
  cases cfg with
  | faulted => exact ⟨trivial, Nat.zero_le _⟩
  | running fs => exact ⟨⟨h.1, h.2.1, le_rfl⟩, h.2.2⟩
  | halted v fs => exact ⟨⟨h.1, h.2.1, h.2.2.1, le_rfl⟩, h.2.2.2⟩

/-- Upper bound on the encoded bit length of any `FiniteRandCfg.BoundedIn w L E` state. -/
def randCfgBound (r L w E : ℕ) : ℕ :=
  2 * w + stateBound r L w E + 5

/-- Every bounded `FiniteRandCfg` encodes within `randCfgBound r L w E` bits. -/
theorem FiniteRandCfg.length_encoding_le {w L E : ℕ} {cfg : FiniteRandCfg B r}
    (h : cfg.BoundedIn w L E) :
    (FiniteRandCfg.encoding B r cfg).length ≤ randCfgBound r L w E := by
  cases cfg with
  | faulted => simp [FiniteRandCfg.encoding, FiniteRandCfg.toOption, randCfgBound]
  | running fs =>
    obtain ⟨hw, hpc, hE⟩ := h
    have hfs := hw.length_encoding_le hpc hE
    simp only [FiniteRandCfg.encoding, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      FiniteRandCfg.toOption, Equiv.coe_fn_mk, encSilentOption_some, length_encProd,
      encSilentOption_none, List.length_cons, List.length_nil, randCfgBound]
    omega
  | halted v fs =>
    obtain ⟨hv, hw, hpc, hE⟩ := h
    have hvn := Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow hv
    have hfs := hw.length_encoding_le hpc hE
    simp only [FiniteRandCfg.encoding, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      FiniteRandCfg.toOption, Equiv.coe_fn_mk, encSilentOption_some, length_encProd,
      List.length_cons, randCfgBound]
    omega

/-- The encoded finite state fits inside its `FiniteRandCfg.running` encoding. -/
theorem FiniteRandCfg.length_state_le_running_encoding (fs : FiniteState B.genericModel r) :
    (FiniteState.encoding B.encoding fs).length ≤
      (FiniteRandCfg.encoding B r (.running fs)).length := by
  simp only [FiniteRandCfg.encoding, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    FiniteRandCfg.toOption, Equiv.coe_fn_mk, encSilentOption_some, length_encProd,
    encSilentOption_none, List.length_cons, List.length_nil]
  omega

/-- Wrapping a finite state in `FiniteRandCfg.running` has degree `(1, 1)`. -/
theorem FiniteRandCfg.running_degree :
    ComputableInDegree (FiniteRandCfg.running : FiniteState B.genericModel r → FiniteRandCfg B r)
      (FiniteState.encoding B.encoding) (FiniteRandCfg.encoding B r) 1 1 :=
  let encFS := FiniteState.encoding (r := r) B.encoding
  ((ComputableInDegree.optionSome (enc₁ := encProd (encSilentOption encNat) encFS)
    (enc := encSilentOption (encProd (encSilentOption encNat) encFS)).comp
    ((ComputableInDegree.const (none : Option ℕ)).prod
      (ComputableInDegree.id' (enc := encFS)))).mono
    (d' := 1) (e' := 1) (by decide) (by decide)).of_enc_eq fun _ => rfl

end FiniteCfg

/-! ## Finite-state transition, shared dispatch, and fair-coin simulation -/

section RandSim

variable {B : Basis} {r : ℕ}

private def randAt (p : Program B r) (pc : ℕ) : Option (Fin r × Fin r) :=
  match p[pc]? with
  | some (.rand dst src) => some (dst, src)
  | _ => none

private theorem randAt_eq_some_iff {p : Program B r} {pc : ℕ} {dst src : Fin r} :
    randAt p pc = some (dst, src) ↔ p[pc]? = some (.rand dst src) := by
  unfold randAt
  cases hp : p[pc]? with
  | none => simp
  | some instr => cases instr <;> simp

private def cfgOfResult (fs : FiniteState B.genericModel r) :
    FiniteState.Result B.genericModel r → FiniteRandCfg B r
  | none => .faulted
  | some (.inl fs') => .running fs'
  | some (.inr v) => .halted v fs

/-- Deterministic non-`rand` step on a finite state via `FiniteState.step w p.toGeneric fs`. -/
def detStepFinite (w : ℕ) (p : Program B r) (fs : FiniteState B.genericModel r) :
    FiniteRandCfg B r :=
  cfgOfResult fs (FiniteState.step w p.toGeneric fs)

private theorem denote_detStepFinite {w : ℕ} {p : Program B r}
    {fs : FiniteState B.genericModel r} :
    (detStepFinite w p fs).denote =
      RandCfg.ofOutcome (finiteToWordData fs) (step w p (finiteToWordState fs)) := by
  have hstep : FiniteState.denoteResult (FiniteState.step w p.toGeneric fs) =
      Outcome.toGeneric B (step w p (finiteToWordState fs)) := by
    rw [FiniteState.denote_step, ← finiteToWordState_toGeneric, step_toGeneric]
  cases hres : FiniteState.step w p.toGeneric fs <;> rw [hres] at hstep
  · cases hs : step w p (finiteToWordState fs) <;>
      simp_all [detStepFinite, cfgOfResult, FiniteRandCfg.denote, RandCfg.ofOutcome,
        Outcome.toGeneric, FiniteState.denoteResult]
  · case some u =>
    cases u with
    | inl fs' =>
      cases hs : step w p (finiteToWordState fs) with
      | next t =>
        rw [hs] at hstep
        have heq : finiteToWordState fs' = t :=
          State.toGeneric_injective B (by
            simpa [FiniteState.denoteResult, Outcome.toGeneric, finiteToWordState_toGeneric]
              using hstep)
        simpa [detStepFinite, cfgOfResult, FiniteRandCfg.denote, RandCfg.ofOutcome, hres] using
          heq
      | halt _ | fault =>
        rw [hs] at hstep
        simp [Outcome.toGeneric, FiniteState.denoteResult] at hstep
    | inr v =>
      cases hs : step w p (finiteToWordState fs) with
      | halt v' =>
        rw [hs] at hstep
        cases GenericRAM.Outcome.halt.inj hstep
        simp [detStepFinite, cfgOfResult, FiniteRandCfg.denote, RandCfg.ofOutcome, hres]
      | next _ | fault =>
        rw [hs] at hstep
        simp [Outcome.toGeneric, FiniteState.denoteResult] at hstep

/-- Fair-coin single step on `FiniteRandCfg`: replaces `ProbComp.unifFin n` with
`ProbComp.sampleModNat (n.size + prec) (n + 1)`. -/
private noncomputable def stepRandSim (w prec : ℕ) (p : Program B r) :
    FiniteRandCfg B r → ProbComp (FiniteRandCfg B r)
  | .running fs =>
    match randAt p fs.pc with
    | some (dst, src) =>
      if Fits w (fs.regs src) then do
        let k ← ProbComp.sampleModNat ((fs.regs src).size + prec) (fs.regs src + 1)
        pure (.running { fs.set dst k with pc := fs.pc + 1 })
      else pure .faulted
    | none => pure (detStepFinite w p fs)
  | cfg => pure cfg

/-- Shared fixed-program dispatch over instruction positions, calling `onRand dst src` at the first
`.rand` instruction with index matching `fs.pc`, and returning `fallback` otherwise. -/
private def randDispatchAt {γ : Type} (fs : FiniteState B.genericModel r) (fallback : γ)
    (onRand : Fin r → Fin r → γ) : Program B r → ℕ → γ
  | [], _ => fallback
  | .rand dst src :: rest, pos =>
    if fs.pc = pos then onRand dst src else randDispatchAt fs fallback onRand rest (pos + 1)
  | _ :: rest, pos => randDispatchAt fs fallback onRand rest (pos + 1)

private theorem randDispatchAt_eq_of_lt {γ : Type} (fs : FiniteState B.genericModel r)
    (fallback : γ) (onRand : Fin r → Fin r → γ) :
    ∀ (sub : Program B r) (pos : ℕ), fs.pc < pos →
      randDispatchAt fs fallback onRand sub pos = fallback
  | [], _, _ => rfl
  | instr :: rest, pos, hlt => by
    have hne : fs.pc ≠ pos := by omega
    cases instr <;> simp [randDispatchAt, hne,
      randDispatchAt_eq_of_lt fs fallback onRand rest (pos + 1) (by omega)]

private theorem randDispatchAt_eq {γ : Type} (fs : FiniteState B.genericModel r) (fallback : γ)
    (onRand : Fin r → Fin r → γ) (sub : Program B r) (pos : ℕ) (hle : pos ≤ fs.pc) :
    randDispatchAt fs fallback onRand sub pos =
      match sub[fs.pc - pos]? with
      | some (.rand dst src) => onRand dst src
      | _ => fallback := by
  induction sub generalizing pos with
  | nil => simp [randDispatchAt]
  | cons instr rest ih =>
    by_cases hpc : fs.pc = pos
    · subst hpc
      cases instr with
      | rand _ _ => simp [randDispatchAt]
      | op _ | jump _ | branch _ _ | halt _ =>
        simpa [randDispatchAt] using randDispatchAt_eq_of_lt fs fallback onRand rest (fs.pc + 1)
          (by omega)
    · have hsub : fs.pc - pos = fs.pc - (pos + 1) + 1 := by omega
      have hih := ih (pos + 1) (by omega)
      cases instr with
      | rand _ _ => simp only [randDispatchAt, hpc, ↓reduceIte, hsub, List.getElem?_cons_succ, hih]
      | op _ | jump _ | branch _ _ | halt _ =>
        simp only [randDispatchAt, hsub, List.getElem?_cons_succ, hih]

private theorem randDispatchAt_zero_eq {γ : Type} (p : Program B r)
    (fs : FiniteState B.genericModel r) (fallback : γ) (onRand : Fin r → Fin r → γ) :
    randDispatchAt fs fallback onRand p 0 =
      match randAt p fs.pc with
      | some (dst, src) => onRand dst src
      | none => fallback := by
  rw [randDispatchAt_eq fs fallback onRand p 0 (Nat.zero_le _), Nat.sub_zero, randAt]
  cases p[fs.pc]? with
  | none => rfl
  | some instr => cases instr <;> rfl

private def stepBitLen (w prec : ℕ) (p : Program B r) : FiniteRandCfg B r → ℕ
  | .running fs =>
    randDispatchAt fs 0
      (fun _ src => if Fits w (fs.regs src) then (fs.regs src).size + prec else 0) p 0
  | _ => 0

private def stepNextCfg (w : ℕ) (p : Program B r) (cfg : FiniteRandCfg B r) (bits : List Bool) :
    FiniteRandCfg B r :=
  match cfg with
  | .faulted => .faulted
  | .halted v fs => .halted v fs
  | .running fs =>
    randDispatchAt fs (detStepFinite w p fs) (fun dst src =>
      if Fits w (fs.regs src) then
        .running
          { fs.set dst (BitString.binaryValue bits % (fs.regs src + 1)) with pc := fs.pc + 1 }
      else .faulted) p 0

private theorem stepRandSim_eq_map_sampleList (w prec : ℕ) (p : Program B r)
    (cfg : FiniteRandCfg B r) :
    stepRandSim w prec p cfg =
      stepNextCfg w p cfg <$> BitString.sampleList (stepBitLen w prec p cfg) := by
  cases cfg with
  | faulted => simp [stepRandSim, stepNextCfg, stepBitLen, BitString.sampleList]
  | halted v fs => simp [stepRandSim, stepNextCfg, stepBitLen, BitString.sampleList]
  | running fs =>
    have hfn : stepNextCfg w p (.running fs) = fun bits =>
        match randAt p fs.pc with
        | some (dst, src) =>
          if Fits w (fs.regs src) then
            .running { fs.set dst (BitString.binaryValue bits % (fs.regs src + 1)) with
              pc := fs.pc + 1 }
          else .faulted
        | none => detStepFinite w p fs :=
      funext fun bits => randDispatchAt_zero_eq p fs _ _
    have hbl : stepBitLen w prec p (.running fs) =
        match randAt p fs.pc with
        | some (_, src) => if Fits w (fs.regs src) then (fs.regs src).size + prec else 0
        | none => 0 := randDispatchAt_zero_eq p fs _ _
    rw [hfn, hbl]
    cases hr : randAt p fs.pc with
    | none => simp [stepRandSim, hr, BitString.sampleList]
    | some ds =>
      rcases ds with ⟨dst, src⟩
      by_cases hfit : Fits w (fs.regs src)
      · simp [stepRandSim, hr, hfit, ProbComp.sampleModNat, ProbComp.sampleBinaryNat,
          Functor.map_map]
      · simp [stepRandSim, hr, hfit, BitString.sampleList]

/-- Clocked `T`-step fair-coin simulation of `p` on `FiniteRandCfg`. -/
noncomputable def runRandSim (w prec : ℕ) (p : Program B r) (T : ℕ)
    (cfg : FiniteRandCfg B r) : ProbComp (FiniteRandCfg B r) :=
  OracleComp.iterate T (stepRandSim w prec p) cfg

private theorem runRand_eq_iterate_stepRand (w : ℕ) (p : Program B r) (T : ℕ) (cfg : RandCfg r) :
    runRand w p T cfg = OracleComp.iterate T (stepRand w p) cfg := by
  induction T generalizing cfg with
  | zero => simp [runRand_zero]
  | succ T ih =>
    rw [runRand_succ, OracleComp.iterate_succ_bind]
    exact congrArg (stepRand w p cfg >>= ·) (funext ih)

private theorem stepRandSim_boundedIn {w prec E : ℕ} {p : Program B r}
    {cfg cfg' : FiniteRandCfg B r}
    (hcfg : cfg.BoundedIn w (labelBound p.toGeneric) E)
    (hmem : cfg' ∈ (stepRandSim w prec p cfg).support) :
    cfg'.BoundedIn w (labelBound p.toGeneric) (E + 1) := by
  cases cfg with
  | faulted => cases OracleComp.eq_of_mem_supportWith_pure hmem; trivial
  | running fs =>
    obtain ⟨hw, hpc, hE⟩ := hcfg
    cases hr : randAt p fs.pc with
    | none =>
      simp only [stepRandSim, hr] at hmem
      cases OracleComp.eq_of_mem_supportWith_pure hmem
      cases hst : FiniteState.step w p.toGeneric fs with
      | none => simp [detStepFinite, cfgOfResult, hst, FiniteRandCfg.BoundedIn]
      | some u =>
        cases u with
        | inl fs' =>
          obtain ⟨hw', hpc'⟩ := hw.step hst
          have hE' : (SparseMemory.entries fs'.memory).length ≤ E + 1 :=
            (FiniteState.length_entries_step_le hst).trans (Nat.add_le_add_right hE 1)
          simp only [detStepFinite, cfgOfResult, hst, FiniteRandCfg.BoundedIn]
          exact ⟨hw', hpc', hE'⟩
        | inr v =>
          simp only [detStepFinite, cfgOfResult, hst, FiniteRandCfg.BoundedIn]
          exact ⟨hw.step_halt hst, hw, hpc, hE.trans (Nat.le_succ _)⟩
    | some ds =>
      rcases ds with ⟨dst, src⟩
      by_cases hfit : Fits w (fs.regs src)
      · simp only [stepRandSim, hr, hfit, ↓reduceIte, OracleComp.mem_supportWith_bind_iff] at hmem
        obtain ⟨k, hk, hkp⟩ := hmem
        cases OracleComp.eq_of_mem_supportWith_pure hkp
        have hk' :
            k ∈ (ProbComp.sampleModNat ((fs.regs src).size + prec) (fs.regs src + 1)).support :=
          hk
        rw [← ProbComp.support_eval, ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hk'
        obtain ⟨x, _, rfl⟩ := hk'
        have hklt : x.val % (fs.regs src + 1) < 2 ^ w :=
          (Nat.mod_lt _ (Nat.succ_pos _)).trans_le (Nat.succ_le_of_lt (fits_iff.mp hfit))
        have hpc_lt : fs.pc < p.length :=
          (List.getElem?_eq_some_iff.mp (randAt_eq_some_iff.mp hr)).1
        have hpc' : fs.pc + 1 ≤ labelBound p.toGeneric := by
          simp [labelBound, Program.length_toGeneric]; omega
        exact ⟨(hw.set dst hklt).withPC _, hpc', hE.trans (Nat.le_succ _)⟩
      · simp only [stepRandSim, hr, hfit, ↓reduceIte] at hmem
        cases OracleComp.eq_of_mem_supportWith_pure hmem; trivial
  | halted v fs =>
    cases OracleComp.eq_of_mem_supportWith_pure hmem
    exact ⟨hcfg.1, hcfg.2.1, hcfg.2.2.1, hcfg.2.2.2.trans (Nat.le_succ _)⟩

/-- Every outcome supported by `runRandSim` from a bounded state stays bounded with at most
`n` additional sparse-memory entries after `n` steps. -/
theorem runRandSim_boundedIn {w prec : ℕ} {p : Program B r} :
    ∀ {n E : ℕ} {cfg cfg' : FiniteRandCfg B r},
      cfg.BoundedIn w (labelBound p.toGeneric) E →
      cfg' ∈ (runRandSim w prec p n cfg).support →
      cfg'.BoundedIn w (labelBound p.toGeneric) (E + n)
  | 0, E, cfg, cfg', hcfg, hmem => by
    simp only [runRandSim, OracleComp.iterate_zero] at hmem
    cases OracleComp.eq_of_mem_supportWith_pure hmem
    simpa using hcfg
  | n + 1, E, cfg, cfg', hcfg, hmem => by
    rw [runRandSim, OracleComp.iterate_succ_bind] at hmem
    obtain ⟨mid, hmid, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hmem
    have hres := runRandSim_boundedIn (stepRandSim_boundedIn hcfg hmid) hrest
    simpa only [Nat.add_assoc, Nat.add_comm 1 n] using hres

/-! ## Dyadic exactness and approximate statistical closeness -/

/-- A `unifFin n` range `[0, n]` is dyadic when `n + 1 = 2 ^ k`. -/
@[expose] def IsDyadicBound (n : ℕ) : Prop :=
  ∃ k, n + 1 = 2 ^ k

@[simp]
theorem isDyadicBound_zero : IsDyadicBound 0 :=
  ⟨0, rfl⟩

@[simp]
theorem isDyadicBound_one : IsDyadicBound 1 :=
  ⟨1, rfl⟩

theorem isDyadicBound_two_pow_sub_one (k : ℕ) : IsDyadicBound (2 ^ k - 1) :=
  ⟨k, Nat.sub_add_cancel (Nat.one_le_two_pow (n := k))⟩

private theorem isDyadicBound_iff_two_pow_size (n : ℕ) :
    IsDyadicBound n ↔ 2 ^ n.size = n + 1 := by
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | k
    · have : n = 0 := by omega
      subst this; rfl
    · have hbits : n.size = k + 1 := by
        have hlo : 2 ^ k ≤ n := by rw [Nat.pow_succ] at hk; omega
        have hhi : n < 2 ^ (k + 1) := by omega
        refine Nat.le_antisymm (Nat.size_le.mpr hhi) ?_
        by_contra hlt
        have hle : n.size ≤ k := by omega
        have := (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) hle)
        omega
      rw [hbits, hk]
  · intro h
    exact ⟨n.size, h.symm⟩

/-- Every `unifFin` query encountered along `T` steps of `runRand` has a power-of-two range. -/
@[expose] def RandDyadicBounds (w : ℕ) (p : Program B r) (s : State r) (T : ℕ) : Prop :=
  OracleComp.QueriesSatisfy IsDyadicBound (runRand w p T (.running s))

/-- Any query-constant bound equal to a dyadic range satisfies `RandDyadicBounds`. -/
theorem RandDyadicBounds.of_queriesSatisfy_eq {w T u : ℕ} {p : Program B r} {s : State r}
    (hu : IsDyadicBound u) (hq : OracleComp.QueriesSatisfy (· = u) (runRand w p T (.running s))) :
    RandDyadicBounds w p s T :=
  hq.mono fun _ hn => hn ▸ hu

private noncomputable def approxFin (prec n : ℕ) : ProbComp (Fin (n + 1)) :=
  (fun k => ⟨k % (n + 1), Nat.mod_lt k (Nat.succ_pos n)⟩) <$>
    ProbComp.sampleModNat (n.size + prec) (n + 1)

private theorem eval_approxFin_zero_eq_unifFin {n : ℕ} (hn : IsDyadicBound n) :
    ProbComp.eval (approxFin 0 n) = ProbComp.eval (ProbComp.unifFin n) := by
  have hpow : 2 ^ n.size = n + 1 := (isDyadicBound_iff_two_pow_size n).mp hn
  simp only [approxFin, Nat.add_zero, ProbComp.eval_map, ProbComp.eval_sampleModNat,
    ProbComp.eval_unifFin]
  rw [← PMF.uniformOfFintype_map_equiv (finCongr hpow), PMF.map_comp]
  refine congrArg (PMF.map · (PMF.uniformOfFintype (Fin (2 ^ n.size)))) (funext fun x => ?_)
  have hlt : x.val < n + 1 := by simpa [hpow] using x.isLt
  ext; simp [Nat.mod_eq_of_lt hlt]

private theorem map_symm_finEquiv_natCast (prec n : ℕ) :
    ((ProbComp.eval (ProbComp.sampleModNat (n.size + prec) (n + 1))).map
        (Nat.cast : ℕ → ZMod (n + 1))).map (ZMod.finEquiv (n + 1)).symm.toEquiv =
      ProbComp.eval (approxFin prec n) := by
  rw [approxFin, ProbComp.eval_map, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun k => ?_)
  apply (ZMod.finEquiv (n + 1)).injective
  rw [Function.comp_apply, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    RingEquiv.apply_symm_apply]
  apply ZMod.val_injective
  simp only [ZMod.val_natCast]
  rfl

private theorem dist_approxFin_unifFin_le (prec n : ℕ) :
    CloseTo (PMF.uniformOfFintype (Fin (n + 1))) (ProbComp.eval (approxFin prec n))
      ((1 : ℝ≥0∞) / 2 ^ prec) := by
  have hclose := (closeTo_uniform_sampleModNat (n.size + prec) (n + 1)).map
    (ZMod.finEquiv (n + 1)).symm.toEquiv
  rw [PMF.uniformOfFintype_map_equiv, map_symm_finEquiv_natCast] at hclose
  refine hclose.mono ?_
  have hlt : n + 1 ≤ 2 ^ n.size := Nat.succ_le_of_lt (Nat.lt_size_self n)
  have hpow : (2 ^ n.size : ℝ≥0) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpow' : (2 ^ prec : ℝ≥0) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnn : (((n + 1 : ℕ) : ℝ≥0) / 2 ^ (n.size + prec)) ≤ (1 : ℝ≥0) / 2 ^ prec := by
    rw [pow_add, ← div_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_one (by positivity)]
    exact_mod_cast hlt
  simpa only [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_div hpow',
    ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_one] using
    ENNReal.coe_le_coe.mpr hnn

private theorem stepRandSim_eq_interpret_stepRand (w prec : ℕ) (p : Program B r)
    (cfg : FiniteRandCfg B r) :
    FiniteRandCfg.denote <$> stepRandSim w prec p cfg =
      OracleComp.interpret (fun n => approxFin prec n) (stepRand w p cfg.denote) := by
  cases cfg with
  | faulted => simp [stepRandSim, FiniteRandCfg.denote, stepRand_faulted]
  | halted v fs => simp [stepRandSim, FiniteRandCfg.denote, stepRand_halted]
  | running fs =>
    cases hr : randAt p fs.pc with
    | none =>
      have hne : ∀ dst src, p[fs.pc]? ≠ some (.rand dst src) := fun dst src hpc => by
        simp [randAt, hpc] at hr
      simp only [stepRandSim, hr, FiniteRandCfg.denote]
      rw [stepRand_eq_ofOutcome_of_ne_rand (s := finiteToWordState fs) hne,
        OracleComp.interpret_pure, map_pure, denote_detStepFinite]; rfl
    | some ds =>
      rcases ds with ⟨dst, src⟩
      have hpc := randAt_eq_some_iff.mp hr
      have hreg : (finiteToWordState fs).data.regs src = fs.regs src := rfl
      by_cases hfit : Fits w (fs.regs src)
      · rw [FiniteRandCfg.denote, stepRand_rand_of_fits hpc (hreg ▸ hfit)]
        simp only [stepRandSim, hr, hfit, ↓reduceIte, map_eq_pure_bind, ProbComp.sampleModNat,
          bind_assoc, pure_bind, OracleComp.interpret_bind, OracleComp.interpret_pure,
          ProbComp.unifFin, OracleComp.interpret_query, approxFin]
        refine congrArg (ProbComp.sampleBinaryNat ((fs.regs src).size + prec) >>= ·)
          (funext fun x => ?_)
        simp only [Nat.mod_mod]
        rfl
      · rw [FiniteRandCfg.denote, stepRand_rand_of_not_fits hpc (hreg ▸ hfit)]
        simp only [stepRandSim, hr, hfit, ↓reduceIte, FiniteRandCfg.denote, map_pure,
          OracleComp.interpret_pure]

private theorem runRandSim_eq_interpret_runRand (w prec T : ℕ) (p : Program B r)
    (cfg : FiniteRandCfg B r) :
    FiniteRandCfg.denote <$> runRandSim w prec p T cfg =
      OracleComp.interpret (fun n => approxFin prec n) (runRand w p T cfg.denote) := by
  rw [runRandSim, runRand_eq_iterate_stepRand]
  induction T generalizing cfg with
  | zero => simp
  | succ T ih =>
    rw [OracleComp.iterate_succ_bind, OracleComp.iterate_succ_bind, OracleComp.interpret_bind,
      map_bind, ← stepRandSim_eq_interpret_stepRand w prec p cfg, bind_map_left]
    exact congrArg (stepRandSim w prec p cfg >>= ·) (funext ih)

/-- **Exact dyadic fair-coin simulation.** When every `unifFin` query made by `runRand` has a
power-of-two range `n + 1 = 2 ^ k`, `runRandSim` at precision `prec = 0` matches `evalRand`
identically after denoting finite configurations. -/
theorem eval_runRandSim_zero_eq_evalRand {w T : ℕ} {p : Program B r} {cfg : FiniteRandCfg B r}
    {s : State r} (hden : cfg.denote = .running s) (hd : RandDyadicBounds w p s T) :
    (ProbComp.eval (runRandSim w 0 p T cfg)).map FiniteRandCfg.denote = evalRand w p T s := by
  have hd' : OracleComp.QueriesSatisfy IsDyadicBound (runRand w p T cfg.denote) := hden ▸ hd
  rw [← ProbComp.eval_map, runRandSim_eq_interpret_runRand, ProbComp.eval_interpret,
    OracleComp.QueriesSatisfy.interpret_congr hd'
      (fun n hn => eval_approxFin_zero_eq_unifFin hn),
    ← ProbComp.eval_interpret, ProbComp.interpret_unifFin, hden, evalRand]

/-- **General all-event statistical closeness for `unifFin` simulation.** Replacing each
`unifFin n` instruction by fair-coin modular sampling `sampleModNat (n.size + prec) (n + 1)` gives
output distribution within `(R : ℝ≥0∞) / 2 ^ prec` of `evalRand w p T s` whenever at most `R` `rand`
calls are made on any path. -/
theorem closeTo_evalRand_runRandSim {w prec T R : ℕ} {p : Program B r} {cfg : FiniteRandCfg B r}
    {s : State r} (hden : cfg.denote = .running s) (hcalls : RandCallsBounded w p s T R) :
    CloseTo (evalRand w p T s)
      ((ProbComp.eval (runRandSim w prec p T cfg)).map FiniteRandCfg.denote)
      ((R : ℝ≥0∞) / 2 ^ prec) := by
  have hcalls' : OracleComp.IsCostBounded (fun _ => 1) (runRand w p T cfg.denote) R := hden ▸ hcalls
  have h1 := OracleComp.closeTo_run_interpret_simulation_readOnly (cost := fun _ => 1)
    (oracle := fun n (_ : Unit) => (·, ()) <$> PMF.uniformOfFintype (Fin (n + 1)))
    (oracle' := fun _ n => ProbComp.eval (approxFin prec n))
    (relate := fun _ => PMF.pure ()) (ε := (1 : ℝ≥0∞) / 2 ^ prec)
    (step := fun n _ => by
      have hm := (dist_approxFin_unifFin_le prec n).map (fun x : Fin (n + 1) => (x, ()))
      have heq : (((·, ()) <$> PMF.uniformOfFintype (Fin (n + 1))).bind fun x =>
          (PMF.pure ()).map (x.1, ·)) =
          PMF.map (fun x : Fin (n + 1) => (x, ())) (PMF.uniformOfFintype (Fin (n + 1))) := by
        ext ⟨a, b⟩; simp [PMF.bind_apply, PMF.map_apply]
      rw [heq]; simpa only [PMF.pure_bind, Nat.cast_one, one_mul] using hm)
    (runRand w p T cfg.denote) hcalls' ()
  have hL : ((OracleComp.interpret (m := StateT Unit PMF)
      (fun n (_ : Unit) => (·, ()) <$> PMF.uniformOfFintype (Fin (n + 1)))
      (runRand w p T cfg.denote)).run ()).map Prod.fst = evalRand w p T s := by
    rw [OracleComp.run_interpret_stateless, hden, evalRand, ProbComp.eval,
      OracleComp.evalWith_eq_interpret]
    have hfst : ∀ q : PMF (RandCfg r), PMF.map Prod.fst ((·, ()) <$> q) = q := fun q => by
      change PMF.map Prod.fst (PMF.map (·, ()) q) = q
      rw [PMF.map_comp]; exact PMF.map_id q
    rw [hfst]
    exact congrArg (OracleComp.interpret · _) (funext fun _ => by simp [ProbComp.unifOracle])
  have hR : ((PMF.pure ()).bind fun (_ : Unit) =>
      OracleComp.interpret (fun n => ProbComp.eval (approxFin prec n))
        (runRand w p T cfg.denote)) =
      (ProbComp.eval (runRandSim w prec p T cfg)).map FiniteRandCfg.denote := by
    rw [PMF.pure_bind, ← ProbComp.eval_map, runRandSim_eq_interpret_runRand,
      ProbComp.eval, OracleComp.evalWith_eq_interpret, OracleComp.interpret_interpret]
    exact congrArg (OracleComp.interpret · _) (funext fun _ => by
      simp [ProbComp.eval, OracleComp.evalWith_eq_interpret])
  rw [hL, hR] at h1
  simpa only [mul_one_div] using h1

private theorem stepRand_isQueryBounded_one (w : ℕ) (p : Program B r) (cfg : RandCfg r) :
    (stepRand w p cfg).IsQueryBounded 1 := by
  rcases cfg with s | ⟨v, d⟩ | _
  · by_cases hr : ∃ dst src, p[s.pc]? = some (.rand dst src)
    · obtain ⟨dst, src, hpc⟩ := hr
      by_cases hfit : Fits w (s.data.regs src)
      · rw [stepRand_rand_of_fits hpc hfit]
        simpa only [Nat.add_zero] using (ProbComp.isQueryBounded_unifFin _).bind fun _ => .pure _ 0
      · exact stepRand_rand_of_not_fits hpc hfit ▸ .pure _ 1
    · exact stepRand_eq_ofOutcome_of_ne_rand (fun _ _ h => hr ⟨_, _, h⟩) ▸ .pure _ 1
  · exact .pure _ 1
  · exact .pure _ 1

/-- Every `T`-step run makes at most `T` `rand` calls. -/
theorem runRand_isQueryBounded_steps (w T : ℕ) (p : Program B r) (s : State r) :
    RandCallsBounded w p s T T := by
  rw [RandCallsBounded, runRand_eq_iterate_stepRand]
  simpa only [Nat.mul_one] using
    OracleComp.IsCostBounded.iterate (stepRand_isQueryBounded_one w p) T (.running s)

end RandSim

/-! ## Tidy fair-coin bit-sampling kernel -/

section TidySample

private noncomputable def tidySampleList :
    Turing.MultiTapePTM 0 Bool (Unit ⊕ RewindState) Empty :=
  uniformListMachine.seq (ofDeterministic (rewindInput Bool))

private theorem tidySampleList_seq_halting (x out₀ : List Bool) :
    ∀ r ∈ (ProbComp.eval (uniformListMachine.runClosedConfigFrom (x.length + 1)
      (UniformListMachine.config x (some ()) 0 out₀ (Nat.zero_le _)))).support,
      r.tapes.state = none := by
  intro r hr
  rw [UniformListMachine.eval_run_config x x.length 0 out₀ (Nat.zero_add _)] at hr
  obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  rfl

private theorem tidySampleList_rew_halting (x out₀ : List Bool) :
    ∀ r ∈ (ProbComp.eval (uniformListMachine.runClosedConfigFrom (x.length + 1)
      (UniformListMachine.config x (some ()) 0 out₀ (Nat.zero_le _)))).support,
      ∀ final ∈ (ProbComp.eval ((ofDeterministic (rewindInput Bool)).runClosedConfigFrom
        (x.length + 2)
        (Turing.MultiTapeMachine.Sequential.start (ofDeterministic (rewindInput Bool))
          r))).support,
        final.tapes.state = none := by
  intro r hr final hfinal
  rw [UniformListMachine.eval_run_config x x.length 0 out₀ (Nat.zero_add _)] at hr
  obtain ⟨tail, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  rw [eval_runClosedConfigFrom_ofDeterministic, PMF.mem_support_pure_iff] at hfinal
  rw [hfinal]
  have hrew := Turing.MultiTapeTM.runFrom_rewindInput (input := x) ⟨x.length + 1, by omega⟩
    Fin.elim0 Fin.elim0 (out₀ ++ tail)
  simpa only [Turing.MultiTapeMachine.Sequential.start, UniformListMachine.config,
    Turing.Cfg.withState, Turing.MultiTapePTM.ofDeterministic, Nat.add_sub_cancel] using
    congrArg Turing.Cfg.state hrew

private theorem tidySampleList_map_eq (x out₀ : List Bool) {OracleState : Type} (s : OracleState) :
    PMF.map
      (fun p : Turing.MultiTapeMachine.Config 0 Bool (Unit ⊕ RewindState) Empty x × OracleState =>
        (p.1.tapes, p.2))
      ((ProbComp.eval (tidySampleList.runClosedConfigFrom ((x.length + 1) + (x.length + 2))
        (Turing.MultiTapeMachine.Sequential.left (ofDeterministic (rewindInput Bool))
          (UniformListMachine.config x (some ()) 0 out₀ (Nat.zero_le _))))).map (·, s)) =
      PMF.map (fun tail =>
          (Turing.wordsCfg x (none : Option (Unit ⊕ RewindState)) (fun _ => []) (out₀ ++ tail), s))
        (ProbComp.eval (BitString.sampleList x.length)) := by
  have hseq := eval_runClosedConfigFrom_seq uniformListMachine (ofDeterministic (rewindInput Bool))
    (UniformListMachine.config x (some ()) 0 out₀ (Nat.zero_le _))
    (x.length + 1) (x.length + 2)
    (tidySampleList_seq_halting x out₀) (tidySampleList_rew_halting x out₀)
  simp only [PMF.map_comp, Function.comp_def, tidySampleList, hseq,
    UniformListMachine.eval_run_config x x.length 0 out₀ (Nat.zero_add _), Bind.bind,
    PMF.map_bind, PMF.bind_map, BitString.eval_sampleList]
  congr 1 with tail : 1
  rw [eval_runClosedConfigFrom_ofDeterministic]
  simp only [PMF.map, PMF.pure_bind]
  have hrew := Turing.MultiTapeTM.runFrom_rewindInput (input := x) ⟨x.length + 1, by omega⟩
    Fin.elim0 Fin.elim0 (out₀ ++ tail)
  simp only [Turing.MultiTapeMachine.Sequential.right, Turing.MultiTapeMachine.Sequential.start,
    UniformListMachine.config, Turing.Cfg.mapState, Turing.Cfg.withState,
    Turing.MultiTapePTM.ofDeterministic, Turing.wordsCfg, Nat.add_sub_cancel] at hrew ⊢
  refine congrArg (PMF.pure ∘ fun t => (t, s)) ?_
  refine Turing.Cfg.ext (by simp [congrArg Turing.Cfg.state hrew])
    (by dsimp only; exact congrArg Turing.Cfg.inputPos hrew)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    (by dsimp only; exact congrArg Turing.Cfg.output hrew)

private theorem tidySampleList_computesTidily (x : List Bool) :
    tidySampleList.ComputesTidily x (2 * x.length + 3)
      (ProbOracleComp.sample (BitString.sampleList x.length)) := by
  intro out₀ OracleState oracle s cfg htapes _
  rw [runOracleConfigFrom_empty, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_sample]
  have hcfg : cfg = Turing.MultiTapeMachine.Sequential.left (ofDeterministic (rewindInput Bool))
      (UniformListMachine.config x (some ()) 0 out₀ (Nat.zero_le _)) := by
    refine Turing.MultiTapeMachine.Config.ext (htapes.trans ?_) (funext fun op => op.elim)
    simp only [Turing.wordsCfg, Turing.MultiTapeMachine.Sequential.left, UniformListMachine.config]
    congr 1 <;> funext i <;> exact Fin.elim0 i
  have hseq := eval_runClosedConfigFrom_seq uniformListMachine (ofDeterministic (rewindInput Bool))
    (UniformListMachine.config x (some ()) 0 out₀ (Nat.zero_le _))
    (x.length + 1) (x.length + 2)
    (tidySampleList_seq_halting x out₀) (tidySampleList_rew_halting x out₀)
  rw [show 2 * x.length + 3 = (x.length + 1) + (x.length + 2) by omega, hcfg]
  refine ⟨by simpa [PMF.map_comp, Function.comp_def] using tidySampleList_map_eq x out₀ s,
    fun final hfinal => ?_⟩
  rw [PMF.mem_support_map_iff] at hfinal
  obtain ⟨f, hf, hfeq⟩ := hfinal
  rw [tidySampleList, hseq] at hf
  simp only [Bind.bind, PMF.mem_support_bind_iff] at hf
  obtain ⟨r, hr, hf'⟩ := hf
  rw [UniformListMachine.eval_run_config x x.length 0 out₀ (Nat.zero_add _)] at hr
  obtain ⟨tail, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  simp only [PMF.mem_support_map_iff, eval_runClosedConfigFrom_ofDeterministic,
    PMF.mem_support_pure_iff, exists_eq_left] at hf'
  obtain rfl := hf'
  rw [← (Prod.mk.inj hfeq).1]
  simp [Turing.MultiTapeMachine.Sequential.right, Turing.MultiTapeMachine.Sequential.start,
    UniformListMachine.config, Turing.Cfg.mapState, Turing.Cfg.withState,
    Turing.MultiTapePTM.ofDeterministic]

end TidySample

/-! ## Loop-state step degrees and clocked multi-step simulation -/

section LoopStep

variable {B : Basis} {r : ℕ}

private theorem cfgOfResult_degree :
    ComputableInDegree
      (fun q : FiniteState B.genericModel r × FiniteState.Result B.genericModel r =>
        cfgOfResult q.1 q.2)
      (encProd (FiniteState.encoding B.encoding) (FiniteState.resultEncoding B.encoding))
      (FiniteRandCfg.encoding B r) 1 1 := by
  let encFS := FiniteState.encoding (r := r) B.encoding
  let encOpt := encSilentOption (encProd (encSilentOption encNat) encFS)
  have hLeft : Turing.MultiTapeTM.ComputableInO
      (fun q : FiniteState B.genericModel r × FiniteState B.genericModel r =>
        some ((none : Option ℕ), q.2))
      (encProd encFS encFS) encOpt
      (fun q => (encProd encFS encFS q).length) (fun q => (encProd encFS encFS q).length) :=
    (ComputableInDegree.optionSome (enc₁ := encProd (encSilentOption encNat) encFS).comp
      ((ComputableInDegree.const (none : Option ℕ)).prod
        (ComputableInDegree.snd encFS encFS))).inO_one
  have hRight : Turing.MultiTapeTM.ComputableInO
      (fun q : FiniteState B.genericModel r × ℕ => some (some q.2, q.1))
      (encProd encFS encNat) encOpt
      (fun q => (encProd encFS encNat q).length) (fun q => (encProd encFS encNat q).length) :=
    (ComputableInDegree.optionSome (enc₁ := encProd (encSilentOption encNat) encFS).comp
      ((ComputableInDegree.optionSome (enc₁ := encNat).comp
        (ComputableInDegree.snd encFS encNat)).prod (ComputableInDegree.fst encFS encNat))).inO_one
  have hSum := Turing.MultiTapeTM.ComputableInO.sumElimSnd hLeft hRight
  have hOpt := Turing.MultiTapeTM.ComputableInO.optionElimSnd
    (Turing.MultiTapeTM.ComputableInO.const (encIn := encFS)
      (none : Option (Option ℕ × FiniteState B.genericModel r))) hSum
  have hMono : Turing.MultiTapeTM.ComputableInO
      (fun q : FiniteState B.genericModel r × Option (FiniteState B.genericModel r ⊕ ℕ) =>
        q.2.elim none (Sum.elim (fun fs' => some (none, fs')) (fun v => some (some v, q.1))))
      (encProd encFS (FiniteState.resultEncoding B.encoding)) encOpt
      (fun q => (encProd encFS (FiniteState.resultEncoding B.encoding) q).length + 1)
      (fun q => (encProd encFS (FiniteState.resultEncoding B.encoding) q).length + 1) := by
    refine hOpt.mono 4 (fun q => ?_) (fun q => ?_) <;>
    · rcases q with ⟨fs, _ | (fs' | v)⟩ <;>
        simp only [encFS, Basis.encoding, length_encProd, encSilentOption, encOption, encSum,
          Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr,
          List.length_cons, Function.Embedding.coeFn_mk] <;> omega
  have hDeg : ComputableInDegree
      (fun q : FiniteState B.genericModel r × Option (FiniteState B.genericModel r ⊕ ℕ) =>
        q.2.elim none (Sum.elim (fun fs' => some (none, fs')) (fun v => some (some v, q.1))))
      (encProd encFS (FiniteState.resultEncoding B.encoding)) encOpt 1 1 :=
    hMono.computableInDegree ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl
  exact hDeg.of_enc_eq fun q => by
    rcases q with ⟨fs, _ | (_ | _)⟩ <;>
      rfl

/-- `detStepFinite` has time degree `max 3 d` and output degree `1` whenever the basis primitives
have degree `d`. -/
theorem detStepFinite_degree_of_hasDegree (N : B.genericModel.NativePrimitives B.encoding)
    (p : Program B r) {d : ℕ} (hN : N.HasDegree d) :
    ComputableInDegree (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r)
      (max 3 d) 1 := by
  let D := max 3 d
  have hD : 3 ≤ D := le_max_left _ _
  have hc := FiniteState.stepCertificate_hasDegree B.encoding N p.toGeneric
    (hN.mono (le_max_right _ _)) hD
  have hstep : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => FiniteState.step q.1 p.toGeneric q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteState.resultEncoding B.encoding)
      D 1 :=
    ⟨((FiniteState.stepCertificate B.encoding N p.toGeneric).computes.computableInDegree
      hc.time hc.space le_rfl).1, hc.length⟩
  have hcomp := cfgOfResult_degree.comp
    ((ComputableInDegree.snd encUnary (FiniteState.encoding B.encoding)).prod hstep)
  exact (hcomp.mono (by omega) (by omega)).of_enc_eq fun _ => rfl

/-- `detStepFinite` has some concrete degree `(D, D)` with `D ≥ 3` whenever every checked basis
operation is computable in polynomial time. -/
theorem detStepFinite_degree_of_polyTime
    (hop : ∀ op : B.Op, Turing.MultiTapeTM.ComputableInPolyTime (B.genericModel.checkedOp op)
      encWidthOperands (encSilentOption encNat))
    (p : Program B r) :
    ∃ D ≥ 3, ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D D := by
  obtain ⟨D₀, e₀, hstep0⟩ := (FiniteState.step_polyTime B.encoding
    (B.nativePrimitivesOfPolyTime hop) p.toGeneric
    (B.nativePrimitivesOfPolyTime_isPolynomial hop)).exists_degree
  let D := max 3 (max D₀ e₀)
  have hstep := hstep0.mono (d' := D) (e' := D) (le_max_left D₀ e₀ |>.trans (le_max_right 3 _))
    (le_max_right D₀ e₀ |>.trans (le_max_right 3 _))
  refine ⟨D, le_max_left 3 _, ?_⟩
  have hcomp := cfgOfResult_degree.comp
    ((ComputableInDegree.snd encUnary (FiniteState.encoding B.encoding)).prod hstep)
  exact (hcomp.mono (by omega) (by omega)).of_enc_eq fun _ => rfl

/-- Clocked simulation loop state carrying remaining instructions, word size, modular precision,
and current finite randomized configuration. -/
@[ext] structure LoopState (B : Basis) (r : ℕ) where
  /-- Remaining instructions to execute. -/
  remaining : ℕ
  /-- Word width parameter for overflow checks. -/
  width : ℕ
  /-- Modular sampling precision `prec`. -/
  prec : ℕ
  /-- Current finite randomized configuration. -/
  cfg : FiniteRandCfg B r

private def LoopState.toTuple : LoopState B r ≃ ℕ × ((ℕ × ℕ) × FiniteRandCfg B r) where
  toFun s := (s.remaining, ((s.width, s.prec), s.cfg))
  invFun t := ⟨t.1, t.2.1.1, t.2.1.2, t.2.2⟩
  left_inv s := by cases s; rfl
  right_inv t := by rcases t with ⟨_, ⟨_, _⟩, _⟩; rfl

/-- Binary encoding of `LoopState`: `remaining` in binary, `(width, prec)` in unary, and `cfg`
via `FiniteRandCfg.encoding`. -/
noncomputable def loopStateEnc (B : Basis) (r : ℕ) : LoopState B r ↪ List Bool :=
  LoopState.toTuple.toEmbedding.trans
    (encProd encNat (encProd (encProd encUnary encUnary) (FiniteRandCfg.encoding B r)))

/-- Encoding equation for `LoopState` constructors. -/
theorem loopStateEnc_mk (rem w pr : ℕ) (cfg : FiniteRandCfg B r) :
    loopStateEnc B r ⟨rem, w, pr, cfg⟩ =
      encProd encNat (encProd (encProd encUnary encUnary) (FiniteRandCfg.encoding B r))
        (rem, ((w, pr), cfg)) := by
  rfl

/-- Explicit uniform upper bound on the encoded bit length of `LoopState` throughout a `T`-step
run starting from at most `E` memory entries. -/
def loopBound (r L w prec E T : ℕ) : ℕ :=
  2 * (encNat T).length + 4 * w + 2 * prec + randCfgBound r L w (E + T) + 12

theorem loopBound_le (r L w prec E T : ℕ) :
    loopBound r L w prec E T ≤
      (2 * (encNat L).length + 4 * r + 14) * ((E + T + 1) * (w + 1)) +
        6 * w + 2 * prec + 2 * (encNat T).length + 17 := by
  have hst := stateBound_le r L w (E + T)
  simp only [loopBound, randCfgBound]
  omega

/-- Monotonicity of `randCfgBound` in the sparse-memory entry bound `E`. -/
theorem randCfgBound_mono {r L w E E' : ℕ} (h : E ≤ E') :
    randCfgBound r L w E ≤ randCfgBound r L w E' := by
  simp only [randCfgBound, stateBound]
  gcongr

/-- `randCfgBound` at `E + T` fits within `loopBound`. -/
theorem randCfgBound_le_loopBound (r L w prec E T : ℕ) :
    randCfgBound r L w (E + T) ≤ loopBound r L w prec E T := by
  simp only [loopBound]
  omega

/-- Monotonicity of `loopBound` in the initial sparse-memory entry bound `E`. -/
theorem loopBound_mono {r L w prec E E' T : ℕ} (h : E ≤ E') :
    loopBound r L w prec E T ≤ loopBound r L w prec E' T := by
  have := randCfgBound_mono (r := r) (L := L) (w := w) (Nat.add_le_add_right h T)
  simp only [loopBound]
  omega

/-- Uniform step-bounded length estimate for `LoopState` throughout a `T`-step run. -/
theorem length_loopStateEnc_le_add {c n T w prec L E : ℕ} {cfg : FiniteRandCfg B r}
    (hc : c ≤ T) (hn : n ≤ T) (hcfg : cfg.BoundedIn w L (E + n)) :
    (loopStateEnc B r ⟨c, w, prec, cfg⟩).length ≤ loopBound r L w prec E T := by
  have hcl := length_encNat_mono hc
  have hcfgl := (FiniteRandCfg.length_encoding_le hcfg).trans
    (randCfgBound_mono (Nat.add_le_add_left hn E))
  simp only [loopStateEnc, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    LoopState.toTuple, Equiv.coe_fn_mk, loopBound, length_encProd, encUnary_apply,
    List.length_replicate]
  omega

/-- Polynomial-time bound on `loopBound` in terms of `E + steps + 1`, `w + 1`, and `prec + 1`. -/
theorem loopBound_le_mul (p : Program B r) {words : List ℕ} (w steps prec : ℕ) :
    loopBound r (labelBound p.toGeneric) w prec (words.length + 1) steps ≤
      (4 * (encNat (labelBound p.toGeneric)).length + 8 * r + 45) *
        ((words.length + steps + 1) * (w + 1) + prec + 1) := by
  set X := (words.length + steps + 1) * (w + 1) + prec + 1
  set K₀ := 2 * (encNat (labelBound p.toGeneric)).length + 4 * r + 14
  have hlb := loopBound_le r (labelBound p.toGeneric) w prec (words.length + 1) steps
  have htlen := Turing.MultiTapeTM.length_encNat_le_self steps
  have hw1 : 1 ≤ w + 1 := by omega
  have hmul : (words.length + 1 + steps + 1) * (w + 1) ≤ 2 * X := by
    have h1 : words.length + 1 + steps + 1 ≤ 2 * (words.length + steps + 1) := by omega
    calc (words.length + 1 + steps + 1) * (w + 1)
        ≤ (2 * (words.length + steps + 1)) * (w + 1) := Nat.mul_le_mul_right _ h1
      _ = 2 * ((words.length + steps + 1) * (w + 1)) := by ring
      _ ≤ 2 * X := by dsimp only [X]; omega
  have hlin : 6 * w + 2 * prec + 2 * steps + 17 ≤ 17 * X := by
    have hws : w ≤ (words.length + steps + 1) * (w + 1) := by nlinarith
    have hst : steps ≤ (words.length + steps + 1) * (w + 1) := by nlinarith
    dsimp only [X] at *; omega
  have hm := Nat.mul_le_mul_left K₀ hmul
  dsimp only [K₀] at hm
  nlinarith

/-! ### Named-field degree certificates for `FiniteState`, `FiniteRandCfg`, and `LoopState` -/

private theorem fsFields_degree :
    ComputableInDegree
      (fun fs : FiniteState B.genericModel r => (fs.pc, (fs.regs, (fs.default, fs.memory))))
      (FiniteState.encoding B.encoding)
      (encProd encNat (encProd (encPi encNat)
        (encProd encNat (SparseMemory.encoding encNat encNat)))) 1 1 :=
  .of_eq fun _ => rfl

private theorem fsPack_degree :
    ComputableInDegree
      (fun x : ℕ × ((Fin r → ℕ) × (ℕ × SparseMemory ℕ ℕ)) =>
        ({ pc := x.1, regs := x.2.1, default := x.2.2.1,
           memory := x.2.2.2 } : FiniteState B.genericModel r))
      (encProd encNat (encProd (encPi encNat)
        (encProd encNat (SparseMemory.encoding encNat encNat))))
      (FiniteState.encoding B.encoding) 1 1 :=
  .of_eq fun _ => rfl

private theorem loopState_remaining_degree :
    ComputableInDegree (fun s : LoopState B r => s.remaining) (loopStateEnc B r) encNat 1 1 :=
  ((ComputableInDegree.fst encNat _).of_encIn_eq LoopState.toTuple fun _ => rfl).of_enc_eq
    fun _ => rfl

private theorem loopState_width_degree :
    ComputableInDegree (fun s : LoopState B r => s.width) (loopStateEnc B r) encUnary 1 1 :=
  (((ComputableInDegree.fst encUnary encUnary).comp
    ((ComputableInDegree.fst (encProd encUnary encUnary) (FiniteRandCfg.encoding B r)).comp
      (ComputableInDegree.snd encNat _))).mono (d' := 1) (e' := 1)
    (by omega) (by omega) |>.of_encIn_eq LoopState.toTuple fun _ => rfl).of_enc_eq fun _ => rfl

private theorem loopState_prec_degree :
    ComputableInDegree (fun s : LoopState B r => s.prec) (loopStateEnc B r) encUnary 1 1 :=
  (((ComputableInDegree.snd encUnary encUnary).comp
    ((ComputableInDegree.fst (encProd encUnary encUnary) (FiniteRandCfg.encoding B r)).comp
      (ComputableInDegree.snd encNat _))).mono (d' := 1) (e' := 1)
    (by omega) (by omega) |>.of_encIn_eq LoopState.toTuple fun _ => rfl).of_enc_eq fun _ => rfl

private theorem loopState_cfg_degree :
    ComputableInDegree (fun s : LoopState B r => s.cfg)
      (loopStateEnc B r) (FiniteRandCfg.encoding B r) 1 1 :=
  (((ComputableInDegree.snd (encProd encUnary encUnary) (FiniteRandCfg.encoding B r)).comp
    (ComputableInDegree.snd encNat _)).mono (d' := 1) (e' := 1)
    (by omega) (by omega) |>.of_encIn_eq LoopState.toTuple fun _ => rfl).of_enc_eq fun _ => rfl

private theorem loopState_pack_degree {α : Type} {eα : α ↪ List Bool} {d e : ℕ}
    {rem w pr : α → ℕ} {c : α → FiniteRandCfg B r}
    (hrem : ComputableInDegree rem eα encNat d e)
    (hw : ComputableInDegree w eα encUnary d e)
    (hpr : ComputableInDegree pr eα encUnary d e)
    (hc : ComputableInDegree c eα (FiniteRandCfg.encoding B r) d e) :
    ComputableInDegree (fun a => (⟨rem a, w a, pr a, c a⟩ : LoopState B r))
      eα (loopStateEnc B r) d e :=
  (((hrem.prod ((hw.prod hpr).prod hc)).mono (d' := d) (e' := e)
    (by simp only [Nat.max_self]; omega) (by simp only [Nat.max_self]; omega)).of_enc_eq
    fun _ => rfl)

private theorem prod_fs_pc_degree {α : Type} (eα : α ↪ List Bool) :
    ComputableInDegree (fun q : α × FiniteState B.genericModel r => q.2.pc)
      (encProd eα (FiniteState.encoding B.encoding)) encNat 1 1 :=
  ((ComputableInDegree.fst _ _).comp ((fsFields_degree (B := B) (r := r).comp
    (.snd eα (FiniteState.encoding B.encoding))).mono (d' := 1) (e' := 1)
      (by omega) (by omega))).mono
    (d' := 1) (e' := 1) (by omega) (by omega)

private theorem prod_fs_regs_degree {α : Type} (eα : α ↪ List Bool) :
    ComputableInDegree (fun q : α × FiniteState B.genericModel r => q.2.regs)
      (encProd eα (FiniteState.encoding B.encoding)) (encPi encNat) 1 1 :=
  ((ComputableInDegree.fst _ _).comp ((ComputableInDegree.snd _ _).comp
    ((fsFields_degree (B := B) (r := r).comp (.snd eα (FiniteState.encoding B.encoding))).mono
      (d' := 1) (e' := 1) (by omega) (by omega)))).mono
    (d' := 1) (e' := 1) (by omega) (by omega)

private theorem prod_fs_dm_degree {α : Type} (eα : α ↪ List Bool) :
    ComputableInDegree (fun q : α × FiniteState B.genericModel r => (q.2.default, q.2.memory))
      (encProd eα (FiniteState.encoding B.encoding))
      (encProd encNat (SparseMemory.encoding encNat encNat)) 1 1 :=
  ((ComputableInDegree.snd _ _).comp ((ComputableInDegree.snd _ _).comp
    ((fsFields_degree (B := B) (r := r).comp (.snd eα (FiniteState.encoding B.encoding))).mono
      (d' := 1) (e' := 1) (by omega) (by omega)))).mono
    (d' := 1) (e' := 1) (by omega) (by omega)

private theorem prod_fs_reg_degree {α : Type} (eα : α ↪ List Bool) (src : Fin r) :
    ComputableInDegree (fun q : α × FiniteState B.genericModel r => q.2.regs src)
      (encProd eα (FiniteState.encoding B.encoding)) encNat 1 1 :=
  ((((ComputableInO.pi_apply encNat src).computableInDegree
    ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl :
      ComputableInDegree _ _ _ 1 1)).comp (prod_fs_regs_degree eα)).mono
    (d' := 1) (e' := 1) (by omega) (by omega)

/-- Totalized scalar output `FiniteRandCfg.outputD` has degree `(1, 1)`. -/
theorem finiteRandCfg_outputD_degree :
    ComputableInDegree (FiniteRandCfg.outputD (B := B) (r := r))
      (FiniteRandCfg.encoding B r) encNat 1 1 := by
  let encFS := FiniteState.encoding (r := r) B.encoding
  let encOpt := encSilentOption (encProd (encSilentOption encNat) encFS)
  have hval : ComputableInDegree
      (fun q : (FiniteRandCfg B r × (Option ℕ × FiniteState B.genericModel r)) × ℕ => q.2)
      (encProd (encProd (FiniteRandCfg.encoding B r)
        (encProd (encSilentOption encNat) encFS)) encNat) encNat 1 1 :=
    ComputableInDegree.snd _ encNat
  have hInner : ComputableInDegree
      (fun q : FiniteRandCfg B r × (Option ℕ × FiniteState B.genericModel r) => q.2.1.getD 0)
      (encProd (FiniteRandCfg.encoding B r) (encProd (encSilentOption encNat) encFS)) encNat 1 1 :=
    (ComputableInDegree.optionElim_le (encC := encNat) (d := 1) (e := 1)
      (body := fun (_ : FiniteRandCfg B r × (Option ℕ × FiniteState B.genericModel r))
        (v : ℕ) => v)
      ((ComputableInDegree.fst (encSilentOption encNat) encFS).comp
        (ComputableInDegree.snd (FiniteRandCfg.encoding B r) _))
      (ComputableInDegree.const 0) hval (by decide) (by decide)).of_enc_eq
      fun q => by rcases q with ⟨_, _ | v, _⟩ <;> rfl
  have hOuter : ComputableInDegree
      (fun cfg : FiniteRandCfg B r => (FiniteRandCfg.toOption cfg).elim 0 (fun p => p.1.getD 0))
      (FiniteRandCfg.encoding B r) encNat 1 1 :=
    ComputableInDegree.optionElim_le (encC := encNat) (d := 1) (e := 1)
      (body := fun (_ : FiniteRandCfg B r) (p : Option ℕ × FiniteState B.genericModel r) =>
        p.1.getD 0)
      (((ComputableInDegree.id' (enc := encOpt)).of_encIn_eq FiniteRandCfg.toOption
        fun _ => rfl).of_enc_eq fun _ => rfl)
      (ComputableInDegree.const 0) hInner (by decide) (by decide)
  exact hOuter.of_enc_eq fun cfg => by cases cfg <;> rfl

/-- Extract any `(1, 1)` `FiniteRandCfg` observation from `LoopState`. -/
theorem extract_loop_degree {γ : Type} {encOut : γ ↪ List Bool}
    {ext : FiniteRandCfg B r → γ}
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ComputableInDegree (fun s : LoopState B r => ext s.cfg) (loopStateEnc B r) encOut 1 1 :=
  (hext.comp loopState_cfg_degree).mono (d' := 1) (e' := 1) (by decide) (by decide)

/-- Single shared degree theorem for `randDispatchAt`: given a fallback computation and uniform
per-instruction `.rand` branch handler, `randDispatchAt` has degree `(D, e)`. -/
private theorem randDispatchAt_degree {α γ : Type} {eα : α ↪ List Bool} {eγ : γ ↪ List Bool}
    {D e : ℕ} (hD : 1 ≤ D)
    {fallback : α × FiniteState B.genericModel r → γ}
    (hfb : ComputableInDegree fallback (encProd eα (FiniteState.encoding B.encoding)) eγ D e)
    {onRand : Fin r → Fin r → α × FiniteState B.genericModel r → γ}
    (honRand : ∀ dst src,
      ComputableInDegree (onRand dst src) (encProd eα (FiniteState.encoding B.encoding)) eγ D e)
    (sub : Program B r) (pos : ℕ) :
    ComputableInDegree
      (fun q : α × FiniteState B.genericModel r =>
        randDispatchAt q.2 (fallback q) (fun dst src => onRand dst src q) sub pos)
      (encProd eα (FiniteState.encoding B.encoding)) eγ D e := by
  have hpc := prod_fs_pc_degree (B := B) (r := r) eα
  induction sub generalizing pos with
  | nil => exact hfb
  | cons instr rest ih =>
    cases instr with
    | rand dst src =>
      have hcondEq : ComputableInDegree
          (fun q : α × FiniteState B.genericModel r => decide (q.2.pc = pos))
          (encProd eα (FiniteState.encoding B.encoding)) encBool 1 1 :=
        (ComputableInDegree.natEq.comp (hpc.prod (ComputableInDegree.const pos))).mono
          (d' := 1) (e' := 1) (by omega) (by omega)
      exact (ComputableInDegree.ite_le hcondEq (honRand dst src) (ih (pos + 1))
        (by omega) (by omega)).of_enc_eq fun q => by simp [randDispatchAt]
    | op _ | jump _ | branch _ _ | halt _ => exact ih (pos + 1)

private theorem randBitLenAux_degree (p : Program B r) :
    ComputableInDegree
      (fun q : LoopState B r × FiniteState B.genericModel r =>
        randDispatchAt q.2 0
          (fun _ src => if Fits q.1.width (q.2.regs src) then (q.2.regs src).size + q.1.prec else 0)
          p 0)
      (encProd (loopStateEnc B r) (FiniteState.encoding B.encoding)) encUnary 2 1 := by
  let encL := loopStateEnc B r
  let encFS := FiniteState.encoding (r := r) B.encoding
  let encIn := encProd encL encFS
  have hw := (loopState_width_degree.comp (ComputableInDegree.fst encL encFS)).mono
    (d' := 1) (e' := 1) (by omega) (by omega)
  have hp := (loopState_prec_degree.comp (ComputableInDegree.fst encL encFS)).mono
    (d' := 1) (e' := 1) (by omega) (by omega)
  refine randDispatchAt_degree (by omega)
    ((ComputableInDegree.const (encIn := encIn) (encMid := encUnary) 0).mono
      (d' := 2) (e' := 1) (by omega) (by omega))
    (fun _ src => ?_) p 0
  have hreg := prod_fs_reg_degree (B := B) (r := r) encL src
  have hcondFit : ComputableInDegree
      (fun q : LoopState B r × FiniteState B.genericModel r =>
        decide (Fits q.1.width (q.2.regs src)))
      encIn encBool 2 1 :=
    (fits_degree.comp (hw.prod hreg)).mono (d' := 2) (e' := 1) (by omega) (by omega)
  have hsize : ComputableInDegree
      (fun q : LoopState B r × FiniteState B.genericModel r => (q.2.regs src).size)
      encIn encUnary 1 1 :=
    ((((ComputableInO.lengthUnary.comp_enc encNat).computableInDegree
      ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl :
        ComputableInDegree _ _ _ 1 1).comp hreg).mono
      (d' := 1) (e' := 1) (by omega) (by omega)).of_enc_eq fun q => by
      simp [encNat_apply, Nat.size_eq_bits_len]
  exact (ComputableInDegree.ite_le hcondFit
    (ComputableInDegree.unaryAdd hsize hp (d := 1) (e := 1) (by omega) (by omega))
    (ComputableInDegree.const 0) (by omega) (by omega)).of_enc_eq fun q => by simp

private theorem loopStepBitLen_degree (p : Program B r) :
    ComputableInDegree
      (fun s : LoopState B r =>
        if decide (s.remaining = 0) then 0 else stepBitLen s.width s.prec p s.cfg)
      (loopStateEnc B r) encUnary 2 1 := by
  let encL := loopStateEnc B r
  let encFS := FiniteState.encoding (r := r) B.encoding
  have hrem0 : ComputableInDegree (fun s : LoopState B r => decide (s.remaining = 0))
      encL encBool 1 1 :=
    (ComputableInDegree.natIsZero.comp loopState_remaining_degree).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hopt : ComputableInDegree
      (fun s : LoopState B r => FiniteRandCfg.toOption s.cfg)
      encL (encSilentOption (encProd (encSilentOption encNat) encFS)) 1 1 :=
    loopState_cfg_degree.of_enc_eq fun _ => rfl
  have hbody : ComputableInDegree
      (fun q : LoopState B r × (Option ℕ × FiniteState B.genericModel r) =>
        q.2.1.elim
          (randDispatchAt q.2.2 0 (fun _ src =>
            if Fits q.1.width (q.2.2.regs src) then (q.2.2.regs src).size + q.1.prec else 0) p 0)
          (fun _ => 0))
      (encProd encL (encProd (encSilentOption encNat) encFS)) encUnary 2 1 :=
    ComputableInDegree.optionElim_le (d := 2) (e := 1)
      ((ComputableInDegree.fst _ encFS).comp (ComputableInDegree.snd encL _))
      (((randBitLenAux_degree p).comp ((ComputableInDegree.fst encL _).prod
        ((ComputableInDegree.snd _ encFS).comp (ComputableInDegree.snd encL _)))).mono
        (d' := 2) (e' := 1) (by omega) (by omega))
      (ComputableInDegree.const 0)
      (by simp only [one_mul, Nat.max_self]; omega)
      (by simp only [one_mul, Nat.max_self]; omega)
  have hstep' : ComputableInDegree
      (fun s : LoopState B r =>
        (FiniteRandCfg.toOption s.cfg).elim 0
          (fun x => x.1.elim
            (randDispatchAt x.2 0 (fun _ src =>
              if Fits s.width (x.2.regs src) then (x.2.regs src).size + s.prec else 0) p 0)
            (fun _ => 0)))
      encL encUnary 2 1 :=
    ComputableInDegree.optionElim_le (d := 2) (e := 1) hopt (ComputableInDegree.const 0) hbody
      (by simp only [one_mul, Nat.max_self]; omega)
      (by simp only [one_mul, Nat.max_self]; omega)
  have hstep : ComputableInDegree (fun s : LoopState B r => stepBitLen s.width s.prec p s.cfg)
      encL encUnary 2 1 :=
    hstep'.of_enc_eq fun s => by cases s.cfg <;> simp [stepBitLen, FiniteRandCfg.toOption]
  exact ComputableInDegree.ite_le hrem0 (ComputableInDegree.const 0) hstep (by omega) (by omega)

private theorem randStepBranch_degree {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e) (dst src : Fin r) :
    ComputableInDegree
      (fun q : (LoopState B r × List Bool) × FiniteState B.genericModel r =>
        if Fits q.1.1.width (q.2.regs src) then
          .running { q.2.set dst (BitString.binaryValue q.1.2 % (q.2.regs src + 1)) with
            pc := q.2.pc + 1 }
        else .faulted)
      (encProd (encProd (loopStateEnc B r) encBits) (FiniteState.encoding B.encoding))
      (FiniteRandCfg.encoding B r) D e := by
  let encLB := encProd (loopStateEnc B r) encBits
  let encFS := FiniteState.encoding (r := r) B.encoding
  let encIn := encProd encLB encFS
  have hw := (loopState_width_degree.comp
    ((ComputableInDegree.fst (loopStateEnc B r) encBits).comp
      (.fst encLB encFS))).mono (d' := 1) (e' := 1) (by omega) (by omega)
  have hbits := ((ComputableInDegree.snd (loopStateEnc B r) encBits).comp
    (.fst encLB encFS)).mono (d' := 1) (e' := 1) (by omega) (by omega)
  have hpc := prod_fs_pc_degree (B := B) (r := r) encLB
  have hregs := prod_fs_regs_degree (B := B) (r := r) encLB
  have hdm := prod_fs_dm_degree (B := B) (r := r) encLB
  have hreg := prod_fs_reg_degree (B := B) (r := r) encLB src
  have hcondFit : ComputableInDegree
      (fun q : (LoopState B r × List Bool) × FiniteState B.genericModel r =>
        decide (Fits q.1.1.width (q.2.regs src)))
      encIn encBool 2 1 :=
    (fits_degree.comp (hw.prod hreg)).mono (d' := 2) (e' := 1) (by omega) (by omega)
  have hval : ComputableInDegree
      (fun q : (LoopState B r × List Bool) × FiniteState B.genericModel r =>
        BitString.binaryValue q.1.2 % (q.2.regs src + 1))
      encIn encNat 2 1 :=
    (ComputableInDegree.binary_mod.comp
      ((ComputableInDegree.binaryValue.comp hbits).prod
        ((ComputableInDegree.natSucc.comp hreg).mono (d' := 1) (e' := 1)
          (by omega) (by omega)))).mono (d' := 2) (e' := 1) (by omega) (by omega)
  have hupd : ComputableInDegree
      (fun q : (LoopState B r × List Bool) × FiniteState B.genericModel r =>
        Function.update q.2.regs dst (BitString.binaryValue q.1.2 % (q.2.regs src + 1)))
      encIn (encPi encNat) 2 1 :=
    ((((ComputableInO.pi_update encNat dst).computableInDegree
      ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl :
        ComputableInDegree _ _ _ 1 1)).comp (hregs.prod hval)).mono
      (d' := 2) (e' := 1) (by omega) (by omega)
  have hfs' : ComputableInDegree
      (fun q : (LoopState B r × List Bool) × FiniteState B.genericModel r =>
        { q.2.set dst (BitString.binaryValue q.1.2 % (q.2.regs src + 1)) with pc := q.2.pc + 1 })
      encIn encFS 2 1 :=
    (fsPack_degree.comp
      (((ComputableInDegree.natSucc.comp hpc).mono (d' := 1) (e' := 1) (by omega) (by omega)).prod
        (hupd.prod hdm))).mono (d' := 2) (e' := 1) (by omega) (by omega)
  have hrun : ComputableInDegree
      (fun q : (LoopState B r × List Bool) × FiniteState B.genericModel r =>
        (FiniteRandCfg.running
          { q.2.set dst (BitString.binaryValue q.1.2 % (q.2.regs src + 1)) with
            pc := q.2.pc + 1 } : FiniteRandCfg B r))
      encIn (FiniteRandCfg.encoding B r) 2 1 :=
    ((ComputableInDegree.optionSome
      (enc₁ := encProd (encSilentOption encNat) encFS)
      (enc := encSilentOption (encProd (encSilentOption encNat) encFS)).comp
      ((ComputableInDegree.const (none : Option ℕ)).prod hfs')).mono
      (d' := 2) (e' := 1) (by omega) (by omega)).of_enc_eq fun _ => rfl
  exact (ComputableInDegree.ite_le hcondFit hrun (ComputableInDegree.const .faulted)
    (by omega) (by omega)).of_enc_eq fun _ => by simp

private theorem loopStepHalted_degree :
    ComputableInDegree
      (fun q : ((LoopState B r × List Bool) × (Option ℕ × FiniteState B.genericModel r)) × ℕ =>
        (FiniteRandCfg.halted q.2 q.1.2.2 : FiniteRandCfg B r))
      (encProd (encProd (encProd (loopStateEnc B r) encBits)
        (encProd (encSilentOption encNat) (FiniteState.encoding B.encoding))) encNat)
      (FiniteRandCfg.encoding B r) 1 1 :=
  let encLB := encProd (loopStateEnc B r) encBits
  let encFS := FiniteState.encoding (r := r) B.encoding
  ((ComputableInDegree.optionSome
    (enc₁ := encProd (encSilentOption encNat) encFS)
    (enc := encSilentOption (encProd (encSilentOption encNat) encFS)).comp
    ((ComputableInDegree.optionSome (enc₁ := encNat) (enc := encSilentOption encNat).comp
      (ComputableInDegree.snd _ encNat)).prod
      ((ComputableInDegree.snd (encSilentOption encNat) encFS).comp
        ((ComputableInDegree.snd encLB _).comp (ComputableInDegree.fst _ encNat))))).mono
    (d' := 1) (e' := 1) (by simp only [one_mul, Nat.max_self]; omega)
    (by simp only [one_mul, Nat.max_self]; omega)).of_enc_eq fun _ => rfl

private theorem loopStepBody_degree {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e) (heD : e ≤ D)
    (p : Program B r) (hdet : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D e) :
    ComputableInDegree
      (fun q : (LoopState B r × List Bool) × (Option ℕ × FiniteState B.genericModel r) =>
        q.2.1.elim
          (randDispatchAt q.2.2 (detStepFinite q.1.1.width p q.2.2) (fun dst src =>
            if Fits q.1.1.width (q.2.2.regs src) then
              .running { q.2.2.set dst (BitString.binaryValue q.1.2 % (q.2.2.regs src + 1)) with
                pc := q.2.2.pc + 1 }
            else .faulted) p 0)
          (fun v => (.halted v q.2.2 : FiniteRandCfg B r)))
      (encProd (encProd (loopStateEnc B r) encBits)
        (encProd (encSilentOption encNat) (FiniteState.encoding B.encoding)))
      (FiniteRandCfg.encoding B r) D e := by
  let encLB := encProd (loopStateEnc B r) encBits
  let encFS := FiniteState.encoding (r := r) B.encoding
  have hw := (loopState_width_degree.comp
    ((ComputableInDegree.fst (loopStateEnc B r) encBits).comp (.fst encLB encFS))).mono
    (d' := 1) (e' := 1) (by omega) (by omega)
  have hdet' : ComputableInDegree
      (fun q : (LoopState B r × List Bool) × FiniteState B.genericModel r =>
        detStepFinite q.1.1.width p q.2)
      (encProd encLB encFS) (FiniteRandCfg.encoding B r) D e :=
    (hdet.comp (hw.prod (.snd encLB encFS))).mono (d' := D) (e' := e)
      (by simp only [Nat.max_self]; omega) (by simp only [Nat.max_self]; omega)
  have hdisp : ComputableInDegree
      (fun q : (LoopState B r × List Bool) × FiniteState B.genericModel r =>
        randDispatchAt q.2 (detStepFinite q.1.1.width p q.2) (fun dst src =>
          if Fits q.1.1.width (q.2.regs src) then
            .running { q.2.set dst (BitString.binaryValue q.1.2 % (q.2.regs src + 1)) with
              pc := q.2.pc + 1 }
          else .faulted) p 0)
      (encProd encLB encFS) (FiniteRandCfg.encoding B r) D e :=
    randDispatchAt_degree (by omega) hdet' (randStepBranch_degree hD he) p 0
  exact ComputableInDegree.optionElim_le (d := D) (e := e)
    ((ComputableInDegree.fst (encSilentOption encNat) encFS).comp (ComputableInDegree.snd encLB _))
    ((hdisp.comp ((ComputableInDegree.fst encLB _).prod
      ((ComputableInDegree.snd (encSilentOption encNat) encFS).comp
        (ComputableInDegree.snd encLB _)))).mono (d' := D) (e' := e)
      (by simp only [Nat.max_self]; omega) (by simp only [Nat.max_self]; omega))
    loopStepHalted_degree (by simp only [one_mul, Nat.max_self]; omega)
    (by simp only [one_mul, Nat.max_self]; omega)

private theorem loopStepNextCfg_degree {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e) (heD : e ≤ D)
    (p : Program B r) (hdet : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D e) :
    ComputableInDegree
      (fun q : LoopState B r × List Bool => stepNextCfg q.1.width p q.1.cfg q.2)
      (encProd (loopStateEnc B r) encBits) (FiniteRandCfg.encoding B r) D e := by
  let encL := loopStateEnc B r
  let encLB := encProd encL encBits
  let encFS := FiniteState.encoding (r := r) B.encoding
  have hopt : ComputableInDegree
      (fun q : LoopState B r × List Bool => FiniteRandCfg.toOption q.1.cfg)
      encLB (encSilentOption (encProd (encSilentOption encNat) encFS)) 1 1 :=
    (loopState_cfg_degree.comp (ComputableInDegree.fst encL encBits)).of_enc_eq fun _ => rfl
  have hstep : ComputableInDegree
      (fun q : LoopState B r × List Bool =>
        (FiniteRandCfg.toOption q.1.cfg).elim (FiniteRandCfg.faulted : FiniteRandCfg B r)
          (fun x => x.1.elim
            (randDispatchAt x.2 (detStepFinite q.1.width p x.2) (fun dst src =>
              if Fits q.1.width (x.2.regs src) then
                .running { x.2.set dst (BitString.binaryValue q.2 % (x.2.regs src + 1)) with
                  pc := x.2.pc + 1 }
              else .faulted) p 0)
            (fun v => (.halted v x.2 : FiniteRandCfg B r))))
      encLB (FiniteRandCfg.encoding B r) D e :=
    ComputableInDegree.optionElim_le (d := D) (e := e) hopt
      (ComputableInDegree.const (FiniteRandCfg.faulted : FiniteRandCfg B r))
      (loopStepBody_degree hD he heD p hdet)
      (by simp only [one_mul, Nat.max_self]; omega)
      (by simp only [one_mul, Nat.max_self]; omega)
  exact hstep.of_enc_eq fun q => by cases q.1.cfg <;> simp [stepNextCfg, FiniteRandCfg.toOption]

private noncomputable def nextLoopWord (p : Program B r) (q : LoopState B r × List Bool) :
    List Bool :=
  if decide (q.1.remaining = 0) then []
  else loopStateEnc B r ⟨q.1.remaining - 1, q.1.width, q.1.prec,
    stepNextCfg q.1.width p q.1.cfg q.2⟩

private theorem nextLoopWord_degree {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e) (heD : e ≤ D)
    (p : Program B r) (hdet : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D e) :
    ComputableInDegree (fun q : LoopState B r × List Bool => nextLoopWord p q)
      (encProd (loopStateEnc B r) encBits) encBits D e := by
  let encL := loopStateEnc B r
  let encIn := encProd encL encBits
  have hs : ComputableInDegree (fun q : LoopState B r × List Bool => q.1) encIn encL 1 1 :=
    .fst encL encBits
  have hrem := (loopState_remaining_degree.comp hs).mono (d' := 1) (e' := 1) (by omega) (by omega)
  have hc0 : ComputableInDegree (fun q : LoopState B r × List Bool => decide (q.1.remaining = 0))
      encIn encBool 1 1 :=
    (ComputableInDegree.natIsZero.comp hrem).mono (d' := 1) (e' := 1) (by omega) (by omega)
  have hc1 : ComputableInDegree (fun q : LoopState B r × List Bool => q.1.remaining - 1)
      encIn encNat 1 1 :=
    (ComputableInDegree.natSub.comp (hrem.prod (ComputableInDegree.const 1))).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hw := (loopState_width_degree.comp hs).mono (d' := 1) (e' := 1) (by omega) (by omega)
  have hp := (loopState_prec_degree.comp hs).mono (d' := 1) (e' := 1) (by omega) (by omega)
  have hnext := loopStepNextCfg_degree hD he heD p hdet
  have hpack := loopState_pack_degree (B := B) (r := r)
    (hc1.mono (by omega) (by omega)) (hw.mono (by omega) (by omega))
    (hp.mono (by omega) (by omega)) hnext
  have hword : ComputableInDegree
      (fun q : LoopState B r × List Bool =>
        loopStateEnc B r ⟨q.1.remaining - 1, q.1.width, q.1.prec,
          stepNextCfg q.1.width p q.1.cfg q.2⟩)
      encIn encBits D e := hpack.of_enc_eq fun _ => rfl
  exact (ComputableInDegree.ite_le hc0 (ComputableInDegree.const []) hword
    (by omega) (by omega)).of_enc_eq fun q => by simp [nextLoopWord]

private noncomputable def wordStep (p : Program B r) (word : List Bool) :
    ProbOracleComp (fun _ : Empty × List Bool => List Bool) (List Bool) :=
  letI := Classical.propDecidable
  if h : ∃ s : LoopState B r, word = loopStateEnc B r s then
    let s := Classical.choose h
    if s.remaining = 0 then pure []
    else ProbOracleComp.sample
      ((fun bits => loopStateEnc B r
        ⟨s.remaining - 1, s.width, s.prec, stepNextCfg s.width p s.cfg bits⟩) <$>
        BitString.sampleList (stepBitLen s.width s.prec p s.cfg))
  else pure []

private theorem wordStep_of_enc (p : Program B r) (s : LoopState B r) :
    wordStep p (loopStateEnc B r s) =
      if s.remaining = 0 then pure []
      else ProbOracleComp.sample
        ((fun bits => loopStateEnc B r
          ⟨s.remaining - 1, s.width, s.prec, stepNextCfg s.width p s.cfg bits⟩) <$>
          BitString.sampleList (stepBitLen s.width s.prec p s.cfg)) := by
  have hex : ∃ s' : LoopState B r, loopStateEnc B r s = loopStateEnc B r s' := ⟨s, rfl⟩
  have heq : Classical.choose hex = s :=
    (loopStateEnc B r).injective (Classical.choose_spec hex).symm
  simp only [wordStep, hex, dite_true, heq]

private theorem stepBitLen_le (w prec : ℕ) (p : Program B r) (cfg : FiniteRandCfg B r) :
    stepBitLen w prec p cfg ≤ w + prec := by
  cases cfg with
  | faulted | halted _ _ => simp [stepBitLen]
  | running fs =>
    rw [stepBitLen, randDispatchAt_zero_eq]
    cases randAt p fs.pc with
    | none => simp
    | some ds =>
      rcases ds with ⟨dst, src⟩
      by_cases hfit : Fits w (fs.regs src)
      · have hsz : (fs.regs src).size ≤ w := Nat.size_le.mpr (fits_iff.mp hfit)
        simp [hfit]; omega
      · simp [hfit]

private def loopInvariant (w prec T L E : ℕ) (n : ℕ) (word : List Bool) : Prop :=
  ∃ cfg : FiniteRandCfg B r,
    word = loopStateEnc B r ⟨T - n, w, prec, cfg⟩ ∧ cfg.BoundedIn w L (E + n)

private theorem loopStep_sample_hmSample {kLen : ℕ} {SLen : Type}
    {tmLen : Turing.MultiTapeTM kLen Bool SLen} {cLen D : ℕ} (hD : 3 ≤ D)
    {w prec L b : ℕ} (hbLe : b ≤ w + prec)
    {s : LoopState B r} (hlLen : (loopStateEnc B r s).length ≤ L)
    (hLen : tmLen.ComputesTidilyInTimeAndSpace (loopStateEnc B r s) (encUnary b)
      (cLen * ((loopStateEnc B r s).length + 1) ^ 2)
      (cLen * ((loopStateEnc B r s).length + 1) ^ 2)) :
    (tidySampleList.tidyComp (ofDeterministic tmLen) true).ComputesTidily
      (loopStateEnc B r s) ((5 * cLen + 21) * (L + w + prec + 1) ^ D)
      (pure (encUnary b) >>= fun _ => ProbOracleComp.sample (BitString.sampleList b)) := by
  let X := L + w + prec + 1
  have hXpos : 1 ≤ X := by omega
  have hXp2 : (L + 1) ^ 2 ≤ X ^ D :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right hXpos (by omega))
  have hmLen : (ofDeterministic tmLen).ComputesTidily (loopStateEnc B r s)
      (cLen * X ^ D) (pure (encUnary b)) :=
    (ComputesTidily.of_deterministic (Operation := Empty) hLen).mono
      (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) 2).trans hXp2))
  refine (hmLen.comp true (t₂ := 2 * (w + prec) + 12) (fun _ _ _ _ _ hw => by
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hw
    obtain ⟨rfl, _⟩ := hw
    simpa only [encUnary_apply, List.length_replicate] using
      (tidySampleList_computesTidily (List.replicate b true)).mono
        (by simp only [List.length_replicate]; omega))).mono ?_
  have hpowX : 2 * (w + prec) + 21 ≤ 21 * X ^ D := by
    have hwx : w + prec + 1 ≤ X := by omega
    have hxd : X ≤ X ^ D := Nat.le_self_pow (by omega) X
    omega
  calc 5 * (cLen * X ^ D) + (2 * (w + prec) + 12) + 9
      = 5 * (cLen * X ^ D) + (2 * (w + prec) + 21) := by omega
    _ ≤ 5 * (cLen * X ^ D) + 21 * X ^ D := Nat.add_le_add_left hpowX _
    _ = (5 * cLen + 21) * (L + w + prec + 1) ^ D := by dsimp only [X]; ring

private theorem loopStep_sample_phase {kF kLen : ℕ} {SF SLen : Type}
    {tmF : Turing.MultiTapeTM kF Bool SF} {tmLen : Turing.MultiTapeTM kLen Bool SLen}
    {cF cLen D : ℕ} (hD : 3 ≤ D) {p : Program B r}
    (hF : ∀ x : List Bool, tmF.ComputesTidilyInTimeAndSpace x (delimit x)
      (cF * (x.length + 1)) (cF * (x.length + 1)))
    (hLen : ∀ s : LoopState B r, tmLen.ComputesTidilyInTimeAndSpace (loopStateEnc B r s)
      (encUnary (if decide (s.remaining = 0) then 0 else stepBitLen s.width s.prec p s.cfg))
      (cLen * ((loopStateEnc B r s).length + 1) ^ 2)
      (cLen * ((loopStateEnc B r s).length + 1) ^ 2))
    {w prec L : ℕ} (s : LoopState B r) (hsL : (loopStateEnc B r s).length ≤ L)
    (hsWP : s.width = w ∧ s.prec = prec) :
    let b := if decide (s.remaining = 0) then 0 else stepBitLen s.width s.prec p s.cfg
    (appendPTM (ofDeterministic tmF)
      (tidySampleList.tidyComp (ofDeterministic tmLen) true)).ComputesTidily
      (loopStateEnc B r s) ((cF + 5 * cLen + 21) * (L + w + prec + 1) ^ D)
      (ProbOracleComp.sample ((fun bits => delimit (loopStateEnc B r s) ++ bits) <$>
        BitString.sampleList b)) := by
  intro b
  let X := L + w + prec + 1
  have hXp1 : L + 1 ≤ X ^ D := (Nat.le_self_pow (by omega : D ≠ 0) X).trans' (by omega)
  have hmF : (ofDeterministic tmF).ComputesTidily (loopStateEnc B r s) (cF * X ^ D)
      (pure (delimit (loopStateEnc B r s))) :=
    (ComputesTidily.of_deterministic (Operation := Empty) (hF (loopStateEnc B r s))).mono
      (Nat.mul_le_mul_left _ (hXp1.trans' (by omega)))
  have hbLe : b ≤ w + prec := by
    by_cases hc : s.remaining = 0
    · simp [b, hc]
    · simpa [b, hc, hsWP.1, hsWP.2] using stepBitLen_le w prec p s.cfg
  have hmSample := loopStep_sample_hmSample hD hbLe hsL (hLen s)
  have hmApp := hmF.append
    (prog₂ := fun _ => pure (encUnary b) >>= fun _ =>
      ProbOracleComp.sample (BitString.sampleList b))
    (fun _ _ _ _ _ hw => by
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact hmSample)
  have hprog : (pure (delimit (loopStateEnc B r s)) >>= fun w₁ =>
      (fun w₂ => w₁ ++ w₂) <$> (pure (encUnary b) >>= fun _ =>
        ProbOracleComp.sample (BitString.sampleList b))) =
      (ProbOracleComp.sample ((fun bits => delimit (loopStateEnc B r s) ++ bits) <$>
        BitString.sampleList b) :
          ProbOracleComp (fun _ : Empty × List Bool => List Bool) (List Bool)) := by
    simp [ProbOracleComp.sample_map]
  rw [hprog] at hmApp
  refine hmApp.mono ?_
  change cF * X ^ D + (5 * cLen + 21) * X ^ D ≤ (cF + 5 * cLen + 21) * X ^ D
  exact (add_mul cF (5 * cLen + 21) (X ^ D)).ge

private theorem loopStep_round_mem_le {w prec L b : ℕ} (s : LoopState B r)
    (hsL : (loopStateEnc B r s).length ≤ L) (hbLe : b ≤ w + prec)
    {OracleState : Type} {st st' : OracleState} {word : List Bool}
    {oracle : Empty × List Bool → StateT OracleState PMF (List Bool)}
    (ha : (word, st') ∈ ((ProbOracleComp.sample ((fun bits => delimit (loopStateEnc B r s) ++ bits)
      <$> BitString.sampleList b)).runWith oracle st).support) :
    (encBits word).length ≤ 2 * L + w + prec + 1 := by
  rw [ProbOracleComp.runWith_sample, PMF.mem_support_map_iff] at ha
  obtain ⟨w1, hw1, hfeq⟩ := ha
  obtain ⟨rfl, _⟩ := Prod.mk.inj hfeq
  rw [ProbComp.support_eval, OracleComp.mem_supportWith_map_iff] at hw1
  obtain ⟨bits, hbits, rfl⟩ := hw1
  change bits ∈ (BitString.sampleList b).support at hbits
  rw [← ProbComp.support_eval, BitString.eval_sampleList,
    BitString.mem_support_uniformList_iff] at hbits
  have hdlen : (delimit (loopStateEnc B r s)).length = 2 * (loopStateEnc B r s).length + 1 := by
    simp [Cslib.Encoding.length_delimit]
  simp only [encBits_apply, List.length_append, hdlen]
  omega

private theorem loopStep_round_next_tidy {kNext : ℕ} {SNext : Type}
    {tmNext : Turing.MultiTapeTM kNext Bool SNext} {cNext D w prec L b : ℕ} {p : Program B r}
    (hNext : ∀ q : LoopState B r × List Bool,
      tmNext.ComputesTidilyInTimeAndSpace (encProd (loopStateEnc B r) encBits q)
        (nextLoopWord p q)
        (cNext * ((encProd (loopStateEnc B r) encBits q).length + 1) ^ D)
        (cNext * ((encProd (loopStateEnc B r) encBits q).length + 1) ^ D))
    (s : LoopState B r) (hsL : (loopStateEnc B r s).length ≤ L) (hbLe : b ≤ w + prec)
    {OracleState : Type} {st st' : OracleState} {word : List Bool}
    {oracle : Empty × List Bool → StateT OracleState PMF (List Bool)}
    (ha : (word, st') ∈ ((ProbOracleComp.sample ((fun bits => delimit (loopStateEnc B r s) ++ bits)
      <$> BitString.sampleList b)).runWith oracle st).support) :
    (ofDeterministic (Oracle := Empty) tmNext).ComputesTidily (encBits word)
      (cNext * 2 ^ D * (L + w + prec + 1) ^ D)
      (pure (nextLoopWord p (s, word.drop (delimit (loopStateEnc B r s)).length))) := by
  rw [ProbOracleComp.runWith_sample, PMF.mem_support_map_iff] at ha
  obtain ⟨w1, hw1, hfeq⟩ := ha
  obtain ⟨hw1_eq, _⟩ := Prod.mk.inj hfeq
  rw [ProbComp.support_eval, OracleComp.mem_supportWith_map_iff] at hw1
  obtain ⟨bits, hbits, hbeq⟩ := hw1
  rw [hw1_eq] at hbeq
  change bits ∈ (BitString.sampleList b).support at hbits
  rw [← ProbComp.support_eval, BitString.eval_sampleList,
    BitString.mem_support_uniformList_iff] at hbits
  have hword : encBits word = encProd (loopStateEnc B r) encBits (s, bits) := by
    rw [encBits_apply, ← hbeq]; rfl
  have hwl :
      (encProd (loopStateEnc B r) encBits (s, bits)).length + 1 ≤ 2 * (L + w + prec + 1) := by
    rw [length_encProd, encBits_apply]
    dsimp only
    omega
  have hdrop : word.drop (delimit (loopStateEnc B r s)).length = bits := by
    rw [← hbeq]; exact List.drop_left
  rw [hword, hdrop]
  refine (ComputesTidily.of_deterministic (Operation := Empty) (hNext (s, bits))).mono ?_
  have hp : ((encProd (loopStateEnc B r) encBits (s, bits)).length + 1) ^ D ≤
      (2 * (L + w + prec + 1)) ^ D := Nat.pow_le_pow_left hwl D
  rw [mul_pow] at hp
  simpa only [mul_assoc] using Nat.mul_le_mul_left cNext hp

private theorem loopStep_round {kF kLen kNext : ℕ} {SF SLen SNext : Type}
    {tmF : Turing.MultiTapeTM kF Bool SF} {tmLen : Turing.MultiTapeTM kLen Bool SLen}
    {tmNext : Turing.MultiTapeTM kNext Bool SNext} {cF cLen cNext : ℕ} {D : ℕ} (hD : 3 ≤ D)
    {p : Program B r}
    (hF : ∀ x : List Bool, tmF.ComputesTidilyInTimeAndSpace x (delimit x)
      (cF * (x.length + 1)) (cF * (x.length + 1)))
    (hLen : ∀ s : LoopState B r, tmLen.ComputesTidilyInTimeAndSpace (loopStateEnc B r s)
      (encUnary (if decide (s.remaining = 0) then 0 else stepBitLen s.width s.prec p s.cfg))
      (cLen * ((loopStateEnc B r s).length + 1) ^ 2)
      (cLen * ((loopStateEnc B r s).length + 1) ^ 2))
    (hNext : ∀ q : LoopState B r × List Bool,
      tmNext.ComputesTidilyInTimeAndSpace (encProd (loopStateEnc B r) encBits q)
        (nextLoopWord p q)
        (cNext * ((encProd (loopStateEnc B r) encBits q).length + 1) ^ D)
        (cNext * ((encProd (loopStateEnc B r) encBits q).length + 1) ^ D))
    {w prec L : ℕ} (s : LoopState B r) (hsL : (loopStateEnc B r s).length ≤ L)
    (hsWP : s.width = w ∧ s.prec = prec) :
    let stepM := (ofDeterministic tmNext).tidyComp
      (appendPTM (ofDeterministic tmF) (tidySampleList.tidyComp (ofDeterministic tmLen) true)) true
    stepM.ComputesTidily (loopStateEnc B r s)
      ((cF + 5 * cLen + 21 + cNext * 2 ^ D + 17) * (L + w + prec + 1) ^ D)
      (wordStep p (loopStateEnc B r s)) := by
  intro stepM
  let X := L + w + prec + 1
  have hXpos : 1 ≤ X := by omega
  let b := if decide (s.remaining = 0) then 0 else stepBitLen s.width s.prec p s.cfg
  have hbLe : b ≤ w + prec := by
    by_cases hc : s.remaining = 0
    · simp [b, hc]
    · simpa [b, hc, hsWP.1, hsWP.2] using stepBitLen_le w prec p s.cfg
  have hmApp : ((ofDeterministic tmF).appendPTM
      (tidySampleList.tidyComp (ofDeterministic tmLen) true)).ComputesTidily
      (loopStateEnc B r s) ((cF + 5 * cLen + 21) * (L + w + prec + 1) ^ D)
      (encBits <$> ProbOracleComp.sample ((fun bits => delimit (loopStateEnc B r s) ++ bits) <$>
        BitString.sampleList b)) := by
    have henc : (⇑encBits : List Bool → List Bool) = id := funext encBits_apply
    rw [henc, id_map]
    exact loopStep_sample_phase hD hF hLen s hsL hsWP
  have hcomp := hmApp.comp_encoded_of_le (tm₂ := ofDeterministic tmNext) (encode := encBits)
    (t₂ := cNext * 2 ^ D * X ^ D) (l := 2 * L + w + prec + 1)
    (prog₂ := fun word =>
      pure (nextLoopWord p (s, word.drop (delimit (loopStateEnc B r s)).length))) true
    (fun _ _ _ _ _ ha => loopStep_round_mem_le s hsL hbLe ha)
    (fun _ _ _ _ _ ha => loopStep_round_next_tidy hNext s hsL hbLe ha)
  have hmNext : stepM.ComputesTidily (loopStateEnc B r s)
      ((cF + 5 * cLen + 21 + cNext * 2 ^ D + 17) * X ^ D)
      ((ProbOracleComp.sample (BitString.sampleList b)) >>= fun bits =>
        pure (nextLoopWord p (s, bits))) := by
    have hstep : stepM.ComputesTidily (loopStateEnc B r s)
        (((cF + 5 * cLen + 21) * X ^ D + cNext * 2 ^ D * X ^ D) +
          4 * (2 * L + w + prec + 1) + 9)
        ((ProbOracleComp.sample (BitString.sampleList b)) >>= fun bits =>
          pure (nextLoopWord p (s, bits))) := by
      dsimp only [X] at hcomp ⊢
      simpa only [map_eq_pure_bind, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
        bind_assoc, pure_bind, Function.comp_apply, List.drop_left] using hcomp
    refine hstep.mono ?_
    have h2 : 4 * (2 * L + w + prec + 1) + 9 ≤ 17 * X ^ D := by
      have : L + w + prec + 1 = X := rfl
      nlinarith [Nat.le_self_pow (by omega : D ≠ 0) X]
    nlinarith [hXpos]
  rw [wordStep_of_enc]
  by_cases hc : s.remaining = 0
  · simpa [b, hc, nextLoopWord, BitString.sampleList] using hmNext
  · have hdec : decide (s.remaining = 0) = false := decide_eq_false hc
    rw [(ite_eq_right_iff).mpr (fun h => absurd h hc), ProbOracleComp.sample_map,
      map_eq_pure_bind]
    simpa only [b, hdec, Bool.false_eq_true, ↓reduceIte, nextLoopWord] using hmNext

private theorem iterate_wordStep_eq (w prec : ℕ) (p : Program B r) :
    ∀ (T : ℕ) (cfg : FiniteRandCfg B r),
      OracleComp.iterate T (wordStep p) (loopStateEnc B r ⟨T, w, prec, cfg⟩) =
        ProbOracleComp.sample ((fun cfg' => loopStateEnc B r ⟨0, w, prec, cfg'⟩) <$>
          runRandSim w prec p T cfg)
  | 0, cfg => by simp [runRandSim]
  | T + 1, cfg => by
    rw [OracleComp.iterate_succ_bind, wordStep_of_enc]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, ProbOracleComp.sample_map]
    simp only [runRandSim, OracleComp.iterate_succ_bind, stepRandSim_eq_map_sampleList,
      map_eq_pure_bind, ProbOracleComp.sample_bind, bind_assoc, pure_bind]
    exact congrArg (ProbOracleComp.sample (BitString.sampleList _) >>= ·)
      (funext fun bits => by
        have ih := iterate_wordStep_eq w prec p T (stepNextCfg w p cfg bits)
        unfold runRandSim at ih
        simpa [nextLoopWord] using ih)

private theorem loopInvariant_step {w prec T E n : ℕ} (p : Program B r) (hn : n < T)
    {word w' : List Bool}
    (hinv : loopInvariant (B := B) (r := r) w prec T (labelBound p.toGeneric) E n word)
    {OracleState : Type} {st st' : OracleState}
    {oracle : Empty × List Bool → StateT OracleState PMF (List Bool)}
    (hw' : (w', st') ∈ ((wordStep p word).runWith oracle st).support) :
    loopInvariant (B := B) (r := r) w prec T (labelBound p.toGeneric) E (n + 1) w' ∧ w' ≠ [] := by
  rcases hinv with ⟨cfg, rfl, hcfg⟩
  rw [wordStep_of_enc] at hw'
  have hne : T - n ≠ 0 := by omega
  simp only [hne, ↓reduceIte, ProbOracleComp.runWith_sample, PMF.mem_support_map_iff] at hw'
  obtain ⟨w1, hw1, hfeq⟩ := hw'
  obtain ⟨hw1_eq, _⟩ := Prod.mk.inj hfeq
  rw [ProbComp.support_eval, OracleComp.mem_supportWith_map_iff] at hw1
  obtain ⟨bits, hbits, hbeq⟩ := hw1
  rw [hw1_eq] at hbeq
  have hsub : T - n - 1 = T - (n + 1) := by omega
  have hmem : stepNextCfg w p cfg bits ∈ (stepRandSim w prec p cfg).support := by
    rw [stepRandSim_eq_map_sampleList]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨bits, hbits, rfl⟩
  refine ⟨⟨stepNextCfg w p cfg bits, by rw [← hbeq, hsub], ?_⟩, ?_⟩
  · simpa only [Nat.add_assoc] using stepRandSim_boundedIn hcfg hmem
  · intro heq
    rw [heq] at hbeq
    have hlen := congrArg List.length hbeq
    simp only [loopStateEnc, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      LoopState.toTuple, Equiv.coe_fn_mk, length_encProd, List.length_nil] at hlen
    omega

private theorem runRandSim_iterate_aux {kF kLen kNext : ℕ} {SF SLen SNext : Type}
    {tmF : Turing.MultiTapeTM kF Bool SF} {tmLen : Turing.MultiTapeTM kLen Bool SLen}
    {tmNext : Turing.MultiTapeTM kNext Bool SNext} {cF cL cN D : ℕ} (hD : 3 ≤ D) (p : Program B r)
    (hF : ∀ x : List Bool, tmF.ComputesTidilyInTimeAndSpace x (delimit x)
      (cF * (x.length + 1)) (cF * (x.length + 1)))
    (hLen : ∀ s : LoopState B r, tmLen.ComputesTidilyInTimeAndSpace (loopStateEnc B r s)
      (encUnary (if decide (s.remaining = 0) then 0 else stepBitLen s.width s.prec p s.cfg))
      (cL * ((loopStateEnc B r s).length + 1) ^ 2)
      (cL * ((loopStateEnc B r s).length + 1) ^ 2))
    (hNext : ∀ q : LoopState B r × List Bool,
      tmNext.ComputesTidilyInTimeAndSpace (encProd (loopStateEnc B r) encBits q)
        (nextLoopWord p q)
        (cN * ((encProd (loopStateEnc B r) encBits q).length + 1) ^ D)
        (cN * ((encProd (loopStateEnc B r) encBits q).length + 1) ^ D))
    {w prec T E : ℕ} {cfg₀ : FiniteRandCfg B r}
    (hcfg₀ : cfg₀.BoundedIn w (labelBound p.toGeneric) E) :
    let stepM := (ofDeterministic tmNext).tidyComp
      (appendPTM (ofDeterministic tmF) (tidySampleList.tidyComp (ofDeterministic tmLen) true)) true
    (stepM.iterateWhile true).ComputesTidily (loopStateEnc B r ⟨T, w, prec, cfg₀⟩)
      (((cF + 5 * cL + 21 + cN * 2 ^ D + 17) + 40) * (T + 1) *
        (loopBound r (labelBound p.toGeneric) w prec E T + w + prec + 1) ^ D)
      (ProbOracleComp.sample ((fun cfg => loopStateEnc B r ⟨0, w, prec, cfg⟩) <$>
        runRandSim w prec p T cfg₀)) := by
  intro stepM
  let L := loopBound r (labelBound p.toGeneric) w prec E T
  let X := L + w + prec + 1
  let tRound := (cF + 5 * cL + 21 + cN * 2 ^ D + 17) * X ^ D
  have hL : ∀ n ≤ T, ∀ word, loopInvariant (B := B) (r := r) w prec T
      (labelBound p.toGeneric) E n word → word.length ≤ L := by
    intro n hn word hinv
    rcases hinv with ⟨cfg, rfl, hcfg⟩
    exact length_loopStateEnc_le_add (Nat.sub_le T n) hn hcfg
  have hit := ComputesTidily.iterateWhile (tm := stepM) true
    (r := T) (t := tRound) (L := L)
    (w₀ := loopStateEnc B r ⟨T, w, prec, cfg₀⟩) (step := wordStep p)
    (loopInvariant w prec T (labelBound p.toGeneric) E)
    ⟨cfg₀, rfl, by simpa using hcfg₀⟩
    (fun n hn _ hinv => by
      rcases hinv with ⟨cfg, rfl, hcfg⟩
      exact loopStep_round hD hF hLen hNext ⟨T - n, w, prec, cfg⟩
        (hL n hn.le _ ⟨cfg, rfl, hcfg⟩) ⟨rfl, rfl⟩)
    (fun _ hn _ hinv _ _ _ _ _ hw' => loopInvariant_step p hn hinv hw')
    (fun _ hinv => by
      rcases hinv with ⟨cfg, rfl, hcfg⟩
      have h0 : wordStep p (loopStateEnc B r ⟨T - T, w, prec, cfg⟩) = pure [] := by
        rw [Nat.sub_self, wordStep_of_enc]; simp
      rw [← h0]
      exact loopStep_round hD hF hLen hNext ⟨T - T, w, prec, cfg⟩
        (hL T le_rfl _ ⟨cfg, rfl, hcfg⟩) ⟨rfl, rfl⟩)
    hL
  have hit' : (stepM.iterateWhile true).ComputesTidily
      (loopStateEnc B r ⟨T, w, prec, cfg₀⟩) ((T + 1) * (tRound + 10 * L + 23) + 8 * L + 17)
      (ProbOracleComp.sample ((fun cfg => loopStateEnc B r ⟨0, w, prec, cfg⟩) <$>
        runRandSim w prec p T cfg₀)) := by
    simpa only [← iterate_wordStep_eq] using hit
  refine hit'.mono ?_
  have hXpos : 1 ≤ X := by omega
  have hXD : 1 ≤ X ^ D := Nat.one_le_pow D X hXpos
  have h1 : 10 * L + 23 ≤ 23 * X ^ D := by
    have : L + 1 ≤ X := by omega
    nlinarith [Nat.le_self_pow (by omega : D ≠ 0) X]
  have h2 : 8 * L + 17 ≤ 17 * (T + 1) * X ^ D := by
    have : L + 1 ≤ X := by omega
    have hLX : L + 1 ≤ X ^ D := (Nat.le_self_pow (by omega : D ≠ 0) X).trans' (by omega)
    nlinarith [Nat.le_add_left 1 T]
  calc (T + 1) * (tRound + 10 * L + 23) + 8 * L + 17
      ≤ (T + 1) * (tRound + 23 * X ^ D) + 17 * (T + 1) * X ^ D := by nlinarith
    _ = ((cF + 5 * cL + 21 + cN * 2 ^ D + 17) + 40) * (T + 1) * X ^ D := by
      dsimp only [tRound]; ring

private theorem runRandSim_computesTidily {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e) (heD : e ≤ D)
    (p : Program B r) (hdet : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D e) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapePTM k Bool State Empty)
      (C : ℕ), ∀ (w prec T E : ℕ) (cfg₀ : FiniteRandCfg B r),
        cfg₀.BoundedIn w (labelBound p.toGeneric) E →
        tm.ComputesTidily (loopStateEnc B r ⟨T, w, prec, cfg₀⟩)
          (C * (T + 1) * (loopBound r (labelBound p.toGeneric) w prec E T + w + prec + 1) ^ D)
          (ProbOracleComp.sample ((fun cfg => loopStateEnc B r ⟨0, w, prec, cfg⟩) <$>
            runRandSim w prec p T cfg₀)) := by
  obtain ⟨cF, kF, SF, _, tmF, hF⟩ := Internal.NormalForm.linear
    (ComputableInDegree.of_delimit (f := delimit) (encIn := encBits) (encMid := encBits)
      fun _ => rfl)
  obtain ⟨tLen, sLen, ⟨cLen, hcLen⟩, ⟨csLen, hcsLen⟩, kLen, SLen, _, tmLen, htmLen⟩ :=
    Internal.NormalForm.degree (loopStepBitLen_degree (B := B) (r := r) p)
  obtain ⟨tNext, sNext, ⟨cNext, hcNext⟩, ⟨csNext, hcsNext⟩, kNext, SNext, _, tmNext, htmNext⟩ :=
    Internal.NormalForm.degree (nextLoopWord_degree hD he heD p hdet)
  let stepM := (ofDeterministic tmNext).tidyComp
    (appendPTM (ofDeterministic tmF) (tidySampleList.tidyComp (ofDeterministic tmLen) true)) true
  refine ⟨_, _, inferInstance, stepM.iterateWhile true,
    (cF + 5 * (cLen + csLen) + 21 + (cNext + csNext) * 2 ^ D + 17) + 40,
    fun w prec T E cfg₀ hcfg₀ => ?_⟩
  exact runRandSim_iterate_aux hD p (fun x => (hF x).mono le_rfl le_rfl)
    (fun s => (htmLen s).mono
      ((hcLen s).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
      ((hcsLen s).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))))
    (fun q => (htmNext q).mono
      ((hcNext q).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
      ((hcsNext q).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))))
    hcfg₀

private theorem computesInTimeOn_of_computesTidily {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {t : α → ℕ} {program : α → ProbComp β}
    {k : ℕ} {Control : Type} [Finite Control] (M : Turing.MultiTapePTM k Bool Control)
    (h : ∀ a, M.ComputesTidily (input a) (t a) (ProbOracleComp.sample (output <$> program a))) :
    ComputesInTimeOn input output t program := by
  refine ⟨k, Control, inferInstance, M, fun a => ⟨?_, ?_⟩⟩
  · have hlaw := congrArg (PMF.map Prod.fst) ((h a).runOracle (fun q => q.1.elim) ())
    rw [Turing.MultiTapePTM.runOracle_eq_sample_runClosed, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_sample, PMF.map_comp, PMF.map_comp] at hlaw
    have hid : (Prod.fst ∘ fun x : List Bool => (x, ())) = id := rfl
    rw [hid, PMF.map_id, PMF.map_id, ProbComp.eval_map] at hlaw
    exact hlaw.symm
  · exact M.runsWords_closed_halted (h a []) (M.initialConfig (input a))
      (Turing.Cfg.init_eq_wordsCfg M.initial (input a))

/-- Uniformly clocked `T`-step fair-coin `ComputesInTimeOn` realization of `runRandSim` on
bounded `LoopState` values. -/
theorem runRandSim_computesInTimeOn {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e) (heD : e ≤ D)
    (p : Program B r) (hdet : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D e) :
    ∃ C : ℕ, ComputesInTimeOn
      ((Function.Embedding.subtype fun s : LoopState B r =>
          s.cfg.BoundedIn s.width (labelBound p.toGeneric) s.cfg.entryCount).trans
        (loopStateEnc B r))
      (loopStateEnc B r)
      (fun s => C * (s.val.remaining + 1) *
        (loopBound r (labelBound p.toGeneric) s.val.width s.val.prec
          s.val.cfg.entryCount s.val.remaining + s.val.width + s.val.prec + 1) ^ D)
      (fun s => (fun cfg => ⟨0, s.val.width, s.val.prec, cfg⟩) <$>
        runRandSim s.val.width s.val.prec p s.val.remaining s.val.cfg) := by
  obtain ⟨k, State, _, tm, C, htm⟩ := runRandSim_computesTidily hD he heD p hdet
  refine ⟨C, computesInTimeOn_of_computesTidily tm fun ⟨⟨T, w, prec, cfg₀⟩, hcfg₀⟩ => ?_⟩
  simpa only [Function.Embedding.trans_apply, Function.Embedding.coe_subtype,
    Functor.map_map, Function.comp_def] using
    htm w prec T cfg₀.entryCount cfg₀ hcfg₀

end LoopStep

end Cslib.WordRAM
