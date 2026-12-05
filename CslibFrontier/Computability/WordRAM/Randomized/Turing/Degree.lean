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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.RunsWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Sampling
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.Degree
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# Finite configurations, fair-coin simulation, and explicit degree bounds

Internal finite-configuration machinery supporting
`CslibFrontier.Computability.WordRAM.Randomized.Turing`.

## Main definitions

* `Cslib.WordRAM.FiniteRandCfg`: finite simulation configuration carrying optional scalar
  halt output together with `GenericRAM.FiniteState`, encoded via
  `encSilentOption (encProd (encSilentOption encNat) (FiniteState.encoding B.encoding))`.
* `Cslib.WordRAM.stepRandFinite`, `Cslib.WordRAM.runRandFinite`: faithful finite-state simulation of
  randomized execution.
* `Cslib.WordRAM.stepRandSim`, `Cslib.WordRAM.runRandSim`: fair-coin modular-sampling simulator
  replacing `ProbComp.unifFin n` with `ProbComp.sampleModNat (n.size + prec) (n + 1)`.
* `Cslib.WordRAM.IsDyadicBound`, `Cslib.WordRAM.RandDyadicBounds`: dyadic-query predicate and
  per-program execution bound for exact `prec = 0` simulation.

## Main results

* `Cslib.WordRAM.eval_runRandSim_zero_eq_evalRand`: exact agreement with `evalRand` when
  `prec = 0` and every `unifFin` query is dyadic (`IsDyadicBound`).
* `Cslib.WordRAM.closeTo_evalRand_runRandSim`, `Cslib.WordRAM.closeTo_evalRand_runRandSim_steps`:
  all-event statistical closeness within `R / 2 ^ prec` for any `R`-query randomized Word-RAM
  program (`T / 2 ^ prec` in `T` steps).
* `Cslib.WordRAM.binaryValue_degree`, `Cslib.WordRAM.binaryMod_degree`: degree-`1` binary
  decoding and degree-`2` modular reduction.
* `Cslib.WordRAM.runRandSim_computesInTimeOn`: uniformly clocked fair-coin `ComputesInTimeOn`
  simulation certificate on bounded `LoopState` configurations.
-/

@[expose] public section

namespace Cslib.WordRAM

open Turing.MultiTapeTM Turing.MultiTapePTM Cslib.GenericRAM Cslib.Probability
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ## Finite randomized configurations -/

section FiniteCfg

variable {B : Basis} {r : ℕ}

/-- Convert a finite generic-RAM state into the corresponding total `WordRAM.Data`. -/
def finiteToWordData (fs : FiniteState B.genericModel r) : Data r :=
  ⟨fs.regs, fun a => SparseMemory.read fs.default a fs.memory⟩

/-- Convert a finite generic-RAM state into the corresponding `WordRAM.State`. -/
def finiteToWordState (fs : FiniteState B.genericModel r) : State r :=
  ⟨fs.pc, finiteToWordData fs⟩

@[simp]
theorem finiteToWordData_set (fs : FiniteState B.genericModel r) (d : Fin r) (v : ℕ) :
    finiteToWordData (fs.set d v) = (finiteToWordData fs).set d v :=
  rfl

@[simp]
theorem finiteToWordState_toGeneric (fs : FiniteState B.genericModel r) :
    (finiteToWordState fs).toGeneric B = fs.denote :=
  rfl

@[simp]
theorem finiteToWordState_initState (words : List ℕ) :
    finiteToWordState (initState B r words) = State.init words := by
  ext <;> simp [finiteToWordState, finiteToWordData, initState, FiniteState.initConst,
    FiniteState.init, State.init, Data.init, read_initMemory]

/-- Finite simulation configuration for a randomized word RAM: `none` represents `.faulted`,
`some (none, fs)` represents `.running (finiteToWordState fs)`, and `some (some v, fs)` represents
`.halted v (finiteToWordData fs)`. -/
abbrev FiniteRandCfg (B : Basis) (r : ℕ) :=
  Option (Option ℕ × FiniteState B.genericModel r)

/-- Binary encoding of a finite randomized configuration. -/
noncomputable abbrev FiniteRandCfg.encoding (B : Basis) (r : ℕ) : FiniteRandCfg B r ↪ List Bool :=
  encSilentOption (encProd (encSilentOption encNat) (FiniteState.encoding B.encoding))

/-- Denotation of a finite randomized configuration as a total `WordRAM.RandCfg`. -/
def FiniteRandCfg.denote : FiniteRandCfg B r → RandCfg r
  | none => .faulted
  | some (none, fs) => .running (finiteToWordState fs)
  | some (some v, fs) => .halted v (finiteToWordData fs)

/-- Optional scalar output word of a finite randomized configuration (`none` unless halted). -/
def FiniteRandCfg.output? : FiniteRandCfg B r → Option ℕ
  | some (some v, _) => some v
  | _ => none

/-- Optional scalar output word of a `RandCfg` (`none` unless halted). -/
def RandCfg.output? : RandCfg r → Option ℕ
  | .halted v _ => some v
  | _ => none

/-- Boolean acceptance of a finite randomized configuration (halted with output `1`). -/
def FiniteRandCfg.accepts : FiniteRandCfg B r → Bool
  | some (some v, _) => decide (v = 1)
  | _ => false

/-- Totalized scalar output of a finite randomized configuration (`0` when not halted). -/
def FiniteRandCfg.outputD (cfg : FiniteRandCfg B r) : ℕ :=
  cfg.output?.getD 0

/-- Totalized scalar output of a `RandCfg` (`0` when not halted). -/
def RandCfg.outputD (cfg : RandCfg r) : ℕ :=
  cfg.output?.getD 0

@[simp]
theorem FiniteRandCfg.output?_denote (cfg : FiniteRandCfg B r) :
    cfg.denote.output? = cfg.output? := by
  rcases cfg with _ | ⟨_ | v, fs⟩ <;> rfl

@[simp]
theorem FiniteRandCfg.accepts_denote (cfg : FiniteRandCfg B r) :
    cfg.denote.accepts = cfg.accepts := by
  rcases cfg with _ | ⟨_ | v, fs⟩ <;> rfl

@[simp]
theorem FiniteRandCfg.outputD_denote (cfg : FiniteRandCfg B r) :
    cfg.denote.outputD = cfg.outputD := by
  simp only [RandCfg.outputD, FiniteRandCfg.outputD, FiniteRandCfg.output?_denote]

/-- Word, label, and sparse-memory bounds on a finite randomized configuration. -/
def FiniteRandCfg.BoundedIn (w L E : ℕ) : FiniteRandCfg B r → Prop
  | none => True
  | some (none, fs) => WordBounded w fs ∧ fs.pc ≤ L ∧ (SparseMemory.entries fs.memory).length ≤ E
  | some (some v, fs) =>
    v < 2 ^ w ∧ WordBounded w fs ∧ fs.pc ≤ L ∧ (SparseMemory.entries fs.memory).length ≤ E

/-- Number of sparse-memory entries carried by a finite randomized configuration (`0` on fault). -/
def FiniteRandCfg.entryCount : FiniteRandCfg B r → ℕ
  | none => 0
  | some (_, fs) => (SparseMemory.entries fs.memory).length

/-- Every `BoundedIn w L E` configuration satisfies `BoundedIn w L cfg.entryCount` with
`cfg.entryCount ≤ E`. -/
theorem FiniteRandCfg.boundedIn_entryCount {w L E : ℕ} {cfg : FiniteRandCfg B r}
    (h : cfg.BoundedIn w L E) :
    cfg.BoundedIn w L cfg.entryCount ∧ cfg.entryCount ≤ E := by
  rcases cfg with _ | ⟨_ | v, fs⟩
  · exact ⟨trivial, Nat.zero_le _⟩
  · exact ⟨⟨h.1, h.2.1, le_rfl⟩, h.2.2⟩
  · exact ⟨⟨h.1, h.2.1, h.2.2.1, le_rfl⟩, h.2.2.2⟩

/-- Upper bound on the encoded bit length of any `FiniteRandCfg.BoundedIn w L E` state. -/
def randCfgBound (r L w E : ℕ) : ℕ :=
  2 * w + stateBound r L w E + 5

private theorem length_finiteState_le_stateBound {w L E : ℕ} {fs : FiniteState B.genericModel r}
    (hw : WordBounded w fs) (hpc : fs.pc ≤ L)
    (hE : (SparseMemory.entries fs.memory).length ≤ E) :
    (FiniteState.encoding B.encoding fs).length ≤ stateBound r L w E := by
  have hlen := FiniteState.length_encoding_le B.encoding fs (bound := w)
    fun i => Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow (hw.regs_lt i)
  have hpcl : (encNat fs.pc).length ≤ (encNat L).length := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hpc
  have hdef : (B.encoding.value fs.default).length ≤ w :=
    Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow hw.default_lt
  have hkey : SparseMemory.maxKeyLength B.encoding.address fs.memory ≤ w :=
    listMax_le fun e he => Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow (hw.entries_lt e he).1
  have hval : SparseMemory.maxValueLength B.encoding.value fs.memory ≤ w :=
    listMax_le fun e he => Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow (hw.entries_lt e he).2
  have hmul : (SparseMemory.entries fs.memory).length *
        (4 * SparseMemory.maxKeyLength B.encoding.address fs.memory +
          2 * SparseMemory.maxValueLength B.encoding.value fs.memory + 3) ≤
      E * (6 * w + 3) :=
    Nat.mul_le_mul hE (by omega)
  simp only [stateBound, Basis.encoding] at *
  omega

/-- Every bounded `FiniteRandCfg` encodes within `randCfgBound r L w E` bits. -/
theorem FiniteRandCfg.length_encoding_le {w L E : ℕ} {cfg : FiniteRandCfg B r}
    (h : cfg.BoundedIn w L E) :
    (FiniteRandCfg.encoding B r cfg).length ≤ randCfgBound r L w E := by
  rcases cfg with _ | ⟨_ | v, fs⟩
  · simp [randCfgBound]
  · obtain ⟨hw, hpc, hE⟩ := h
    have hfs := length_finiteState_le_stateBound hw hpc hE
    enc_len [FiniteRandCfg.encoding, randCfgBound]
  · obtain ⟨hv, hw, hpc, hE⟩ := h
    have hvn := Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow hv
    have hfs := length_finiteState_le_stateBound hw hpc hE
    enc_len [FiniteRandCfg.encoding, randCfgBound]

end FiniteCfg

/-! ## Finite-state transition and fair-coin simulation -/

section RandSim

variable {B : Basis} {r : ℕ}

/-- Lookup whether instruction `pc` of `p` is `.rand dst src`. -/
def randAt (p : Program B r) (pc : ℕ) : Option (Fin r × Fin r) :=
  match p[pc]? with
  | some (.rand dst src) => some (dst, src)
  | _ => none

/-- Convert a `GenericRAM.FiniteState.Result` together with pre-step `fs` to `FiniteRandCfg`. -/
def cfgOfResult (fs : FiniteState B.genericModel r) :
    FiniteState.Result B.genericModel r → FiniteRandCfg B r
  | none => none
  | some (.inl fs') => some (none, fs')
  | some (.inr v) => some (some v, fs)

/-- Deterministic non-`rand` step on a finite state via `FiniteState.step w p.toGeneric fs`. -/
def detStepFinite (w : ℕ) (p : Program B r) (fs : FiniteState B.genericModel r) :
    FiniteRandCfg B r :=
  cfgOfResult fs (FiniteState.step w p.toGeneric fs)

private theorem denote_detStepFinite {w : ℕ} {p : Program B r} {fs : FiniteState B.genericModel r}
    (_h : randAt p fs.pc = none) :
    (detStepFinite w p fs).denote = RandCfg.ofOutcome (finiteToWordData fs)
      (step w p (finiteToWordState fs)) := by
  have hstep : FiniteState.denoteResult (FiniteState.step w p.toGeneric fs) =
      Outcome.toGeneric B (step w p (finiteToWordState fs)) := by
    rw [FiniteState.denote_step, ← finiteToWordState_toGeneric, step_toGeneric]
  cases hres : FiniteState.step w p.toGeneric fs with
  | none =>
    rw [hres, FiniteState.denoteResult] at hstep
    cases hs : step w p (finiteToWordState fs) <;>
      simp_all [detStepFinite, cfgOfResult, FiniteRandCfg.denote, RandCfg.ofOutcome,
        Outcome.toGeneric]
  | some u =>
    cases u with
    | inl fs' =>
      rw [hres, FiniteState.denoteResult] at hstep
      cases hs : step w p (finiteToWordState fs) with
      | next t =>
        rw [hs] at hstep
        simp only [Outcome.toGeneric] at hstep
        cases t with
        | mk tpc tdata =>
          cases tdata with
          | mk tregs tmem =>
            simp only [FiniteState.denote, GenericRAM.Outcome.next.injEq,
              GenericRAM.State.mk.injEq, GenericRAM.Data.mk.injEq, State.toGeneric,
              Data.toGeneric] at hstep
            have heq : finiteToWordState fs' = ⟨tpc, ⟨tregs, tmem⟩⟩ := by
              simp only [finiteToWordState, finiteToWordData, State.mk.injEq, Data.mk.injEq]
              exact ⟨hstep.1, hstep.2.1, hstep.2.2⟩
            simp [detStepFinite, cfgOfResult, FiniteRandCfg.denote, RandCfg.ofOutcome, hres, heq]
      | halt _ | fault =>
        rw [hs] at hstep
        simp [Outcome.toGeneric] at hstep
    | inr v =>
      rw [hres, FiniteState.denoteResult] at hstep
      cases hs : step w p (finiteToWordState fs) with
      | next _ | fault =>
        rw [hs] at hstep
        simp [Outcome.toGeneric] at hstep
      | halt v' =>
        rw [hs] at hstep
        simp only [Outcome.toGeneric] at hstep
        cases hstep
        simp [detStepFinite, cfgOfResult, FiniteRandCfg.denote, RandCfg.ofOutcome, hres]

private theorem randAt_eq_some_iff {p : Program B r} {pc : ℕ} {dst src : Fin r} :
    randAt p pc = some (dst, src) ↔ p[pc]? = some (.rand dst src) := by
  unfold randAt
  cases hp : p[pc]? with
  | none => simp
  | some instr => cases instr <;> simp

/-- Ideal single step on `FiniteRandCfg` using `ProbComp.unifFin`. -/
noncomputable def stepRandFinite (w : ℕ) (p : Program B r) :
    FiniteRandCfg B r → ProbComp (FiniteRandCfg B r)
  | some (none, fs) =>
    match randAt p fs.pc with
    | some (dst, src) =>
      if Fits w (fs.regs src) then do
        let k ← ProbComp.unifFin (fs.regs src)
        pure (some (none, { fs.set dst k.val with pc := fs.pc + 1 }))
      else pure none
    | none => pure (detStepFinite w p fs)
  | cfg => pure cfg

/-- Fair-coin single step on `FiniteRandCfg`: replaces `ProbComp.unifFin n` with
`ProbComp.sampleModNat (n.size + prec) (n + 1)`. At `prec = 0`, dyadic bounds `n = 2 ^ k - 1`
match `unifFin n` identically. -/
noncomputable def stepRandSim (w prec : ℕ) (p : Program B r) :
    FiniteRandCfg B r → ProbComp (FiniteRandCfg B r)
  | some (none, fs) =>
    match randAt p fs.pc with
    | some (dst, src) =>
      if Fits w (fs.regs src) then do
        let k ← ProbComp.sampleModNat ((fs.regs src).size + prec) (fs.regs src + 1)
        pure (some (none, { fs.set dst k with pc := fs.pc + 1 }))
      else pure none
    | none => pure (detStepFinite w p fs)
  | cfg => pure cfg

/-- Recursive bit-length scan matching `stepBitLen`. -/
def randBitLenAux (w prec : ℕ) (fs : FiniteState B.genericModel r) :
    Program B r → ℕ → ℕ
  | [], _ => 0
  | .rand _ src :: rest, pos =>
    if fs.pc = pos then (if Fits w (fs.regs src) then (fs.regs src).size + prec else 0)
    else randBitLenAux w prec fs rest (pos + 1)
  | _ :: rest, pos => randBitLenAux w prec fs rest (pos + 1)

private theorem randBitLenAux_eq_zero_of_lt (w prec : ℕ) (fs : FiniteState B.genericModel r) :
    ∀ (p : Program B r) (pos : ℕ), fs.pc < pos → randBitLenAux w prec fs p pos = 0
  | [], _, _ => rfl
  | instr :: rest, pos, hlt => by
    have hne : fs.pc ≠ pos := by omega
    cases instr <;> simp [randBitLenAux, hne, randBitLenAux_eq_zero_of_lt w prec fs rest (pos + 1)
      (by omega)]

private theorem randBitLenAux_eq (w prec : ℕ) (fs : FiniteState B.genericModel r)
    (p : Program B r) (pos : ℕ) (hle : pos ≤ fs.pc) :
    randBitLenAux w prec fs p pos =
      match p[fs.pc - pos]? with
      | some (.rand _ src) => if Fits w (fs.regs src) then (fs.regs src).size + prec else 0
      | _ => 0 := by
  induction p generalizing pos with
  | nil => simp [randBitLenAux]
  | cons instr rest ih =>
    by_cases hpc : fs.pc = pos
    · subst hpc
      cases instr with
      | rand _ _ => simp [randBitLenAux]
      | op _ | jump _ | branch _ _ | halt _ =>
        simpa [randBitLenAux] using randBitLenAux_eq_zero_of_lt w prec fs rest (fs.pc + 1)
          (by omega)
    · have hsub : fs.pc - pos = fs.pc - (pos + 1) + 1 := by omega
      have hih := ih (pos + 1) (by omega)
      cases instr with
      | rand _ _ => simp only [randBitLenAux, hpc, ↓reduceIte, hsub, List.getElem?_cons_succ, hih]
      | op _ | jump _ | branch _ _ | halt _ =>
        simp only [randBitLenAux, hsub, List.getElem?_cons_succ, hih]

/-- Deterministic number of fair coin bits drawn by `stepRandSim` on a given `FiniteRandCfg`. -/
def stepBitLen (w prec : ℕ) (p : Program B r) : FiniteRandCfg B r → ℕ
  | some (none, fs) => randBitLenAux w prec fs p 0
  | _ => 0

theorem stepBitLen_eq (w prec : ℕ) (p : Program B r) (fs : FiniteState B.genericModel r) :
    stepBitLen w prec p (some (none, fs)) =
      match randAt p fs.pc with
      | some (_, src) => if Fits w (fs.regs src) then (fs.regs src).size + prec else 0
      | none => 0 := by
  rw [stepBitLen, randBitLenAux_eq w prec fs p 0 (Nat.zero_le _), Nat.sub_zero, randAt]
  cases p[fs.pc]? with
  | none => rfl
  | some instr => cases instr <;> rfl

/-- Recursive next-configuration transition matching `stepNextCfg`. -/
def randStepAux (w : ℕ) (pFull : Program B r) (fs : FiniteState B.genericModel r)
    (bits : List Bool) : Program B r → ℕ → FiniteRandCfg B r
  | [], _ => detStepFinite w pFull fs
  | .rand dst src :: rest, pos =>
    if fs.pc = pos then
      if Fits w (fs.regs src) then
        let k := BitString.binaryValue bits % (fs.regs src + 1)
        some (none, { fs.set dst k with pc := fs.pc + 1 })
      else none
    else randStepAux w pFull fs bits rest (pos + 1)
  | _ :: rest, pos => randStepAux w pFull fs bits rest (pos + 1)

private theorem randStepAux_eq_of_lt (w : ℕ) (pFull : Program B r)
    (fs : FiniteState B.genericModel r) (bits : List Bool) :
    ∀ (p : Program B r) (pos : ℕ), fs.pc < pos →
      randStepAux w pFull fs bits p pos = detStepFinite w pFull fs
  | [], _, _ => rfl
  | instr :: rest, pos, hlt => by
    have hne : fs.pc ≠ pos := by omega
    cases instr <;> simp [randStepAux, hne,
      randStepAux_eq_of_lt w pFull fs bits rest (pos + 1) (by omega)]

private theorem randStepAux_eq (w : ℕ) (pFull p : Program B r) (fs : FiniteState B.genericModel r)
    (bits : List Bool) (pos : ℕ) (hle : pos ≤ fs.pc) :
    randStepAux w pFull fs bits p pos =
      match p[fs.pc - pos]? with
      | some (.rand dst src) =>
        if Fits w (fs.regs src) then
          some (none, { fs.set dst (BitString.binaryValue bits % (fs.regs src + 1)) with
            pc := fs.pc + 1 })
        else none
      | _ => detStepFinite w pFull fs := by
  induction p generalizing pos with
  | nil => simp [randStepAux]
  | cons instr rest ih =>
    by_cases hpc : fs.pc = pos
    · subst hpc
      cases instr with
      | rand _ _ => simp [randStepAux]
      | op _ | jump _ | branch _ _ | halt _ =>
        simpa [randStepAux] using randStepAux_eq_of_lt w pFull fs bits rest (fs.pc + 1) (by omega)
    · have hsub : fs.pc - pos = fs.pc - (pos + 1) + 1 := by omega
      have hih := ih (pos + 1) (by omega)
      cases instr with
      | rand _ _ => simp only [randStepAux, hpc, ↓reduceIte, hsub, List.getElem?_cons_succ, hih]
      | op _ | jump _ | branch _ _ | halt _ =>
        simp only [randStepAux, hsub, List.getElem?_cons_succ, hih]

/-- Deterministic continuation of `stepRandSim` given a sampled raw bit list `bits`. -/
def stepNextCfg (w : ℕ) (p : Program B r) (cfg : FiniteRandCfg B r) (bits : List Bool) :
    FiniteRandCfg B r :=
  match cfg with
  | none => none
  | some (some v, fs) => some (some v, fs)
  | some (none, fs) => randStepAux w p fs bits p 0

theorem stepNextCfg_running (w : ℕ) (p : Program B r) (fs : FiniteState B.genericModel r)
    (bits : List Bool) :
    stepNextCfg w p (some (none, fs)) bits =
      match randAt p fs.pc with
      | some (dst, src) =>
        if Fits w (fs.regs src) then
          some (none, { fs.set dst (BitString.binaryValue bits % (fs.regs src + 1)) with
            pc := fs.pc + 1 })
        else none
      | none => detStepFinite w p fs := by
  rw [stepNextCfg, randStepAux_eq w p p fs bits 0 (Nat.zero_le _), Nat.sub_zero, randAt]
  cases p[fs.pc]? with
  | none => rfl
  | some instr => cases instr <;> rfl

theorem stepRandSim_eq_map_sampleList (w prec : ℕ) (p : Program B r) (cfg : FiniteRandCfg B r) :
    stepRandSim w prec p cfg =
      stepNextCfg w p cfg <$> BitString.sampleList (stepBitLen w prec p cfg) := by
  rcases cfg with _ | ⟨_ | v, fs⟩
  · simp [stepRandSim, stepNextCfg, stepBitLen, BitString.sampleList]
  · have hfn : stepNextCfg w p (some (none, fs)) =
        fun bits => match randAt p fs.pc with
          | some (dst, src) =>
            if Fits w (fs.regs src) then
              some (none, { fs.set dst (BitString.binaryValue bits % (fs.regs src + 1)) with
                pc := fs.pc + 1 })
            else none
          | none => detStepFinite w p fs :=
      funext (stepNextCfg_running w p fs)
    rw [hfn, stepBitLen_eq]
    cases hr : randAt p fs.pc with
    | none => simp [stepRandSim, hr, BitString.sampleList]
    | some ds =>
      rcases ds with ⟨dst, src⟩
      by_cases hfit : Fits w (fs.regs src)
      · simp [stepRandSim, hr, hfit, ProbComp.sampleModNat, ProbComp.sampleBinaryNat,
          Functor.map_map]
      · simp [stepRandSim, hr, hfit, BitString.sampleList]
  · simp [stepRandSim, stepNextCfg, stepBitLen, BitString.sampleList]

/-- Clocked `T`-step fair-coin simulation of `p` on `FiniteRandCfg`. -/
noncomputable def runRandSim (w prec : ℕ) (p : Program B r) (T : ℕ)
    (cfg : FiniteRandCfg B r) : ProbComp (FiniteRandCfg B r) :=
  OracleComp.iterate T (stepRandSim w prec p) cfg

/-- Clocked `T`-step ideal randomized run on `FiniteRandCfg`. -/
noncomputable def runRandFinite (w : ℕ) (p : Program B r) (T : ℕ)
    (cfg : FiniteRandCfg B r) : ProbComp (FiniteRandCfg B r) :=
  OracleComp.iterate T (stepRandFinite w p) cfg

private theorem runRand_eq_iterate_stepRand (w : ℕ) (p : Program B r) (T : ℕ) (cfg : RandCfg r) :
    runRand w p T cfg = OracleComp.iterate T (stepRand w p) cfg := by
  induction T generalizing cfg with
  | zero => simp [runRand_zero]
  | succ T ih =>
    rw [runRand_succ, OracleComp.iterate_succ_bind]
    exact congrArg (stepRand w p cfg >>= ·) (funext ih)

/-- `stepRandFinite` faithfully refines `stepRand` under `FiniteRandCfg.denote`. -/
theorem stepRandFinite_eq_map_denote (w : ℕ) (p : Program B r) (cfg : FiniteRandCfg B r) :
    FiniteRandCfg.denote <$> stepRandFinite w p cfg = stepRand w p cfg.denote := by
  rcases cfg with _ | ⟨_ | v, fs⟩
  · simp [stepRandFinite, FiniteRandCfg.denote, stepRand_faulted]
  · cases hr : randAt p fs.pc with
    | none =>
      have hne : ∀ dst src, p[fs.pc]? ≠ some (.rand dst src) := fun dst src hpc => by
        simp [randAt, hpc] at hr
      have hden := denote_detStepFinite (w := w) (p := p) (fs := fs) hr
      simp only [stepRandFinite, hr, FiniteRandCfg.denote]
      rw [stepRand_eq_ofOutcome_of_ne_rand (s := finiteToWordState fs) hne]
      change FiniteRandCfg.denote <$> pure (detStepFinite w p fs) =
        pure (RandCfg.ofOutcome (finiteToWordData fs) (step w p (finiteToWordState fs)))
      rw [← hden]
      rfl
    | some ds =>
      rcases ds with ⟨dst, src⟩
      have hpc := randAt_eq_some_iff.mp hr
      have hreg : (finiteToWordState fs).data.regs src = fs.regs src := rfl
      by_cases hfit : Fits w (fs.regs src)
      · simp only [stepRandFinite, hr, hfit, ↓reduceIte, FiniteRandCfg.denote,
          stepRand_rand_of_fits hpc (hreg ▸ hfit), map_bind, map_pure]
        congr 1 with k : 1
      · simp only [stepRandFinite, hr, hfit, ↓reduceIte, FiniteRandCfg.denote,
          stepRand_rand_of_not_fits hpc (hreg ▸ hfit), map_pure]
  · simp [stepRandFinite, FiniteRandCfg.denote, stepRand_halted]

/-- `runRandFinite` faithfully refines `runRand` under `FiniteRandCfg.denote`. -/
theorem eval_runRandFinite_denote (w : ℕ) (p : Program B r) (T : ℕ) (cfg : FiniteRandCfg B r) :
    (ProbComp.eval (runRandFinite w p T cfg)).map FiniteRandCfg.denote =
      ProbComp.eval (runRand w p T cfg.denote) := by
  rw [runRandFinite, runRand_eq_iterate_stepRand, ← ProbComp.eval_map]
  congr 1
  induction T generalizing cfg with
  | zero => simp
  | succ T ih =>
    rw [OracleComp.iterate_succ_bind, OracleComp.iterate_succ_bind, map_bind,
      ← stepRandFinite_eq_map_denote w p cfg, bind_map_left]
    exact congrArg (stepRandFinite w p cfg >>= ·) (funext ih)

/-- `stepRandSim` preserves `FiniteRandCfg.BoundedIn w (labelBound p.toGeneric) (E + 1)`. -/
theorem stepRandSim_boundedIn {w prec E : ℕ} {p : Program B r} {cfg cfg' : FiniteRandCfg B r}
    (hcfg : cfg.BoundedIn w (labelBound p.toGeneric) E)
    (hmem : cfg' ∈ (stepRandSim w prec p cfg).support) :
    cfg'.BoundedIn w (labelBound p.toGeneric) (E + 1) := by
  rcases cfg with _ | ⟨_ | v, fs⟩
  · cases OracleComp.eq_of_mem_supportWith_pure hmem; trivial
  · obtain ⟨hw, hpc, hE⟩ := hcfg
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
        have hk' : k ∈ (ProbComp.sampleModNat ((fs.regs src).size + prec)
            (fs.regs src + 1)).support := hk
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
  · cases OracleComp.eq_of_mem_supportWith_pure hmem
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
def IsDyadicBound (n : ℕ) : Prop :=
  ∃ k, n + 1 = 2 ^ k

@[simp]
theorem isDyadicBound_zero : IsDyadicBound 0 :=
  ⟨0, rfl⟩

@[simp]
theorem isDyadicBound_one : IsDyadicBound 1 :=
  ⟨1, rfl⟩

theorem isDyadicBound_two_pow_sub_one (k : ℕ) : IsDyadicBound (2 ^ k - 1) :=
  ⟨k, Nat.sub_add_cancel (Nat.one_le_two_pow (n := k))⟩

theorem isDyadicBound_iff_two_pow_size (n : ℕ) :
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
def RandDyadicBounds (w : ℕ) (p : Program B r) (s : State r) (T : ℕ) : Prop :=
  OracleComp.QueriesSatisfy IsDyadicBound (runRand w p T (.running s))

/-- Any query-constant bound equal to a dyadic range satisfies `RandDyadicBounds`. -/
theorem RandDyadicBounds.of_queriesSatisfy_eq {w T u : ℕ} {p : Program B r} {s : State r}
    (hu : IsDyadicBound u) (hq : OracleComp.QueriesSatisfy (· = u) (runRand w p T (.running s))) :
    RandDyadicBounds w p s T :=
  hq.mono fun _ hn => hn ▸ hu

private theorem eval_sampleModNat_zero_eq_unifFin {n : ℕ} (hn : IsDyadicBound n) :
    ProbComp.eval (ProbComp.sampleModNat (n.size + 0) (n + 1)) =
      ProbComp.eval (Fin.val <$> ProbComp.unifFin n) := by
  have hpow : 2 ^ n.size = n + 1 := (isDyadicBound_iff_two_pow_size n).mp hn
  rw [Nat.add_zero, ProbComp.eval_sampleModNat, ProbComp.eval_map, ProbComp.eval_unifFin,
    ← PMF.uniformOfFintype_map_equiv (finCongr hpow), PMF.map_comp]
  refine congrArg (PMF.map · (PMF.uniformOfFintype (Fin (2 ^ n.size)))) (funext fun x => ?_)
  have hlt : x.val < n + 1 := by simpa [hpow] using x.isLt
  simp [Nat.mod_eq_of_lt hlt]

private theorem queriesSatisfy_bind_mp {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {program : OracleComp spec α} {next : α → OracleComp spec β} {q : ι → Prop}
    (h : OracleComp.QueriesSatisfy q (program >>= next)) :
    OracleComp.QueriesSatisfy q program ∧
      ∀ a ∈ program.support, OracleComp.QueriesSatisfy q (next a) := by
  induction program with
  | pure a =>
    refine ⟨OracleComp.QueriesSatisfy.pure a, fun b hb => ?_⟩
    cases OracleComp.eq_of_mem_supportWith_pure hb
    simpa using h
  | liftBind u cont ih =>
    change OracleComp.QueriesSatisfy q
      (PFunctor.FreeM.liftBind u (fun a => cont a >>= next)) at h
    obtain ⟨hu, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp h
    refine ⟨OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨hu, fun a => (ih a (hcont a)).1⟩,
      fun b hb => ?_⟩
    rw [show PFunctor.FreeM.liftBind u cont = OracleComp.query u >>= cont from rfl,
      OracleComp.mem_supportWith_bind_iff] at hb
    obtain ⟨a, _, hab⟩ := hb
    exact (ih a (hcont a)).2 b hab

private theorem eval_stepRandSim_zero_eq_stepRandFinite {w : ℕ} {p : Program B r}
    {cfg : FiniteRandCfg B r}
    (hd : OracleComp.QueriesSatisfy IsDyadicBound (stepRand w p cfg.denote)) :
    ProbComp.eval (stepRandSim w 0 p cfg) = ProbComp.eval (stepRandFinite w p cfg) := by
  rcases cfg with _ | ⟨_ | v, fs⟩
  · rfl
  · cases hr : randAt p fs.pc with
    | none => simp [stepRandSim, stepRandFinite, hr]
    | some ds =>
      rcases ds with ⟨dst, src⟩
      have hpc := randAt_eq_some_iff.mp hr
      have hreg : (finiteToWordState fs).data.regs src = fs.regs src := rfl
      by_cases hfit : Fits w (fs.regs src)
      · have hq : IsDyadicBound (fs.regs src) := by
          have hst := stepRand_rand_of_fits (w := w) (p := p) (s := finiteToWordState fs) hpc
            (hreg ▸ hfit)
          change stepRand w p (FiniteRandCfg.denote (some (none, fs))) = _ at hst
          rw [hst] at hd
          exact (OracleComp.QueriesSatisfy.liftBind_iff.mp hd).1
        simp only [stepRandSim, stepRandFinite, hr, hfit, ↓reduceIte, ProbComp.eval_bind]
        rw [eval_sampleModNat_zero_eq_unifFin hq, ProbComp.eval_map, PMF.bind_map]
        rfl
      · simp [stepRandSim, stepRandFinite, hr, hfit]
  · rfl

private theorem eval_iterate_stepRandSim_zero {w T : ℕ} {p : Program B r}
    {cfg : FiniteRandCfg B r}
    (hd : OracleComp.QueriesSatisfy IsDyadicBound (runRand w p T cfg.denote)) :
    ProbComp.eval (runRandSim w 0 p T cfg) = ProbComp.eval (runRandFinite w p T cfg) := by
  induction T generalizing cfg with
  | zero => simp [runRandSim, runRandFinite]
  | succ T ih =>
    rw [runRand_succ] at hd
    obtain ⟨hd1, hd2⟩ := queriesSatisfy_bind_mp hd
    rw [runRandSim, runRandFinite, OracleComp.iterate_succ_bind, OracleComp.iterate_succ_bind,
      ProbComp.eval_bind, ProbComp.eval_bind, eval_stepRandSim_zero_eq_stepRandFinite hd1]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun next hnext => ?_
    rw [ProbComp.support_eval] at hnext
    apply ih
    apply hd2
    have hm : next.denote ∈ (FiniteRandCfg.denote <$> stepRandFinite w p cfg).support :=
      OracleComp.mem_supportWith_map_iff.mpr ⟨next, hnext, rfl⟩
    rwa [stepRandFinite_eq_map_denote] at hm

/-- **Exact dyadic fair-coin simulation.** When every `unifFin` query made by `runRand` has a
power-of-two range `n + 1 = 2 ^ k`, `runRandSim` at precision `prec = 0` matches `evalRand`
identically after denoting finite configurations. -/
theorem eval_runRandSim_zero_eq_evalRand {w T : ℕ} {p : Program B r} {cfg : FiniteRandCfg B r}
    {s : State r} (hden : cfg.denote = .running s) (hd : RandDyadicBounds w p s T) :
    (ProbComp.eval (runRandSim w 0 p T cfg)).map FiniteRandCfg.denote = evalRand w p T s := by
  have hd' : OracleComp.QueriesSatisfy IsDyadicBound (runRand w p T cfg.denote) := by
    rwa [hden]
  rw [eval_iterate_stepRandSim_zero hd', eval_runRandFinite_denote, hden, evalRand]

private noncomputable def approxFin (prec n : ℕ) : ProbComp (Fin (n + 1)) :=
  (fun k => ⟨k % (n + 1), Nat.mod_lt k (Nat.succ_pos n)⟩) <$>
    ProbComp.sampleModNat (n.size + prec) (n + 1)

private theorem dist_approxFin_unifFin_le (prec n : ℕ) :
    CloseTo (PMF.uniformOfFintype (Fin (n + 1))) (ProbComp.eval (approxFin prec n))
      ((1 : ℝ≥0∞) / 2 ^ prec) := by
  have hcast := ProbComp.dist_map_natCast_eval_sampleModNat_le (n.size + prec) (n + 1)
  let e : ZMod (n + 1) ↪ Fin (n + 1) :=
    ⟨fun z => ⟨z.val, ZMod.val_lt z⟩, fun a b h => ZMod.val_injective _ (congrArg Fin.val h)⟩
  have h1 : ((ProbComp.eval (ProbComp.sampleModNat (n.size + prec) (n + 1))).map
      (Nat.cast : ℕ → ZMod (n + 1))).map e = ProbComp.eval (approxFin prec n) := by
    rw [approxFin, ProbComp.eval_map, ProbComp.eval_sampleModNat]
    simp only [PMF.map_comp, Function.comp_def]
    congr 1
  have h2 : (PMF.uniformOfFintype (ZMod (n + 1))).map e = PMF.uniformOfFintype (Fin (n + 1)) := by
    let eqv : ZMod (n + 1) ≃ Fin (n + 1) :=
      ⟨fun z => ⟨z.val, ZMod.val_lt z⟩, fun i => i.val,
        fun z => by simp, fun i => by ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]⟩
    exact PMF.uniformOfFintype_map_equiv eqv
  have hdist : dist (PMF.uniformOfFintype (Fin (n + 1))) (ProbComp.eval (approxFin prec n)) ≤
      ((n + 1 : ℝ≥0) / 2 ^ (n.size + prec)) := by
    rw [← h1, ← h2, dist_comm]
    refine (Probability.PMF.dist_map_le _ _ e).trans ?_
    exact_mod_cast hcast
  have hlt : n + 1 ≤ 2 ^ n.size := Nat.succ_le_of_lt (Nat.lt_size_self n)
  have hbound : ((n + 1 : ℝ≥0) / 2 ^ (n.size + prec)) ≤ (1 : ℝ≥0) / 2 ^ prec := by
    rw [pow_add]
    have hpow : (0 : ℝ≥0) < 2 ^ n.size := by positivity
    calc ((n + 1 : ℝ≥0) / (2 ^ n.size * 2 ^ prec))
        ≤ ((2 ^ n.size : ℝ≥0) / (2 ^ n.size * 2 ^ prec)) := by
          gcongr; exact_mod_cast hlt
      _ = (1 : ℝ≥0) / 2 ^ prec := by
          rw [← div_div, div_self hpow.ne']
  have hc := closeTo_of_dist_le (hdist.trans hbound)
  simpa only [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
    ENNReal.coe_ofNat] using hc

private theorem stepRandSim_eq_interpret_stepRand (w prec : ℕ) (p : Program B r)
    (cfg : FiniteRandCfg B r) :
    FiniteRandCfg.denote <$> stepRandSim w prec p cfg =
      OracleComp.interpret (fun n => approxFin prec n) (stepRand w p cfg.denote) := by
  rcases cfg with _ | ⟨_ | v, fs⟩
  · simp [stepRandSim, FiniteRandCfg.denote, stepRand_faulted]
  · cases hr : randAt p fs.pc with
    | none =>
      have hne : ∀ dst src, p[fs.pc]? ≠ some (.rand dst src) := fun dst src hpc => by
        simp [randAt, hpc] at hr
      have hden := denote_detStepFinite (w := w) (p := p) (fs := fs) hr
      simp only [stepRandSim, hr, FiniteRandCfg.denote]
      rw [stepRand_eq_ofOutcome_of_ne_rand (s := finiteToWordState fs) hne,
        OracleComp.interpret_pure]
      change FiniteRandCfg.denote <$> pure (detStepFinite w p fs) = _
      rw [map_pure, hden]
      rfl
    | some ds =>
      rcases ds with ⟨dst, src⟩
      have hpc := randAt_eq_some_iff.mp hr
      have hreg : (finiteToWordState fs).data.regs src = fs.regs src := rfl
      by_cases hfit : Fits w (fs.regs src)
      · simp only [stepRandSim, hr, hfit, ↓reduceIte, FiniteRandCfg.denote,
          stepRand_rand_of_fits hpc (hreg ▸ hfit), OracleComp.interpret_bind,
          OracleComp.interpret_pure, ProbComp.unifFin, OracleComp.interpret_query, approxFin,
          ProbComp.sampleModNat, map_eq_pure_bind, bind_assoc, pure_bind]
        congr 1 with bits : 1
        simp only [Nat.mod_mod, finiteToWordState]
        rfl
      · simp only [stepRandSim, stepRand_rand_of_not_fits hpc (hreg ▸ hfit), hr, hfit, ↓reduceIte,
          FiniteRandCfg.denote, map_pure, OracleComp.interpret_pure]
  · simp [stepRandSim, FiniteRandCfg.denote, stepRand_halted]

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

/-- **General all-event statistical closeness for `unifFin` simulation.** Replacing each
`unifFin n` instruction by fair-coin modular sampling `sampleModNat (n.size + prec) (n + 1)` gives
output distribution within `(R : ℝ≥0∞) / 2 ^ prec` of `evalRand w p T s` whenever at most `R` `rand`
calls are made on any path. -/
theorem closeTo_evalRand_runRandSim {w prec T R : ℕ} {p : Program B r} {cfg : FiniteRandCfg B r}
    {s : State r} (hden : cfg.denote = .running s) (hcalls : RandCallsBounded w p s T R) :
    CloseTo (evalRand w p T s)
      ((ProbComp.eval (runRandSim w prec p T cfg)).map FiniteRandCfg.denote)
      ((R : ℝ≥0∞) / 2 ^ prec) := by
  have hcalls' : OracleComp.IsCostBounded (fun _ => 1) (runRand w p T cfg.denote) R := by
    rwa [hden]
  have h1 := OracleComp.closeTo_run_interpret_simulation_readOnly (cost := fun _ => 1)
    (oracle := fun n (_ : Unit) => (·, ()) <$> PMF.uniformOfFintype (Fin (n + 1)))
    (oracle' := fun _ n => ProbComp.eval (approxFin prec n))
    (relate := fun _ => PMF.pure ()) (ε := (1 : ℝ≥0∞) / 2 ^ prec)
    (step := fun n _ => by
      have hm := (dist_approxFin_unifFin_le prec n).map (fun x : Fin (n + 1) => (x, ()))
      have heq : (((·, ()) <$> PMF.uniformOfFintype (Fin (n + 1))).bind fun x =>
          (PMF.pure ()).map (x.1, ·)) =
          PMF.map (fun x : Fin (n + 1) => (x, ())) (PMF.uniformOfFintype (Fin (n + 1))) := by
        ext ⟨a, b⟩
        simp [PMF.bind_apply, PMF.map_apply]
      rw [heq]
      simpa only [PMF.pure_bind, Nat.cast_one, one_mul] using hm)
    (runRand w p T cfg.denote) hcalls' ()
  have hL : ((OracleComp.interpret (m := StateT Unit PMF)
      (fun n (_ : Unit) => (·, ()) <$> PMF.uniformOfFintype (Fin (n + 1)))
      (runRand w p T cfg.denote)).run ()).map Prod.fst = evalRand w p T s := by
    rw [OracleComp.run_interpret_stateless, hden, evalRand, ProbComp.eval,
      OracleComp.evalWith_eq_interpret]
    have hfst : ∀ q : PMF (RandCfg r),
        PMF.map Prod.fst ((·, ()) <$> q) = q := fun q => by
      change PMF.map Prod.fst (PMF.map (·, ()) q) = q
      rw [PMF.map_comp]
      exact PMF.map_id q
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

/-- Unconditional statistical closeness using the trivial call budget `R = T`. -/
theorem stepRand_isQueryBounded_one (w : ℕ) (p : Program B r) (cfg : RandCfg r) :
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

theorem runRand_isQueryBounded_steps (w T : ℕ) (p : Program B r) (s : State r) :
    RandCallsBounded w p s T T := by
  suffices h : ∀ T (cfg : RandCfg r), (runRand w p T cfg).IsQueryBounded T from h T (.running s)
  intro n cfg
  induction n generalizing cfg with
  | zero => simp only [runRand_zero]; exact .pure _ 0
  | succ n ih =>
    rw [runRand_succ]
    simpa only [Nat.add_comm 1 n] using (stepRand_isQueryBounded_one w p cfg).bind ih

theorem closeTo_evalRand_runRandSim_steps {w prec T : ℕ} {p : Program B r}
    {cfg : FiniteRandCfg B r} {s : State r} (hden : cfg.denote = .running s) :
    CloseTo (evalRand w p T s)
      ((ProbComp.eval (runRandSim w prec p T cfg)).map FiniteRandCfg.denote)
      ((T : ℝ≥0∞) / 2 ^ prec) :=
  closeTo_evalRand_runRandSim hden (runRand_isQueryBounded_steps w T p s)

end RandSim

/-! ## Turing-machine degrees and tidy single-step simulator -/

section Degree

variable {B : Basis} {r : ℕ}

/-- Decoding a most-significant-first raw bit word to a binary natural has degree `(1, 1)`. -/
theorem binaryValue_degree :
    ComputableInDegree BitString.binaryValue encBits encNat 1 1 := by
  have hof : ComputableInDegree ofBits encBits encNat 1 1 :=
    ComputableInO.bitsToNat.computableInDegree ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl
  have hcomp := hof.comp ComputableInDegree.bitsReverse
  refine hcomp.of_enc_eq fun w => ?_
  simp only [Function.comp_apply, ofBits_reverse]

private theorem divModStep_nz_degree :
    ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × Bool =>
        if decide (p.1.1 ≤ p.1.2.2 + p.1.2.2 + if p.2 then (1 : ℕ) else 0) then
          (p.1.2.1 + p.1.2.1 + 1, (p.1.2.2 + p.1.2.2 + if p.2 then 1 else 0) - p.1.1)
        else (p.1.2.1 + p.1.2.1, p.1.2.2 + p.1.2.2 + if p.2 then 1 else 0))
      (encProd (encProd encNat (encProd encNat encNat)) encBool) (encProd encNat encNat) 1 1 := by
  let encS := encProd encNat (encProd encNat encNat)
  let encIn := encProd encS encBool
  have hs : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1) encIn encS 1 1 :=
    .fst encS encBool
  have hb : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1.1) encIn encNat 1 1 :=
    ((ComputableInDegree.fst encNat (encProd encNat encNat)).comp hs).mono
  have hqr : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1.2)
      encIn (encProd encNat encNat) 1 1 :=
    ((ComputableInDegree.snd encNat (encProd encNat encNat)).comp hs).mono
  have hq : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1.2.1) encIn encNat 1 1 :=
    ((ComputableInDegree.fst encNat encNat).comp hqr).mono
  have hr : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1.2.2) encIn encNat 1 1 :=
    ((ComputableInDegree.snd encNat encNat).comp hqr).mono
  have hd : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × Bool => if p.2 then (1 : ℕ) else 0) encIn encNat 1 1 :=
    ((ComputableInDegree.of_finite (encIn := encBool) (encMid := encNat)
      (fun b : Bool => if b then 1 else 0)).comp (ComputableInDegree.snd encS encBool)).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hr' : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1.2.2 + p.1.2.2 + (if p.2 then 1 else 0))
      encIn encNat 1 1 :=
    (ComputableInDegree.natAdd.comp
      ((ComputableInDegree.natAdd.comp (hr.prod hr)).prod hd)).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hq' : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1.2.1 + p.1.2.1) encIn encNat
      1 1 :=
    (ComputableInDegree.natAdd.comp (hq.prod hq)).mono (d' := 1) (e' := 1) (by omega) (by omega)
  have hle : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × Bool => decide (p.1.1 ≤ p.1.2.2 + p.1.2.2 + if p.2 then 1 else 0))
      encIn encBool 1 1 :=
    (ComputableInDegree.natLe.comp (hb.prod hr')).mono (d' := 1) (e' := 1) (by omega) (by omega)
  have hfit : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × Bool =>
        (p.1.2.1 + p.1.2.1 + 1, (p.1.2.2 + p.1.2.2 + if p.2 then 1 else 0) - p.1.1))
      encIn (encProd encNat encNat) 1 1 :=
    ((ComputableInDegree.natSucc.comp hq').prod
      ((ComputableInDegree.natSub.comp (hr'.prod hb)).mono (d' := 1) (e' := 1) (by omega)
        (by omega))).mono (d' := 1) (e' := 1) (by omega) (by omega)
  exact hle.ite_le hfit ((hq'.prod hr').mono (d' := 1) (e' := 1) (by omega) (by omega))
    (by decide) (by decide)

private theorem divModStep_degree :
    ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => BinaryDiv.divModStep p.1.1 p.1.2 p.2)
      (encProd (encProd encNat (encProd encNat encNat)) encBool) (encProd encNat encNat) 1 1 := by
  let encS := encProd encNat (encProd encNat encNat)
  let encIn := encProd encS encBool
  have hs : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1) encIn encS 1 1 :=
    .fst encS encBool
  have hb : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1.1) encIn encNat 1 1 :=
    ((ComputableInDegree.fst encNat (encProd encNat encNat)).comp hs).mono
  have hr : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1.2.2) encIn encNat 1 1 :=
    ((ComputableInDegree.snd encNat encNat).comp
      ((ComputableInDegree.snd encNat (encProd encNat encNat)).comp hs)).mono
  have hd : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × Bool => if p.2 then (1 : ℕ) else 0) encIn encNat 1 1 :=
    ((ComputableInDegree.of_finite (encIn := encBool) (encMid := encNat)
      (fun b : Bool => if b then 1 else 0)).comp (ComputableInDegree.snd encS encBool)).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hr' : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × Bool => p.1.2.2 + p.1.2.2 + (if p.2 then 1 else 0))
      encIn encNat 1 1 :=
    (ComputableInDegree.natAdd.comp
      ((ComputableInDegree.natAdd.comp (hr.prod hr)).prod hd)).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hz : ComputableInDegree (fun p : (ℕ × (ℕ × ℕ)) × Bool => decide (p.1.1 = 0))
      encIn encBool 1 1 :=
    (ComputableInDegree.natIsZero.comp hb).mono (d' := 1) (e' := 1) (by omega) (by omega)
  have hzero : ComputableInDegree
      (fun p : (ℕ × (ℕ × ℕ)) × Bool => ((0 : ℕ), p.1.2.2 + p.1.2.2 + if p.2 then 1 else 0))
      encIn (encProd encNat encNat) 1 1 :=
    ((ComputableInDegree.const (encIn := encIn) (0 : ℕ)).prod hr').mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  refine (hz.ite_le hzero divModStep_nz_degree (by decide) (by decide)).of_enc_eq fun p => ?_
  by_cases h0 : p.1.1 = 0
  · simp [BinaryDiv.divModStep, h0, two_mul]
  · simp [BinaryDiv.divModStep, h0, two_mul]

/-- Binary remainder `(a, b) ↦ a % b` has time degree `2` and output degree `1`. -/
theorem binaryMod_degree :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 % p.2) (encProd encNat encNat) encNat 2 1 := by
  have hbits : ComputableInDegree Nat.bits encNat encBits 1 1 := .of_eq fun _ => rfl
  have hlist := (ComputableInDegree.bitsReverse.comp
    (hbits.comp (ComputableInDegree.fst encNat encNat))).mono (d' := 1) (e' := 1)
  have hfold := ComputableInDegree.foldlWith (encP := encNat) (encA := encBool) (encL := encBits)
    (encB := encProd encNat encNat) (par := Prod.snd) (list := fun p : ℕ × ℕ => p.1.bits.reverse)
    (init := fun _ => (0, 0)) (step := BinaryDiv.divModStep)
    (ComputableInDegree.snd encNat encNat) hlist (ComputableInDegree.const (0, 0))
    divModStep_degree
    (B := fun p => 3 * (encProd encNat encNat p).length + 1)
    ((DegreeBounded.self.smul 3).add_const 1)
    (fun p i _ => by
      have hlen := BinaryDiv.length_encProd_foldl_divModStep_le p.2 (p.1.bits.reverse.take i)
      have htake : (p.1.bits.reverse.take i).length ≤ (encProd encNat encNat p).length := by
        calc (p.1.bits.reverse.take i).length
            ≤ p.1.bits.reverse.length := List.length_take_le' _ _
          _ = (encNat p.1).length := by simp
          _ ≤ (encProd encNat encNat p).length := length_le_encProd_left encNat encNat p
      omega)
  have hmod := ((ComputableInDegree.snd encNat encNat).comp hfold).mono (d' := 2) (e' := 1)
    (by decide) (by decide)
  refine hmod.of_enc_eq fun p => ?_
  simp only [Function.comp_apply, BinaryDiv.divMod_eq]

/-- Tidy fair-coin sampler: draws `x.length` fair bits onto the output tape and rewinds the input
head back to position `1` in `2 * x.length + 3` steps. -/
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

/-- `tidySampleList` computes `BitString.sampleList x.length` tidily in `2 * x.length + 3` steps. -/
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
  have hrew := Turing.MultiTapeTM.runFrom_rewindInput (input := x) ⟨x.length + 1, by omega⟩
    Fin.elim0 Fin.elim0 (out₀ ++ tail)
  rw [← (Prod.mk.inj hfeq).1]
  simp [Turing.MultiTapeMachine.Sequential.right, Turing.MultiTapeMachine.Sequential.start,
    UniformListMachine.config, Turing.Cfg.mapState, Turing.Cfg.withState,
    Turing.MultiTapePTM.ofDeterministic]

end Degree

/-! ## Loop-state step degrees and clocked multi-step simulation -/

section LoopStep

variable {B : Basis} {r : ℕ}

/-- Any polynomial-time function computes within some concrete degree `D ≥ 3`. -/
theorem computableInPolyTime_exists_degree {α β : Type} {f : α → β}
    {ei : α ↪ List Bool} {eo : β ↪ List Bool}
    (h : Turing.MultiTapeTM.ComputableInPolyTime f ei eo) :
    ∃ D ≥ 3, ComputableInDegree f ei eo D D := by
  obtain ⟨t, s, ht, hs, hf⟩ := h.exists_computableInO
  obtain ⟨ct, dt, hdt⟩ := ht.exists_le
  obtain ⟨cs, ds, hds⟩ := hs.exists_le
  let D := max 3 (max dt ds)
  refine ⟨D, le_max_left _ _, ?_⟩
  exact hf.computableInDegree
    ⟨ct, fun a => (hdt a).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) ((le_max_left dt ds).trans (le_max_right 3 _))))⟩
    ⟨cs, fun a => (hds a).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) ((le_max_right dt ds).trans (le_max_right 3 _))))⟩
    le_rfl

private theorem cfgOfResult_degree :
    ComputableInDegree
      (fun q : FiniteState B.genericModel r × FiniteState.Result B.genericModel r =>
        cfgOfResult q.1 q.2)
      (encProd (FiniteState.encoding B.encoding) (FiniteState.resultEncoding B.encoding))
      (FiniteRandCfg.encoding B r) 1 1 := by
  let encFS := FiniteState.encoding (r := r) B.encoding
  have hLeft : Turing.MultiTapeTM.ComputableInO
      (fun q : FiniteState B.genericModel r × FiniteState B.genericModel r =>
        some ((none : Option ℕ), q.2))
      (encProd encFS encFS) (FiniteRandCfg.encoding B r)
      (fun q => (encProd encFS encFS q).length) (fun q => (encProd encFS encFS q).length) :=
    (ComputableInDegree.optionSome (enc₁ := encProd (encSilentOption encNat) encFS).comp
      ((ComputableInDegree.const (none : Option ℕ)).prod
        (ComputableInDegree.snd encFS encFS))).inO_one
  have hRight : Turing.MultiTapeTM.ComputableInO
      (fun q : FiniteState B.genericModel r × ℕ => some (some q.2, q.1))
      (encProd encFS encNat) (FiniteRandCfg.encoding B r)
      (fun q => (encProd encFS encNat q).length) (fun q => (encProd encFS encNat q).length) :=
    (ComputableInDegree.optionSome (enc₁ := encProd (encSilentOption encNat) encFS).comp
      ((ComputableInDegree.optionSome (enc₁ := encNat).comp
        (ComputableInDegree.snd encFS encNat)).prod (ComputableInDegree.fst encFS encNat))).inO_one
  have hSum := Turing.MultiTapeTM.ComputableInO.sumElimSnd hLeft hRight
  have hOpt := Turing.MultiTapeTM.ComputableInO.optionElimSnd
    (Turing.MultiTapeTM.ComputableInO.const (encIn := encFS) (none : FiniteRandCfg B r)) hSum
  have hMono : Turing.MultiTapeTM.ComputableInO
      (fun q : FiniteState B.genericModel r × Option (FiniteState B.genericModel r ⊕ ℕ) =>
        q.2.elim none (Sum.elim (fun fs' => some (none, fs')) (fun v => some (some v, q.1))))
      (encProd encFS (FiniteState.resultEncoding B.encoding)) (FiniteRandCfg.encoding B r)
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
      (encProd encFS (FiniteState.resultEncoding B.encoding)) (FiniteRandCfg.encoding B r) 1 1 :=
    hMono.computableInDegree ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl
  exact hDeg.of_enc_eq fun q => by rcases q with ⟨fs, _ | (_ | _)⟩ <;> rfl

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
  obtain ⟨D, hD, hstep⟩ := computableInPolyTime_exists_degree
    (FiniteState.step_polyTime B.encoding (B.nativePrimitivesOfPolyTime hop) p.toGeneric
      (B.nativePrimitivesOfPolyTime_isPolynomial hop))
  refine ⟨D, hD, ?_⟩
  have hcomp := cfgOfResult_degree.comp
    ((ComputableInDegree.snd encUnary (FiniteState.encoding B.encoding)).prod hstep)
  exact (hcomp.mono (by omega) (by omega)).of_enc_eq fun _ => rfl

/-- Loop state `(remainingSteps, ((width, prec), cfg))` iterated by `loopStepMachine`. -/
abbrev LoopState (B : Basis) (r : ℕ) : Type :=
  ℕ × ((ℕ × ℕ) × FiniteRandCfg B r)

/-- Encoding of `LoopState`: `remainingSteps` in binary, `(width, prec)` in unary, and `cfg` via
`FiniteRandCfg.encoding`. -/
noncomputable def loopStateEnc (B : Basis) (r : ℕ) : LoopState B r ↪ List Bool :=
  encProd encNat (encProd (encProd encUnary encUnary) (FiniteRandCfg.encoding B r))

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

private theorem randCfgBound_mono {r L w E E' : ℕ} (h : E ≤ E') :
    randCfgBound r L w E ≤ randCfgBound r L w E' := by
  simp only [randCfgBound, stateBound]
  gcongr

/-- Monotonicity of `loopBound` in the initial sparse-memory entry bound `E`. -/
theorem loopBound_mono {r L w prec E E' T : ℕ} (h : E ≤ E') :
    loopBound r L w prec E T ≤ loopBound r L w prec E' T := by
  have := randCfgBound_mono (r := r) (L := L) (w := w) (Nat.add_le_add_right h T)
  simp only [loopBound]
  omega

theorem length_loopStateEnc_le {c T w prec L E : ℕ} {cfg : FiniteRandCfg B r}
    (hc : c ≤ T) (hcfg : cfg.BoundedIn w L E) :
    (loopStateEnc B r (c, ((w, prec), cfg))).length ≤ loopBound r L w prec E T := by
  have hcl : (encNat c).length ≤ (encNat T).length := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hc
  have hcfgl := (FiniteRandCfg.length_encoding_le hcfg).trans
    (randCfgBound_mono (Nat.le_add_right E T))
  simp only [loopStateEnc, loopBound, length_encProd, encUnary_apply, List.length_replicate]
  omega

/-- Uniform step-bounded length estimate for `LoopState` throughout a `T`-step run. -/
theorem length_loopStateEnc_le_add {c n T w prec L E : ℕ} {cfg : FiniteRandCfg B r}
    (hc : c ≤ T) (hn : n ≤ T) (hcfg : cfg.BoundedIn w L (E + n)) :
    (loopStateEnc B r (c, ((w, prec), cfg))).length ≤ loopBound r L w prec E T := by
  have hcl : (encNat c).length ≤ (encNat T).length := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hc
  have hcfgl := (FiniteRandCfg.length_encoding_le hcfg).trans
    (randCfgBound_mono (Nat.add_le_add_left hn E))
  simp only [loopStateEnc, loopBound, length_encProd, encUnary_apply, List.length_replicate]
  omega

private theorem fsFields_degree :
    ComputableInDegree
      (fun fs : FiniteState B.genericModel r =>
        (fs.pc, (fs.regs, (fs.default, fs.memory))))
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

private theorem randBitLenAux_degree (sub : Program B r) (pos : ℕ) :
    ComputableInDegree
      (fun q : (ℕ × ℕ) × FiniteState B.genericModel r => randBitLenAux q.1.1 q.1.2 q.2 sub pos)
      (encProd (encProd encUnary encUnary) (FiniteState.encoding B.encoding)) encUnary 2 1 := by
  let encWP := encProd encUnary encUnary
  let encFS := FiniteState.encoding (r := r) B.encoding
  let encIn := encProd encWP encFS
  have hw : ComputableInDegree (fun q : (ℕ × ℕ) × FiniteState B.genericModel r => q.1.1)
      encIn encUnary 1 1 :=
    ((ComputableInDegree.fst encUnary encUnary).comp (.fst encWP encFS)).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hp : ComputableInDegree (fun q : (ℕ × ℕ) × FiniteState B.genericModel r => q.1.2)
      encIn encUnary 1 1 :=
    ((ComputableInDegree.snd encUnary encUnary).comp (.fst encWP encFS)).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hpc := prod_fs_pc_degree (B := B) (r := r) encWP
  induction sub generalizing pos with
  | nil =>
    exact (ComputableInDegree.const (encIn := encIn) (encMid := encUnary) 0).mono
      (d' := 2) (e' := 1) (by omega) (by omega)
  | cons instr rest ih =>
    cases instr with
    | rand _ src =>
      have hreg := prod_fs_reg_degree (B := B) (r := r) encWP src
      have hcondEq : ComputableInDegree
          (fun q : (ℕ × ℕ) × FiniteState B.genericModel r => decide (q.2.pc = pos))
          encIn encBool 1 1 :=
        (ComputableInDegree.natEq.comp (hpc.prod (ComputableInDegree.const pos))).mono
          (d' := 1) (e' := 1) (by omega) (by omega)
      have hcondFit : ComputableInDegree
          (fun q : (ℕ × ℕ) × FiniteState B.genericModel r => decide (Fits q.1.1 (q.2.regs src)))
          encIn encBool 2 1 :=
        (fits_degree.comp (hw.prod hreg)).mono (d' := 2) (e' := 1) (by omega) (by omega)
      have hsize : ComputableInDegree
          (fun q : (ℕ × ℕ) × FiniteState B.genericModel r => (q.2.regs src).size)
          encIn encUnary 1 1 :=
        ((((ComputableInO.lengthUnary.comp_enc encNat).computableInDegree
          ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl :
            ComputableInDegree _ _ _ 1 1).comp hreg).mono
          (d' := 1) (e' := 1) (by omega) (by omega)).of_enc_eq fun q => by
          simp [encNat_apply, Nat.size_eq_bits_len]
      have hthen : ComputableInDegree
          (fun q : (ℕ × ℕ) × FiniteState B.genericModel r =>
            if decide (Fits q.1.1 (q.2.regs src)) then (q.2.regs src).size + q.1.2 else 0)
          encIn encUnary 2 1 :=
        ComputableInDegree.ite_le hcondFit (ComputableInDegree.unaryAdd hsize hp le_rfl le_rfl)
          (ComputableInDegree.const 0) (by omega) (by omega)
      exact (ComputableInDegree.ite_le hcondEq hthen (ih (pos + 1)) (by omega) (by omega)).of_enc_eq
        fun q => by simp [randBitLenAux]
    | op _ | jump _ | branch _ _ | halt _ => exact ih (pos + 1)

private theorem optionElim_zero_degree {α₁ α₂ : Type} {e₁ : α₁ ↪ List Bool}
    {e₂ : α₂ ↪ List Bool} {f : α₁ × α₂ → ℕ}
    (hf : ComputableInDegree f (encProd e₁ e₂) encUnary 2 1) :
    ComputableInDegree
      (fun q : α₁ × (Option ℕ × α₂) => q.2.1.elim (f (q.1, q.2.2)) (fun _ => 0))
      (encProd e₁ (encProd (encSilentOption encNat) e₂)) encUnary 2 1 := by
  let encPair := encProd (encSilentOption encNat) e₂
  let encIn := encProd e₁ encPair
  have hopt : ComputableInDegree (fun q : α₁ × (Option ℕ × α₂) => q.2.1)
      encIn (encSilentOption encNat) 1 1 :=
    ((ComputableInDegree.fst (encSilentOption encNat) e₂).comp
      (ComputableInDegree.snd e₁ encPair)).mono (d' := 1) (e' := 1) (by omega) (by omega)
  have hnone : ComputableInDegree (fun q : α₁ × (Option ℕ × α₂) => f (q.1, q.2.2))
      encIn encUnary 2 1 :=
    (hf.comp ((ComputableInDegree.fst e₁ encPair).prod
      ((ComputableInDegree.snd (encSilentOption encNat) e₂).comp
        (ComputableInDegree.snd e₁ encPair)))).mono (d' := 2) (e' := 1)
      (by simp only [Nat.max_self]; omega) (by simp only [Nat.max_self]; omega)
  exact ComputableInDegree.optionElim_le
    (body := fun (_ : α₁ × (Option ℕ × α₂)) (_ : ℕ) => (0 : ℕ))
    hopt hnone (ComputableInDegree.const 0) (by omega) (by omega)

private theorem loopStepBitLen_body_degree (p : Program B r) :
    ComputableInDegree
      (fun q : LoopState B r × (Option ℕ × FiniteState B.genericModel r) =>
        q.2.1.elim (randBitLenAux q.1.2.1.1 q.1.2.1.2 q.2.2 p 0) (fun _ => 0))
      (encProd (loopStateEnc B r) (encProd (encSilentOption encNat)
        (FiniteState.encoding B.encoding))) encUnary 2 1 := by
  have hBase : ComputableInDegree
      (fun q : LoopState B r × FiniteState B.genericModel r =>
        randBitLenAux q.1.2.1.1 q.1.2.1.2 q.2 p 0)
      (encProd (loopStateEnc B r) (FiniteState.encoding B.encoding)) encUnary 2 1 :=
    ((randBitLenAux_degree p 0).comp
      (((ComputableInDegree.fst (encProd encUnary encUnary)
        (FiniteRandCfg.encoding B r)).comp
        ((ComputableInDegree.snd encNat _).comp
          (.fst (loopStateEnc B r) (FiniteState.encoding B.encoding)))).prod
        (.snd (loopStateEnc B r) (FiniteState.encoding B.encoding)))).mono
      (d' := 2) (e' := 1) (by simp only [Nat.max_self]; omega)
      (by simp only [Nat.max_self]; omega)
  exact optionElim_zero_degree hBase

private theorem loopStepBitLen_degree (p : Program B r) :
    ComputableInDegree
      (fun s : LoopState B r =>
        if decide (s.1 = 0) then 0 else stepBitLen s.2.1.1 s.2.1.2 p s.2.2)
      (loopStateEnc B r) encUnary 2 1 := by
  let encL := loopStateEnc B r
  let encWP := encProd encUnary encUnary
  let encRest := encProd encWP (FiniteRandCfg.encoding B r)
  have hrest : ComputableInDegree (fun s : LoopState B r => s.2) encL encRest 1 1 :=
    .snd encNat encRest
  have hc0 : ComputableInDegree (fun s : LoopState B r => decide (s.1 = 0)) encL encBool 1 1 :=
    (ComputableInDegree.natIsZero.comp (ComputableInDegree.fst encNat encRest)).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hcfg : ComputableInDegree (fun s : LoopState B r => s.2.2)
      encL (FiniteRandCfg.encoding B r) 1 1 :=
    ((ComputableInDegree.snd encWP (FiniteRandCfg.encoding B r)).comp hrest).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hstep : ComputableInDegree (fun s : LoopState B r => stepBitLen s.2.1.1 s.2.1.2 p s.2.2)
      encL encUnary 2 1 :=
    (ComputableInDegree.optionElim_le
      (body := fun (s : LoopState B r) (q : Option ℕ × FiniteState B.genericModel r) =>
        q.1.elim (randBitLenAux s.2.1.1 s.2.1.2 q.2 p 0) (fun _ => 0))
      hcfg (ComputableInDegree.const 0)
      (loopStepBitLen_body_degree p) (by omega) (by omega)).of_enc_eq fun s => by
      rcases s with ⟨c, ⟨w, prec⟩, _ | ⟨_ | v, fs⟩⟩ <;> rfl
  exact ComputableInDegree.ite_le hc0 (ComputableInDegree.const 0) hstep (by omega) (by omega)

private theorem randStepBranch_degree {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e)
    (dst src : Fin r) :
    ComputableInDegree
      (fun q : ((ℕ × ℕ) × List Bool) × FiniteState B.genericModel r =>
        if decide (Fits q.1.1.1 (q.2.regs src)) then
          some (none, { q.2.set dst (BitString.binaryValue q.1.2 % (q.2.regs src + 1)) with
            pc := q.2.pc + 1 })
        else none)
      (encProd (encProd (encProd encUnary encUnary) encBits) (FiniteState.encoding B.encoding))
      (FiniteRandCfg.encoding B r) D e := by
  let encWP := encProd encUnary encUnary
  let encWPL := encProd encWP encBits
  let encFS := FiniteState.encoding (r := r) B.encoding
  let encIn := encProd encWPL encFS
  have hwpl : ComputableInDegree
      (fun q : ((ℕ × ℕ) × List Bool) × FiniteState B.genericModel r => q.1)
      encIn encWPL 1 1 := .fst encWPL encFS
  have hw : ComputableInDegree (fun q : ((ℕ × ℕ) × List Bool) × FiniteState B.genericModel r =>
      q.1.1.1) encIn encUnary 1 1 :=
    ((ComputableInDegree.fst encUnary encUnary).comp
      ((ComputableInDegree.fst encWP encBits).comp hwpl)).mono (d' := 1) (e' := 1)
      (by omega) (by omega)
  have hbits : ComputableInDegree (fun q : ((ℕ × ℕ) × List Bool) × FiniteState B.genericModel r =>
      q.1.2) encIn encBits 1 1 :=
    ((ComputableInDegree.snd encWP encBits).comp hwpl).mono (d' := 1) (e' := 1)
      (by omega) (by omega)
  have hpc := prod_fs_pc_degree (B := B) (r := r) encWPL
  have hregs := prod_fs_regs_degree (B := B) (r := r) encWPL
  have hdm := prod_fs_dm_degree (B := B) (r := r) encWPL
  have hreg := prod_fs_reg_degree (B := B) (r := r) encWPL src
  have hcondFit : ComputableInDegree
      (fun q : ((ℕ × ℕ) × List Bool) × FiniteState B.genericModel r =>
        decide (Fits q.1.1.1 (q.2.regs src)))
      encIn encBool 2 1 :=
    (fits_degree.comp (hw.prod hreg)).mono (d' := 2) (e' := 1) (by omega) (by omega)
  have hval : ComputableInDegree
      (fun q : ((ℕ × ℕ) × List Bool) × FiniteState B.genericModel r =>
        BitString.binaryValue q.1.2 % (q.2.regs src + 1))
      encIn encNat 2 1 :=
    (binaryMod_degree.comp ((binaryValue_degree.comp hbits).prod
      ((ComputableInDegree.natSucc.comp hreg).mono (d' := 1) (e' := 1) (by omega) (by omega)))).mono
      (d' := 2) (e' := 1) (by omega) (by omega)
  have hupd : ComputableInDegree
      (fun q : ((ℕ × ℕ) × List Bool) × FiniteState B.genericModel r =>
        Function.update q.2.regs dst (BitString.binaryValue q.1.2 % (q.2.regs src + 1)))
      encIn (encPi encNat) 2 1 :=
    ((((ComputableInO.pi_update encNat dst).computableInDegree
      ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl :
        ComputableInDegree _ _ _ 1 1)).comp (hregs.prod hval)).mono
      (d' := 2) (e' := 1) (by omega) (by omega)
  have hfs' : ComputableInDegree
      (fun q : ((ℕ × ℕ) × List Bool) × FiniteState B.genericModel r =>
        { q.2.set dst (BitString.binaryValue q.1.2 % (q.2.regs src + 1)) with pc := q.2.pc + 1 })
      encIn encFS 2 1 :=
    (fsPack_degree.comp
      (((ComputableInDegree.natSucc.comp hpc).mono (d' := 1) (e' := 1) (by omega) (by omega)).prod
        (hupd.prod hdm))).mono (d' := 2) (e' := 1) (by omega) (by omega)
  have hsome : ComputableInDegree
      (fun q : ((ℕ × ℕ) × List Bool) × FiniteState B.genericModel r =>
        some ((none : Option ℕ),
          { q.2.set dst (BitString.binaryValue q.1.2 % (q.2.regs src + 1)) with
            pc := q.2.pc + 1 }))
      encIn (FiniteRandCfg.encoding B r) 2 1 :=
    (ComputableInDegree.optionSome (enc₁ := encProd (encSilentOption encNat) encFS).comp
      ((ComputableInDegree.const (none : Option ℕ)).prod hfs')).mono
      (d' := 2) (e' := 1) (by omega) (by omega)
  exact ComputableInDegree.ite_le hcondFit hsome (ComputableInDegree.const none)
    (by omega) (by omega)

private theorem randStepAux_degree {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e) (heD : e ≤ D)
    (p : Program B r) (hdet : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D e)
    (sub : Program B r) (pos : ℕ) :
    ComputableInDegree
      (fun q : ((ℕ × ℕ) × List Bool) × FiniteState B.genericModel r =>
        randStepAux q.1.1.1 p q.2 q.1.2 sub pos)
      (encProd (encProd (encProd encUnary encUnary) encBits) (FiniteState.encoding B.encoding))
      (FiniteRandCfg.encoding B r) D e := by
  let encWP := encProd encUnary encUnary
  let encWPL := encProd encWP encBits
  let encFS := FiniteState.encoding (r := r) B.encoding
  let encIn := encProd encWPL encFS
  have hw : ComputableInDegree (fun q : ((ℕ × ℕ) × List Bool) × FiniteState B.genericModel r =>
      q.1.1.1) encIn encUnary 1 1 :=
    ((ComputableInDegree.fst encUnary encUnary).comp
      ((ComputableInDegree.fst encWP encBits).comp (ComputableInDegree.fst encWPL encFS))).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hfs : ComputableInDegree (fun q : ((ℕ × ℕ) × List Bool) × FiniteState B.genericModel r =>
      q.2) encIn encFS 1 1 := .snd encWPL encFS
  have hpc : ComputableInDegree (fun q : ((ℕ × ℕ) × List Bool) × FiniteState B.genericModel r =>
      q.2.pc) encIn encNat 1 1 :=
    ((ComputableInDegree.fst _ _).comp (fsFields_degree (B := B) (r := r).comp hfs)).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  induction sub generalizing pos with
  | nil =>
    exact (hdet.comp (hw.prod hfs)).mono (d' := D) (e' := e)
      (by simp only [Nat.max_self]; omega) (by simp only [Nat.max_self]; omega)
  | cons instr rest ih =>
    cases instr with
    | rand dst src =>
      have hcondEq : ComputableInDegree
          (fun q : ((ℕ × ℕ) × List Bool) × FiniteState B.genericModel r => decide (q.2.pc = pos))
          encIn encBool 1 1 :=
        (ComputableInDegree.natEq.comp (hpc.prod (ComputableInDegree.const pos))).mono
          (d' := 1) (e' := 1) (by omega) (by omega)
      have hthen := randStepBranch_degree (B := B) hD he dst src
      exact (ComputableInDegree.ite_le hcondEq hthen (ih (pos + 1))
        (by omega) (by omega)).of_enc_eq fun q => by simp [randStepAux]
    | op _ | jump _ | branch _ _ | halt _ => exact ih (pos + 1)

private theorem loopStepNextCfg_body_degree {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e) (heD : e ≤ D)
    (p : Program B r) (hdet : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D e) :
    ComputableInDegree
      (fun q : (LoopState B r × List Bool) × (Option ℕ × FiniteState B.genericModel r) =>
        q.2.1.elim (randStepAux q.1.1.2.1.1 p q.2.2 q.1.2 p 0) (fun v => some (some v, q.2.2)))
      (encProd (encProd (loopStateEnc B r) encBits)
        (encProd (encSilentOption encNat) (FiniteState.encoding B.encoding)))
      (FiniteRandCfg.encoding B r) D e := by
  let encL := loopStateEnc B r
  let encWP := encProd encUnary encUnary
  let encFS := FiniteState.encoding (r := r) B.encoding
  let encPair := encProd (encSilentOption encNat) encFS
  let encIn := encProd encL encBits
  let encInP := encProd encIn encPair
  have hr1 : ComputableInDegree (fun q : (LoopState B r × List Bool) ×
      (Option ℕ × FiniteState B.genericModel r) => q.1) encInP encIn 1 1 := .fst encIn encPair
  have hr2 : ComputableInDegree (fun q : (LoopState B r × List Bool) ×
      (Option ℕ × FiniteState B.genericModel r) => q.2) encInP encPair 1 1 := .snd encIn encPair
  have hopt : ComputableInDegree (fun q : (LoopState B r × List Bool) ×
      (Option ℕ × FiniteState B.genericModel r) => q.2.1)
      encInP (encSilentOption encNat) 1 1 :=
    ((ComputableInDegree.fst (encSilentOption encNat) encFS).comp hr2).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hrfs : ComputableInDegree (fun q : (LoopState B r × List Bool) ×
      (Option ℕ × FiniteState B.genericModel r) => q.2.2) encInP encFS 1 1 :=
    ((ComputableInDegree.snd (encSilentOption encNat) encFS).comp hr2).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hrwp : ComputableInDegree (fun q : (LoopState B r × List Bool) ×
      (Option ℕ × FiniteState B.genericModel r) => q.1.1.2.1) encInP encWP 1 1 :=
    ((ComputableInDegree.fst encWP (FiniteRandCfg.encoding B r)).comp
      ((ComputableInDegree.snd encNat _).comp
        ((ComputableInDegree.fst encL encBits).comp hr1))).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hrbits : ComputableInDegree (fun q : (LoopState B r × List Bool) ×
      (Option ℕ × FiniteState B.genericModel r) => q.1.2) encInP encBits 1 1 :=
    ((ComputableInDegree.snd encL encBits).comp hr1).mono (d' := 1) (e' := 1) (by omega)
      (by omega)
  have hnone : ComputableInDegree
      (fun q : (LoopState B r × List Bool) × (Option ℕ × FiniteState B.genericModel r) =>
        randStepAux q.1.1.2.1.1 p q.2.2 q.1.2 p 0)
      encInP (FiniteRandCfg.encoding B r) D e :=
    ((randStepAux_degree hD he heD p hdet p 0).comp ((hrwp.prod hrbits).prod hrfs)).mono
      (d' := D) (e' := e) (by simp only [Nat.max_self]; omega) (by simp only [Nat.max_self]; omega)
  have hsome : ComputableInDegree
      (fun q : ((LoopState B r × List Bool) × (Option ℕ × FiniteState B.genericModel r)) × ℕ =>
        some (some q.2, q.1.2.2))
      (encProd encInP encNat) (FiniteRandCfg.encoding B r) 1 1 :=
    (ComputableInDegree.optionSome (enc₁ := encProd (encSilentOption encNat) encFS).comp
      ((ComputableInDegree.optionSome (enc₁ := encNat).comp
        (ComputableInDegree.snd encInP encNat)).prod
        (hrfs.comp (ComputableInDegree.fst encInP encNat)))).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  exact (ComputableInDegree.optionElim_le
    (body := fun (q : (LoopState B r × List Bool) × (Option ℕ × FiniteState B.genericModel r))
        (v : ℕ) => some (some v, q.2.2))
    hopt hnone hsome (by omega) (by omega)).of_enc_eq fun q => by cases q.2.1 <;> rfl

private theorem loopStepNextCfg_degree {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e) (heD : e ≤ D)
    (p : Program B r) (hdet : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D e) :
    ComputableInDegree
      (fun q : LoopState B r × List Bool => stepNextCfg q.1.2.1.1 p q.1.2.2 q.2)
      (encProd (loopStateEnc B r) encBits) (FiniteRandCfg.encoding B r) D e := by
  let encL := loopStateEnc B r
  let encWP := encProd encUnary encUnary
  let encIn := encProd encL encBits
  have hcfg : ComputableInDegree (fun q : LoopState B r × List Bool => q.1.2.2)
      encIn (FiniteRandCfg.encoding B r) 1 1 :=
    ((ComputableInDegree.snd encWP (FiniteRandCfg.encoding B r)).comp
      ((ComputableInDegree.snd encNat _).comp (.fst encL encBits))).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  exact (ComputableInDegree.optionElim_le
    (body := fun (q : LoopState B r × List Bool) (p' : Option ℕ × FiniteState B.genericModel r) =>
      p'.1.elim (randStepAux q.1.2.1.1 p p'.2 q.2 p 0) (fun v => some (some v, p'.2)))
    hcfg (ComputableInDegree.const none) (loopStepNextCfg_body_degree hD he heD p hdet)
    (by simp only [one_mul, Nat.max_self]; omega)
    (by simp only [one_mul, Nat.max_self]; omega)).of_enc_eq fun q => by
    rcases q with ⟨⟨c, ⟨w, prec⟩, _ | ⟨_ | v, fs⟩⟩, bits⟩ <;> simp [stepNextCfg]

private noncomputable def nextLoopWord (w : ℕ) (p : Program B r) (q : LoopState B r × List Bool) :
    List Bool :=
  if decide (q.1.1 = 0) then []
  else loopStateEnc B r (q.1.1 - 1, (q.1.2.1, stepNextCfg w p q.1.2.2 q.2))

private theorem nextLoopWord_degree {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e) (heD : e ≤ D)
    (p : Program B r) (hdet : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D e) :
    ComputableInDegree (fun q : LoopState B r × List Bool => nextLoopWord q.1.2.1.1 p q)
      (encProd (loopStateEnc B r) encBits) encBits D e := by
  let encL := loopStateEnc B r
  let encWP := encProd encUnary encUnary
  let encIn := encProd encL encBits
  have hs : ComputableInDegree (fun q : LoopState B r × List Bool => q.1) encIn encL 1 1 :=
    .fst encL encBits
  have hc0 : ComputableInDegree (fun q : LoopState B r × List Bool => decide (q.1.1 = 0))
      encIn encBool 1 1 :=
    (ComputableInDegree.natIsZero.comp ((ComputableInDegree.fst _ _).comp hs)).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hc1 : ComputableInDegree (fun q : LoopState B r × List Bool => q.1.1 - 1)
      encIn encNat 1 1 :=
    (ComputableInDegree.natSub.comp
      (((ComputableInDegree.fst _ _).comp hs).prod (ComputableInDegree.const 1))).mono
      (d' := 1) (e' := 1) (by omega) (by omega)
  have hwp : ComputableInDegree (fun q : LoopState B r × List Bool => q.1.2.1)
      encIn encWP 1 1 :=
    ((ComputableInDegree.fst encWP (FiniteRandCfg.encoding B r)).comp
      ((ComputableInDegree.snd encNat _).comp hs)).mono (d' := 1) (e' := 1) (by omega) (by omega)
  have hnext := loopStepNextCfg_degree hD he heD p hdet
  have hpair : ComputableInDegree
      (fun q : LoopState B r × List Bool =>
        loopStateEnc B r (q.1.1 - 1, (q.1.2.1, stepNextCfg q.1.2.1.1 p q.1.2.2 q.2)))
      encIn encBits D e :=
    ((hc1.prod (hwp.prod hnext)).mono (d' := D) (e' := e) (by omega) (by omega)).of_enc_eq
      fun _ => rfl
  exact (ComputableInDegree.ite_le hc0 (ComputableInDegree.const []) hpair
    (by omega) (by omega)).of_enc_eq fun q => by simp [nextLoopWord]

private noncomputable def wordStep (p : Program B r) (word : List Bool) :
    ProbOracleComp (fun _ : Empty × List Bool => List Bool) (List Bool) :=
  letI := Classical.propDecidable
  if h : ∃ s : LoopState B r, word = loopStateEnc B r s then
    let s := Classical.choose h
    if s.1 = 0 then pure []
    else ProbOracleComp.sample
      ((fun bits => loopStateEnc B r (s.1 - 1, (s.2.1, stepNextCfg s.2.1.1 p s.2.2 bits))) <$>
        BitString.sampleList (stepBitLen s.2.1.1 s.2.1.2 p s.2.2))
  else pure []

private theorem wordStep_of_enc (p : Program B r) (s : LoopState B r) :
    wordStep p (loopStateEnc B r s) =
      if s.1 = 0 then pure []
      else ProbOracleComp.sample
        ((fun bits => loopStateEnc B r (s.1 - 1, (s.2.1, stepNextCfg s.2.1.1 p s.2.2 bits))) <$>
          BitString.sampleList (stepBitLen s.2.1.1 s.2.1.2 p s.2.2)) := by
  have hex : ∃ s' : LoopState B r, loopStateEnc B r s = loopStateEnc B r s' := ⟨s, rfl⟩
  have heq : Classical.choose hex = s :=
    (loopStateEnc B r).injective (Classical.choose_spec hex).symm
  simp only [wordStep, hex, dite_true, heq]

private theorem stepBitLen_le (w prec : ℕ) (p : Program B r) (cfg : FiniteRandCfg B r) :
    stepBitLen w prec p cfg ≤ w + prec := by
  rcases cfg with _ | ⟨_ | v, fs⟩
  · simp [stepBitLen]
  · rw [stepBitLen_eq]
    cases randAt p fs.pc with
    | none => simp
    | some ds =>
      rcases ds with ⟨dst, src⟩
      by_cases hfit : Fits w (fs.regs src)
      · have hsz : (fs.regs src).size ≤ w := Nat.size_le.mpr (fits_iff.mp hfit)
        simp [hfit]; omega
      · simp [hfit]
  · simp [stepBitLen]

private def loopInvariant (w prec T L E : ℕ) (n : ℕ) (word : List Bool) : Prop :=
  ∃ cfg : FiniteRandCfg B r,
    word = loopStateEnc B r (T - n, ((w, prec), cfg)) ∧ cfg.BoundedIn w L (E + n)

private theorem loopStep_sample_phase {kF kLen : ℕ} {SF SLen : Type}
    {tmF : Turing.MultiTapeTM kF Bool SF} {tmLen : Turing.MultiTapeTM kLen Bool SLen}
    {cF cLen D : ℕ} (hD : 3 ≤ D) {p : Program B r}
    (hF : ∀ x : List Bool, tmF.ComputesTidilyInTimeAndSpace x (delimit x)
      (cF * (x.length + 1)) (cF * (x.length + 1)))
    (hLen : ∀ s : LoopState B r, tmLen.ComputesTidilyInTimeAndSpace (loopStateEnc B r s)
      (encUnary (if decide (s.1 = 0) then 0 else stepBitLen s.2.1.1 s.2.1.2 p s.2.2))
      (cLen * ((loopStateEnc B r s).length + 1) ^ 2)
      (cLen * ((loopStateEnc B r s).length + 1) ^ 2))
    {w prec L : ℕ} (s : LoopState B r) (hsL : (loopStateEnc B r s).length ≤ L)
    (hsWP : s.2.1 = (w, prec)) :
    let b := if decide (s.1 = 0) then 0 else stepBitLen s.2.1.1 s.2.1.2 p s.2.2
    (appendPTM (ofDeterministic tmF)
      (tidySampleList.tidyComp (ofDeterministic tmLen) true)).ComputesTidily
      (loopStateEnc B r s) ((cF + 5 * cLen + 15) * (L + w + prec + 1) ^ D)
      (ProbOracleComp.sample ((fun bits => delimit (loopStateEnc B r s) ++ bits) <$>
        BitString.sampleList b)) := by
  intro b
  let X := L + w + prec + 1
  have hXpos : 1 ≤ X := by omega
  have hXp2 : (L + 1) ^ 2 ≤ X ^ D :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right hXpos (by omega))
  have hXp1 : L + 1 ≤ X ^ D := (Nat.le_self_pow (by decide) _).trans hXp2
  have hmF : (ofDeterministic tmF).ComputesTidily (loopStateEnc B r s) (cF * X ^ D)
      (pure (delimit (loopStateEnc B r s))) :=
    (ComputesTidily.of_deterministic (Operation := Empty) (hF (loopStateEnc B r s))).mono
      (Nat.mul_le_mul_left _ (by exact hXp1.trans' (by omega)))
  have hbLe : b ≤ w + prec := by
    by_cases hc : s.1 = 0
    · simp [b, hc]
    · simpa [b, hc, hsWP] using stepBitLen_le w prec p s.2.2
  have hmLen : (ofDeterministic tmLen).ComputesTidily (loopStateEnc B r s)
      (cLen * X ^ D) (pure (encUnary b)) :=
    (ComputesTidily.of_deterministic (Operation := Empty) (hLen s)).mono
      (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) 2).trans hXp2))
  have hmSample : ((tidySampleList.tidyComp (ofDeterministic tmLen) true)).ComputesTidily
      (loopStateEnc B r s) ((5 * cLen + 14) * X ^ D)
      (pure (encUnary b) >>= fun _ => ProbOracleComp.sample (BitString.sampleList b)) :=
    (hmLen.comp true (fun _ _ _ _ _ hw => by
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hw
      obtain ⟨rfl, _⟩ := hw
      have hts : tidySampleList.ComputesTidily (encUnary b) (2 * (w + prec) + 3)
          (ProbOracleComp.sample (BitString.sampleList b)) := by
        simpa only [encUnary_apply, List.length_replicate] using
          (tidySampleList_computesTidily (List.replicate b true)).mono
            (by simp only [List.length_replicate]; omega)
      exact hts)).mono (by
      have : 2 * (w + prec) + 12 ≤ 14 * X ^ D := by
        have : w + prec + 1 ≤ X := by omega
        nlinarith [Nat.le_self_pow (by omega : D ≠ 0) X]
      nlinarith [Nat.one_le_pow D X hXpos])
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
  change cF * X ^ D + (5 * cLen + 14) * X ^ D ≤ (cF + 5 * cLen + 15) * X ^ D
  nlinarith [Nat.one_le_pow D X hXpos]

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
        (nextLoopWord q.1.2.1.1 p q)
        (cNext * ((encProd (loopStateEnc B r) encBits q).length + 1) ^ D)
        (cNext * ((encProd (loopStateEnc B r) encBits q).length + 1) ^ D))
    (s : LoopState B r) (hsL : (loopStateEnc B r s).length ≤ L) (hbLe : b ≤ w + prec)
    {OracleState : Type} {st st' : OracleState} {word : List Bool}
    {oracle : Empty × List Bool → StateT OracleState PMF (List Bool)}
    (ha : (word, st') ∈ ((ProbOracleComp.sample ((fun bits => delimit (loopStateEnc B r s) ++ bits)
      <$> BitString.sampleList b)).runWith oracle st).support) :
    (ofDeterministic (Oracle := Empty) tmNext).ComputesTidily (encBits word)
      (cNext * 2 ^ D * (L + w + prec + 1) ^ D)
      (pure (nextLoopWord s.2.1.1 p (s, word.drop (delimit (loopStateEnc B r s)).length))) := by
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
      (encUnary (if decide (s.1 = 0) then 0 else stepBitLen s.2.1.1 s.2.1.2 p s.2.2))
      (cLen * ((loopStateEnc B r s).length + 1) ^ 2)
      (cLen * ((loopStateEnc B r s).length + 1) ^ 2))
    (hNext : ∀ q : LoopState B r × List Bool,
      tmNext.ComputesTidilyInTimeAndSpace (encProd (loopStateEnc B r) encBits q)
        (nextLoopWord q.1.2.1.1 p q)
        (cNext * ((encProd (loopStateEnc B r) encBits q).length + 1) ^ D)
        (cNext * ((encProd (loopStateEnc B r) encBits q).length + 1) ^ D))
    {w prec L : ℕ} (s : LoopState B r) (hsL : (loopStateEnc B r s).length ≤ L)
    (hsWP : s.2.1 = (w, prec)) :
    let stepM := (ofDeterministic tmNext).tidyComp
      (appendPTM (ofDeterministic tmF) (tidySampleList.tidyComp (ofDeterministic tmLen) true)) true
    stepM.ComputesTidily (loopStateEnc B r s)
      ((cF + 5 * cLen + 15 + cNext * 2 ^ D + 17) * (L + w + prec + 1) ^ D)
      (wordStep p (loopStateEnc B r s)) := by
  intro stepM
  let X := L + w + prec + 1
  have hXpos : 1 ≤ X := by omega
  let b := if decide (s.1 = 0) then 0 else stepBitLen s.2.1.1 s.2.1.2 p s.2.2
  have hbLe : b ≤ w + prec := by
    by_cases hc : s.1 = 0
    · simp [b, hc]
    · simpa [b, hc, hsWP] using stepBitLen_le w prec p s.2.2
  have hmApp : ((ofDeterministic tmF).appendPTM
      (tidySampleList.tidyComp (ofDeterministic tmLen) true)).ComputesTidily
      (loopStateEnc B r s) ((cF + 5 * cLen + 15) * (L + w + prec + 1) ^ D)
      (encBits <$> ProbOracleComp.sample ((fun bits => delimit (loopStateEnc B r s) ++ bits) <$>
        BitString.sampleList b)) := by
    have henc : (⇑encBits : List Bool → List Bool) = id := funext encBits_apply
    rw [henc, id_map]
    exact loopStep_sample_phase hD hF hLen s hsL hsWP
  have hcomp := hmApp.comp_encoded_of_le (tm₂ := ofDeterministic tmNext) (encode := encBits)
    (t₂ := cNext * 2 ^ D * X ^ D) (l := 2 * L + w + prec + 1)
    (prog₂ := fun word =>
      pure (nextLoopWord s.2.1.1 p (s, word.drop (delimit (loopStateEnc B r s)).length))) true
    (fun _ _ _ _ _ ha => loopStep_round_mem_le s hsL hbLe ha)
    (fun _ _ _ _ _ ha => loopStep_round_next_tidy hNext s hsL hbLe ha)
  have hmNext : stepM.ComputesTidily (loopStateEnc B r s)
      ((cF + 5 * cLen + 15 + cNext * 2 ^ D + 17) * X ^ D)
      ((ProbOracleComp.sample (BitString.sampleList b)) >>= fun bits =>
        pure (nextLoopWord s.2.1.1 p (s, bits))) := by
    have hstep : stepM.ComputesTidily (loopStateEnc B r s)
        (((cF + 5 * cLen + 15) * X ^ D + cNext * 2 ^ D * X ^ D) +
          4 * (2 * L + w + prec + 1) + 9)
        ((ProbOracleComp.sample (BitString.sampleList b)) >>= fun bits =>
          pure (nextLoopWord s.2.1.1 p (s, bits))) := by
      dsimp only [X] at hcomp ⊢
      simpa only [map_eq_pure_bind, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
        bind_assoc, pure_bind, Function.comp_apply, List.drop_left] using hcomp
    refine hstep.mono ?_
    have h2 : 4 * (2 * L + w + prec + 1) + 9 ≤ 17 * X ^ D := by
      have : L + w + prec + 1 = X := rfl
      have hD0 : D ≠ 0 := by omega
      nlinarith [Nat.le_self_pow hD0 X]
    nlinarith [hXpos]
  rw [wordStep_of_enc]
  by_cases hc : s.1 = 0
  · simpa [b, hc, nextLoopWord, BitString.sampleList] using hmNext
  · have hdec : decide (s.1 = 0) = false := decide_eq_false hc
    rw [(ite_eq_right_iff).mpr (fun h => absurd h hc), ProbOracleComp.sample_map,
      map_eq_pure_bind]
    simpa only [b, hdec, Bool.false_eq_true, ↓reduceIte, hsWP, nextLoopWord] using hmNext

private theorem iterate_wordStep_eq (w prec : ℕ) (p : Program B r) :
    ∀ (T : ℕ) (cfg : FiniteRandCfg B r),
      OracleComp.iterate T (wordStep p) (loopStateEnc B r (T, ((w, prec), cfg))) =
        ProbOracleComp.sample ((fun cfg' => loopStateEnc B r (0, ((w, prec), cfg'))) <$>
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
    simp only [loopStateEnc, length_encProd, List.length_nil] at hlen
    omega

private theorem runRandSim_iterate_aux {kF kLen kNext : ℕ} {SF SLen SNext : Type}
    {tmF : Turing.MultiTapeTM kF Bool SF} {tmLen : Turing.MultiTapeTM kLen Bool SLen}
    {tmNext : Turing.MultiTapeTM kNext Bool SNext} {cF cL cN D : ℕ} (hD : 3 ≤ D) (p : Program B r)
    (hF : ∀ x : List Bool, tmF.ComputesTidilyInTimeAndSpace x (delimit x)
      (cF * (x.length + 1)) (cF * (x.length + 1)))
    (hLen : ∀ s : LoopState B r, tmLen.ComputesTidilyInTimeAndSpace (loopStateEnc B r s)
      (encUnary (if decide (s.1 = 0) then 0 else stepBitLen s.2.1.1 s.2.1.2 p s.2.2))
      (cL * ((loopStateEnc B r s).length + 1) ^ 2)
      (cL * ((loopStateEnc B r s).length + 1) ^ 2))
    (hNext : ∀ q : LoopState B r × List Bool,
      tmNext.ComputesTidilyInTimeAndSpace (encProd (loopStateEnc B r) encBits q)
        (nextLoopWord q.1.2.1.1 p q)
        (cN * ((encProd (loopStateEnc B r) encBits q).length + 1) ^ D)
        (cN * ((encProd (loopStateEnc B r) encBits q).length + 1) ^ D))
    {w prec T E : ℕ} {cfg₀ : FiniteRandCfg B r}
    (hcfg₀ : cfg₀.BoundedIn w (labelBound p.toGeneric) E) :
    let stepM := (ofDeterministic tmNext).tidyComp
      (appendPTM (ofDeterministic tmF) (tidySampleList.tidyComp (ofDeterministic tmLen) true)) true
    (stepM.iterateWhile true).ComputesTidily (loopStateEnc B r (T, ((w, prec), cfg₀)))
      (((cF + 5 * cL + 15 + cN * 2 ^ D + 17) + 40) * (T + 1) *
        (loopBound r (labelBound p.toGeneric) w prec E T + w + prec + 1) ^ D)
      (ProbOracleComp.sample ((fun cfg => loopStateEnc B r (0, ((w, prec), cfg))) <$>
        runRandSim w prec p T cfg₀)) := by
  intro stepM
  let L := loopBound r (labelBound p.toGeneric) w prec E T
  let X := L + w + prec + 1
  let tRound := (cF + 5 * cL + 15 + cN * 2 ^ D + 17) * X ^ D
  have hL : ∀ n ≤ T, ∀ word, loopInvariant (B := B) (r := r) w prec T
      (labelBound p.toGeneric) E n word → word.length ≤ L := by
    intro n hn word hinv
    rcases hinv with ⟨cfg, rfl, hcfg⟩
    exact length_loopStateEnc_le_add (Nat.sub_le T n) hn hcfg
  have hit := ComputesTidily.iterateWhile (tm := stepM) true
    (r := T) (t := tRound) (L := L)
    (w₀ := loopStateEnc B r (T, ((w, prec), cfg₀))) (step := wordStep p)
    (loopInvariant w prec T (labelBound p.toGeneric) E)
    ⟨cfg₀, rfl, by simpa using hcfg₀⟩
    (fun n hn _ hinv => by
      rcases hinv with ⟨cfg, rfl, hcfg⟩
      exact loopStep_round hD hF hLen hNext (T - n, ((w, prec), cfg))
        (hL n hn.le _ ⟨cfg, rfl, hcfg⟩) rfl)
    (fun _ hn _ hinv _ _ _ _ _ hw' => loopInvariant_step p hn hinv hw')
    (fun _ hinv => by
      rcases hinv with ⟨cfg, rfl, hcfg⟩
      have h0 : wordStep p (loopStateEnc B r (T - T, ((w, prec), cfg))) = pure [] := by
        rw [Nat.sub_self, wordStep_of_enc]; simp
      rw [← h0]
      exact loopStep_round hD hF hLen hNext (T - T, ((w, prec), cfg))
        (hL T le_rfl _ ⟨cfg, rfl, hcfg⟩) rfl)
    hL
  have hit' : (stepM.iterateWhile true).ComputesTidily
      (loopStateEnc B r (T, ((w, prec), cfg₀))) ((T + 1) * (tRound + 10 * L + 23) + 8 * L + 17)
      (ProbOracleComp.sample ((fun cfg => loopStateEnc B r (0, ((w, prec), cfg))) <$>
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
    _ = ((cF + 5 * cL + 15 + cN * 2 ^ D + 17) + 40) * (T + 1) * X ^ D := by
      dsimp only [tRound]; ring

/-- Uniformly clocked `T`-step fair-coin TM simulator realizing `runRandSim` inside `LoopState`. -/
private theorem runRandSim_computesTidily {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e) (heD : e ≤ D)
    (p : Program B r) (hdet : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D e) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapePTM k Bool State Empty)
      (C : ℕ), ∀ (w prec T E : ℕ) (cfg₀ : FiniteRandCfg B r),
        cfg₀.BoundedIn w (labelBound p.toGeneric) E →
        tm.ComputesTidily (loopStateEnc B r (T, ((w, prec), cfg₀)))
          (C * (T + 1) * (loopBound r (labelBound p.toGeneric) w prec E T + w + prec + 1) ^ D)
          (ProbOracleComp.sample ((fun cfg => loopStateEnc B r (0, ((w, prec), cfg))) <$>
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
    (cF + 5 * (cLen + csLen) + 15 + (cNext + csNext) * 2 ^ D + 17) + 40,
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
bounded loop states `(T, ((w, prec), cfg₀))`. -/
theorem runRandSim_computesInTimeOn {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e) (heD : e ≤ D)
    (p : Program B r) (hdet : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D e) :
    ∃ C : ℕ, ComputesInTimeOn
      ((Function.Embedding.subtype fun
          | (_, ((w, _), cfg₀)) => cfg₀.BoundedIn w (labelBound p.toGeneric) cfg₀.entryCount).trans
        (loopStateEnc B r))
      (loopStateEnc B r)
      (fun
        | ⟨(T, ((w, prec), cfg₀)), _⟩ => C * (T + 1) *
            (loopBound r (labelBound p.toGeneric) w prec cfg₀.entryCount T + w + prec + 1) ^ D)
      (fun
        | ⟨(T, ((w, prec), cfg₀)), _⟩ => (fun cfg => (0, ((w, prec), cfg))) <$>
            runRandSim w prec p T cfg₀) := by
  obtain ⟨k, State, _, tm, C, htm⟩ := runRandSim_computesTidily hD he heD p hdet
  refine ⟨C, computesInTimeOn_of_computesTidily tm fun ⟨⟨T, ⟨w, prec⟩, cfg₀⟩, hcfg₀⟩ => ?_⟩
  simpa only [Function.Embedding.trans_apply, Function.Embedding.coe_subtype,
    Functor.map_map, Function.comp_def] using
    htm w prec T cfg₀.entryCount cfg₀ hcfg₀

end LoopStep

end Cslib.WordRAM
