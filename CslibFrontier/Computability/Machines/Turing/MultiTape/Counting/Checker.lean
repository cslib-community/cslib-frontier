/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.ChoiceTable
import CslibFrontier.Tactic.OptionMatch

/-!
# Finite replay of binary counting certificates

The checker uses the existing finite configuration representation and ordinary native actions.
Its validity flag is an option: invalid indices and nonzero terminal padding fail, including
for the rejecting classifier. The empty communication interface introduces no oracle resource.
The machine, its finite control, number of tapes and block width are fixed; polynomial time is
in the encoded input/certificate pair, not uniformly in a supplied machine description.

## Main definitions

* `Turing.MultiTapeCTM.Checker.indexStep`: a finite-storage occurrence or canonical padding step.
* `Turing.MultiTapeCTM.Checker.encRuntime`: the encoding of the remaining certificate bits and
  the replay state.
* `Turing.MultiTapeCTM.Checker.output`: finite replay followed by a genuine halting check.
* `Turing.MultiTapeCTM.Checker.checkBinary`: the binary verifier for either terminal verdict.

## Main results

* `Turing.MultiTapeCTM.Checker.output_eq_decodeCertificate`: exact native replay correspondence.
* `Turing.MultiTapeCTM.Checker.checkBinary_eq_certificateAccepts`:
  exact binary/index correspondence.
* `Turing.MultiTapeCTM.Checker.computableInPolyTime_checkBinary`: the actual checker is
  polynomial-time, using finite dispatch and a linear encoded-storage loop invariant.

## References

The finite configuration, encoding and tidy calculus retain the source credits in their modules.
Counting semantics and canonical padding are developed in `MultiTape.Counting.Certificate`.
-/

@[expose] public section

namespace Turing.MultiTapeCTM.Checker

open MultiTapeMachine MultiTapeTM Cslib

variable {k : ℕ} {State : Type}

/-- Existing finite native storage with no communication channels. -/
abbrev Storage (k : ℕ) (State : Type) := FiniteConfig k Bool State Empty

/-- Read the ordered transition occurrences from a fixed finite local view. -/
def localActions (machine : MultiTapeCTM k Bool State)
    (view : State × Option Bool × (Fin k → Option Bool)) : List (Turing.Action k Bool State) :=
  let (state, symbol, work) := view
  machine.localActions state symbol work

/-- One occurrence, or a forced zero after halting; failure is distinct from rejection. -/
def indexStep (machine : MultiTapeCTM k Bool State) (finite : Storage k State) (index : ℕ) :
    Option (Storage k State) :=
  match finite.tapes.state with
  | none => if index = 0 then some finite else none
  | some state =>
    ((localActions machine
      (state, finite.tapes.inputSymbol, finite.tapes.workTapeSymbols))[index]?).map
      (fun action => finite.step action Empty.elim Empty.elim)

/-- A completed replay returns output only when it genuinely halted. -/
def finish (finite : Storage k State) : Option (List Bool) :=
  if finite.tapes.state.isNone then some finite.tapes.output else none

/-- Replay all canonical occurrence indices using finite storage. -/
def output (machine : MultiTapeCTM k Bool State) : Storage k State → List ℕ → Option (List Bool)
  | finite, [] => finish finite
  | finite, index :: rest => do
      let next ← indexStep machine finite index
      output machine next rest

/-- Finite local views give the same ordered occurrences as a represented native configuration. -/
theorem localActions_eq_actions (machine : MultiTapeCTM k Bool State)
    {finite : Storage k State} {cfg : Cfg k Bool State finite.tapes.input}
    (h : finite.tapes.Represents cfg) {state : State} (hs : finite.tapes.state = some state) :
    localActions machine (state, finite.tapes.inputSymbol, finite.tapes.workTapeSymbols) =
      machine.actions cfg := by
  simp only [MultiTapeCTM.actions, MultiTapeCTM.localActions, ← h.state, hs, ← h.inputSymbol,
    ← h.workTapeSymbols, localActions]

/-- Finite-storage replay computes exactly the previously proved certificate decoder's output. -/
theorem output_eq_decodeCertificate (machine : MultiTapeCTM k Bool State)
    {finite : Storage k State} {cfg : Cfg k Bool State finite.tapes.input}
    (h : finite.tapes.Represents cfg) (indices : List ℕ) :
    output machine finite indices =
      (machine.decodeCertificate cfg indices).map (fun r => r.2.output) := by
  induction indices generalizing finite with
  | nil =>
    cases hs : finite.tapes.state <;>
      simp [output, finish, decodeCertificate, ← h.state, hs, h.output]
  | cons index rest ih =>
    cases hs : finite.tapes.state with
    | none =>
      have hhalt : cfg.Halted := h.state.symm.trans hs
      by_cases hz : index = 0
      · subst index
        simp [output, bind, indexStep, hs, ih h, machine.decodeCertificate_of_halted hhalt,
          List.replicate_succ]
      · simp [output, bind, indexStep, hs, hz, machine.decodeCertificate_of_halted hhalt,
          List.replicate_succ]
    | some state =>
      have ha := localActions_eq_actions machine h hs
      simp only [output, indexStep, ha, decodeCertificate, ← h.state, hs, step?]
      cases hi : (machine.actions cfg)[index]? with
      | none => rfl
      | some action =>
        simp only [bind, Option.map_some, Option.bind_some, Option.map_map, Function.comp_def]
        exact ih (finite := finite.step action Empty.elim Empty.elim) (h.step action)

/-- The actual finite-storage transition checker is certified, including arbitrary invalid
indices. Its fixed finite dispatch table is charged by the existing finite-domain compiler. -/
@[fun_prop]
theorem computableInPolyTime_indexStep [Finite State]
    (machine : MultiTapeCTM k Bool State) :
    ComputableInPolyTime (fun p : Storage k State × ℕ => indexStep machine p.1 p.2)
      (encProd encFiniteConfig encUnary) (encSilentOption encFiniteConfig) := by
  classical
  let encIn := encProd (encFiniteConfig (k := k) (State := State) (Oracle := Empty)) encUnary
  have hcfg : ComputableInPolyTime (fun p : Storage k State × ℕ => p.1)
      encIn encFiniteConfig := .fst _ _
  have hindex : ComputableInPolyTime (fun p : Storage k State × ℕ => p.2)
      encIn encUnary := .snd _ _
  have hstate := ComputableInPolyTime.finiteCfg_state.comp
    (ComputableInPolyTime.finiteConfig_tapes.comp hcfg)
  unfold indexStep
  refine ComputableInPolyTime.finite_cases
    (branch := fun state p => match state with
      | none => if p.2 = 0 then some p.1 else none
      | some state =>
        ((localActions machine
          (state, p.1.tapes.inputSymbol, p.1.tapes.workTapeSymbols))[p.2]?).map
          (fun action => p.1.step action Empty.elim Empty.elim)) hstate (fun state => ?_)
  cases state with
  | none =>
    exact (hindex.decide_eq' (.const 0)).ite_decide
      ((ComputableInPolyTime.optionSome _).comp hcfg) (.const none)
  | some state =>
    have hview : ComputableInPolyTime (fun p : Storage k State × ℕ =>
        (state, p.1.tapes.inputSymbol, p.1.tapes.workTapeSymbols)) encIn
        (encProd (encFinite State)
          (encProd (encFinEnum (Option Bool)) (encFinEnum (Fin k → Option Bool)))) := by fun_prop
    have hactions : ComputableInPolyTime (fun p : Storage k State × ℕ =>
        localActions machine (state, p.1.tapes.inputSymbol, p.1.tapes.workTapeSymbols))
        encIn (encList (encFinite (Turing.Action k Bool State))) :=
      (ComputableInPolyTime.of_finite (localActions machine)).comp hview
    refine (hactions.getElem? (encA := encFinite (Turing.Action k Bool State)) hindex).finite_cases
      (branch := fun selected p => selected.map
        (fun action => p.1.step action Empty.elim Empty.elim)) (fun selected => ?_)
    cases selected with
    | none => exact .const none
    | some action =>
      exact (ComputableInPolyTime.optionSome _).comp
        ((ComputableInPolyTime.finiteConfig_step action Empty.elim Empty.elim).comp hcfg)

/-- A replay step retains the existing linear storage bound, including forced terminal padding. -/
theorem indexStep_spaceBound (machine : MultiTapeCTM k Bool State)
    {finite next : Storage k State} {inputSize steps index : ℕ}
    (h : FiniteConfig.SpaceBound inputSize steps 0 finite)
    (hnext : indexStep machine finite index = some next) :
    FiniteConfig.SpaceBound inputSize (steps + 1) 0 next := by
  unfold indexStep at hnext
  cases hs : finite.tapes.state with
  | none =>
    simp only [hs, Option.ite_none_right_eq_some, Option.some.injEq] at hnext
    exact hnext.2 ▸ h.mono le_rfl (Nat.le_succ _) le_rfl
  | some state =>
    simp only [hs, Option.map_eq_some_iff] at hnext
    obtain ⟨action, _, rfl⟩ := hnext
    exact h.step action Empty.elim Empty.elim

/-- The checker stores unconsumed bits and either a live finite replay or a permanent failure. -/
structure Runtime (k : ℕ) (State : Type) where
  /-- Unconsumed binary certificate bits. -/
  remaining : List Bool
  /-- Live finite replay storage, or `none` after a permanent failure. -/
  storage : Option (Storage k State)

section
variable [Finite State]
noncomputable section

/-- The checker runtime encoded as its framed unconsumed certificate bits (`remaining` via
`encBits`) followed by the replay option (`storage` via `encSilentOption encFiniteConfig`): the
empty word for a permanent failure, `true` then `encFiniteConfig` for live storage. -/
enc_structure encRuntime : Runtime k State where
  remaining : encBits,
  storage : ((encSilentOption encFiniteConfig) : Option (Storage k State) ↪ List Bool)

end
end

/-- Consume one fixed-width block and replay its occurrence index. The saturation cap is fixed;
for a full block it equals ordinary binary decoding. -/
def binaryStep (machine : MultiTapeCTM k Bool State) (width : ℕ)
    (runtime : Runtime k State) : Runtime k State :=
  ⟨runtime.remaining.drop width, do
    let finite ← runtime.storage
    indexStep machine finite
      (BitString.boundedBinaryValue (2 ^ width) (runtime.remaining.take width))⟩

/-- Execute one binary certificate block using the certified parser and finite replay step. -/
@[fun_prop]
theorem computableInPolyTime_binaryStep [Finite State]
    (machine : MultiTapeCTM k Bool State) (width : ℕ) :
    ComputableInPolyTime (binaryStep machine width)
      encRuntime encRuntime := by
  unfold binaryStep
  option_match_to_elim
  fun_prop

/-- Initialize the actual checker on an input word and a binary certificate. -/
def initial (machine : MultiTapeCTM k Bool State) (p : List Bool × List Bool) : Runtime k State :=
  ⟨p.2, some (FiniteConfig.init machine.initial p.1)⟩

/-- The fixed-width replay loop. A short final block remains unconsumed and is rejected later. -/
def runBinary (machine : MultiTapeCTM k Bool State) (width : ℕ)
    (p : List Bool × List Bool) : Runtime k State :=
  (binaryStep machine width)^[p.2.length / width] (initial machine p)

/-- The actual replay loop is polynomial-time. Its invariant charges the input, every work tape,
output and remaining certificate; there is no assumed simulation or counting certificate. -/
@[fun_prop]
theorem computableInPolyTime_runBinary [Finite State]
    (machine : MultiTapeCTM k Bool State) (width : ℕ) :
    ComputableInPolyTime (runBinary machine width) (encProd encBits encBits) encRuntime := by
  obtain ⟨c, hstorage⟩ := length_encFiniteConfig_le (k := k) (State := State) (Oracle := Empty)
  have hcount : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.length / width)
      (encProd encBits encBits) encUnary := by fun_prop
  have hinit : ComputableInPolyTime (initial machine) (encProd encBits encBits)
      encRuntime := by unfold initial; fun_prop
  apply (ComputableInPolyTime.iterate_spec hcount hinit
    (computableInPolyTime_binaryStep machine width)
    (fun p i r => r.remaining.length ≤ p.2.length ∧
      ∀ finite, r.storage = some finite → FiniteConfig.SpaceBound p.1.length i 0 finite)
    (fun p => ⟨le_rfl, fun finite hf => by
      obtain rfl := Option.some.inj hf
      exact FiniteConfig.spaceBound_init machine.initial p.1 0⟩) ?_
    (size := fun p => (2 * c + 2) * ((encProd encBits encBits p).length + 1))
    ((PolyBounded.const _).mul (PolyBounded.self.add (PolyBounded.const 1))) ?_).left
  · intro p i r _ ⟨hlen, hbound⟩
    refine ⟨?_, fun next hnext => ?_⟩
    · simpa only [binaryStep, List.length_drop] using
        (Nat.sub_le r.remaining.length width).trans hlen
    · obtain ⟨finite, hfinite, hstep⟩ := Option.bind_eq_some_iff.mp hnext
      exact indexStep_spaceBound machine (hbound finite hfinite) hstep
  · intro p i r hi ⟨hlen, hbound⟩
    have hi' := hi.trans (Nat.div_le_self _ _)
    have hinput := length_le_encProd_left encBits encBits p
    have hword := length_le_encProd_right encBits encBits p
    simp only [encBits_apply] at hinput hword
    cases hs : r.storage with
    | none =>
      simp only [encRuntime_apply, length_encProd, encBits_apply, hs, encSilentOption_none,
        List.length_nil]
      nlinarith
    | some finite =>
      have hfinite := hstorage p.1.length i 0 finite (hbound finite hs)
      simp only [encRuntime_apply, length_encProd, encBits_apply, hs, encSilentOption_some,
        List.length_cons]
      nlinarith

/-- Read the final output only after an actual simulated halt. -/
@[fun_prop]
theorem computableInPolyTime_finish [Finite State] :
    ComputableInPolyTime (finish (k := k) (State := State))
      encFiniteConfig (encSilentOption encBits) := by
  have hstate := ComputableInPolyTime.finiteCfg_state.comp
    (ComputableInPolyTime.finiteConfig_tapes (k := k) (State := State) (Oracle := Empty))
  have hhalt := (ComputableInPolyTime.of_finite
    (encOut := encBool) (Option.isNone (α := State))).comp hstate
  have hout := ComputableInPolyTime.finiteCfg_output.comp
    (ComputableInPolyTime.finiteConfig_tapes (k := k) (State := State) (Oracle := Empty))
  exact hhalt.ite' ((ComputableInPolyTime.optionSome encBits).comp hout) (.const none)

/-- A leftover partial block or an invalid/nonhalting replay has no output certificate. -/
def finishRuntime (runtime : Runtime k State) : Option (List Bool) :=
  if runtime.remaining = [] then do
    let finite ← runtime.storage
    finish finite
  else none

/-- On full-width certificates the actual loop is exactly the canonical index replay. Failure
remains absorbing, so the equality also covers invalid occurrence indices and padding. -/
theorem finishRuntime_iterate_binaryStep (machine : MultiTapeCTM k Bool State)
    {count width : ℕ} {word : List Bool} (h : word.length = count * width)
    (current : Option (Storage k State)) :
    finishRuntime ((binaryStep machine width)^[count] ⟨word, current⟩) =
      current.bind (fun finite => output machine finite (binaryIndices count width word)) := by
  induction count generalizing word current with
  | zero =>
    have : word = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst word
    simp [finishRuntime, binaryIndices, BitString.listRows, output]
  | succ count ih =>
    have htake : (word.take width).length = width := by grind
    have hdrop : (word.drop width).length = count * width := by
      simp only [List.length_drop, h, Nat.succ_mul, Nat.add_sub_cancel]
    have hrows := BitString.listRows_succ_append count width htake (word.drop width)
    rw [List.take_append_drop] at hrows
    have hvalue : BitString.boundedBinaryValue (2 ^ width) (word.take width) =
        BitString.binaryValue (word.take width) := by
      rw [BitString.boundedBinaryValue_eq, Nat.min_eq_right]
      simpa only [htake] using (BitString.binaryValue_lt_two_pow (word.take width)).le
    rw [Function.iterate_succ_apply, binaryStep, ih hdrop]
    simp only [binaryIndices, hrows, List.map_cons, hvalue, output, bind, Option.bind_assoc]

/-- The compiled loop returns exactly the output of the canonical native decoder. The positive
block width converts the supplied binary length into the declared number of machine steps. -/
theorem finishRuntime_runBinary (machine : MultiTapeCTM k Bool State)
    {width count : ℕ} (hwidth : 0 < width) (input : List Bool) {word : List Bool}
    (hlen : word.length = count * width) :
    finishRuntime (runBinary machine width (input, word)) =
      (machine.decodeCertificate (Cfg.init machine.initial input)
        (binaryIndices count width word)).map (fun r => r.2.output) := by
  rw [runBinary, show word.length / width = count by rw [hlen, Nat.mul_div_cancel _ hwidth],
    initial, finishRuntime_iterate_binaryStep machine hlen, Option.bind_some]
  exact output_eq_decodeCertificate machine (FiniteCfg.represents_init _ _) _

@[fun_prop]
theorem computableInPolyTime_finishRuntime [Finite State] :
    ComputableInPolyTime (finishRuntime (k := k) (State := State))
      encRuntime (encSilentOption encBits) := by
  unfold finishRuntime
  option_match_to_elim
  fun_prop

/-- The actual binary checker retains validity independently of its requested terminal verdict. -/
def checkBinary (machine : MultiTapeCTM k Bool State) (width : ℕ) (verdict : Bool)
    (p : List Bool × List Bool) : Bool :=
  (finishRuntime (runBinary machine width p)).any (fun out => (out == [true]) == verdict)

/-- Each terminal verdict uses the same exact validity condition as the canonical decoder. -/
theorem checkBinary_eq_certificateAccepts (machine : MultiTapeCTM k Bool State)
    {width count : ℕ} (hwidth : 0 < width) (verdict : Bool) (input : List Bool)
    {word : List Bool} (hlen : word.length = count * width) :
    checkBinary machine width verdict (input, word) =
      machine.certificateAccepts (fun out => (out == [true]) == verdict)
        (Cfg.init machine.initial input) (binaryIndices count width word) := by
  rw [checkBinary, finishRuntime_runBinary machine hwidth input hlen, certificateAccepts,
    Option.any_map]

/-- Both the accepting and rejecting binary verifiers are polynomial-time on every input pair. -/
@[fun_prop]
theorem computableInPolyTime_checkBinary [Finite State]
    (machine : MultiTapeCTM k Bool State) (width : ℕ) (verdict : Bool) :
    ComputableInPolyTime (checkBinary machine width verdict) (encProd encBits encBits) encBool := by
  unfold checkBinary
  option_match_to_elim
  fun_prop

end Turing.MultiTapeCTM.Checker
