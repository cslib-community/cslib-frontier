/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Cone

/-!
# Fault injection into synchronous netlists

Fault-hardened hardware, such as a cryptographic core with redundant registers, is meant to raise
an alert whenever an injected fault (a laser pulse, a clock or voltage glitch) would change what
it outputs. This module states that property for the synchronous netlists of
`Cslib.Digital.Netlist` over a multi-cycle run, and checks it by evaluation for single faults.

**Faults.** A fault (`Cslib.Digital.Fault`) has a location, the number of a signal, a clock cycle
and an effect (`Cslib.Digital.FaultEffect`): a transient bit flip, or the signal stuck at `0` or
at `1`, for that cycle only. At a flip-flop output (signal `inputs + i`) a flip is an upset of
flip-flop `i` during the cycle: everything reading `Q` in that cycle sees the flipped value, and
the flip-flop loads its input `D` again at the end of the cycle. At a gate output the faulty value
is what every later gate and every flip-flop `D` reads. At an input it is the value the netlist
reads. A list of faults `F` changes the value `v` of signal `j` at cycle `t` by the effect of its
first fault at `(j, t)`, if any (`Cslib.Digital.Fault.tamper`): one signal takes one faulty value in
one cycle, and a later fault at the same signal and cycle has no effect. The empty list changes
nothing.

**Faulty runs.** `Cslib.Digital.Netlist.faultySignals m u x` evaluates the gates as
`Cslib.Digital.Netlist.signals` does, passing the value of every signal `j` through `m j` as soon
as it is computed, so that later gates read the faulty value. The faulty run
(`Cslib.Digital.Netlist.faultyRun`) and the faulty value of a signal at a cycle
(`Cslib.Digital.Netlist.faultyValue`) follow `Cslib.Digital.Netlist.run` and
`Cslib.Digital.Netlist.value`, with the faults of `F` at cycle `t` applied at cycle `t`; with no
fault they are the fault-free run and values (`Cslib.Digital.Netlist.faultyRun_nil`,
`Cslib.Digital.Netlist.faultyValue_nil`).

**The property.** A fault specification (`Cslib.Digital.FaultSpec`) names the observed signals
`obs`, the alert signal `alert` (raised when it is `1`), the horizon `horizon` and the list of
allowed faults. Fix the inputs `us` and the initial state `x`. The run with the faults `F` is
*corrupted* at cycle `t` when some observed signal differs from its fault-free value at `t`, and
*alerted* at cycle `s` when its alert signal is `1` at `s`. The faults are

* *detected* (`Cslib.Digital.Netlist.Detected`) when, at every cycle `t < horizon` at which the
  run is corrupted, the alert was raised at some cycle `s ≤ t`. Equivalently
  (`Cslib.Digital.Netlist.detected_iff_first`): either the observations agree with the fault-free
  ones at every cycle below the horizon, or the alert is raised at or before the first cycle at
  which they differ;
* *silent* (`Cslib.Digital.Netlist.Silent`) when the run is corrupted at some cycle `t < horizon`
  without any alert at the cycles `s ≤ t`: an attacker sees a wrong output before the circuit
  reacts. Silent corruption is exactly the negation of detection
  (`Cslib.Digital.Netlist.not_detected_iff`).

`Cslib.Digital.Netlist.FaultDetected k` says that every list of at most `k` allowed faults is
detected, and a *silent witness* is a list of at most `k` allowed faults that is silent:
`Cslib.Digital.Netlist.not_faultDetected_iff` says that the property fails exactly when there is
a silent witness. The alert of the faulty run is the one that counts, so a fault that also
silences the alert circuit is not detected. The property is stated for one input sequence and
one initial state; a statement for every initial state quantifies over them.

**Release safety.** A circuit whose output is read only when it is *released* (a valid signal, or
a pattern of signals) needs less than detection: an alert at or before every cycle at which the
faulty run releases a wrong output. With a release condition `valid` on the signal values of a
cycle and the `view` of them a reader takes, the faults are *release safe*
(`Cslib.Digital.Netlist.ReleaseSafe`) when, at every cycle below the horizon at which the faulty
run releases with no alert so far, a reference run without faults, on inputs of its own, releases
too, with the same view. Detection gives release safety against the same inputs when the release
condition and the view read only observed signals
(`Cslib.Digital.Netlist.FaultDetected.faultReleaseSafe`); the converse fails, since a fault that
delays the release, or changes an observed signal outside a release, is release safe without an
alert.

**Single faults by evaluation.** `Cslib.Digital.Netlist.checkSingle` runs the netlist once with
each allowed fault and tests for silent corruption, so it is a `Bool` that `decide +kernel`
evaluates on a small netlist; it accepts exactly when single faults are detected
(`Cslib.Digital.Netlist.checkSingle_iff`). `Cslib.Digital.Fault.grid` lists every effect at a
list of locations and every cycle below the horizon.

SYNFI [Nasahl et al.][NasahlOsorioVogelSchaffnerTrippelRizzoMangard2022] asks the same question
of a SAT solver, for one pair of states and with the flip-flops removed, and its verdicts are not
certified. Here the property is a statement about the cycle-by-cycle semantics, and the
checker's verdict is a theorem.

## Main definitions

* `Cslib.Digital.FaultEffect`, `Cslib.Digital.Fault`, `Cslib.Digital.Fault.tamper`,
  `Cslib.Digital.Fault.grid`.
* `Cslib.Digital.Netlist.faultySignals`, `Cslib.Digital.Netlist.faultyRun`,
  `Cslib.Digital.Netlist.faultyValue`.
* `Cslib.Digital.FaultSpec`, `Cslib.Digital.Netlist.Detected`, `Cslib.Digital.Netlist.Silent`,
  `Cslib.Digital.Netlist.FaultDetected`.
* `Cslib.Digital.Netlist.checkSingle`.
* `Cslib.Digital.Netlist.ReleaseSafe`, `Cslib.Digital.Netlist.FaultReleaseSafe`.

## Main results

* `Cslib.Digital.Netlist.faultyValue_nil`: no fault, no change.
* `Cslib.Digital.Netlist.detected_iff_first`: detection at the first corrupted cycle.
* `Cslib.Digital.Netlist.not_detected_iff`, `Cslib.Digital.Netlist.not_faultDetected_iff`:
  undetected means silent.
* `Cslib.Digital.Netlist.checkSingle_iff`: the single-fault checker is sound and complete.
* `Cslib.Digital.Netlist.FaultDetected.faultReleaseSafe`: detection gives release safety.

## References

* [P. Nasahl, M. Osorio, P. Vogel, M. Schaffner, T. Trippel, D. Rizzo and S. Mangard, *SYNFI:
  Pre-Silicon Fault Analysis of an Open-Source Secure Element*,
  arXiv:2205.04775][NasahlOsorioVogelSchaffnerTrippelRizzoMangard2022]
-/

@[expose] public section

namespace Cslib.Digital

/-- The effect of a fault on the value of one signal in one clock cycle. -/
inductive FaultEffect where
  /-- A transient bit flip. -/
  | flip
  /-- The signal stuck at the value `b`. -/
  | stuck (b : Bool)
  deriving DecidableEq, Repr

namespace FaultEffect

/-- The faulty value of a signal whose value is `v`. -/
def apply : FaultEffect → Bool → Bool
  | flip, v => !v
  | stuck b, _ => b

/-- Every effect. -/
def all : List FaultEffect := [flip, stuck false, stuck true]

end FaultEffect

/-- A fault: the effect `effect` on signal `loc` at clock cycle `cycle`. -/
structure Fault where
  /-- The number of the signal. -/
  loc : ℕ
  /-- The clock cycle. -/
  cycle : ℕ
  /-- The effect. -/
  effect : FaultEffect
  deriving DecidableEq, Repr

namespace Fault

/-- The faulty value of signal `j` at cycle `t`, of value `v` without faults: the effect of the
first fault of `F` at `(j, t)`, if any. -/
def tamper (F : List Fault) (t j : ℕ) (v : Bool) : Bool :=
  match F.find? fun f => f.loc == j && f.cycle == t with
  | some f => f.effect.apply v
  | none => v

/-- No fault changes no value. -/
@[simp] theorem tamper_nil (t j : ℕ) (v : Bool) : tamper [] t j v = v := rfl

/-- Every effect at each signal of `locs` and each cycle below `T`. -/
def grid (locs : List ℕ) (T : ℕ) : List Fault :=
  locs.flatMap fun j => (List.range T).flatMap fun t => FaultEffect.all.map (⟨j, t, ·⟩)

end Fault

/-- **A fault specification**: the observed signals, the alert signal (raised when it is `1`),
the horizon (the cycles below it are observed) and the faults allowed. -/
structure FaultSpec where
  /-- The observed signals. -/
  obs : List ℕ
  /-- The alert signal. -/
  alert : ℕ
  /-- The number of cycles observed. -/
  horizon : ℕ
  /-- The faults allowed. -/
  allowed : List Fault

namespace Netlist

variable (N : Netlist)

/-- Evaluate the gate `g` on the values `vs` computed so far, as `Cslib.Circuits.evalCodeStep`
does, and append its value passed through `m` at its signal number. -/
def faultyGate (m : ℕ → Bool → Bool) (vs : List Bool) (g : Op × List ℕ) : List Bool :=
  vs ++ [m vs.length (interpretation g.1 fun a => g.2[a.val]?.elim false (vs.getD · false))]

/-- **The signals of one faulty cycle**: as `Cslib.Digital.Netlist.signals`, with the value of
every signal `j` passed through `m j` as soon as it is computed. -/
def faultySignals (m : ℕ → Bool → Bool) (u : BitString N.inputs) (x : BitString N.regs) :
    List Bool :=
  N.gates.foldl (faultyGate m)
    (List.ofFn (fun i => m i (u i)) ++ List.ofFn fun i => m (N.inputs + i) (x i))

/-- Without faults, the signals of one cycle. -/
theorem faultySignals_id (u : BitString N.inputs) (x : BitString N.regs) :
    N.faultySignals (fun _ v => v) u x = N.signals u x := by
  have h : faultyGate (fun _ v => v) =
      fun vs g => Circuits.evalCodeStep interpretation false (vs, g) := by
    funext vs g
    obtain ⟨op, args⟩ := g
    rfl
  rw [faultySignals, h]
  rfl

/-- The state after one faulty cycle: flip-flop `i` takes the faulty value of its input `D`. -/
def faultyStep (m : ℕ → Bool → Bool) (u : BitString N.inputs) (x : BitString N.regs) :
    BitString N.regs :=
  fun i => (N.faultySignals m u x).getD (N.next.getD i 0) false

/-- **The faulty run** with the faults `F` over the input sequence `us` from the state `x`. -/
def faultyRun (F : List Fault) (us : ℕ → BitString N.inputs) (x : BitString N.regs) :
    ℕ → BitString N.regs
  | 0 => x
  | t + 1 => N.faultyStep (Fault.tamper F t) (us t) (faultyRun F us x t)

/-- The faulty value of signal `j` at cycle `t` of the faulty run. -/
def faultyValue (F : List Fault) (us : ℕ → BitString N.inputs) (x : BitString N.regs)
    (t j : ℕ) : Bool :=
  (N.faultySignals (Fault.tamper F t) (us t) (N.faultyRun F us x t)).getD j false

/-- Without faults, the run. -/
@[simp] theorem faultyRun_nil (us : ℕ → BitString N.inputs) (x : BitString N.regs) :
    N.faultyRun [] us x = N.run us x := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    change N.faultyStep (fun _ v => v) (us t) (N.faultyRun [] us x t) = _
    rw [ih]
    funext i
    exact congrArg (·.getD (N.next.getD i 0) false) (N.faultySignals_id _ _)

/-- **No fault, no change**: without faults, the values of the run. -/
@[simp] theorem faultyValue_nil (us : ℕ → BitString N.inputs) (x : BitString N.regs) :
    N.faultyValue [] us x = N.value us x := by
  funext t j
  change (N.faultySignals (fun _ v => v) _ _).getD j false = _
  rw [faultyRun_nil, faultySignals_id]
  rfl

variable {N} (P : FaultSpec) (us : ℕ → BitString N.inputs) (x : BitString N.regs)

/-- The run with the faults `F` is corrupted at cycle `t`: an observed signal differs from its
fault-free value. -/
def Corrupted (F : List Fault) (t : ℕ) : Prop :=
  ∃ j ∈ P.obs, N.faultyValue F us x t j ≠ N.value us x t j

/-- The run with the faults `F` raises the alert at cycle `t`. -/
def Alerted (F : List Fault) (t : ℕ) : Prop := N.faultyValue F us x t P.alert = true

/-- **Detected faults**: at every cycle below the horizon at which the run with the faults `F` is
corrupted, the alert was raised at that cycle or before. -/
def Detected (F : List Fault) : Prop :=
  ∀ t < P.horizon, Corrupted P us x F t → ∃ s ≤ t, Alerted P us x F s

/-- **Silent faults**: the run with the faults `F` is corrupted at a cycle below the horizon, with
no alert at that cycle or before. -/
def Silent (F : List Fault) : Prop :=
  ∃ t < P.horizon, Corrupted P us x F t ∧ ∀ s ≤ t, ¬Alerted P us x F s

/-- At most `k` faults, all allowed. -/
def Admissible (k : ℕ) (F : List Fault) : Prop := F.length ≤ k ∧ ∀ f ∈ F, f ∈ P.allowed

/-- **Detection of `k` faults**: every list of at most `k` allowed faults is detected. -/
def FaultDetected (k : ℕ) : Prop := ∀ F, Admissible P k F → Detected P us x F

/-- **Undetected means silent**. -/
theorem not_detected_iff (F : List Fault) : ¬Detected P us x F ↔ Silent P us x F := by
  simp only [Detected, Silent, not_forall, not_exists, exists_prop, not_and]

/-- **Silent witnesses**: detection of `k` faults fails exactly when some list of at most `k`
allowed faults is silent. -/
theorem not_faultDetected_iff (k : ℕ) :
    ¬FaultDetected P us x k ↔ ∃ F, Admissible P k F ∧ Silent P us x F := by
  simp only [FaultDetected, not_forall, exists_prop, not_detected_iff]

/-- **Detection at the first corrupted cycle**: the faults are detected exactly when the
observations agree with the fault-free ones at every cycle below the horizon, or the alert is
raised at or before the first cycle at which they differ. -/
theorem detected_iff_first (F : List Fault) : Detected P us x F ↔
    (∀ t < P.horizon, ¬Corrupted P us x F t) ∨
      ∃ t < P.horizon, Corrupted P us x F t ∧ (∀ t' < t, ¬Corrupted P us x F t') ∧
        ∃ s ≤ t, Alerted P us x F s := by
  classical
  constructor
  · intro hD
    by_cases h : ∃ t, t < P.horizon ∧ Corrupted P us x F t
    · let t₀ := Nat.find h
      have ht₀ := Nat.find_spec h
      exact .inr ⟨t₀, ht₀.1, ht₀.2,
        fun t' ht' hc => Nat.find_min h ht' ⟨ht'.trans ht₀.1, hc⟩, hD t₀ ht₀.1 ht₀.2⟩
    · exact .inl fun t ht hc => h ⟨t, ht, hc⟩
  · rintro (h | ⟨t₀, -, ht₀, hmin, s, hs, ha⟩) t ht hc
    · exact (h t ht hc).elim
    · refine ⟨s, hs.trans ?_, ha⟩
      by_contra! hlt
      exact hmin t hlt hc

/-- No fault is detected. -/
theorem detected_nil : Detected P us x [] := by
  intro t _ ⟨j, _, hj⟩
  exact (hj (by rw [faultyValue_nil])).elim

/-- Detection of `k` faults gives detection of fewer. -/
theorem FaultDetected.mono {k k' : ℕ} (h : FaultDetected P us x k) (hk : k' ≤ k) :
    FaultDetected P us x k' :=
  fun F hF => h F ⟨hF.1.trans hk, hF.2⟩

/-- Whether the run with the faults `F` is silent: `Cslib.Digital.Netlist.Silent` as a `Bool`. -/
def silent (F : List Fault) : Bool :=
  (List.range P.horizon).any fun t =>
    (P.obs.any fun j => N.faultyValue F us x t j != N.value us x t j) &&
      (List.range (t + 1)).all fun s => !N.faultyValue F us x s P.alert

/-- The Boolean test of silence is silence. -/
theorem silent_eq_true_iff (F : List Fault) : silent P us x F = true ↔ Silent P us x F := by
  simp [silent, Silent, Corrupted, Alerted]

/-- **The single-fault checker**: no allowed fault, alone, is silent. -/
def checkSingle : Bool := P.allowed.all fun f => !silent P us x [f]

/-- **The single-fault checker is sound and complete**: it accepts exactly when single faults
are detected. -/
theorem checkSingle_iff : checkSingle P us x = true ↔ FaultDetected P us x 1 := by
  simp only [checkSingle, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.eq_false_iff, ne_eq, silent_eq_true_iff, ← not_detected_iff, not_not]
  refine ⟨fun h F ⟨hlen, hF⟩ => ?_, fun h f hf => h [f] ⟨le_rfl, by simpa using hf⟩⟩
  match F, hlen with
  | [], _ => exact detected_nil P us x
  | [f], _ => exact h f (hF f (by simp))

/-! ### Release safety -/

section Release

variable {α : Type*} (valid : (ℕ → Bool) → Bool) (view : (ℕ → Bool) → α)
  (us₀ : ℕ → BitString N.inputs)

/-- **Release safety** of the faults `F`: at every cycle `t` below the horizon at which the faulty
run (inputs `us`) *releases*, `valid` holding on its signal values, with no alert at the cycles
`s ≤ t`, the reference run without faults (inputs `us₀`) releases at cycle `t` too, with the same
`view` of the signals. The reference run may take inputs other than the faulty run's: a caller that
reacts to the circuit drives the two runs differently. -/
def ReleaseSafe (F : List Fault) : Prop :=
  ∀ t < P.horizon, valid (N.faultyValue F us x t) = true →
    (∀ s ≤ t, ¬Alerted P us x F s) →
      valid (N.value us₀ x t) = true ∧ view (N.faultyValue F us x t) = view (N.value us₀ x t)

/-- **Release safety of `k` faults**: every list of at most `k` allowed faults is release safe. -/
def FaultReleaseSafe (k : ℕ) : Prop :=
  ∀ F, Admissible P k F → ReleaseSafe P us x valid view us₀ F

variable {valid view}

/-- **Detection gives release safety** against the same inputs, when the release condition and
the view read only observed signals. -/
theorem Detected.releaseSafe
    (hv : ∀ f g : ℕ → Bool, (∀ j ∈ P.obs, f j = g j) → valid f = valid g)
    (hw : ∀ f g : ℕ → Bool, (∀ j ∈ P.obs, f j = g j) → view f = view g) {F : List Fault}
    (h : Detected P us x F) : ReleaseSafe P us x valid view us F := by
  intro t ht hrel hal
  have heq : ∀ j ∈ P.obs, N.faultyValue F us x t j = N.value us x t j := fun j hj => by
    by_contra hne
    obtain ⟨s, hs, ha⟩ := h t ht ⟨j, hj, hne⟩
    exact hal s hs ha
  exact ⟨hv _ _ heq ▸ hrel, hw _ _ heq⟩

/-- **Detection of `k` faults gives release safety of `k` faults**, when the release condition
and the view read only observed signals. -/
theorem FaultDetected.faultReleaseSafe
    (hv : ∀ f g : ℕ → Bool, (∀ j ∈ P.obs, f j = g j) → valid f = valid g)
    (hw : ∀ f g : ℕ → Bool, (∀ j ∈ P.obs, f j = g j) → view f = view g) {k : ℕ}
    (h : FaultDetected P us x k) : FaultReleaseSafe P us x valid view us k :=
  fun F hF => Detected.releaseSafe P us x hv hw (h F hF)

end Release

/-! ### Clients: a triplicated register -/

/-- The majority of the operands `I0`, `I1`, `I2` of a lookup table. -/
private abbrev maj : Op := .lut4 0xE8E8

/-- A triplicated register: flip-flops `0`, `1`, `2` hold copies of one bit, each reloads the
majority of the three through its own voter (signals `3`, `4`, `5`), and the alert (signal `8`) is
raised when the copies disagree (signals `6`, `7`). -/
private def tmr : Netlist where
  inputs := 0
  next := [3, 4, 5]
  gates := [(maj, [0, 1, 2, 0]), (maj, [0, 1, 2, 0]), (maj, [0, 1, 2, 0]), (.xor, [0, 1]),
    (.xor, [1, 2]), (.or, [6, 7])]

/-- The three copies are observed over three cycles, with every fault at every signal. -/
private def tmrSpec : FaultSpec := ⟨[0, 1, 2], 8, 3, Fault.grid (List.range 9) 3⟩

/-- Every single fault, at any flip-flop, voter or gate of the alert, is detected or harmless,
from both consistent states. -/
private example (b : Bool) :
    FaultDetected (N := tmr) tmrSpec (fun _ _ => false) (fun _ => b) 1 := by
  rw [← checkSingle_iff]
  revert b
  decide +kernel

/-- Reading the copies, released at every cycle, single faults are release safe. -/
private example (b : Bool) :
    FaultReleaseSafe (N := tmr) tmrSpec (fun _ _ => false) (fun _ => b) (fun _ => true)
      (fun f => (f 0, f 1, f 2)) (fun _ _ => false) 1 := by
  refine FaultDetected.faultReleaseSafe _ _ _ (fun _ _ _ => rfl) (fun f g h => ?_) ?_
  · rw [h 0 (by simp [tmrSpec]), h 1 (by simp [tmrSpec]), h 2 (by simp [tmrSpec])]
  · rw [← checkSingle_iff]
    revert b
    decide +kernel

/-- The property is not vacuous: an upset of a flip-flop corrupts an observation. -/
private example (b : Bool) :
    Corrupted (N := tmr) tmrSpec (fun _ _ => false) (fun _ => b) [⟨0, 0, .flip⟩] 0 := by
  unfold Corrupted
  revert b
  decide +kernel

/-- The same register with its copies combined by one more voter (signal `9`) into a single
observed output, past the comparison. -/
private def tmrOut : Netlist := { tmr with gates := tmr.gates ++ [(maj, [0, 1, 2, 0])] }

/-- The voted output is observed, with every fault at every signal. -/
private def tmrOutSpec : FaultSpec := ⟨[9], 8, 3, Fault.grid (List.range 10) 3⟩

/-- **A silent witness**: a flip of the output voter at cycle `0` corrupts the output with no
alert, so single faults are not detected. -/
private example (b : Bool) :
    Silent (N := tmrOut) tmrOutSpec (fun _ _ => false) (fun _ => b) [⟨9, 0, .flip⟩] ∧
      ¬FaultDetected (N := tmrOut) tmrOutSpec (fun _ _ => false) (fun _ => b) 1 := by
  have h :
      Silent (N := tmrOut) tmrOutSpec (fun _ _ => false) (fun _ => b) [⟨9, 0, .flip⟩] := by
    rw [← silent_eq_true_iff]
    revert b
    decide +kernel
  refine ⟨h, (not_faultDetected_iff _ _ _ _).2 ⟨_, ⟨le_rfl, ?_⟩, h⟩⟩
  simp [tmrOutSpec, Fault.grid, FaultEffect.all]

end Netlist

end Cslib.Digital
