/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Program
public import CslibFrontier.Crypto.Protocols.MPC.SPDZ
public import CslibFrontier.Languages.Probabilistic.SampleEach
import CslibFrontier.Foundations.Data.Fin.NeZero
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Multi-Party SPDZ Online Arithmetic Circuit Evaluation, `MACCheck` Soundness, and Privacy

This module formalizes $m$-party SPDZ online evaluation of arbitrary arithmetic circuits over
`ZMod q` ([DamgardPastroSmartZakarias2012], online phase Fig. 1), directly reusing
`Cslib.Circuits.Circuit (arithSignature (ZMod q))` and generalizing `VOLE.CircuitMulGate` to
arbitrary `Program` input counts via `ProgramMulGate`, together with
`Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare` and `SPDZ.macCheckProtocol` /
`SPDZ.macCheckSoundnessGame` ([DamgardKellerLarraiaPastroSchollSmart2013]).

## Source map

Locators refer to the IACR ePrint full versions: [DamgardPastroSmartZakarias2012] is ePrint
2011/535 (revision of 2012-11-05) and [DamgardKellerLarraiaPastroSchollSmart2013] is ePrint 2012/642
(revision of 2013-08-20). LNCS page and figure numbers are not verified.

* **DPSZ12, §2 & online phase Fig. 1:** `evalAuthProgramWith`, `evalAuthCircuitWith`, and
  `evalAuthCircuit` evaluate an arithmetic circuit (`const`, `add`, `mul`, with public
  constant-addition and scalar operations represented via `SPDZ.AuthShare.addConst` /
  `SPDZ.AuthShare.smul` or `.const` gates), consuming one `AuthTriple` per multiplication gate
  in `ProgramMulGate C.program`, maintaining `SPDZ.AuthShare.Valid alpha` across all wires, and
  recording all opened Beaver mask pairs `(ε_g, ρ_g)` plus final output openings.
* **DKLPSS13, §5.1, Lemma 1; App. D.1, Fig. 10; App. D.3:** `circuitBatchShares`,
  `circuitBatchOpened`, and `circuitPartyCheckInput` batch every opened `(d_g, e_g)` mask pair and
  every opened circuit output into a single `SPDZ.PartyCheckInput`, inheriting honest `MACCheck`
  completeness `= 1` (`eval_snd_macCheckProtocol_circuit_eq_pure_true`) and the `2 / q` cheating
  bound for `SPDZ.macCheckSoundnessGame` under static additive opening shifts whenever any opened
  output disagrees with `C.eval (arithInterpretation (ZMod q))`
  (`eval_macCheckSoundness_circuit_le`).
* **Passive online-phase transcript privacy (`spdzOnlineReal`, `spdzOnlineSim`):** for any proper
  coalition `I ≠ Finset.univ` (`[NeZero m]`), sampling fresh uniform valid Beaver triples via
  `sampleCircuitTriples` produces an exact honest-opening simulation equality
  `eval_spdzOnlineReal_eq_sim` from corrupt input shares and public circuit outputs alone, and
  yields `eval_openedMasks_eq_uniform` showing that the full vector of opened Beaver mask pairs
  is uniformly distributed on `(ProgramMulGate C.program → ZMod q × ZMod q)` and independent of
  all secret inputs and intermediate wires.

## Scope

* **Prime field `ZMod q`:** Arithmetic and MACs are formalized over `ZMod q` (not general finite
  fields `𝔽_{p^k}`).
* **Standalone `MACCheck` cheating-equation game under static shifts:**
  `eval_macCheckSoundness_circuit_le` applies `SPDZ.eval_macCheckSoundnessGame_le` to the batch
  error `circuitBatchError` of `evalAuthCircuitWith` for static additive shifts `(mulShifts,
  outShifts)` fixed before `alpha` and the random weights `e` (and arbitrary `e`-dependent
  `deltaShift`). As in `SPDZ.lean`, it does not analyze an execution of `macCheckProtocol`, weight
  coin-flipping, computational commitment binding, or round-by-round adaptive tampering during the
  online phase.
* **Passive zero-shift online simulation and view boundaries:** `spdzOnlineReal` and
  `eval_spdzOnlineReal_eq_sim` cover passive, honest-opening evaluation (`mulShifts = 0`,
  `outShifts = 0`) with ideally sampled preprocessed triples (`sampleCircuitTriples`).
  `AuthCircuitOnlineView` models only corrupt triple shares (`corruptTriples`), all parties'
  multiplication-mask broadcast shares (`mulMsgs`), corrupt output shares (`corruptOutputs`), and
  summed public outputs (`publicOutputs`); it omits honest parties' output-opening shares, the
  `MACCheck` transcript, corrupt MAC key shares, and polynomial-time simulator (`PPT`) certificates.
* **Open follow-ups (`#5829`):** Offline preprocessing security, standalone triple sacrificing
  (`Cslib.Crypto.Protocols.MPC.Sacrifice`) and input-consistency checks, active/UC composition of
  the full online+`MACCheck` protocol, and `𝔽_{p^k}` generalization remain out of scope here and
  are tracked in `#5829`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.SPDZ.constShare`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthTriple`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthTriple.Valid`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthTriple.toTripleShares`: authenticated constant shares and
  Beaver triples over `ZMod q`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.ProgramMulGate`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.mulLeftWire`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.mulRightWire`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthGate`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthProgramWith`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthCircuitResult`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthCircuitWith`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthCircuit`: multi-gate online SPDZ circuit evaluator
  with optional additive opening shifts.
* `Cslib.Crypto.Protocols.MPC.SPDZ.circuitBatchLen`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitBatchShares`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitBatchOpened`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitBatchError`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitPartyCheckInput`: batch `MACCheck` interface for
  all opened Beaver masks and circuit outputs.
* `Cslib.Crypto.Protocols.MPC.SPDZ.sampleAuthTriple`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.sampleCircuitTriples`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.CorruptAuthShare`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.CorruptAuthShare.ofAuthShare`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.CorruptAuthTriple`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthTriple.restrict`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthCircuitOnlineTrace`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.authCircuitOnlineTraceOf`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzOnlineTraceSimWith`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthCircuitOnlineView`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzOnlineReal`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzOnlineSim`: online-phase preprocessing sampler, corrupt-view
  projection types, pre-opening static-shift trace simulator, real transcript experiment, and
  proper-coalition simulator.

## Main results

* `Cslib.Crypto.Protocols.MPC.SPDZ.secret_constShare`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.valid_constShare`: secret and MAC-validity of authenticated
  constants.
* `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthProgramWith_valid`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthCircuitWith_valid`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthCircuit_valid`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthProgramWith_zero_secret`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthCircuit_secret`: preservation of `AuthShare.Valid`
  across every wire (even under tampered openings) and exact reconstruction of `C.eval`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.circuitPartyCheckInput_authenticFor`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitPartyCheckInput_honest`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.eval_snd_macCheckProtocol_circuit_eq_pure_true`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitBatchError_apply`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitBatchError_congr`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitBatchError_eq_zero_iff`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitBatchError_ne_zero_of_output_ne`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.eval_macCheckSoundness_circuit_le`: honest `MACCheck`
  completeness `= 1`, exact batch error characterization, and `≤ 2 / q` bound in the standalone
  `SPDZ.macCheckSoundnessGame` under static shifts causing a false output opening.
* `Cslib.Crypto.Protocols.MPC.SPDZ.mem_support_sampleAuthTriple_valid`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.map_toTripleShares_sampleAuthTriple`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.map_authCircuitOnlineTraceOf_eq_simWith`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.eval_spdzOnlineReal_eq_sim`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.eval_openedMasks_eq_uniform`: triple-sampler validity and
  equivalence to `Beaver.beaverTripleFunctionality`, exact proper-coalition passive online
  simulation, and uniform input-independent distribution of all opened Beaver mask pairs.

## References

* [I. Damgård, V. Pastro, N. P. Smart, S. Zakarias, *Multiparty Computation from Somewhat
  Homomorphic Encryption*][DamgardPastroSmartZakarias2012].
* [I. Damgård, M. Keller, E. Larraia, V. Pastro, P. Scholl, N. P. Smart, *Practical Covertly
  Secure MPC for Dishonest Majority — Or: Breaking the SPDZ
  Limits*][DamgardKellerLarraiaPastroSchollSmart2013].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.SPDZ

open Cslib.Circuits Cslib.Probability Cslib.ProbComp Cslib.Crypto
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Beaver
open scoped ENNReal NNReal

/-! ### Authenticated constants, Beaver triples, and multi-gate circuit evaluation -/

/-- Public constant `c : ZMod q` lifted to an `m`-party authenticated share via
`AuthShare.addConst c default`. -/
@[expose] def constShare (q m : ℕ) (c : ZMod q) : AuthShare q m :=
  AuthShare.addConst c default

@[simp] theorem secret_constShare {q m : ℕ} [NeZero m] (c : ZMod q) :
    (constShare q m c).secret = c := by
  have hz : (default : AuthShare q m).secret = 0 := by
    change (∑ _ : Fin m, (0 : ZMod q)) = 0
    simp
  simp [constShare, hz]

theorem valid_constShare {q m : ℕ} [NeZero m] (alpha c : ZMod q) :
    (constShare q m c).Valid alpha := by
  have hz : (default : AuthShare q m).Valid alpha := by
    change (∑ _ : Fin m, (0 : ZMod q)) = alpha * ((∑ _ : Fin m, (0 : ZMod q)) + 0)
    simp
  exact AuthShare.Valid.addConst c hz

noncomputable instance instFiniteAuthShare {q m : ℕ} [NeZero q] : Finite (AuthShare q m) :=
  Finite.of_equiv (ZMod q × (Fin m → ZMod q) × (Fin m → ZMod q))
    { toFun := fun (d, v, g) => ⟨d, v, g⟩
      invFun := fun s => (s.delta, s.valShares, s.macShares)
      left_inv := fun (_, _, _) => rfl
      right_inv := fun _ => rfl }

/-- Authenticated Beaver multiplication triple `⟨a⟩, ⟨b⟩, ⟨c⟩` over `ZMod q` among `m` parties. -/
@[ext] structure AuthTriple (q m : ℕ) where
  /-- Authenticated share `⟨a⟩`. -/
  a : AuthShare q m
  /-- Authenticated share `⟨b⟩`. -/
  b : AuthShare q m
  /-- Authenticated share `⟨c⟩` with `c = a * b`. -/
  c : AuthShare q m
  deriving DecidableEq, Inhabited

noncomputable instance instFiniteAuthTriple {q m : ℕ} [NeZero q] : Finite (AuthTriple q m) :=
  Finite.of_equiv (AuthShare q m × AuthShare q m × AuthShare q m)
    { toFun := fun (a, b, c) => ⟨a, b, c⟩
      invFun := fun tr => (tr.a, tr.b, tr.c)
      left_inv := fun (_, _, _) => rfl
      right_inv := fun _ => rfl }

namespace AuthTriple

/-- Validity of an authenticated Beaver triple under global MAC key `alpha`: all three shares
satisfy `AuthShare.Valid alpha` and their secrets satisfy `c = a * b`. -/
@[expose] def Valid {q m : ℕ} (alpha : ZMod q) (tr : AuthTriple q m) : Prop :=
  tr.a.Valid alpha ∧ tr.b.Valid alpha ∧ tr.c.Valid alpha ∧
    tr.c.secret = tr.a.secret * tr.b.secret

instance {q m : ℕ} (alpha : ZMod q) (tr : AuthTriple q m) : Decidable (tr.Valid alpha) :=
  inferInstanceAs (Decidable (tr.a.Valid alpha ∧ tr.b.Valid alpha ∧ tr.c.Valid alpha ∧
    tr.c.secret = tr.a.secret * tr.b.secret))

/-- Underlying `Beaver.TripleShare` vector of an `AuthTriple`. -/
@[expose] def toTripleShares {q m : ℕ} (tr : AuthTriple q m) :
    Fin m → Beaver.TripleShare (ZMod q) :=
  fun i => ⟨tr.a.valShares i, tr.b.valShares i, tr.c.valShares i⟩

end AuthTriple

/-- Multiplication-gate indices of a straight-line arithmetic program, generalizing
`VOLE.CircuitMulGate C` to arbitrary `Program` input counts (and agreeing definitionally with
`VOLE.CircuitMulGate C` when `C` has `p + k` inputs). -/
abbrev ProgramMulGate {q inCount size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size) :=
  {k : Fin size // (p.lines k).op = .mul}

noncomputable instance instFintypeProgramMulGate {q inCount size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size) : Fintype (ProgramMulGate p) :=
  Fintype.ofFinite _

/-- Left input wire of a multiplication gate in `p`. -/
@[expose] def mulLeftWire {q inCount size : ℕ}
    {p : Program (arithSignature (ZMod q)) inCount size} (g : ProgramMulGate p) :
    Wire inCount size :=
  (p.lines g.val).wires (Fin.cast (by rw [g.property]) (0 : Fin 2))

/-- Right input wire of a multiplication gate in `p`. -/
@[expose] def mulRightWire {q inCount size : ℕ}
    {p : Program (arithSignature (ZMod q)) inCount size} (g : ProgramMulGate p) :
    Wire inCount size :=
  (p.lines g.val).wires (Fin.cast (by rw [g.property]) (1 : Fin 2))

/-- Evaluate a single arithmetic gate on `AuthShare` inputs, consuming `triple` and additive
opening shift `shift` when `op = .mul`. -/
@[expose] def evalAuthGate {q m : ℕ}
    (op : ArithOp (ZMod q))
    (args : Fin op.arity → AuthShare q m)
    (triple : op = .mul → AuthTriple q m)
    (shift : op = .mul → ZMod q × ZMod q) : AuthShare q m :=
  match op with
  | .const c => constShare q m c
  | .add => args 0 + args 1
  | .mul =>
    let tr := triple rfl
    let sh := shift rfl
    let d := (args 0 - tr.a).secret + sh.fst
    let e := (args 1 - tr.b).secret + sh.snd
    AuthShare.mulOnline tr.a tr.b tr.c d e

/-- Gate-by-gate online SPDZ evaluation of a straight-line arithmetic `Program`, allowing
per-multiplication additive opening shifts `shifts`. -/
@[expose] def evalAuthProgramWith {q m inCount : ℕ} :
    {size : ℕ} → (p : Program (arithSignature (ZMod q)) inCount size) →
    (Fin inCount → AuthShare q m) →
    (ProgramMulGate p → AuthTriple q m) →
    (ProgramMulGate p → ZMod q × ZMod q) →
    Fin size → AuthShare q m
  | 0, .empty, _, _, _ => Fin.elim0
  | size + 1, .gate p line, inputs, triples, shifts =>
    let prior := evalAuthProgramWith p inputs
      (fun g => triples ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩)
      (fun g => shifts ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩)
    let argShares : Fin line.op.arity → AuthShare q m :=
      fun s => Wire.elim inputs prior (line.wires s)
    let lastVal := evalAuthGate line.op argShares
      (fun hk => triples ⟨Fin.last size, by simpa [Program.lines_gate_last] using hk⟩)
      (fun hk => shifts ⟨Fin.last size, by simpa [Program.lines_gate_last] using hk⟩)
    Fin.lastCases lastVal prior

/-- Result of online SPDZ evaluation of an arithmetic circuit `C`, recording all wire shares,
all masked Beaver opening shares and public openings `(ε_g, ρ_g)`, and the final output shares
and openings. -/
@[ext] structure AuthCircuitResult {q inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (m : ℕ) where
  /-- Authenticated share carried by each circuit wire. -/
  wireShares : Wire inCount C.size → AuthShare q m
  /-- Masked difference share `d_g = x_g - a_g` at each multiplication gate. -/
  dShares : ProgramMulGate C.program → AuthShare q m
  /-- Masked difference share `e_g = y_g - b_g` at each multiplication gate. -/
  eShares : ProgramMulGate C.program → AuthShare q m
  /-- Publicly opened masked pair `(ε_g, ρ_g)` at each multiplication gate. -/
  openedMasks : ProgramMulGate C.program → ZMod q × ZMod q
  /-- Authenticated share of each designated circuit output wire. -/
  outputShares : Fin outCount → AuthShare q m
  /-- Claimed publicly opened scalar value for each designated output. -/
  openedOutputs : Fin outCount → ZMod q

/-- Evaluate `C` in the SPDZ online phase with optional additive tampering `mulShifts` on the
opened multiplication masks and `outShifts` on the final output openings. -/
@[expose] def evalAuthCircuitWith {q m inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q) : AuthCircuitResult C m :=
  let gates := evalAuthProgramWith C.program inputs triples mulShifts
  let wires : Wire inCount C.size → AuthShare q m := Wire.elim inputs gates
  let dShares : ProgramMulGate C.program → AuthShare q m :=
    fun g => wires (mulLeftWire g) - (triples g).a
  let eShares : ProgramMulGate C.program → AuthShare q m :=
    fun g => wires (mulRightWire g) - (triples g).b
  { wireShares := wires
    dShares := dShares
    eShares := eShares
    openedMasks := fun g => ((dShares g).secret + (mulShifts g).fst,
      (eShares g).secret + (mulShifts g).snd)
    outputShares := fun j => wires (C.outputs j)
    openedOutputs := fun j => (wires (C.outputs j)).secret + outShifts j }

/-- Honest online SPDZ evaluation of an arithmetic circuit `C` (zero opening shifts). -/
@[expose] def evalAuthCircuit {q m inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m) : AuthCircuitResult C m :=
  evalAuthCircuitWith C inputs triples (fun _ => (0, 0)) (fun _ => 0)

/-! ### Invariant preservation (`AuthShare.Valid`) and exact secret correctness -/

private theorem evalAuthGate_valid {q m : ℕ} [NeZero m] {alpha : ZMod q}
    {op : ArithOp (ZMod q)} {args : Fin op.arity → AuthShare q m}
    {triple : op = .mul → AuthTriple q m} (shift : op = .mul → ZMod q × ZMod q)
    (hargs : ∀ s, (args s).Valid alpha)
    (htriple : ∀ h : op = .mul, (triple h).a.Valid alpha ∧
      (triple h).b.Valid alpha ∧ (triple h).c.Valid alpha) :
    (evalAuthGate op args triple shift).Valid alpha := by
  cases op with
  | const c => exact valid_constShare alpha c
  | add => exact (hargs 0).add (hargs 1)
  | mul =>
    obtain ⟨ha, hb, hc⟩ := htriple rfl
    exact AuthShare.Valid.mulOnline _ _ ha hb hc

theorem evalAuthProgramWith_valid {q m inCount : ℕ} [NeZero m] {alpha : ZMod q} :
    ∀ {size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size)
      (inputs : Fin inCount → AuthShare q m)
      (triples : ProgramMulGate p → AuthTriple q m)
      (shifts : ProgramMulGate p → ZMod q × ZMod q),
      (∀ i, (inputs i).Valid alpha) →
      (∀ g, (triples g).a.Valid alpha ∧ (triples g).b.Valid alpha ∧ (triples g).c.Valid alpha) →
      ∀ k : Fin size, (evalAuthProgramWith p inputs triples shifts k).Valid alpha
  | 0, .empty, _, _, _, _, _, k => k.elim0
  | size + 1, .gate p line, inputs, triples, shifts, hinputs, htriples, k => by
    have hprior := evalAuthProgramWith_valid p inputs
      (fun g => triples ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩)
      (fun g => shifts ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩)
      hinputs
      (fun g => htriples ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩)
    cases k using Fin.lastCases with
    | last =>
      simp only [evalAuthProgramWith, Fin.lastCases_last]
      refine evalAuthGate_valid _ ?_ (fun hk => htriples ⟨Fin.last size, by
        simpa [Program.lines_gate_last] using hk⟩)
      intro s
      cases hw : line.wires s with
      | input i => exact hinputs i
      | gate j => exact hprior j
    | cast j =>
      simp only [evalAuthProgramWith, Fin.lastCases_castSucc]
      exact hprior j

/-- Even with arbitrary tampered openings `(mulShifts, outShifts)`, every wire share, masked
difference share, and output share produced by `evalAuthCircuitWith` satisfies `AuthShare.Valid
alpha` whenever the input shares and Beaver triples do. -/
theorem evalAuthCircuitWith_valid {q m inCount outCount : ℕ} [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {alpha : ZMod q}
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (hinputs : ∀ i, (inputs i).Valid alpha)
    (htriples : ∀ g, (triples g).a.Valid alpha ∧ (triples g).b.Valid alpha ∧
      (triples g).c.Valid alpha) :
    let res := evalAuthCircuitWith C inputs triples mulShifts outShifts
    (∀ w, (res.wireShares w).Valid alpha) ∧
      (∀ g, (res.dShares g).Valid alpha ∧ (res.eShares g).Valid alpha) ∧
      (∀ j, (res.outputShares j).Valid alpha) := by
  have hwires : ∀ w : Wire inCount C.size,
      (Wire.elim inputs
        (evalAuthProgramWith C.program inputs triples mulShifts) w).Valid alpha := by
    intro w
    cases w with
    | input i => exact hinputs i
    | gate k =>
      exact evalAuthProgramWith_valid C.program inputs triples mulShifts hinputs htriples k
  refine ⟨hwires, fun g => ?_, fun j => hwires (C.outputs j)⟩
  obtain ⟨ha, hb, _⟩ := htriples g
  exact ⟨(hwires _).sub ha, (hwires _).sub hb⟩

/-- Honest `evalAuthCircuit` preserves `AuthShare.Valid alpha` across every wire, masked difference,
and output share. -/
theorem evalAuthCircuit_valid {q m inCount outCount : ℕ} [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {alpha : ZMod q}
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (hinputs : ∀ i, (inputs i).Valid alpha)
    (htriples : ∀ g, (triples g).Valid alpha) :
    let res := evalAuthCircuit C inputs triples
    (∀ w, (res.wireShares w).Valid alpha) ∧
      (∀ g, (res.dShares g).Valid alpha ∧ (res.eShares g).Valid alpha) ∧
      (∀ j, (res.outputShares j).Valid alpha) :=
  evalAuthCircuitWith_valid C inputs triples (fun _ => (0, 0)) (fun _ => 0) hinputs
    (fun g => ⟨(htriples g).left, (htriples g).right.left, (htriples g).right.right.left⟩)

private theorem evalAuthGate_secret {q m : ℕ} [NeZero m]
    {op : ArithOp (ZMod q)} {args : Fin op.arity → AuthShare q m}
    {triple : op = .mul → AuthTriple q m}
    (htriple : ∀ h : op = .mul, (triple h).c.secret = (triple h).a.secret * (triple h).b.secret) :
    (evalAuthGate op args triple (fun _ => (0, 0))).secret =
      arithInterpretation (ZMod q) op (fun s => (args s).secret) := by
  cases op with
  | const c => simp [evalAuthGate, arithInterpretation, arithInterpretationWith]
  | add => simp [evalAuthGate, arithInterpretation, arithInterpretationWith]
  | mul =>
    have hc := htriple rfl
    simp only [evalAuthGate, add_zero, arithInterpretation, arithInterpretationWith]
    exact AuthShare.secret_mulOnline_eq_mul (args 0) (args 1) (triple rfl).a (triple rfl).b
      (triple rfl).c _ _ (AuthShare.secret_sub (args 0) (triple rfl).a)
      (AuthShare.secret_sub (args 1) (triple rfl).b) hc

theorem evalAuthProgramWith_zero_secret {q m inCount : ℕ} [NeZero m] :
    ∀ {size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size)
      (inputs : Fin inCount → AuthShare q m)
      (triples : ProgramMulGate p → AuthTriple q m),
      (∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret) →
      ∀ k : Fin size,
        (evalAuthProgramWith p inputs triples (fun _ => (0, 0)) k).secret =
          p.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret) k
  | 0, .empty, _, _, _, k => k.elim0
  | size + 1, .gate p line, inputs, triples, htriples, k => by
    have hprior := evalAuthProgramWith_zero_secret p inputs
      (fun g => triples ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩)
      (fun g => htriples ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩)
    cases k using Fin.lastCases with
    | last =>
      simp only [evalAuthProgramWith, Program.eval_gate_last, Line.eval, Fin.lastCases_last]
      rw [evalAuthGate_secret (fun hk => htriples ⟨Fin.last size, by
        simpa [Program.lines_gate_last] using hk⟩)]
      congr 1
      funext s
      change (Wire.elim inputs
          (evalAuthProgramWith p inputs
            (fun g => triples ⟨g.val.castSucc,
              by simpa [Program.lines_gate_castSucc] using g.property⟩)
            (fun _ => (0, 0)))
          (line.wires s)).secret =
        Wire.elim (fun i => (inputs i).secret)
          (p.eval (arithInterpretation (ZMod q)) fun i => (inputs i).secret) (line.wires s)
      cases hw : line.wires s with
      | input i => rfl
      | gate j => exact hprior j
    | cast j =>
      simp only [evalAuthProgramWith, Program.eval_gate_castSucc, Fin.lastCases_castSucc]
      exact hprior j

/-- Exact correctness of honest `evalAuthCircuit`: every wire share reconstructs the exact
plaintext wire value in `C.program.trace`, every output share reconstructs `C.eval`, and every
opened mask pair equals `(x_g - a_g, y_g - b_g)` on the true trace. -/
theorem evalAuthCircuit_secret {q m inCount outCount : ℕ} [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (htriples : ∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret) :
    let res := evalAuthCircuit C inputs triples
    let trueInputs : Fin inCount → ZMod q := fun i => (inputs i).secret
    (∀ w, (res.wireShares w).secret =
        C.program.trace (arithInterpretation (ZMod q)) trueInputs w) ∧
      (∀ j, (res.outputShares j).secret = C.eval (arithInterpretation (ZMod q)) trueInputs j) ∧
      (∀ j, res.openedOutputs j = C.eval (arithInterpretation (ZMod q)) trueInputs j) ∧
      (∀ g, res.openedMasks g =
        (C.program.trace (arithInterpretation (ZMod q)) trueInputs (mulLeftWire g) -
          (triples g).a.secret,
         C.program.trace (arithInterpretation (ZMod q)) trueInputs (mulRightWire g) -
          (triples g).b.secret)) := by
  have hwires : ∀ w : Wire inCount C.size,
      ((evalAuthCircuit C inputs triples).wireShares w).secret =
        C.program.trace (arithInterpretation (ZMod q)) (fun i => (inputs i).secret) w := by
    intro w
    cases w with
    | input i => rfl
    | gate k => exact evalAuthProgramWith_zero_secret C.program inputs triples htriples k
  refine ⟨hwires, fun j => hwires (C.outputs j), fun j => ?_, fun g => ?_⟩
  · simpa [evalAuthCircuit, evalAuthCircuitWith, Circuit.eval] using hwires (C.outputs j)
  · simp only [evalAuthCircuit, evalAuthCircuitWith, add_zero, AuthShare.secret_sub]
    exact Prod.ext (congrArg (· - (triples g).a.secret) (hwires (mulLeftWire g)))
      (congrArg (· - (triples g).b.secret) (hwires (mulRightWire g)))

/-! ### Batch `MACCheck` completeness and `2 / q` active tampering soundness -/

private abbrev CircuitOpenIdx {q inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) : Type :=
  (ProgramMulGate C.program × Bool) ⊕ Fin outCount

private noncomputable instance instFintypeCircuitOpenIdx {q inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) :
    Fintype (CircuitOpenIdx C) :=
  inferInstance

/-- Total number of opened values audited by batch `MACCheck` for circuit `C`. -/
noncomputable def circuitBatchLen {q inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) : ℕ :=
  Fintype.card (CircuitOpenIdx C)

private noncomputable def circuitOpenEquiv {q inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) :
    CircuitOpenIdx C ≃ Fin (circuitBatchLen C) :=
  Fintype.equivFin (CircuitOpenIdx C)

/-- Authenticated share vector for every opened mask and output in `res`. -/
noncomputable def circuitBatchShares {q m inCount outCount : ℕ}
    {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (res : AuthCircuitResult C m) : Fin (circuitBatchLen C) → AuthShare q m :=
  fun l => match (circuitOpenEquiv C).symm l with
    | .inl (g, false) => res.dShares g
    | .inl (g, true) => res.eShares g
    | .inr j => res.outputShares j

/-- Publicly opened `(value, delta)` vector for every opened mask and output in `res`. -/
noncomputable def circuitBatchOpened {q m inCount outCount : ℕ}
    {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (res : AuthCircuitResult C m) : Fin (circuitBatchLen C) → OpenedValue q :=
  fun l => match (circuitOpenEquiv C).symm l with
    | .inl (g, false) => ⟨(res.openedMasks g).fst, (res.dShares g).delta⟩
    | .inl (g, true) => ⟨(res.openedMasks g).snd, (res.eShares g).delta⟩
    | .inr j => ⟨res.openedOutputs j, (res.outputShares j).delta⟩

/-- Batch opening error vector `err l = (opened l).value - (shares l).secret`. -/
noncomputable def circuitBatchError {q m inCount outCount : ℕ}
    {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (res : AuthCircuitResult C m) : Fin (circuitBatchLen C) → ZMod q :=
  fun l => (circuitBatchOpened res l).value - (circuitBatchShares res l).secret

@[simp]
theorem circuitBatchError_apply {q m inCount outCount : ℕ}
    {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (res : AuthCircuitResult C m) (l : Fin (circuitBatchLen C)) :
    circuitBatchError res l =
      (circuitBatchOpened res l).value - (circuitBatchShares res l).secret := by
  rfl

/-- Construct the `m`-party `PartyCheckInput` batch for `SPDZ.macCheckProtocol` from a circuit
evaluation result `res`, key shares `keyShares`, and public weights `weights`. -/
noncomputable def circuitPartyCheckInput {q m inCount outCount : ℕ}
    {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (res : AuthCircuitResult C m)
    (keyShares : Fin m → ZMod q)
    (weights : Fin (circuitBatchLen C) → ZMod q) :
    Fin m → PartyCheckInput q (circuitBatchLen C) :=
  fun i =>
    { opened := circuitBatchOpened res
      macShares := fun l => (circuitBatchShares res l).macShares i
      keyShare := keyShares i
      weights := weights }

/-- Every valid circuit evaluation (even with tampered public openings `mulShifts`, `outShifts`)
produces an `AuthenticFor` `MACCheck` batch. -/
theorem circuitPartyCheckInput_authenticFor {q m inCount outCount : ℕ} [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {alpha : ZMod q}
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (keyShares : Fin m → ZMod q)
    (weights : Fin (circuitBatchLen C) → ZMod q)
    (hinputs : ∀ i, (inputs i).Valid alpha)
    (htriples : ∀ g, (triples g).Valid alpha)
    (hkey : (∑ i : Fin m, keyShares i) = alpha) :
    let res := evalAuthCircuitWith C inputs triples mulShifts outShifts
    PartyCheckInput.AuthenticFor alpha (circuitBatchShares res) (circuitBatchOpened res) weights
      (circuitPartyCheckInput res keyShares weights) := by
  intro res
  have hvalid := evalAuthCircuitWith_valid C inputs triples mulShifts outShifts hinputs
    (fun g => ⟨(htriples g).left, (htriples g).right.left, (htriples g).right.right.left⟩)
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun l => ?_, hkey, fun l => ?_⟩
  · simp only [circuitBatchOpened, circuitBatchShares]
    rcases (circuitOpenEquiv C).symm l with ⟨g, b⟩ | j
    · cases b <;> rfl
    · rfl
  · simp only [circuitBatchShares]
    rcases (circuitOpenEquiv C).symm l with ⟨g, b⟩ | j
    · cases b
      · exact (hvalid.right.left g).left
      · exact (hvalid.right.left g).right
    · exact hvalid.right.right j

/-- Honest circuit evaluation (`evalAuthCircuit`, zero shifts) produces a `PartyCheckInput.Honest`
batch. -/
theorem circuitPartyCheckInput_honest {q m inCount outCount : ℕ} [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {alpha : ZMod q}
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (keyShares : Fin m → ZMod q)
    (weights : Fin (circuitBatchLen C) → ZMod q)
    (hinputs : ∀ i, (inputs i).Valid alpha)
    (htriples : ∀ g, (triples g).Valid alpha)
    (hkey : (∑ i : Fin m, keyShares i) = alpha) :
    let res := evalAuthCircuit C inputs triples
    PartyCheckInput.Honest alpha (circuitBatchShares res) (circuitBatchOpened res) weights
      (circuitPartyCheckInput res keyShares weights) := by
  intro res
  refine ⟨circuitPartyCheckInput_authenticFor C inputs triples (fun _ => (0, 0)) (fun _ => 0)
    keyShares weights hinputs htriples hkey, fun l => ?_⟩
  simp only [circuitBatchOpened, circuitBatchShares, res, evalAuthCircuit, evalAuthCircuitWith]
  rcases (circuitOpenEquiv C).symm l with ⟨g, b⟩ | j
  · cases b <;> simp
  · simp

/-- Honest completeness (`= 1`) of `SPDZ.macCheckProtocol` on the complete opened batch of any
honestly evaluated arithmetic circuit `C`. -/
theorem eval_snd_macCheckProtocol_circuit_eq_pure_true {q m inCount outCount : ℕ} [NeZero m]
    {Coins Comm : Type} [AddCommMonoid Coins] [AddCommMonoid Comm] [DecidableEq Comm]
    (sampleCoins : ProbComp Coins) (commit : ZMod q → Coins → Comm)
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {alpha : ZMod q}
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (keyShares : Fin m → ZMod q)
    (weights : Fin (circuitBatchLen C) → ZMod q)
    (hinputs : ∀ i, (inputs i).Valid alpha)
    (htriples : ∀ g, (triples g).Valid alpha)
    (hkey : (∑ i : Fin m, keyShares i) = alpha) :
    let res := evalAuthCircuit C inputs triples
    ((macCheckProtocol q m (circuitBatchLen C) sampleCoins commit).evalWith noOracleWorld
      (circuitPartyCheckInput res keyShares weights)).map Prod.snd =
      PMF.pure (fun _ => true) :=
  eval_snd_macCheckProtocol_eq_pure_true sampleCoins commit
    (circuitPartyCheckInput_honest C inputs triples keyShares weights hinputs htriples hkey)

/-- Exact characterization of vanishing batch opening errors: `circuitBatchError = 0` holds if and
only if all multiplication-mask shifts and output shifts are zero. -/
theorem circuitBatchError_eq_zero_iff {q m inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q) :
    circuitBatchError (evalAuthCircuitWith C inputs triples mulShifts outShifts) = 0 ↔
      mulShifts = (fun _ => (0, 0)) ∧ outShifts = (fun _ => 0) := by
  constructor
  · intro h
    refine ⟨funext fun g => Prod.ext ?_ ?_, funext fun j => ?_⟩
    · have hl := congrFun h (circuitOpenEquiv C (.inl (g, false)))
      simpa [circuitBatchError, circuitBatchOpened, circuitBatchShares, evalAuthCircuitWith]
        using hl
    · have hl := congrFun h (circuitOpenEquiv C (.inl (g, true)))
      simpa [circuitBatchError, circuitBatchOpened, circuitBatchShares, evalAuthCircuitWith]
        using hl
    · have hl := congrFun h (circuitOpenEquiv C (.inr j))
      simpa [circuitBatchError, circuitBatchOpened, circuitBatchShares, evalAuthCircuitWith]
        using hl
  · rintro ⟨rfl, rfl⟩
    ext l
    simp only [circuitBatchError, circuitBatchOpened, circuitBatchShares, evalAuthCircuitWith,
      Pi.zero_apply]
    rcases (circuitOpenEquiv C).symm l with ⟨g, b⟩ | j
    · cases b <;> simp
    · simp

/-- `circuitBatchError` depends only on the additive opening shifts `(mulShifts, outShifts)`, not
on `inputs` or `triples`. -/
theorem circuitBatchError_congr {q m inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs₁ inputs₂ : Fin inCount → AuthShare q m)
    (triples₁ triples₂ : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q) :
    circuitBatchError (evalAuthCircuitWith C inputs₁ triples₁ mulShifts outShifts) =
      circuitBatchError (evalAuthCircuitWith C inputs₂ triples₂ mulShifts outShifts) := by
  ext l
  simp only [circuitBatchError, circuitBatchOpened, circuitBatchShares, evalAuthCircuitWith]
  rcases (circuitOpenEquiv C).symm l with ⟨g, b⟩ | j
  · cases b <;> simp
  · simp

/-- If the Beaver triples satisfy `c_g = a_g * b_g` and any claimed opened output disagrees with the
plaintext circuit evaluation `C.eval`, then `circuitBatchError ≠ 0`. -/
theorem circuitBatchError_ne_zero_of_output_ne {q m inCount outCount : ℕ} [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (htriples : ∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret)
    (hne : ∃ j, (evalAuthCircuitWith C inputs triples mulShifts outShifts).openedOutputs j ≠
      C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret) j) :
    circuitBatchError (evalAuthCircuitWith C inputs triples mulShifts outShifts) ≠ 0 := by
  intro herr
  obtain ⟨hmul, hout⟩ :=
    (circuitBatchError_eq_zero_iff C inputs triples mulShifts outShifts).mp herr
  obtain ⟨j, hj⟩ := hne
  subst hmul hout
  exact hj ((evalAuthCircuit_secret C inputs triples htriples).right.right.left j)

/-- Soundness (`≤ 2 / q`) in the standalone `SPDZ.macCheckSoundnessGame` for static additive
opening shifts `(mulShifts, outShifts)` fixed before `alpha` and weights `e`: if the Beaver triples
satisfy `c_g = a_g * b_g` and any claimed opened output disagrees with
`C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret)`, the `MACCheck` cheating
equation holds with probability at most `2 / q` (for prime `q` and arbitrary `e`-dependent
`deltaShift`). -/
theorem eval_macCheckSoundness_circuit_le {q m inCount outCount : ℕ}
    [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (htriples : ∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret)
    (hne : ∃ j, (evalAuthCircuitWith C inputs triples mulShifts outShifts).openedOutputs j ≠
      C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret) j)
    (deltaShift : (Fin (circuitBatchLen C) → ZMod q) → ZMod q) :
    (ProbComp.eval (macCheckSoundnessGame q (circuitBatchLen C)
      (circuitBatchError (evalAuthCircuitWith C inputs triples mulShifts outShifts))
      deltaShift)) true ≤ 2 / (q : ℝ≥0∞) :=
  eval_macCheckSoundnessGame_le
    (circuitBatchError_ne_zero_of_output_ne C inputs triples mulShifts outShifts htriples hne)
    deltaShift

/-! ### Online-phase transcript privacy (`PMF` simulation and uniform mask openings) -/

/-- Sample a fresh uniform authenticated Beaver triple `(⟨a⟩, ⟨b⟩, ⟨c⟩)` with `δ = 0` under
global MAC key `alpha : ZMod q`, using uniform additive value and MAC shares. -/
noncomputable def sampleAuthTriple (q m : ℕ) [NeZero q] (alpha : ZMod q) :
    ProbComp (AuthTriple q m) := do
  let aVal ← ProbComp.uniform (Fin m → ZMod q)
  let bVal ← ProbComp.uniform (Fin m → ZMod q)
  let a := ∑ i : Fin m, aVal i
  let b := ∑ i : Fin m, bVal i
  let cVal ← ProbComp.sampleAdditiveShares m (a * b)
  let aMac ← ProbComp.sampleAdditiveShares m (alpha * a)
  let bMac ← ProbComp.sampleAdditiveShares m (alpha * b)
  let cMac ← ProbComp.sampleAdditiveShares m (alpha * (a * b))
  return ⟨⟨0, aVal, aMac⟩, ⟨0, bVal, bMac⟩, ⟨0, cVal, cMac⟩⟩

theorem mem_support_sampleAuthTriple_valid {q m : ℕ} [NeZero q] [NeZero m] (alpha : ZMod q)
    {tr : AuthTriple q m} (htr : tr ∈ (ProbComp.eval (sampleAuthTriple q m alpha)).support) :
    tr.Valid alpha := by
  supp_cases htr [sampleAuthTriple, ProbComp.mem_support_sampleAdditiveShares_iff] with
    ⟨aVal, bVal, cVal, hc, aMac, haMac, bMac, hbMac, cMac, hcMac, rfl⟩
  refine ⟨?_, ?_, ?_, hc⟩ <;> simp [AuthShare.Valid, AuthShare.macSum, AuthShare.secret,
    haMac, hbMac, hcMac, hc]

/-- Pushing `AuthTriple.toTripleShares` through `sampleAuthTriple q m alpha` yields the exact
distribution of `Beaver.beaverTripleFunctionality q m`. -/
theorem map_toTripleShares_sampleAuthTriple (q m : ℕ) [NeZero q] (alpha : ZMod q) :
    (ProbComp.eval (sampleAuthTriple q m alpha)).map AuthTriple.toTripleShares =
      ProbComp.eval (Beaver.beaverTripleFunctionality q m (fun _ => ())) := by
  let e : ((Fin m → ZMod q) × (Fin m → ZMod q)) ≃ (Fin m → ZMod q × ZMod q) :=
    { toFun := fun (a, b) i => (a i, b i)
      invFun := fun ab => (fun i => (ab i).fst, fun i => (ab i).snd)
      left_inv := fun (_, _) => rfl
      right_inv := fun _ => rfl }
  have hts : ∀ tr : AuthTriple q m, tr.toTripleShares =
      fun i => ⟨tr.a.valShares i, tr.b.valShares i, tr.c.valShares i⟩ := fun _ => rfl
  rw [Beaver.eval_beaverTripleFunctionality_eq_bind_sharedMul,
    ← PMF.uniformOfFintype_map_equiv e, PMF.bind_map, ← PMF.uniformOfFintype_prod]
  simp only [sampleAuthTriple, sharedMulFunctionality, pmf_norm, ProbComp.eval_uniform,
    PMF.map_bind, hts, PMF.bind_const]
  rfl

private noncomputable def sampleProgramTriples (q m : ℕ) [NeZero q]
    {inCount size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size) (alpha : ZMod q) :
    ProbComp (ProgramMulGate p → AuthTriple q m) :=
  ProbComp.sampleEach (fun (_ : ProgramMulGate p) => sampleAuthTriple q m alpha)

/-- Sample independent fresh uniform valid Beaver triples for every multiplication gate in `C`. -/
noncomputable def sampleCircuitTriples (q m : ℕ) [NeZero q]
    {inCount outCount : ℕ} (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (alpha : ZMod q) :
    ProbComp (ProgramMulGate C.program → AuthTriple q m) :=
  sampleProgramTriples q m C.program alpha

theorem mem_support_sampleCircuitTriples_valid {q m inCount outCount : ℕ} [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (alpha : ZMod q)
    {triples : ProgramMulGate C.program → AuthTriple q m}
    (htriples : triples ∈ (ProbComp.eval (sampleCircuitTriples q m C alpha)).support)
    (g : ProgramMulGate C.program) :
    (triples g).Valid alpha := by
  simp only [sampleCircuitTriples, sampleProgramTriples, ProbComp.eval_sampleEach,
    PMF.mem_support_pi_iff] at htriples
  exact mem_support_sampleAuthTriple_valid alpha (htriples g)

/-- Coalition `I`'s local slice of an `AuthShare`. -/
@[ext] structure CorruptAuthShare {m : ℕ} (I : Finset (Fin m)) (q : ℕ) where
  /-- Public modifier `δ`. -/
  delta : ZMod q
  /-- Corrupted parties' additive value shares. -/
  valShares : I → ZMod q
  /-- Corrupted parties' additive MAC shares. -/
  macShares : I → ZMod q
  deriving DecidableEq, Inhabited

noncomputable instance instFintypeCorruptAuthShare {m q : ℕ} [NeZero q] (I : Finset (Fin m)) :
    Fintype (CorruptAuthShare I q) :=
  Fintype.ofEquiv (ZMod q × (I → ZMod q) × (I → ZMod q))
    { toFun := fun (d, v, g) => ⟨d, v, g⟩
      invFun := fun s => (s.delta, s.valShares, s.macShares)
      left_inv := fun (_, _, _) => rfl
      right_inv := fun _ => rfl }

namespace CorruptAuthShare

/-- Restrict a global `AuthShare q m` to coalition `I`. -/
@[expose] def ofAuthShare {q m : ℕ} (I : Finset (Fin m)) (s : AuthShare q m) :
    CorruptAuthShare I q where
  delta := s.delta
  valShares := I.restrict s.valShares
  macShares := I.restrict s.macShares

private def constShare {q m : ℕ} (I : Finset (Fin m)) (c : ZMod q) :
    CorruptAuthShare I q where
  delta := -c
  valShares i := if i.val.val = 0 then c else 0
  macShares _ := 0

private def add {q m : ℕ} {I : Finset (Fin m)}
    (s₁ s₂ : CorruptAuthShare I q) : CorruptAuthShare I q where
  delta := s₁.delta + s₂.delta
  valShares i := s₁.valShares i + s₂.valShares i
  macShares i := s₁.macShares i + s₂.macShares i

private def smul {q m : ℕ} {I : Finset (Fin m)} (c : ZMod q)
    (s : CorruptAuthShare I q) : CorruptAuthShare I q where
  delta := c * s.delta
  valShares i := c * s.valShares i
  macShares i := c * s.macShares i

private def addConst {q m : ℕ} {I : Finset (Fin m)} (e : ZMod q)
    (s : CorruptAuthShare I q) : CorruptAuthShare I q where
  delta := s.delta - e
  valShares i := if i.val.val = 0 then s.valShares i + e else s.valShares i
  macShares := s.macShares

private def mulOnline {q m : ℕ} {I : Finset (Fin m)}
    (sa sb sc : CorruptAuthShare I q) (d e : ZMod q) : CorruptAuthShare I q :=
  addConst (d * e) (add (add (smul e sa) (smul d sb)) sc)

private theorem ofAuthShare_constShare {q m : ℕ} (I : Finset (Fin m)) (c : ZMod q) :
    ofAuthShare I (SPDZ.constShare q m c) = constShare I c := by
  have hdef : (default : AuthShare q m) = ⟨0, 0, 0⟩ := rfl
  ext i <;> simp [ofAuthShare, SPDZ.constShare, AuthShare.addConst, constShare, hdef]

end CorruptAuthShare

/-- Coalition `I`'s slice of a freshly preprocessed authenticated Beaver triple (`δ = 0`). -/
@[ext] structure CorruptAuthTriple {m : ℕ} (I : Finset (Fin m)) (q : ℕ) where
  /-- Corrupted parties' `a` value shares. -/
  aVal : I → ZMod q
  /-- Corrupted parties' `b` value shares. -/
  bVal : I → ZMod q
  /-- Corrupted parties' `c` value shares. -/
  cVal : I → ZMod q
  /-- Corrupted parties' `a` MAC shares. -/
  aMac : I → ZMod q
  /-- Corrupted parties' `b` MAC shares. -/
  bMac : I → ZMod q
  /-- Corrupted parties' `c` MAC shares. -/
  cMac : I → ZMod q
  deriving DecidableEq, Inhabited

noncomputable instance instFintypeCorruptAuthTriple {m q : ℕ} [NeZero q] (I : Finset (Fin m)) :
    Fintype (CorruptAuthTriple I q) :=
  Fintype.ofEquiv ((I → ZMod q) × (I → ZMod q) × (I → ZMod q) ×
      (I → ZMod q) × (I → ZMod q) × (I → ZMod q))
    { toFun := fun (av, bv, cv, am, bm, cm) => ⟨av, bv, cv, am, bm, cm⟩
      invFun := fun tr => (tr.aVal, tr.bVal, tr.cVal, tr.aMac, tr.bMac, tr.cMac)
      left_inv := fun (_, _, _, _, _, _) => rfl
      right_inv := fun _ => rfl }

namespace CorruptAuthTriple

private def aShare {q m : ℕ} {I : Finset (Fin m)}
    (tr : CorruptAuthTriple I q) : CorruptAuthShare I q :=
  ⟨0, tr.aVal, tr.aMac⟩

private def bShare {q m : ℕ} {I : Finset (Fin m)}
    (tr : CorruptAuthTriple I q) : CorruptAuthShare I q :=
  ⟨0, tr.bVal, tr.bMac⟩

private def cShare {q m : ℕ} {I : Finset (Fin m)}
    (tr : CorruptAuthTriple I q) : CorruptAuthShare I q :=
  ⟨0, tr.cVal, tr.cMac⟩

end CorruptAuthTriple

/-- Restrict an `AuthTriple` to coalition `I`. -/
@[expose] def AuthTriple.restrict {q m : ℕ} (I : Finset (Fin m))
    (tr : AuthTriple q m) : CorruptAuthTriple I q where
  aVal := I.restrict tr.a.valShares
  bVal := I.restrict tr.b.valShares
  cVal := I.restrict tr.c.valShares
  aMac := I.restrict tr.a.macShares
  bMac := I.restrict tr.b.macShares
  cMac := I.restrict tr.c.macShares

/-- Passive online-phase view for coalition `I` and public outputs of `C`: records corrupt
Beaver triple shares (`corruptTriples`), all parties' broadcast multiplication-mask opening shares
(`mulMsgs`), corrupt final output shares (`corruptOutputs`), and reconstructed public outputs
(`publicOutputs`), omitting honest output-opening shares, the `MACCheck` transcript, and corrupt
MAC key shares. -/
@[ext] structure AuthCircuitOnlineView {q inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {m : ℕ} (I : Finset (Fin m)) where
  /-- Corrupted parties' Beaver triple shares at every multiplication gate. -/
  corruptTriples : ProgramMulGate C.program → CorruptAuthTriple I q
  /-- All parties' broadcast masked-opening pairs `(d_{g,j}, e_{g,j})` at every multiplication
  gate. -/
  mulMsgs : ProgramMulGate C.program → Fin m → ZMod q × ZMod q
  /-- Corrupted parties' final output shares. -/
  corruptOutputs : Fin outCount → CorruptAuthShare I q
  /-- Reconstructed public circuit outputs. -/
  publicOutputs : Fin outCount → ZMod q

/-- Real SPDZ online transcript distribution for circuit `C`, proper coalition `I`, global MAC
key `alpha`, and input shares `inputs`. -/
noncomputable def spdzOnlineReal {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m) :
    ProbComp (AuthCircuitOnlineView C I) := do
  let triples ← sampleCircuitTriples q m C alpha
  let res := evalAuthCircuit C inputs triples
  return ({
    corruptTriples := fun g => (triples g).restrict I
    mulMsgs := fun g j => ((res.dShares g).valShares j, (res.eShares g).valShares j)
    corruptOutputs := fun j => CorruptAuthShare.ofAuthShare I (res.outputShares j)
    publicOutputs := res.openedOutputs })

/-- Characterization of `ProbComp.eval (spdzOnlineReal C I alpha inputs)` as a `PMF.map` over
`sampleCircuitTriples q m C alpha`. -/
theorem eval_spdzOnlineReal {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m) :
    ProbComp.eval (spdzOnlineReal C I alpha inputs) =
      (ProbComp.eval (sampleCircuitTriples q m C alpha)).map fun triples =>
        let res := evalAuthCircuit C inputs triples
        ({ corruptTriples := fun g => (triples g).restrict I
           mulMsgs := fun g j => ((res.dShares g).valShares j, (res.eShares g).valShares j)
           corruptOutputs := fun j => CorruptAuthShare.ofAuthShare I (res.outputShares j)
           publicOutputs := res.openedOutputs } : AuthCircuitOnlineView C I) := by
  simp only [spdzOnlineReal, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

private def simGate {q m : ℕ} {I : Finset (Fin m)}
    (op : ArithOp (ZMod q))
    (args : Fin op.arity → CorruptAuthShare I q)
    (triple : op = .mul → CorruptAuthTriple I q)
    (msgsCompl : op = .mul → ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q))
    (shift : op = .mul → ZMod q × ZMod q) :
    CorruptAuthShare I q × (op = .mul → Fin m → ZMod q × ZMod q) :=
  match op with
  | .const c => (CorruptAuthShare.constShare I c, fun h => nomatch h)
  | .add => (CorruptAuthShare.add (args 0) (args 1), fun h => nomatch h)
  | .mul =>
    let trI := triple rfl
    let compl := msgsCompl rfl
    let sh := shift rfl
    let msgs : Fin m → ZMod q × ZMod q := fun j =>
      if hj : j ∈ I then
        ((args 0).valShares ⟨j, hj⟩ - trI.aVal ⟨j, hj⟩,
         (args 1).valShares ⟨j, hj⟩ - trI.bVal ⟨j, hj⟩)
      else
        compl ⟨j, Finset.mem_compl.mpr hj⟩
    let openSum := ∑ j : Fin m, msgs j
    (CorruptAuthShare.mulOnline trI.aShare trI.bShare trI.cShare
        (openSum.fst + sh.fst) (openSum.snd + sh.snd),
      fun _ => msgs)

private def evalSimProgram {q m inCount : ℕ} {I : Finset (Fin m)} :
    {size : ℕ} → (p : Program (arithSignature (ZMod q)) inCount size) →
    (Fin inCount → CorruptAuthShare I q) →
    (ProgramMulGate p → CorruptAuthTriple I q) →
    (ProgramMulGate p → (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q) →
    (ProgramMulGate p → ZMod q × ZMod q) →
    (Fin size → CorruptAuthShare I q) × (ProgramMulGate p → Fin m → ZMod q × ZMod q)
  | 0, .empty, _, _, _, _ => (Fin.elim0, fun g => g.val.elim0)
  | size + 1, .gate p line, corruptIn, triplesI, msgsCompl, shifts =>
    let prior := evalSimProgram p corruptIn
      (fun g => triplesI ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩)
      (fun g => msgsCompl ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩)
      (fun g => shifts ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩)
    let args : Fin line.op.arity → CorruptAuthShare I q :=
      fun s => Wire.elim corruptIn prior.fst (line.wires s)
    let step := simGate line.op args
      (fun hk => triplesI ⟨Fin.last size, by simpa [Program.lines_gate_last] using hk⟩)
      (fun hk => msgsCompl ⟨Fin.last size, by simpa [Program.lines_gate_last] using hk⟩)
      (fun hk => shifts ⟨Fin.last size, by simpa [Program.lines_gate_last] using hk⟩)
    (Fin.lastCases step.fst prior.fst, fun g => by
      cases hg : g.val using Fin.lastCases with
      | last =>
        have hop : line.op = .mul := by
          simpa [Program.lines_gate_last, hg] using g.property
        exact step.snd hop
      | cast j =>
        have hop : (p.lines j).op = .mul := by
          simpa [Program.lines_gate_castSucc, hg] using g.property
        exact prior.snd ⟨j, hop⟩)

private noncomputable def sampleSimTriple (q m : ℕ) [NeZero q] (I : Finset (Fin m)) :
    ProbComp (CorruptAuthTriple I q) := do
  let aVal ← ProbComp.uniform (I → ZMod q)
  let bVal ← ProbComp.uniform (I → ZMod q)
  let cVal ← ProbComp.uniform (I → ZMod q)
  let aMac ← ProbComp.uniform (I → ZMod q)
  let bMac ← ProbComp.uniform (I → ZMod q)
  let cMac ← ProbComp.uniform (I → ZMod q)
  return ({
    aVal := aVal, bVal := bVal, cVal := cVal, aMac := aMac, bMac := bMac, cMac := cMac })

/-- Online-phase simulator for proper coalition `I`: given ONLY `corruptInputs` (`I`'s shares and
public modifiers) and `publicOutputs`, samples uniform corrupt triple shares and uniform honest
party masked-opening shares `msgsCompl`, and replays `I`'s local share computation without any
access to honest parties' input shares or MAC key `alpha`. -/
noncomputable def spdzOnlineSim {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m))
    (corruptInputs : Fin inCount → CorruptAuthShare I q)
    (publicOutputs : Fin outCount → ZMod q) :
    ProbComp (AuthCircuitOnlineView C I) := do
  let triplesI ← ProbComp.sampleEach (fun (_ : ProgramMulGate C.program) => sampleSimTriple q m I)
  let msgsCompl ← ProbComp.sampleEach
    (fun (_ : ProgramMulGate C.program) =>
      ProbComp.uniform ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q))
  let simRes := evalSimProgram C.program corruptInputs triplesI msgsCompl (fun _ => (0, 0))
  return ({
    corruptTriples := triplesI
    mulMsgs := simRes.snd
    corruptOutputs := fun j => Wire.elim corruptInputs simRes.fst (C.outputs j)
    publicOutputs := publicOutputs })

/-- Pre-opening online-phase trace for coalition `I` (omitting `publicOutputs`), reused by both
passive simulation and active simulation with abort. -/
@[ext] structure AuthCircuitOnlineTrace {q inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {m : ℕ} (I : Finset (Fin m)) where
  /-- Corrupted parties' Beaver triple shares at every multiplication gate. -/
  corruptTriples : ProgramMulGate C.program → CorruptAuthTriple I q
  /-- All parties' honest masked-opening share pairs `(d_{g,j}, e_{g,j})` at every multiplication
  gate (before adding `mulShifts`). -/
  mulMsgs : ProgramMulGate C.program → Fin m → ZMod q × ZMod q
  /-- Corrupted parties' final output shares. -/
  corruptOutputs : Fin outCount → CorruptAuthShare I q

/-- Extract the corrupt online trace from an evaluation `evalAuthCircuitWith` with `mulShifts`. -/
@[expose] def authCircuitOnlineTraceOf {q m inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m))
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q) :
    AuthCircuitOnlineTrace C I :=
  let res := evalAuthCircuitWith C inputs triples mulShifts (fun _ => 0)
  { corruptTriples := fun g => (triples g).restrict I
    mulMsgs := fun g j => ((res.dShares g).valShares j, (res.eShares g).valShares j)
    corruptOutputs := fun j => CorruptAuthShare.ofAuthShare I (res.outputShares j) }

/-- Simulated pre-opening online-phase trace for coalition `I` under additive multiplication shifts
`mulShifts`, depending only on `corruptInputs` and `mulShifts`. -/
noncomputable def spdzOnlineTraceSimWith {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m))
    (corruptInputs : Fin inCount → CorruptAuthShare I q)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q) :
    ProbComp (AuthCircuitOnlineTrace C I) := do
  let triplesI ← ProbComp.sampleEach (fun (_ : ProgramMulGate C.program) => sampleSimTriple q m I)
  let msgsCompl ← ProbComp.sampleEach
    (fun (_ : ProgramMulGate C.program) =>
      ProbComp.uniform ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q))
  let simRes := evalSimProgram C.program corruptInputs triplesI msgsCompl mulShifts
  return ({
    corruptTriples := triplesI
    mulMsgs := simRes.snd
    corruptOutputs := fun j => Wire.elim corruptInputs simRes.fst (C.outputs j) })

private def realProgramState {q m inCount : ℕ} :
    {size : ℕ} → (p : Program (arithSignature (ZMod q)) inCount size) →
    (I : Finset (Fin m)) →
    (Fin inCount → AuthShare q m) →
    (ProgramMulGate p → ZMod q × ZMod q) →
    (ProgramMulGate p → AuthTriple q m) →
    (ProgramMulGate p → CorruptAuthTriple I q) ×
      (ProgramMulGate p → Fin m → ZMod q × ZMod q) ×
      (Fin size → CorruptAuthShare I q)
  | _, p, I, inputs, shifts, triples =>
    let gates := evalAuthProgramWith p inputs triples shifts
    let wires := Wire.elim inputs gates
    let msgs : ProgramMulGate p → Fin m → ZMod q × ZMod q := fun g j =>
      ((wires (mulLeftWire g) - (triples g).a).valShares j,
       (wires (mulRightWire g) - (triples g).b).valShares j)
    (fun g => (triples g).restrict I, msgs, fun k => CorruptAuthShare.ofAuthShare I (gates k))

private noncomputable def simProgramState {q m inCount : ℕ} [NeZero q]
    {size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size)
    (I : Finset (Fin m))
    (corruptInputs : Fin inCount → CorruptAuthShare I q)
    (shifts : ProgramMulGate p → ZMod q × ZMod q) :
    ProbComp ((ProgramMulGate p → CorruptAuthTriple I q) ×
      (ProgramMulGate p → Fin m → ZMod q × ZMod q) ×
      (Fin size → CorruptAuthShare I q)) := do
  let triplesI ← ProbComp.sampleEach (fun (_ : ProgramMulGate p) => sampleSimTriple q m I)
  let msgsCompl ← ProbComp.sampleEach
    (fun (_ : ProgramMulGate p) => ProbComp.uniform ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q))
  let simRes := evalSimProgram p corruptInputs triplesI msgsCompl shifts
  return (triplesI, simRes.snd, simRes.fst)

private theorem pi_sumEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : Type*} [Finite α] (p : PMF α) (e : κ ⊕ Unit ≃ ι) :
    (PMF.pi fun _ : ι => p) =
      (PMF.pi fun _ : κ => p).bind fun fk =>
        p.map fun fx => fun i => Sum.elim fk (fun _ => fx) (e.symm i) := by
  have hunit : (PMF.pi fun _ : Unit => p) = p.map fun fx (_ : Unit) => fx := by
    ext f
    rw [PMF.pi_apply, Fintype.prod_unique, PMF.map_apply, tsum_eq_single (f ())]
    · simp
    · intro x hx
      rw [ite_eq_right]
      intro hfx
      exact hx (congrFun hfx ()).symm
  have h := congrArg (PMF.map fun (ab : (κ → α) × (Unit → α)) i =>
      Sum.elim ab.fst ab.snd (e.symm i)) (PMF.pi_map_sumPiEquivProdPi fun _ : κ ⊕ Unit => p)
  rw [PMF.map_comp, PMF.map_bind] at h
  have hfn : ((fun (ab : (κ → α) × (Unit → α)) i => Sum.elim ab.fst ab.snd (e.symm i)) ∘
      Equiv.sumPiEquivProdPi fun _ : κ ⊕ Unit => α) = fun b i => b (e.symm i) := by
    funext b i
    cases hs : e.symm i <;> simp [hs, Equiv.sumPiEquivProdPi]
  rw [hfn, PMF.pi_map_comp_equiv] at h
  simpa only [hunit, PMF.map_comp, Function.comp_def] using h

private def realTripleAndComplEquiv {q m : ℕ} (I : Finset (Fin m)) (w₀ w₁ : Fin m → ZMod q) :
    ((Fin m → ZMod q) × (Fin m → ZMod q) × (I → ZMod q) × (I → ZMod q) × (I → ZMod q) ×
      (I → ZMod q)) ≃
      (CorruptAuthTriple I q × ((j : (Iᶜ : Finset (Fin m))) → ZMod q × ZMod q)) where
  toFun
    | (aVal, bVal, cI, aMacI, bMacI, cMacI) =>
      (⟨I.restrict aVal, I.restrict bVal, cI, aMacI, bMacI, cMacI⟩,
       fun j => (w₀ j.val - aVal j.val, w₁ j.val - bVal j.val))
  invFun
    | (trI, msgsC) =>
      (fun j => if hj : j ∈ I then trI.aVal ⟨j, hj⟩ else
          w₀ j - (msgsC ⟨j, Finset.mem_compl.mpr hj⟩).fst,
       fun j => if hj : j ∈ I then trI.bVal ⟨j, hj⟩ else
          w₁ j - (msgsC ⟨j, Finset.mem_compl.mpr hj⟩).snd,
       trI.cVal, trI.aMac, trI.bMac, trI.cMac)
  left_inv
    | (aVal, bVal, cI, aMacI, bMacI, cMacI) => by
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · ext j; by_cases hj : j ∈ I <;> simp [hj, Finset.restrict]
      · ext j; by_cases hj : j ∈ I <;> simp [hj, Finset.restrict]
  right_inv
    | (⟨aValI, bValI, cValI, aMacI, bMacI, cMacI⟩, msgsC) => by
      refine Prod.ext (by ext ⟨j, hj⟩ <;> simp [Finset.restrict, hj]) ?_
      ext ⟨j, hj⟩ <;> simp [Finset.mem_compl.mp hj]

private def simTripleUniformEquiv {q m : ℕ} (I : Finset (Fin m)) :
    ((I → ZMod q) × (I → ZMod q) × (I → ZMod q) × (I → ZMod q) × (I → ZMod q) ×
      (I → ZMod q)) ≃ CorruptAuthTriple I q where
  toFun
    | (aVal, bVal, cVal, aMac, bMac, cMac) => ⟨aVal, bVal, cVal, aMac, bMac, cMac⟩
  invFun trI := (trI.aVal, trI.bVal, trI.cVal, trI.aMac, trI.bMac, trI.cMac)
  left_inv | (_, _, _, _, _, _) => rfl
  right_inv | ⟨_, _, _, _, _, _⟩ => rfl

private theorem eval_sampleSimTriple {q m : ℕ} [NeZero q] (I : Finset (Fin m)) :
    ProbComp.eval (sampleSimTriple q m I) = PMF.uniformOfFintype (CorruptAuthTriple I q) := by
  have hbp {α β : Type} (p : PMF α) (f : α → β) :
      p.bind (fun a => PMF.pure (f a)) = p.map f := rfl
  simp only [sampleSimTriple, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  simp_rw [hbp, PMF.uniformOfFintype_bind_map]
  change (PMF.uniformOfFintype _).map (simTripleUniformEquiv I) = _
  exact PMF.uniformOfFintype_map_equiv (simTripleUniformEquiv I)

private theorem bind4_sampleAdditiveShares_restrict {q m : ℕ} [NeZero q] [NeZero m]
    {α : Type} (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    (t₁ t₂ t₃ t₄ : ZMod q)
    (f : (I → ZMod q) → (I → ZMod q) → (I → ZMod q) → (I → ZMod q) → PMF α) :
    (ProbComp.eval (ProbComp.sampleAdditiveShares m t₁)).bind (fun x₁ =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares m t₂)).bind (fun x₂ =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares m t₃)).bind (fun x₃ =>
          (ProbComp.eval (ProbComp.sampleAdditiveShares m t₄)).bind (fun x₄ =>
            f (I.restrict x₁) (I.restrict x₂) (I.restrict x₃) (I.restrict x₄))))) =
    (PMF.uniformOfFintype (I → ZMod q)).bind (fun y₁ =>
      (PMF.uniformOfFintype (I → ZMod q)).bind (fun y₂ =>
        (PMF.uniformOfFintype (I → ZMod q)).bind (fun y₃ =>
          (PMF.uniformOfFintype (I → ZMod q)).bind (fun y₄ => f y₁ y₂ y₃ y₄)))) := by
  have hstep (t : ZMod q) (g : (I → ZMod q) → PMF α) :
      (ProbComp.eval (ProbComp.sampleAdditiveShares m t)).bind (g ∘ I.restrict) =
        (PMF.uniformOfFintype (I → ZMod q)).bind g := by
    rw [← ProbComp.eval_restrict_sampleAdditiveShares I hI t, PMF.bind_map]
  calc
    _ = (ProbComp.eval (ProbComp.sampleAdditiveShares m t₁)).bind (fun x₁ =>
          (ProbComp.eval (ProbComp.sampleAdditiveShares m t₂)).bind (fun x₂ =>
            (ProbComp.eval (ProbComp.sampleAdditiveShares m t₃)).bind (fun x₃ =>
              (PMF.uniformOfFintype (I → ZMod q)).bind
                (f (I.restrict x₁) (I.restrict x₂) (I.restrict x₃))))) := by
        refine congrArg (PMF.bind _) (funext fun x₁ =>
          congrArg (PMF.bind _) (funext fun x₂ =>
            congrArg (PMF.bind _) (funext fun x₃ =>
              hstep t₄ (f (I.restrict x₁) (I.restrict x₂) (I.restrict x₃)))))
    _ = (ProbComp.eval (ProbComp.sampleAdditiveShares m t₁)).bind (fun x₁ =>
          (ProbComp.eval (ProbComp.sampleAdditiveShares m t₂)).bind (fun x₂ =>
            (PMF.uniformOfFintype (I → ZMod q)).bind (fun y₃ =>
              (PMF.uniformOfFintype (I → ZMod q)).bind
                (f (I.restrict x₁) (I.restrict x₂) y₃)))) := by
        refine congrArg (PMF.bind _) (funext fun x₁ =>
          congrArg (PMF.bind _) (funext fun x₂ => hstep t₃ (fun y₃ =>
            (PMF.uniformOfFintype (I → ZMod q)).bind (f (I.restrict x₁) (I.restrict x₂) y₃))))
    _ = (ProbComp.eval (ProbComp.sampleAdditiveShares m t₁)).bind (fun x₁ =>
          (PMF.uniformOfFintype (I → ZMod q)).bind (fun y₂ =>
            (PMF.uniformOfFintype (I → ZMod q)).bind (fun y₃ =>
              (PMF.uniformOfFintype (I → ZMod q)).bind (f (I.restrict x₁) y₂ y₃)))) := by
        refine congrArg (PMF.bind _) (funext fun x₁ => hstep t₂ (fun y₂ =>
          (PMF.uniformOfFintype (I → ZMod q)).bind fun y₃ =>
            (PMF.uniformOfFintype (I → ZMod q)).bind (f (I.restrict x₁) y₂ y₃)))
    _ = _ := hstep t₁ (fun y₁ => (PMF.uniformOfFintype (I → ZMod q)).bind fun y₂ =>
      (PMF.uniformOfFintype (I → ZMod q)).bind fun y₃ =>
        (PMF.uniformOfFintype (I → ZMod q)).bind (f y₁ y₂ y₃))

private theorem map_sampleAuthTriple_eq_sim {q m : ℕ} [NeZero q] [NeZero m]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha : ZMod q)
    (w₀ w₁ : Fin m → ZMod q) :
    (ProbComp.eval (sampleAuthTriple q m alpha)).map (fun tr =>
      (tr.restrict I,
       fun j : (Iᶜ : Finset (Fin m)) => (w₀ j.val - tr.a.valShares j.val,
         w₁ j.val - tr.b.valShares j.val))) =
      (ProbComp.eval (sampleSimTriple q m I)).bind (fun trI =>
        (PMF.uniformOfFintype ((j : (Iᶜ : Finset (Fin m))) → ZMod q × ZMod q)).map
          (fun msgsC => (trI, msgsC))) := by
  classical
  have hbp {α β : Type} (p : PMF α) (f : α → β) :
      p.bind (fun a => PMF.pure (f a)) = p.map f := rfl
  rw [eval_sampleSimTriple, PMF.uniformOfFintype_prod]
  simp only [sampleAuthTriple, AuthTriple.restrict, ProbComp.eval_uniform, pmf_norm]
  have hrest (aVal bVal : Fin m → ZMod q) :=
    bind4_sampleAdditiveShares_restrict I hI
      ((∑ i, aVal i) * ∑ i, bVal i) (alpha * ∑ i, aVal i) (alpha * ∑ i, bVal i)
      (alpha * ((∑ i, aVal i) * ∑ i, bVal i))
      (fun cI aMacI bMacI cMacI => PMF.pure ((⟨I.restrict aVal, I.restrict bVal, cI,
        aMacI, bMacI, cMacI⟩ : CorruptAuthTriple I q),
        fun j : (Iᶜ : Finset (Fin m)) => (w₀ j.val - aVal j.val, w₁ j.val - bVal j.val)))
  simp only [hrest]
  simp_rw [hbp, PMF.uniformOfFintype_bind_map]
  change (PMF.uniformOfFintype _).map (realTripleAndComplEquiv I w₀ w₁) = _
  exact PMF.uniformOfFintype_map_equiv (realTripleAndComplEquiv I w₀ w₁)

private def progMulGateNoMulEquiv {q inCount size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    (line : Line (arithSignature (ZMod q)) inCount size)
    (hne : line.op ≠ .mul) :
    ProgramMulGate p ≃ ProgramMulGate (p.gate line) where
  toFun g := ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩
  invFun g :=
    if hlt : g.val.val < size then
      ⟨⟨g.val.val, hlt⟩, by
        have hg := g.property
        rw [show g.val = (⟨g.val.val, hlt⟩ : Fin size).castSucc from rfl,
          Program.lines_gate_castSucc, Line.mapWires_op] at hg
        exact hg⟩
    else
      have hlast : g.val = Fin.last size := by
        ext; simp only [Fin.val_last]; omega
      absurd (by simpa [Program.lines_gate_last, hlast] using g.property) hne
  left_inv g := by simp [g.val.isLt]
  right_inv g := by
    rcases g with ⟨⟨k, hk⟩, h⟩
    by_cases hlt : k < size
    · simp [hlt]
    · have hlast : (⟨k, hk⟩ : Fin (size + 1)) = Fin.last size := by
        ext; simp only [Fin.val_last]; omega
      exact absurd (by simpa [Program.lines_gate_last, hlast] using h) hne

private def progMulGateMulEquiv {q inCount size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    (line : Line (arithSignature (ZMod q)) inCount size)
    (hmul : line.op = .mul) :
    ProgramMulGate p ⊕ Unit ≃ ProgramMulGate (p.gate line) where
  toFun
    | .inl g => ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩
    | .inr () => ⟨Fin.last size, by simpa [Program.lines_gate_last] using hmul⟩
  invFun g :=
    if hlt : g.val.val < size then
      .inl ⟨⟨g.val.val, hlt⟩, by
        have hg := g.property
        rw [show g.val = (⟨g.val.val, hlt⟩ : Fin size).castSucc from rfl,
          Program.lines_gate_castSucc, Line.mapWires_op] at hg
        exact hg⟩
    else .inr ()
  left_inv
    | .inl g => by simp [g.val.isLt]
    | .inr () => by simp
  right_inv g := by
    rcases g with ⟨⟨k, hk⟩, h⟩
    by_cases hlt : k < size
    · simp [hlt]
    · have hlast : (⟨k, hk⟩ : Fin (size + 1)) = Fin.last size := by
        ext; simp only [Fin.val_last]; omega
      simp [hlt, hlast]

private theorem eval_sampleProgramTriples {q m inCount size : ℕ} [NeZero q]
    (p : Program (arithSignature (ZMod q)) inCount size) (alpha : ZMod q) :
    ProbComp.eval (sampleProgramTriples q m p alpha) =
      PMF.pi fun _ : ProgramMulGate p => ProbComp.eval (sampleAuthTriple q m alpha) :=
  ProbComp.eval_sampleEach _

private theorem delta_eq_zero_of_mem_support_sampleAuthTriple {q m : ℕ} [NeZero q]
    (alpha : ZMod q) {tr : AuthTriple q m}
    (htr : tr ∈ (ProbComp.eval (sampleAuthTriple q m alpha)).support) :
    tr.a.delta = 0 ∧ tr.b.delta = 0 ∧ tr.c.delta = 0 := by
  supp_cases htr [sampleAuthTriple]
  exact ⟨rfl, rfl, rfl⟩

private theorem mulLine_wire_eq {q inCount size : ℕ}
    (l₁ l₂ : Line (arithSignature (ZMod q)) inCount size) (hl : l₁ = l₂)
    (h₁ : l₁.op = .mul) (h₂ : l₂.op = .mul) (i : Fin 2) :
    l₁.wires (Fin.cast (congrArg (arithSignature (ZMod q)).Arity h₁.symm) i) =
      l₂.wires (Fin.cast (congrArg (arithSignature (ZMod q)).Arity h₂.symm) i) := by
  subst hl
  rfl

private theorem mulLeftWire_castSucc {q inCount size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    (line : Line (arithSignature (ZMod q)) inCount size)
    (g : ProgramMulGate p) (hk' : ((p.gate line).lines g.val.castSucc).op = .mul) :
    mulLeftWire (⟨g.val.castSucc, hk'⟩ : ProgramMulGate (p.gate line)) =
      (mulLeftWire g).castSucc :=
  mulLine_wire_eq _ _ (Program.lines_gate_castSucc p line g.val) hk'
    (by simpa [Line.mapWires_op] using g.property) 0

private theorem mulRightWire_castSucc {q inCount size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    (line : Line (arithSignature (ZMod q)) inCount size)
    (g : ProgramMulGate p) (hk' : ((p.gate line).lines g.val.castSucc).op = .mul) :
    mulRightWire (⟨g.val.castSucc, hk'⟩ : ProgramMulGate (p.gate line)) =
      (mulRightWire g).castSucc :=
  mulLine_wire_eq _ _ (Program.lines_gate_castSucc p line g.val) hk'
    (by simpa [Line.mapWires_op] using g.property) 1

private theorem mulLeftWire_last {q inCount size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    (line : Line (arithSignature (ZMod q)) inCount size)
    (hmul : line.op = .mul) (hk' : ((p.gate line).lines (Fin.last size)).op = .mul) :
    mulLeftWire (⟨Fin.last size, hk'⟩ : ProgramMulGate (p.gate line)) =
      (line.wires (Fin.cast (congrArg (arithSignature (ZMod q)).Arity hmul.symm) 0)).castSucc :=
  mulLine_wire_eq _ _ (Program.lines_gate_last p line) hk'
    (by simpa [Line.mapWires_op] using hmul) 0

private theorem mulRightWire_last {q inCount size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    (line : Line (arithSignature (ZMod q)) inCount size)
    (hmul : line.op = .mul) (hk' : ((p.gate line).lines (Fin.last size)).op = .mul) :
    mulRightWire (⟨Fin.last size, hk'⟩ : ProgramMulGate (p.gate line)) =
      (line.wires (Fin.cast (congrArg (arithSignature (ZMod q)).Arity hmul.symm) 1)).castSucc :=
  mulLine_wire_eq _ _ (Program.lines_gate_last p line) hk'
    (by simpa [Line.mapWires_op] using hmul) 1

private theorem evalAuthProgramWith_gate_castSucc {q m inCount size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    (line : Line (arithSignature (ZMod q)) inCount size)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate (p.gate line) → AuthTriple q m)
    (shifts : ProgramMulGate (p.gate line) → ZMod q × ZMod q)
    (w : Wire inCount size) :
    Wire.elim inputs (evalAuthProgramWith (p.gate line) inputs triples shifts) w.castSucc =
      Wire.elim inputs
        (evalAuthProgramWith p inputs
          (fun g => triples ⟨g.val.castSucc,
            by simpa [Program.lines_gate_castSucc] using g.property⟩)
          (fun g => shifts ⟨g.val.castSucc,
            by simpa [Program.lines_gate_castSucc] using g.property⟩))
        w := by
  cases w <;> simp [evalAuthProgramWith]

private theorem ofAuthShare_wire_elim {q m inCount size : ℕ} (I : Finset (Fin m))
    (inputs : Fin inCount → AuthShare q m) (gates : Fin size → AuthShare q m)
    (w : Wire inCount size) :
    CorruptAuthShare.ofAuthShare I (Wire.elim inputs gates w) =
      Wire.elim (fun i => CorruptAuthShare.ofAuthShare I (inputs i))
        (fun k => CorruptAuthShare.ofAuthShare I (gates k)) w := by
  cases w <;> rfl

private def realMsgsCompl {q m inCount size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    (I : Finset (Fin m)) (inputs : Fin inCount → AuthShare q m)
    (shifts : ProgramMulGate p → ZMod q × ZMod q)
    (triples : ProgramMulGate p → AuthTriple q m) :
    ProgramMulGate p → (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q :=
  let wires := Wire.elim inputs (evalAuthProgramWith p inputs triples shifts)
  fun g j => ((wires (mulLeftWire g) - (triples g).a).valShares j.val,
              (wires (mulRightWire g) - (triples g).b).valShares j.val)

private noncomputable def extractSimInputs {q m inCount size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    (I : Finset (Fin m)) (inputs : Fin inCount → AuthShare q m)
    (shifts : ProgramMulGate p → ZMod q × ZMod q)
    (triples : ProgramMulGate p → AuthTriple q m) :
    (ProgramMulGate p → CorruptAuthTriple I q) ×
      (ProgramMulGate p → (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q) :=
  (fun g => (triples g).restrict I, realMsgsCompl p I inputs shifts triples)

private theorem realMsgsCompl_castSucc {q m inCount size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    (line : Line (arithSignature (ZMod q)) inCount size)
    (I : Finset (Fin m)) (inputs : Fin inCount → AuthShare q m)
    (shifts : ProgramMulGate (p.gate line) → ZMod q × ZMod q)
    (triples : ProgramMulGate (p.gate line) → AuthTriple q m)
    (g : ProgramMulGate p) (hg : ((p.gate line).lines g.val.castSucc).op = .mul) :
    realMsgsCompl (p.gate line) I inputs shifts triples ⟨g.val.castSucc, hg⟩ =
      realMsgsCompl p I inputs
        (fun gp => shifts ⟨gp.val.castSucc,
          by simpa [Program.lines_gate_castSucc] using gp.property⟩)
        (fun gp => triples ⟨gp.val.castSucc,
          by simpa [Program.lines_gate_castSucc] using gp.property⟩) g := by
  simp only [realMsgsCompl, mulLeftWire_castSucc, mulRightWire_castSucc,
    evalAuthProgramWith_gate_castSucc]

private theorem realMsgsCompl_last {q m inCount size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    {op : ArithOp (ZMod q)} (wires : Fin op.arity → Wire inCount size)
    (I : Finset (Fin m)) (inputs : Fin inCount → AuthShare q m)
    (shifts : ProgramMulGate (p.gate ⟨op, wires⟩) → ZMod q × ZMod q)
    (triples : ProgramMulGate (p.gate ⟨op, wires⟩) → AuthTriple q m)
    (hop : op = .mul) (hlast : ((p.gate ⟨op, wires⟩).lines (Fin.last size)).op = .mul) :
    realMsgsCompl (p.gate ⟨op, wires⟩) I inputs shifts triples ⟨Fin.last size, hlast⟩ =
      fun j =>
        let wires_p := Wire.elim inputs (evalAuthProgramWith p inputs
          (fun g => triples ⟨g.val.castSucc,
            by simpa [Program.lines_gate_castSucc] using g.property⟩)
          (fun g => shifts ⟨g.val.castSucc,
            by simpa [Program.lines_gate_castSucc] using g.property⟩))
        let trLast := triples ⟨Fin.last size, hlast⟩
        ((wires_p (wires (Fin.cast (by rw [hop]) 0)) - trLast.a).valShares j.val,
         (wires_p (wires (Fin.cast (by rw [hop]) 1)) - trLast.b).valShares j.val) := by
  simp only [realMsgsCompl, mulLeftWire_last p ⟨op, wires⟩ hop hlast,
    mulRightWire_last p ⟨op, wires⟩ hop hlast, evalAuthProgramWith_gate_castSucc]

private theorem simGate_mul_eq_ofAuthShare {q m inCount size : ℕ}
    (I : Finset (Fin m)) (inputs : Fin inCount → AuthShare q m)
    (gates_p : Fin size → AuthShare q m)
    (priorFst : Fin size → CorruptAuthShare I q)
    (hprior : ∀ k, CorruptAuthShare.ofAuthShare I (gates_p k) = priorFst k)
    {op : ArithOp (ZMod q)} (wires : Fin op.arity → Wire inCount size) (hmul : op = .mul)
    (trLast : AuthTriple q m) (shLast : ZMod q × ZMod q)
    (hda : trLast.a.delta = 0) (hdb : trLast.b.delta = 0) (hdc : trLast.c.delta = 0) :
    let corruptIn := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
    let wires_p := Wire.elim inputs gates_p
    let compl : (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q := fun j =>
      ((wires_p (wires (Fin.cast (by rw [hmul]) 0)) - trLast.a).valShares j.val,
       (wires_p (wires (Fin.cast (by rw [hmul]) 1)) - trLast.b).valShares j.val)
    simGate op (fun s => Wire.elim corruptIn priorFst (wires s)) (fun _ => trLast.restrict I)
      (fun _ => compl) (fun _ => shLast) =
      (CorruptAuthShare.ofAuthShare I
        (evalAuthGate op (fun s => wires_p (wires s)) (fun _ => trLast) (fun _ => shLast)),
       fun _ j =>
        ((wires_p (wires (Fin.cast (by rw [hmul]) 0)) - trLast.a).valShares j,
         (wires_p (wires (Fin.cast (by rw [hmul]) 1)) - trLast.b).valShares j)) := by
  subst hmul
  intro corruptIn wires_p compl
  have hwire (s : Fin 2) :
      Wire.elim corruptIn priorFst (wires s) =
        CorruptAuthShare.ofAuthShare I (wires_p (wires s)) := by
    rw [ofAuthShare_wire_elim]
    exact congrArg (Wire.elim corruptIn · (wires s)) (funext hprior).symm
  have hmsgs : (fun j : Fin m =>
      if hj : j ∈ I then
        ((Wire.elim corruptIn priorFst (wires 0)).valShares ⟨j, hj⟩ -
            (trLast.restrict I).aVal ⟨j, hj⟩,
         (Wire.elim corruptIn priorFst (wires 1)).valShares ⟨j, hj⟩ -
            (trLast.restrict I).bVal ⟨j, hj⟩)
      else compl ⟨j, Finset.mem_compl.mpr hj⟩) =
      fun j => ((wires_p (wires 0) - trLast.a).valShares j,
        (wires_p (wires 1) - trLast.b).valShares j) := by
    ext j <;> by_cases hj : j ∈ I <;>
      simp [hj, compl, hwire, CorruptAuthShare.ofAuthShare, AuthTriple.restrict,
        Finset.restrict] <;>
      rfl
  have hsum : (∑ j : Fin m, ((wires_p (wires 0) - trLast.a).valShares j,
      (wires_p (wires 1) - trLast.b).valShares j)) =
      ((wires_p (wires 0) - trLast.a).secret, (wires_p (wires 1) - trLast.b).secret) := by
    ext <;> simp [AuthShare.secret, Prod.fst_sum, Prod.snd_sum]
  have haS : (trLast.restrict I).aShare = CorruptAuthShare.ofAuthShare I trLast.a := by
    ext i <;>
      simp [CorruptAuthTriple.aShare, AuthTriple.restrict, CorruptAuthShare.ofAuthShare, hda]
  have hbS : (trLast.restrict I).bShare = CorruptAuthShare.ofAuthShare I trLast.b := by
    ext i <;>
      simp [CorruptAuthTriple.bShare, AuthTriple.restrict, CorruptAuthShare.ofAuthShare, hdb]
  have hcS : (trLast.restrict I).cShare = CorruptAuthShare.ofAuthShare I trLast.c := by
    ext i <;>
      simp [CorruptAuthTriple.cShare, AuthTriple.restrict, CorruptAuthShare.ofAuthShare, hdc]
  refine Prod.ext ?_ (funext fun _ => hmsgs)
  simp only [simGate, evalAuthGate, hmsgs, hsum, haS, hbS, hcS]
  rfl

private theorem realProgramState_gate_last_wire {q m inCount size : ℕ}
    (I : Finset (Fin m)) (inputs : Fin inCount → AuthShare q m)
    (p : Program (arithSignature (ZMod q)) inCount size)
    (line : Line (arithSignature (ZMod q)) inCount size)
    (shifts : ProgramMulGate (p.gate line) → ZMod q × ZMod q)
    (triples : ProgramMulGate (p.gate line) → AuthTriple q m)
    (hdelta : ∀ g, (triples g).a.delta = 0 ∧ (triples g).b.delta = 0 ∧ (triples g).c.delta = 0)
    (hprior_k : ∀ k : Fin size,
      CorruptAuthShare.ofAuthShare I
          (evalAuthProgramWith p inputs
            (fun g => triples ⟨g.val.castSucc,
              by simpa [Program.lines_gate_castSucc] using g.property⟩)
            (fun g => shifts ⟨g.val.castSucc,
              by simpa [Program.lines_gate_castSucc] using g.property⟩) k) =
        (evalSimProgram p (fun i => CorruptAuthShare.ofAuthShare I (inputs i))
          (fun g => (triples ⟨g.val.castSucc,
            by simpa [Program.lines_gate_castSucc] using g.property⟩).restrict I)
          (realMsgsCompl p I inputs
            (fun g => shifts ⟨g.val.castSucc,
              by simpa [Program.lines_gate_castSucc] using g.property⟩)
            (fun g => triples ⟨g.val.castSucc,
              by simpa [Program.lines_gate_castSucc] using g.property⟩))
          (fun g => shifts ⟨g.val.castSucc,
            by simpa [Program.lines_gate_castSucc] using g.property⟩)).fst k) :
    CorruptAuthShare.ofAuthShare I
        (evalAuthGate line.op
          (fun s => Wire.elim inputs
            (evalAuthProgramWith p inputs
              (fun g => triples ⟨g.val.castSucc,
                by simpa [Program.lines_gate_castSucc] using g.property⟩)
              (fun g => shifts ⟨g.val.castSucc,
                by simpa [Program.lines_gate_castSucc] using g.property⟩))
            (line.wires s))
          (fun h => triples ⟨Fin.last size, by simpa [Program.lines_gate_last] using h⟩)
          (fun h => shifts ⟨Fin.last size, by simpa [Program.lines_gate_last] using h⟩)) =
      (simGate line.op
        (fun s => Wire.elim (fun i => CorruptAuthShare.ofAuthShare I (inputs i))
          (evalSimProgram p (fun i => CorruptAuthShare.ofAuthShare I (inputs i))
            (fun g => (triples ⟨g.val.castSucc,
              by simpa [Program.lines_gate_castSucc] using g.property⟩).restrict I)
            (realMsgsCompl p I inputs
              (fun g => shifts ⟨g.val.castSucc,
                by simpa [Program.lines_gate_castSucc] using g.property⟩)
              (fun g => triples ⟨g.val.castSucc,
                by simpa [Program.lines_gate_castSucc] using g.property⟩))
            (fun g => shifts ⟨g.val.castSucc,
              by simpa [Program.lines_gate_castSucc] using g.property⟩)).fst
          (line.wires s))
        (fun h =>
          (triples ⟨Fin.last size, by simpa [Program.lines_gate_last] using h⟩).restrict I)
        (fun h => realMsgsCompl (p.gate line) I inputs shifts triples
          ⟨Fin.last size, by simpa [Program.lines_gate_last] using h⟩)
        (fun h => shifts ⟨Fin.last size, by simpa [Program.lines_gate_last] using h⟩)).fst := by
  let triples_p : ProgramMulGate p → AuthTriple q m :=
    fun g => triples ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩
  let shifts_p : ProgramMulGate p → ZMod q × ZMod q :=
    fun g => shifts ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩
  rcases line with ⟨op, wires⟩
  cases op with
  | const c => simp [evalAuthGate, simGate, CorruptAuthShare.ofAuthShare_constShare]
  | add =>
    have hadd (a b : AuthShare q m) :
        CorruptAuthShare.ofAuthShare I (a + b) =
          (CorruptAuthShare.ofAuthShare I a).add (CorruptAuthShare.ofAuthShare I b) := rfl
    simp only [evalAuthGate, simGate]
    rw [hadd, ofAuthShare_wire_elim, ofAuthShare_wire_elim, funext hprior_k]
  | mul =>
    have hlast : ((p.gate ⟨.mul, wires⟩).lines (Fin.last size)).op = .mul := by
      simp [Program.lines_gate_last]
    have hd := hdelta ⟨Fin.last size, hlast⟩
    have hstep := simGate_mul_eq_ofAuthShare I inputs
      (evalAuthProgramWith p inputs triples_p shifts_p) _ hprior_k wires rfl
      (triples ⟨Fin.last size, hlast⟩) (shifts ⟨Fin.last size, hlast⟩)
      hd.left hd.right.left hd.right.right
    dsimp only
    simp only [realMsgsCompl_last p wires I inputs shifts triples rfl]
    exact (congrArg Prod.fst hstep).symm

private theorem realProgramState_eq_evalSimProgram {q m inCount : ℕ}
    (I : Finset (Fin m)) (inputs : Fin inCount → AuthShare q m) :
    ∀ {size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size)
      (shifts : ProgramMulGate p → ZMod q × ZMod q)
      (triples : ProgramMulGate p → AuthTriple q m),
      (∀ g, (triples g).a.delta = 0 ∧ (triples g).b.delta = 0 ∧ (triples g).c.delta = 0) →
      realProgramState p I inputs shifts triples =
        let triplesI := fun g => (triples g).restrict I
        let simRes := evalSimProgram p (fun i => CorruptAuthShare.ofAuthShare I (inputs i))
          triplesI (realMsgsCompl p I inputs shifts triples) shifts
        (triplesI, simRes.snd, simRes.fst)
  | 0, .empty, _, _, _ =>
    Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  | size + 1, .gate p line, shifts, triples, hdelta => by
    let triples_p : ProgramMulGate p → AuthTriple q m :=
      fun g => triples ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩
    let shifts_p : ProgramMulGate p → ZMod q × ZMod q :=
      fun g => shifts ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩
    have ih := realProgramState_eq_evalSimProgram I inputs p shifts_p triples_p
      (fun g => hdelta ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩)
    have hprior_k : ∀ k : Fin size,
        CorruptAuthShare.ofAuthShare I
            (evalAuthProgramWith p inputs triples_p shifts_p k) =
          (evalSimProgram p (fun i => CorruptAuthShare.ofAuthShare I (inputs i))
            (fun g => (triples_p g).restrict I)
            (realMsgsCompl p I inputs shifts_p triples_p) shifts_p).fst k :=
      fun k => congrFun (congrArg (fun x => x.snd.snd) ih) k
    have hprior_msgs := congrArg (fun x => x.snd.fst) ih
    simp only [realProgramState, evalSimProgram]
    have hcastCompl :
        (fun g : ProgramMulGate p => realMsgsCompl (p.gate line) I inputs shifts triples
          ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩) =
          realMsgsCompl p I inputs shifts_p triples_p :=
      funext fun g => realMsgsCompl_castSucc p line I inputs shifts triples g _
    rw [hcastCompl]
    refine Prod.ext rfl (Prod.ext (funext fun g => ?_) (funext fun k => ?_))
    · rcases g with ⟨kg, hkg⟩
      cases kg using Fin.lastCases with
      | last =>
        rcases line with ⟨op, wires⟩
        have hop : op = .mul := by simpa [Program.lines_gate_last] using hkg
        have hd := hdelta ⟨Fin.last size, hkg⟩
        have hstep := simGate_mul_eq_ofAuthShare I inputs
          (evalAuthProgramWith p inputs triples_p shifts_p) _ hprior_k wires hop
          (triples ⟨Fin.last size, hkg⟩) (shifts ⟨Fin.last size, hkg⟩)
          hd.left hd.right.left hd.right.right
        have hml := mulLeftWire_last p ⟨op, wires⟩ hop hkg
        have hmr := mulRightWire_last p ⟨op, wires⟩ hop hkg
        simp only [Fin.lastCases_last, hml, hmr, evalAuthProgramWith_gate_castSucc,
          realMsgsCompl_last p wires I inputs shifts triples hop]
        exact (congrFun (congrArg Prod.snd hstep) _).symm
      | cast j =>
        have hpj : (p.lines j).op = .mul := by simpa [Program.lines_gate_castSucc] using hkg
        have hml := mulLeftWire_castSucc p line ⟨j, hpj⟩ hkg
        have hmr := mulRightWire_castSucc p line ⟨j, hpj⟩ hkg
        simp only [Fin.lastCases_castSucc, hml, hmr, evalAuthProgramWith_gate_castSucc]
        exact congrFun hprior_msgs ⟨j, hpj⟩
    · cases k using Fin.lastCases with
      | last =>
        simp only [evalAuthProgramWith, Fin.lastCases_last]
        exact realProgramState_gate_last_wire I inputs p line shifts triples hdelta hprior_k
      | cast j =>
        simp only [evalAuthProgramWith, Fin.lastCases_castSucc]
        exact hprior_k j

private theorem pi_isEmpty {ι α : Type*} [Fintype ι] [IsEmpty ι] [Finite α] (d : PMF α) :
    (PMF.pi fun _ : ι => d) = PMF.pure isEmptyElim := by
  ext f
  have hf : f = isEmptyElim := Subsingleton.elim _ _
  subst hf
  simp [PMF.pi_apply]

private theorem eval_extractSimInputs_noMul_step {q m inCount size : ℕ} [NeZero q]
    (I : Finset (Fin m)) (alpha : ZMod q) (inputs : Fin inCount → AuthShare q m)
    (p : Program (arithSignature (ZMod q)) inCount size)
    (line : Line (arithSignature (ZMod q)) inCount size) (hmul : line.op ≠ .mul)
    (shifts : ProgramMulGate (p.gate line) → ZMod q × ZMod q)
    (ih : (ProbComp.eval (sampleProgramTriples q m p alpha)).map
        (extractSimInputs p I inputs
          (fun g => shifts ⟨g.val.castSucc,
            by simpa [Program.lines_gate_castSucc] using g.property⟩)) =
      (PMF.pi fun _ : ProgramMulGate p => ProbComp.eval (sampleSimTriple q m I)).bind
        fun triplesI =>
        (PMF.pi fun _ : ProgramMulGate p =>
          PMF.uniformOfFintype ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)).map
          fun msgsCompl => (triplesI, msgsCompl)) :
    (ProbComp.eval (sampleProgramTriples q m (p.gate line) alpha)).map
        (extractSimInputs (p.gate line) I inputs shifts) =
      (PMF.pi fun _ : ProgramMulGate (p.gate line) =>
        ProbComp.eval (sampleSimTriple q m I)).bind fun triplesI =>
        (PMF.pi fun _ : ProgramMulGate (p.gate line) =>
          PMF.uniformOfFintype ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)).map
          fun msgsCompl => (triplesI, msgsCompl) := by
  let e := progMulGateNoMulEquiv p line hmul
  rw [eval_sampleProgramTriples, ← PMF.pi_map_comp_equiv _ e.symm, PMF.map_comp]
  have hlift : (extractSimInputs (p.gate line) I inputs shifts ∘ fun b g => b (e.symm g)) =
      (fun (a, b) => (a ∘ e.symm, b ∘ e.symm)) ∘
        extractSimInputs p I inputs
          (fun g => shifts ⟨g.val.castSucc,
            by simpa [Program.lines_gate_castSucc] using g.property⟩) := by
    funext triples_p
    refine Prod.ext rfl (funext fun g => ?_)
    obtain ⟨gp, rfl⟩ := e.surjective g
    simp only [Function.comp_apply, extractSimInputs, e.symm_apply_apply]
    change realMsgsCompl (p.gate line) I inputs shifts (fun g' => triples_p (e.symm g'))
        ⟨gp.val.castSucc, _⟩ = _
    rw [realMsgsCompl_castSucc]
    congr 1
    funext gp'
    exact congrArg triples_p (e.symm_apply_apply gp')
  rw [hlift, ← PMF.map_comp, ← eval_sampleProgramTriples p alpha, ih, PMF.map_bind]
  rw [← PMF.pi_map_comp_equiv (ProbComp.eval (sampleSimTriple q m I)) e.symm, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun triplesI => ?_)
  rw [← PMF.pi_map_comp_equiv
    (PMF.uniformOfFintype ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)) e.symm]
  simp only [PMF.map_comp, Function.comp_def]

private theorem extractSimInputs_mul_elim {q m inCount size : ℕ}
    (I : Finset (Fin m)) (p : Program (arithSignature (ZMod q)) inCount size)
    (line : Line (arithSignature (ZMod q)) inCount size) (hmul : line.op = .mul)
    (inputs : Fin inCount → AuthShare q m)
    (shifts : ProgramMulGate (p.gate line) → ZMod q × ZMod q)
    (triples_p : ProgramMulGate p → AuthTriple q m)
    (tr_last : AuthTriple q m) :
    let e := progMulGateMulEquiv p line hmul
    let shifts_p : ProgramMulGate p → ZMod q × ZMod q :=
      fun g => shifts ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩
    let wires_p := Wire.elim inputs (evalAuthProgramWith p inputs triples_p shifts_p)
    let w₀ : Fin m → ZMod q := (wires_p (line.wires (Fin.cast (by rw [hmul]) 0))).valShares
    let w₁ : Fin m → ZMod q := (wires_p (line.wires (Fin.cast (by rw [hmul]) 1))).valShares
    extractSimInputs (p.gate line) I inputs shifts
        (fun g => Sum.elim triples_p (fun _ => tr_last) (e.symm g)) =
      (fun g => Sum.elim (extractSimInputs p I inputs shifts_p triples_p).fst
          (fun _ => tr_last.restrict I) (e.symm g),
       fun g => Sum.elim (extractSimInputs p I inputs shifts_p triples_p).snd
          (fun _ j => (w₀ j.val - tr_last.a.valShares j.val,
            w₁ j.val - tr_last.b.valShares j.val)) (e.symm g)) := by
  let e := progMulGateMulEquiv p line hmul
  let triples' := fun g => Sum.elim triples_p (fun _ => tr_last) (e.symm g)
  have hsub : (fun g : ProgramMulGate p => triples' ⟨g.val.castSucc,
      by simpa [Program.lines_gate_castSucc] using g.property⟩) = triples_p := by
    funext gp
    exact congrArg (Sum.elim triples_p (fun _ => tr_last)) (e.symm_apply_apply (.inl gp))
  refine Prod.ext (funext fun g => ?_) (funext fun g => ?_)
  · dsimp only [e, triples', extractSimInputs]
    cases (progMulGateMulEquiv p line hmul).symm g <;> rfl
  · cases hg : e.symm g with
    | inl gp =>
      obtain rfl := e.symm_apply_eq.mp hg
      simp only [e, Equiv.symm_apply_apply, Sum.elim_inl]
      change realMsgsCompl (p.gate line) I inputs shifts triples' ⟨gp.val.castSucc, _⟩ = _
      rw [realMsgsCompl_castSucc, hsub]
      rfl
    | inr u =>
      cases u
      obtain rfl := e.symm_apply_eq.mp hg
      have hml := mulLeftWire_last p line hmul (e (.inr ())).property
      have hmr := mulRightWire_last p line hmul (e (.inr ())).property
      have htr : triples' (e (.inr ())) = tr_last :=
        congrArg (Sum.elim triples_p (fun _ => tr_last)) (e.symm_apply_apply (.inr ()))
      have he : e (.inr ()) = ⟨Fin.last size, (e (.inr ())).property⟩ := rfl
      simp only [e, Equiv.symm_apply_apply, Sum.elim_inr]
      change (fun (j : (Iᶜ : Finset (Fin m))) =>
          ((Wire.elim inputs
              (evalAuthProgramWith (p.gate line) inputs triples' shifts)
              (mulLeftWire (e (.inr ()))) - (triples' (e (.inr ()))).a).valShares j.val,
           (Wire.elim inputs
              (evalAuthProgramWith (p.gate line) inputs triples' shifts)
              (mulRightWire (e (.inr ()))) - (triples' (e (.inr ()))).b).valShares j.val)) = _
      rw [htr, he, hml, hmr, evalAuthProgramWith_gate_castSucc,
        evalAuthProgramWith_gate_castSucc, hsub]
      rfl

private theorem eval_extractSimInputs_mul_step {q m inCount size : ℕ} [NeZero q] [NeZero m]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m)
    (p : Program (arithSignature (ZMod q)) inCount size)
    (line : Line (arithSignature (ZMod q)) inCount size) (hmul : line.op = .mul)
    (shifts : ProgramMulGate (p.gate line) → ZMod q × ZMod q)
    (ih : (ProbComp.eval (sampleProgramTriples q m p alpha)).map
        (extractSimInputs p I inputs
          (fun g => shifts ⟨g.val.castSucc,
            by simpa [Program.lines_gate_castSucc] using g.property⟩)) =
      (PMF.pi fun _ : ProgramMulGate p => ProbComp.eval (sampleSimTriple q m I)).bind
        fun triplesI =>
        (PMF.pi fun _ : ProgramMulGate p =>
          PMF.uniformOfFintype ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)).map
          fun msgsCompl => (triplesI, msgsCompl)) :
    (ProbComp.eval (sampleProgramTriples q m (p.gate line) alpha)).map
        (extractSimInputs (p.gate line) I inputs shifts) =
      (PMF.pi fun _ : ProgramMulGate (p.gate line) =>
        ProbComp.eval (sampleSimTriple q m I)).bind fun triplesI =>
        (PMF.pi fun _ : ProgramMulGate (p.gate line) =>
          PMF.uniformOfFintype ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)).map
          fun msgsCompl => (triplesI, msgsCompl) := by
  let e := progMulGateMulEquiv p line hmul
  let shifts_p : ProgramMulGate p → ZMod q × ZMod q :=
    fun g => shifts ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩
  let combinePair (st : (ProgramMulGate p → CorruptAuthTriple I q) ×
      (ProgramMulGate p → (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q))
      (last : CorruptAuthTriple I q × ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)) :
      (ProgramMulGate (p.gate line) → CorruptAuthTriple I q) ×
        (ProgramMulGate (p.gate line) → (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q) :=
    (fun g => Sum.elim st.fst (fun _ => last.fst) (e.symm g),
     fun g => Sum.elim st.snd (fun _ => last.snd) (e.symm g))
  rw [eval_sampleProgramTriples, pi_sumEquiv _ e, PMF.map_bind,
    ← eval_sampleProgramTriples p alpha]
  simp_rw [PMF.map_comp, Function.comp_def]
  have hinner : (fun triples_p => (ProbComp.eval (sampleAuthTriple q m alpha)).map fun tr_last =>
      extractSimInputs (p.gate line) I inputs shifts
        (fun g => Sum.elim triples_p (fun _ => tr_last) (e.symm g))) =
      fun triples_p =>
        (ProbComp.eval (sampleSimTriple q m I)).bind fun trI_last =>
          (PMF.uniformOfFintype ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)).map fun msgsC_last =>
            combinePair (extractSimInputs p I inputs shifts_p triples_p)
              (trI_last, msgsC_last) := by
    funext triples_p
    let wires_p := Wire.elim inputs (evalAuthProgramWith p inputs triples_p shifts_p)
    let w₀ : Fin m → ZMod q := (wires_p (line.wires (Fin.cast (by rw [hmul]) 0))).valShares
    let w₁ : Fin m → ZMod q := (wires_p (line.wires (Fin.cast (by rw [hmul]) 1))).valShares
    have hfn : (fun tr_last => extractSimInputs (p.gate line) I inputs shifts
        (fun g => Sum.elim triples_p (fun _ => tr_last) (e.symm g))) =
        combinePair (extractSimInputs p I inputs shifts_p triples_p) ∘ fun tr =>
          (tr.restrict I, fun j => (w₀ j.val - tr.a.valShares j.val,
            w₁ j.val - tr.b.valShares j.val)) :=
      funext fun tr => extractSimInputs_mul_elim I p line hmul inputs shifts triples_p tr
    rw [hfn]
    simpa only [PMF.map_comp, PMF.map_bind, Function.comp_def] using
      congrArg (PMF.map (combinePair (extractSimInputs p I inputs shifts_p triples_p)))
        (map_sampleAuthTriple_eq_sim I hI alpha w₀ w₁)
  rw [hinner]
  change ((ProbComp.eval (sampleProgramTriples q m p alpha)).bind
      ((fun st => (ProbComp.eval (sampleSimTriple q m I)).bind fun trI_last =>
        (PMF.uniformOfFintype ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)).map fun msgsC_last =>
          combinePair st (trI_last, msgsC_last)) ∘
        extractSimInputs p I inputs shifts_p)) = _
  rw [← PMF.bind_map, ih, pi_sumEquiv (ProbComp.eval (sampleSimTriple q m I)) e]
  simp_rw [pi_sumEquiv (PMF.uniformOfFintype ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)) e]
  simp only [pmf_norm, combinePair]
  pmf_swap

private theorem eval_extractSimInputs_eq {q m inCount : ℕ} [NeZero q] [NeZero m]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m) :
    ∀ {size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size)
      (shifts : ProgramMulGate p → ZMod q × ZMod q),
      (ProbComp.eval (sampleProgramTriples q m p alpha)).map
          (extractSimInputs p I inputs shifts) =
        (PMF.pi fun _ : ProgramMulGate p => ProbComp.eval (sampleSimTriple q m I)).bind
          fun triplesI =>
          (PMF.pi fun _ : ProgramMulGate p =>
            PMF.uniformOfFintype ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)).map
            fun msgsCompl => (triplesI, msgsCompl)
  | 0, .empty, _ => by
    have hempty : IsEmpty (ProgramMulGate (Program.empty :
        Program (arithSignature (ZMod q)) inCount 0)) :=
      ⟨fun g => g.val.elim0⟩
    simp only [sampleProgramTriples, ProbComp.eval_sampleEach, pi_isEmpty, PMF.pure_map,
      PMF.pure_bind]
    exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  | _ + 1, .gate p line, shifts => by
    have ih := eval_extractSimInputs_eq I hI alpha inputs p
      (fun g => shifts ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩)
    by_cases hmul : line.op = .mul
    · exact eval_extractSimInputs_mul_step I hI alpha inputs p line hmul shifts ih
    · exact eval_extractSimInputs_noMul_step I alpha inputs p line hmul shifts ih

private theorem eval_realProgramState_eq_sim {q m inCount : ℕ} [NeZero q] [NeZero m]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m) {size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    (shifts : ProgramMulGate p → ZMod q × ZMod q) :
    (ProbComp.eval (sampleProgramTriples q m p alpha)).map
        (realProgramState p I inputs shifts) =
      ProbComp.eval (simProgramState p I
        (fun i => CorruptAuthShare.ofAuthShare I (inputs i)) shifts) := by
  let corruptIn := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
  let evalSimPair := fun (pair : (ProgramMulGate p → CorruptAuthTriple I q) ×
      (ProgramMulGate p → (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)) =>
    let simRes := evalSimProgram p corruptIn pair.fst pair.snd shifts
    (pair.fst, simRes.snd, simRes.fst)
  have hcongr :
      (ProbComp.eval (sampleProgramTriples q m p alpha)).map
          (realProgramState p I inputs shifts) =
      ((ProbComp.eval (sampleProgramTriples q m p alpha)).map
        (extractSimInputs p I inputs shifts)).map evalSimPair := by
    rw [PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun triples htriples => ?_
    simp only [sampleProgramTriples, ProbComp.eval_sampleEach, PMF.mem_support_pi_iff] at htriples
    exact realProgramState_eq_evalSimProgram I inputs p shifts triples
      fun g => delta_eq_zero_of_mem_support_sampleAuthTriple alpha (htriples g)
  rw [hcongr, eval_extractSimInputs_eq I hI alpha inputs p shifts]
  simp only [simProgramState, ProbComp.eval_bind, ProbComp.eval_sampleEach, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rfl

/-- Exact simulation of the pre-opening online trace `authCircuitOnlineTraceOf` for arbitrary
static additive multiplication shifts `mulShifts` and any proper coalition `I ≠ Finset.univ`. -/
theorem map_authCircuitOnlineTraceOf_eq_simWith {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q) :
    (ProbComp.eval (sampleCircuitTriples q m C alpha)).map
        (fun triples => authCircuitOnlineTraceOf C I inputs triples mulShifts) =
      ProbComp.eval (spdzOnlineTraceSimWith C I
        (fun i => CorruptAuthShare.ofAuthShare I (inputs i)) mulShifts) := by
  have : NeZero m := Fin.neZero_of_ne_univ hI
  let corruptIn := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
  let project (st : (ProgramMulGate C.program → CorruptAuthTriple I q) ×
        (ProgramMulGate C.program → Fin m → ZMod q × ZMod q) ×
        (Fin C.size → CorruptAuthShare I q)) : AuthCircuitOnlineTrace C I :=
    { corruptTriples := st.fst
      mulMsgs := st.snd.fst
      corruptOutputs := fun j => Wire.elim corruptIn st.snd.snd (C.outputs j) }
  have hreal : (fun triples => authCircuitOnlineTraceOf C I inputs triples mulShifts) =
      project ∘ realProgramState C.program I inputs mulShifts := by
    funext triples
    refine AuthCircuitOnlineTrace.ext rfl rfl (funext fun j => ?_)
    dsimp only [project, authCircuitOnlineTraceOf, realProgramState, evalAuthCircuitWith,
      Function.comp_apply]
    cases C.outputs j <;> rfl
  have hsim : ProbComp.eval (spdzOnlineTraceSimWith C I corruptIn mulShifts) =
      (ProbComp.eval (simProgramState C.program I corruptIn mulShifts)).map project := by
    simp only [spdzOnlineTraceSimWith, simProgramState, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]
    rfl
  rw [hreal, ← PMF.map_comp, hsim, sampleCircuitTriples,
    eval_realProgramState_eq_sim I hI alpha inputs C.program mulShifts]

/-- **Exact proper-coalition passive online-phase simulation (`eval_spdzOnlineReal_eq_sim`):**
for any arithmetic circuit `C`, any proper coalition `I ≠ Finset.univ` (`[NeZero m]`), any MAC
key `alpha`, and any input shares `inputs`, the real honest-opening online joint distribution
over `AuthCircuitOnlineView C I` (`corruptTriples`, all `m` parties' multiplication-mask shares
`mulMsgs`, `corruptOutputs`, and `publicOutputs`) equals the simulator `spdzOnlineSim` running
ONLY on corrupt input shares and `C.eval (arithInterpretation (ZMod q)) trueInputs`. -/
theorem eval_spdzOnlineReal_eq_sim {q m inCount outCount : ℕ} [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m) :
    ProbComp.eval (spdzOnlineReal C I alpha inputs) =
      ProbComp.eval (spdzOnlineSim C I (fun i => CorruptAuthShare.ofAuthShare I (inputs i))
        (C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret))) := by
  let corruptIn := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
  let publicOut := C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret)
  let projectView (st : (ProgramMulGate C.program → CorruptAuthTriple I q) ×
        (ProgramMulGate C.program → Fin m → ZMod q × ZMod q) ×
        (Fin C.size → CorruptAuthShare I q)) : AuthCircuitOnlineView C I :=
    { corruptTriples := st.fst
      mulMsgs := st.snd.fst
      corruptOutputs := fun j => Wire.elim corruptIn st.snd.snd (C.outputs j)
      publicOutputs := publicOut }
  have hreal :
      ProbComp.eval (spdzOnlineReal C I alpha inputs) =
        ((ProbComp.eval (sampleProgramTriples q m C.program alpha)).map
          (realProgramState C.program I inputs (fun _ => (0, 0)))).map projectView := by
    simp only [spdzOnlineReal, sampleCircuitTriples, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun triples htriples => ?_
    have htr : ∀ g, (triples g).Valid alpha := by
      intro g
      simp only [sampleProgramTriples, ProbComp.eval_sampleEach, PMF.mem_support_pi_iff] at htriples
      exact mem_support_sampleAuthTriple_valid alpha (htriples g)
    have hsec := evalAuthCircuit_secret C inputs triples (fun g => (htr g).right.right.right)
    refine AuthCircuitOnlineView.ext rfl rfl ?_ ?_
    · funext j
      dsimp only [projectView, realProgramState, evalAuthCircuit, evalAuthCircuitWith,
        Function.comp_apply]
      cases C.outputs j <;> rfl
    · funext j
      exact hsec.right.right.left j
  have hsim :
      ProbComp.eval (spdzOnlineSim C I corruptIn publicOut) =
        (ProbComp.eval (simProgramState C.program I corruptIn (fun _ => (0, 0)))).map
          projectView := by
    simp only [spdzOnlineSim, simProgramState, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]
    rfl
  rw [hreal, hsim, eval_realProgramState_eq_sim I hI alpha inputs C.program (fun _ => (0, 0))]

private theorem eval_sumCompl_uniform {q m : ℕ} [NeZero q] [NeZero m] :
    (PMF.uniformOfFintype (((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) → ZMod q × ZMod q)).map
        (fun (f : ((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) → ZMod q × ZMod q) =>
          ∑ j : Fin m, f ⟨j, Finset.mem_compl.mpr (Finset.notMem_empty j)⟩) =
      PMF.uniformOfFintype (ZMod q × ZMod q) := by
  let idxEquiv : Fin m ≃ ((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) :=
    { toFun := fun j => ⟨j, Finset.mem_compl.mpr (Finset.notMem_empty j)⟩
      invFun := fun i => i.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hfn : (fun f : ((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) → ZMod q × ZMod q =>
      ∑ j : Fin m, f ⟨j, Finset.mem_compl.mpr (Finset.notMem_empty j)⟩) =
      fun f => ∑ i ∈ Finset.univ, f i :=
    funext fun f => Fintype.sum_equiv idxEquiv _ f fun _ => rfl
  rw [hfn]
  exact PMF.uniformOfFintype_map_sum Finset.univ ⟨idxEquiv 0, Finset.mem_univ _⟩

private theorem evalSimProgram_snd_of_notMem {q m inCount : ℕ} (I : Finset (Fin m)) :
    ∀ {size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size)
      (corruptIn : Fin inCount → CorruptAuthShare I q)
      (triplesI : ProgramMulGate p → CorruptAuthTriple I q)
      (msgsCompl : ProgramMulGate p → (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)
      (shifts : ProgramMulGate p → ZMod q × ZMod q)
      (g : ProgramMulGate p) {j : Fin m} (hj : j ∉ I),
      (evalSimProgram p corruptIn triplesI msgsCompl shifts).snd g j =
        msgsCompl g ⟨j, Finset.mem_compl.mpr hj⟩
  | 0, .empty, _, _, _, _, g, _, _ => g.val.elim0
  | _ + 1, .gate p line, corruptIn, triplesI, msgsCompl, shifts, ⟨k, hk⟩, j, hj => by
    cases k using Fin.lastCases with
    | last =>
      rcases line with ⟨op, wires⟩
      cases op with
      | const _ => simp [Program.lines_gate_last] at hk
      | add => simp [Program.lines_gate_last] at hk
      | mul => simp [evalSimProgram, Fin.lastCases_last, simGate, hj]
    | cast j' =>
      have hpj : (p.lines j').op = .mul := by simpa [Program.lines_gate_castSucc] using hk
      simpa only [evalSimProgram, Fin.lastCases_castSucc] using
        evalSimProgram_snd_of_notMem I p corruptIn
          (fun g => triplesI ⟨g.val.castSucc,
            by simpa [Program.lines_gate_castSucc] using g.property⟩)
          (fun g => msgsCompl ⟨g.val.castSucc,
            by simpa [Program.lines_gate_castSucc] using g.property⟩)
          (fun g => shifts ⟨g.val.castSucc,
            by simpa [Program.lines_gate_castSucc] using g.property⟩)
          ⟨j', hpj⟩ hj

/-- **Uniformity & input-independence of all `k` opened Beaver mask pairs `(ε_g, ρ_g)`:**
when `triples ← sampleCircuitTriples q m C alpha`, the full vector of all opened mask pairs
`openedMasks : ProgramMulGate C.program → ZMod q × ZMod q` is distributed **exactly uniformly**
on `(ProgramMulGate C.program → ZMod q × ZMod q)`, completely independent of `inputs`, `alpha`,
and all intermediate circuit wires. -/
theorem eval_openedMasks_eq_uniform {q m inCount outCount : ℕ} [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (alpha : ZMod q) (inputs : Fin inCount → AuthShare q m) :
    (ProbComp.eval (do
      let triples ← sampleCircuitTriples q m C alpha
      return (evalAuthCircuit C inputs triples).openedMasks)) =
      PMF.uniformOfFintype (ProgramMulGate C.program → ZMod q × ZMod q) := by
  have hI : (∅ : Finset (Fin m)) ≠ Finset.univ := fun h =>
    Finset.notMem_empty 0 (h.symm ▸ Finset.mem_univ (0 : Fin m))
  have hreal := congrArg (PMF.map fun (v : AuthCircuitOnlineView C ∅) =>
      fun g => ∑ j : Fin m, v.mulMsgs g j)
    (eval_spdzOnlineReal_eq_sim C ∅ hI alpha inputs)
  have hlhs :
      (ProbComp.eval (spdzOnlineReal C ∅ alpha inputs)).map
          (fun v => fun g => ∑ j : Fin m, v.mulMsgs g j) =
        ProbComp.eval (do
          let triples ← sampleCircuitTriples q m C alpha
          return (evalAuthCircuit C inputs triples).openedMasks) := by
    rw [spdzOnlineReal, sampleCircuitTriples, ProbComp.eval_bind, PMF.map_bind]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_map]
    refine congrArg (PMF.map · (ProbComp.eval (sampleProgramTriples q m C.program alpha)))
      (funext fun triples => funext fun g => ?_)
    ext <;> simp [evalAuthCircuit, evalAuthCircuitWith, AuthShare.secret, Prod.fst_sum,
      Prod.snd_sum]
  have hrhs :
      (ProbComp.eval (spdzOnlineSim C ∅ (fun i => CorruptAuthShare.ofAuthShare ∅ (inputs i))
          (C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret)))).map
          (fun v => fun g => ∑ j : Fin m, v.mulMsgs g j) =
        PMF.uniformOfFintype (ProgramMulGate C.program → ZMod q × ZMod q) := by
    simp only [spdzOnlineSim, ProbComp.eval_bind, ProbComp.eval_sampleEach, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map]
    have hconst : ∀ (triplesI : ProgramMulGate C.program →
          CorruptAuthTriple (∅ : Finset (Fin m)) q)
        (msgsCompl : ProgramMulGate C.program →
          ((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) → ZMod q × ZMod q),
        (fun g => ∑ j : Fin m, (evalSimProgram C.program
            (fun i => CorruptAuthShare.ofAuthShare ∅ (inputs i)) triplesI msgsCompl
            (fun _ => (0, 0))).snd g j) =
          fun g => ∑ j : Fin m,
            msgsCompl g ⟨j, Finset.mem_compl.mpr (Finset.notMem_empty j)⟩ :=
      fun triplesI msgsCompl => funext fun g => Finset.sum_congr rfl fun j _ =>
        evalSimProgram_snd_of_notMem ∅ C.program _ triplesI msgsCompl (fun _ => (0, 0)) g
          (Finset.notMem_empty j)
    simp_rw [hconst, PMF.bind_const]
    change PMF.map (fun outcome g =>
        ∑ j : Fin m, outcome g ⟨j, Finset.mem_compl.mpr (Finset.notMem_empty j)⟩)
      (PMF.pi fun (_ : ProgramMulGate C.program) =>
        PMF.uniformOfFintype (((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) → ZMod q × ZMod q)) = _
    rw [← PMF.pi_map
      (fun (_ : ProgramMulGate C.program) =>
        PMF.uniformOfFintype (((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) → ZMod q × ZMod q))
      (fun _ f => ∑ j : Fin m, f ⟨j, Finset.mem_compl.mpr (Finset.notMem_empty j)⟩)]
    simp_rw [eval_sumCompl_uniform]
    exact PMF.pi_uniformOfFintype
  rw [← hlhs, hreal, hrhs]

end Cslib.Crypto.Protocols.MPC.SPDZ
