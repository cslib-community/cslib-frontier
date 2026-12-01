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
-- `Beaver.beaverTripleFunctionality` lacks `@[expose]`; `import all` lets
-- `map_toTripleShares_sampleAuthTriple` unfold it while keeping its signature public.
import all CslibFrontier.Crypto.Protocols.MPC.Beaver
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Tactic.ENNRealToReal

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
  bound whenever any opened output disagrees with `C.eval (arithInterpretation (ZMod q))`
  (`eval_macCheckSoundness_circuit_le`, `eval_macCheckSoundnessAdv_circuit_le`).
* **Online-phase transcript privacy (`spdzOnlineReal`, `spdzOnlineSim`):** for any proper coalition
  `I ≠ Finset.univ` (`[NeZero m]`), sampling fresh uniform valid Beaver triples via
  `sampleCircuitTriples` produces an exact simulation equality
  `eval_spdzOnlineReal_eq_sim` from corrupt input shares and public circuit outputs alone, and
  yields `eval_openedMasks_eq_uniform` showing that the full vector of opened Beaver mask pairs
  is uniformly distributed on `(ProgramMulGate C.program → ZMod q × ZMod q)` and independent of
  all secret inputs and intermediate wires.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.SPDZ.constShare`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthTriple`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthTriple.Valid`: authenticated constant shares and Beaver
  triples over `ZMod q`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthProgramWith`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthCircuitResult`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthCircuitWith`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthCircuit`: multi-gate online SPDZ circuit evaluator
  with optional additive opening shifts.
* `Cslib.Crypto.Protocols.MPC.SPDZ.circuitBatchShares`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitBatchOpened`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitBatchError`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.circuitPartyCheckInput`: batch `MACCheck` interface for
  all opened Beaver masks and circuit outputs.
* `Cslib.Crypto.Protocols.MPC.SPDZ.sampleAuthTriple`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.sampleCircuitTriples`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzOnlineReal`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzOnlineSim`: online-phase preprocessing sampler, real
  transcript experiment, and proper-coalition simulator.

## Main results

* `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthCircuitWith_valid`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthCircuit_valid`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.evalAuthCircuit_secret`: preservation of `AuthShare.Valid`
  across every wire (even under tampered openings) and exact reconstruction of `C.eval`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.eval_snd_macCheckProtocol_circuit_eq_pure_true`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.eval_macCheckSoundness_circuit_le`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.eval_macCheckSoundnessAdv_circuit_le`: end-to-end
  completeness `= 1` and active tampering soundness `≤ 2 / q` for false outputs or tampered
  openings.
* `Cslib.Crypto.Protocols.MPC.SPDZ.eval_spdzOnlineReal_eq_sim`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.eval_openedMasks_eq_uniform`: exact proper-coalition online
  simulation and uniform input-independent distribution of all opened Beaver mask pairs.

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

theorem Valid.constShare {q m : ℕ} [NeZero m] (alpha c : ZMod q) :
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

theorem toTripleShares_mem_support_iff {q m : ℕ} [NeZero q] [NeZero m]
    (tr : AuthTriple q m) :
    tr.toTripleShares ∈
        (ProbComp.eval (Beaver.beaverTripleFunctionality q m (fun _ => ()))).support ↔
      tr.c.secret = tr.a.secret * tr.b.secret := by
  rw [Beaver.mem_support_beaverTripleFunctionality_iff]
  rfl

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
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (q' m : ℕ) where
  /-- Authenticated share carried by each circuit wire. -/
  wireShares : Wire inCount C.size → AuthShare q' m
  /-- Masked difference share `d_g = x_g - a_g` at each multiplication gate. -/
  dShares : ProgramMulGate C.program → AuthShare q' m
  /-- Masked difference share `e_g = y_g - b_g` at each multiplication gate. -/
  eShares : ProgramMulGate C.program → AuthShare q' m
  /-- Publicly opened masked pair `(ε_g, ρ_g)` at each multiplication gate. -/
  openedMasks : ProgramMulGate C.program → ZMod q' × ZMod q'
  /-- Authenticated share of each designated circuit output wire. -/
  outputShares : Fin outCount → AuthShare q' m
  /-- Claimed publicly opened scalar value for each designated output. -/
  openedOutputs : Fin outCount → ZMod q'

/-- Evaluate `C` in the SPDZ online phase with optional additive tampering `mulShifts` on the
opened multiplication masks and `outShifts` on the final output openings. -/
@[expose] def evalAuthCircuitWith {q m inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q) : AuthCircuitResult C q m :=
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
    (triples : ProgramMulGate C.program → AuthTriple q m) : AuthCircuitResult C q m :=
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
  | const c => exact Valid.constShare alpha c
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

/-- Conversely, any evaluation `evalAuthCircuitWith` whose opened masks `(dShares g).secret` and
`(eShares g).secret` are unshifted (`mulShifts = 0`) and whose `outShifts = 0` equals honest
`evalAuthCircuit`, and whenever all opened errors vanish (`mulShifts = 0` and `outShifts = 0`) the
opened outputs match `C.eval`. -/
theorem evalAuthCircuitWith_eq_eval_of_zero_shifts {q m inCount outCount : ℕ} [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (htriples : ∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret) :
    let res := evalAuthCircuitWith C inputs triples (fun _ => (0, 0)) (fun _ => 0)
    ∀ j, res.openedOutputs j =
      C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret) j :=
  (evalAuthCircuit_secret C inputs triples htriples).right.right.left

/-! ### Batch `MACCheck` completeness and `2 / q` active tampering soundness -/

/-- Index type for all values publicly opened during online SPDZ circuit evaluation: two mask
openings (`Bool.false` for `ε_g`, `Bool.true` for `ρ_g`) per multiplication gate `g`, plus each
designated circuit output `j`. -/
abbrev CircuitOpenIdx {q inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) : Type :=
  (ProgramMulGate C.program × Bool) ⊕ Fin outCount

noncomputable instance instFintypeCircuitOpenIdx {q inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) :
    Fintype (CircuitOpenIdx C) :=
  inferInstance

/-- Total number of opened values audited by batch `MACCheck` for circuit `C`. -/
noncomputable def circuitBatchLen {q inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) : ℕ :=
  Fintype.card (CircuitOpenIdx C)

/-- Canonical bijection between `CircuitOpenIdx C` and `Fin (circuitBatchLen C)`. -/
noncomputable def circuitOpenEquiv {q inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) :
    CircuitOpenIdx C ≃ Fin (circuitBatchLen C) :=
  Fintype.equivFin (CircuitOpenIdx C)

/-- Authenticated share vector for every opened mask and output in `res`. -/
noncomputable def circuitBatchShares {q m inCount outCount : ℕ}
    {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (res : AuthCircuitResult C q m) : Fin (circuitBatchLen C) → AuthShare q m :=
  fun l => match (circuitOpenEquiv C).symm l with
    | .inl (g, false) => res.dShares g
    | .inl (g, true) => res.eShares g
    | .inr j => res.outputShares j

/-- Publicly opened `(value, delta)` vector for every opened mask and output in `res`. -/
noncomputable def circuitBatchOpened {q m inCount outCount : ℕ}
    {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (res : AuthCircuitResult C q m) : Fin (circuitBatchLen C) → OpenedValue q :=
  fun l => match (circuitOpenEquiv C).symm l with
    | .inl (g, false) => ⟨(res.openedMasks g).fst, (res.dShares g).delta⟩
    | .inl (g, true) => ⟨(res.openedMasks g).snd, (res.eShares g).delta⟩
    | .inr j => ⟨res.openedOutputs j, (res.outputShares j).delta⟩

/-- Batch opening error vector `err l = (opened l).value - (shares l).secret`. -/
noncomputable def circuitBatchError {q m inCount outCount : ℕ}
    {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (res : AuthCircuitResult C q m) : Fin (circuitBatchLen C) → ZMod q :=
  fun l => (circuitBatchOpened res l).value - (circuitBatchShares res l).secret

/-- Construct the `m`-party `PartyCheckInput` batch for `SPDZ.macCheckProtocol` from a circuit
evaluation result `res`, key shares `keyShares`, and public weights `weights`. -/
noncomputable def circuitPartyCheckInput {q m inCount outCount : ℕ}
    {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (res : AuthCircuitResult C q m)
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
  exact hj (evalAuthCircuitWith_eq_eval_of_zero_shifts C inputs triples htriples j)

/-- End-to-end active tampering soundness (`≤ 2 / q`) in `SPDZ.macCheckSoundnessGame`: if the
Beaver triples satisfy `c_g = a_g * b_g` and any claimed opened output disagrees with
`C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret)`, the `MACCheck` cheating
equation holds with probability at most `2 / q`. -/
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

/-- Adaptive-adversary `2 / q` soundness bound for SPDZ circuit evaluation via
`SPDZ.macCheckSoundnessAdvGame`: any prior randomized adversary `adv` selecting inputs, triples,
and opening shifts before the honest key share is sampled satisfies the `MACCheck` cheating
equation on a nonzero opening error with probability at most `2 / q`. -/
theorem eval_macCheckSoundnessAdv_circuit_le {q m inCount outCount : ℕ}
    [Fact (Nat.Prime q)] {S : Type}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (adv : ProbComp S)
    (inputsOf : S → Fin inCount → AuthShare q m)
    (triplesOf : S → ProgramMulGate C.program → AuthTriple q m)
    (mulShiftsOf : S → ProgramMulGate C.program → ZMod q × ZMod q)
    (outShiftsOf : S → Fin outCount → ZMod q)
    (deltaShift : S → (Fin (circuitBatchLen C) → ZMod q) → ZMod q) :
    (ProbComp.eval (macCheckSoundnessAdvGame q (circuitBatchLen C) adv
      (fun s => circuitBatchError
        (evalAuthCircuitWith C (inputsOf s) (triplesOf s) (mulShiftsOf s) (outShiftsOf s)))
      deltaShift)) true ≤ 2 / (q : ℝ≥0∞) :=
  eval_macCheckSoundnessAdvGame_le adv _ deltaShift

/-! ### Online-phase transcript privacy (`PMF` simulation and uniform mask openings) -/

/-- Sample a fresh uniform authenticated Beaver triple `(⟨a⟩, ⟨b⟩, ⟨c⟩)` with `δ = 0` under
global MAC key `alpha : ZMod q`, using uniform additive value and MAC shares. -/
noncomputable def sampleAuthTriple (q m : ℕ) [NeZero q] [NeZero m] (alpha : ZMod q) :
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
  simp only [sampleAuthTriple, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
    ProbComp.mem_support_sampleAdditiveShares_iff] at htr
  rcases htr with ⟨aVal, _, bVal, _, cVal, hc, aMac, haMac, bMac, hbMac, cMac, hcMac, rfl⟩
  refine ⟨?_, ?_, ?_, hc⟩ <;> simp [AuthShare.Valid, AuthShare.macSum, AuthShare.secret,
    haMac, hbMac, hcMac, hc]

/-- Pushing `AuthTriple.toTripleShares` through `sampleAuthTriple q m alpha` yields the exact
distribution of `Beaver.beaverTripleFunctionality q m`. -/
theorem map_toTripleShares_sampleAuthTriple (q m : ℕ) [NeZero q] [NeZero m] (alpha : ZMod q) :
    (ProbComp.eval (sampleAuthTriple q m alpha)).map AuthTriple.toTripleShares =
      ProbComp.eval (Beaver.beaverTripleFunctionality q m (fun _ => ())) := by
  have hbp {α β : Type} (p : PMF α) (f : α → β) :
      p.map f = p.bind (fun a => PMF.pure (f a)) := rfl
  simp only [sampleAuthTriple, Beaver.beaverTripleFunctionality, bind_pure_comp, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_bind]
  congr 1 with aVal : 1
  congr 1 with bVal : 1
  rw [hbp (ProbComp.eval (ProbComp.sampleAdditiveShares m ((∑ i, aVal i) * ∑ i, bVal i)))]
  congr 1 with cVal : 1
  have htr : ∀ (aMac bMac : Fin m → ZMod q),
      PMF.map AuthTriple.toTripleShares
        (PMF.map (fun cMac => ({
          a := { delta := 0, valShares := aVal, macShares := aMac }
          b := { delta := 0, valShares := bVal, macShares := bMac }
          c := { delta := 0, valShares := cVal, macShares := cMac } } : AuthTriple q m))
          (ProbComp.eval
            (ProbComp.sampleAdditiveShares m (alpha * ((∑ i, aVal i) * ∑ i, bVal i))))) =
        PMF.pure (fun i => ⟨aVal i, bVal i, cVal i⟩) := by
    intro aMac bMac
    rw [PMF.map_comp]
    change PMF.map (Function.const (Fin m → ZMod q)
        (fun i => ({ a := aVal i, b := bVal i, c := cVal i } : Beaver.TripleShare (ZMod q)))) _ = _
    exact PMF.map_const _ _
  simp_rw [htr, PMF.bind_const]

/-- Sample independent fresh uniform valid Beaver triples for every multiplication gate in `p`. -/
noncomputable def sampleProgramTriples (q m : ℕ) [NeZero q] [NeZero m]
    {inCount size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size) (alpha : ZMod q) :
    ProbComp (ProgramMulGate p → AuthTriple q m) :=
  ProbComp.sampleEach (fun (_ : ProgramMulGate p) => sampleAuthTriple q m alpha)

/-- Sample independent fresh uniform valid Beaver triples for every multiplication gate in `C`. -/
noncomputable def sampleCircuitTriples (q m : ℕ) [NeZero q] [NeZero m]
    {inCount outCount : ℕ} (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (alpha : ZMod q) :
    ProbComp (ProgramMulGate C.program → AuthTriple q m) :=
  sampleProgramTriples q m C.program alpha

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

/-- Coalition `I`'s slice of `constShare q m c`. -/
@[expose] def constShare {q m : ℕ} (I : Finset (Fin m)) (c : ZMod q) :
    CorruptAuthShare I q where
  delta := -c
  valShares i := if i.val.val = 0 then c else 0
  macShares _ := 0

/-- Coordinatewise addition on coalition `I`'s share slices. -/
@[expose] def add {q m : ℕ} {I : Finset (Fin m)}
    (s₁ s₂ : CorruptAuthShare I q) : CorruptAuthShare I q where
  delta := s₁.delta + s₂.delta
  valShares i := s₁.valShares i + s₂.valShares i
  macShares i := s₁.macShares i + s₂.macShares i

/-- Public scalar multiplication on coalition `I`'s share slices. -/
@[expose] def smul {q m : ℕ} {I : Finset (Fin m)} (c : ZMod q)
    (s : CorruptAuthShare I q) : CorruptAuthShare I q where
  delta := c * s.delta
  valShares i := c * s.valShares i
  macShares i := c * s.macShares i

/-- Public constant addition on coalition `I`'s share slices. -/
@[expose] def addConst {q m : ℕ} {I : Finset (Fin m)} (e : ZMod q)
    (s : CorruptAuthShare I q) : CorruptAuthShare I q where
  delta := s.delta - e
  valShares i := if i.val.val = 0 then s.valShares i + e else s.valShares i
  macShares := s.macShares

/-- Online Beaver multiplication on coalition `I`'s share slices given public openings `(d, e)`. -/
@[expose] def mulOnline {q m : ℕ} {I : Finset (Fin m)}
    (sa sb sc : CorruptAuthShare I q) (d e : ZMod q) : CorruptAuthShare I q :=
  addConst (d * e) (add (add (smul e sa) (smul d sb)) sc)

theorem ofAuthShare_constShare {q m : ℕ} (I : Finset (Fin m)) (c : ZMod q) :
    ofAuthShare I (SPDZ.constShare q m c) = constShare I c := by
  have hdef : (default : AuthShare q m) = ⟨0, 0, 0⟩ := rfl
  ext i <;> simp [ofAuthShare, SPDZ.constShare, AuthShare.addConst, constShare, hdef]

theorem ofAuthShare_add {q m : ℕ} (I : Finset (Fin m)) (s₁ s₂ : AuthShare q m) :
    ofAuthShare I (s₁ + s₂) = add (ofAuthShare I s₁) (ofAuthShare I s₂) :=
  rfl

theorem ofAuthShare_mulOnline {q m : ℕ} (I : Finset (Fin m))
    (sa sb sc : AuthShare q m) (d e : ZMod q) :
    ofAuthShare I (AuthShare.mulOnline sa sb sc d e) =
      mulOnline (ofAuthShare I sa) (ofAuthShare I sb) (ofAuthShare I sc) d e :=
  rfl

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

/-- Reconstruct coalition `I`'s `CorruptAuthShare` of `⟨a⟩` (with `δ = 0`). -/
@[expose] def aShare {q m : ℕ} {I : Finset (Fin m)}
    (tr : CorruptAuthTriple I q) : CorruptAuthShare I q :=
  ⟨0, tr.aVal, tr.aMac⟩

/-- Reconstruct coalition `I`'s `CorruptAuthShare` of `⟨b⟩` (with `δ = 0`). -/
@[expose] def bShare {q m : ℕ} {I : Finset (Fin m)}
    (tr : CorruptAuthTriple I q) : CorruptAuthShare I q :=
  ⟨0, tr.bVal, tr.bMac⟩

/-- Reconstruct coalition `I`'s `CorruptAuthShare` of `⟨c⟩` (with `δ = 0`). -/
@[expose] def cShare {q m : ℕ} {I : Finset (Fin m)}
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

/-- Full corrupt-coalition view and public output observed during the SPDZ online phase of `C`. -/
@[ext] structure AuthCircuitOnlineView {q inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {m : ℕ} (I : Finset (Fin m)) (q' m' : ℕ) where
  /-- Corrupted parties' Beaver triple shares at every multiplication gate. -/
  corruptTriples : ProgramMulGate C.program → CorruptAuthTriple I q'
  /-- All parties' broadcast masked-opening pairs `(d_{g,j}, e_{g,j})` at every multiplication
  gate. -/
  mulMsgs : ProgramMulGate C.program → Fin m' → ZMod q' × ZMod q'
  /-- Corrupted parties' final output shares. -/
  corruptOutputs : Fin outCount → CorruptAuthShare I q'
  /-- Reconstructed public circuit outputs. -/
  publicOutputs : Fin outCount → ZMod q'

/-- Real SPDZ online transcript distribution for circuit `C`, proper coalition `I`, global MAC
key `alpha`, and input shares `inputs`. -/
noncomputable def spdzOnlineReal {q m inCount outCount : ℕ} [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m) :
    ProbComp (AuthCircuitOnlineView C I q m) := do
  let triples ← sampleCircuitTriples q m C alpha
  let res := evalAuthCircuit C inputs triples
  return ({
    corruptTriples := fun g => (triples g).restrict I
    mulMsgs := fun g j => ((res.dShares g).valShares j, (res.eShares g).valShares j)
    corruptOutputs := fun j => CorruptAuthShare.ofAuthShare I (res.outputShares j)
    publicOutputs := res.openedOutputs })

private def simGate {q m : ℕ} {I : Finset (Fin m)}
    (op : ArithOp (ZMod q))
    (args : Fin op.arity → CorruptAuthShare I q)
    (triple : op = .mul → CorruptAuthTriple I q)
    (msgsCompl : op = .mul → ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)) :
    CorruptAuthShare I q × (op = .mul → Fin m → ZMod q × ZMod q) :=
  match op with
  | .const c => (CorruptAuthShare.constShare I c, fun h => nomatch h)
  | .add => (CorruptAuthShare.add (args 0) (args 1), fun h => nomatch h)
  | .mul =>
    let trI := triple rfl
    let compl := msgsCompl rfl
    let msgs : Fin m → ZMod q × ZMod q := fun j =>
      if hj : j ∈ I then
        ((args 0).valShares ⟨j, hj⟩ - trI.aVal ⟨j, hj⟩,
         (args 1).valShares ⟨j, hj⟩ - trI.bVal ⟨j, hj⟩)
      else
        compl ⟨j, Finset.mem_compl.mpr hj⟩
    let openSum := ∑ j : Fin m, msgs j
    (CorruptAuthShare.mulOnline trI.aShare trI.bShare trI.cShare openSum.fst openSum.snd,
      fun _ => msgs)

private def evalSimProgram {q m inCount : ℕ} {I : Finset (Fin m)} :
    {size : ℕ} → (p : Program (arithSignature (ZMod q)) inCount size) →
    (Fin inCount → CorruptAuthShare I q) →
    (ProgramMulGate p → CorruptAuthTriple I q) →
    (ProgramMulGate p → (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q) →
    (Fin size → CorruptAuthShare I q) × (ProgramMulGate p → Fin m → ZMod q × ZMod q)
  | 0, .empty, _, _, _ => (Fin.elim0, fun g => g.val.elim0)
  | size + 1, .gate p line, corruptIn, triplesI, msgsCompl =>
    let prior := evalSimProgram p corruptIn
      (fun g => triplesI ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩)
      (fun g => msgsCompl ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩)
    let args : Fin line.op.arity → CorruptAuthShare I q :=
      fun s => Wire.elim corruptIn prior.fst (line.wires s)
    let step := simGate line.op args
      (fun hk => triplesI ⟨Fin.last size, by simpa [Program.lines_gate_last] using hk⟩)
      (fun hk => msgsCompl ⟨Fin.last size, by simpa [Program.lines_gate_last] using hk⟩)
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
    ProbComp (AuthCircuitOnlineView C I q m) := do
  let triplesI ← ProbComp.sampleEach (fun (_ : ProgramMulGate C.program) => sampleSimTriple q m I)
  let msgsCompl ← ProbComp.sampleEach
    (fun (_ : ProgramMulGate C.program) =>
      ProbComp.uniform ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q))
  let simRes := evalSimProgram C.program corruptInputs triplesI msgsCompl
  return ({
    corruptTriples := triplesI
    mulMsgs := simRes.snd
    corruptOutputs := fun j => Wire.elim corruptInputs simRes.fst (C.outputs j)
    publicOutputs := publicOutputs })

private def realProgramState {q m inCount : ℕ} :
    {size : ℕ} → (p : Program (arithSignature (ZMod q)) inCount size) →
    (I : Finset (Fin m)) →
    (Fin inCount → AuthShare q m) →
    (ProgramMulGate p → AuthTriple q m) →
    (ProgramMulGate p → CorruptAuthTriple I q) ×
      (ProgramMulGate p → Fin m → ZMod q × ZMod q) ×
      (Fin size → CorruptAuthShare I q)
  | _, p, I, inputs, triples =>
    let gates := evalAuthProgramWith p inputs triples (fun _ => (0, 0))
    let wires := Wire.elim inputs gates
    let msgs : ProgramMulGate p → Fin m → ZMod q × ZMod q := fun g j =>
      ((wires (mulLeftWire g) - (triples g).a).valShares j,
       (wires (mulRightWire g) - (triples g).b).valShares j)
    (fun g => (triples g).restrict I, msgs, fun k => CorruptAuthShare.ofAuthShare I (gates k))

private noncomputable def simProgramState {q m inCount : ℕ} [NeZero q]
    {size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size)
    (I : Finset (Fin m))
    (corruptInputs : Fin inCount → CorruptAuthShare I q) :
    ProbComp ((ProgramMulGate p → CorruptAuthTriple I q) ×
      (ProgramMulGate p → Fin m → ZMod q × ZMod q) ×
      (Fin size → CorruptAuthShare I q)) := do
  let triplesI ← ProbComp.sampleEach (fun (_ : ProgramMulGate p) => sampleSimTriple q m I)
  let msgsCompl ← ProbComp.sampleEach
    (fun (_ : ProgramMulGate p) => ProbComp.uniform ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q))
  let simRes := evalSimProgram p corruptInputs triplesI msgsCompl
  return (triplesI, simRes.snd, simRes.fst)

private theorem pi_sumEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : Type*} [Finite α] (p : PMF α) (e : κ ⊕ Unit ≃ ι) :
    (PMF.pi fun _ : ι => p) =
      (PMF.pi fun _ : κ => p).bind fun fk =>
        p.map fun fx => fun i => Sum.elim fk (fun _ => fx) (e.symm i) := by
  classical
  ext t
  rw [PMF.bind_apply, tsum_eq_single (fun k => t (e (.inl k)))]
  · rw [PMF.map_apply, tsum_eq_single (t (e (.inr ())))]
    · simp only [PMF.pi_apply]
      have hprod : (∏ i : ι, p (t i)) =
          (∏ k : κ, p (t (e (.inl k)))) * p (t (e (.inr ()))) := by
        rw [← Fintype.prod_equiv e (fun s => p (t (e s))) (fun i => p (t i)) (fun _ => rfl)]
        simp [Fintype.prod_sum_type]
      have heq : (fun i => Sum.elim (fun k => t (e (.inl k))) (fun _ => t (e (.inr ())))
          (e.symm i)) = t := by
        ext i
        cases hs : e.symm i with
        | inl k =>
          have hik : i = e (.inl k) := e.symm_apply_eq.mp hs
          rw [hik]
          simp
        | inr u =>
          cases u
          have hiu : i = e (.inr ()) := e.symm_apply_eq.mp hs
          rw [hiu]
          simp
      simp [heq, hprod]
    · intro x hx
      rw [ite_eq_right]
      intro hfun
      have h1 := congrFun hfun (e (.inr ()))
      simp only [e.symm_apply_apply, Sum.elim_inr] at h1
      exact hx h1.symm
  · intro fk hfk
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro x
    rw [ite_eq_right]
    intro hfun
    apply hfk
    ext k
    have h1 := congrFun hfun (e (.inl k))
    simpa using h1.symm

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
  have hMac (target : ZMod q) :
      (ProbComp.eval (ProbComp.sampleAdditiveShares m target)).map I.restrict =
        PMF.uniformOfFintype (I → ZMod q) :=
    ProbComp.eval_restrict_sampleAdditiveShares I hI target
  have hinner (aVal bVal : Fin m → ZMod q) :
      ((ProbComp.eval (ProbComp.sampleAdditiveShares m ((∑ i, aVal i) * (∑ i, bVal i)))).bind
        fun cVal =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares m (alpha * ∑ i, aVal i))).bind fun aMac =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares m (alpha * ∑ i, bVal i))).bind fun bMac =>
        (ProbComp.eval
          (ProbComp.sampleAdditiveShares m (alpha * ((∑ i, aVal i) * (∑ i, bVal i))))).bind
          fun cMac =>
          PMF.pure
            ((⟨I.restrict aVal, I.restrict bVal, I.restrict cVal,
                I.restrict aMac, I.restrict bMac, I.restrict cMac⟩ : CorruptAuthTriple I q),
             fun j : (Iᶜ : Finset (Fin m)) =>
               (w₀ j.val - aVal j.val, w₁ j.val - bVal j.val))) =
      ((PMF.uniformOfFintype (I → ZMod q)).bind fun cI =>
        (PMF.uniformOfFintype (I → ZMod q)).bind fun aMacI =>
        (PMF.uniformOfFintype (I → ZMod q)).bind fun bMacI =>
        (PMF.uniformOfFintype (I → ZMod q)).bind fun cMacI =>
          PMF.pure
            ((⟨I.restrict aVal, I.restrict bVal, cI, aMacI, bMacI, cMacI⟩ :
                CorruptAuthTriple I q),
             fun j : (Iᶜ : Finset (Fin m)) =>
               (w₀ j.val - aVal j.val, w₁ j.val - bVal j.val))) := by
    have hcMac (cI aMacI bMacI : I → ZMod q) :
        ((ProbComp.eval
            (ProbComp.sampleAdditiveShares m (alpha * ((∑ i, aVal i) * ∑ i, bVal i)))).bind
            fun cMac => PMF.pure
              ((⟨I.restrict aVal, I.restrict bVal, cI, aMacI, bMacI, I.restrict cMac⟩ :
                  CorruptAuthTriple I q),
               fun j : (Iᶜ : Finset (Fin m)) => (w₀ j.val - aVal j.val, w₁ j.val - bVal j.val))) =
          (PMF.uniformOfFintype (I → ZMod q)).bind fun cMacI => PMF.pure
            ((⟨I.restrict aVal, I.restrict bVal, cI, aMacI, bMacI, cMacI⟩ :
                CorruptAuthTriple I q),
             fun j : (Iᶜ : Finset (Fin m)) => (w₀ j.val - aVal j.val, w₁ j.val - bVal j.val)) := by
      let f : (I → ZMod q) →
          CorruptAuthTriple I q × ((j : (Iᶜ : Finset (Fin m))) → ZMod q × ZMod q) :=
        fun cMacI =>
          ((⟨I.restrict aVal, I.restrict bVal, cI, aMacI, bMacI, cMacI⟩ : CorruptAuthTriple I q),
           fun j : (Iᶜ : Finset (Fin m)) => (w₀ j.val - aVal j.val, w₁ j.val - bVal j.val))
      change (ProbComp.eval (ProbComp.sampleAdditiveShares m
          (alpha * ((∑ i, aVal i) * ∑ i, bVal i)))).map (f ∘ I.restrict) =
        (PMF.uniformOfFintype (I → ZMod q)).map f
      rw [← PMF.map_comp, hMac (alpha * ((∑ i, aVal i) * ∑ i, bVal i))]
    have hbMac (cI aMacI : I → ZMod q) :
        ((ProbComp.eval (ProbComp.sampleAdditiveShares m (alpha * ∑ i, bVal i))).bind fun bMac =>
          (ProbComp.eval
            (ProbComp.sampleAdditiveShares m (alpha * ((∑ i, aVal i) * ∑ i, bVal i)))).bind
            fun cMac =>
            PMF.pure
              ((⟨I.restrict aVal, I.restrict bVal, cI, aMacI, I.restrict bMac, I.restrict cMac⟩ :
                  CorruptAuthTriple I q),
               fun j : (Iᶜ : Finset (Fin m)) =>
                 (w₀ j.val - aVal j.val, w₁ j.val - bVal j.val))) =
        ((PMF.uniformOfFintype (I → ZMod q)).bind fun bMacI =>
          (PMF.uniformOfFintype (I → ZMod q)).bind fun cMacI =>
            PMF.pure
              ((⟨I.restrict aVal, I.restrict bVal, cI, aMacI, bMacI, cMacI⟩ :
                  CorruptAuthTriple I q),
               fun j : (Iᶜ : Finset (Fin m)) =>
                 (w₀ j.val - aVal j.val, w₁ j.val - bVal j.val))) := by
      simp_rw [hcMac]
      rw [← hMac (alpha * ∑ i, bVal i), PMF.bind_map]
      rfl
    have haMac (cI : I → ZMod q) :
        ((ProbComp.eval (ProbComp.sampleAdditiveShares m (alpha * ∑ i, aVal i))).bind fun aMac =>
          (ProbComp.eval (ProbComp.sampleAdditiveShares m (alpha * ∑ i, bVal i))).bind fun bMac =>
          (ProbComp.eval
            (ProbComp.sampleAdditiveShares m (alpha * ((∑ i, aVal i) * ∑ i, bVal i)))).bind
            fun cMac =>
            PMF.pure
              ((⟨I.restrict aVal, I.restrict bVal, cI, I.restrict aMac, I.restrict bMac,
                  I.restrict cMac⟩ : CorruptAuthTriple I q),
               fun j : (Iᶜ : Finset (Fin m)) =>
                 (w₀ j.val - aVal j.val, w₁ j.val - bVal j.val))) =
        ((PMF.uniformOfFintype (I → ZMod q)).bind fun aMacI =>
          (PMF.uniformOfFintype (I → ZMod q)).bind fun bMacI =>
          (PMF.uniformOfFintype (I → ZMod q)).bind fun cMacI =>
            PMF.pure
              ((⟨I.restrict aVal, I.restrict bVal, cI, aMacI, bMacI, cMacI⟩ :
                  CorruptAuthTriple I q),
               fun j : (Iᶜ : Finset (Fin m)) =>
                 (w₀ j.val - aVal j.val, w₁ j.val - bVal j.val))) := by
      simp_rw [hbMac]
      rw [← hMac (alpha * ∑ i, aVal i), PMF.bind_map]
      rfl
    simp_rw [haMac]
    rw [← hMac ((∑ i, aVal i) * ∑ i, bVal i), PMF.bind_map]
    rfl
  have hbp {α β : Type} (p : PMF α) (f : α → β) :
      p.bind (fun a => PMF.pure (f a)) = p.map f := rfl
  rw [eval_sampleSimTriple, PMF.uniformOfFintype_prod]
  simp only [sampleAuthTriple, AuthTriple.restrict, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  simp_rw [hinner, hbp, PMF.uniformOfFintype_bind_map]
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

private theorem eval_sampleProgramTriples {q m inCount size : ℕ} [NeZero q] [NeZero m]
    (p : Program (arithSignature (ZMod q)) inCount size) (alpha : ZMod q) :
    ProbComp.eval (sampleProgramTriples q m p alpha) =
      PMF.pi fun _ : ProgramMulGate p => ProbComp.eval (sampleAuthTriple q m alpha) :=
  ProbComp.eval_sampleEach _

private theorem delta_eq_zero_of_mem_support_sampleAuthTriple {q m : ℕ} [NeZero q] [NeZero m]
    (alpha : ZMod q) {tr : AuthTriple q m}
    (htr : tr ∈ (ProbComp.eval (sampleAuthTriple q m alpha)).support) :
    tr.a.delta = 0 ∧ tr.b.delta = 0 ∧ tr.c.delta = 0 := by
  simp only [sampleAuthTriple, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at htr
  rcases htr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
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

private theorem eval_realProgramState_eq_sim {q m inCount : ℕ} [NeZero q] [NeZero m]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m) :
    ∀ {size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size),
      (ProbComp.eval (sampleProgramTriples q m p alpha)).map (realProgramState p I inputs) =
        ProbComp.eval (simProgramState p I (fun i => CorruptAuthShare.ofAuthShare I (inputs i)))
  | 0, .empty => by
    have hempty : IsEmpty (ProgramMulGate (Program.empty :
        Program (arithSignature (ZMod q)) inCount 0)) :=
      ⟨fun g => g.val.elim0⟩
    simp only [sampleProgramTriples, simProgramState, ProbComp.eval_bind,
      ProbComp.eval_sampleEach, ProbComp.eval_pure]
    have hpi {α' : Type} [Finite α'] (d : PMF α') :
        (PMF.pi fun _ : ProgramMulGate (Program.empty :
            Program (arithSignature (ZMod q)) inCount 0) => d) =
          PMF.pure isEmptyElim := by
      ext f
      have hf : f = isEmptyElim := Subsingleton.elim _ _
      subst hf
      simp [PMF.pi_apply]
    have h1 := hpi (ProbComp.eval (sampleAuthTriple q m alpha))
    have h2 := hpi (ProbComp.eval (sampleSimTriple q m I))
    have h3 := hpi (ProbComp.eval (ProbComp.uniform ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)))
    rw [h1, h2, h3, PMF.pure_map, PMF.pure_bind, PMF.pure_bind]
    congr 1
    refine Prod.ext (Subsingleton.elim _ _)
      (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  | size + 1, .gate p line => by
    classical
    let corruptIn := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
    have ih := eval_realProgramState_eq_sim I hI alpha inputs p
    by_cases hmul : line.op = .mul
    · let e := progMulGateMulEquiv p line hmul
      let combine (st : (ProgramMulGate p → CorruptAuthTriple I q) ×
            (ProgramMulGate p → Fin m → ZMod q × ZMod q) ×
            (Fin size → CorruptAuthShare I q))
          (last : CorruptAuthTriple I q × ((j : (Iᶜ : Finset (Fin m))) → ZMod q × ZMod q)) :
          (ProgramMulGate (p.gate line) → CorruptAuthTriple I q) ×
            (ProgramMulGate (p.gate line) → Fin m → ZMod q × ZMod q) ×
            (Fin (size + 1) → CorruptAuthShare I q) :=
        let args : Fin 2 → CorruptAuthShare I q := fun s =>
          Wire.elim corruptIn st.snd.snd (line.wires (Fin.cast (by rw [hmul]) s))
        let msgsLast : Fin m → ZMod q × ZMod q := fun j =>
          if hj : j ∈ I then
            ((args 0).valShares ⟨j, hj⟩ - last.fst.aVal ⟨j, hj⟩,
             (args 1).valShares ⟨j, hj⟩ - last.fst.bVal ⟨j, hj⟩)
          else last.snd ⟨j, Finset.mem_compl.mpr hj⟩
        let openSum := ∑ j : Fin m, msgsLast j
        let gateLast := CorruptAuthShare.mulOnline last.fst.aShare last.fst.bShare last.fst.cShare
          openSum.fst openSum.snd
        (fun g => Sum.elim st.fst (fun _ => last.fst) (e.symm g),
         fun g => Sum.elim st.snd.fst (fun _ => msgsLast) (e.symm g),
         Fin.lastCases gateLast st.snd.snd)
      have hreal :
          (ProbComp.eval (sampleProgramTriples q m (p.gate line) alpha)).map
              (realProgramState (p.gate line) I inputs) =
            ((ProbComp.eval (sampleProgramTriples q m p alpha)).map
              (realProgramState p I inputs)).bind (fun st =>
              ((ProbComp.eval (sampleSimTriple q m I)).bind fun trI =>
                (PMF.uniformOfFintype ((j : (Iᶜ : Finset (Fin m))) → ZMod q × ZMod q)).map
                  fun msgsC => (trI, msgsC)).map (combine st)) := by
        rw [eval_sampleProgramTriples, pi_sumEquiv _ e, PMF.map_bind, PMF.bind_map]
        rw [← eval_sampleProgramTriples p alpha]
        refine congrArg (PMF.bind (ProbComp.eval (sampleProgramTriples q m p alpha)))
          (funext fun triples_p => ?_)
        let gates_p := evalAuthProgramWith p inputs triples_p (fun _ => (0, 0))
        let wires_p := Wire.elim inputs gates_p
        let w₀ : Fin m → ZMod q :=
          (wires_p (line.wires (Fin.cast (by rw [hmul]) 0))).valShares
        let w₁ : Fin m → ZMod q :=
          (wires_p (line.wires (Fin.cast (by rw [hmul]) 1))).valShares
        have hstep := congrArg (PMF.map (combine (realProgramState p I inputs triples_p)))
          (map_sampleAuthTriple_eq_sim I hI alpha w₀ w₁)
        rw [PMF.map_comp] at hstep
        dsimp only [Function.comp_def]
        rw [← hstep, PMF.map_comp]
        refine PMF.map_congr_on_support _ _ _ fun tr_last htr => ?_
        obtain ⟨hda, hdb, hdc⟩ := delta_eq_zero_of_mem_support_sampleAuthTriple alpha htr
        let triples' : ProgramMulGate (p.gate line) → AuthTriple q m :=
          fun g => Sum.elim triples_p (fun _ => tr_last) (e.symm g)
        have hsub :
            (fun g : ProgramMulGate p =>
              triples' ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩) =
                triples_p := by
          funext g
          have heq : (⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩ :
              ProgramMulGate (p.gate line)) = e (.inl g) := rfl
          simp only [triples', heq, e.symm_apply_apply, Sum.elim_inl]
        have hlast :
            (fun hk => triples' ⟨Fin.last size, by simpa [Program.lines_gate_last] using hk⟩) =
              fun _ => tr_last := by
          funext hk
          have heq : (⟨Fin.last size, by simpa [Program.lines_gate_last] using hk⟩ :
              ProgramMulGate (p.gate line)) = e (.inr ()) := by
            ext; rfl
          simp only [triples', heq, e.symm_apply_apply, Sum.elim_inr]
        have hmsgsLast :
            (fun j => if hj : j ∈ I then
                ((Wire.elim corruptIn (fun k => CorruptAuthShare.ofAuthShare I (gates_p k))
                    (line.wires (Fin.cast (by rw [hmul]) 0))).valShares ⟨j, hj⟩ -
                  (tr_last.restrict I).aVal ⟨j, hj⟩,
                 (Wire.elim corruptIn (fun k => CorruptAuthShare.ofAuthShare I (gates_p k))
                    (line.wires (Fin.cast (by rw [hmul]) 1))).valShares ⟨j, hj⟩ -
                  (tr_last.restrict I).bVal ⟨j, hj⟩)
              else (w₀ j - tr_last.a.valShares j, w₁ j - tr_last.b.valShares j)) =
            fun j => (w₀ j - tr_last.a.valShares j, w₁ j - tr_last.b.valShares j) := by
          ext j
          · dsimp only [w₀, wires_p]
            by_cases hj : j ∈ I <;>
              cases line.wires (Fin.cast (by rw [hmul]) 0) <;>
              simp [hj, corruptIn, CorruptAuthShare.ofAuthShare, AuthTriple.restrict,
                Finset.restrict]
          · dsimp only [w₁, wires_p]
            by_cases hj : j ∈ I <;>
              cases line.wires (Fin.cast (by rw [hmul]) 1) <;>
              simp [hj, corruptIn, CorruptAuthShare.ofAuthShare, AuthTriple.restrict,
                Finset.restrict]
        have haS : (tr_last.restrict I).aShare = CorruptAuthShare.ofAuthShare I tr_last.a := by
          ext i <;>
            simp [CorruptAuthTriple.aShare, AuthTriple.restrict, CorruptAuthShare.ofAuthShare, hda]
        have hbS : (tr_last.restrict I).bShare = CorruptAuthShare.ofAuthShare I tr_last.b := by
          ext i <;>
            simp [CorruptAuthTriple.bShare, AuthTriple.restrict, CorruptAuthShare.ofAuthShare, hdb]
        have hcS : (tr_last.restrict I).cShare = CorruptAuthShare.ofAuthShare I tr_last.c := by
          ext i <;>
            simp [CorruptAuthTriple.cShare, AuthTriple.restrict, CorruptAuthShare.ofAuthShare, hdc]
        refine Prod.ext (funext fun g => ?_) (Prod.ext (funext fun g => ?_) (funext fun k => ?_))
        · simp only [combine, realProgramState, Function.comp_apply]
          cases e.symm g <;> rfl
        · simp only [combine, realProgramState, Function.comp_apply]
          cases hg : e.symm g with
          | inl gp =>
            have hgcast : g = e (.inl gp) := e.symm_apply_eq.mp hg
            subst hgcast
            rw [Sum.elim_inl]
            have hwcast (w : Wire inCount size) :
                Wire.elim inputs
                  (evalAuthProgramWith (p.gate line) inputs triples' (fun _ => (0, 0)))
                  w.castSucc = wires_p w := by
              cases w with
              | input i => rfl
              | gate k => simp [evalAuthProgramWith, hsub, wires_p, gates_p]
            have hml : mulLeftWire (e (.inl gp)) = (mulLeftWire gp).castSucc :=
              mulLeftWire_castSucc p line gp _
            have hmr : mulRightWire (e (.inl gp)) = (mulRightWire gp).castSucc :=
              mulRightWire_castSucc p line gp _
            rw [hml, hmr, hwcast, hwcast]
            rfl
          | inr u =>
            cases u
            have hglast : g = e (.inr ()) := e.symm_apply_eq.mp hg
            subst hglast
            rw [Sum.elim_inr, hmsgsLast]
            have hwcast (w : Wire inCount size) :
                Wire.elim inputs
                  (evalAuthProgramWith (p.gate line) inputs triples' (fun _ => (0, 0)))
                  w.castSucc = wires_p w := by
              cases w with
              | input i => rfl
              | gate k => simp [evalAuthProgramWith, hsub, wires_p, gates_p]
            have hml : mulLeftWire (e (.inr ())) =
                (line.wires (Fin.cast (by rw [hmul]) 0)).castSucc :=
              mulLeftWire_last p line hmul _
            have hmr : mulRightWire (e (.inr ())) =
                (line.wires (Fin.cast (by rw [hmul]) 1)).castSucc :=
              mulRightWire_last p line hmul _
            rw [hml, hmr, hwcast, hwcast]
            rfl
        · cases k using Fin.lastCases with
          | last =>
            simp only [combine, realProgramState, Function.comp_apply, Fin.lastCases_last,
              evalAuthProgramWith]
            change CorruptAuthShare.ofAuthShare I (evalAuthGate line.op
              (fun s => Wire.elim inputs (evalAuthProgramWith p inputs
                (fun g => triples' ⟨g.val.castSucc,
                  by simpa [Program.lines_gate_castSucc] using g.property⟩)
                (fun _ => (0, 0))) (line.wires s))
              (fun hk => triples' ⟨Fin.last size, by simpa [Program.lines_gate_last] using hk⟩)
              (fun _ => (0, 0))) = _
            rw [hsub, hlast, hmsgsLast]
            have hsum :
                (∑ j : Fin m, (w₀ j - tr_last.a.valShares j, w₁ j - tr_last.b.valShares j)) =
                (((wires_p (line.wires (Fin.cast (by rw [hmul]) 0))) - tr_last.a).secret,
                 ((wires_p (line.wires (Fin.cast (by rw [hmul]) 1))) - tr_last.b).secret) := by
              rw [AuthShare.secret_sub, AuthShare.secret_sub]
              ext <;> simp only [Prod.fst_sum, Prod.snd_sum, AuthShare.secret, w₀, w₁,
                Finset.sum_sub_distrib]
            rw [hsum, haS, hbS, hcS]
            rcases line with ⟨op, wires⟩
            cases hmul
            simp only [evalAuthGate, add_zero]
            rw [CorruptAuthShare.ofAuthShare_mulOnline]
            rfl
          | cast j =>
            simp only [combine, realProgramState, Function.comp_apply, Fin.lastCases_castSucc,
              evalAuthProgramWith]
            rw [hsub]
      rw [hreal, ih]
      have hbp {α β : Type} (p : PMF α) (f : α → β) :
          p.bind (fun a => PMF.pure (f a)) = p.map f := rfl
      simp only [simProgramState, ProbComp.eval_bind, ProbComp.eval_sampleEach,
        ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
      rw [pi_sumEquiv _ e, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun triplesI_p => ?_)
      rw [PMF.bind_map, PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun trI_last => ?_)
      dsimp only [Function.comp_def]
      rw [pi_sumEquiv _ e, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun msgsC_p => ?_)
      rw [PMF.bind_map, PMF.map_comp, ← hbp]
      refine congrArg (PMF.bind _) (funext fun compl_last => ?_)
      dsimp only [Function.comp_def]
      simp only [evalSimProgram, combine]
      -- Verify `evalSimProgram (p.gate line)` matches `combine`.
      have htsub :
          (fun g : ProgramMulGate p =>
            (fun g' => Sum.elim triplesI_p (fun _ => trI_last) (e.symm g'))
              ⟨g.val.castSucc,
                by simpa [Program.lines_gate_castSucc] using g.property⟩) = triplesI_p := by
        ext g
        · change (Sum.elim triplesI_p (fun _ => trI_last) (e.symm (e (.inl g)))).aVal _ = _
          rw [e.symm_apply_apply]; rfl
        · change (Sum.elim triplesI_p (fun _ => trI_last) (e.symm (e (.inl g)))).bVal _ = _
          rw [e.symm_apply_apply]; rfl
        · change (Sum.elim triplesI_p (fun _ => trI_last) (e.symm (e (.inl g)))).cVal _ = _
          rw [e.symm_apply_apply]; rfl
        · change (Sum.elim triplesI_p (fun _ => trI_last) (e.symm (e (.inl g)))).aMac _ = _
          rw [e.symm_apply_apply]; rfl
        · change (Sum.elim triplesI_p (fun _ => trI_last) (e.symm (e (.inl g)))).bMac _ = _
          rw [e.symm_apply_apply]; rfl
        · change (Sum.elim triplesI_p (fun _ => trI_last) (e.symm (e (.inl g)))).cMac _ = _
          rw [e.symm_apply_apply]; rfl
      have hmsub :
          (fun g : ProgramMulGate p =>
            (fun g' => Sum.elim msgsC_p (fun _ => compl_last) (e.symm g'))
              ⟨g.val.castSucc,
                by simpa [Program.lines_gate_castSucc] using g.property⟩) = msgsC_p := by
        ext g j
        · change (Sum.elim msgsC_p (fun _ => compl_last) (e.symm (e (.inl g))) j).fst = _
          rw [e.symm_apply_apply]; rfl
        · change (Sum.elim msgsC_p (fun _ => compl_last) (e.symm (e (.inl g))) j).snd = _
          rw [e.symm_apply_apply]; rfl
      have htlast :
          (fun hk => (fun g' => Sum.elim triplesI_p (fun _ => trI_last) (e.symm g'))
            ⟨Fin.last size, by simpa [Program.lines_gate_last] using hk⟩) = fun _ => trI_last := by
        funext hk
        have heq : (⟨Fin.last size, by simpa [Program.lines_gate_last] using hk⟩ :
            ProgramMulGate (p.gate line)) = e (.inr ()) := by ext; rfl
        simp [heq]
      have hmlast :
          (fun hk => (fun g' => Sum.elim msgsC_p (fun _ => compl_last) (e.symm g'))
            ⟨Fin.last size, by simpa [Program.lines_gate_last] using hk⟩) =
          fun _ => compl_last := by
        funext hk
        have heq : (⟨Fin.last size, by simpa [Program.lines_gate_last] using hk⟩ :
            ProgramMulGate (p.gate line)) = e (.inr ()) := by ext; rfl
        simp [heq]
      rw [htsub, hmsub, htlast, hmlast]
      rcases line with ⟨op, wires⟩
      cases hmul
      congr 1
      refine Prod.ext rfl (Prod.ext (funext fun g => ?_) rfl)
      cases hg : e.symm g with
      | inl gp =>
        have hgcast : g = e (.inl gp) := e.symm_apply_eq.mp hg
        subst hgcast
        simp [e, progMulGateMulEquiv]
      | inr u =>
        cases u
        have hglast : g = e (.inr ()) := e.symm_apply_eq.mp hg
        subst hglast
        simp [e, progMulGateMulEquiv, simGate, corruptIn]
    · let e := progMulGateNoMulEquiv p line hmul
      let stepNoMul (st : (ProgramMulGate p → CorruptAuthTriple I q) ×
            (ProgramMulGate p → Fin m → ZMod q × ZMod q) ×
            (Fin size → CorruptAuthShare I q)) :
          (ProgramMulGate (p.gate line) → CorruptAuthTriple I q) ×
            (ProgramMulGate (p.gate line) → Fin m → ZMod q × ZMod q) ×
            (Fin (size + 1) → CorruptAuthShare I q) :=
        let gateLast : CorruptAuthShare I q := match line with
          | ⟨.const c, _⟩ => CorruptAuthShare.constShare I c
          | ⟨.add, wires⟩ =>
            CorruptAuthShare.add
              (Wire.elim corruptIn st.snd.snd (wires 0))
              (Wire.elim corruptIn st.snd.snd (wires 1))
          | ⟨.mul, _⟩ => default
        (fun g => st.fst (e.symm g), fun g => st.snd.fst (e.symm g),
          Fin.lastCases gateLast st.snd.snd)
      have hreal :
          (ProbComp.eval (sampleProgramTriples q m (p.gate line) alpha)).map
              (realProgramState (p.gate line) I inputs) =
            ((ProbComp.eval (sampleProgramTriples q m p alpha)).map
              (realProgramState p I inputs)).map stepNoMul := by
        rw [eval_sampleProgramTriples, eval_sampleProgramTriples,
          ← PMF.pi_map_comp_equiv _ e, PMF.map_comp, PMF.map_comp]
        refine congrArg (PMF.map · (PMF.pi fun _ : ProgramMulGate (p.gate line) =>
          ProbComp.eval (sampleAuthTriple q m alpha))) (funext fun triples => ?_)
        have hsub : (fun g : ProgramMulGate p =>
            triples ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩) =
            fun g => triples (e g) := rfl
        refine Prod.ext (funext fun g => ?_) (Prod.ext (funext fun g => ?_) (funext fun k => ?_))
        · simp [realProgramState, stepNoMul]
        · simp only [realProgramState, stepNoMul, Function.comp_apply]
          cases he : e.symm g with
          | mk k hk =>
            have hg : g = e ⟨k, hk⟩ := e.symm_apply_eq.mp he
            subst hg
            have hwcast (w : Wire inCount size) :
                Wire.elim inputs
                  (evalAuthProgramWith (p.gate line) inputs triples (fun _ => (0, 0)))
                  w.castSucc =
                Wire.elim inputs
                  (evalAuthProgramWith p inputs (fun gp => triples (e gp)) (fun _ => (0, 0)))
                  w := by
              cases w with
              | input i => rfl
              | gate j => simp [evalAuthProgramWith, hsub]
            have hml : mulLeftWire (e ⟨k, hk⟩) = (mulLeftWire ⟨k, hk⟩).castSucc :=
              mulLeftWire_castSucc p line ⟨k, hk⟩ _
            have hmr : mulRightWire (e ⟨k, hk⟩) = (mulRightWire ⟨k, hk⟩).castSucc :=
              mulRightWire_castSucc p line ⟨k, hk⟩ _
            rw [hml, hmr, hwcast, hwcast]
        · cases k using Fin.lastCases with
          | last =>
            simp only [realProgramState, stepNoMul, Function.comp_apply, Fin.lastCases_last,
              evalAuthProgramWith, hsub]
            rcases line with ⟨op, wires⟩
            cases op with
            | const c => simp [evalAuthGate, CorruptAuthShare.ofAuthShare_constShare]
            | add =>
              simp only [evalAuthGate, CorruptAuthShare.ofAuthShare_add]
              have hw (s : Fin 2) :
                  CorruptAuthShare.ofAuthShare I (Wire.elim inputs
                    (evalAuthProgramWith p inputs (fun gp => triples (e gp)) (fun _ => (0, 0)))
                    (wires s)) =
                  Wire.elim corruptIn (fun k => CorruptAuthShare.ofAuthShare I
                    (evalAuthProgramWith p inputs (fun gp => triples (e gp)) (fun _ => (0, 0)) k))
                    (wires s) := by
                cases wires s <;> rfl
              rw [hw 0, hw 1]
            | mul => exact absurd rfl hmul
          | cast j =>
            simp only [realProgramState, stepNoMul, Function.comp_apply, Fin.lastCases_castSucc,
              evalAuthProgramWith, hsub]
      have hsim :
          ProbComp.eval (simProgramState (p.gate line) I corruptIn) =
            (ProbComp.eval (simProgramState p I corruptIn)).map stepNoMul := by
        simp only [simProgramState, ProbComp.eval_bind, ProbComp.eval_sampleEach,
          ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
        rw [← PMF.pi_map_comp_equiv (ProbComp.eval (sampleSimTriple q m I)) e, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun triplesI => ?_)
        dsimp only [Function.comp_def]
        rw [← PMF.pi_map_comp_equiv
          (PMF.uniformOfFintype ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)) e,
          PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun msgsC => ?_)
        congr 1
        simp only [evalSimProgram, stepNoMul]
        have htsub : (fun g : ProgramMulGate p =>
            triplesI ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩) =
            fun g => triplesI (e g) := rfl
        have hmsub : (fun g : ProgramMulGate p =>
            msgsC ⟨g.val.castSucc, by simpa [Program.lines_gate_castSucc] using g.property⟩) =
            fun g => msgsC (e g) := rfl
        rw [htsub, hmsub]
        refine Prod.ext (funext fun g => by simp)
          (Prod.ext (funext fun g => ?_) (funext fun k => ?_))
        · rcases g with ⟨k, hk⟩
          dsimp only
          cases k using Fin.lastCases with
          | last =>
            exact absurd (by simpa [Program.lines_gate_last] using hk) hmul
          | cast j =>
            have hge : e.symm ⟨j.castSucc, hk⟩ =
                ⟨j, by simpa [Program.lines_gate_castSucc] using hk⟩ := by
              rw [Equiv.symm_apply_eq]; rfl
            simp only [Fin.lastCases_castSucc, hge]
        · cases k using Fin.lastCases with
          | last =>
            simp only [Fin.lastCases_last]
            rcases line with ⟨op, wires⟩
            cases op with
            | const c => rfl
            | add => rfl
            | mul => exact absurd rfl hmul
          | cast j => simp only [Fin.lastCases_castSucc]
      rw [hreal, hsim, ih]

/-- **Exact proper-coalition online-phase simulation (`eval_spdzOnlineReal_eq_sim`):**
for any arithmetic circuit `C`, any proper coalition `I ≠ Finset.univ` (`[NeZero m]`), any MAC
key `alpha`, and any input shares `inputs`, the real online-phase joint distribution over corrupt
triple shares, all `m` parties' broadcast masked-opening shares `(d_{g,j}, e_{g,j})`, corrupt
output shares, and public circuit outputs equals the simulator `spdzOnlineSim` running ONLY on
corrupt input shares and `C.eval (arithInterpretation (ZMod q)) trueInputs`. -/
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
        (Fin C.size → CorruptAuthShare I q)) : AuthCircuitOnlineView C I q m :=
    { corruptTriples := st.fst
      mulMsgs := st.snd.fst
      corruptOutputs := fun j => Wire.elim corruptIn st.snd.snd (C.outputs j)
      publicOutputs := publicOut }
  have hreal :
      ProbComp.eval (spdzOnlineReal C I alpha inputs) =
        ((ProbComp.eval (sampleProgramTriples q m C.program alpha)).map
          (realProgramState C.program I inputs)).map projectView := by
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
        (ProbComp.eval (simProgramState C.program I corruptIn)).map projectView := by
    simp only [spdzOnlineSim, simProgramState, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]
    rfl
  rw [hreal, hsim, eval_realProgramState_eq_sim I hI alpha inputs C.program]

private theorem eval_sumCompl_uniform {q m : ℕ} [NeZero q] [NeZero m] :
    (PMF.uniformOfFintype (((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) → ZMod q × ZMod q)).map
        (fun (f : ((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) → ZMod q × ZMod q) =>
          ∑ j : Fin m, f ⟨j, Finset.mem_compl.mpr (Finset.notMem_empty j)⟩) =
      PMF.uniformOfFintype (ZMod q × ZMod q) := by
  let j₀ : ((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) :=
    ⟨0, Finset.mem_compl.mpr (Finset.notMem_empty 0)⟩
  let E : Finset ((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) := Finset.univ.erase j₀
  let idxEquiv : Fin m ≃ ((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) :=
    { toFun := fun j => ⟨j, Finset.mem_compl.mpr (Finset.notMem_empty j)⟩
      invFun := fun i => i.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let splitEquiv :
      ((((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) → ZMod q × ZMod q)) ≃
      (ZMod q × ZMod q) × (E → ZMod q × ZMod q) :=
    { toFun := fun f =>
        (∑ j : Fin m, f (idxEquiv j), fun k => f k.val)
      invFun := fun (s, rest) k =>
        if hk : k = j₀ then
          s - ∑ i : E, rest i
        else
          rest ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
      left_inv := fun f => by
        ext k
        · by_cases hk : k = j₀
          · subst hk
            simp only [↓reduceDIte]
            have hsum : (∑ j : Fin m, f (idxEquiv j)) =
                ∑ i : ((∅ : Finset (Fin m))ᶜ : Finset (Fin m)), f i :=
              Fintype.sum_equiv idxEquiv _ f (fun _ => rfl)
            rw [hsum, ← Finset.add_sum_erase _ f (Finset.mem_univ j₀), ← Finset.sum_attach E]
            exact add_sub_cancel_right (f j₀).fst _
          · simp [hk]
        · by_cases hk : k = j₀
          · subst hk
            simp only [↓reduceDIte]
            have hsum : (∑ j : Fin m, f (idxEquiv j)) =
                ∑ i : ((∅ : Finset (Fin m))ᶜ : Finset (Fin m)), f i :=
              Fintype.sum_equiv idxEquiv _ f (fun _ => rfl)
            rw [hsum, ← Finset.add_sum_erase _ f (Finset.mem_univ j₀), ← Finset.sum_attach E]
            exact add_sub_cancel_right (f j₀).snd _
          · simp [hk]
      right_inv := fun (s, rest) => by
        refine Prod.ext ?_ (by ext ⟨k, hk⟩ <;> simp [(Finset.mem_erase.mp hk).left])
        dsimp only
        have hsum :
            (∑ j : Fin m,
              (if hk : idxEquiv j = j₀ then s - ∑ i : E, rest i
               else rest ⟨idxEquiv j, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩⟩)) =
            ∑ i : ((∅ : Finset (Fin m))ᶜ : Finset (Fin m)),
              (if hk : i = j₀ then s - ∑ i' : E, rest i'
               else rest ⟨i, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ i⟩⟩) :=
          Fintype.sum_equiv idxEquiv _ _ (fun _ => rfl)
        rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        simp only [↓reduceDIte]
        have hrest :
            (∑ i ∈ Finset.univ.erase j₀,
              if hi : i = j₀ then s - ∑ i' : E, rest i'
              else rest ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩) =
              ∑ i : E, rest i := by
          rw [← Finset.sum_attach E]
          refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ => ?_
          have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).left
          simp [hne]
        rw [hrest, sub_add_cancel] }
  change (PMF.uniformOfFintype _).map (Prod.fst ∘ splitEquiv) = _
  rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv]
  exact PMF.uniformOfFintype_prod_map_fst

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
  have hI : (∅ : Finset (Fin m)) ≠ Finset.univ := by
    intro h
    have : (0 : Fin m) ∈ (∅ : Finset (Fin m)) := h.symm ▸ Finset.mem_univ 0
    exact Finset.notMem_empty 0 this
  have hreal := congrArg (PMF.map fun (v : AuthCircuitOnlineView C ∅ q m) =>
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
    have hsimMsgs : ∀ {size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size)
        (corruptIn : Fin inCount → CorruptAuthShare (∅ : Finset (Fin m)) q)
        (triplesI : ProgramMulGate p → CorruptAuthTriple (∅ : Finset (Fin m)) q)
        (msgsCompl : ProgramMulGate p →
          ((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) → ZMod q × ZMod q)
        (g : ProgramMulGate p) (j : Fin m),
        (evalSimProgram p corruptIn triplesI msgsCompl).snd g j =
          msgsCompl g ⟨j, Finset.mem_compl.mpr (Finset.notMem_empty j)⟩ := by
      intro size p
      induction p with
      | empty => intro _ _ _ g; exact g.val.elim0
      | @gate size' p line ih =>
        intro corruptIn triplesI msgsCompl g j
        rcases g with ⟨k, hk⟩
        cases k using Fin.lastCases with
        | last =>
          simp only [Program.lines_gate_last, Line.mapWires_op] at hk
          rcases line with ⟨op, wires⟩
          cases op with
          | const c => cases hk
          | add => cases hk
          | mul => simp [evalSimProgram, Fin.lastCases_last, simGate]
        | cast j' =>
          simp only [Program.lines_gate_castSucc, Line.mapWires_op] at hk
          have ih' := ih corruptIn
            (fun g => triplesI ⟨g.val.castSucc,
              by simpa [Program.lines_gate_castSucc] using g.property⟩)
            (fun g => msgsCompl ⟨g.val.castSucc,
              by simpa [Program.lines_gate_castSucc] using g.property⟩)
            ⟨j', hk⟩ j
          simpa only [evalSimProgram, Fin.lastCases_castSucc] using ih'
    simp only [spdzOnlineSim, ProbComp.eval_bind, ProbComp.eval_sampleEach, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map]
    have hconst : ∀ (triplesI : ProgramMulGate C.program →
          CorruptAuthTriple (∅ : Finset (Fin m)) q)
        (msgsCompl : ProgramMulGate C.program →
          ((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) → ZMod q × ZMod q),
        (fun g => ∑ j : Fin m, (evalSimProgram C.program
            (fun i => CorruptAuthShare.ofAuthShare ∅ (inputs i)) triplesI msgsCompl).snd g j) =
          fun g => ∑ j : Fin m,
            msgsCompl g ⟨j, Finset.mem_compl.mpr (Finset.notMem_empty j)⟩ := by
      intro triplesI msgsCompl
      funext g
      refine Finset.sum_congr rfl fun j _ => ?_
      exact hsimMsgs C.program _ triplesI msgsCompl g j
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
