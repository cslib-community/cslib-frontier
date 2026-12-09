/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.ActiveSeparation
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Security, Correctness, and Separation for Two-Party GMW in the `fot`-Hybrid Model

This module proves finite-parameter concrete security (`Game.IndistinguishableWithin` under
`ucWithinCalls`), full-circuit additive reconstruction correctness, active-OT separation,
and all-corruption passive realization for `CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC`.

All results are **original library infrastructure** (no cited theorem endpoints) in the
**statistical, unbounded-local-computation, call-bounded, fixed-`2`-party, static-corruption,
pull-only UC port model** (`#6043`, `#11047`, `#4088`), where both `ucWithinCalls`
(`OracleComp.IsQueryBounded`) and `Machine.IsBounded` charge `1` per external oracle query and
private random sample.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GMW2PC.GMWState.WireInv`: inductive additive wire-sharing invariant
  up to `ctrl.gateDone ≤ C_circ.size` linking `(wireShare0, wireShare1)` to
  `C_circ.program.trace Boolean.interpretation`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveProtocol`: `gmwHybrid C_circ` composed with honest
  `fot Bool` sessions (`sessionRouter ∅`), keeping corrupted-party `readView` intact while ruling
  out active OT deviation (`gmwPassiveProtocol C_circ κ ∅ = gmwFotProtocol C_circ κ ∅`).
* `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveSim`: explicit `2`-call-per-activation simulator
  (`gmwPassiveSim_isBounded`) realizing `fsfe (MPC.circuitFunctionality 2 n k C_circ)` across every
  static corruption set `C : Finset (Fin 2)`.

## Main results

* `Cslib.Crypto.Protocols.UC.GMW2PC.maliciousAndEnv_withinCalls`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.not_indistinguishableWithin_gmwFot_andCircuit`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.not_emulatesDummyWithin_gmwFot_andCircuit`: concrete `13`-call
  `Game.IndistinguishableWithin` and `EmulatesDummyWithin` active-OT separation at `C = {0}`
  against every simulator `S`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.wireInv_stepLocalGate`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.wireInv_stepFinishMulGate`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwState_reconstructOutput_eq`: full-circuit additive wire
  reconstruction correctness for arbitrary De Morgan circuits `C_circ`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.exec_gmwFotProtocol_empty_eq`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwFotProtocol_honest_indistinguishableWithin`: exact `0`-error
  concrete UC realization of `fsfe` by `gmwFotProtocol C_circ` under honest execution (`C = ∅`).
* `Cslib.Crypto.Protocols.UC.GMW2PC.exec_gmwPassiveProtocol_eq`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveProtocol_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveProtocol_emulatesDummyWithin`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveProtocol_realizes`: exact `0`-error concrete and
  asymptotic realization of `fsfe` by `gmwPassiveProtocol C_circ` for all `C : Finset (Fin 2)`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.GMW2PC

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.Crypto.Protocols.MPC (circuitFunctionality)
open scoped NNReal

/-! ### Active-OT concrete separation (`C = {0}`, `andCircuit`) -/

/-- `maliciousAndEnv` at `C = {0}` satisfies `ucWithinCalls κ q` for every call budget
`q ≥ 13`. -/
theorem maliciousAndEnv_withinCalls (κ q : ℕ) (hq : 13 ≤ q) (aux : List Bool) :
    ucWithinCalls κ q ⟨{0}, maliciousAndEnv, aux⟩ := by
  have hb : OracleComp.IsQueryBounded (maliciousAndEnv κ aux) 13 := by
    simpa only [Polynomial.eval_C] using maliciousAndEnv_polyBounded κ aux
  exact hb.mono hq

/-- **Concrete active-OT separation (`Game.IndistinguishableWithin`):** for any simulator `S`,
`gmwFotProtocol andCircuit` cannot be `ε`-indistinguishable from
`(fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol` under `ucWithinCalls` whenever some
`(κ, q)` satisfies `13 ≤ q` and `ε κ q < 1`. -/
theorem not_indistinguishableWithin_gmwFot_andCircuit
    (S : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 2) (SFEBackdoorReply 2) ActiveNetQ ActiveNetR)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∃ κ q, 13 ≤ q ∧ ε κ q < 1) :
    ¬ Game.IndistinguishableWithin (ucDummyGame (gmwFotProtocol andCircuit))
      (ucGame (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol S) ucWithinCalls ε := by
  intro hInd
  obtain ⟨κ, q, hq, hlt⟩ := hε
  refine Game.IndistinguishableWithin.not_of_lt κ q ⟨{0}, maliciousAndEnv, []⟩
    (maliciousAndEnv_withinCalls κ q hq []) ?_ hInd
  dsimp only [ucDummyGame, ucGame]
  change ε κ q < UC.advantage (gmwFotProtocol andCircuit)
    (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol
    (dummyAdversary 2 _ _) S {0} maliciousAndEnv κ []
  rwa [advantage_gmwFot_andCircuit_eq_one S κ []]

/-- **Concrete `EmulatesDummyWithin` refutation:** no polynomial simulator budget `pD` achieves
`EmulatesDummyWithin (gmwFotProtocol andCircuit) (fsfe ...).toProtocol pD ε` when
`ε (Polynomial.C 13) κ < 1` at some `κ`. -/
theorem not_emulatesDummyWithin_gmwFot_andCircuit {pD : Polynomial ℕ}
    {ε : Polynomial ℕ → ℕ → ℝ≥0} (hε : ∃ κ, ε (Polynomial.C 13) κ < 1) :
    ¬ EmulatesDummyWithin (gmwFotProtocol andCircuit)
      (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol pD ε := by
  rintro ⟨S, _, hS⟩
  obtain ⟨κ, hlt⟩ := hε
  have hadv := hS {0} maliciousAndEnv (Polynomial.C 13) maliciousAndEnv_polyBounded κ []
  rw [advantage_gmwFot_andCircuit_eq_one S κ []] at hadv
  exact not_le_of_gt hlt hadv

/-! ### Circuit wire-sharing invariant and output reconstruction correctness -/

/-- Inductive additive wire-sharing invariant up to `ctrl.gateDone ≤ C_circ.size`: once both
inputs and input-sharing masks are present, `(wireShare0, wireShare1)` reconstructs
`C_circ.program.trace Boolean.interpretation (BitString.blocksEquiv.symm x)` on every input wire
and every completed gate `< ctrl.gateDone`. -/
structure GMWState.WireInv {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (x : Fin 2 → BitString n) (s : GMWState n C_circ.size) : Prop where
  /-- Party `0` submitted `x 0`. -/
  input0 : s.inputs 0 = some (x 0)
  /-- Party `1` submitted `x 1`. -/
  input1 : s.inputs 1 = some (x 1)
  /-- Party `0`'s input-sharing mask `m₀` is present. -/
  mask0 : (s.ctrl.inMask 0).isSome = true
  /-- Party `1`'s input-sharing mask `m₁` is present. -/
  mask1 : (s.ctrl.inMask 1).isSome = true
  /-- Completed gate cursor stays within `C_circ.size`. -/
  gateDone_le : s.ctrl.gateDone ≤ C_circ.size
  /-- Every completed gate `< ctrl.gateDone` reconstructs `C_circ.program.eval`. -/
  gate_xor_eq : ∀ g : Fin C_circ.size, g.val < s.ctrl.gateDone →
    xor ((s.gateShare0 g).getD false) ((s.gateShare1 g).getD false) =
      C_circ.program.eval Boolean.interpretation (BitString.blocksEquiv.symm x) g

/-- Wire-sharing invariant implies `xor (s.wireShare0 w) (s.wireShare1 w)` equals the circuit
trace at every wire `w` below `s.ctrl.gateDone`. -/
theorem GMWState.WireInv.wireShare_xor_eq {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {x : Fin 2 → BitString n}
    {s : GMWState n C_circ.size} (h : s.WireInv C_circ x) (w : Wire (2 * n) C_circ.size)
    (hw : ∀ g, w = .gate g → g.val < s.ctrl.gateDone) :
    xor (s.wireShare0 w) (s.wireShare1 w) =
      C_circ.program.trace Boolean.interpretation (BitString.blocksEquiv.symm x) w := by
  cases w with
  | input idx =>
    obtain ⟨m₀, hm₀⟩ := Option.isSome_iff_exists.mp h.mask0
    obtain ⟨m₁, hm₁⟩ := Option.isSome_iff_exists.mp h.mask1
    simp only [GMWState.wireShare0, GMWState.wireShare1, wireShare, h.input0, h.input1, hm₀, hm₁]
    exact xor_inputShare x m₀ m₁ idx
  | gate g =>
    exact h.gate_xor_eq g (hw g rfl)

/-- Once all gates have finished (`s.ctrl.gateDone = C_circ.size`), `GMWState.WireInv` yields
exact output reconstruction equal to `circuitFunctionality 2 n k C_circ x i`. -/
theorem gmwState_reconstructOutput_eq {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {x : Fin 2 → BitString n}
    {s : GMWState n C_circ.size} (h : s.WireInv C_circ x)
    (hdone : s.ctrl.gateDone = C_circ.size) (i : Fin 2) :
    s.reconstructOutput C_circ i = circuitFunctionality 2 n k C_circ x i := by
  funext j
  have hlt : ∀ g : Fin C_circ.size,
      C_circ.outputs (finProdFinEquiv (i, j)) = .gate g → g.val < s.ctrl.gateDone :=
    fun g _ => Nat.lt_of_lt_of_eq g.isLt hdone.symm
  simpa [GMWState.reconstructOutput, circuitFunctionality, BitString.block, Circuit.eval] using
    h.wireShare_xor_eq (C_circ.outputs (finProdFinEquiv (i, j))) hlt

private theorem line_eval_eq_of_wireInv {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {x : Fin 2 → BitString n}
    {s : GMWState n C_circ.size} (h : s.WireInv C_circ x)
    (hlt : s.ctrl.gateDone < C_circ.size) :
    let g : Fin C_circ.size := ⟨s.ctrl.gateDone, hlt⟩
    Boolean.interpretation (C_circ.program.lines g).op
      (fun j => xor (s.wireShare0 ((C_circ.program.lines g).wires j))
        (s.wireShare1 ((C_circ.program.lines g).wires j))) =
      C_circ.program.eval Boolean.interpretation (BitString.blocksEquiv.symm x) g := by
  intro g
  rw [← Program.lines_eval]
  dsimp only [Line.eval]
  congr 1
  funext j
  have hrec := h.wireShare_xor_eq ((C_circ.program.lines g).wires j)
    (fun g' hwg => Program.lt_of_lines_wires_eq_gate C_circ.program g j g' hwg)
  rw [hrec]
  cases hw : (C_circ.program.lines g).wires j <;>
    simp only [Function.comp_apply, Wire.elim, Program.trace_gateWire,
      Program.gateFunction_apply, hw]
  rfl

private theorem wireInv_update_gate {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {x : Fin 2 → BitString n}
    {s : GMWState n C_circ.size} (h : s.WireInv C_circ x)
    (hlt : s.ctrl.gateDone < C_circ.size) {c₀ c₁ : Bool} {s' : GMWState n C_circ.size}
    (h0 : s'.inputs 0 = s.inputs 0) (h1 : s'.inputs 1 = s.inputs 1)
    (hgd : s'.ctrl.gateDone = s.ctrl.gateDone + 1) (hmask : s'.ctrl.inMask = s.ctrl.inMask)
    (hs0 : s'.gateShare0 = Function.update s.gateShare0 ⟨s.ctrl.gateDone, hlt⟩ (some c₀))
    (hs1 : s'.gateShare1 = Function.update s.gateShare1 ⟨s.ctrl.gateDone, hlt⟩ (some c₁))
    (heq : xor c₀ c₁ = C_circ.program.eval Boolean.interpretation
      (BitString.blocksEquiv.symm x) ⟨s.ctrl.gateDone, hlt⟩) :
    s'.WireInv C_circ x := by
  let g : Fin C_circ.size := ⟨s.ctrl.gateDone, hlt⟩
  refine ⟨h0 ▸ h.input0, h1 ▸ h.input1, hmask ▸ h.mask0, hmask ▸ h.mask1, hgd ▸ hlt,
    fun g' hg' => ?_⟩
  rw [hgd] at hg'
  by_cases heqg : g' = g
  · subst heqg; simpa [g, hs0, hs1] using heq
  · have hlt' : g'.val < s.ctrl.gateDone := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hg')
      (fun hval => heqg (Fin.ext hval))
    rw [hs0, hs1]
    change xor ((Function.update s.gateShare0 g (some c₀) g').getD false)
      ((Function.update s.gateShare1 g (some c₁) g').getD false) = _
    rw [Function.update_of_ne heqg, Function.update_of_ne heqg]
    exact h.gate_xor_eq g' hlt'

/-- `stepLocalGate` preserves `GMWState.WireInv` on every `.const` and `.not` gate (and is a
no-op on binary gates). -/
theorem wireInv_stepLocalGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {x : Fin 2 → BitString n}
    {s : GMWState n C_circ.size} (h : s.WireInv C_circ x)
    (hlt : s.ctrl.gateDone < C_circ.size) :
    (stepLocalGate C_circ s hlt).WireInv C_circ x := by
  let g : Fin C_circ.size := ⟨s.ctrl.gateDone, hlt⟩
  have hline := line_eval_eq_of_wireInv h hlt
  dsimp only [stepLocalGate]
  cases hln : C_circ.program.lines g with
  | mk op ws =>
    cases op with
    | const b =>
      refine wireInv_update_gate h hlt rfl rfl rfl rfl rfl rfl ?_
      rw [← hline, hln]
      simp [Boolean.interpretation]
    | not =>
      refine wireInv_update_gate h hlt rfl rfl rfl rfl rfl rfl ?_
      rw [← hline, hln]
      simp only [Boolean.interpretation]
      cases s.wireShare0 (ws 0) <;> cases s.wireShare1 (ws 0) <;> rfl
    | and => exact h
    | or => exact h

/-- `stepFinishMulGate` with valid OT deliveries `(xor r (a₀ && b₁), xor sc (a₁ && b₀))`
advances and preserves `GMWState.WireInv` on `.and` and `.or` gates. -/
theorem wireInv_stepFinishMulGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {x : Fin 2 → BitString n}
    {s : GMWState n C_circ.size} (h : s.WireInv C_circ x)
    (hlt : s.ctrl.gateDone < C_circ.size) {op : BinaryGate}
    {w₀ w₁ : Wire (2 * n) C_circ.size}
    (hbw : binaryWires (C_circ.program.lines ⟨s.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁)) :
    let g : Fin C_circ.size := ⟨s.ctrl.gateDone, hlt⟩
    let masks := (s.gateMasks g).getD ⟨false, false⟩
    let t₀ := xor masks.fstBit (s.wireShare0 w₀ && s.wireShare1 w₁)
    let t₁ := xor masks.sndBit (s.wireShare1 w₀ && s.wireShare0 w₁)
    (stepFinishMulGate s g op w₀ w₁ (some (.delivered t₀)) (some (.delivered t₁))).WireInv
      C_circ x := by
  intro g masks t₀ t₁
  have hline := line_eval_eq_of_wireInv h hlt
  dsimp only [stepFinishMulGate]
  refine wireInv_update_gate h hlt rfl rfl rfl rfl rfl rfl ?_
  rw [← hline]
  change binaryWires (C_circ.program.lines g) = some (op, w₀, w₁) at hbw
  cases hln : C_circ.program.lines g with
  | mk op₀ ws₀ =>
    rw [hln] at hbw
    cases op₀ with
    | const _ => simp only [binaryWires] at hbw; cases hbw
    | not => simp only [binaryWires] at hbw; cases hbw
    | and =>
      simp only [binaryWires, Option.some.injEq, Prod.mk.injEq] at hbw
      rcases hbw with ⟨h1, h2, h3⟩; subst h1
      dsimp only [t₀, t₁, masks]
      rw [← h2, ← h3]
      simpa [Boolean.interpretation] using
        xor_mulShare_and (s.wireShare0 (ws₀ 0)) (s.wireShare0 (ws₀ 1))
          (s.wireShare1 (ws₀ 0)) (s.wireShare1 (ws₀ 1)) masks.fstBit masks.sndBit
    | or =>
      simp only [binaryWires, Option.some.injEq, Prod.mk.injEq] at hbw
      rcases hbw with ⟨h1, h2, h3⟩; subst h1
      dsimp only [t₀, t₁, masks]
      rw [← h2, ← h3]
      simpa [Boolean.interpretation] using
        xor_mulShare_or (s.wireShare0 (ws₀ 0)) (s.wireShare0 (ws₀ 1))
          (s.wireShare1 (ws₀ 0)) (s.wireShare1 (ws₀ 1)) masks.fstBit masks.sndBit

/-! ### Passive-OT hybrid composition and unified simulator -/

/-- Passive-OT composition of `gmwHybrid C_circ` with honest `fot Bool` sessions
(`sessionRouter ∅`). Unlike `gmwFotProtocol`, `sessionRouter ∅` prevents active OT table
injection or party-`1` OT receiver drops while preserving corrupted-party `readView` inspection
under `corruptRouter C`; at `C = ∅` both protocols are definitionally equal. -/
@[expose] noncomputable def gmwPassiveProtocol {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) :
    Protocol 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (MultiNetQ (2 * C_circ.size) GMWNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor))
      (GMWNetR n k C_circ.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply) :=
  fun κ C =>
    (multiHybridWrap (gmwHybrid C_circ κ C)).comp
      (sessionRouter ∅ fun (_ : Fin (2 * C_circ.size)) => (fot Bool).toProtocol κ ∅)

/-- At `C = ∅`, `gmwPassiveProtocol C_circ` is definitionally equal to `gmwFotProtocol C_circ`.
-/
@[simp] theorem gmwPassiveProtocol_empty {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) :
    gmwPassiveProtocol C_circ κ ∅ = gmwFotProtocol C_circ κ ∅ := rfl

private abbrev PassiveNetQ (gCount n : ℕ) : Type :=
  RoutedNetQ 2 (SFEInput (BitString n))
    (MultiNetQ (2 * gCount) GMWNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor))

private abbrev PassiveNetR (gCount n k : ℕ) : Type :=
  RoutedNetR (SFEOutput (BitString k))
    (GMWNetR n k gCount ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)

@[ext]
private structure GMWPassiveSimState (n k gCount : ℕ) : Type where
  hasMask : Fin 2 → Bool := fun _ => false
  gateDone : ℕ := 0
  curPrep : Bool := false
  delivered : Fin 2 → Bool := fun _ => false
  aborted : Bool := false
  in0 : Option (BitString n) := none
  in1 : Option (BitString n) := none
  masks : Fin 2 → Option (BitString n) := fun _ => none
  gateMasks : Fin gCount → Option BitPair := fun _ => none
  gateShare0 : Fin gCount → Option Bool := fun _ => none
  gateShare1 : Fin gCount → Option Bool := fun _ => none
  gateOTSent : Fin gCount → Option OTPair := fun _ => none
  gateOTChoices : Fin gCount → Option BitPair := fun _ => none
  gateOTPending : Fin gCount → Option BitPair := fun _ => none
  gateOTOut : Fin gCount → Option BitPair := fun _ => none
  peerOut0 : Option (BitString k) := none
  peerOut1 : Option (BitString k) := none
  ot : Fin (2 * gCount) → OTStatus := fun _ => ⟨false, false, false, false⟩

private def GMWPassiveSimState.inputsShared {n k gCount : ℕ}
    (s : GMWPassiveSimState n k gCount) : Bool :=
  s.hasMask 0 && s.hasMask 1

private def GMWPassiveSimState.canStepGate {n k gCount : ℕ}
    (s : GMWPassiveSimState n k gCount) : Bool :=
  !s.aborted && s.inputsShared && !s.curPrep

private def GMWPassiveSimState.canFinishMul {n k gCount : ℕ}
    (s : GMWPassiveSimState n k gCount) : Bool :=
  !s.aborted && s.inputsShared && s.curPrep

private def GMWPassiveSimState.canDeliver {n k gCount : ℕ}
    (s : GMWPassiveSimState n k gCount) : Bool :=
  !s.aborted && s.inputsShared && decide (s.gateDone = gCount)

private def GMWPassiveSimState.wireShare0 {n k gCount : ℕ}
    (s : GMWPassiveSimState n k gCount) : Wire (2 * n) gCount → Bool :=
  wireShare (inputShare0 s.in0 (s.masks 0) (s.masks 1)) s.gateShare0

private def GMWPassiveSimState.wireShare1 {n k gCount : ℕ}
    (s : GMWPassiveSimState n k gCount) : Wire (2 * n) gCount → Bool :=
  wireShare (inputShare1 s.in1 (s.masks 0) (s.masks 1)) s.gateShare1

private def GMWPassiveSimState.extractView {n k gCount : ℕ}
    (s : GMWPassiveSimState n k gCount) (i : Fin 2) : GMWPartyView n k gCount :=
  if i = 0 then
    .party0 {
      input := s.in0
      ownMask := s.masks 0
      peerInShare := s.masks 1
      gateMasks := s.gateMasks
      wireShares := s.gateShare0
      otSent := s.gateOTSent
      peerOutShare := s.peerOut0 }
  else
    .party1 {
      input := s.in1
      ownMask := s.masks 1
      peerInShare := s.masks 0
      wireShares := s.gateShare1
      otChoices := s.gateOTChoices
      otReceived := s.gateOTOut
      peerOutShare := s.peerOut1 }

private def stepOTStatus (q : OTBackdoor) (st : OTStatus) : OTBackdoorReply × OTStatus :=
  match q with
  | .query => (.status st, st)
  | .deliver =>
    if st.senderReady && st.receiverReady && !st.aborted then
      (.ack, { st with delivered := true })
    else (.ack, st)
  | .abort =>
    if !st.delivered then (.ack, { st with aborted := true }) else (.ack, st)

private def stepOTState (q : OTBackdoor) (st : OTState Bool) : OTState Bool :=
  match q with
  | .query => st
  | .deliver =>
    if st.senderMsgs.isSome && st.receiverChoice.isSome && !st.aborted then
      { st with delivered := true }
    else st
  | .abort => if !st.delivered then { st with aborted := true } else st

private theorem stepOTState_fields (q : OTBackdoor) (st : OTState Bool) :
    (stepOTState q st).senderMsgs = st.senderMsgs ∧
      (stepOTState q st).receiverChoice = st.receiverChoice ∧
      (stepOTState q st).status = (stepOTStatus q st.status).2 := by
  cases q <;> dsimp only [stepOTState, stepOTStatus, OTState.status] <;> (try split_ifs) <;> simp

private def prepMulOT {gCount : ℕ} (ot : Fin (2 * gCount) → OTState Bool)
    (g₀ : Fin gCount) (a₀ b₀ a₁ b₁ r sc : Bool) : Fin (2 * gCount) → OTState Bool :=
  let ot1 := Function.update ot (slot g₀ false)
    (if (ot (slot g₀ false)).senderMsgs.isNone then
      { ot (slot g₀ false) with senderMsgs := some ⟨r, xor r a₀⟩ }
    else ot (slot g₀ false))
  let ot2 := Function.update ot1 (slot g₀ true)
    (if (ot1 (slot g₀ true)).senderMsgs.isNone then
      { ot1 (slot g₀ true) with senderMsgs := some ⟨sc, xor sc b₀⟩ }
    else ot1 (slot g₀ true))
  let ot3 := Function.update ot2 (slot g₀ false)
    (if (ot2 (slot g₀ false)).receiverChoice.isNone then
      { ot2 (slot g₀ false) with receiverChoice := some b₁ }
    else ot2 (slot g₀ false))
  Function.update ot3 (slot g₀ true)
    (if (ot3 (slot g₀ true)).receiverChoice.isNone then
      { ot3 (slot g₀ true) with receiverChoice := some a₁ }
    else ot3 (slot g₀ true))

private def simStepEvalLocalGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    (s : GMWPassiveSimState n k C_circ.size) : GMWPassiveSimState n k C_circ.size :=
  if s.canStepGate then
    if hlt : s.gateDone < C_circ.size then
      let g : Fin C_circ.size := ⟨s.gateDone, hlt⟩
      match C_circ.program.lines g with
      | ⟨.const b, _⟩ =>
        { s with
          gateDone := s.gateDone + 1
          curPrep := false
          gateShare0 := if 0 ∈ C then Function.update s.gateShare0 g (some b) else s.gateShare0
          gateShare1 :=
            if 1 ∈ C then Function.update s.gateShare1 g (some false) else s.gateShare1 }
      | ⟨.not, ws⟩ =>
        { s with
          gateDone := s.gateDone + 1
          curPrep := false
          gateShare0 := if 0 ∈ C then Function.update s.gateShare0 g
            (some !(s.wireShare0 (ws 0))) else s.gateShare0
          gateShare1 := if 1 ∈ C then Function.update s.gateShare1 g
            (some (s.wireShare1 (ws 0))) else s.gateShare1 }
      | ⟨.and, _⟩ | ⟨.or, _⟩ => s
    else s
  else s

private noncomputable def simStepPrepMulGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    (s : GMWPassiveSimState n k C_circ.size) :
    ProbOracleComp
      (netSpec (RoutedNetQ 2 (SFEInput (BitString n)) (SFEBackdoor 2))
        (RoutedNetR (SFEOutput (BitString k)) (SFEBackdoorReply 2)))
      ((GMWNetR n k C_circ.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply) ×
        GMWPassiveSimState n k C_circ.size) :=
  if s.canStepGate then
    if hlt : s.gateDone < C_circ.size then
      let g : Fin C_circ.size := ⟨s.gateDone, hlt⟩
      match binaryWires (C_circ.program.lines g) with
      | some (_, w₀, w₁) =>
        let ot1 := Function.update s.ot (slot g false)
          { s.ot (slot g false) with senderReady := true, receiverReady := true }
        let ot2 := Function.update ot1 (slot g true)
          { ot1 (slot g true) with senderReady := true, receiverReady := true }
        if 0 ∈ C then do
          let r ← ProbOracleComp.sample ($ᵗ Bool)
          let sc ← ProbOracleComp.sample ($ᵗ Bool)
          let a₀ := s.wireShare0 w₀
          let b₀ := s.wireShare0 w₁
          let a₁ := s.wireShare1 w₀
          let b₁ := s.wireShare1 w₁
          let pend := if 1 ∈ C then Function.update s.gateOTPending g
            (some ⟨xor r (a₀ && b₁), xor sc (a₁ && b₀)⟩) else s.gateOTPending
          let ch := if 1 ∈ C then Function.update s.gateOTChoices g (some ⟨b₁, a₁⟩)
            else s.gateOTChoices
          return (.inl .ack, { s with
            curPrep := true
            gateMasks := Function.update s.gateMasks g (some ⟨r, sc⟩)
            gateOTSent := Function.update s.gateOTSent g
              (some ⟨⟨r, xor r a₀⟩, ⟨sc, xor sc b₀⟩⟩)
            gateOTChoices := ch
            gateOTPending := pend
            ot := ot2 })
        else if 1 ∈ C then do
          let t₀ ← ProbOracleComp.sample ($ᵗ Bool)
          let t₁ ← ProbOracleComp.sample ($ᵗ Bool)
          return (.inl .ack, { s with
            curPrep := true
            gateOTChoices := Function.update s.gateOTChoices g
              (some ⟨s.wireShare1 w₁, s.wireShare1 w₀⟩)
            gateOTPending := Function.update s.gateOTPending g (some ⟨t₀, t₁⟩)
            ot := ot2 })
        else
          pure (.inl .ack, { s with curPrep := true, ot := ot2 })
      | none => pure (.inl .ack, s)
    else pure (.inl .ack, s)
  else pure (.inl .ack, s)

private def simStepFinishMulGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    (s : GMWPassiveSimState n k C_circ.size) :
    ProbOracleComp
      (netSpec (RoutedNetQ 2 (SFEInput (BitString n)) (SFEBackdoor 2))
        (RoutedNetR (SFEOutput (BitString k)) (SFEBackdoorReply 2)))
      ((GMWNetR n k C_circ.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply) ×
        GMWPassiveSimState n k C_circ.size) :=
  if s.canFinishMul then
    if hlt : s.gateDone < C_circ.size then
      let g : Fin C_circ.size := ⟨s.gateDone, hlt⟩
      match binaryWires (C_circ.program.lines g) with
      | some (op, w₀, w₁) =>
        let st0 := s.ot (slot g false)
        let st1 := s.ot (slot g true)
        if st0.aborted || st1.aborted then do
          let _ ← ProbOracleComp.query (.inr .abort)
          return (.inl .ack, { s with aborted := true })
        else if st0.delivered && st1.delivered then
          let masks := (s.gateMasks g).getD ⟨false, false⟩
          let pend := (s.gateOTPending g).getD ⟨false, false⟩
          let gs0 := if 0 ∈ C then Function.update s.gateShare0 g
            (some (mulShare0 op (s.wireShare0 w₀) (s.wireShare0 w₁) masks.fstBit masks.sndBit))
            else s.gateShare0
          let gs1 := if 1 ∈ C then Function.update s.gateShare1 g
            (some (mulShare1 op (s.wireShare1 w₀) (s.wireShare1 w₁) pend.fstBit pend.sndBit))
            else s.gateShare1
          let gout := if 1 ∈ C then Function.update s.gateOTOut g (some pend) else s.gateOTOut
          pure (.inl .ack, { s with
            gateDone := s.gateDone + 1
            curPrep := false
            gateShare0 := gs0
            gateShare1 := gs1
            gateOTOut := gout })
        else pure (.inl .ack, s)
      | none => pure (.inl .ack, s)
    else pure (.inl .ack, s)
  else pure (.inl .ack, s)

private def simStepDeliverOutput {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    (i : Fin 2) (s : GMWPassiveSimState n k C_circ.size) :
    ProbOracleComp
      (netSpec (RoutedNetQ 2 (SFEInput (BitString n)) (SFEBackdoor 2))
        (RoutedNetR (SFEOutput (BitString k)) (SFEBackdoorReply 2)))
      ((GMWNetR n k C_circ.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply) ×
        GMWPassiveSimState n k C_circ.size) :=
  if s.canDeliver then do
    let _ ← ProbOracleComp.query (.inr (.deliver i))
    let s1 := { s with delivered := Function.update s.delivered i true }
    if i ∈ C then do
      let r ← ProbOracleComp.query (.inl (i, .query))
      match r with
      | .inl (some (.output y)) =>
        if i = 0 then
          return (.inl .ack, { s1 with
            peerOut0 := some (fun j =>
              xor (s1.wireShare0 (C_circ.outputs (finProdFinEquiv (0, j)))) (y j)) })
        else
          return (.inl .ack, { s1 with
            peerOut1 := some (fun j =>
              xor (y j) (s1.wireShare1 (C_circ.outputs (finProdFinEquiv (1, j))))) })
      | _ => return (.inl .ack, s1)
    else return (.inl .ack, s1)
  else pure (.inl .ack, s)

private noncomputable def simHandleOuter {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    (gq : GMWNetQ) (s : GMWPassiveSimState n k C_circ.size) :
    ProbOracleComp
      (netSpec (RoutedNetQ 2 (SFEInput (BitString n)) (SFEBackdoor 2))
        (RoutedNetR (SFEOutput (BitString k)) (SFEBackdoorReply 2)))
      ((GMWNetR n k C_circ.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply) ×
        GMWPassiveSimState n k C_circ.size) :=
  match gq with
  | .shareInput i => do
    let r ← ProbOracleComp.query (.inr .query)
    match r with
    | .inr (.status st) =>
      if st.submitted i && !(s.hasMask i) && !s.aborted then
        if 0 ∈ C ∨ 1 ∈ C then do
          let m ← ProbOracleComp.sample ($ᵗ BitString n)
          return (.inl .ack, { s with
            hasMask := Function.update s.hasMask i true
            masks := Function.update s.masks i (some m) })
        else return (.inl .ack, { s with hasMask := Function.update s.hasMask i true })
      else return (.inl .ack, s)
    | _ => return (.inl .ack, s)
  | .evalLocalGate => pure (.inl .ack, simStepEvalLocalGate C_circ C s)
  | .prepMulGate => simStepPrepMulGate C_circ C s
  | .finishMulGate => simStepFinishMulGate C_circ C s
  | .deliverOutput i => simStepDeliverOutput C_circ C i s
  | .abort => do
    let _ ← ProbOracleComp.query (.inr .abort)
    return (.inl .ack, { s with aborted := true })
  | .readView i =>
    if i ∈ C then pure (.inl (.view (some (s.extractView i))), s)
    else pure (.inl (.view none), s)

/-- Explicit `2`-call-per-activation simulator for `gmwPassiveProtocol C_circ` (and hence
`gmwFotProtocol C_circ` at `C = ∅`) realizing `fsfe (circuitFunctionality 2 n k C_circ)`. -/
noncomputable def gmwPassiveSim {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) :
    Adversary 2
      (RoutedNetQ 2 (SFEInput (BitString n))
        (MultiNetQ (2 * C_circ.size) GMWNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))
      (RoutedNetR (SFEOutput (BitString k))
        (GMWNetR n k C_circ.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply))
      (RoutedNetQ 2 (SFEInput (BitString n)) (SFEBackdoor 2))
      (RoutedNetR (SFEOutput (BitString k)) (SFEBackdoorReply 2)) :=
  fun _ C => {
    State := GMWPassiveSimState n k C_circ.size
    init := pure {}
    handle := fun q s =>
      match q with
      | .inl (i, inp) => do
        let s' := if i ∈ C then
            match inp with
            | .input val =>
              if i = 0 then (if s.in0.isNone then { s with in0 := some val } else s)
              else (if s.in1.isNone then { s with in1 := some val } else s)
            | .query => s
          else s
        let r ← ProbOracleComp.query (.inl (i, inp))
        match r with
        | .inl o => return (.inl o, s')
        | .inr _ => return (.inl none, s')
      | .inr (.outer gq) => (fun p => (.inr p.1, p.2)) <$> simHandleOuter C_circ C gq s
      | .inr (.sub _ (.inl _)) => pure (.inr (.inr (.inl none)), s)
      | .inr (.sub j (.inr bq)) =>
        let p := stepOTStatus bq (s.ot j)
        pure (.inr (.inr (.inr p.1)), { s with ot := Function.update s.ot j p.2 })
  }

/-- Every activation of `gmwPassiveSim C_circ` at every `κ` and `C` makes at most `2`
calls (and `0` at initialization). -/
theorem gmwPassiveSim_isBounded {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2)) :
    (gmwPassiveSim C_circ κ C).IsBounded 2 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 2, fun q s => ?_⟩
  rcases q with ⟨i, inp⟩ | ⟨gq | ⟨j, sq⟩⟩
  · refine OracleComp.IsCostBounded.liftBind _ _ 1 fun r => ?_
    cases r <;> exact OracleComp.IsCostBounded.pure _ 1
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    cases gq with
    | shareInput i =>
      refine OracleComp.IsCostBounded.liftBind _ _ 1 fun r => ?_
      rcases r with _ | _ | st <;> try exact OracleComp.IsCostBounded.pure _ 1
      dsimp only
      split_ifs <;> first
        | exact OracleComp.IsCostBounded.pure _ 1
        | exact (Machine.isQueryBounded_sample (ProbComp.isQueryBounded_uniform _)).bind
            fun _ => OracleComp.IsCostBounded.pure _ 0
    | evalLocalGate | readView _ =>
      dsimp only [simHandleOuter]; try split_ifs
      all_goals exact OracleComp.IsCostBounded.pure _ 2
    | prepMulGate =>
      dsimp only [simHandleOuter, simStepPrepMulGate]
      by_cases h1 : s.canStepGate <;> simp only [h1, Bool.false_eq_true, ↓reduceIte]
      · by_cases h2 : s.gateDone < C_circ.size <;> simp only [h2, ↓reduceDIte]
        · cases binaryWires (C_circ.program.lines ⟨s.gateDone, h2⟩) <;> split_ifs
          all_goals first
            | exact OracleComp.IsCostBounded.pure _ 2
            | exact (Machine.isQueryBounded_sample (ProbComp.isQueryBounded_uniform _)).bind
                fun _ => (Machine.isQueryBounded_sample
                  (ProbComp.isQueryBounded_uniform _)).bind fun _ =>
                    OracleComp.IsCostBounded.pure _ 0
        · exact OracleComp.IsCostBounded.pure _ 2
      · exact OracleComp.IsCostBounded.pure _ 2
    | finishMulGate =>
      dsimp only [simHandleOuter, simStepFinishMulGate]
      by_cases h1 : s.canFinishMul <;> simp only [h1, Bool.false_eq_true, ↓reduceIte]
      · by_cases h2 : s.gateDone < C_circ.size <;> simp only [h2, ↓reduceDIte]
        · cases binaryWires (C_circ.program.lines ⟨s.gateDone, h2⟩) <;> split_ifs
          all_goals first
            | exact OracleComp.IsCostBounded.pure _ 2
            | exact OracleComp.IsCostBounded.liftBind _ _ 1 fun _ =>
                OracleComp.IsCostBounded.pure _ 1
        · exact OracleComp.IsCostBounded.pure _ 2
      · exact OracleComp.IsCostBounded.pure _ 2
    | deliverOutput i =>
      dsimp only [simHandleOuter, simStepDeliverOutput]
      by_cases hc : s.canDeliver <;> simp only [hc, Bool.false_eq_true, ↓reduceIte]
      · refine OracleComp.IsCostBounded.liftBind _ _ 1 fun _ => ?_
        by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
        · refine OracleComp.IsCostBounded.liftBind _ _ 0 fun r => ?_
          rcases r with ⟨_ | ⟨_ | _⟩⟩ | _ <;> split_ifs
          all_goals exact OracleComp.IsCostBounded.pure _ 0
        · exact OracleComp.IsCostBounded.pure _ 1
      · exact OracleComp.IsCostBounded.pure _ 2
    | abort =>
      exact OracleComp.IsCostBounded.liftBind _ _ 1 fun _ => OracleComp.IsCostBounded.pure _ 1
  · cases sq <;> exact OracleComp.IsCostBounded.pure _ 2

/-! ### Shared `closeEval` stepping helpers for `gmwPassiveProtocol` -/

private theorem slot_eq_iff {gCount : ℕ} (g₁ g₂ : Fin gCount) (b₁ b₂ : Bool) :
    slot g₁ b₁ = slot g₂ b₂ ↔ g₁ = g₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    cases b₁ <;> cases b₂
    · exact ⟨Fin.ext (by have hv := congrArg Fin.val h; simp [slot] at hv; omega), rfl⟩
    · exfalso; have hv := congrArg Fin.val h; simp [slot] at hv; omega
    · exfalso; have hv := congrArg Fin.val h; simp [slot] at hv; omega
    · exact ⟨Fin.ext (by have hv := congrArg Fin.val h; simp [slot] at hv; omega), rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem slot_false_ne_true {gCount : ℕ} (g₁ g₂ : Fin gCount) :
    slot g₁ false ≠ slot g₂ true := fun h => by
  have := (slot_eq_iff g₁ g₂ false true).mp h
  cases this.2

private theorem slot_true_ne_false {gCount : ℕ} (g₁ g₂ : Fin gCount) :
    slot g₁ true ≠ slot g₂ false := fun h => by
  have := (slot_eq_iff g₁ g₂ true false).mp h
  cases this.2

private theorem closeEval_runFrom_liftMultiParty_pure {m n : ℕ}
    {SubIn SubOut NQ NR α : Type} (C : Finset (Fin n))
    (φ : Fin m → Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR))
    (x : α) (s : (sessionRouter C φ).State) :
    Machine.closeEval ((sessionRouter C φ).runFrom (liftMultiParty (pure x)) s) =
      PMF.pure (x, s) := by
  rw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure]

private theorem closeEval_runFrom_sessionRouter_query {m n : ℕ} {In Out NQ NR : Type}
    (C : Finset (Fin n)) (φ : Fin m → Machine OracleSpec.empty (protocolSpec n In Out NQ NR))
    (j : Fin m) (q : (Fin n × In) ⊕ RoutedNetQ n In NQ)
    (s : (sessionRouter C φ).State)
    (r : (protocolSpec n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)) q)
    (s' : (φ j).State)
    (h : Machine.closeEval (((corruptRouter C (φ j)).handle q).run (s j)) = PMF.pure (r, s')) :
    Machine.closeEval ((sessionRouter C φ).runFrom (ProbOracleComp.query (j, q)) s) =
      PMF.pure (r, Function.update s j s') := by
  rw [Machine.runFrom_query]
  dsimp only [sessionRouter]
  erw [SSP.parFin_handle]
  erw [Machine.closeEval_map, h, PMF.pure_map]
  rfl

private theorem gmwPassive_closeEval_inl {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (inp : SFEInput (BitString n))
    (g : GMWState n C_circ.size) (ot : Fin (2 * C_circ.size) → OTState Bool) :
    Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inl (i, inp))).run (g, ot)) =
      if i ∈ C then PMF.pure (none, (g, ot))
      else
        let r := match inp with
          | .input val =>
            if (g.inputs i).isNone then
              (none, { g with inputs := Function.update g.inputs i (some val) })
            else (none, g)
          | .query => (g.partyOutput C_circ i, g)
        PMF.pure (r.1, (r.2, ot)) := by
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]
    rw [corruptRouter_handle_inl_of_mem _ _ hi]
    exact Machine.closeEval_pure _
  · simp only [hi, ↓reduceIte]
    rw [corruptRouter_handle_inl_of_notMem _ _ hi]
    dsimp only [gmwPassiveProtocol]
    erw [Machine.closeEval_comp_handle, multiHybridWrap_handle_inl]
    cases inp with
    | input val =>
      dsimp only [gmwHybrid, StateT.run]
      split_ifs <;> erw [closeEval_runFrom_liftMultiParty_pure, PMF.pure_map] <;> rfl
    | query =>
      dsimp only [gmwHybrid, StateT.run]
      erw [closeEval_runFrom_liftMultiParty_pure, PMF.pure_map]
      rfl

private theorem gmwPassive_closeEval_inr_inl {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (inp : SFEInput (BitString n))
    (g : GMWState n C_circ.size) (ot : Fin (2 * C_circ.size) → OTState Bool) :
    Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inl (i, inp)))).run (g, ot)) =
      if i ∈ C then
        let r := match inp with
          | .input val =>
            if (g.inputs i).isNone then
              (none, { g with inputs := Function.update g.inputs i (some val) })
            else (none, g)
          | .query => (g.partyOutput C_circ i, g)
        PMF.pure (.inl r.1, (r.2, ot))
      else PMF.pure (.inl none, (g, ot)) := by
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]
    rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
    dsimp only [gmwPassiveProtocol]
    erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_comp_handle,
      multiHybridWrap_handle_inl]
    cases inp with
    | input val =>
      dsimp only [gmwHybrid, StateT.run]
      split_ifs <;>
        · erw [closeEval_runFrom_liftMultiParty_pure, PMF.pure_map, PMF.pure_map]
          rfl
    | query =>
      dsimp only [gmwHybrid, StateT.run]
      erw [closeEval_runFrom_liftMultiParty_pure, PMF.pure_map, PMF.pure_map]
      rfl
  · simp only [hi, ↓reduceIte]
    rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
    exact Machine.closeEval_pure _

private theorem fot_empty_closeEval_inr (κ : ℕ) (sq : RoutedNetQ 2 (OTInput Bool) OTBackdoor)
    (st : OTState Bool) :
    Machine.closeEval (((corruptRouter ∅ ((fot Bool).toProtocol κ ∅)).handle (.inr sq)).run st) =
      match sq with
      | .inl _ => PMF.pure (.inl none, st)
      | .inr bq => PMF.pure (.inr (stepOTStatus bq st.status).1, stepOTState bq st) := by
  rcases sq with ⟨i, x⟩ | bq
  · rw [corruptRouter_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty i)]
    exact Machine.closeEval_pure _
  · rw [corruptRouter_handle_inr_inr]
    erw [StateT.run_map]
    cases bq <;> dsimp only [IdealFunctionality.toProtocol, fot, StateT.run, stepOTStatus,
      stepOTState, OTState.status] <;>
      first
        | erw [ProbOracleComp.sample_pure, map_pure, Machine.closeEval_pure]
        | (split_ifs <;> erw [ProbOracleComp.sample_pure, map_pure, Machine.closeEval_pure])

private theorem gmwPassive_closeEval_inr_inr_sub {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (j : Fin (2 * C_circ.size)) (sq : RoutedNetQ 2 (OTInput Bool) OTBackdoor)
    (g : GMWState n C_circ.size) (ot : Fin (2 * C_circ.size) → OTState Bool) :
    Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.sub j sq)))).run (g, ot)) =
      match sq with
      | .inl _ => PMF.pure (.inr (.inr (.inl none)), (g, ot))
      | .inr bq =>
        PMF.pure (.inr (.inr (.inr (stepOTStatus bq (ot j).status).1)),
          (g, Function.update ot j (stepOTState bq (ot j)))) := by
  rw [corruptRouter_handle_inr_inr]
  dsimp only [gmwPassiveProtocol]
  erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_comp_handle,
    multiHybridWrap_handle_inr_sub, Machine.runFrom_map, Machine.closeEval_map]
  rcases sq with ⟨i, x⟩ | bq
  · erw [closeEval_runFrom_sessionRouter_query ∅ (fun _ => (fot Bool).toProtocol κ ∅)
        j (.inr (.inl (i, x))) ot _ _ (fot_empty_closeEval_inr κ (.inl (i, x)) (ot j)),
      PMF.pure_map, PMF.pure_map, PMF.pure_map]
    simp only [Equiv.prodAssoc_apply, Prod.map]
    erw [id_eq, Function.update_eq_self]
  · erw [closeEval_runFrom_sessionRouter_query ∅ (fun _ => (fot Bool).toProtocol κ ∅)
        j (.inr (.inr bq)) ot _ _ (fot_empty_closeEval_inr κ (.inr bq) (ot j)),
      PMF.pure_map, PMF.pure_map, PMF.pure_map]
    rfl

private theorem gmwPassive_closeEval_inr_inr_outer {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (gq : GMWNetQ) (g : GMWState n C_circ.size) (ot : Fin (2 * C_circ.size) → OTState Bool) :
    Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer gq)))).run (g, ot)) =
      (Machine.closeEval ((sessionRouter ∅ fun (_ : Fin (2 * C_circ.size)) =>
          (fot Bool).toProtocol κ ∅).runFrom
          (liftMultiParty (((gmwHybrid C_circ κ C).handle (.inr gq)).run g)) ot)).map
        fun x => (.inr (.inl x.1.1), (x.1.2, x.2)) := by
  rw [corruptRouter_handle_inr_inr]
  dsimp only [gmwPassiveProtocol]
  erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_comp_handle,
    multiHybridWrap_handle_inr_outer, Machine.runFrom_map, Machine.closeEval_map,
    PMF.map_comp, PMF.map_comp]
  rfl

private theorem gmwPassive_mem_inl {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} {inp : SFEInput (BitString n)}
    {g : GMWState n C_circ.size} {ot : Fin (2 * C_circ.size) → OTState Bool}
    {y : protocolSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (PassiveNetQ C_circ.size n) (PassiveNetR C_circ.size n k) (.inl (i, inp)) ×
      (GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool))}
    (hy : y ∈ (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
      (.inl (i, inp))).run (g, ot))).support) :
    y ∈ (if i ∈ C then PMF.pure ((none : Option (SFEOutput (BitString k))), (g, ot))
      else
        let r := match inp with
          | .input val =>
            if (g.inputs i).isNone then
              (none, { g with inputs := Function.update g.inputs i (some val) })
            else (none, g)
          | .query => (g.partyOutput C_circ i, g)
        PMF.pure (r.1, (r.2, ot))).support := by
  erw [gmwPassive_closeEval_inl] at hy; exact hy

private theorem gmwPassive_mem_inr_inl {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} {inp : SFEInput (BitString n)}
    {g : GMWState n C_circ.size} {ot : Fin (2 * C_circ.size) → OTState Bool}
    {y : protocolSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (PassiveNetQ C_circ.size n) (PassiveNetR C_circ.size n k) (.inr (.inl (i, inp))) ×
      (GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool))}
    (hy : y ∈ (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
      (.inr (.inl (i, inp)))).run (g, ot))).support) :
    y ∈ (if i ∈ C then
        let r := match inp with
          | .input val =>
            if (g.inputs i).isNone then
              (none, { g with inputs := Function.update g.inputs i (some val) })
            else (none, g)
          | .query => (g.partyOutput C_circ i, g)
        PMF.pure ((.inl r.1 : PassiveNetR C_circ.size n k), (r.2, ot))
      else PMF.pure ((.inl none : PassiveNetR C_circ.size n k), (g, ot))).support := by
  erw [gmwPassive_closeEval_inr_inl] at hy; exact hy

private theorem gmwPassive_mem_inr_inr_sub {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {κ : ℕ} {C : Finset (Fin 2)}
    {j : Fin (2 * C_circ.size)} {sq : RoutedNetQ 2 (OTInput Bool) OTBackdoor}
    {g : GMWState n C_circ.size} {ot : Fin (2 * C_circ.size) → OTState Bool}
    {y : protocolSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (PassiveNetQ C_circ.size n) (PassiveNetR C_circ.size n k) (.inr (.inr (.sub j sq))) ×
      (GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool))}
    (hy : y ∈ (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
      (.inr (.inr (.sub j sq)))).run (g, ot))).support) :
    y ∈ (match sq with
      | .inl _ => PMF.pure ((.inr (.inr (.inl none)) : PassiveNetR C_circ.size n k), (g, ot))
      | .inr bq =>
        PMF.pure ((.inr (.inr (.inr (stepOTStatus bq (ot j).status).1)) :
          PassiveNetR C_circ.size n k), (g, Function.update ot j (stepOTState bq (ot j))))
      ).support := by
  erw [gmwPassive_closeEval_inr_inr_sub] at hy; exact hy

private theorem gmwPassive_mem_inr_inr_outer {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {κ : ℕ} {C : Finset (Fin 2)}
    {gq : GMWNetQ} {g : GMWState n C_circ.size} {ot : Fin (2 * C_circ.size) → OTState Bool}
    {y : protocolSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (PassiveNetQ C_circ.size n) (PassiveNetR C_circ.size n k) (.inr (.inr (.outer gq))) ×
      (GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool))}
    (hy : y ∈ (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
      (.inr (.inr (.outer gq)))).run (g, ot))).support) :
    y ∈ ((Machine.closeEval ((sessionRouter ∅ fun (_ : Fin (2 * C_circ.size)) =>
      (fot Bool).toProtocol κ ∅).runFrom
      (liftMultiParty (((gmwHybrid C_circ κ C).handle (.inr gq)).run g)) ot)).map
      fun x => ((.inr (.inl x.1.1) : PassiveNetR C_circ.size n k),
        (x.1.2, (x.2 : Fin (2 * C_circ.size) → OTState Bool)))).support := by
  erw [gmwPassive_closeEval_inr_inr_outer] at hy; exact hy

private theorem sessionRouter_queryOT_send {m : ℕ} (κ : ℕ)
    (j : Fin m) (msgs : OTMessages Bool) (ot : Fin m → OTState Bool)
    {β : Type} (k : Option (OTOutput Bool) → ProbOracleComp (multiPartySpec m 2 (OTInput Bool)
      (OTOutput Bool)) β) :
    Machine.closeEval ((sessionRouter ∅ fun (_ : Fin m) => (fot Bool).toProtocol κ ∅).runFrom
        (liftMultiParty (queryOT j 0 (.send msgs) >>= k)) ot) =
      Machine.closeEval ((sessionRouter ∅ fun (_ : Fin m) => (fot Bool).toProtocol κ ∅).runFrom
        (liftMultiParty (k none)) (Function.update ot j (if (ot j).senderMsgs.isNone then
          { ot j with senderMsgs := some msgs } else ot j))) := by
  have hi : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty 0
  have hstep : (((corruptRouter ∅ ((fot Bool).toProtocol κ ∅)).handle
      (.inl (0, .send msgs))).run (ot j)) =
      pure (none, if (ot j).senderMsgs.isNone then
        { ot j with senderMsgs := some msgs } else ot j) := by
    rw [corruptRouter_handle_inl_of_notMem _ _ hi]
    dsimp only [IdealFunctionality.toProtocol, fot, StateT.run]
    simp only [ite_true]
    split_ifs <;> exact ProbOracleComp.sample_pure _
  exact closeEval_runFrom_sessionRouter_liftMultiParty_query_pure
    (∅ : Finset (Fin 2)) (fun _ => (fot Bool).toProtocol κ ∅)
    ⟨j, 0, .send msgs⟩ ot none _ k (by rw [hstep]; exact Machine.closeEval_pure _)

private theorem sessionRouter_queryOT_choose {m : ℕ} (κ : ℕ)
    (j : Fin m) (b : Bool) (ot : Fin m → OTState Bool)
    {β : Type} (k : Option (OTOutput Bool) → ProbOracleComp (multiPartySpec m 2 (OTInput Bool)
      (OTOutput Bool)) β) :
    Machine.closeEval ((sessionRouter ∅ fun (_ : Fin m) => (fot Bool).toProtocol κ ∅).runFrom
        (liftMultiParty (queryOT j 1 (.choose b) >>= k)) ot) =
      Machine.closeEval ((sessionRouter ∅ fun (_ : Fin m) => (fot Bool).toProtocol κ ∅).runFrom
        (liftMultiParty (k none)) (Function.update ot j (if (ot j).receiverChoice.isNone then
          { ot j with receiverChoice := some b } else ot j))) := by
  have hi : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty 1
  have hstep : (((corruptRouter ∅ ((fot Bool).toProtocol κ ∅)).handle
      (.inl (1, .choose b))).run (ot j)) =
      pure (none, if (ot j).receiverChoice.isNone then
        { ot j with receiverChoice := some b } else ot j) := by
    rw [corruptRouter_handle_inl_of_notMem _ _ hi]
    dsimp only [IdealFunctionality.toProtocol, fot, StateT.run]
    simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte]
    split_ifs <;> exact ProbOracleComp.sample_pure _
  exact closeEval_runFrom_sessionRouter_liftMultiParty_query_pure
    (∅ : Finset (Fin 2)) (fun _ => (fot Bool).toProtocol κ ∅)
    ⟨j, 1, .choose b⟩ ot none _ k (by rw [hstep]; exact Machine.closeEval_pure _)

private theorem sessionRouter_queryOT_query {m : ℕ} (κ : ℕ)
    (j : Fin m) (ot : Fin m → OTState Bool)
    {β : Type} (k : Option (OTOutput Bool) → ProbOracleComp (multiPartySpec m 2 (OTInput Bool)
      (OTOutput Bool)) β) :
    Machine.closeEval ((sessionRouter ∅ fun (_ : Fin m) => (fot Bool).toProtocol κ ∅).runFrom
        (liftMultiParty (queryOT j 1 .query >>= k)) ot) =
      Machine.closeEval ((sessionRouter ∅ fun (_ : Fin m) => (fot Bool).toProtocol κ ∅).runFrom
        (liftMultiParty (k (ot j).receiverOutput)) ot) := by
  have hi : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty 1
  have hstep : (((corruptRouter ∅ ((fot Bool).toProtocol κ ∅)).handle
      (.inl (1, .query))).run (ot j)) = pure ((ot j).receiverOutput, ot j) := by
    rw [corruptRouter_handle_inl_of_notMem _ _ hi]
    dsimp only [IdealFunctionality.toProtocol, fot, StateT.run]
    simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte]
    exact ProbOracleComp.sample_pure _
  have hres := closeEval_runFrom_sessionRouter_liftMultiParty_query_pure
    (∅ : Finset (Fin 2)) (fun _ => (fot Bool).toProtocol κ ∅)
    ⟨j, 1, .query⟩ ot (ot j).receiverOutput (ot j) k (by rw [hstep]; exact Machine.closeEval_pure _)
  erw [Function.update_eq_self] at hres
  exact hres

private theorem sessionRouter_prepMulOT {gCount : ℕ} (κ : ℕ)
    (g₀ : Fin gCount) (a₀ b₀ a₁ b₁ r sc : Bool) (ot : Fin (2 * gCount) → OTState Bool)
    {β : Type} (k : β) :
    Machine.closeEval ((sessionRouter ∅
        fun (_ : Fin (2 * gCount)) => (fot Bool).toProtocol κ ∅).runFrom
        (liftMultiParty (do
          let _ ← queryOT (slot g₀ false) 0 (.send ⟨r, xor r a₀⟩)
          let _ ← queryOT (slot g₀ true) 0 (.send ⟨sc, xor sc b₀⟩)
          let _ ← queryOT (slot g₀ false) 1 (.choose b₁)
          let _ ← queryOT (slot g₀ true) 1 (.choose a₁)
          pure k)) ot) =
      Machine.closeEval ((sessionRouter ∅
        fun (_ : Fin (2 * gCount)) => (fot Bool).toProtocol κ ∅).runFrom
        (liftMultiParty (pure k)) (prepMulOT ot g₀ a₀ b₀ a₁ b₁ r sc)) := by
  erw [sessionRouter_queryOT_send κ, sessionRouter_queryOT_send κ,
    sessionRouter_queryOT_choose κ, sessionRouter_queryOT_choose κ]
  rfl

private theorem closeEval_runFrom_liftNet_pure {n : ℕ} {In Out Q R α : Type}
    (M : Machine OracleSpec.empty (execSpec n In Out Q R)) (a : α) (s : M.State) :
    Machine.closeEval (M.runFrom (liftNet (pure a)) s) = PMF.pure (a, s) := by
  rw [closeEval_runFrom_liftNet, ProbOracleComp.runWith_pure]

private theorem closeEval_execMachine_inr_backdoor_bind {n : ℕ}
    {In Out BackQ BackR SAdv AdvR : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (κ : ℕ) (C : Finset (Fin n)) (bq : BackQ) (sF : F.State)
    {R' : Type} (f : R' × SAdv → AdvR × SAdv)
    (k : RoutedNetR Out BackR → ProbOracleComp
      (netSpec (RoutedNetQ n In BackQ) (RoutedNetR Out BackR)) (R' × SAdv)) :
    Machine.closeEval
        ((fun x => (x.1.1, (x.1.2, x.2))) <$>
          (corruptRouter C (F.toProtocol κ C)).runFrom
            (liftNet (f <$> (ProbOracleComp.query (.inr bq) >>= k))) sF) =
      (((F.onBackdoor bq).run sF).eval).bind fun (r, sF') =>
        Machine.closeEval
          ((fun x => (x.1.1, (x.1.2, x.2))) <$>
            (corruptRouter C (F.toProtocol κ C)).runFrom (liftNet (f <$> k (.inr r))) sF') := by
  have hmb : (f <$> (ProbOracleComp.query (.inr bq) >>= k)) =
      ProbOracleComp.query (.inr bq) >>= fun r => f <$> k r := by
    erw [map_bind]
  rw [hmb]
  have hib : liftNet (n := n) (In := In) (Out := Out)
      (ProbOracleComp.query (.inr bq) >>= fun r => f <$> k r) =
      liftNet (ProbOracleComp.query (.inr bq)) >>= fun r => liftNet (f <$> k r) := by
    dsimp only [liftNet, Machine.liftRightProgram]
    exact OracleComp.interpret_bind _ _ _
  rw [hib]
  erw [Machine.runFrom_bind, Machine.closeEval_map, Machine.closeEval_bind,
    closeEval_ideal_queryNet_inr, PMF.bind_map, PMF.map_bind]
  refine congrArg (((F.onBackdoor bq).run sF).eval.bind) (funext fun p => ?_)
  dsimp only
  erw [← Machine.closeEval_map]

private theorem closeEval_execMachine_inl_query_bind {n : ℕ}
    {In Out BackQ BackR SAdv AdvR : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (κ : ℕ) (C : Finset (Fin n)) (i : Fin n) (inp : In) (sF : F.State)
    {R' : Type} (f : R' × SAdv → AdvR × SAdv)
    (k : RoutedNetR Out BackR → ProbOracleComp
      (netSpec (RoutedNetQ n In BackQ) (RoutedNetR Out BackR)) (R' × SAdv)) :
    Machine.closeEval
        ((fun x => (x.1.1, (x.1.2, x.2))) <$>
          (corruptRouter C (F.toProtocol κ C)).runFrom
            (liftNet (f <$> (ProbOracleComp.query (.inl (i, inp)) >>= k))) sF) =
      if i ∈ C then
        (((F.onInput i inp).run sF).eval).bind fun (r, sF') =>
          Machine.closeEval
            ((fun x => (x.1.1, (x.1.2, x.2))) <$>
              (corruptRouter C (F.toProtocol κ C)).runFrom (liftNet (f <$> k (.inl r))) sF')
      else
        Machine.closeEval
          ((fun x => (x.1.1, (x.1.2, x.2))) <$>
            (corruptRouter C (F.toProtocol κ C)).runFrom (liftNet (f <$> k (.inl none))) sF) := by
  have hmb : (f <$> (ProbOracleComp.query (.inl (i, inp)) >>= k)) =
      ProbOracleComp.query (.inl (i, inp)) >>= fun r => f <$> k r := by
    erw [map_bind]
  rw [hmb]
  have hib : liftNet (n := n) (In := In) (Out := Out)
      (ProbOracleComp.query (.inl (i, inp)) >>= fun r => f <$> k r) =
      liftNet (ProbOracleComp.query (.inl (i, inp))) >>= fun r => liftNet (f <$> k r) := by
    dsimp only [liftNet, Machine.liftRightProgram]
    exact OracleComp.interpret_bind _ _ _
  rw [hib]
  erw [Machine.runFrom_bind, Machine.closeEval_map, Machine.closeEval_bind,
    closeEval_ideal_queryNet_inl]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]
    erw [PMF.map_bind, PMF.bind_map]
    refine congrArg (((F.onInput i inp).run sF).eval.bind) (funext fun p => ?_)
    erw [Function.comp_apply, ← Machine.closeEval_map]
  · simp only [hi, ↓reduceIte]
    erw [PMF.pure_bind, ← Machine.closeEval_map]

private theorem closeEval_execMachine_inl_query_bind_id {n : ℕ}
    {In Out BackQ BackR SAdv AdvR : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (κ : ℕ) (C : Finset (Fin n)) (i : Fin n) (inp : In) (sF : F.State)
    (k : RoutedNetR Out BackR → ProbOracleComp
      (netSpec (RoutedNetQ n In BackQ) (RoutedNetR Out BackR)) (AdvR × SAdv)) :
    Machine.closeEval
        ((fun x => (x.1.1, (x.1.2, x.2))) <$>
          (corruptRouter C (F.toProtocol κ C)).runFrom
            (liftNet (ProbOracleComp.query (.inl (i, inp)) >>= k)) sF) =
      if i ∈ C then
        (((F.onInput i inp).run sF).eval).bind fun (r, sF') =>
          Machine.closeEval
            ((fun x => (x.1.1, (x.1.2, x.2))) <$>
              (corruptRouter C (F.toProtocol κ C)).runFrom (liftNet (k (.inl r))) sF')
      else
        Machine.closeEval
          ((fun x => (x.1.1, (x.1.2, x.2))) <$>
            (corruptRouter C (F.toProtocol κ C)).runFrom (liftNet (k (.inl none))) sF) := by
  simpa only [id_map] using
    closeEval_execMachine_inl_query_bind F κ C i inp sF id k

/-! ### Real-world invariant `GMWRealInv` and shared state-preservation lemmas -/

private structure GMWRealInv {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)) : Prop where
  mask_imp_input : ∀ i : Fin 2, (s.1.ctrl.inMask i).isSome = true → (s.1.inputs i).isSome = true
  gateDone_le : s.1.ctrl.gateDone ≤ C_circ.size
  wireInv : s.1.ctrl.inputsShared = true → ∃ x : Fin 2 → BitString n, s.1.WireInv C_circ x
  pos_gateDone_inputsShared : 0 < s.1.ctrl.gateDone → s.1.ctrl.inputsShared = true
  curPrep_inputsShared : s.1.ctrl.curPrep = true → s.1.ctrl.inputsShared = true
  delivered_ready : ∀ i : Fin 2,
    s.1.ctrl.delivered i = true → s.1.ctrl.inputsShared = true ∧ s.1.ctrl.gateDone = C_circ.size
  curPrep_mul : s.1.ctrl.curPrep = true → ∃ hlt : s.1.ctrl.gateDone < C_circ.size,
    ∃ op w₀ w₁, binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁)
  ot_unused_ge : ∀ g' : Fin C_circ.size,
    (s.1.ctrl.gateDone < g'.val ∨ (g'.val = s.1.ctrl.gateDone ∧ s.1.ctrl.curPrep = false)) →
    ∀ b : Bool, (s.2 (slot g' b)).senderMsgs = none ∧ (s.2 (slot g' b)).receiverChoice = none
  ot_curPrep : s.1.ctrl.curPrep = true → ∀ (hlt : s.1.ctrl.gateDone < C_circ.size) {op w₀ w₁},
    binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁) →
    let g : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    let masks := (s.1.gateMasks g).getD ⟨false, false⟩
    (s.2 (slot g false)).senderMsgs = some ⟨masks.fstBit, xor masks.fstBit (s.1.wireShare0 w₀)⟩ ∧
    (s.2 (slot g false)).receiverChoice = some (s.1.wireShare1 w₁) ∧
    (s.2 (slot g true)).senderMsgs = some ⟨masks.sndBit, xor masks.sndBit (s.1.wireShare0 w₁)⟩ ∧
    (s.2 (slot g true)).receiverChoice = some (s.1.wireShare1 w₀)
  gateOTOut_ge : ∀ g' : Fin C_circ.size, s.1.ctrl.gateDone ≤ g'.val → s.1.gateOTOut g' = none

private theorem gmwRealInv_inputsShared_eval {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (h : GMWRealInv C_circ s) (his : s.1.ctrl.inputsShared = true) :
    let sF : SFEState 2 (BitString n) :=
      { inputs := s.1.inputs, delivered := s.1.ctrl.delivered, aborted := s.1.ctrl.aborted }
    ∃ x : Fin 2 → BitString n, s.1.WireInv C_circ x ∧
      sF.allSubmitted = true ∧
      sF.eval? (circuitFunctionality 2 n k C_circ) =
        some (circuitFunctionality 2 n k C_circ x) := by
  intro sF
  obtain ⟨x, hx⟩ := h.wireInv his
  refine ⟨x, hx, ?_, ?_⟩
  · have hsub : ∀ i : Fin 2, (sF.inputs i).isSome = true := fun i => by
      fin_cases i <;> simp [sF, hx.input0, hx.input1]
    simp [SFEState.allSubmitted, hsub]
  · have hsub : ∀ i : Fin 2, (sF.inputs i).isSome := fun i => by
      fin_cases i <;> simp [sF, hx.input0, hx.input1]
    dsimp only [SFEState.eval?]
    split_ifs
    congr 2
    funext i
    fin_cases i <;> simp [sF, hx.input0, hx.input1]

private theorem gmwRealInv_partyOutput_eq {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (h : GMWRealInv C_circ s) (i : Fin 2) :
    ({ inputs := s.1.inputs, delivered := s.1.ctrl.delivered, aborted := s.1.ctrl.aborted } :
        SFEState 2 (BitString n)).partyOutput (circuitFunctionality 2 n k C_circ) i =
      s.1.partyOutput C_circ i := by
  dsimp only [SFEState.partyOutput, GMWState.partyOutput]
  by_cases hd : s.1.ctrl.delivered i = true
  · obtain ⟨his, hdone⟩ := h.delivered_ready i hd
    obtain ⟨x, hx, _, hev⟩ := gmwRealInv_inputsShared_eval h his
    simp only [hd, ↓reduceIte]
    rw [hev]
    simp only [Option.map_some, Option.some.injEq, SFEOutput.output.injEq]
    exact (gmwState_reconstructOutput_eq hx hdone i).symm
  · simp [hd]

private theorem gmwRealInv_stepLocalGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (hcan : s.1.ctrl.canStepGate = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) :
    GMWRealInv C_circ (stepLocalGate C_circ s.1 hlt, s.2) := by
  have his : s.1.ctrl.inputsShared = true := by
    simp only [GMWControl.canStepGate, Bool.and_eq_true] at hcan; exact hcan.1.2
  have hcp : s.1.ctrl.curPrep = false := by
    simp only [GMWControl.canStepGate, Bool.and_eq_true, Bool.not_eq_true'] at hcan; exact hcan.2
  obtain ⟨x, hx⟩ := hs.wireInv his
  have hw' := wireInv_stepLocalGate C_circ hx hlt
  dsimp only [stepLocalGate] at hw' ⊢
  cases hln : C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩ with
  | mk op ws =>
    cases op with
    | const _ | not =>
      refine ⟨hs.mask_imp_input, hlt, fun _ => ⟨x, by simpa [hln] using hw'⟩,
        fun _ => his, fun h => by simp at h, fun i hd => ?_,
        fun h => by simp at h, fun g' hg' b => ?_, fun h => by simp at h,
        fun g' hg' => hs.gateOTOut_ge g' (Nat.le_of_succ_le hg')⟩
      · obtain ⟨_, hdone⟩ := hs.delivered_ready i hd; omega
      · refine hs.ot_unused_ge g' ?_ b
        rcases hg' with hgt | ⟨heq, _⟩
        · exact .inl (Nat.lt_trans (Nat.lt_succ_self _) hgt)
        · exact .inl (by dsimp only at heq; omega)
    | and | or => exact hs

private theorem gmwRealInv_delivered_false_of_lt {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (hlt : s.1.ctrl.gateDone < C_circ.size) (i : Fin 2) :
    s.1.ctrl.delivered i = false := by
  by_contra hc; obtain ⟨_, hdone⟩ := hs.delivered_ready i (by simpa using hc); omega

private theorem gmwRealInv_stepPrepMulGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (hcan : s.1.ctrl.canStepGate = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) {op : BinaryGate}
    {w₀ w₁ : Wire (2 * n) C_circ.size}
    (hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁))
    (r sc : Bool) :
    let g₀ : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    GMWRealInv C_circ (stepPrepMulGate s.1 g₀ w₀ w₁ r sc,
      prepMulOT s.2 g₀ (s.1.wireShare0 w₀) (s.1.wireShare0 w₁)
        (s.1.wireShare1 w₀) (s.1.wireShare1 w₁) r sc) := by
  intro g₀
  have his : s.1.ctrl.inputsShared = true := by
    simp only [GMWControl.canStepGate, Bool.and_eq_true] at hcan; exact hcan.1.2
  have hcp : s.1.ctrl.curPrep = false := by
    simp only [GMWControl.canStepGate, Bool.and_eq_true, Bool.not_eq_true'] at hcan; exact hcan.2
  have hu := hs.ot_unused_ge g₀ (.inr ⟨rfl, hcp⟩)
  have hwi : ∀ x, s.1.WireInv C_circ x →
      (stepPrepMulGate s.1 g₀ w₀ w₁ r sc).WireInv C_circ x := fun x hx =>
    ⟨hx.input0, hx.input1, hx.mask0, hx.mask1, hx.gateDone_le, hx.gate_xor_eq⟩
  refine ⟨hs.mask_imp_input, hs.gateDone_le, fun _ => let ⟨x, hx⟩ := hs.wireInv his; ⟨x, hwi x hx⟩,
    fun _ => his, fun _ => his, hs.delivered_ready,
    fun _ => ⟨hlt, op, w₀, w₁, hbw⟩, fun g' hg' b => ?_, fun _ hlt' op' w₀' w₁' hbw' => ?_,
    hs.gateOTOut_ge⟩
  · have hgt : s.1.ctrl.gateDone < g'.val := by
      rcases hg' with hgt | ⟨_, hff⟩
      · exact hgt
      · simp only [stepPrepMulGate] at hff; cases hff
    have hne : g' ≠ g₀ := fun heq => by subst heq; exact Nat.lt_irrefl _ hgt
    have hneF : slot g' b ≠ slot g₀ false := fun h => hne ((slot_eq_iff g' g₀ b false).mp h).1
    have hneT : slot g' b ≠ slot g₀ true := fun h => hne ((slot_eq_iff g' g₀ b true).mp h).1
    simpa only [prepMulOT, Function.update_of_ne hneT, Function.update_of_ne hneF] using
      hs.ot_unused_ge g' (.inl hgt) b
  · have hbw'' : some (op', w₀', w₁') = some (op, w₀, w₁) := hbw'.symm.trans hbw
    simp only [Option.some.injEq, Prod.mk.injEq] at hbw''
    rcases hbw'' with ⟨rfl, rfl, rfl⟩
    dsimp only [stepPrepMulGate, prepMulOT]
    rw [show (⟨s.1.ctrl.gateDone, hlt'⟩ : Fin C_circ.size) = g₀ from rfl]
    simp only [Function.update_of_ne (slot_false_ne_true g₀ g₀),
      Function.update_of_ne (slot_true_ne_false g₀ g₀), Function.update_self,
      (hu false).1, (hu true).1, (hu false).2, (hu true).2, Option.isNone_none, ↓reduceIte,
      Option.getD_some, GMWState.wireShare0, GMWState.wireShare1, and_self]

private theorem gmwRealInv_set_aborted {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) :
    GMWRealInv C_circ ({ s.1 with ctrl := { s.1.ctrl with aborted := true } }, s.2) :=
  ⟨hs.mask_imp_input, hs.gateDone_le,
    fun his => let ⟨x, hx⟩ := hs.wireInv his;
      ⟨x, ⟨hx.input0, hx.input1, hx.mask0, hx.mask1, hx.gateDone_le, hx.gate_xor_eq⟩⟩,
    hs.pos_gateDone_inputsShared, hs.curPrep_inputsShared, hs.delivered_ready, hs.curPrep_mul,
    hs.ot_unused_ge, hs.ot_curPrep, hs.gateOTOut_ge⟩

private theorem ot_select_xor_eq (c x y : Bool) :
    (if c = true then xor x y else x) = xor x (y && c) := by
  cases c <;> simp

private theorem gmwRealInv_stepFinishMulGate_delivered {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (his : s.1.ctrl.inputsShared = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) {op : BinaryGate}
    {w₀ w₁ : Wire (2 * n) C_circ.size}
    (hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁)) :
    let g₀ : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    let masks := (s.1.gateMasks g₀).getD ⟨false, false⟩
    let t₀ := xor masks.fstBit (s.1.wireShare0 w₀ && s.1.wireShare1 w₁)
    let t₁ := xor masks.sndBit (s.1.wireShare1 w₀ && s.1.wireShare0 w₁)
    GMWRealInv C_circ
      (stepFinishMulGate s.1 g₀ op w₀ w₁ (some (.delivered t₀)) (some (.delivered t₁)), s.2) := by
  intro g₀ masks t₀ t₁
  obtain ⟨x, hx⟩ := hs.wireInv his
  have hw' := wireInv_stepFinishMulGate C_circ hx hlt hbw
  dsimp only [stepFinishMulGate] at hw' ⊢
  refine ⟨hs.mask_imp_input, hlt, fun _ => ⟨x, hw'⟩, fun _ => his,
    fun h => by simp at h, fun i hd => ?_,
    fun h => by simp at h, fun g' hg' b => ?_, fun h => by simp at h, fun g' hg' => ?_⟩
  · obtain ⟨_, hdone⟩ := hs.delivered_ready i hd
    omega
  · refine hs.ot_unused_ge g' ?_ b
    rcases hg' with hgt | ⟨heq, _⟩
    · exact .inl (Nat.lt_trans (Nat.lt_succ_self _) hgt)
    · exact .inl (by dsimp only at heq; omega)
  · dsimp only at hg' ⊢
    have hne : g' ≠ g₀ := fun heq => by
      cases heq
      exact absurd hg' (Nat.not_le_of_gt (Nat.lt_succ_self _))
    rw [Function.update_of_ne hne]
    exact hs.gateOTOut_ge g' (Nat.le_of_succ_le hg')

private theorem gmwRealInv_stepFinishMulGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (hcan : s.1.ctrl.canFinishMul = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) {op : BinaryGate}
    {w₀ w₁ : Wire (2 * n) C_circ.size}
    (hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁)) :
    let g₀ : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    GMWRealInv C_circ (stepFinishMulGate s.1 g₀ op w₀ w₁
      (s.2 (slot g₀ false)).receiverOutput (s.2 (slot g₀ true)).receiverOutput, s.2) := by
  intro g₀
  simp only [GMWControl.canFinishMul, Bool.and_eq_true] at hcan
  have his := hcan.1.2
  obtain ⟨hsf, hcf, hst, hct⟩ := hs.ot_curPrep hcan.2 hlt hbw
  dsimp only [OTState.receiverOutput, stepFinishMulGate]
  by_cases hab : (s.2 (slot g₀ false)).aborted || (s.2 (slot g₀ true)).aborted
  · rcases Bool.or_eq_true_iff.mp hab with ha0 | ha1
    · simp only [ha0, ↓reduceIte]
      exact gmwRealInv_set_aborted hs
    · simp only [ha1, ↓reduceIte]
      rcases h0a : (s.2 (slot g₀ false)).aborted with _ | _ <;>
        rcases h0d : (s.2 (slot g₀ false)).delivered with _ | _
      · exact gmwRealInv_set_aborted hs
      · cases (s.2 (slot g₀ false)).senderMsgs <;>
          cases (s.2 (slot g₀ false)).receiverChoice <;> exact gmwRealInv_set_aborted hs
      · exact gmwRealInv_set_aborted hs
      · exact gmwRealInv_set_aborted hs
  · have hab' := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hab)
    simp only [hab'.1, hab'.2, Bool.false_eq_true, ↓reduceIte]
    by_cases hdel : (s.2 (slot g₀ false)).delivered && (s.2 (slot g₀ true)).delivered
    · simp only [Bool.and_eq_true] at hdel
      dsimp only [g₀] at hdel ⊢
      simp only [hdel.1, hdel.2, ↓reduceIte, hsf, hcf, hst, hct, OTMessages.select,
        ot_select_xor_eq, Bool.and_comm (s.1.wireShare0 w₁) (s.1.wireShare1 w₀)]
      exact gmwRealInv_stepFinishMulGate_delivered C_circ hs his hlt hbw
    · have hdel' := Bool.and_eq_false_iff.mp (Bool.eq_false_iff.mpr hdel)
      rcases hdel' with hd0 | hd1
      · simp only [hd0, Bool.false_eq_true, ↓reduceIte]
        rcases h1d : (s.2 (slot g₀ true)).delivered with _ | _ <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
        · exact hs
        · cases (s.2 (slot g₀ true)).senderMsgs <;>
            cases (s.2 (slot g₀ true)).receiverChoice <;> exact hs
      · rcases h0d : (s.2 (slot g₀ false)).delivered with _ | _ <;>
          simp only [hd1, Bool.false_eq_true, ↓reduceIte]
        · exact hs
        · cases (s.2 (slot g₀ false)).senderMsgs <;>
            cases (s.2 (slot g₀ false)).receiverChoice <;> exact hs

private theorem gmwRealInv_gateDone_curPrep_of_inMask_none {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) {i : Fin 2} (hnin : s.1.ctrl.inMask i = none) :
    s.1.ctrl.gateDone = 0 ∧ s.1.ctrl.curPrep = false := by
  have hnot : s.1.ctrl.inputsShared ≠ true := by
    intro his
    simp only [GMWControl.inputsShared, Bool.and_eq_true] at his
    fin_cases i
    · change s.1.ctrl.inMask 0 = none at hnin
      simp [hnin] at his
    · change s.1.ctrl.inMask 1 = none at hnin
      simp [hnin] at his
  refine ⟨?_, ?_⟩
  · by_contra hnz
    exact hnot (hs.pos_gateDone_inputsShared (Nat.pos_of_ne_zero hnz))
  · by_contra hcp
    simp only [Bool.not_eq_false] at hcp
    exact hnot (hs.curPrep_inputsShared hcp)

private theorem passive_keep_shareInput_some {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (i : Fin 2)
    (hc : ((s.1.inputs i).isSome && (s.1.ctrl.inMask i).isNone && !s.1.ctrl.aborted) = true)
    (m : BitString n) :
    GMWRealInv C_circ
      ({ s.1 with ctrl := { s.1.ctrl with inMask := Function.update s.1.ctrl.inMask i (some m) } },
        s.2) := by
  simp only [Bool.and_eq_true] at hc
  have hsubi : (s.1.inputs i).isSome = true := hc.1.1
  have hnin : s.1.ctrl.inMask i = none := Option.isNone_iff_eq_none.mp hc.1.2
  obtain ⟨hg0, hcp0⟩ := gmwRealInv_gateDone_curPrep_of_inMask_none hs hnin
  have hmem (j : Fin 2) : (Function.update s.1.ctrl.inMask i (some m) j).isSome = true →
      (s.1.inputs j).isSome = true := fun hm => by
    by_cases hji : j = i
    · subst hji; exact hsubi
    · exact hs.mask_imp_input j (by simpa [Function.update_of_ne hji] using hm)
  refine ⟨hmem, hs.gateDone_le, fun his => ?_, fun h => by dsimp only at h; omega,
    fun h => absurd h (by simp [hcp0]), fun j hd => ?_,
    fun h => absurd h (by simp [hcp0]), hs.ot_unused_ge, fun h => absurd h (by simp [hcp0]),
    hs.gateOTOut_ge⟩
  · simp only [GMWControl.inputsShared, Bool.and_eq_true] at his
    have h0 := hmem 0 his.1
    have h1 := hmem 1 his.2
    let x : Fin 2 → BitString n :=
      fun p => if p = 0 then (s.1.inputs 0).get h0 else (s.1.inputs 1).get h1
    refine ⟨x, ⟨Option.some_get h0 |>.symm ▸ rfl, ?_, ?_, ?_, hs.gateDone_le, fun g hg => ?_⟩⟩
    · simp [x]
    · simpa [Function.update_apply] using his.1
    · simpa [Function.update_apply] using his.2
    · rw [hg0] at hg; exact absurd hg (Nat.not_lt_zero _)
  · obtain ⟨hs_is, hdone⟩ := hs.delivered_ready j hd
    simp only [GMWControl.inputsShared, Bool.and_eq_true] at hs_is ⊢
    exact ⟨⟨by by_cases hi0 : 0 = i <;> [subst hi0; skip] <;> simp [*, hs_is.1],
      by by_cases hi1 : 1 = i <;> [subst hi1; skip] <;> simp [*, hs_is.2]⟩, hdone⟩

private theorem passive_keep_outer_pure_mem {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {κ : ℕ} {C : Finset (Fin 2)}
    {gq : GMWNetQ} {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (r : GMWNetR n k C_circ.size) {s1' : GMWState n C_circ.size}
    {y : protocolSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (PassiveNetQ C_circ.size n) (PassiveNetR C_circ.size n k) (.inr (.inr (.outer gq))) ×
      (GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool))}
    (hstep : ((gmwHybrid C_circ κ C).handle (.inr gq)).run s.1 = pure (r, s1'))
    (hs' : GMWRealInv C_circ (s1', s.2))
    (hy : y ∈ (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
      (.inr (.inr (.outer gq)))).run s)).support) :
    GMWRealInv C_circ y.2 := by
  replace hy := gmwPassive_mem_inr_inr_outer hy
  erw [hstep, closeEval_runFrom_liftMultiParty_pure, PMF.pure_map] at hy
  supp_cases hy
  exact hs'

private theorem gmwRealInv_update_ot {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (j : Fin (2 * C_circ.size)) {st' : OTState Bool}
    (hsm : st'.senderMsgs = (s.2 j).senderMsgs)
    (hrc : st'.receiverChoice = (s.2 j).receiverChoice) :
    GMWRealInv C_circ (s.1, Function.update s.2 j st') := by
  have hsm_upd (k : Fin (2 * C_circ.size)) :
      (Function.update s.2 j st' k).senderMsgs = (s.2 k).senderMsgs := by
    by_cases hk : k = j <;> simp [Function.update, hk, hsm]
  have hrc_upd (k : Fin (2 * C_circ.size)) :
      (Function.update s.2 j st' k).receiverChoice = (s.2 k).receiverChoice := by
    by_cases hk : k = j <;> simp [Function.update, hk, hrc]
  refine ⟨hs.mask_imp_input, hs.gateDone_le, hs.wireInv, hs.pos_gateDone_inputsShared,
    hs.curPrep_inputsShared, hs.delivered_ready, hs.curPrep_mul, fun g' hg' b => ?_,
    fun hcp hlt op w₀ w₁ hbw => ?_, hs.gateOTOut_ge⟩
  · obtain ⟨hs0, hr0⟩ := hs.ot_unused_ge g' hg' b
    exact ⟨(hsm_upd _).trans hs0, (hrc_upd _).trans hr0⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hs.ot_curPrep hcp hlt hbw
    exact ⟨(hsm_upd _).trans h1, (hrc_upd _).trans h2,
      (hsm_upd _).trans h3, (hrc_upd _).trans h4⟩

private theorem gmwRealInv_inputsShared_false_of_input_none {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) {i : Fin 2} (hni : s.1.inputs i = none) :
    s.1.ctrl.inputsShared ≠ true := by
  intro his
  simp only [GMWControl.inputsShared, Bool.and_eq_true] at his
  have hm0 := hs.mask_imp_input 0 his.1
  have hm1 := hs.mask_imp_input 1 his.2
  fin_cases i
  · change s.1.inputs 0 = none at hni
    simp [hni] at hm0
  · change s.1.inputs 1 = none at hni
    simp [hni] at hm1

private theorem gmwRealInv_set_input {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (i : Fin 2) (val : BitString n) :
    GMWRealInv C_circ
      (if (s.1.inputs i).isNone then
        { s.1 with inputs := Function.update s.1.inputs i (some val) } else s.1, s.2) := by
  split_ifs with hn
  · have hni : s.1.inputs i = none := Option.isNone_iff_eq_none.mp hn
    have hnot := gmwRealInv_inputsShared_false_of_input_none hs hni
    refine ⟨fun j hm => ?_, hs.gateDone_le, fun his => absurd his hnot,
      hs.pos_gateDone_inputsShared, hs.curPrep_inputsShared, hs.delivered_ready, hs.curPrep_mul,
      hs.ot_unused_ge, fun hcp _ => absurd (hs.curPrep_inputsShared hcp) hnot, hs.gateOTOut_ge⟩
    by_cases hji : j = i
    · subst hji
      simp
    · simpa [Function.update_of_ne hji] using hs.mask_imp_input j hm
  · exact hs

/-! ### All-corruption `0`-error passive-OT UC realization of `gmwPassiveProtocol` -/

private def otSelectedBit (st : OTState Bool) : Bool :=
  match st.senderMsgs, st.receiverChoice with
  | some msgs, some b => msgs.select b
  | _, _ => false

private def passiveGateOTPending {n gCount : ℕ}
    (s : GMWState n gCount × (Fin (2 * gCount) → OTState Bool))
    (j : Fin gCount) : Option BitPair :=
  if j.val < s.1.ctrl.gateDone then
    s.1.gateOTOut j
  else if j.val = s.1.ctrl.gateDone && s.1.ctrl.curPrep then
    if (s.2 (slot j false)).senderMsgs.isSome then
      some ⟨otSelectedBit (s.2 (slot j false)), otSelectedBit (s.2 (slot j true))⟩
    else none
  else none

private def passiveIdealOfReal {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    (s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)) :
    GMWPassiveSimState n k C_circ.size × SFEState 2 (BitString n) :=
  ({ hasMask := fun i => (s.1.ctrl.inMask i).isSome
     gateDone := s.1.ctrl.gateDone
     curPrep := s.1.ctrl.curPrep
     delivered := s.1.ctrl.delivered
     aborted := s.1.ctrl.aborted
     in0 := if 0 ∈ C then s.1.inputs 0 else none
     in1 := if 1 ∈ C then s.1.inputs 1 else none
     masks := if 0 ∈ C ∨ 1 ∈ C then s.1.ctrl.inMask else fun _ => none
     gateMasks := if 0 ∈ C then s.1.gateMasks else fun _ => none
     gateShare0 := if 0 ∈ C then s.1.gateShare0 else fun _ => none
     gateShare1 := if 1 ∈ C then s.1.gateShare1 else fun _ => none
     gateOTSent := if 0 ∈ C then s.1.gateOTSent else fun _ => none
     gateOTChoices := if 1 ∈ C then s.1.gateOTChoices else fun _ => none
     gateOTPending := if 1 ∈ C then passiveGateOTPending s else fun _ => none
     gateOTOut := if 1 ∈ C then s.1.gateOTOut else fun _ => none
     peerOut0 := if 0 ∈ C && s.1.ctrl.delivered 0 then
       some fun j => s.1.wireShare1 (C_circ.outputs (finProdFinEquiv (0, j))) else none
     peerOut1 := if 1 ∈ C && s.1.ctrl.delivered 1 then
       some fun j => s.1.wireShare0 (C_circ.outputs (finProdFinEquiv (1, j))) else none
     ot := fun j => (s.2 j).status },
   { inputs := s.1.inputs
     delivered := s.1.ctrl.delivered
     aborted := s.1.ctrl.aborted })

private theorem passiveIdealOfReal_wireShare0 {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {C : Finset (Fin 2)}
    (s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)) (h0 : 0 ∈ C) :
    (passiveIdealOfReal C_circ C s).1.wireShare0 = s.1.wireShare0 := by
  simp only [GMWPassiveSimState.wireShare0, GMWState.wireShare0, passiveIdealOfReal, h0, true_or,
    ↓reduceIte]

private theorem passiveIdealOfReal_wireShare1 {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {C : Finset (Fin 2)}
    (s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)) (h1 : 1 ∈ C) :
    (passiveIdealOfReal C_circ C s).1.wireShare1 = s.1.wireShare1 := by
  simp only [GMWPassiveSimState.wireShare1, GMWState.wireShare1, passiveIdealOfReal, h1, or_true,
    ↓reduceIte]

private theorem passiveIdealOfReal_extractView {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {C : Finset (Fin 2)}
    (s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)) {i : Fin 2}
    (hi : i ∈ C) :
    (passiveIdealOfReal C_circ C s).1.extractView i = s.1.extractView C_circ i := by
  fin_cases i
  · change (0 : Fin 2) ∈ C at hi
    simp [GMWPassiveSimState.extractView, GMWState.extractView, passiveIdealOfReal, hi]
  · change (1 : Fin 2) ∈ C at hi
    simp [GMWPassiveSimState.extractView, GMWState.extractView, passiveIdealOfReal, hi]

private theorem gmwRealInv_delivered_false_of_input_none {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) {i : Fin 2} (hi : (s.1.inputs i).isNone = true) (j : Fin 2) :
    s.1.ctrl.delivered j = false := by
  by_contra hd
  simp only [Bool.not_eq_false] at hd
  obtain ⟨his, _⟩ := hs.delivered_ready j hd
  simp only [GMWControl.inputsShared, Bool.and_eq_true] at his
  have hni : s.1.inputs i = none := Option.isNone_iff_eq_none.mp hi
  fin_cases i
  · have hm := hs.mask_imp_input 0 his.1
    change s.1.inputs 0 = none at hni; simp [hni] at hm
  · have hm := hs.mask_imp_input 1 his.2
    change s.1.inputs 1 = none at hni; simp [hni] at hm

private theorem gmwRealInv_delivered_false_of_mask_none {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) {i : Fin 2} (hm : (s.1.ctrl.inMask i).isNone = true)
    (j : Fin 2) :
    s.1.ctrl.delivered j = false := by
  by_contra hd
  simp only [Bool.not_eq_false] at hd
  obtain ⟨his, _⟩ := hs.delivered_ready j hd
  simp only [GMWControl.inputsShared, Bool.and_eq_true] at his
  have hnm : s.1.ctrl.inMask i = none := Option.isNone_iff_eq_none.mp hm
  fin_cases i
  · change s.1.ctrl.inMask 0 = none at hnm; simp [hnm] at his
  · change s.1.ctrl.inMask 1 = none at hnm; simp [hnm] at his

private theorem passive_step_inl {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (inp : SFEInput (BitString n))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) κ C).handle (.inl (i, inp))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inl (i, inp))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  by_cases hi : i ∈ C
  · erw [execMachine_handle_inl_of_mem _ _ _ _ hi, gmwPassive_closeEval_inl]
    simp only [hi, ↓reduceIte]; erw [Machine.closeEval_pure, PMF.pure_map]; rfl
  · erw [execMachine_handle_inl_of_notMem _ _ _ _ hi, gmwPassive_closeEval_inl]
    dsimp only [IdealFunctionality.toProtocol, fsfe, StateT.run]
    erw [Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_pure]
    simp only [hi, ↓reduceIte]
    cases inp with
    | input val =>
      dsimp only [SFEState.input]
      by_cases hn : (s.1.inputs i).isNone = true
      · have hn' : ((passiveIdealOfReal C_circ C s).2.inputs i).isNone = true := hn
        simp only [hn, hn', ↓reduceIte]
        have hd0 := gmwRealInv_delivered_false_of_input_none hs hn 0
        have hd1 := gmwRealInv_delivered_false_of_input_none hs hn 1
        erw [PMF.pure_map, PMF.pure_map]
        apply congrArg PMF.pure; refine Prod.ext rfl (Prod.ext ?_ rfl)
        dsimp only [passiveIdealOfReal]
        simp only [hd0, hd1, Bool.and_false]
        by_cases hi0 : i = 0
        · subst hi0
          have hgp : passiveGateOTPending ({ s.1 with
              inputs := Function.update s.1.inputs 0 (some val) }, s.2) =
              passiveGateOTPending s := rfl
          dsimp only at hgp
          rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) (some val) s.1.inputs, hgp]
          simp [hi]; rfl
        · have hi1 : i = 1 := Fin.ext (by omega)
          subst hi1
          have hgp : passiveGateOTPending ({ s.1 with
              inputs := Function.update s.1.inputs 1 (some val) }, s.2) =
              passiveGateOTPending s := rfl
          dsimp only at hgp
          rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) (some val) s.1.inputs, hgp]
          simp [hi]; rfl
      · cases hsi : s.1.inputs i with
        | none => exact False.elim (hn (by simp [hsi]))
        | some v =>
          dsimp only [passiveIdealOfReal]
          simp only [hsi, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
          erw [PMF.pure_map, PMF.pure_map]; rfl
    | query =>
      erw [PMF.pure_map, PMF.pure_map]
      dsimp only [SFEState.input]
      rw [show (passiveIdealOfReal C_circ C s).2 = (⟨s.1.inputs, s.1.ctrl.delivered,
          s.1.ctrl.aborted⟩ : SFEState 2 (BitString n))
        from rfl, gmwRealInv_partyOutput_eq hs i]
      rfl

private theorem passive_step_inr_inl {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (inp : SFEInput (BitString n))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) κ C).handle (.inr (.inl (i, inp)))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inl (i, inp)))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  erw [execMachine_handle_inr, gmwPassive_closeEval_inr_inl]
  dsimp only [gmwPassiveSim, StateT.run]
  erw [closeEval_execMachine_inl_query_bind_id]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]
    cases inp with
    | input val =>
      dsimp only [fsfe, SFEState.input, passiveIdealOfReal]
      erw [ProbComp.eval_pure, PMF.pure_bind, Machine.closeEval_pure, PMF.pure_map]
      by_cases hn : (s.1.inputs i).isNone = true
      · simp only [hn, ↓reduceIte]
        have hd0 := gmwRealInv_delivered_false_of_input_none hs hn 0
        have hd1 := gmwRealInv_delivered_false_of_input_none hs hn 1
        apply congrArg PMF.pure; refine Prod.ext rfl (Prod.ext ?_ rfl)
        dsimp only [passiveIdealOfReal]
        simp only [hd0, hd1, Bool.and_false]
        have hne : s.1.inputs i = none := Option.isNone_iff_eq_none.mp hn
        have hgp : passiveGateOTPending ({ s.1 with
            inputs := Function.update s.1.inputs i (some val) }, s.2) =
            passiveGateOTPending s := rfl
        dsimp only at hgp
        by_cases hi0 : i = 0
        · subst hi0
          simp [hi, hne, hgp]
        · have hi1 : i = 1 := Fin.ext (by omega)
          subst hi1
          simp [hi, hne, hgp]
      · cases hsi : s.1.inputs i with
        | none => exact False.elim (hn (by simp [hsi]))
        | some v =>
          by_cases hi0 : i = 0
          · subst hi0
            simp only [hi, hsi, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
            rfl
          · have hi1 : i = 1 := Fin.ext (by omega)
            subst hi1
            simp only [hi, hsi, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
            rfl
    | query =>
      dsimp only [fsfe, SFEState.input, passiveIdealOfReal]
      erw [ProbComp.eval_pure, PMF.pure_bind, Machine.closeEval_pure, PMF.pure_map]
      erw [show (passiveIdealOfReal C_circ C s).2 = (⟨s.1.inputs, s.1.ctrl.delivered,
          s.1.ctrl.aborted⟩ : SFEState 2 (BitString n))
        from rfl, gmwRealInv_partyOutput_eq hs i]
      cases s.1.partyOutput C_circ i <;> rfl
  · simp only [hi, ↓reduceIte]
    erw [Machine.closeEval_pure, PMF.pure_map]
    rfl

private theorem closeEval_execMachine_inr_sample_bind {n : ℕ}
    {In Out BackQ BackR SAdv AdvR : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (κ : ℕ) (C : Finset (Fin n)) (sF : F.State)
    {α R' : Type} (p : ProbComp α) (f : R' × SAdv → AdvR × SAdv)
    (k : α → ProbOracleComp (netSpec (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
      (R' × SAdv)) :
    Machine.closeEval
        ((fun x => (x.1.1, (x.1.2, x.2))) <$>
          (corruptRouter C (F.toProtocol κ C)).runFrom
            (liftNet (f <$> (ProbOracleComp.sample p >>= k))) sF) =
      p.eval.bind fun a =>
        Machine.closeEval
          ((fun x => (x.1.1, (x.1.2, x.2))) <$>
            (corruptRouter C (F.toProtocol κ C)).runFrom (liftNet (f <$> k a)) sF) := by
  have hmb : (f <$> (ProbOracleComp.sample p >>= k)) =
      ProbOracleComp.sample p >>= fun a => f <$> k a := by erw [map_bind]
  rw [hmb, Machine.closeEval_map]
  dsimp only [liftNet, Machine.liftRightProgram]
  erw [closeEval_runFrom_interpret_sumHandler_sample_bind]
  rw [PMF.map_bind]
  refine congrArg p.eval.bind (funext fun a => ?_)
  erw [← Machine.closeEval_map]

private theorem passive_step_outer_pure {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (gq : GMWNetQ) {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (r : GMWNetR n k C_circ.size) {sA' : GMWPassiveSimState n k C_circ.size}
    {s1' : GMWState n C_circ.size}
    (hsim : simHandleOuter C_circ C gq (passiveIdealOfReal C_circ C s).1 = pure (.inl r, sA'))
    (hreal : (gmwHybrid C_circ κ C).handle (.inr gq) s.1 = pure (r, s1'))
    (heq : (sA', (⟨s.1.inputs, s.1.ctrl.delivered, s.1.ctrl.aborted⟩ : SFEState 2 (BitString n))) =
        passiveIdealOfReal C_circ C (s1', s.2)) :
    Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) κ C).handle (.inr (.inr (.outer gq)))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer gq)))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  erw [execMachine_handle_inr, gmwPassive_closeEval_inr_inr_outer, PMF.map_comp]
  dsimp only [gmwPassiveSim, StateT.run]
  rw [hsim, hreal, map_pure]
  erw [Machine.closeEval_map, closeEval_runFrom_liftNet_pure,
    closeEval_runFrom_liftMultiParty_pure, PMF.pure_map, PMF.pure_map]
  dsimp only
  exact congrArg PMF.pure (Prod.ext rfl heq)

private theorem passive_step_outer_shareInput_some {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2)
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (hni : (s.1.ctrl.inMask i).isNone = true) :
    Machine.closeEval
      ((fun x => (x.1.1, x.1.2, x.2)) <$>
        (corruptRouter C ((fsfe (circuitFunctionality 2 n k C_circ)).toProtocol κ C)).runFrom
          (liftNet ((fun p => ((Sum.inr p.1 :
              RoutedNetR (SFEOutput (BitString k))
                (GMWNetR n k C_circ.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)), p.2)) <$>
            if 0 ∈ C ∨ 1 ∈ C then do
              let m ← ProbOracleComp.sample ($ᵗ BitString n)
              return (.inl .ack, { (passiveIdealOfReal C_circ C s).1 with
                hasMask := Function.update (passiveIdealOfReal C_circ C s).1.hasMask i true
                masks := Function.update (passiveIdealOfReal C_circ C s).1.masks i (some m) })
            else return (.inl .ack, { (passiveIdealOfReal C_circ C s).1 with
              hasMask := Function.update (passiveIdealOfReal C_circ C s).1.hasMask i true })))
          (passiveIdealOfReal C_circ C s).2) =
      (Machine.closeEval
        ((sessionRouter ∅ fun _ => (fot Bool).toProtocol κ ∅).runFrom
          (liftMultiParty (do
            let m ← ProbOracleComp.sample ($ᵗ BitString n)
            return (.ack, { s.1 with
              ctrl := { s.1.ctrl with inMask := Function.update s.1.ctrl.inMask i (some m) } })))
          s.2)).map
        ((fun y => (y.1, passiveIdealOfReal C_circ C y.2)) ∘
          fun x => (Sum.inr (Sum.inl x.1.1), x.1.2, x.2)) := by
  have hd0 := gmwRealInv_delivered_false_of_mask_none hs hni 0
  have hd1 := gmwRealInv_delivered_false_of_mask_none hs hni 1
  by_cases h01 : 0 ∈ C ∨ 1 ∈ C
  · simp only [h01, ↓reduceIte]
    erw [closeEval_execMachine_inr_sample_bind]
    erw [closeEval_runFrom_liftMultiParty_sample_bind, PMF.map_bind]
    refine congrArg (($ᵗ BitString n).eval.bind) (funext fun m => ?_)
    rw [map_pure]
    erw [Machine.closeEval_map, closeEval_runFrom_liftNet_pure,
      closeEval_runFrom_liftMultiParty_pure, PMF.pure_map, PMF.pure_map]
    apply congrArg PMF.pure
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only [Function.comp, passiveIdealOfReal, passiveGateOTPending]
    simp only [hd0, hd1, Bool.and_false, h01, ↓reduceIte]
    congr 1
    funext j
    by_cases hji : j = i <;> simp [hji]
  · simp only [h01, ↓reduceIte]
    rw [map_pure]
    erw [Machine.closeEval_map, closeEval_runFrom_liftNet_pure, PMF.pure_map,
      closeEval_runFrom_liftMultiParty_sample_bind, PMF.map_bind]
    drop_uniform with m
    erw [closeEval_runFrom_liftMultiParty_pure, PMF.pure_map]
    apply congrArg PMF.pure
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only [Function.comp, passiveIdealOfReal, passiveGateOTPending]
    simp only [hd0, hd1, Bool.and_false, h01, ↓reduceIte]
    congr 1
    funext j
    by_cases hji : j = i <;> simp [hji]

private theorem passive_step_outer_shareInput {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2)
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) κ C).handle (.inr (.inr (.outer (.shareInput i))))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer (.shareInput i))))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  erw [execMachine_handle_inr, gmwPassive_closeEval_inr_inr_outer, PMF.map_comp]
  dsimp only [gmwPassiveSim, simHandleOuter, gmwHybrid, StateT.run]
  erw [closeEval_execMachine_inr_backdoor_bind]
  dsimp only [fsfe, SFEState.backdoor, SFEState.status, passiveIdealOfReal]
  erw [ProbComp.eval_pure, PMF.pure_bind]
  by_cases hc : ((s.1.inputs i).isSome && (s.1.ctrl.inMask i).isNone && !s.1.ctrl.aborted) = true
  · have hc' : ((s.1.inputs i).isSome && !(s.1.ctrl.inMask i).isSome &&
        !s.1.ctrl.aborted) = true := by cases hmask : s.1.ctrl.inMask i <;> simp_all
    have hni : (s.1.ctrl.inMask i).isNone = true := by
      simp only [Bool.and_eq_true] at hc
      exact hc.1.2
    simp only [hc, hc', ↓reduceIte]
    exact passive_step_outer_shareInput_some C_circ κ C i hs hni
  · have hc' : ((s.1.inputs i).isSome && !(s.1.ctrl.inMask i).isSome &&
        !s.1.ctrl.aborted) = false := by cases hmask : s.1.ctrl.inMask i <;> simp_all
    simp only [hc, hc', Bool.false_eq_true, ↓reduceIte]
    rw [map_pure]
    erw [Machine.closeEval_map, closeEval_runFrom_liftNet_pure,
      closeEval_runFrom_liftMultiParty_pure]
    simp only [PMF.pure_map]
    rfl

private theorem passiveGateOTPending_advance {n gCount : ℕ}
    {s : GMWState n gCount × (Fin (2 * gCount) → OTState Bool)}
    {s1' : GMWState n gCount}
    (hgdone : s1'.ctrl.gateDone = s.1.ctrl.gateDone + 1)
    (hcp : s.1.ctrl.curPrep = false) (hcp' : s1'.ctrl.curPrep = false)
    (hout : s1'.gateOTOut = s.1.gateOTOut)
    (hout_cur : ∀ hlt : s.1.ctrl.gateDone < gCount,
      s.1.gateOTOut ⟨s.1.ctrl.gateDone, hlt⟩ = none) :
    passiveGateOTPending (s1', s.2) = passiveGateOTPending s := by
  funext j
  dsimp only [passiveGateOTPending]
  rw [hgdone, hcp, hcp', hout]
  by_cases hj1 : j.val < s.1.ctrl.gateDone
  · have hj2 : j.val < s.1.ctrl.gateDone + 1 := Nat.lt_trans hj1 (Nat.lt_succ_self _)
    simp only [hj1, hj2, ↓reduceIte]
  · by_cases hj2 : j.val < s.1.ctrl.gateDone + 1
    · have hj_eq : j.val = s.1.ctrl.gateDone := by omega
      have hlt : s.1.ctrl.gateDone < gCount := hj_eq ▸ j.isLt
      have hfin : j = ⟨s.1.ctrl.gateDone, hlt⟩ := Fin.ext hj_eq
      simp only [hfin, hout_cur hlt, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ite_self]
    · simp only [hj1, hj2, Bool.and_false, ↓reduceIte]

private theorem passiveGateOTPending_stepLocal {n gCount : ℕ}
    {s : GMWState n gCount × (Fin (2 * gCount) → OTState Bool)}
    (hcp : s.1.ctrl.curPrep = false)
    (hout_cur : ∀ hlt : s.1.ctrl.gateDone < gCount,
      s.1.gateOTOut ⟨s.1.ctrl.gateDone, hlt⟩ = none)
    (gs0 gs1 : Fin gCount → Option Bool) :
    passiveGateOTPending ({ s.1 with
      ctrl := { s.1.ctrl with gateDone := s.1.ctrl.gateDone + 1, curPrep := false }
      gateShare0 := gs0, gateShare1 := gs1 }, s.2) = passiveGateOTPending s :=
  passiveGateOTPending_advance rfl hcp rfl rfl hout_cur

private theorem passive_step_outer_evalLocalGate_const {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (hcp : s.1.ctrl.curPrep = false)
    (hlt : s.1.ctrl.gateDone < C_circ.size) (b : Bool)
    (hd0 : s.1.ctrl.delivered 0 = false) (hd1 : s.1.ctrl.delivered 1 = false) :
    let g := (⟨s.1.ctrl.gateDone, hlt⟩ : Fin C_circ.size)
    let sA := (passiveIdealOfReal C_circ C s).1
    ({ sA with
        gateDone := s.1.ctrl.gateDone + 1
        curPrep := false
        gateShare0 := if 0 ∈ C then Function.update sA.gateShare0 g (some b) else sA.gateShare0
        gateShare1 :=
          if 1 ∈ C then Function.update sA.gateShare1 g (some false) else sA.gateShare1 },
      (passiveIdealOfReal C_circ C s).2) =
      passiveIdealOfReal C_circ C
        ({ s.1 with
            ctrl := { s.1.ctrl with gateDone := s.1.ctrl.gateDone + 1, curPrep := false }
            gateShare0 := Function.update s.1.gateShare0 g (some b)
            gateShare1 := Function.update s.1.gateShare1 g (some false) }, s.2) := by
  dsimp only [passiveIdealOfReal]
  have hp := passiveGateOTPending_stepLocal hcp
    (fun h => hs.gateOTOut_ge ⟨s.1.ctrl.gateDone, h⟩ (le_refl _))
    (Function.update s.1.gateShare0 ⟨s.1.ctrl.gateDone, hlt⟩ (some b))
    (Function.update s.1.gateShare1 ⟨s.1.ctrl.gateDone, hlt⟩ (some false))
  dsimp only at hp
  by_cases h0 : 0 ∈ C <;> by_cases h1 : 1 ∈ C <;>
    simp only [hd0, hd1, h0, h1, ↓reduceIte]
  · erw [hp]
    simp only [or_true]
    rfl
  · simp only [or_false]
    rfl
  · erw [hp]
    simp only [false_or]
    rfl
  · simp only [or_false]
    rfl

private theorem passive_step_outer_evalLocalGate_not {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (hcp : s.1.ctrl.curPrep = false)
    (hlt : s.1.ctrl.gateDone < C_circ.size) (w : Wire (2 * n) C_circ.size)
    (hd0 : s.1.ctrl.delivered 0 = false) (hd1 : s.1.ctrl.delivered 1 = false) :
    let g := (⟨s.1.ctrl.gateDone, hlt⟩ : Fin C_circ.size)
    let sA := (passiveIdealOfReal C_circ C s).1
    ({ sA with
        gateDone := s.1.ctrl.gateDone + 1
        curPrep := false
        gateShare0 := if 0 ∈ C then
          Function.update sA.gateShare0 g (some !(sA.wireShare0 w)) else sA.gateShare0
        gateShare1 := if 1 ∈ C then
          Function.update sA.gateShare1 g (some (sA.wireShare1 w)) else sA.gateShare1 },
      (passiveIdealOfReal C_circ C s).2) =
      passiveIdealOfReal C_circ C
        ({ s.1 with
            ctrl := { s.1.ctrl with gateDone := s.1.ctrl.gateDone + 1, curPrep := false }
            gateShare0 := Function.update s.1.gateShare0 g (some !(s.1.wireShare0 w))
            gateShare1 := Function.update s.1.gateShare1 g (some (s.1.wireShare1 w)) }, s.2) := by
  dsimp only [passiveIdealOfReal]
  have hp := passiveGateOTPending_stepLocal hcp
    (fun h => hs.gateOTOut_ge ⟨s.1.ctrl.gateDone, h⟩ (le_refl _))
    (Function.update s.1.gateShare0 ⟨s.1.ctrl.gateDone, hlt⟩ (some !(s.1.wireShare0 w)))
    (Function.update s.1.gateShare1 ⟨s.1.ctrl.gateDone, hlt⟩ (some (s.1.wireShare1 w)))
  dsimp only at hp
  by_cases h0 : 0 ∈ C <;> by_cases h1 : 1 ∈ C
  · have hw0 := passiveIdealOfReal_wireShare0 C_circ s h0
    have hw1 := passiveIdealOfReal_wireShare1 C_circ s h1
    dsimp only [passiveIdealOfReal] at hw0 hw1
    rw [hw0, hw1]
    simp only [hd0, hd1, h0, h1, ↓reduceIte, Bool.and_false, or_true]
    erw [hp]
    rfl
  · have hw0 := passiveIdealOfReal_wireShare0 C_circ s h0
    dsimp only [passiveIdealOfReal] at hw0
    rw [hw0]
    simp only [hd0, hd1, h0, h1, ↓reduceIte, or_false]
    rfl
  · have hw1 := passiveIdealOfReal_wireShare1 C_circ s h1
    dsimp only [passiveIdealOfReal] at hw1
    rw [hw1]
    simp only [hd0, hd1, h0, h1, ↓reduceIte, false_or]
    erw [hp]
    rfl
  · simp only [hd0, hd1, h0, h1, ↓reduceIte, false_or]
    rfl

private theorem passive_step_outer_evalLocalGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) κ C).handle (.inr (.inr (.outer .evalLocalGate)))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer .evalLocalGate)))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  by_cases hcan : (!s.1.ctrl.aborted &&
      ((s.1.ctrl.inMask 0).isSome && (s.1.ctrl.inMask 1).isSome) && !s.1.ctrl.curPrep) = true
  · by_cases hlt : s.1.ctrl.gateDone < C_circ.size
    · erw [execMachine_handle_inr, gmwPassive_closeEval_inr_inr_outer, PMF.map_comp]
      dsimp only [gmwPassiveSim, simHandleOuter, simStepEvalLocalGate, gmwHybrid, StateT.run]
      rw [map_pure]
      erw [Machine.closeEval_map, closeEval_runFrom_liftNet_pure, PMF.pure_map]
      simp only [GMWControl.canStepGate, GMWPassiveSimState.canStepGate,
        GMWControl.inputsShared, GMWPassiveSimState.inputsShared]
      have hcp : s.1.ctrl.curPrep = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcan; exact hcan.2
      have hcan' : (passiveIdealOfReal C_circ C s).1.canStepGate = true := hcan
      simp only [GMWPassiveSimState.canStepGate, GMWPassiveSimState.inputsShared] at hcan'
      have hlt' : (passiveIdealOfReal C_circ C s).1.gateDone < C_circ.size := hlt
      simp only [hcan, hcan', ↓reduceIte, hlt, hlt', ↓reduceDIte]
      have hd0 := gmwRealInv_delivered_false_of_lt hs hlt 0
      have hd1 := gmwRealInv_delivered_false_of_lt hs hlt 1
      have hline : C_circ.program.lines ⟨(passiveIdealOfReal C_circ C s).1.gateDone, hlt'⟩ =
          C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩ := rfl
      rw [hline]
      dsimp only [stepLocalGate]
      cases hln : C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩ with
      | mk op ws =>
        cases op with
        | const b =>
          erw [closeEval_runFrom_liftMultiParty_pure, PMF.pure_map]
          exact congrArg PMF.pure (Prod.ext rfl
            (passive_step_outer_evalLocalGate_const C_circ C hs hcp hlt b hd0 hd1))
        | not =>
          erw [closeEval_runFrom_liftMultiParty_pure, PMF.pure_map]
          exact congrArg PMF.pure (Prod.ext rfl
            (passive_step_outer_evalLocalGate_not C_circ C hs hcp hlt (ws 0) hd0 hd1))
        | and | or =>
          erw [closeEval_runFrom_liftMultiParty_pure, PMF.pure_map]; rfl
    · exact passive_step_outer_pure C_circ κ C .evalLocalGate .ack
        (by
          dsimp only [simHandleOuter, simStepEvalLocalGate, GMWPassiveSimState.canStepGate,
            GMWPassiveSimState.inputsShared, passiveIdealOfReal]
          simp only [hcan, ↓reduceIte, hlt, ↓reduceDIte])
        (by
          dsimp only [gmwHybrid, GMWControl.canStepGate, GMWControl.inputsShared]
          simp only [hcan, ↓reduceIte, hlt, ↓reduceDIte]) rfl
  · have hcf := Bool.eq_false_iff.mpr hcan
    exact passive_step_outer_pure C_circ κ C .evalLocalGate .ack
      (by
        dsimp only [simHandleOuter, simStepEvalLocalGate, GMWPassiveSimState.canStepGate,
          GMWPassiveSimState.inputsShared, passiveIdealOfReal]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte])
      (by
        dsimp only [gmwHybrid, GMWControl.canStepGate, GMWControl.inputsShared]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]) rfl

private theorem passive_step_outer_prepMul_ot {n gCount : ℕ}
    {s : GMWState n gCount × (Fin (2 * gCount) → OTState Bool)}
    {g₀ : Fin gCount}
    (hu : ∀ b : Bool, (s.2 (slot g₀ b)).senderMsgs = none ∧
      (s.2 (slot g₀ b)).receiverChoice = none)
    (a₀ b₀ a₁ b₁ r sc : Bool) :
    (fun j => (prepMulOT s.2 g₀ a₀ b₀ a₁ b₁ r sc j).status) =
      Function.update (Function.update (fun j => (s.2 j).status) (slot g₀ false)
        { (s.2 (slot g₀ false)).status with senderReady := true, receiverReady := true })
        (slot g₀ true)
        { (s.2 (slot g₀ true)).status with senderReady := true, receiverReady := true } := by
  have hft : slot g₀ false ≠ slot g₀ true := slot_false_ne_true _ _
  have htf : slot g₀ true ≠ slot g₀ false := slot_true_ne_false _ _
  funext j
  by_cases hjf : j = slot g₀ false
  · subst hjf
    simp only [prepMulOT, OTState.status, Function.update_self,
      Function.update_of_ne hft, Function.update_of_ne htf, (hu false).1, (hu false).2,
      Option.isNone_none, ↓reduceIte, Option.isSome_some]
  · by_cases hjt : j = slot g₀ true
    · subst hjt
      simp only [prepMulOT, OTState.status, Function.update_self,
        Function.update_of_ne htf, (hu true).1, (hu true).2, Option.isNone_none, ↓reduceIte,
        Option.isSome_some]
    · simp only [prepMulOT, OTState.status, Function.update_of_ne hjf, Function.update_of_ne hjt]

private theorem passiveGateOTPending_prepMul {n gCount : ℕ}
    {s : GMWState n gCount × (Fin (2 * gCount) → OTState Bool)}
    {g₀ : Fin gCount} (hg₀ : g₀.val = s.1.ctrl.gateDone)
    (hcp : s.1.ctrl.curPrep = false)
    (hu : ∀ b : Bool, (s.2 (slot g₀ b)).senderMsgs = none ∧
      (s.2 (slot g₀ b)).receiverChoice = none)
    {s1' : GMWState n gCount}
    (hgdone' : s1'.ctrl.gateDone = s.1.ctrl.gateDone) (hcp' : s1'.ctrl.curPrep = true)
    (hout' : s1'.gateOTOut = s.1.gateOTOut) (a₀ b₀ a₁ b₁ r sc : Bool) :
    passiveGateOTPending (s1', prepMulOT s.2 g₀ a₀ b₀ a₁ b₁ r sc) =
      Function.update (passiveGateOTPending s) g₀
        (some ⟨xor r (a₀ && b₁), xor sc (a₁ && b₀)⟩) := by
  have hft : slot g₀ false ≠ slot g₀ true := slot_false_ne_true _ _
  have htf : slot g₀ true ≠ slot g₀ false := slot_true_ne_false _ _
  funext j
  by_cases hj : j = g₀
  · subst hj
    dsimp only [passiveGateOTPending, prepMulOT]
    rw [hgdone', hcp', hout']
    simp only [hg₀, Nat.lt_irrefl, ↓reduceIte,
      Function.update, ↓reduceDIte, hft, htf, (hu false).1, (hu true).1, (hu false).2, (hu true).2,
      Option.isNone_none, Option.isSome_some, otSelectedBit, OTMessages.select]
    cases b₁ <;> cases a₁ <;> simp
  · rw [Function.update_of_ne hj]
    dsimp only [passiveGateOTPending]
    rw [hgdone', hcp', hcp, hout']
    have hjne : j.val ≠ s.1.ctrl.gateDone := fun heq => hj (Fin.ext (heq.trans hg₀.symm))
    have hd : decide (j.val = s.1.ctrl.gateDone) = false := decide_eq_false hjne
    simp only [hd, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem passive_step_outer_prepMul_eq {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (hcan : s.1.ctrl.canStepGate = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) (w₀ w₁ : Wire (2 * n) C_circ.size) (r sc : Bool) :
    let g₀ : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    let a₀ := s.1.wireShare0 w₀; let b₀ := s.1.wireShare0 w₁
    let a₁ := s.1.wireShare1 w₀; let b₁ := s.1.wireShare1 w₁
    let sA := (passiveIdealOfReal C_circ C s).1
    let otA1 := Function.update sA.ot (slot g₀ false)
      { sA.ot (slot g₀ false) with senderReady := true, receiverReady := true }
    let otA2 := Function.update otA1 (slot g₀ true)
      { otA1 (slot g₀ true) with senderReady := true, receiverReady := true }
    (passiveIdealOfReal C_circ C (stepPrepMulGate s.1 g₀ w₀ w₁ r sc,
        prepMulOT s.2 g₀ a₀ b₀ a₁ b₁ r sc)).1 =
      { sA with
        curPrep := true
        gateMasks := if 0 ∈ C then Function.update sA.gateMasks g₀ (some ⟨r, sc⟩) else sA.gateMasks
        gateOTSent := if 0 ∈ C then
          Function.update sA.gateOTSent g₀ (some ⟨⟨r, xor r a₀⟩, ⟨sc, xor sc b₀⟩⟩)
          else sA.gateOTSent
        gateOTChoices := if 1 ∈ C then Function.update sA.gateOTChoices g₀ (some ⟨b₁, a₁⟩)
          else sA.gateOTChoices
        gateOTPending := if 1 ∈ C then
          Function.update sA.gateOTPending g₀ (some ⟨xor r (a₀ && b₁), xor sc (a₁ && b₀)⟩)
          else sA.gateOTPending
        ot := otA2 } := by
  intro g₀ a₀ b₀ a₁ b₁ sA otA1 otA2
  have hcp : s.1.ctrl.curPrep = false := by
    simp only [GMWControl.canStepGate, Bool.and_eq_true, Bool.not_eq_true'] at hcan; exact hcan.2
  have hu := hs.ot_unused_ge g₀ (.inr ⟨rfl, hcp⟩)
  have hd0 := gmwRealInv_delivered_false_of_lt hs hlt 0
  have hd1 := gmwRealInv_delivered_false_of_lt hs hlt 1
  have hot := passive_step_outer_prepMul_ot (s := s) (g₀ := g₀) hu a₀ b₀ a₁ b₁ r sc
  have hotA2 : otA2 = Function.update (Function.update (fun j => (s.2 j).status)
      (slot g₀ false) { (s.2 (slot g₀ false)).status with
        senderReady := true, receiverReady := true })
      (slot g₀ true) { (s.2 (slot g₀ true)).status with
        senderReady := true, receiverReady := true } := by
    have htf : slot g₀ true ≠ slot g₀ false := slot_true_ne_false _ _
    simp only [otA2, otA1, sA, passiveIdealOfReal, Function.update_of_ne htf]
  have hpend := passiveGateOTPending_prepMul (s := s) (g₀ := g₀) rfl hcp hu
    (s1' := stepPrepMulGate s.1 g₀ w₀ w₁ r sc) rfl rfl rfl a₀ b₀ a₁ b₁ r sc
  dsimp only [passiveIdealOfReal]
  dsimp only [a₀, b₀, a₁, b₁] at hot hpend
  rw [hot, hpend]
  dsimp only [stepPrepMulGate, a₀, b₀, a₁, b₁, sA, passiveIdealOfReal] at hotA2 ⊢
  rw [← hotA2]
  by_cases h0 : 0 ∈ C <;> by_cases h1 : 1 ∈ C <;>
    simp only [hd0, hd1, Bool.and_false, h0, h1, ↓reduceIte, or_true, or_false] <;> rfl

private theorem passive_step_outer_prepMul_some_01 {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (hcan : s.1.ctrl.canStepGate = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) (w₀ w₁ : Wire (2 * n) C_circ.size)
    (h0 : 0 ∉ C) (h1 : 1 ∈ C) :
    let g₀ : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    let sA := (passiveIdealOfReal C_circ C s).1
    let ot1 := Function.update sA.ot (slot g₀ false)
      { sA.ot (slot g₀ false) with senderReady := true, receiverReady := true }
    let ot2 := Function.update ot1 (slot g₀ true)
      { ot1 (slot g₀ true) with senderReady := true, receiverReady := true }
    Machine.closeEval
      ((fun x => (x.1.1, x.1.2, x.2)) <$>
        (corruptRouter C ((fsfe (circuitFunctionality 2 n k C_circ)).toProtocol κ C)).runFrom
          (liftNet ((fun p => ((Sum.inr p.1 : PassiveNetR C_circ.size n k), p.2)) <$>
            do
              let t₀ ← ProbOracleComp.sample ($ᵗ Bool)
              let t₁ ← ProbOracleComp.sample ($ᵗ Bool)
              return (Sum.inl GMWNetR.ack, { sA with
                curPrep := true
                gateOTChoices := Function.update sA.gateOTChoices g₀
                  (some ⟨sA.wireShare1 w₁, sA.wireShare1 w₀⟩)
                gateOTPending := Function.update sA.gateOTPending g₀ (some ⟨t₀, t₁⟩)
                ot := ot2 })))
          (passiveIdealOfReal C_circ C s).2) =
      (($ᵗ Bool).eval.bind fun r =>
        (Machine.closeEval
          ((sessionRouter ∅ fun _ => (fot Bool).toProtocol κ ∅).runFrom
            (liftMultiParty (do
              let sc ← ProbOracleComp.sample ($ᵗ Bool)
              let _ ← queryOT (slot g₀ false) 0 (.send ⟨r, r ^^ s.1.wireShare0 w₀⟩)
              let _ ← queryOT (slot g₀ true) 0 (.send ⟨sc, sc ^^ s.1.wireShare0 w₁⟩)
              let _ ← queryOT (slot g₀ false) 1 (.choose (s.1.wireShare1 w₁))
              let _ ← queryOT (slot g₀ true) 1 (.choose (s.1.wireShare1 w₀))
              pure (GMWNetR.ack, stepPrepMulGate s.1 g₀ w₀ w₁ r sc)))
            s.2)).map
          ((fun y => (y.1, passiveIdealOfReal C_circ C y.2)) ∘
            fun x => (Sum.inr (Sum.inl x.1.1), x.1.2, x.2))) := by
  dsimp only [passiveIdealOfReal]
  conv_lhs =>
    erw [closeEval_execMachine_inr_sample_bind]
    arg 2
    ext t₀
    erw [closeEval_execMachine_inr_sample_bind]
    arg 2
    ext t₁
    rw [map_pure]
    erw [Machine.closeEval_map, closeEval_runFrom_liftNet_pure, PMF.pure_map]
  conv_rhs =>
    arg 2
    ext r
    erw [closeEval_runFrom_liftMultiParty_sample_bind, PMF.map_bind]
    arg 2
    ext sc
    erw [sessionRouter_prepMulOT κ, closeEval_runFrom_liftMultiParty_pure, PMF.pure_map]
  rw [ProbComp.eval_uniform]
  relabel_uniform (fun t₀ : Bool => xor t₀ (s.1.wireShare0 w₀ && s.1.wireShare1 w₁)) with r
  relabel_uniform (fun t₁ : Bool => xor t₁ (s.1.wireShare1 w₀ && s.1.wireShare0 w₁)) with sc
  apply congrArg PMF.pure
  have hweq := passive_step_outer_prepMul_eq C_circ C hs hcan hlt w₀ w₁
    (xor r (s.1.wireShare0 w₀ && s.1.wireShare1 w₁))
    (xor sc (s.1.wireShare1 w₀ && s.1.wireShare0 w₁))
  dsimp only [fsfe, IdealFunctionality.toProtocol, corruptRouter, Function.comp]
  dsimp only [passiveIdealOfReal] at hweq ⊢
  simp only [h0, h1, false_or, decide_false, decide_true, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte, GMWPassiveSimState.wireShare1, GMWState.wireShare1,
    Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at hweq ⊢
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact hweq.symm

private theorem passive_step_outer_prepMul_some {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s)
    (hcan : (!s.1.ctrl.aborted && ((s.1.ctrl.inMask 0).isSome &&
      (s.1.ctrl.inMask 1).isSome) && !s.1.ctrl.curPrep) = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) {op : BinaryGate}
    {w₀ w₁ : Wire (2 * n) C_circ.size}
    (hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁)) :
    Machine.closeEval
      ((fun x => (x.1.1, x.1.2, x.2)) <$>
        (corruptRouter C ((fsfe (circuitFunctionality 2 n k C_circ)).toProtocol κ C)).runFrom
          (liftNet ((fun p => ((Sum.inr p.1 : PassiveNetR C_circ.size n k), p.2)) <$>
            simStepPrepMulGate C_circ C (passiveIdealOfReal C_circ C s).1))
          (passiveIdealOfReal C_circ C s).2) =
      (Machine.closeEval
        ((sessionRouter ∅ fun _ => (fot Bool).toProtocol κ ∅).runFrom
          (liftMultiParty (handlePrepMulGate C_circ s.1)) s.2)).map
        ((fun y => (y.1, passiveIdealOfReal C_circ C y.2)) ∘
          fun x => (Sum.inr (Sum.inl x.1.1), x.1.2, x.2)) := by
  dsimp only [simStepPrepMulGate, handlePrepMulGate, GMWControl.canStepGate,
    GMWPassiveSimState.canStepGate, GMWControl.inputsShared, GMWPassiveSimState.inputsShared,
    passiveIdealOfReal]
  simp only [hcan, ↓reduceIte, hlt, ↓reduceDIte, hbw]
  erw [closeEval_runFrom_liftMultiParty_sample_bind]
  rw [PMF.map_bind]
  by_cases h0 : 0 ∈ C
  · simp only [h0, ↓reduceIte]
    erw [closeEval_execMachine_inr_sample_bind]
    refine congrArg (($ᵗ Bool).eval.bind) (funext fun r => ?_)
    erw [closeEval_execMachine_inr_sample_bind, closeEval_runFrom_liftMultiParty_sample_bind,
      PMF.map_bind]
    refine congrArg (($ᵗ Bool).eval.bind) (funext fun sc => ?_)
    erw [sessionRouter_prepMulOT κ, closeEval_runFrom_liftMultiParty_pure]
    rw [map_pure]
    erw [Machine.closeEval_map, closeEval_runFrom_liftNet_pure, PMF.pure_map, PMF.pure_map]
    apply congrArg PMF.pure
    have hweq := passive_step_outer_prepMul_eq C_circ C hs hcan hlt w₀ w₁ r sc
    dsimp only [Function.comp]
    dsimp only [passiveIdealOfReal] at hweq ⊢
    simp only [h0, true_or, decide_true, Bool.true_and, ↓reduceIte,
      GMWPassiveSimState.wireShare0, GMWPassiveSimState.wireShare1,
      GMWState.wireShare0, GMWState.wireShare1] at hweq ⊢
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    by_cases h1 : 1 ∈ C <;>
      simp only [h1, ↓reduceIte] at hweq ⊢ <;>
      exact hweq.symm
  · simp only [h0, ↓reduceIte]
    by_cases h1 : 1 ∈ C
    · simp only [h1, ↓reduceIte]
      have h01 := passive_step_outer_prepMul_some_01 C_circ κ C hs hcan hlt w₀ w₁ h0 h1
      dsimp only [passiveIdealOfReal] at h01
      simp only [h0, h1, false_or, decide_false, decide_true, Bool.false_and, Bool.true_and,
        ↓reduceIte] at h01 ⊢
      exact h01
    · simp only [h1, ↓reduceIte, map_pure]
      erw [Machine.closeEval_map, closeEval_runFrom_liftNet_pure, PMF.pure_map]
      drop_uniform with r
      erw [closeEval_runFrom_liftMultiParty_sample_bind, PMF.map_bind]
      drop_uniform with sc
      erw [sessionRouter_prepMulOT κ, closeEval_runFrom_liftMultiParty_pure, PMF.pure_map]
      apply congrArg PMF.pure
      have hweq := passive_step_outer_prepMul_eq C_circ C hs hcan hlt w₀ w₁ r sc
      dsimp only [fsfe, IdealFunctionality.toProtocol, corruptRouter, Function.comp]
      dsimp only [passiveIdealOfReal] at hweq ⊢
      simp only [h0, h1, or_self, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        at hweq ⊢
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      exact hweq

private theorem passive_step_outer_prepMul {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) κ C).handle (.inr (.inr (.outer .prepMulGate)))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer .prepMulGate)))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  by_cases hcan : (!s.1.ctrl.aborted &&
      ((s.1.ctrl.inMask 0).isSome && (s.1.ctrl.inMask 1).isSome) && !s.1.ctrl.curPrep) = true
  · by_cases hlt : s.1.ctrl.gateDone < C_circ.size
    · cases hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) with
      | none =>
        exact passive_step_outer_pure C_circ κ C .prepMulGate .ack
          (by
            dsimp only [simHandleOuter, simStepPrepMulGate, GMWPassiveSimState.canStepGate,
              GMWPassiveSimState.inputsShared, passiveIdealOfReal]
            simp only [hcan, ↓reduceIte, hlt, ↓reduceDIte, hbw])
          (by
            dsimp only [gmwHybrid, handlePrepMulGate, GMWControl.canStepGate,
              GMWControl.inputsShared]
            simp only [hcan, ↓reduceIte, hlt, ↓reduceDIte, hbw]) rfl
      | some t =>
        rcases t with ⟨op, w₀, w₁⟩
        erw [execMachine_handle_inr, gmwPassive_closeEval_inr_inr_outer, PMF.map_comp]
        exact passive_step_outer_prepMul_some C_circ κ C hs hcan hlt hbw
    · exact passive_step_outer_pure C_circ κ C .prepMulGate .ack
        (by
          dsimp only [simHandleOuter, simStepPrepMulGate, GMWPassiveSimState.canStepGate,
            GMWPassiveSimState.inputsShared, passiveIdealOfReal]
          simp only [hcan, ↓reduceIte, hlt, ↓reduceDIte])
        (by
          dsimp only [gmwHybrid, handlePrepMulGate, GMWControl.canStepGate, GMWControl.inputsShared]
          simp only [hcan, ↓reduceIte, hlt, ↓reduceDIte]) rfl
  · have hcf := Bool.eq_false_iff.mpr hcan
    exact passive_step_outer_pure C_circ κ C .prepMulGate .ack
      (by
        dsimp only [simHandleOuter, simStepPrepMulGate, GMWPassiveSimState.canStepGate,
          GMWPassiveSimState.inputsShared, passiveIdealOfReal]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte])
      (by
        dsimp only [gmwHybrid, handlePrepMulGate, GMWControl.canStepGate, GMWControl.inputsShared]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]) rfl

private theorem passiveGateOTPending_finishMul {n gCount : ℕ}
    {s : GMWState n gCount × (Fin (2 * gCount) → OTState Bool)}
    {g₀ : Fin gCount} (hg₀ : g₀.val = s.1.ctrl.gateDone) (hcp : s.1.ctrl.curPrep = true)
    {ms0 ms1 : OTMessages Bool} {c0 c1 : Bool}
    (hsf : (s.2 (slot g₀ false)).senderMsgs = some ms0)
    (hcf : (s.2 (slot g₀ false)).receiverChoice = some c0)
    (hst : (s.2 (slot g₀ true)).senderMsgs = some ms1)
    (hct : (s.2 (slot g₀ true)).receiverChoice = some c1)
    {s1' : GMWState n gCount}
    (hgdone' : s1'.ctrl.gateDone = s.1.ctrl.gateDone + 1) (hcp' : s1'.ctrl.curPrep = false)
    (hout_eq : ∀ j : Fin gCount, j ≠ g₀ → s1'.gateOTOut j = s.1.gateOTOut j)
    (hout_cur : s1'.gateOTOut g₀ = some ⟨((s.2 (slot g₀ false)).senderMsgs.get
        (by simp [hsf])).select ((s.2 (slot g₀ false)).receiverChoice.get (by simp [hcf])),
      ((s.2 (slot g₀ true)).senderMsgs.get (by simp [hst])).select
        ((s.2 (slot g₀ true)).receiverChoice.get (by simp [hct]))⟩) :
    passiveGateOTPending (s1', s.2) = passiveGateOTPending s := by
  funext j
  dsimp only [passiveGateOTPending]
  rw [hgdone', hcp', hcp]
  by_cases hjlt : j.val < s.1.ctrl.gateDone
  · have hsucc : j.val < s.1.ctrl.gateDone + 1 := Nat.lt_trans hjlt (Nat.lt_succ_self _)
    have hjne : j ≠ g₀ := fun heq => by rw [heq, hg₀] at hjlt; exact Nat.lt_irrefl _ hjlt
    simp only [hjlt, hsucc, ↓reduceIte, hout_eq j hjne]
  · by_cases hjeq : j = g₀
    · subst hjeq
      simp only [hg₀, Nat.lt_irrefl, Nat.lt_succ_self, decide_true, Bool.true_and, ↓reduceIte,
        hout_cur, hsf, hcf, hst, hct, Option.isSome_some, Option.get_some, otSelectedBit]
    · have hjne : j.val ≠ s.1.ctrl.gateDone := fun heq => hjeq (Fin.ext (heq.trans hg₀.symm))
      have hd : decide (j.val = s.1.ctrl.gateDone) = false := decide_eq_false hjne
      have hnsucc : ¬ (j.val < s.1.ctrl.gateDone + 1) := by omega
      simp only [hjlt, hnsucc, hd, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem passiveGateOTPending_finishMul_val {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (hcp : s.1.ctrl.curPrep = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) {op : BinaryGate}
    {w₀ w₁ : Wire (2 * n) C_circ.size}
    (hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁))
    (h1 : 1 ∈ C) :
    let g₀ : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    (((passiveIdealOfReal C_circ C s).1.gateOTPending g₀).getD ⟨false, false⟩) =
      ⟨(OTMessages.mk ((s.1.gateMasks g₀).getD ⟨false, false⟩).fstBit
          (((s.1.gateMasks g₀).getD ⟨false, false⟩).fstBit ^^ s.1.wireShare0 w₀)).select
          (s.1.wireShare1 w₁),
        (OTMessages.mk ((s.1.gateMasks g₀).getD ⟨false, false⟩).sndBit
          (((s.1.gateMasks g₀).getD ⟨false, false⟩).sndBit ^^ s.1.wireShare0 w₁)).select
          (s.1.wireShare1 w₀)⟩ := by
  intro g₀
  obtain ⟨hsf, hcf, hst, hct⟩ := hs.ot_curPrep hcp hlt hbw
  dsimp only [passiveIdealOfReal]
  simp only [h1, ↓reduceIte]
  dsimp only [passiveGateOTPending, otSelectedBit, g₀]
  rw [hsf, hcf, hst, hct]
  simp [hcp]

private theorem passive_step_outer_finishMul_eq {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (hcp : s.1.ctrl.curPrep = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) {op : BinaryGate}
    {w₀ w₁ : Wire (2 * n) C_circ.size}
    (hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁))
    (hab0 : (s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ false)).aborted = false)
    (hab1 : (s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ true)).aborted = false)
    (hdel0 : (s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ false)).delivered = true)
    (hdel1 : (s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ true)).delivered = true) :
    let g₀ : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    let sA := (passiveIdealOfReal C_circ C s).1
    let masks := (sA.gateMasks g₀).getD ⟨false, false⟩
    let pend := (sA.gateOTPending g₀).getD ⟨false, false⟩
    (passiveIdealOfReal C_circ C (stepFinishMulGate s.1 g₀ op w₀ w₁
      (s.2 (slot g₀ false)).receiverOutput (s.2 (slot g₀ true)).receiverOutput, s.2)).1 =
      { sA with
        gateDone := s.1.ctrl.gateDone + 1, curPrep := false
        gateShare0 := if 0 ∈ C then Function.update sA.gateShare0 g₀ (some
          (mulShare0 op (sA.wireShare0 w₀) (sA.wireShare0 w₁) masks.fstBit masks.sndBit))
          else sA.gateShare0
        gateShare1 := if 1 ∈ C then Function.update sA.gateShare1 g₀ (some
          (mulShare1 op (sA.wireShare1 w₀) (sA.wireShare1 w₁) pend.fstBit pend.sndBit))
          else sA.gateShare1
        gateOTOut := if 1 ∈ C then Function.update sA.gateOTOut g₀ (some pend)
          else sA.gateOTOut } := by
  intro g₀ sA masks pend
  have hd0 := gmwRealInv_delivered_false_of_lt hs hlt 0
  have hd1 := gmwRealInv_delivered_false_of_lt hs hlt 1
  obtain ⟨hsf, hcf, hst, hct⟩ := hs.ot_curPrep hcp hlt hbw
  let out0 : Option (OTOutput Bool) := some (.delivered
    (((s.2 (slot g₀ false)).senderMsgs.get
        (by simpa [g₀] using Option.isSome_iff_exists.mpr ⟨_, hsf⟩)).select
      ((s.2 (slot g₀ false)).receiverChoice.get
        (by simpa [g₀] using Option.isSome_iff_exists.mpr ⟨_, hcf⟩))))
  let out1 : Option (OTOutput Bool) := some (.delivered
    (((s.2 (slot g₀ true)).senderMsgs.get
        (by simpa [g₀] using Option.isSome_iff_exists.mpr ⟨_, hst⟩)).select
      ((s.2 (slot g₀ true)).receiverChoice.get
        (by simpa [g₀] using Option.isSome_iff_exists.mpr ⟨_, hct⟩))))
  have hro0 : (s.2 (slot g₀ false)).receiverOutput = out0 := by
    dsimp only [OTState.receiverOutput, out0, g₀]
    simp only [hab0, hdel0, hsf, hcf, Bool.false_eq_true, ↓reduceIte, Option.get_some]
  have hro1 : (s.2 (slot g₀ true)).receiverOutput = out1 := by
    dsimp only [OTState.receiverOutput, out1, g₀]
    simp only [hab1, hdel1, hst, hct, Bool.false_eq_true, ↓reduceIte, Option.get_some]
  rw [hro0, hro1]
  dsimp only [stepFinishMulGate, out0, out1, g₀]
  have hpend := passiveGateOTPending_finishMul (s := s) (g₀ := g₀) rfl hcp hsf hcf hst hct
    (s1' := stepFinishMulGate s.1 g₀ op w₀ w₁ out0 out1) rfl rfl
    (fun j hj => Function.update_of_ne hj _ s.1.gateOTOut)
    (by dsimp only [stepFinishMulGate, out0, out1]; simp only [Function.update, ↓reduceDIte])
  dsimp only [stepFinishMulGate, out0, out1] at hpend
  have hpend_val := passiveGateOTPending_finishMul_val C_circ C hs hcp hlt hbw
  dsimp only [passiveIdealOfReal, masks, sA, pend, g₀]
  by_cases h0 : 0 ∈ C <;> by_cases h1 : 1 ∈ C
  · have hw0 := passiveIdealOfReal_wireShare0 C_circ s h0
    have hw1 := passiveIdealOfReal_wireShare1 C_circ s h1
    dsimp only [passiveIdealOfReal] at hw0 hw1
    have hpv := hpend_val h1
    simp only [passiveIdealOfReal, h1, ↓reduceIte] at hpv
    simp only [hd0, hd1, h0, h1, decide_true, Bool.true_and, Bool.false_eq_true, true_or,
      ↓reduceIte] at hw0 hw1 ⊢
    rw [hw0, hw1, hpv, hpend]
    simp only [hsf, hcf, hst, hct, Option.get_some]
  · have hw0 := passiveIdealOfReal_wireShare0 C_circ s h0
    dsimp only [passiveIdealOfReal] at hw0
    simp only [hd0, h0, h1, decide_true, Bool.true_and, decide_false, Bool.false_and,
      Bool.false_eq_true, true_or, ↓reduceIte] at hw0 ⊢
    rw [hw0]
  · have hw1 := passiveIdealOfReal_wireShare1 C_circ s h1
    dsimp only [passiveIdealOfReal] at hw1
    have hpv := hpend_val h1
    simp only [passiveIdealOfReal, h1, ↓reduceIte] at hpv
    simp only [hd1, h0, h1, decide_false, Bool.false_and, decide_true, Bool.true_and,
      Bool.false_eq_true, false_or, ↓reduceIte] at hw1 ⊢
    rw [hw1, hpv, hpend]
    simp only [hsf, hcf, hst, hct, Option.get_some]
  · simp only [h0, h1, decide_false, Bool.false_and, Bool.false_eq_true, or_self, ↓reduceIte]

private theorem passive_step_outer_finishMul_some {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s)
    (h1 : (!s.1.ctrl.aborted && ((s.1.ctrl.inMask 0).isSome &&
      (s.1.ctrl.inMask 1).isSome) && s.1.ctrl.curPrep) = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) {op : BinaryGate}
    {w₀ w₁ : Wire (2 * n) C_circ.size}
    (hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁)) :
    Machine.closeEval
      ((fun x => (x.1.1, x.1.2, x.2)) <$>
        (corruptRouter C ((fsfe (circuitFunctionality 2 n k C_circ)).toProtocol κ C)).runFrom
          (liftNet ((fun p => ((Sum.inr p.1 :
              RoutedNetR (SFEOutput (BitString k))
                (GMWNetR n k C_circ.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)), p.2)) <$>
            simStepFinishMulGate C_circ C (passiveIdealOfReal C_circ C s).1))
          (passiveIdealOfReal C_circ C s).2) =
      (Machine.closeEval
        ((sessionRouter ∅ fun _ => (fot Bool).toProtocol κ ∅).runFrom
          (liftMultiParty (handleFinishMulGate C_circ s.1)) s.2)).map
        ((fun y => (y.1, passiveIdealOfReal C_circ C y.2)) ∘
          fun x => (Sum.inr (Sum.inl x.1.1), x.1.2, x.2)) := by
  have hcp : s.1.ctrl.curPrep = true := by simp only [Bool.and_eq_true] at h1; exact h1.2
  obtain ⟨hsf, hcf, hst, hct⟩ := hs.ot_curPrep hcp hlt hbw
  dsimp only [simStepFinishMulGate, handleFinishMulGate, GMWControl.canFinishMul,
    GMWPassiveSimState.canFinishMul, GMWControl.inputsShared, GMWPassiveSimState.inputsShared,
    passiveIdealOfReal]
  simp only [h1, ↓reduceIte, hlt, ↓reduceDIte, hbw]
  erw [sessionRouter_queryOT_query, sessionRouter_queryOT_query,
    closeEval_runFrom_liftMultiParty_pure, PMF.pure_map]
  dsimp only [OTState.receiverOutput, OTState.status]
  by_cases hab : (s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ false)).aborted ||
      (s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ true)).aborted
  · simp only [hab, ↓reduceIte]
    simp only [Bool.or_eq_true] at hab
    erw [closeEval_execMachine_inr_backdoor_bind]
    dsimp only [fsfe, SFEState.backdoor]
    erw [ProbComp.eval_pure, PMF.pure_bind, Machine.closeEval_pure]
    rcases hab with ha0 | ha1
    · simp only [ha0, stepFinishMulGate]
      rfl
    · cases (s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ false)).aborted <;>
        cases (s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ false)).delivered <;>
        simp only [ha1, stepFinishMulGate, hsf, hcf] <;>
        rfl
  · simp only [hab, Bool.false_eq_true, ↓reduceIte]
    have hab' := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hab)
    by_cases hdel : (s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ false)).delivered &&
        (s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ true)).delivered
    · simp only [hdel, ↓reduceIte]
      simp only [Bool.and_eq_true] at hdel
      rw [map_pure]
      erw [Machine.closeEval_map, closeEval_runFrom_liftNet_pure, PMF.pure_map]
      dsimp only [fsfe, IdealFunctionality.toProtocol, corruptRouter, Function.comp]
      have hfeq := passive_step_outer_finishMul_eq C_circ C hs hcp hlt hbw
        hab'.1 hab'.2 hdel.1 hdel.2
      dsimp only [passiveIdealOfReal] at hfeq
      apply congrArg PMF.pure
      refine Prod.ext rfl (Prod.ext hfeq.symm ?_)
      simp only [hab'.1, hab'.2, hdel.1, hdel.2, hsf, hcf, hst, hct, Bool.false_eq_true,
        ↓reduceIte, stepFinishMulGate]
    · simp only [hdel, Bool.false_eq_true, ↓reduceIte]
      rw [map_pure]
      erw [Machine.closeEval_map, closeEval_runFrom_liftNet_pure, PMF.pure_map]
      have hdel' := Bool.and_eq_false_iff.mp (Bool.eq_false_iff.mpr hdel)
      rcases hdel' with hd0 | hd1
      · cases (s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ true)).delivered <;>
          simp [hab'.1, hab'.2, hd0, hst, hct, stepFinishMulGate] <;> rfl
      · cases (s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ false)).delivered <;>
          simp [hab'.1, hab'.2, hd1, hsf, hcf, stepFinishMulGate] <;> rfl

private theorem passive_step_outer_finishMul {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) κ C).handle (.inr (.inr (.outer .finishMulGate)))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer .finishMulGate)))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  by_cases h1 : (!s.1.ctrl.aborted &&
      ((s.1.ctrl.inMask 0).isSome && (s.1.ctrl.inMask 1).isSome) && s.1.ctrl.curPrep) = true
  · by_cases hlt : s.1.ctrl.gateDone < C_circ.size
    · cases hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) with
      | none =>
        exact passive_step_outer_pure C_circ κ C .finishMulGate .ack
          (by
            dsimp only [simHandleOuter, simStepFinishMulGate, GMWPassiveSimState.canFinishMul,
              GMWPassiveSimState.inputsShared, passiveIdealOfReal]
            simp only [h1, ↓reduceIte, hlt, ↓reduceDIte, hbw])
          (by
            dsimp only [gmwHybrid, handleFinishMulGate, GMWControl.canFinishMul,
              GMWControl.inputsShared]
            simp only [h1, ↓reduceIte, hlt, ↓reduceDIte, hbw]) rfl
      | some t =>
        rcases t with ⟨op, w₀, w₁⟩
        erw [execMachine_handle_inr, gmwPassive_closeEval_inr_inr_outer, PMF.map_comp]
        exact passive_step_outer_finishMul_some C_circ κ C hs h1 hlt hbw
    · exact passive_step_outer_pure C_circ κ C .finishMulGate .ack
        (by
          dsimp only [simHandleOuter, simStepFinishMulGate, GMWPassiveSimState.canFinishMul,
            GMWPassiveSimState.inputsShared, passiveIdealOfReal]
          simp only [h1, ↓reduceIte, hlt, ↓reduceDIte])
        (by
          dsimp only [gmwHybrid, handleFinishMulGate, GMWControl.canFinishMul,
            GMWControl.inputsShared]
          simp only [h1, ↓reduceIte, hlt, ↓reduceDIte]) rfl
  · have hcf := Bool.eq_false_iff.mpr h1
    exact passive_step_outer_pure C_circ κ C .finishMulGate .ack
      (by
        dsimp only [simHandleOuter, simStepFinishMulGate, GMWPassiveSimState.canFinishMul,
          GMWPassiveSimState.inputsShared, passiveIdealOfReal]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte])
      (by
        dsimp only [gmwHybrid, handleFinishMulGate, GMWControl.canFinishMul,
          GMWControl.inputsShared]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]) rfl

private theorem passive_step_outer_deliverOutput_mem {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {C : Finset (Fin 2)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    {i : Fin 2} (hi : i ∈ C) {x : Fin 2 → BitString n}
    (hx : s.1.WireInv C_circ x) (hdone : s.1.ctrl.gateDone = C_circ.size) :
    let y := circuitFunctionality 2 n k C_circ x
    ({ (passiveIdealOfReal C_circ C s).1 with
        delivered := Function.update s.1.ctrl.delivered i true
        peerOut0 := if i = 0 then
          some fun j => ({ (passiveIdealOfReal C_circ C s).1 with
            delivered := Function.update s.1.ctrl.delivered i true } :
              GMWPassiveSimState n k C_circ.size).wireShare0
            (C_circ.outputs (finProdFinEquiv (0, j))) ^^ y 0 j
          else (passiveIdealOfReal C_circ C s).1.peerOut0
        peerOut1 := if i = 1 then
          some fun j => y 1 j ^^ ({ (passiveIdealOfReal C_circ C s).1 with
            delivered := Function.update s.1.ctrl.delivered i true } :
              GMWPassiveSimState n k C_circ.size).wireShare1
            (C_circ.outputs (finProdFinEquiv (1, j)))
          else (passiveIdealOfReal C_circ C s).1.peerOut1 },
      { inputs := s.1.inputs, delivered := Function.update s.1.ctrl.delivered i true,
        aborted := s.1.ctrl.aborted }) =
      passiveIdealOfReal C_circ C
        ({ s.1 with ctrl := { s.1.ctrl with
          delivered := Function.update s.1.ctrl.delivered i true } }, s.2) := by
  have hx0 (a b : Bool) : (a ^^ (a ^^ b)) = b := by cases a <;> cases b <;> rfl
  have hx1 (a b : Bool) : ((a ^^ b) ^^ b) = a := by cases a <;> cases b <;> rfl
  have hrec := gmwState_reconstructOutput_eq hx hdone i
  refine Prod.ext ?_ rfl
  by_cases hi0 : i = 0
  · subst hi0
    dsimp only [passiveIdealOfReal]
    simp only [hi, true_or, decide_true, Bool.true_and, ↓reduceIte, Function.update, ↓reduceDIte]
    congr 1
    refine congrArg some (funext fun j => ?_)
    change (s.1.wireShare0 _ ^^ _) = s.1.wireShare1 _
    rw [← congrFun hrec j]
    exact hx0 _ _
  · have hi1 : i = 1 := Fin.ext (by omega)
    subst hi1
    dsimp only [passiveIdealOfReal]
    simp only [hi, or_true, decide_true, Bool.true_and, ↓reduceIte, Function.update, ↓reduceDIte]
    congr 1
    refine congrArg some (funext fun j => ?_)
    change (_ ^^ s.1.wireShare1 _) = s.1.wireShare0 _
    rw [← congrFun hrec j]
    exact hx1 _ _

private theorem passive_step_outer_deliverOutput_hi {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2)
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hi : i ∈ C) {x : Fin 2 → BitString n}
    (hx : s.1.WireInv C_circ x) (hdone : s.1.ctrl.gateDone = C_circ.size)
    (hev : SFEState.eval? (circuitFunctionality 2 n k C_circ)
      (⟨s.1.inputs, s.1.ctrl.delivered, s.1.ctrl.aborted⟩ : SFEState 2 (BitString n)) =
      some (circuitFunctionality 2 n k C_circ x)) :
    Machine.closeEval
      ((fun x => (x.1.1, x.1.2, x.2)) <$>
        (corruptRouter C ((fsfe (circuitFunctionality 2 n k C_circ)).toProtocol κ C)).runFrom
          (liftNet ((fun p => ((Sum.inr p.1 :
              RoutedNetR (SFEOutput (BitString k))
                (GMWNetR n k C_circ.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)), p.2)) <$>
            do
              let r ← ProbOracleComp.query (.inl (i, .query))
              match r with
              | .inl (some (.output y)) =>
                if i = 0 then
                  return (.inl .ack, { { (passiveIdealOfReal C_circ C s).1 with
                      delivered := Function.update s.1.ctrl.delivered i true } with
                    peerOut0 := some (fun j => xor
                      ({ (passiveIdealOfReal C_circ C s).1 with
                        delivered := Function.update s.1.ctrl.delivered i true }.wireShare0
                        (C_circ.outputs (finProdFinEquiv (0, j)))) (y j)) })
                else
                  return (.inl .ack, { { (passiveIdealOfReal C_circ C s).1 with
                      delivered := Function.update s.1.ctrl.delivered i true } with
                    peerOut1 := some (fun j => xor (y j)
                      ({ (passiveIdealOfReal C_circ C s).1 with
                        delivered := Function.update s.1.ctrl.delivered i true }.wireShare1
                        (C_circ.outputs (finProdFinEquiv (1, j))))) })
              | _ => return (.inl .ack, { (passiveIdealOfReal C_circ C s).1 with
                delivered := Function.update s.1.ctrl.delivered i true })))
          { inputs := s.1.inputs, delivered := Function.update s.1.ctrl.delivered i true,
            aborted := s.1.ctrl.aborted }) =
      PMF.pure (Sum.inr (Sum.inl GMWNetR.ack), passiveIdealOfReal C_circ C
        ({ s.1 with ctrl := { s.1.ctrl with
          delivered := Function.update s.1.ctrl.delivered i true } }, s.2)) := by
  erw [closeEval_execMachine_inl_query_bind]
  simp only [hi, ↓reduceIte]
  dsimp only [fsfe, IdealFunctionality.toProtocol, corruptRouter,
    SFEState.input, SFEState.partyOutput]
  erw [ProbComp.eval_pure, PMF.pure_bind]
  have hev' : (⟨s.1.inputs, Function.update s.1.ctrl.delivered i true,
      s.1.ctrl.aborted⟩ : SFEState 2 (BitString n)).eval?
        (circuitFunctionality 2 n k C_circ) =
      some (circuitFunctionality 2 n k C_circ x) := hev
  simp only [Function.update, ↓reduceDIte, ↓reduceIte, hev', Option.map_some]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte]
    rw [map_pure]
    erw [Machine.closeEval_map, closeEval_runFrom_liftNet_pure, PMF.pure_map]
    dsimp only [fsfe, fot, IdealFunctionality.toProtocol, corruptRouter, Function.comp]
    apply congrArg PMF.pure
    have hmem := passive_step_outer_deliverOutput_mem C_circ hi hx hdone
    have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
    simp only [↓reduceIte, h01] at hmem
    exact Prod.ext rfl hmem
  · have hi1 : i = 1 := Fin.ext (by omega)
    subst hi1
    have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
    simp only [h10, ↓reduceIte]
    rw [map_pure]
    erw [Machine.closeEval_map, closeEval_runFrom_liftNet_pure, PMF.pure_map]
    dsimp only [fsfe, fot, IdealFunctionality.toProtocol, corruptRouter, Function.comp]
    apply congrArg PMF.pure
    have hmem := passive_step_outer_deliverOutput_mem C_circ hi hx hdone
    simp only [h10, ↓reduceIte] at hmem
    exact Prod.ext rfl hmem

private theorem passive_step_outer_deliverOutput {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2)
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) κ C).handle (.inr (.inr (.outer (.deliverOutput i))))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer (.deliverOutput i))))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  by_cases hc : (!s.1.ctrl.aborted && ((s.1.ctrl.inMask 0).isSome &&
      (s.1.ctrl.inMask 1).isSome) && decide (s.1.ctrl.gateDone = C_circ.size)) = true
  · erw [execMachine_handle_inr, gmwPassive_closeEval_inr_inr_outer, PMF.map_comp]
    dsimp only [gmwPassiveSim, simHandleOuter, simStepDeliverOutput, gmwHybrid, StateT.run,
      GMWControl.canDeliver, GMWPassiveSimState.canDeliver, GMWControl.inputsShared,
      GMWPassiveSimState.inputsShared, passiveIdealOfReal]
    simp only [hc, ↓reduceIte]
    erw [closeEval_execMachine_inr_backdoor_bind]
    dsimp only [fsfe, SFEState.backdoor]
    erw [ProbComp.eval_pure, PMF.pure_bind]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨x, hx, hsub, hev⟩ := gmwRealInv_inputsShared_eval hs
      (by simp only [GMWControl.inputsShared, Bool.and_eq_true]; exact hc.1.2)
    simp only [hsub, hc.1.1, Bool.and_self, ↓reduceIte]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      erw [closeEval_runFrom_liftMultiParty_pure, PMF.pure_map]
      exact passive_step_outer_deliverOutput_hi C_circ κ C i hi hx hc.2 hev
    · simp only [hi, ↓reduceIte]
      erw [Machine.closeEval_pure, closeEval_runFrom_liftMultiParty_pure, PMF.pure_map]
      apply congrArg PMF.pure
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      dsimp only [Function.comp, passiveIdealOfReal]
      have hpend : passiveGateOTPending ({ s.1 with
          ctrl := { s.1.ctrl with delivered := Function.update s.1.ctrl.delivered i true } }, s.2) =
          passiveGateOTPending s := rfl
      erw [hpend]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [hi, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; rfl
      · have hi1 : i = 1 := Fin.ext (by omega)
        subst hi1
        simp only [hi, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; rfl
  · have hcf := Bool.eq_false_iff.mpr hc
    exact passive_step_outer_pure C_circ κ C (.deliverOutput i) .ack
      (by
        dsimp only [simHandleOuter, simStepDeliverOutput, GMWPassiveSimState.canDeliver,
          GMWPassiveSimState.inputsShared, passiveIdealOfReal]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte])
      (by
        dsimp only [gmwHybrid, GMWControl.canDeliver, GMWControl.inputsShared]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]) rfl

private theorem passive_step_outer_abort_readView {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (gq : GMWNetQ) (hgq : gq = .abort ∨ ∃ i, gq = .readView i)
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)} :
    Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) κ C).handle (.inr (.inr (.outer gq)))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer gq)))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  rcases hgq with rfl | ⟨i, rfl⟩
  · erw [execMachine_handle_inr, gmwPassive_closeEval_inr_inr_outer, PMF.map_comp]
    dsimp only [gmwPassiveSim, simHandleOuter, gmwHybrid, StateT.run]
    erw [closeEval_execMachine_inr_backdoor_bind]
    dsimp only [fsfe, SFEState.backdoor]
    erw [ProbComp.eval_pure, PMF.pure_bind, Machine.closeEval_pure,
      closeEval_runFrom_liftMultiParty_pure, PMF.pure_map]
    rfl
  · erw [execMachine_handle_inr, gmwPassive_closeEval_inr_inr_outer, PMF.map_comp]
    dsimp only [gmwPassiveSim, simHandleOuter, gmwHybrid, StateT.run]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      rw [map_pure]; erw [Machine.closeEval_map, closeEval_runFrom_liftNet_pure,
        closeEval_runFrom_liftMultiParty_pure, PMF.pure_map, PMF.pure_map]
      dsimp only; rw [passiveIdealOfReal_extractView C_circ s hi]; rfl
    · simp only [hi, ↓reduceIte]
      rw [map_pure]; erw [Machine.closeEval_map, closeEval_runFrom_liftNet_pure,
        closeEval_runFrom_liftMultiParty_pure, PMF.pure_map, PMF.pure_map]; dsimp only; rfl

private theorem passiveGateOTPending_update_ot {n gCount : ℕ}
    {s : GMWState n gCount × (Fin (2 * gCount) → OTState Bool)}
    (j : Fin (2 * gCount)) {st' : OTState Bool}
    (hsm : st'.senderMsgs = (s.2 j).senderMsgs)
    (hrc : st'.receiverChoice = (s.2 j).receiverChoice) :
    passiveGateOTPending (s.1, Function.update s.2 j st') = passiveGateOTPending s :=
  funext fun g' => by
    have hsm_eq : ∀ b : Bool, (Function.update s.2 j st' (slot g' b)).senderMsgs =
        (s.2 (slot g' b)).senderMsgs := fun b => by
      by_cases h : slot g' b = j
      · subst h
        simp only [Function.update_self, hsm]
      · simp only [Function.update_of_ne h]
    have hrc_eq : ∀ b : Bool, (Function.update s.2 j st' (slot g' b)).receiverChoice =
        (s.2 (slot g' b)).receiverChoice := fun b => by
      by_cases h : slot g' b = j
      · subst h
        simp only [Function.update_self, hrc]
      · simp only [Function.update_of_ne h]
    dsimp only [passiveGateOTPending, otSelectedBit]
    simp only [hsm_eq false, hrc_eq false, hsm_eq true, hrc_eq true]

private theorem passive_step_sub {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (j : Fin (2 * C_circ.size)) (sq : RoutedNetQ 2 (OTInput Bool) OTBackdoor)
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)} :
    Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) κ C).handle (.inr (.inr (.sub j sq)))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.sub j sq)))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  rcases sq with ⟨i, x⟩ | bq
  · erw [execMachine_handle_inr, gmwPassive_closeEval_inr_inr_sub]
    dsimp only [gmwPassiveSim, StateT.run]
    erw [Machine.closeEval_pure, PMF.pure_map]
    rfl
  · erw [execMachine_handle_inr, gmwPassive_closeEval_inr_inr_sub]
    dsimp only [gmwPassiveSim, StateT.run]
    erw [Machine.closeEval_pure, PMF.pure_map]
    obtain ⟨hsm, hrc, hst⟩ := stepOTState_fields bq (s.2 j)
    have hp := passiveGateOTPending_update_ot (s := s) j hsm hrc
    apply congrArg PMF.pure
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only [passiveIdealOfReal]
    congr 1
    · by_cases h1 : 1 ∈ C <;> simp only [h1, ↓reduceIte]
      exact hp.symm
    · funext j'
      by_cases hj : j' = j
      · subst hj; simp [Function.update, hst]
      · simp [Function.update, hj]

private theorem passive_step {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × SFEInput (BitString n)) ⊕ RoutedNetQ 2 (SFEInput (BitString n))
      (MultiNetQ (2 * C_circ.size) GMWNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))
    (s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool))
    (hs : GMWRealInv C_circ s) :
    (PMF.pure (passiveIdealOfReal C_circ C s)).bind (fun s₁ =>
        Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
          (gmwPassiveSim C_circ) κ C).handle q).run s₁)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle q).run s)).bind
        fun y => (PMF.pure (passiveIdealOfReal C_circ C y.2)).map fun s₁ => (y.1, s₁) := by
  rw [PMF.pure_bind]
  erw [show (Machine.closeEval
      (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle q).run s)).bind
      (fun y => (PMF.pure (passiveIdealOfReal C_circ C y.2)).map fun s₁ => (y.1, s₁)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle q).run s)).map
        fun y => (y.1, passiveIdealOfReal C_circ C y.2) by
    simp only [PMF.pure_map]; rfl]
  rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | ⟨gq | ⟨j, sq⟩⟩⟩
  · exact passive_step_inl C_circ κ C i inp hs
  · exact passive_step_inr_inl C_circ κ C i inp hs
  · cases gq with
    | shareInput i => exact passive_step_outer_shareInput C_circ κ C i hs
    | evalLocalGate => exact passive_step_outer_evalLocalGate C_circ κ C hs
    | prepMulGate => exact passive_step_outer_prepMul C_circ κ C hs
    | finishMulGate => exact passive_step_outer_finishMul C_circ κ C hs
    | deliverOutput i => exact passive_step_outer_deliverOutput C_circ κ C i hs
    | abort => exact passive_step_outer_abort_readView C_circ κ C .abort (.inl rfl)
    | readView i => exact passive_step_outer_abort_readView C_circ κ C (.readView i) (.inr ⟨i, rfl⟩)
  · exact passive_step_sub C_circ κ C j sq

private theorem passive_keep_sfe_input {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (i : Fin 2) (val : BitString n)
    (y : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool))
    (hy : y = (if (s.1.inputs i).isNone then
        { s.1 with inputs := Function.update s.1.inputs i (some val) } else s.1, s.2)) :
    GMWRealInv C_circ y := by
  subst hy
  cases hni : (s.1.inputs i).isNone
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hs
  · simpa only [hni, ↓reduceIte] using gmwRealInv_set_input hs i val

private theorem passive_keep_sfe_branch {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (i : Fin 2) (inp : SFEInput (BitString n))
    {y : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hy : y = (match inp with
      | .input val =>
        if (s.1.inputs i).isNone then
          { s.1 with inputs := Function.update s.1.inputs i (some val) }
        else s.1
      | .query => s.1, s.2)) :
    GMWRealInv C_circ y := by
  cases inp with
  | input val =>
    exact passive_keep_sfe_input hs i val y
      (by by_cases hni : (s.1.inputs i).isNone <;>
        simp only [hni, Bool.false_eq_true, ↓reduceIte] at hy ⊢ <;> exact hy)
  | query => rw [hy]; exact hs

private theorem passive_keep_prepMul {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {κ : ℕ} {C : Finset (Fin 2)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s)
    {y : protocolSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (PassiveNetQ C_circ.size n) (PassiveNetR C_circ.size n k)
        (.inr (.inr (.outer .prepMulGate))) ×
      (GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool))}
    (hy : y ∈ (Machine.closeEval
      (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer .prepMulGate)))).run s)).support) :
    GMWRealInv C_circ y.2 := by
  by_cases hcan : s.1.ctrl.canStepGate = true <;> by_cases hlt : s.1.ctrl.gateDone < C_circ.size
  · cases hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) with
    | none =>
      exact passive_keep_outer_pure_mem .ack
        (by dsimp only [gmwHybrid, handlePrepMulGate, StateT.run]; simp [hcan, hlt, hbw]) hs hy
    | some t =>
      rcases t with ⟨op, w₀, w₁⟩
      replace hy := gmwPassive_mem_inr_inr_outer hy
      dsimp only [gmwHybrid, handlePrepMulGate, StateT.run] at hy
      simp only [hcan, ↓reduceIte, hlt, ↓reduceDIte, hbw] at hy
      erw [closeEval_runFrom_liftMultiParty_sample_bind, PMF.map_bind] at hy
      supp_cases hy with ⟨r, z, hz, rfl⟩
      rw [closeEval_runFrom_liftMultiParty_sample_bind] at hz
      supp_cases hz with ⟨sc, hz⟩
      erw [sessionRouter_prepMulOT, closeEval_runFrom_liftMultiParty_pure] at hz
      supp_cases hz
      exact gmwRealInv_stepPrepMulGate C_circ hs hcan hlt hbw r sc
  all_goals
    exact passive_keep_outer_pure_mem .ack
      (by dsimp only [gmwHybrid, handlePrepMulGate, StateT.run]; simp [*]) hs hy

private theorem passive_keep_finishMul {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {κ : ℕ} {C : Finset (Fin 2)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s)
    {y : protocolSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (PassiveNetQ C_circ.size n) (PassiveNetR C_circ.size n k)
        (.inr (.inr (.outer .finishMulGate))) ×
      (GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool))}
    (hy : y ∈ (Machine.closeEval
      (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer .finishMulGate)))).run s)).support) :
    GMWRealInv C_circ y.2 := by
  by_cases hcan : s.1.ctrl.canFinishMul = true <;> by_cases hlt : s.1.ctrl.gateDone < C_circ.size
  · cases hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) with
    | none =>
      exact passive_keep_outer_pure_mem .ack
        (by dsimp only [gmwHybrid, handleFinishMulGate, StateT.run]; simp [hcan, hlt, hbw]) hs hy
    | some t =>
      rcases t with ⟨op, w₀, w₁⟩
      replace hy := gmwPassive_mem_inr_inr_outer hy
      dsimp only [gmwHybrid, handleFinishMulGate, StateT.run] at hy
      simp only [hcan, ↓reduceIte, hlt, ↓reduceDIte, hbw] at hy
      erw [sessionRouter_queryOT_query, sessionRouter_queryOT_query,
        closeEval_runFrom_liftMultiParty_pure, PMF.pure_map] at hy
      supp_cases hy
      exact gmwRealInv_stepFinishMulGate C_circ hs hcan hlt hbw
  all_goals
    exact passive_keep_outer_pure_mem .ack
      (by dsimp only [gmwHybrid, handleFinishMulGate, StateT.run]; simp [*]) hs hy

private theorem passive_keep_outer {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (gq : GMWNetQ) (s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool))
    (hs : GMWRealInv C_circ s)
    (y : protocolSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (PassiveNetQ C_circ.size n) (PassiveNetR C_circ.size n k) (.inr (.inr (.outer gq))) ×
      (GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)))
    (hy : y ∈ (Machine.closeEval
      (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer gq)))).run s)).support) :
    GMWRealInv C_circ y.2 := by
  cases gq with
  | shareInput i =>
    by_cases hc :
        ((s.1.inputs i).isSome && (s.1.ctrl.inMask i).isNone && !s.1.ctrl.aborted) = true
    · replace hy := gmwPassive_mem_inr_inr_outer hy
      dsimp only [gmwHybrid, StateT.run] at hy
      simp only [hc, ↓reduceIte] at hy
      erw [closeEval_runFrom_liftMultiParty_sample_bind, PMF.map_bind] at hy
      supp_cases hy with ⟨m, z, hz, rfl⟩
      erw [closeEval_runFrom_liftMultiParty_pure] at hz
      supp_cases hz
      exact passive_keep_shareInput_some hs i hc m
    · exact passive_keep_outer_pure_mem (C := C) .ack
        (by simp [gmwHybrid, StateT.run, hc]) hs hy
  | evalLocalGate =>
    by_cases hcan : s.1.ctrl.canStepGate = true
    · by_cases hlt : s.1.ctrl.gateDone < C_circ.size
      · exact passive_keep_outer_pure_mem (C := C) .ack
          (by simp [gmwHybrid, StateT.run, hcan, hlt])
          (gmwRealInv_stepLocalGate C_circ hs hcan hlt) hy
      · exact passive_keep_outer_pure_mem (C := C) .ack
          (by simp [gmwHybrid, StateT.run, hcan, hlt]) hs hy
    · exact passive_keep_outer_pure_mem (C := C) .ack
        (by simp [gmwHybrid, StateT.run, hcan]) hs hy
  | prepMulGate => exact passive_keep_prepMul C_circ hs hy
  | finishMulGate => exact passive_keep_finishMul C_circ hs hy
  | deliverOutput i =>
    by_cases hc : s.1.ctrl.canDeliver C_circ.size = true
    · refine passive_keep_outer_pure_mem (C := C) .ack
        (s1' := { s.1 with
          ctrl := { s.1.ctrl with delivered := Function.update s.1.ctrl.delivered i true } })
        (by simp [gmwHybrid, StateT.run, hc]) ?_ hy
      simp only [GMWControl.canDeliver, Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨hs.mask_imp_input, hs.gateDone_le, fun his => let ⟨x, hx⟩ := hs.wireInv his;
          ⟨x, ⟨hx.input0, hx.input1, hx.mask0, hx.mask1, hx.gateDone_le, hx.gate_xor_eq⟩⟩,
        hs.pos_gateDone_inputsShared, hs.curPrep_inputsShared, fun k hk => ?_, hs.curPrep_mul,
        hs.ot_unused_ge, hs.ot_curPrep, hs.gateOTOut_ge⟩
      by_cases hki : k = i
      · subst hki
        exact ⟨hc.1.2, hc.2⟩
      · exact hs.delivered_ready k (by simpa [Function.update_of_ne hki] using hk)
    · exact passive_keep_outer_pure_mem (C := C) .ack
        (by simp [gmwHybrid, StateT.run, hc]) hs hy
  | abort => exact passive_keep_outer_pure_mem (C := C) .ack rfl (gmwRealInv_set_aborted hs) hy
  | readView i =>
    by_cases hi : i ∈ C
    · exact passive_keep_outer_pure_mem (C := C) (.view (some (s.1.extractView C_circ i)))
        (by simp [gmwHybrid, StateT.run, hi]) hs hy
    · exact passive_keep_outer_pure_mem (C := C) (.view none)
        (by simp [gmwHybrid, StateT.run, hi]) hs hy

private theorem passive_keep {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × SFEInput (BitString n)) ⊕ PassiveNetQ C_circ.size n)
    (s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool))
    (hs : GMWRealInv C_circ s)
    (y : protocolSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (PassiveNetQ C_circ.size n) (PassiveNetR C_circ.size n k) q ×
      (GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)))
    (hy : y ∈ (Machine.closeEval
      (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle q).run s)).support) :
    GMWRealInv C_circ y.2 := by
  rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | ⟨gq | ⟨j, sq⟩⟩⟩
  · replace hy := gmwPassive_mem_inl hy
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte] at hy
      supp_cases hy
      exact hs
    · simp only [hi, ↓reduceIte] at hy
      supp_cases hy
      refine passive_keep_sfe_branch hs i inp ?_
      cases inp <;> split_ifs <;> rfl
  · replace hy := gmwPassive_mem_inr_inl hy
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte] at hy
      supp_cases hy
      refine passive_keep_sfe_branch hs i inp ?_
      cases inp <;> split_ifs <;> rfl
    · simp only [hi, ↓reduceIte] at hy
      supp_cases hy
      exact hs
  · exact passive_keep_outer C_circ κ C gq s hs y hy
  · replace hy := gmwPassive_mem_inr_inr_sub hy
    rcases sq with ⟨i, x⟩ | bq
    · supp_cases hy
      exact hs
    · supp_cases hy
      obtain ⟨hsm, hrc, _⟩ := stepOTState_fields bq (s.2 j)
      exact gmwRealInv_update_ot hs j hsm hrc

/-- For every static corruption set `C : Finset (Fin 2)`, dummy-adversary execution of
`gmwPassiveProtocol C_circ` has the exact same output distribution as ideal `fsfe` composed with
`gmwPassiveSim C_circ`. -/
theorem exec_gmwPassiveProtocol_eq {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (RoutedNetQ 2 (SFEInput (BitString n))
        (MultiNetQ (2 * C_circ.size) GMWNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))
      (RoutedNetR (SFEOutput (BitString k))
        (GMWNetR n k C_circ.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)))
    (κ : ℕ) (z : List Bool) :
    (exec (gmwPassiveProtocol C_circ) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) C Z κ z).eval := by
  rw [exec_dummyAdversary]
  refine (Machine.eval_run_eq_of_kernel
    (execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
      (gmwPassiveSim C_circ) κ C)
    (corruptRouter C (gmwPassiveProtocol C_circ κ C))
    (GMWRealInv C_circ) (fun s => PMF.pure (passiveIdealOfReal C_circ C s))
    (passive_step C_circ κ C) (passive_keep C_circ κ C) ?_ ?_ (Z κ z)).symm
  · dsimp only [execMachine, Machine.init, liftAdversary, Machine.liftRight, fsfe,
      IdealFunctionality.toProtocol, gmwPassiveSim, gmwPassiveProtocol, Machine.comp,
      multiHybridWrap, gmwHybrid, sessionRouter, SSP.parFin, SSP.prodOfDep, SSP.parFinDep,
      corruptRouter, fot]
    simp only [ProbComp.eval_bind, ProbComp.eval_pi_pure, ProbComp.eval_pure, PMF.pure_bind]
    have hinit : passiveIdealOfReal C_circ C ({}, fun _ => {}) = ({}, {}) := by
      dsimp only [passiveIdealOfReal, passiveGateOTPending]
      refine Prod.ext ?_ rfl
      by_cases h1 : 1 ∈ C <;>
        (apply GMWPassiveSimState.ext <;> (try funext x) <;>
          simp [h1, passiveGateOTPending, OTState.status])
    rw [hinit]
  · intro s hs
    dsimp only [execMachine, Machine.init, liftAdversary, Machine.liftRight, gmwPassiveProtocol,
      Machine.comp, multiHybridWrap, gmwHybrid, sessionRouter, SSP.parFin, SSP.prodOfDep,
      SSP.parFinDep, corruptRouter, IdealFunctionality.toProtocol, fot] at hs
    simp only [ProbComp.eval_bind, ProbComp.eval_pi_pure, ProbComp.eval_pure, PMF.pure_bind] at hs
    erw [PMF.mem_support_pure_iff] at hs
    subst hs
    refine ⟨fun _ h => by simp at h, Nat.zero_le _,
      fun h => by simp [GMWControl.inputsShared] at h,
      fun h => by change (0 : ℕ) < 0 at h; omega,
      fun h => by simp at h, fun _ h => by simp at h, fun h => by simp at h,
      fun _ _ _ => ⟨rfl, rfl⟩, fun h => by simp at h, fun _ _ => rfl⟩

/-- At `C = ∅`, dummy-adversary execution of `gmwFotProtocol C_circ` (equivalently
`gmwPassiveProtocol C_circ`) has the exact same output distribution as ideal `fsfe` composed
with `gmwPassiveSim C_circ`. -/
theorem exec_gmwFotProtocol_empty_eq {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (RoutedNetQ 2 (SFEInput (BitString n))
        (MultiNetQ (2 * C_circ.size) GMWNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))
      (RoutedNetR (SFEOutput (BitString k))
        (GMWNetR n k C_circ.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)))
    (κ : ℕ) (z : List Bool) :
    (exec (gmwFotProtocol C_circ) (dummyAdversary 2 _ _) ∅ Z κ z).eval =
      (exec (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) ∅ Z κ z).eval := by
  rw [show exec (gmwFotProtocol C_circ) (dummyAdversary 2 _ _) ∅ Z κ z =
    exec (gmwPassiveProtocol C_circ) (dummyAdversary 2 _ _) ∅ Z κ z from rfl]
  exact exec_gmwPassiveProtocol_eq C_circ ∅ Z κ z

/-- Concrete `0`-error honest/passive-OT UC realization for `gmwFotProtocol C_circ` under
`test.corrupted = ∅`: every static-empty test achieves advantage `0` against
`gmwPassiveSim C_circ`. -/
theorem gmwFotProtocol_honest_indistinguishableWithin {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Resource : Type*} :
    Game.IndistinguishableWithin (ucDummyGame (gmwFotProtocol C_circ))
      (ucGame (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol (gmwPassiveSim C_circ))
      (fun (_ : ℕ) (_ : Resource) test => test.corrupted = ∅) (fun _ _ => 0) := by
  intro κ r test hc
  dsimp only [ucDummyGame, ucGame]
  rw [← UC.advantage, hc, UC.advantage, exec_gmwFotProtocol_empty_eq]
  dsimp only [Game.advantage]
  exact le_of_eq (nnDist_self _)

/-- Concrete `0`-error dummy-adversary realization for `gmwPassiveProtocol C_circ` across every
static corruption set `C : Finset (Fin 2)` and arbitrary resource predicate `Within`. -/
theorem gmwPassiveProtocol_indistinguishableWithin {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Resource : Type*}
    (Within : ℕ → Resource → UCTest 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (RoutedNetQ 2 (SFEInput (BitString n))
        (MultiNetQ (2 * C_circ.size) GMWNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))
      (RoutedNetR (SFEOutput (BitString k))
        (GMWNetR n k C_circ.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)) → Prop) :
    Game.IndistinguishableWithin (ucDummyGame (gmwPassiveProtocol C_circ))
      (ucGame (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol (gmwPassiveSim C_circ))
      Within (fun _ _ => 0) := by
  intro κ r test _
  dsimp only [ucDummyGame, ucGame]
  rw [← UC.advantage, UC.advantage, exec_gmwPassiveProtocol_eq]
  dsimp only [Game.advantage]
  exact le_of_eq (nnDist_self _)

/-- Concrete `0`-error `EmulatesDummyWithin` realization of
`fsfe (MPC.circuitFunctionality 2 n k C_circ)` by `gmwPassiveProtocol C_circ` with simulator call
budget `Polynomial.C 2` (`2` calls per activation). -/
theorem gmwPassiveProtocol_emulatesDummyWithin {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) :
    EmulatesDummyWithin (gmwPassiveProtocol C_circ)
      (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol (Polynomial.C 2) (fun _ _ => 0) :=
  ⟨gmwPassiveSim C_circ, fun κ C => by
      simpa only [Polynomial.eval_C] using gmwPassiveSim_isBounded C_circ κ C,
    fun C Z _ _ κ z => by
      rw [advantage, exec_gmwPassiveProtocol_eq]
      exact le_of_eq (nnDist_self _)⟩

/-- All-corruption UC realization of `fsfe (MPC.circuitFunctionality 2 n k C_circ)` by
`gmwPassiveProtocol C_circ`. -/
theorem gmwPassiveProtocol_realizes {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) :
    Realizes (gmwPassiveProtocol C_circ) (fsfe (circuitFunctionality 2 n k C_circ)) :=
  (gmwPassiveProtocol_emulatesDummyWithin C_circ).emulatesWithin.emulates fun _ _ => negligible_zero

end Cslib.Crypto.Protocols.UC.GMW2PC
