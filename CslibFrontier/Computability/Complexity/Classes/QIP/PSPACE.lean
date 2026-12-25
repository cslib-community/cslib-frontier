/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP
public import CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.CompressOracle
public import CslibFrontier.Computability.Complexity.Classes.QIP.InputUniform
public import CslibFrontier.Computability.Complexity.Classes.QIP.PerfectCompleteness
public import CslibFrontier.Computability.Complexity.Classes.QIP.UniformBridge
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Counter

import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Complexity.Classes.QIP.IP
import CslibFrontier.Computability.Complexity.Classes.QIP.UniformOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# `QIP = PSPACE`

This module proves the Jain–Ji–Upadhyay–Watrous theorem `QIP = PSPACE`
([JainJiUpadhyayWatrous2011, §1.2 and §§3–4]) for both languages and promise problems, over every
`α : Type` and every injective binary encoding `enc : α ↪ List Bool`, for both
**full-input-generated** verifiers (`Cslib.Quantum.InputUniformInteractiveVerifier`, matching
[JainJiUpadhyayWatrous2011, §2.4]) and **length-uniform** verifiers
(`Cslib.Quantum.UniformInteractiveVerifier`), together with their exact equivalence:

* `Cslib.Complexity.PromiseQIPInput_subset_promiseClass_PSPACE` and
  `Cslib.Complexity.QIPInput_subset_PSPACE` (direct upper bound for full-input-generated verifiers);
* `Cslib.Complexity.PromiseQIP_subset_promiseClass_PSPACE` and
  `Cslib.Complexity.QIP_subset_PSPACE` (`QIP ⊆ PSPACE`, via `PromiseQIP_subset_PromiseQIPInput`);
* `Cslib.Complexity.promiseClass_PSPACE_subset_PromiseQIP` (lifting
  `Cslib.Complexity.PSPACE_subset_QIP` from `CslibFrontier.Computability.Complexity.Classes.QIP.IP`,
  which composes Shamir's `PSPACE ⊆ IP` [Shamir1992] with `IP ⊆ AM[poly]` [GoldwasserSipser1986]);
* `Cslib.Complexity.PromiseQIPInput_eq_promiseClass_PSPACE`, `Cslib.Complexity.QIPInput_eq_PSPACE`,
  `Cslib.Complexity.PromiseQIP_eq_promiseClass_PSPACE`, and `Cslib.Complexity.QIP_eq_PSPACE`;
* `Cslib.Complexity.PromiseQIPInput_eq_PromiseQIP` and `Cslib.Complexity.QIPInput_eq_QIP`.

## Proof architecture

Given a full-input-generated verifier `V : Cslib.Quantum.InputUniformInteractiveVerifier` separating
a promise problem `X` with completeness `2 / 3` and soundness `1 / 3` (equivalently in terms of
`qipUnitaryValue` or general finite-dimensional CPTP-channel provers via
`Cslib.Complexity.mem_PromiseQIPInput_iff_qipUnitaryValue` and
`Cslib.Complexity.mem_PromiseQIPInput_iff_qipChannelValue`):

1. **Zero-message padding and exact multi-round oracle.** `V.toPaddedVerifierFin x` pads `0`-message
   instances to `2` messages via `Cslib.Quantum.padZeroToTwo` (so every instance has
   `2 * V.paddedRounds x ≥ 2` messages) and reindexes qubit registers onto `Fin (2 ^ v)` and
   `Fin (2 ^ w)` via `Cslib.BitString.equivFin`. Every step circuit is
   `(V.exchangeTurns x ++ [V.finalTurn x]).getD t []`, whose exact `GaussianInt / (√2) ^ h` entries
   are computed in polynomial space by reusing `Cslib.Quantum.PhaseGateCode.entryNum` and
   `Cslib.Quantum.PhaseGateCode.entrySqrt2Exp` ([Aharonov2003], [FortnowRogers1999]), with initial
   basis index `v0 = 0` (and shared private helpers also build the direct `v0 = lsbValue (enc a)`
   oracle `Cslib.Quantum.UniformInteractiveVerifier.toMultiRoundOracle`).
2. **Perfect completeness at threshold `1 / 2`.** `Cslib.Quantum.toPerfectCompleteness` at
   `a = 1 / 2` turns completeness `≥ 2 / 3 ≥ 1 / 2` into exact completeness `1` and soundness
   `≤ 1 / 3` into soundness `≤ 1 - (1 / 2 - 1 / 3) ^ 2 = 35 / 36`. Because its final-step rotation
   at `a = 1 / 2` has exact Hadamard entries `±1 / √2`,
   `Cslib.Quantum.QIPMultiRoundOracle.toPerfectCompletenessHalf` lifts any exact
   `QIPMultiRoundOracle` through `toPerfectCompleteness · (1 / 2)` in polynomial space with no
   approximation error.
3. **Round compression and fixed-point MMWU.** Applying
   `Cslib.Complexity.mem_promiseClass_PSPACE_of_qipMultiRoundOracle` ([KitaevWatrous2000],
   [Watrous2008], [AroraHazanKale2012], [JainJiUpadhyayWatrous2011]) with constant soundness
   threshold `35 / 36 < 1` places `X` in `promiseClass (PSPACE enc)`.
4. **Equivalence with length-uniform `QIP`.** Combining
   `promiseClass (PSPACE enc) ⊆ PromiseQIP enc ⊆ PromiseQIPInput enc ⊆ promiseClass (PSPACE enc)`
   (using `Cslib.Complexity.PromiseQIP_subset_PromiseQIPInput` from `QIP.InputUniform`) closes the
   cycle for both promise problems and languages.

## Model and scope

All classes are stated at universe `α : Type` with standard thresholds `2 / 3` and `1 / 3`, verifier
circuits over `Cslib.Quantum.PhaseGateCode` (Hadamard, NOT, CNOT, Toffoli, `S`, controlled-`S`, and
their inverses, containing the Toffoli, Hadamard, and `S` gates of [JainJiUpadhyayWatrous2011]), and
unrestricted finite-dimensional prover strategies. `Cslib.Complexity.PromiseQIPInput` and
`Cslib.Complexity.QIPInput` generate unary widths and gate lists in polynomial time from the full
input `x : List Bool` and start in the all-zero state (with no `x.length ≤ privateWidth x` bound);
`Cslib.Complexity.PromiseQIP` and `Cslib.Complexity.QIP` generate them from unary `x.length` and
supply `x` in `inputState`. `Cslib.Complexity.PSPACE` is total deterministic decision by a single
native multi-tape Turing machine in polynomial space. Equivalence to arbitrary elementary universal
gate sets (Solovay–Kitaev), uniform `QIP(m) = QIP(3)` gate compilation, and general
inverse-polynomial-gap multi-round thresholds are outside the scope of this module.

## Main definitions

* `Cslib.Quantum.perfectCompletenessVEquiv`, `Cslib.Quantum.perfectCompletenessMEquiv`: explicit
  `Fin` indexings of the private and message registers of `toPerfectCompleteness`.
* `Cslib.Quantum.toPerfectCompletenessHalfFin`: `toPerfectCompleteness` at threshold `1 / 2`,
  reindexed onto `Fin (4 * dV)` and `Fin (2 * (dV * dM))`.
* `Cslib.Quantum.QIPMultiRoundOracle.perfectCompletenessHalfStep`,
  `Cslib.Quantum.QIPMultiRoundOracle.toPerfectCompletenessHalf`: polynomial-space lift of a
  `QIPMultiRoundOracle` through `toPerfectCompletenessHalfFin`.
* `Cslib.Quantum.UniformInteractiveVerifier.paddedRounds`,
  `Cslib.Quantum.UniformInteractiveVerifier.toPaddedVerifierFin`,
  `Cslib.Quantum.UniformInteractiveVerifier.paddedStepEntry`,
  `Cslib.Quantum.UniformInteractiveVerifier.toMultiRoundOracle`: `0`-to-`2`-padded `Fin`-indexed
  verifier and its exact polynomial-space `QIPMultiRoundOracle` for length-uniform verifiers.
* `Cslib.Quantum.InputUniformInteractiveVerifier.paddedRounds`,
  `Cslib.Quantum.InputUniformInteractiveVerifier.toPaddedVerifierFin`,
  `Cslib.Quantum.InputUniformInteractiveVerifier.paddedStepEntry`,
  `Cslib.Quantum.InputUniformInteractiveVerifier.toMultiRoundOracle`: `0`-to-`2`-padded
  `Fin`-indexed verifier and its exact polynomial-space `QIPMultiRoundOracle` for
  full-input-generated verifiers.

## Main results

* `Cslib.Quantum.qipUnitaryValue_toPerfectCompletenessHalfFin`,
  `Cslib.Quantum.QIPMultiRoundOracle.toPerfectCompletenessHalf_represents`: value preservation and
  exact oracle representation for the `a = 1 / 2` perfect-completeness lift.
* `Cslib.Quantum.UniformInteractiveVerifier.qipUnitaryValue_toPaddedVerifierFin`,
  `Cslib.Quantum.UniformInteractiveVerifier.toMultiRoundOracle_represents`,
  `Cslib.Quantum.UniformInteractiveVerifier.polyBounded_paddedRounds`: value preservation, exact
  oracle representation, and polynomial round bound for length-uniform verifiers.
* `Cslib.Quantum.InputUniformInteractiveVerifier.qipUnitaryValue_toPaddedVerifierFin`,
  `Cslib.Quantum.InputUniformInteractiveVerifier.toMultiRoundOracle_represents`,
  `Cslib.Quantum.InputUniformInteractiveVerifier.polyBounded_paddedRounds`: value preservation,
  exact oracle representation, and polynomial round bound for full-input-generated verifiers.
* `Cslib.Complexity.PromiseQIPInput_subset_promiseClass_PSPACE`,
  `Cslib.Complexity.PromiseQIPInput_eq_promiseClass_PSPACE`,
  `Cslib.Complexity.PromiseQIPInput_eq_PromiseQIP`,
  `Cslib.Complexity.PromiseQIP_subset_promiseClass_PSPACE`,
  `Cslib.Complexity.promiseClass_PSPACE_subset_PromiseQIP`,
  `Cslib.Complexity.PromiseQIP_eq_promiseClass_PSPACE`:
  `PromiseQIPInput = PromiseQIP = promiseClass PSPACE`.
* `Cslib.Complexity.QIPInput_subset_PSPACE`, `Cslib.Complexity.QIPInput_eq_PSPACE`,
  `Cslib.Complexity.QIPInput_eq_QIP`, `Cslib.Complexity.QIP_subset_PSPACE`,
  `Cslib.Complexity.QIP_eq_PSPACE`: `QIPInput = QIP = PSPACE`.

## References

* [D. Aharonov, *A Simple Proof that Toffoli and Hadamard are Quantum Universal*][Aharonov2003]
* [S. Arora, E. Hazan, S. Kale, *The Multiplicative Weights Update Method: a Meta-Algorithm and
  Applications*][AroraHazanKale2012]
* [L. Fortnow, J. Rogers, *Complexity Limitations on Quantum Computation*][FortnowRogers1999]
* [S. Goldwasser, M. Sipser, *Private Coins versus Public Coins in Interactive Proof
  Systems*][GoldwasserSipser1986]
* [R. Jain, Z. Ji, S. Upadhyay, J. Watrous, *QIP = PSPACE*][JainJiUpadhyayWatrous2011]
* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [A. Shamir, *IP = PSPACE*][Shamir1992]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
-/

public section

namespace Cslib.Quantum

open Finset _root_.Matrix Turing.MultiTapeTM

/-! ### `Fin` indexing and oracle lift for `toPerfectCompleteness` at `a = 1 / 2` -/

/-- Pack the private register `(A, Q, v) : Bool × Bool × Fin dV` of `toPerfectCompleteness` into
`Fin (4 * dV)` as `A.toNat + 2 * Q.toNat + 4 * v.val`. -/
def perfectCompletenessVEquiv (dV : ℕ) : Bool × Bool × Fin dV ≃ Fin (4 * dV) where
  toFun := fun (A, Q, v) =>
    ⟨A.toNat + 2 * Q.toNat + 4 * v.val, by
      have hA := A.toNat_lt
      have hQ := Q.toNat_lt
      have hv := v.isLt
      omega⟩
  invFun k :=
    (decide (k.val % 2 = 1), decide (k.val / 2 % 2 = 1),
      ⟨k.val / 4, Nat.div_lt_of_lt_mul k.isLt⟩)
  left_inv := fun (A, Q, ⟨v, _⟩) => by
    cases A <;> cases Q <;>
      simp only [Bool.toNat_false, Bool.toNat_true, Prod.mk.injEq, Fin.mk.injEq,
        decide_eq_true_eq, decide_eq_false_iff_not] <;>
      omega
  right_inv := fun ⟨k, _⟩ => by
    apply Fin.ext
    dsimp only
    by_cases h1 : k % 2 = 1 <;> by_cases h2 : k / 2 % 2 = 1 <;> simp [h1, h2] <;> omega

/-- Numeric value of `perfectCompletenessVEquiv`. -/
@[simp] theorem perfectCompletenessVEquiv_apply_val (dV : ℕ) (A Q : Bool) (v : Fin dV) :
    (perfectCompletenessVEquiv dV (A, Q, v)).val = A.toNat + 2 * Q.toNat + 4 * v.val := by
  rfl

/-- Inverse formula for `perfectCompletenessVEquiv`. -/
@[simp] theorem perfectCompletenessVEquiv_symm_apply (dV : ℕ) (k : Fin (4 * dV)) :
    (perfectCompletenessVEquiv dV).symm k =
      (decide (k.val % 2 = 1), decide (k.val / 2 % 2 = 1),
        ⟨k.val / 4, Nat.div_lt_of_lt_mul k.isLt⟩) := by
  rfl

/-- Pack the message register `(d, w, mm) : Bool × Fin dV × Fin dM` of `toPerfectCompleteness` into
`Fin (2 * (dV * dM))` as `d.toNat + 2 * (w.val + dV * mm.val)`. -/
def perfectCompletenessMEquiv (dV dM : ℕ) : Bool × Fin dV × Fin dM ≃ Fin (2 * (dV * dM)) where
  toFun := fun (d, w, mm) =>
    ⟨d.toNat + 2 * (w.val + dV * mm.val), by
      have hd := d.toNat_lt
      have hlt : dV * mm.val + w.val < dM * dV :=
        Nat.mul_add_lt_mul_of_lt_of_lt mm.isLt w.isLt
      rw [mul_comm dM dV] at hlt
      omega⟩
  invFun k :=
    have hdV : 0 < dV := Nat.pos_of_ne_zero fun h0 => by
      have hk := k.isLt
      simp [h0] at hk
    (decide (k.val % 2 = 1),
      ⟨k.val / 2 % dV, Nat.mod_lt _ hdV⟩,
      ⟨k.val / 2 / dV, Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul k.isLt)⟩)
  left_inv := fun (d, ⟨w, hw⟩, ⟨mm, _⟩) => by
    have hdiv2 : (d.toNat + 2 * (w + dV * mm)) / 2 = w + dV * mm := by
      cases d <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    have hmod2 : decide ((d.toNat + 2 * (w + dV * mm)) % 2 = 1) = d := by
      cases d <;> simp
    simp only [hdiv2, hmod2, Prod.mk.injEq, Fin.mk.injEq, true_and]
    exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw],
      by rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hw), Nat.div_eq_of_lt hw, zero_add]⟩
  right_inv := fun ⟨k, _⟩ => by
    apply Fin.ext
    dsimp only
    have hdm := Nat.mod_add_div (k / 2) dV
    by_cases h1 : k % 2 = 1 <;> simp [h1] <;> omega

/-- Numeric value of `perfectCompletenessMEquiv`. -/
@[simp] theorem perfectCompletenessMEquiv_apply_val (dV dM : ℕ) (d : Bool) (w : Fin dV)
    (mm : Fin dM) :
    (perfectCompletenessMEquiv dV dM (d, w, mm)).val = d.toNat + 2 * (w.val + dV * mm.val) := by
  rfl

/-- Inverse formula for `perfectCompletenessMEquiv`. -/
@[simp] theorem perfectCompletenessMEquiv_symm_apply (dV dM : ℕ) (k : Fin (2 * (dV * dM))) :
    (perfectCompletenessMEquiv dV dM).symm k =
      (decide (k.val % 2 = 1),
        ⟨k.val / 2 % dV, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by
          have hk := k.isLt
          simp [h0] at hk)⟩,
        ⟨k.val / 2 / dV, Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul k.isLt)⟩) := by
  rfl

/-- `toPerfectCompleteness V (1 / 2)` reindexed onto `Fin (4 * dV)` and `Fin (2 * (dV * dM))` along
`perfectCompletenessVEquiv` and `perfectCompletenessMEquiv`. -/
@[expose] noncomputable def toPerfectCompletenessHalfFin {m dV dM : ℕ}
    (V : QIPVerifier m (Fin dV) (Fin dM)) :
    QIPVerifier (m + 2) (Fin (4 * dV)) (Fin (2 * (dV * dM))) :=
  (toPerfectCompleteness V (1 / 2) (by norm_num) (by norm_num)).reindex
    (perfectCompletenessVEquiv dV) (perfectCompletenessMEquiv dV dM)

/-- Reindexing `toPerfectCompleteness V (1 / 2)` onto `Fin` registers preserves
`qipUnitaryValue`. -/
theorem qipUnitaryValue_toPerfectCompletenessHalfFin {m dV dM : ℕ}
    (V : QIPVerifier m (Fin dV) (Fin dM)) :
    qipUnitaryValue (toPerfectCompletenessHalfFin V) =
      qipUnitaryValue (toPerfectCompleteness V (1 / 2) (by norm_num) (by norm_num)) :=
  qipUnitaryValue_reindex _ _ _

private structure PCQueryIn where
  rounds : ℕ
  dimV : ℕ
  query : QIPEntryQuery

private enc_structure encPCQueryIn : PCQueryIn where
  rounds : encNat, dimV : encNat, query : encQIPEntryQuery

private structure PCCombineIn where
  rounds : ℕ
  dimV : ℕ
  accBit : Bool
  query : QIPEntryQuery
  base : QIPSqrt2Entry

private enc_structure encPCCombineIn : PCCombineIn where
  rounds : encNat, dimV : encNat, accBit : encBool,
  query : encQIPEntryQuery, base : encQIPSqrt2Entry

private def pcBaseQuery (r dV : ℕ) (q : QIPEntryQuery) : QIPEntryQuery :=
  ⟨q.stepIdx, if q.stepIdx = r then q.rowM / 2 % dV else q.rowV / 4,
    q.rowM / 2 / dV, q.colV / 4, q.colM / 2 / dV⟩

private def pcCombineEntry (r dV : ℕ) (accBit : Bool) (q : QIPEntryQuery)
    (base : QIPSqrt2Entry) : QIPSqrt2Entry :=
  let rA := decide (q.rowV % 2 = 1)
  let rQ := decide (q.rowV / 2 % 2 = 1)
  let rv := q.rowV / 4
  let rd := decide (q.rowM % 2 = 1)
  let rw := q.rowM / 2 % dV
  let rm := q.rowM / 2 / dV
  let cA := decide (q.colV % 2 = 1)
  let cQ := decide (q.colV / 2 % 2 = 1)
  let cv := q.colV / 4
  let cd := decide (q.colM % 2 = 1)
  let cw := q.colM / 2 % dV
  let cm := q.colM / 2 / dV
  if q.stepIdx ≤ r then
    let rA' := if q.stepIdx = r then xor rA (accBit && rd) else rA
    let rw' := if q.stepIdx = r then rv else rw
    if decide (rA' = cA) && decide (rQ = cQ) && decide (rd = cd) && decide (rw' = cw) then
      base
    else ⟨0, 0⟩
  else
    if decide (rQ = xor cd cA) && decide (rv = cv) && decide (rd = cQ) &&
        decide (rw = cw) && decide (rm = cm) then
      ⟨if rA && cA then -1 else 1, 1⟩
    else ⟨0, 0⟩

/-- Single exact `GaussianInt / (√2) ^ h` entry of `toPerfectCompletenessHalfFin` computed from a
base multi-round oracle `O` (characterized on in-bounds queries by
`QIPMultiRoundOracle.toPerfectCompletenessHalf_represents`). -/
def QIPMultiRoundOracle.perfectCompletenessHalfStep {α : Type} {enc : α ↪ List Bool}
    (O : QIPMultiRoundOracle enc) (a : α) (q : QIPEntryQuery) : QIPSqrt2Entry :=
  let r := O.messages a / 2
  let dV := O.dimV a
  pcCombineEntry r dV (O.acc a (q.rowM / 2 % dV)) q (O.step a (pcBaseQuery r dV q))

section PCOraPolySpace

attribute [local irreducible] encGaussianInt encNat encIntBin

private theorem pcBaseQuery_pt :
    ComputableInPolyTime (fun x : PCQueryIn => pcBaseQuery x.rounds x.dimV x.query)
      encPCQueryIn encQIPEntryQuery := by
  have hmid : ComputableInPolyTime (fun x : PCQueryIn => decide (x.query.stepIdx = x.rounds))
      encPCQueryIn encBool :=
    ComputableInPolyTime.decide_eq'
      (by polytime : ComputableInPolyTime (fun x : PCQueryIn => x.query.stepIdx) _ encNat)
      (by polytime : ComputableInPolyTime (fun x : PCQueryIn => x.rounds) _ encNat)
  exact encQIPEntryQuery_mk_polyTime (by polytime)
    (ComputableInPolyTime.ite_decide hmid (by polytime) (by polytime))
    (by polytime) (by polytime) (by polytime)

private theorem pcCombineEntry_pt :
    ComputableInPolyTime
      (fun x : PCCombineIn => pcCombineEntry x.rounds x.dimV x.accBit x.query x.base)
      encPCCombineIn encQIPSqrt2Entry := by
  have hbit0 : ComputableInPolyTime (fun n : ℕ => decide (n % 2 = 1)) encNat encBool :=
    ComputableInPolyTime.decide_eq'
      (by polytime : ComputableInPolyTime (fun n : ℕ => n % 2) encNat encNat) (.const 1)
  have hbit1 : ComputableInPolyTime (fun n : ℕ => decide (n / 2 % 2 = 1)) encNat encBool :=
    ComputableInPolyTime.decide_eq'
      (by polytime : ComputableInPolyTime (fun n : ℕ => n / 2 % 2) encNat encNat) (.const 1)
  have hdiv4 : ComputableInPolyTime (fun n : ℕ => n / 4) encNat encNat := by polytime
  have hmodM : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / 2 % p.2)
      (encProd encNat encNat) encNat := by polytime
  have hdivM : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / 2 / p.2)
      (encProd encNat encNat) encNat := by polytime
  have hq := encPCCombineIn_query_polyTime (ComputableInPolyTime.id' (encIn := encPCCombineIn))
  have hr := encPCCombineIn_rounds_polyTime (ComputableInPolyTime.id' (encIn := encPCCombineIn))
  have hdV := encPCCombineIn_dimV_polyTime (ComputableInPolyTime.id' (encIn := encPCCombineIn))
  have hacc := encPCCombineIn_accBit_polyTime (ComputableInPolyTime.id' (encIn := encPCCombineIn))
  have hbase := encPCCombineIn_base_polyTime (ComputableInPolyTime.id' (encIn := encPCCombineIn))
  have ht := encQIPEntryQuery_stepIdx_polyTime hq
  have hrV := encQIPEntryQuery_rowV_polyTime hq
  have hrM := encQIPEntryQuery_rowM_polyTime hq
  have hcV := encQIPEntryQuery_colV_polyTime hq
  have hcM := encQIPEntryQuery_colM_polyTime hq
  have hrA := hbit0.comp hrV
  have hrQ := hbit1.comp hrV
  have hrv := hdiv4.comp hrV
  have hrd := hbit0.comp hrM
  have hrw := hmodM.comp (hrM.prod hdV)
  have hrm := hdivM.comp (hrM.prod hdV)
  have hcA := hbit0.comp hcV
  have hcQ := hbit1.comp hcV
  have hcv := hdiv4.comp hcV
  have hcd := hbit0.comp hcM
  have hcw := hmodM.comp (hcM.prod hdV)
  have hcm := hdivM.comp (hcM.prod hdV)
  have hmid := ComputableInPolyTime.decide_eq' ht hr
  have hrA' := ComputableInPolyTime.ite_decide hmid
    (ComputableInPolyTime.bool_xor.comp (hrA.prod (hacc.bool_and' hrd))) hrA
  have hrw' := ComputableInPolyTime.ite_decide hmid hrv hrw
  have hcondLe :=
    (((ComputableInPolyTime.decide_eq' hrA' hcA).bool_and'
        (ComputableInPolyTime.decide_eq' hrQ hcQ)).bool_and'
      (ComputableInPolyTime.decide_eq' hrd hcd)).bool_and'
      (ComputableInPolyTime.decide_eq' hrw' hcw)
  have hcondLast :=
    ((((ComputableInPolyTime.decide_eq' hrQ
          (ComputableInPolyTime.bool_xor.comp (hcd.prod hcA))).bool_and'
        (ComputableInPolyTime.decide_eq' hrv hcv)).bool_and'
      (ComputableInPolyTime.decide_eq' hrd hcQ)).bool_and'
      (ComputableInPolyTime.decide_eq' hrw hcw)).bool_and'
      (ComputableInPolyTime.decide_eq' hrm hcm)
  have hrot := (ComputableInPolyTime.of_finite (encOut := encQIPSqrt2Entry)
    fun p : Bool × Bool => (⟨if p.1 && p.2 then -1 else 1, 1⟩ : QIPSqrt2Entry)).comp (hrA.prod hcA)
  exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.binary_le' ht hr)
    (ComputableInPolyTime.ite hcondLe hbase (.const (QIPSqrt2Entry.mk 0 0)))
    (ComputableInPolyTime.ite hcondLast hrot (.const (QIPSqrt2Entry.mk 0 0)))

private theorem perfectCompletenessHalfStep_ps {α : Type} {enc : α ↪ List Bool}
    (O : QIPMultiRoundOracle enc) :
    ComputableInPolySpace (fun x : α × QIPEntryQuery => O.perfectCompletenessHalfStep x.1 x.2)
      (encProd enc encQIPEntryQuery) encQIPSqrt2Entry := by
  let pt {γ δ : Type} {e₁ : γ ↪ List Bool} {e₂ : δ ↪ List Bool} {f : γ → δ} :=
    @ComputableInPolySpace.of_polyTime γ δ f e₁ e₂
  have ha := pt (ComputableInPolyTime.fst enc encQIPEntryQuery)
  have hq := pt (ComputableInPolyTime.snd enc encQIPEntryQuery)
  have hdiv2 : ComputableInPolyTime (fun m : ℕ => m / 2) encNat encNat := by polytime
  have hr := (pt hdiv2).comp (O.computableInPolySpace_messages.comp ha)
  have hdV := O.computableInPolySpace_dimV.comp ha
  have hrw_pt : ComputableInPolyTime (fun p : QIPEntryQuery × ℕ => p.1.rowM / 2 % p.2)
      (encProd encQIPEntryQuery encNat) encNat := by polytime
  have hacc := O.computableInPolySpace_acc.comp (ha.prod ((pt hrw_pt).comp (hq.prod hdV)))
  have hmkQ : ComputableInPolyTime (fun p : ℕ × ℕ × QIPEntryQuery => PCQueryIn.mk p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encNat encQIPEntryQuery)) encPCQueryIn := by polytime
  have hbaseQ := (pt (pcBaseQuery_pt.comp hmkQ)).comp (hr.prod (hdV.prod hq))
  have hbase := O.computableInPolySpace_step.comp (ha.prod hbaseQ)
  have hmkC : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × Bool × QIPEntryQuery × QIPSqrt2Entry =>
        PCCombineIn.mk p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encProd encNat encNat)
        (encProd encBool (encProd encQIPEntryQuery encQIPSqrt2Entry))) encPCCombineIn := by
    polytime
  exact (pt (pcCombineEntry_pt.comp hmkC)).comp ((hr.prod hdV).prod (hacc.prod (hq.prod hbase)))

/-- Lift a `QIPMultiRoundOracle` through `toPerfectCompleteness` at threshold `a = 1 / 2` (whose
final-step rotation has exact Hadamard entries `±1 / √2`). Exposed so `messages`, `dimV`, and `dimM`
reduce definitionally for external `module` callers. -/
@[expose] def QIPMultiRoundOracle.toPerfectCompletenessHalf {α : Type} {enc : α ↪ List Bool}
    (O : QIPMultiRoundOracle enc) : QIPMultiRoundOracle enc where
  messages a := O.messages a + 2
  dimV a := 4 * O.dimV a
  dimM a := 2 * (O.dimV a * O.dimM a)
  v0 a := 4 * O.v0 a
  m0 a := 2 * (O.v0 a + O.dimV a * O.m0 a)
  v0_lt a := by
    have hv := O.v0_lt a
    omega
  m0_lt a := by
    have hlt := Nat.mul_add_lt_mul_of_lt_of_lt (O.m0_lt a) (O.v0_lt a)
    rw [mul_comm (O.dimM a) (O.dimV a)] at hlt
    omega
  acc _ k := decide (k % 4 = 0)
  step a q := O.perfectCompletenessHalfStep a q
  computableInPolySpace_messages := by
    exact (ComputableInPolySpace.of_polyTime (by polytime :
      ComputableInPolyTime (fun m : ℕ => m + 2) encNat encNat)).comp
      O.computableInPolySpace_messages
  computableInPolySpace_dimV := by
    exact (ComputableInPolySpace.of_polyTime (by polytime :
      ComputableInPolyTime (fun d : ℕ => 4 * d) encNat encNat)).comp O.computableInPolySpace_dimV
  computableInPolySpace_dimM := by
    exact (ComputableInPolySpace.of_polyTime (by polytime :
      ComputableInPolyTime (fun p : ℕ × ℕ => 2 * (p.1 * p.2)) (encProd encNat encNat) encNat)).comp
      (O.computableInPolySpace_dimV.prod O.computableInPolySpace_dimM)
  computableInPolySpace_v0 := by
    exact (ComputableInPolySpace.of_polyTime (by polytime :
      ComputableInPolyTime (fun v : ℕ => 4 * v) encNat encNat)).comp O.computableInPolySpace_v0
  computableInPolySpace_m0 := by
    exact (ComputableInPolySpace.of_polyTime (by polytime :
      ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => 2 * (p.1 + p.2.1 * p.2.2))
        (encProd encNat (encProd encNat encNat)) encNat)).comp
      (O.computableInPolySpace_v0.prod
        (O.computableInPolySpace_dimV.prod O.computableInPolySpace_m0))
  computableInPolySpace_acc := by
    exact .of_polyTime (by polytime)
  computableInPolySpace_step := by
    exact perfectCompletenessHalfStep_ps O

end PCOraPolySpace

private theorem toComplex_rotHalf (A A' : Bool) :
    (QIPSqrt2Entry.mk (if A && A' then -1 else 1) 1).toComplex =
      if A && A' then -(Real.sqrt (1 - 1 / 2) : ℂ)
      else if A || A' then (Real.sqrt (1 / 2) : ℂ)
      else (Real.sqrt (1 - 1 / 2) : ℂ) := by
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hsqrt : ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) = 1 / ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [one_div, Real.sqrt_inv, Complex.ofReal_inv, one_div]
  rw [hsub, hsqrt]
  cases A <;> cases A' <;>
    simp [QIPSqrt2Entry.toComplex, neg_div]

/-- **Exactness of `toPerfectCompletenessHalf`**: if `O` represents `V` at `a`, then
`O.toPerfectCompletenessHalf` represents `toPerfectCompletenessHalfFin V` at `a`. -/
theorem QIPMultiRoundOracle.toPerfectCompletenessHalf_represents {α : Type} {enc : α ↪ List Bool}
    (O : QIPMultiRoundOracle enc) {a : α}
    {V : QIPVerifier (O.messages a) (Fin (O.dimV a)) (Fin (O.dimM a))}
    (hrep : O.Represents a V) :
    O.toPerfectCompletenessHalf.Represents a (toPerfectCompletenessHalfFin V) where
  v0_eq := by
    simp [QIPMultiRoundOracle.toPerfectCompletenessHalf, toPerfectCompletenessHalfFin,
      QIPVerifier.reindex, hrep.v0_eq]
  m0_eq := by
    simp [QIPMultiRoundOracle.toPerfectCompletenessHalf, toPerfectCompletenessHalfFin,
      QIPVerifier.reindex, hrep.v0_eq, hrep.m0_eq]
  acc_eq k := by
    dsimp only [QIPMultiRoundOracle.toPerfectCompletenessHalf] at k ⊢
    have hmem : k ∈ (toPerfectCompletenessHalfFin V).acc ↔ k.val % 4 = 0 := by
      change k ∈ (toPerfectCompleteness V (1 / 2) _ _).acc.map
        (perfectCompletenessVEquiv (O.dimV a)).toEmbedding ↔ _
      rw [mem_map_equiv, perfectCompletenessVEquiv_symm_apply, mem_toPerfectCompleteness_acc,
        decide_eq_false_iff_not, decide_eq_false_iff_not]
      omega
    exact decide_eq_decide.mpr hmem.symm
  step_eq t r c := by
    dsimp only [QIPMultiRoundOracle.toPerfectCompletenessHalf] at t r c ⊢
    rcases r with ⟨rV, rM⟩
    rcases c with ⟨cV, cM⟩
    have hdV : 0 < O.dimV a := Nat.zero_lt_of_lt (O.v0_lt a)
    let rvF : Fin (O.dimV a) := ⟨rV.val / 4, Nat.div_lt_of_lt_mul rV.isLt⟩
    let rwF : Fin (O.dimV a) := ⟨rM.val / 2 % O.dimV a, Nat.mod_lt _ hdV⟩
    let rmF : Fin (O.dimM a) :=
      ⟨rM.val / 2 / O.dimV a, Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul rM.isLt)⟩
    let cvF : Fin (O.dimV a) := ⟨cV.val / 4, Nat.div_lt_of_lt_mul cV.isLt⟩
    let cmF : Fin (O.dimM a) :=
      ⟨cM.val / 2 / O.dimV a, Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul cM.isLt)⟩
    simp only [QIPMultiRoundOracle.perfectCompletenessHalfStep, pcCombineEntry, pcBaseQuery,
      toPerfectCompletenessHalfFin, QIPVerifier.reindex, reindexUnitary_coe, submatrix_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
      perfectCompletenessVEquiv_symm_apply, perfectCompletenessMEquiv_symm_apply]
    by_cases ht : t.val ≤ O.messages a / 2
    · rw [ite_eq_left ht, toPerfectCompleteness_step_le_apply _ _ _ _ t ht, hrep.acc_eq rwF]
      have hstep := hrep.step_eq ⟨t.val, Nat.lt_succ_of_le ht⟩
        (if t.val = O.messages a / 2 then rwF else rvF, rmF) (cvF, cmF)
      have hrv : (if t.val = O.messages a / 2 then rwF else rvF).val =
          if t.val = O.messages a / 2 then rM.val / 2 % O.dimV a else rV.val / 4 := by
        split_ifs <;> rfl
      rw [hrv] at hstep
      dsimp only
      rw [apply_ite QIPSqrt2Entry.toComplex]
      refine if_congr ?_ hstep (by simp [QIPSqrt2Entry.toComplex])
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, Fin.ext_iff]
      split_ifs <;> rfl
    · rw [ite_eq_right ht, toPerfectCompleteness_step_last_apply _ _ _ _ t (not_le.mp ht),
        apply_ite QIPSqrt2Entry.toComplex]
      refine if_congr ?_ (toComplex_rotHalf _ _) (by simp [QIPSqrt2Entry.toComplex])
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, Fin.ext_iff]

/-! ### Shared padded `Fin`-indexed multi-round verifier and oracle helpers -/

private def paddedTurnOf (ts : List (List PhaseGateCode)) (fin : List PhaseGateCode) (t : ℕ) :
    List PhaseGateCode :=
  (ts ++ [fin]).getD t []

private theorem wellFormed_paddedTurnOf {m : ℕ} {ts : List (List PhaseGateCode)}
    {fin : List PhaseGateCode} (hwf : ∀ gs ∈ ts ++ [fin], ∀ g ∈ gs, g.WellFormed m) (t : ℕ) :
    ∀ g ∈ paddedTurnOf ts fin t, g.WellFormed m := by
  unfold paddedTurnOf
  rw [List.getD_eq_getElem?_getD]
  by_cases ht : t < (ts ++ [fin]).length
  · rw [List.getElem?_eq_getElem ht, Option.getD_some]
    exact hwf _ (List.getElem_mem ht)
  · rw [List.getElem?_eq_none (not_lt.mp ht), Option.getD_none]
    simp

private noncomputable def paddedVerifierOf (v w : ℕ) (v0 : Fin v → Bool)
    (ts : List (List PhaseGateCode)) (fin : List PhaseGateCode) :
    QIPVerifier (2 * max ts.length 1) (Fin v → Bool) (Fin w → Bool) where
  v0 := v0
  m0 := fun _ => false
  acc := accepting v
  step t := turnUnitary v w (paddedTurnOf ts fin t.val)

private noncomputable def paddedVerifierFinOf (v w : ℕ) (v0 : Fin v → Bool)
    (ts : List (List PhaseGateCode)) (fin : List PhaseGateCode) :
    QIPVerifier (2 * max ts.length 1) (Fin (2 ^ v)) (Fin (2 ^ w)) :=
  (paddedVerifierOf v w v0 ts fin).reindex (BitString.equivFin v) (BitString.equivFin w)

private theorem qipUnitaryValue_paddedVerifierFinOf (v w : ℕ) (v0 : Fin v → Bool)
    (ts : List (List PhaseGateCode)) (fin : List PhaseGateCode)
    (W : QIPVerifier (2 * ts.length) (Fin v → Bool) (Fin w → Bool))
    (hv0 : W.v0 = v0) (hm0 : W.m0 = fun _ => false) (hacc : W.acc = accepting v)
    (hstep_lt : ∀ (i : Fin (2 * ts.length / 2 + 1)) (hi : i.val < ts.length),
      W.step i = turnUnitary v w (ts[i.val]'hi))
    (hstep_last :
      W.step ⟨ts.length, by rw [Nat.mul_div_right _ two_pos]; exact lt_add_one _⟩ =
        turnUnitary v w fin) :
    qipUnitaryValue (paddedVerifierFinOf v w v0 ts fin) = qipUnitaryValue W := by
  rw [paddedVerifierFinOf, qipUnitaryValue_reindex]
  by_cases h0 : ts.length = 0
  · have hnil : ts = [] := List.eq_nil_of_length_eq_zero h0
    let V0 : QIPVerifier 0 (Fin v → Bool) (Fin w → Bool) :=
      ⟨v0, fun _ => false, accepting v, fun _ => turnUnitary v w fin⟩
    have h1 : qipUnitaryValue (paddedVerifierOf v w v0 ts fin) =
        qipUnitaryValue (padZeroToTwo V0) := by
      refine qipUnitaryValue_eq_of_fields (by simp [h0]) _ _
        (padZeroToTwo_v0 V0).symm (padZeroToTwo_m0 V0).symm
        (padZeroToTwo_acc V0).symm fun i _ h₂ => ?_
      match i, h₂ with
      | 0, _ => simp [paddedVerifierOf, paddedTurnOf, hnil, V0]
      | 1, _ =>
        change turnUnitary v w (paddedTurnOf ts fin 1) = (padZeroToTwo V0).step 1
        rw [padZeroToTwo_step_one]
        simp [paddedTurnOf, hnil, turnUnitary_nil]
    rw [h1, qipUnitaryValue_padZeroToTwo]
    refine qipUnitaryValue_eq_of_fields (by simp [h0]) V0 W hv0.symm hm0.symm hacc.symm
      fun i h₁ _ => ?_
    have hi : i = 0 := by omega
    subst hi
    simp only [h0] at hstep_last
    exact hstep_last.symm
  · have hpr : 2 * max ts.length 1 = 2 * ts.length := by omega
    refine qipUnitaryValue_eq_of_fields hpr _ _ hv0.symm hm0.symm hacc.symm fun i _ h₂ => ?_
    dsimp only [paddedVerifierOf, paddedTurnOf]
    rw [List.getD_eq_getElem?_getD]
    by_cases hlt : i < ts.length
    · rw [hstep_lt ⟨i, h₂⟩ hlt,
        List.getElem?_eq_getElem (by
          rw [List.length_append]
          omega), Option.getD_some, List.getElem_append_left hlt]
    · have heq : i = ts.length := by
        rw [Nat.mul_div_right _ two_pos] at h₂
        omega
      subst heq
      rw [hstep_last, List.getElem?_eq_getElem (by simp),
        Option.getD_some, List.getElem_append_right le_rfl]
      simp

private def paddedStepEntryOf (v w : ℕ) (ts : List (List PhaseGateCode))
    (fin : List PhaseGateCode) (q : QIPEntryQuery) : QIPSqrt2Entry :=
  let gs := paddedTurnOf ts fin q.stepIdx
  let row := BitString.lowBits v q.rowV ++ BitString.lowBits w q.rowM
  let col := BitString.lowBits v q.colV ++ BitString.lowBits w q.colM
  ⟨PhaseGateCode.entryNum (v + w) gs row col, PhaseGateCode.entrySqrt2Exp (v + w) gs⟩

private theorem computableInPolyTime_maxLenOne {γ : Type} {encIn : γ ↪ List Bool}
    {ts : γ → List (List PhaseGateCode)}
    (hts : ComputableInPolyTime ts encIn (encList (encList encPhaseGateCode))) :
    ComputableInPolyTime (fun x => max (ts x).length 1) encIn encUnary := by
  have hlen := ComputableInPolyTime.length_list' hts
  refine (ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' hlen (.const 0)) (.const 1) hlen).of_enc_eq fun x => ?_
  apply congrArg encUnary
  split_ifs <;> omega

private theorem computableInPolySpace_twoMul_maxLenOne {γ : Type} {encIn : γ ↪ List Bool}
    {ts : γ → List (List PhaseGateCode)}
    (hts : ComputableInPolyTime ts encIn (encList (encList encPhaseGateCode))) :
    ComputableInPolySpace (fun x => 2 * max (ts x).length 1) encIn encNat := by
  have hr := ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_maxLenOne hts)
  exact .of_polyTime (by polytime)

private theorem computableInPolyTime_paddedTurnOf {γ : Type} {encIn : γ ↪ List Bool}
    {ts : γ → List (List PhaseGateCode)} {fin : γ → List PhaseGateCode} {t : γ → ℕ}
    (hts : ComputableInPolyTime ts encIn (encList (encList encPhaseGateCode)))
    (hfin : ComputableInPolyTime fin encIn (encList encPhaseGateCode))
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => paddedTurnOf (ts x) (fin x) (t x))
      encIn (encList encPhaseGateCode) := by
  have hall : ComputableInPolyTime (fun x => ts x ++ [fin x])
      encIn (encList (encList encPhaseGateCode)) := by
    polytime
  have hlenU := ComputableInPolyTime.length_list' hall
  have hlenB := ComputableInPolyTime.unary_to_binary.comp hlenU
  have hidxB : ComputableInPolyTime
      (fun x => if t x < (ts x ++ [fin x]).length then t x else (ts x ++ [fin x]).length)
      encIn encNat := by
    polytime
  have hidxU := ComputableInPolyTime.binary_to_unary_bounded hidxB hlenU fun x => by
    split_ifs <;> omega
  refine (ComputableInPolyTime.listGetDWithInput hall hidxU []).of_enc_eq fun x => ?_
  apply congrArg (encList encPhaseGateCode)
  dsimp only [paddedTurnOf]
  split_ifs with hlt
  · rfl
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hlt)]

private theorem lowBitsPair_pt :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        BitString.lowBits p.1.1 p.2.1 ++ BitString.lowBits p.1.2 p.2.2)
      (encProd (encProd encUnary encUnary) (encProd encNat encNat)) encBits := by
  polytime

section PaddedStepPolySpace

attribute [local irreducible] encGaussianInt encNat encIntBin

private theorem computableInPolySpace_paddedStepEntryOf {α : Type} (enc : α ↪ List Bool)
    {v w : α → ℕ} {ts : α → List (List PhaseGateCode)} {fin : α → List PhaseGateCode}
    (hv₀ : ComputableInPolyTime v enc encUnary)
    (hw₀ : ComputableInPolyTime w enc encUnary)
    (hts₀ : ComputableInPolyTime ts enc (encList (encList encPhaseGateCode)))
    (hfin₀ : ComputableInPolyTime fin enc (encList encPhaseGateCode)) :
    ComputableInPolySpace
      (fun aq : α × QIPEntryQuery =>
        paddedStepEntryOf (v aq.1) (w aq.1) (ts aq.1) (fin aq.1) aq.2)
      (encProd enc encQIPEntryQuery) encQIPSqrt2Entry := by
  have ha := ComputableInPolyTime.fst enc encQIPEntryQuery
  have hq := ComputableInPolyTime.snd enc encQIPEntryQuery
  have hv := hv₀.comp ha
  have hw := hw₀.comp ha
  have hvw := ComputableInPolySpace.of_polyTime (ComputableInPolyTime.unary_add' hv hw)
  have hgs := ComputableInPolySpace.of_polyTime
    (computableInPolyTime_paddedTurnOf (hts₀.comp ha) (hfin₀.comp ha)
      (encQIPEntryQuery_stepIdx_polyTime hq))
  have hrow := lowBitsPair_pt.comp
    ((hv.prod hw).prod ((encQIPEntryQuery_rowV_polyTime hq).prod
      (encQIPEntryQuery_rowM_polyTime hq)))
  have hcol := lowBitsPair_pt.comp
    ((hv.prod hw).prod ((encQIPEntryQuery_colV_polyTime hq).prod
      (encQIPEntryQuery_colM_polyTime hq)))
  have hnum := PhaseGateCode.computableInPolySpace_entryNum hvw hgs
    (.of_polyTime hrow) (.of_polyTime hcol)
  have hexp := (ComputableInPolySpace.of_polyTime ComputableInPolyTime.unary_to_binary).comp
    (PhaseGateCode.computableInPolySpace_entrySqrt2Exp hvw hgs)
  have hmk : ComputableInPolyTime (fun p : GaussianInt × ℕ => QIPSqrt2Entry.mk p.1 p.2)
      (encProd encGaussianInt encNat) encQIPSqrt2Entry := by polytime
  exact ((ComputableInPolySpace.of_polyTime hmk).comp (hnum.prod hexp)).congr fun _ => rfl

end PaddedStepPolySpace

private theorem paddedVerifierFinOf_acc_eq {v w : ℕ} (hv0 : 0 < v) (v0 : Fin v → Bool)
    (ts : List (List PhaseGateCode)) (fin : List PhaseGateCode) (k : Fin (2 ^ v)) :
    k.val.testBit 0 = decide (k ∈ (paddedVerifierFinOf v w v0 ts fin).acc) := by
  have hmem : k ∈ (paddedVerifierFinOf v w v0 ts fin).acc ↔ k.val.testBit 0 = true := by
    change k ∈ (accepting v).map (BitString.equivFin v).toEmbedding ↔ _
    rw [mem_map_equiv, mem_accepting hv0, BitString.equivFin_symm_apply]
  rw [show k.val.testBit 0 = decide (k.val.testBit 0 = true) by cases k.val.testBit 0 <;> rfl]
  exact decide_eq_decide.mpr hmem.symm

private theorem paddedStepEntryOf_toComplex {v w : ℕ} (v0 : Fin v → Bool)
    {ts : List (List PhaseGateCode)} {fin : List PhaseGateCode}
    (hwf : ∀ gs ∈ ts ++ [fin], ∀ g ∈ gs, g.WellFormed (v + w))
    (t : Fin (2 * max ts.length 1 / 2 + 1)) (r c : Fin (2 ^ v) × Fin (2 ^ w)) :
    (paddedStepEntryOf v w ts fin ⟨t.val, r.1.val, r.2.val, c.1.val, c.2.val⟩).toComplex =
      ((paddedVerifierFinOf v w v0 ts fin).step t : Matrix _ _ ℂ) r c := by
  rcases r with ⟨rV, rM⟩
  rcases c with ⟨cV, cM⟩
  dsimp only [paddedStepEntryOf, QIPSqrt2Entry.toComplex]
  rw [BitString.lowBits_eq_ofFn_equivFin_symm, BitString.lowBits_eq_ofFn_equivFin_symm,
    BitString.lowBits_eq_ofFn_equivFin_symm, BitString.lowBits_eq_ofFn_equivFin_symm,
    ← List.ofFn_fin_append, ← List.ofFn_fin_append]
  exact (PhaseGateCode.matrix_apply_eq_entryNum (wellFormed_paddedTurnOf hwf t.val) _ _).symm

/-! ### Padded `Fin`-indexed multi-round verifier and oracle for `UniformInteractiveVerifier` -/

namespace UniformInteractiveVerifier

/-- Exchange-round count of `V` at input length `n`, padded from `0` to `1` so that
`2 * V.paddedRounds n ≥ 2` always holds. -/
@[expose] def paddedRounds (V : UniformInteractiveVerifier) (n : ℕ) : ℕ :=
  max (V.exchangeTurns n).length 1

/-- Compile `V` on input `x` into a `Fin`-indexed verifier with `2 * V.paddedRounds x.length ≥ 2`
messages (padding `0`-message instances by an identity final turn, matching `padZeroToTwo`), using
least-significant-bit-first `BitString.equivFin` indexing. -/
noncomputable def toPaddedVerifierFin (V : UniformInteractiveVerifier) (x : List Bool) :
    QIPVerifier (2 * V.paddedRounds x.length)
      (Fin (2 ^ V.privateWidth x.length)) (Fin (2 ^ V.messageWidth x.length)) :=
  paddedVerifierFinOf (V.privateWidth x.length) (V.messageWidth x.length)
    (inputState (V.privateWidth x.length) x) (V.exchangeTurns x.length) (V.finalTurn x.length)

/-- Matrix entries of `V.toPaddedVerifierFin x` in terms of the step circuit
`(V.exchangeTurns x.length ++ [V.finalTurn x.length]).getD t.val []`. -/
theorem toPaddedVerifierFin_step_apply (V : UniformInteractiveVerifier) (x : List Bool)
    (t : Fin (2 * V.paddedRounds x.length / 2 + 1))
    (r c : Fin (2 ^ V.privateWidth x.length) × Fin (2 ^ V.messageWidth x.length)) :
    ((V.toPaddedVerifierFin x).step t : Matrix _ _ ℂ) r c =
      ((Circuit.ofPhaseCodes (V.privateWidth x.length + V.messageWidth x.length)
        ((V.exchangeTurns x.length ++ [V.finalTurn x.length]).getD t.val [])).matrix :
          Matrix _ _ ℂ)
        (Fin.append ((BitString.equivFin _).symm r.1) ((BitString.equivFin _).symm r.2))
        (Fin.append ((BitString.equivFin _).symm c.1) ((BitString.equivFin _).symm c.2)) := by
  rfl

/-- `toPaddedVerifierFin` preserves `qipUnitaryValue (V.toQIPVerifier x)` for every input `x`,
including `0`-message instances. -/
theorem qipUnitaryValue_toPaddedVerifierFin (V : UniformInteractiveVerifier) (x : List Bool) :
    qipUnitaryValue (V.toPaddedVerifierFin x) = qipUnitaryValue (V.toQIPVerifier x) := by
  exact qipUnitaryValue_paddedVerifierFinOf _ _ _ _ _ (V.toQIPVerifier x)
    (V.toQIPVerifier_v0 x) (V.toQIPVerifier_m0 x) (V.toQIPVerifier_acc x)
    (V.toQIPVerifier_step_lt x) (V.toQIPVerifier_step_last x)

/-- Exact `GaussianInt / (√2) ^ h` entry of step `q.stepIdx` of `V.toPaddedVerifierFin` at input
length `n` (characterized on in-bounds queries by `toMultiRoundOracle_represents`). -/
def paddedStepEntry (V : UniformInteractiveVerifier) (n : ℕ) (q : QIPEntryQuery) :
    QIPSqrt2Entry :=
  paddedStepEntryOf (V.privateWidth n) (V.messageWidth n) (V.exchangeTurns n) (V.finalTurn n) q

/-- `V.paddedRounds (enc a).length` is polynomially bounded in `(enc a).length`. -/
theorem polyBounded_paddedRounds (V : UniformInteractiveVerifier) {α : Type}
    (enc : α ↪ List Bool) :
    PolyBounded (fun a => (enc a).length) fun a => V.paddedRounds (enc a).length := by
  simpa [encUnary_apply, paddedRounds] using
    ((computableInPolyTime_maxLenOne V.computableInPolyTime_exchangeTurns).comp
      (.encoding_length enc)).polyBounded_length

/-- **Exact polynomial-space multi-round entry oracle for a uniform interactive verifier**,
representing `V.toPaddedVerifierFin (enc a)` on every instance `a`
(`toMultiRoundOracle_represents`). Exposed so `messages`, `dimV`, and `dimM` reduce definitionally
for external `module` callers. -/
@[expose] def toMultiRoundOracle (V : UniformInteractiveVerifier) {α : Type}
    (enc : α ↪ List Bool) : QIPMultiRoundOracle enc where
  messages a := 2 * V.paddedRounds (enc a).length
  dimV a := 2 ^ V.privateWidth (enc a).length
  dimM a := 2 ^ V.messageWidth (enc a).length
  v0 a := BitString.lsbValue (enc a)
  m0 _ := 0
  v0_lt a := (BitString.lsbValue_lt (enc a)).trans_le
    (Nat.pow_le_pow_right (by omega) (V.le_privateWidth (enc a).length))
  m0_lt _ := Nat.two_pow_pos _
  acc _ k := k.testBit 0
  step a q := V.paddedStepEntry (enc a).length q
  computableInPolySpace_messages := by
    have h := computableInPolySpace_twoMul_maxLenOne
      (V.computableInPolyTime_exchangeTurns.comp (.encoding_length enc))
    exact h.congr fun _ => rfl
  computableInPolySpace_dimV := by
    exact .of_polyTime (ComputableInPolyTime.binary_two_pow.comp
      (V.computableInPolyTime_privateWidth.comp (.encoding_length enc)))
  computableInPolySpace_dimM := by
    exact .of_polyTime (ComputableInPolyTime.binary_two_pow.comp
      (V.computableInPolyTime_messageWidth.comp (.encoding_length enc)))
  computableInPolySpace_v0 := by
    exact .of_polyTime (ComputableInPolyTime.bitsLsbValue (.of_eq fun _ => rfl))
  computableInPolySpace_m0 := by
    exact .of_polyTime (.const 0)
  computableInPolySpace_acc := by
    exact .of_polyTime (ComputableInPolyTime.binary_testBit_binary (.snd _ _) (.const 0))
  computableInPolySpace_step := by
    have hn := ComputableInPolyTime.encoding_length enc
    have h := computableInPolySpace_paddedStepEntryOf enc
      (V.computableInPolyTime_privateWidth.comp hn)
      (V.computableInPolyTime_messageWidth.comp hn)
      (V.computableInPolyTime_exchangeTurns.comp hn)
      (V.computableInPolyTime_finalTurn.comp hn)
    exact h.congr fun _ => rfl

/-- **Exactness of `toMultiRoundOracle`**: `V.toMultiRoundOracle enc` represents
`V.toPaddedVerifierFin (enc a)` on every instance `a`. -/
theorem toMultiRoundOracle_represents (V : UniformInteractiveVerifier) {α : Type}
    (enc : α ↪ List Bool) (a : α) :
    (V.toMultiRoundOracle enc).Represents a (V.toPaddedVerifierFin (enc a)) where
  v0_eq := by
    change BitString.lsbValue (enc a) =
      (BitString.equivFin (V.privateWidth (enc a).length)
        (inputState (V.privateWidth (enc a).length) (enc a)) : ℕ)
    rw [← BitString.lsbValue_ofFn, ofFn_inputState (V.le_privateWidth _),
      BitString.lsbValue_append, BitString.lsbValue_replicate_false, mul_zero, add_zero]
  m0_eq := by
    simp [toMultiRoundOracle, toPaddedVerifierFin, paddedVerifierFinOf, paddedVerifierOf,
      QIPVerifier.reindex]
  acc_eq k := by
    exact paddedVerifierFinOf_acc_eq (V.privateWidth_pos _) _ _ _ k
  step_eq t r c := by
    exact paddedStepEntryOf_toComplex _ (V.wellFormed _) t r c

end UniformInteractiveVerifier

/-! ### Padded `Fin`-indexed verifier and oracle for `InputUniformInteractiveVerifier` -/

namespace InputUniformInteractiveVerifier

/-- Exchange-round count of `V` on input `x`, padded from `0` to `1` so that
`2 * V.paddedRounds x ≥ 2` always holds. -/
@[expose] def paddedRounds (V : InputUniformInteractiveVerifier) (x : List Bool) : ℕ :=
  max (V.exchangeTurns x).length 1

/-- Compile a full-input-generated verifier `V` on input `x` into a `Fin`-indexed verifier with
`2 * V.paddedRounds x ≥ 2` messages (padding `0`-message instances by an identity final turn,
matching `padZeroToTwo`), starting in the all-zero basis state and indexed via
`BitString.equivFin`. -/
noncomputable def toPaddedVerifierFin (V : InputUniformInteractiveVerifier) (x : List Bool) :
    QIPVerifier (2 * V.paddedRounds x)
      (Fin (2 ^ V.privateWidth x)) (Fin (2 ^ V.messageWidth x)) :=
  paddedVerifierFinOf (V.privateWidth x) (V.messageWidth x)
    (fun _ => false) (V.exchangeTurns x) (V.finalTurn x)

/-- Matrix entries of `V.toPaddedVerifierFin x` in terms of the step circuit
`(V.exchangeTurns x ++ [V.finalTurn x]).getD t.val []`. -/
theorem toPaddedVerifierFin_step_apply (V : InputUniformInteractiveVerifier) (x : List Bool)
    (t : Fin (2 * V.paddedRounds x / 2 + 1))
    (r c : Fin (2 ^ V.privateWidth x) × Fin (2 ^ V.messageWidth x)) :
    ((V.toPaddedVerifierFin x).step t : Matrix _ _ ℂ) r c =
      ((Circuit.ofPhaseCodes (V.privateWidth x + V.messageWidth x)
        ((V.exchangeTurns x ++ [V.finalTurn x]).getD t.val [])).matrix : Matrix _ _ ℂ)
        (Fin.append ((BitString.equivFin _).symm r.1) ((BitString.equivFin _).symm r.2))
        (Fin.append ((BitString.equivFin _).symm c.1) ((BitString.equivFin _).symm c.2)) := by
  rfl

/-- `toPaddedVerifierFin` preserves `qipUnitaryValue (V.toQIPVerifier x)` for every input `x`,
including `0`-message instances. -/
theorem qipUnitaryValue_toPaddedVerifierFin (V : InputUniformInteractiveVerifier) (x : List Bool) :
    qipUnitaryValue (V.toPaddedVerifierFin x) = qipUnitaryValue (V.toQIPVerifier x) := by
  exact qipUnitaryValue_paddedVerifierFinOf _ _ _ _ _ (V.toQIPVerifier x)
    (V.toQIPVerifier_v0 x) (V.toQIPVerifier_m0 x) (V.toQIPVerifier_acc x)
    (V.toQIPVerifier_step_lt x) (V.toQIPVerifier_step_last x)

/-- Exact `GaussianInt / (√2) ^ h` entry of step `q.stepIdx` of `V.toPaddedVerifierFin x`
(characterized on in-bounds queries by `toMultiRoundOracle_represents`). -/
def paddedStepEntry (V : InputUniformInteractiveVerifier) (x : List Bool) (q : QIPEntryQuery) :
    QIPSqrt2Entry :=
  paddedStepEntryOf (V.privateWidth x) (V.messageWidth x) (V.exchangeTurns x) (V.finalTurn x) q

/-- `V.paddedRounds (enc a)` is polynomially bounded in `(enc a).length`. -/
theorem polyBounded_paddedRounds (V : InputUniformInteractiveVerifier) {α : Type}
    (enc : α ↪ List Bool) :
    PolyBounded (fun a => (enc a).length) fun a => V.paddedRounds (enc a) := by
  have henc : ComputableInPolyTime enc enc encBits := .of_eq fun _ => rfl
  simpa [encUnary_apply, paddedRounds] using
    ((computableInPolyTime_maxLenOne V.computableInPolyTime_exchangeTurns).comp
      henc).polyBounded_length

/-- **Exact polynomial-space multi-round entry oracle for a full-input-generated interactive
verifier**, representing `V.toPaddedVerifierFin (enc a)` on every instance `a`
(`toMultiRoundOracle_represents`). Exposed so `messages`, `dimV`, and `dimM` reduce definitionally
for external `module` callers. -/
@[expose] def toMultiRoundOracle (V : InputUniformInteractiveVerifier) {α : Type}
    (enc : α ↪ List Bool) : QIPMultiRoundOracle enc where
  messages a := 2 * V.paddedRounds (enc a)
  dimV a := 2 ^ V.privateWidth (enc a)
  dimM a := 2 ^ V.messageWidth (enc a)
  v0 _ := 0
  m0 _ := 0
  v0_lt _ := Nat.two_pow_pos _
  m0_lt _ := Nat.two_pow_pos _
  acc _ k := k.testBit 0
  step a q := V.paddedStepEntry (enc a) q
  computableInPolySpace_messages := by
    have henc : ComputableInPolyTime enc enc encBits := .of_eq fun _ => rfl
    have h := computableInPolySpace_twoMul_maxLenOne
      (V.computableInPolyTime_exchangeTurns.comp henc)
    exact h.congr fun _ => rfl
  computableInPolySpace_dimV := by
    exact .of_polyTime (ComputableInPolyTime.binary_two_pow.comp
      (V.computableInPolyTime_privateWidth.comp (.of_eq fun _ => rfl)))
  computableInPolySpace_dimM := by
    exact .of_polyTime (ComputableInPolyTime.binary_two_pow.comp
      (V.computableInPolyTime_messageWidth.comp (.of_eq fun _ => rfl)))
  computableInPolySpace_v0 := by
    exact .of_polyTime (.const 0)
  computableInPolySpace_m0 := by
    exact .of_polyTime (.const 0)
  computableInPolySpace_acc := by
    exact .of_polyTime (ComputableInPolyTime.binary_testBit_binary (.snd _ _) (.const 0))
  computableInPolySpace_step := by
    have henc : ComputableInPolyTime enc enc encBits := .of_eq fun _ => rfl
    have h := computableInPolySpace_paddedStepEntryOf enc
      (V.computableInPolyTime_privateWidth.comp henc)
      (V.computableInPolyTime_messageWidth.comp henc)
      (V.computableInPolyTime_exchangeTurns.comp henc)
      (V.computableInPolyTime_finalTurn.comp henc)
    exact h.congr fun _ => rfl

/-- **Exactness of `toMultiRoundOracle`**: `V.toMultiRoundOracle enc` represents
`V.toPaddedVerifierFin (enc a)` on every instance `a`. -/
theorem toMultiRoundOracle_represents (V : InputUniformInteractiveVerifier) {α : Type}
    (enc : α ↪ List Bool) (a : α) :
    (V.toMultiRoundOracle enc).Represents a (V.toPaddedVerifierFin (enc a)) where
  v0_eq := by
    simp [toMultiRoundOracle, toPaddedVerifierFin, paddedVerifierFinOf, paddedVerifierOf,
      QIPVerifier.reindex]
  m0_eq := by
    simp [toMultiRoundOracle, toPaddedVerifierFin, paddedVerifierFinOf, paddedVerifierOf,
      QIPVerifier.reindex]
  acc_eq k := by
    exact paddedVerifierFinOf_acc_eq (V.privateWidth_pos _) _ _ _ k
  step_eq t r c := by
    exact paddedStepEntryOf_toComplex _ (V.wellFormed _) t r c

end InputUniformInteractiveVerifier

end Cslib.Quantum

/-! ### `QIPInput = QIP = PSPACE` and `PromiseQIPInput = PromiseQIP = promiseClass PSPACE` -/

namespace Cslib.Complexity

open Cslib.Quantum Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-- **`PromiseQIPInput ⊆ promiseClass PSPACE`** ([JainJiUpadhyayWatrous2011]): every promise problem
with a full-input-generated polynomial-time quantum interactive proof (completeness `2 / 3`,
soundness `1 / 3`) is separated by a language in `PSPACE`. -/
theorem PromiseQIPInput_subset_promiseClass_PSPACE :
    PromiseQIPInput enc ⊆ promiseClass (PSPACE enc) := by
  intro X hX
  obtain ⟨V, hyes, hno⟩ := mem_PromiseQIPInput_iff_qipUnitaryValue.mp hX
  let O := (V.toMultiRoundOracle enc).toPerfectCompletenessHalf
  have hr_poly := V.polyBounded_paddedRounds enc
  have hm_poly : PolyBounded (fun a => (enc a).length) O.messages := by
    change PolyBounded (fun a => (enc a).length) (fun a => 2 * V.paddedRounds (enc a) + 2)
    growth_poly
  refine mem_promiseClass_PSPACE_of_qipMultiRoundOracle O
    (fun a => by
      dsimp only [O, QIPMultiRoundOracle.toPerfectCompletenessHalf]
      omega)
    hm_poly
    (fun a => toPerfectCompletenessHalfFin (V.toPaddedVerifierFin (enc a)))
    (s := fun _ => (35 / 36 : ℚ))
    (.of_polyTime (.const _))
    (fun _ => by norm_num)
    (.const _)
    (fun a _ => (V.toMultiRoundOracle enc).toPerfectCompletenessHalf_represents
      (V.toMultiRoundOracle_represents enc a))
    (fun a ha => ?_)
    (fun a ha => ?_)
  · refine (qipUnitaryValue_toPerfectCompletenessHalfFin (V.toPaddedVerifierFin (enc a))).trans ?_
    refine qipUnitaryValue_toPerfectCompleteness_eq_one _ ?_ (1 / 2)
      (by norm_num) (by norm_num) ?_
    · have h1 : 1 ≤ V.paddedRounds (enc a) := le_max_right _ _
      omega
    · rw [V.qipUnitaryValue_toPaddedVerifierFin]
      linarith [hyes a ha]
  · refine (qipUnitaryValue_toPerfectCompletenessHalfFin
      (V.toPaddedVerifierFin (enc a))).trans_le ?_
    have hle : qipUnitaryValue (V.toPaddedVerifierFin (enc a)) ≤ 1 / 3 := by
      rw [V.qipUnitaryValue_toPaddedVerifierFin]
      exact hno a ha
    exact (toPerfectCompleteness_soundness _ (1 / 2) (by norm_num) (by norm_num)
      hle (by norm_num)).2.trans (by norm_num)

/-- **`PromiseQIP ⊆ promiseClass PSPACE`** ([JainJiUpadhyayWatrous2011]): every promise problem with
a polynomial-time uniform quantum interactive proof (completeness `2 / 3`, soundness `1 / 3`) is
separated by a language in `PSPACE`. -/
theorem PromiseQIP_subset_promiseClass_PSPACE :
    PromiseQIP enc ⊆ promiseClass (PSPACE enc) :=
  PromiseQIP_subset_PromiseQIPInput.trans PromiseQIPInput_subset_promiseClass_PSPACE

/-- **`promiseClass PSPACE ⊆ PromiseQIP`**: every promise problem separated by a `PSPACE` language
admits a polynomial-time uniform quantum interactive proof, via `PSPACE_subset_QIP`. -/
theorem promiseClass_PSPACE_subset_PromiseQIP :
    promiseClass (PSPACE enc) ⊆ PromiseQIP enc := by
  rintro X ⟨A, hA, hyes, hno⟩
  obtain ⟨V, hVy, hVn⟩ := PSPACE_subset_QIP hA
  exact ⟨V, fun a ha => hVy a (hyes ha), fun a ha => hVn a (Set.disjoint_right.mp hno ha)⟩

/-- **`PromiseQIP = promiseClass PSPACE`** ([JainJiUpadhyayWatrous2011]): promise quantum
interactive proofs coincide with promise problems separated by `PSPACE` languages. -/
theorem PromiseQIP_eq_promiseClass_PSPACE :
    PromiseQIP enc = promiseClass (PSPACE enc) :=
  PromiseQIP_subset_promiseClass_PSPACE.antisymm promiseClass_PSPACE_subset_PromiseQIP

/-- **`PromiseQIPInput = promiseClass PSPACE`** ([JainJiUpadhyayWatrous2011]): full-input-generated
promise quantum interactive proofs coincide with promise problems separated by `PSPACE`
languages. -/
theorem PromiseQIPInput_eq_promiseClass_PSPACE :
    PromiseQIPInput enc = promiseClass (PSPACE enc) :=
  PromiseQIPInput_subset_promiseClass_PSPACE.antisymm
    (promiseClass_PSPACE_subset_PromiseQIP.trans PromiseQIP_subset_PromiseQIPInput)

/-- Full-input-generated and length-uniform promise quantum interactive proofs over `PhaseGateCode`
coincide. -/
theorem PromiseQIPInput_eq_PromiseQIP : PromiseQIPInput enc = PromiseQIP enc :=
  PromiseQIPInput_eq_promiseClass_PSPACE.trans PromiseQIP_eq_promiseClass_PSPACE.symm

/-- **`QIPInput ⊆ PSPACE`** ([JainJiUpadhyayWatrous2011]): every language with a
full-input-generated polynomial-time quantum interactive proof is decidable in deterministic
polynomial space. -/
theorem QIPInput_subset_PSPACE : QIPInput enc ⊆ PSPACE enc :=
  fun _ hA => ofSet_mem_promiseClass.mp (PromiseQIPInput_subset_promiseClass_PSPACE hA)

/-- **`QIP ⊆ PSPACE`** ([JainJiUpadhyayWatrous2011]): every language with a polynomial-time uniform
quantum interactive proof is decidable in deterministic polynomial space. -/
theorem QIP_subset_PSPACE : QIP enc ⊆ PSPACE enc :=
  fun _ hA => ofSet_mem_promiseClass.mp (PromiseQIP_subset_promiseClass_PSPACE hA)

/-- **`QIP = PSPACE`** ([JainJiUpadhyayWatrous2011]): quantum interactive proofs decide exactly the
languages in deterministic polynomial space, for every injective binary encoding
`enc : α ↪ List Bool`. -/
theorem QIP_eq_PSPACE : QIP enc = PSPACE enc :=
  QIP_subset_PSPACE.antisymm PSPACE_subset_QIP

/-- **`QIPInput = PSPACE`** ([JainJiUpadhyayWatrous2011]): full-input-generated quantum interactive
proofs decide exactly the languages in deterministic polynomial space, for every injective binary
encoding `enc : α ↪ List Bool`. -/
theorem QIPInput_eq_PSPACE : QIPInput enc = PSPACE enc :=
  QIPInput_subset_PSPACE.antisymm (PSPACE_subset_QIP.trans QIP_subset_QIPInput)

/-- Full-input-generated and length-uniform quantum interactive proofs over `PhaseGateCode` decide
the exact same languages. -/
theorem QIPInput_eq_QIP : QIPInput enc = QIP enc :=
  QIPInput_eq_PSPACE.trans QIP_eq_PSPACE.symm

end Cslib.Complexity
