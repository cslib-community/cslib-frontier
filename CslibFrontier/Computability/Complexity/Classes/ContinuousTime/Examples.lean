/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime
import CslibFrontier.Computability.Circuit.CastLE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.LogSpace
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Checked continuous-time flows and hypotheses for the MAX example

This module exercises the continuous-time model of
`CslibFrontier.Computability.Complexity.Classes.ContinuousTime`
([Ben-Hur, Siegelmann, and Fishman, §§4 and 7][BenHurSiegelmannFishman2002]) in two parts:

1. **A concrete input-reading analytic flow in `CLOGAC0`, `CLOG`, and `CP`.**
   The language `firstBitLang := {w : List Bool | w.headD false = true}` is decided by the
   1-dimensional linear relaxation ODE `x'(t) = u(w) - x(t)` starting at `x(0) = 1/2`, with
   `u(w) = 1` when `w ∈ firstBitLang` and `u(w) = 0` otherwise. We verify every requirement of
   `ContinuousTimeSystem`: `IsElementaryFamily`, `LogspaceUniformAC 0` uniformity of the vector
   field, parameter extraction, and initialization, ODE uniqueness and forward-invariant
   exponential attraction on `Metric.closedBall (attractor w) 1`, Hurwitz stability of the
   reference Jacobian `[-1]` (`τ_ref = 1`), readout correctness on `Metric.closedBall (attractor w)
   (1 / 4)`, and normalized halting time `≤ log 2 ≤ log (|w| + 2)`. We also verify two negative
   anti-clock-multiplier checks showing that multiplying `u - x` by `(1 + u²)` or by `k + 1`
   violates `IsElementaryFamily`.

2. **The maximum-finding (`MAX`) replicator flow and hypotheses for the full milestone.**
   For an instance `a : MaxInstance` (a binary-encoded list of `m ≥ 2` positive integers with a
   unique maximum index `a.maxIdx`), we formalize the simplex vector field
   `F_i(x; c) = x_i * (c_i - ∑_j c_j * x_j)` from [BenHurSiegelmannFishman2002]. We prove
   unconditionally:
   * `isElementaryFamily_maxVectorField`: fixed constants `{1}`, total degree `≤ 3`, monomial
     coefficient bound `1`, and `NoParamMultiplier` for every dimension `m`;
   * `isODETrajectory_maxTrajectory`: the closed-form softmax trajectory
     `x_i(t) = exp (c_i * t) / ∑_j exp (c_j * t)` starts at `(1/m, ..., 1/m)`, stays in the open
     simplex `openSimplex m`, and solves the ODE;
   * `haltingTime_maxTrajectory_le` and `le_haltingTime_maxTrajectory_unitGap`: the halting time
     into `Metric.closedBall (Pi.single a.maxIdx 1) (1 / 4)` is `≤ log (4 * m) = O(log |enc a|)`
     on all instances and `≥ log (3 * (m - 1))` on unit-gap instances `[1, ..., 1, 2]`, confirming
     genuine `Θ(log m)` scaling;
   * `isHurwitzStable_maxRefJacobian` and `characteristicTime_maxRefJacobian`: the 2D reference
     instance `[1, 2]` has Jacobian `![![-1, 0], ![-1, -2]]`, eigenvalues `{-1, -2}`, and
     characteristic time `τ_ref = 1`;
   * `maxReadout_eq_of_mem_closedBall`: readout recovers `a.maxIdx` throughout the `1 / 4`
     precision neighborhood.

   We then bundle the remaining uniformity and full-basin hypotheses into `MaxFlowHypotheses` and
   prove the conditional step `maxIndex_mem_FCLOG_of_hypotheses`, leaving the `AC⁰`/`NC¹` circuit
   compilation for arbitrary integer lists and the general-initial-condition simplex attraction
   proof to a later milestone.

## Main definitions

* `Cslib.Complexity.ContinuousTime.firstBitLang`,
  `Cslib.Complexity.ContinuousTime.firstBitSystem`: concrete input-reading `CLOGAC0` system.
* `Cslib.Complexity.ContinuousTime.MaxInstance`, `Cslib.Complexity.ContinuousTime.encMaxInstance`,
  `Cslib.Complexity.ContinuousTime.openSimplex`,
  `Cslib.Complexity.ContinuousTime.maxVectorField`,
  `Cslib.Complexity.ContinuousTime.maxTrajectory`,
  `Cslib.Complexity.ContinuousTime.maxReadout`,
  `Cslib.Complexity.ContinuousTime.MaxFlowHypotheses`: the paper's `MAX` flow and hypotheses.

## Main results

* `Cslib.Complexity.ContinuousTime.firstBitLang_mem_CLOGAC0`,
  `Cslib.Complexity.ContinuousTime.firstBitLang_mem_CLOG`,
  `Cslib.Complexity.ContinuousTime.firstBitLang_mem_CP`: unconditional non-vacuity and
  membership for the simple analytic flow.
* `Cslib.Complexity.ContinuousTime.not_isElementaryFamily_paramScaledFirstBitField`,
  `Cslib.Complexity.ContinuousTime.not_isElementaryFamily_sizeScaledFirstBitField`: negative
  checks confirming fast-clock multipliers fail `IsElementaryFamily`.
* `Cslib.Complexity.ContinuousTime.isElementaryFamily_maxVectorField`,
  `Cslib.Complexity.ContinuousTime.isODETrajectory_maxTrajectory`,
  `Cslib.Complexity.ContinuousTime.haltingTime_maxTrajectory_le`,
  `Cslib.Complexity.ContinuousTime.le_haltingTime_maxTrajectory_unitGap`,
  `Cslib.Complexity.ContinuousTime.characteristicTime_maxRefJacobian`,
  `Cslib.Complexity.ContinuousTime.maxReadout_eq_of_mem_closedBall`: verified properties of the
  `MAX` flow.
* `Cslib.Complexity.ContinuousTime.maxIndex_mem_FCLOG_of_hypotheses`: conditional step placing
  `MAX` in `FCLOG` given `MaxFlowHypotheses`.

## References

* [A. Ben-Hur, H. T. Siegelmann, S. Fishman, *A Theory of Complexity for Continuous Time Systems*,
  §§4 and 7][BenHurSiegelmannFishman2002]
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-! ### Part 1: Constant-size `LogspaceUniformAC 0` helpers for prefix-bounded queries -/

section UniformAC0Helpers

/-- Logspace computability of a fixed-length list of logspace-computable entries. -/
private theorem computableInLogSpace_listOfFn {β : Type} {enc : β ↪ List Bool} :
    ∀ {k : ℕ} (f : Fin k → ℕ → β),
      (∀ i : Fin k, ComputableInLogSpace (f i) encUnary enc) →
      ComputableInLogSpace (fun n => List.ofFn fun i : Fin k => f i n) encUnary (encList enc)
  | 0, _, _ => by
    have hconst : ComputableInLogSpace (fun _ : ℕ => ([] : List β)) encUnary (encList enc) :=
      ComputableInLogSpace.const ([] : List β)
    simpa only [List.ofFn_zero] using hconst
  | _ + 1, f, hf => by
    have hhead := hf 0
    have htail := computableInLogSpace_listOfFn (fun i => f i.succ) (fun i => hf i.succ)
    exact (ComputableInLogSpace.listCons hhead htail).congr_fun fun n => List.ofFn_succ

private theorem computableInLogSpace_unboundedOp_const (op : Unbounded.Op) :
    ComputableInLogSpace (fun _ : ℕ => op) encUnary Unbounded.encOp :=
  ComputableInLogSpace.const op

private theorem computableInLogSpace_unboundedOp_and :
    ComputableInLogSpace (fun n : ℕ => Unbounded.Op.and n) encUnary Unbounded.encOp := by
  have hlin : ComputableInLogSpace (fun n : ℕ => 2 * n + 1) encUnary encUnary := by logspace
  exact hlin.congr fun _ => rfl

/-- Shared uniformity builder for constant-gate-count unbounded-fan-in circuits given by a line
family `lines N k` whose output is the last gate `Fin.last G`. -/
private theorem isLogspaceUniform_unbounded_ofLines {G : ℕ}
    (lines : ∀ N, (k : Fin (G + 1)) → Line Unbounded.signature N k.val)
    (hrow : ∀ k : Fin (G + 1),
      ComputableInLogSpace (fun N => (lines N k).code) encUnary
        (Circuit.encGate Unbounded.encOp)) :
    Circuit.IsLogspaceUniform Unbounded.encOp
      (fun N => (⟨Program.ofLines (lines N), fun _ => .gate (Fin.last G)⟩ :
        Circuit Unbounded.signature N 1)) := by
  have hgates : ComputableInLogSpace (fun N => (Program.ofLines (lines N)).code) encUnary
      (encList (Circuit.encGate Unbounded.encOp)) := by
    refine (computableInLogSpace_listOfFn _ hrow).congr_fun fun N => ?_
    rw [Program.code_eq_ofFn_lines]
    congr 1
    funext k
    rw [Program.lines_ofLines]
    simp only [Line.code, Line.mapWires]
    congr 1
    congr 1
    funext a
    cases hw : (lines N k).wires a <;> simp [hw, Wire.castLE, Wire.toNat]
  have hout : ComputableInLogSpace (fun N => [N + G]) encUnary (encList encNat) := by
    have hadd : ComputableInLogSpace (fun N : ℕ => N + G) encUnary encUnary := by logspace
    exact ComputableInLogSpace.listSingleton.comp (ComputableInLogSpace.unaryToBinary hadd)
  refine (ComputableInLogSpace.pair (ComputableInLogSpace.id (encIn := encUnary))
    (ComputableInLogSpace.pair hgates hout)).congr fun N => ?_
  simp [Circuit.encCircuit_apply, Circuit.code, Wire.toNat]

/-- Shared trace unfolding step for `Program.ofLines`. -/
private theorem trace_ofLines_gate {N G : ℕ}
    (lines : (k : Fin G) → Line Unbounded.signature N k.val) (x : BitString N) (k : Fin G) :
    (Program.ofLines lines).trace Unbounded.interpretation x (.gate k) =
      Unbounded.interpretation (lines k).op
        fun a => (Program.ofLines lines).trace Unbounded.interpretation x
          (Wire.castLE k.isLt.le ((lines k).wires a)) := by
  rw [Program.trace_gate, Program.lines_ofLines]
  rfl

private theorem delimit_encUnary (j : ℕ) :
    delimit (encUnary j) = List.replicate (2 * j) true ++ [false] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [encUnary_apply, List.replicate_succ, delimit_cons, ← encUnary_apply, ih,
      show 2 * (j + 1) = (2 * j + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
    rfl

private theorem eq_encProd_encUnary_encBits_iff (w : List Bool) (j : ℕ) (x : List Bool) :
    w = encProd encUnary encBits (j, x) ↔
      2 * j < w.length ∧ (∀ r < 2 * j, w[r]? = some true) ∧ w[2 * j]? = some false ∧
        x = w.drop (2 * j + 1) := by
  rw [encProd_apply, encBits_apply, delimit_encUnary]
  constructor
  · rintro rfl
    refine ⟨by simp, fun r hr => ?_, ?_, ?_⟩
    · rw [List.append_assoc, List.getElem?_append_left (by simpa using hr)]
      simp [hr]
    · rw [List.append_assoc, List.getElem?_append_right (by simp)]
      simp
    · rw [List.drop_append_of_le_length (by simp)]
      simp
  · rintro ⟨hlen, hones, hzero, rfl⟩
    rw [List.append_assoc, List.singleton_append]
    refine List.ext_getElem (by simp; omega) fun r hr₁ hr₂ => ?_
    by_cases hlt : r < 2 * j
    · have h1 := hones r hlt
      rw [List.getElem?_eq_getElem hr₁, Option.some.injEq] at h1
      rw [h1, List.getElem_append_left (by simpa using hlt)]
      simp
    · by_cases heq : r = 2 * j
      · subst heq
        rw [List.getElem?_eq_getElem hr₁, Option.some.injEq] at hzero
        rw [hzero, List.getElem_append_right (by simp)]
        simp
      · have hge : 2 * j ≤ r := by omega
        have hpos : r - 2 * j = (r - (2 * j + 1)) + 1 := by omega
        have hadd : 2 * j + 1 + (r - (2 * j + 1)) = r := by omega
        simp [List.getElem_append_right, hge, hpos, hadd]

private theorem eq_encProd_encUnary_encUnary_iff (w : List Bool) (j k : ℕ) :
    w = encProd encUnary encUnary (j, k) ↔
      2 * j < w.length ∧ k = w.length - (2 * j + 1) ∧
        w[2 * j]? = some false ∧ ∀ r < w.length, r ≠ 2 * j → w[r]? = some true := by
  rw [show encProd encUnary encUnary (j, k) = encProd encUnary encBits (j, encUnary k) from rfl,
    eq_encProd_encUnary_encBits_iff]
  constructor
  · rintro ⟨hlen, hones, hzero, hdrop⟩
    have hk : k = w.length - (2 * j + 1) := by
      have := congrArg List.length hdrop
      simpa using this
    refine ⟨hlen, hk, hzero, fun r hr hne => ?_⟩
    by_cases hlt : r < 2 * j
    · exact hones r hlt
    · have hlt' : r - (2 * j + 1) < k := by omega
      have hget : w[r]? = (w.drop (2 * j + 1))[r - (2 * j + 1)]? := by
        rw [List.getElem?_drop, show 2 * j + 1 + (r - (2 * j + 1)) = r by omega]
      rw [hget, ← hdrop, encUnary_apply, List.getElem?_replicate]
      simp [hlt']
  · rintro ⟨hlen, rfl, hzero, hall⟩
    refine ⟨hlen, fun r hr => hall r (by omega) (by omega), hzero, ?_⟩
    refine List.ext_getElem (by simp) fun r hr₁ hr₂ => ?_
    simp only [encUnary_apply, List.getElem_replicate, List.getElem_drop]
    have hr' : 2 * j + 1 + r < w.length := by
      simp only [List.length_drop] at hr₂
      omega
    have hbit := hall (2 * j + 1 + r) hr' (by omega)
    rw [List.getElem?_eq_getElem hr', Option.some.injEq] at hbit
    exact hbit.symm

/-- Circuit line family for `prefixBitsLang M P` at input length `N`. -/
private def prefixBitsLine (M : ℕ) (P : Fin M → Option Bool → Bool) (N : ℕ)
    (k : Fin (3 * M + 1)) : Line Unbounded.signature N k.val :=
  if h1 : k.val < M then
    if h2 : 2 * k.val < N then
      ⟨.not, fun _ => .input ⟨2 * k.val, h2⟩⟩
    else
      ⟨.or 0, Fin.elim0⟩
  else if h2 : k.val < 2 * M then
    let j : Fin M := ⟨k.val - M, by omega⟩
    if h3 : 2 * j.val + 1 < N then
      match P j (some false), P j (some true) with
      | false, false => ⟨.or 0, Fin.elim0⟩
      | true, true => ⟨.and 0, Fin.elim0⟩
      | false, true => ⟨.and 1, fun _ => .input ⟨2 * j.val + 1, h3⟩⟩
      | true, false => ⟨.not, fun _ => .input ⟨2 * j.val + 1, h3⟩⟩
    else if P j none then
      ⟨.and 0, Fin.elim0⟩
    else
      ⟨.or 0, Fin.elim0⟩
  else if h3 : k.val < 3 * M then
    let j : Fin M := ⟨k.val - 2 * M, by omega⟩
    if h4 : 2 * j.val < N then
      ⟨.and (2 * j.val + 2), fun a =>
        if ha : a.val < 2 * j.val then .input ⟨a.val, by omega⟩
        else if a.val = 2 * j.val then .gate ⟨j.val, by omega⟩
        else .gate ⟨M + j.val, by omega⟩⟩
    else
      ⟨.or 0, Fin.elim0⟩
  else
    ⟨.or M, fun j => .gate ⟨2 * M + j.val, by
      have hj : j.val < M := j.isLt
      have hk := k.isLt
      omega⟩⟩

private def prefixBitsCircuit (M : ℕ) (P : Fin M → Option Bool → Bool) (N : ℕ) :
    Circuit Unbounded.signature N 1 :=
  ⟨Program.ofLines (prefixBitsLine M P N), fun _ => .gate (Fin.last (3 * M))⟩

private theorem prefixBitsLine_of_lt_M_lt_N {M N : ℕ} {P : Fin M → Option Bool → Bool}
    {k : Fin (3 * M + 1)} (h1 : k.val < M) (h2 : 2 * k.val < N) :
    prefixBitsLine M P N k = ⟨.not, fun _ => .input ⟨2 * k.val, h2⟩⟩ := by
  unfold prefixBitsLine
  rw [dite_eq_left h1, dite_eq_left h2]

private theorem prefixBitsLine_of_lt_M_ge_N {M N : ℕ} {P : Fin M → Option Bool → Bool}
    {k : Fin (3 * M + 1)} (h1 : k.val < M) (h2 : ¬ 2 * k.val < N) :
    prefixBitsLine M P N k = ⟨.or 0, Fin.elim0⟩ := by
  unfold prefixBitsLine
  rw [dite_eq_left h1, dite_eq_right h2]

private theorem prefixBitsLine_of_lt_two_M_lt_N {M N : ℕ} {P : Fin M → Option Bool → Bool}
    {k : Fin (3 * M + 1)} (h1 : ¬ k.val < M) (h2 : k.val < 2 * M)
    (j : Fin M) (hj : k.val - M = j.val) (h3 : 2 * j.val + 1 < N) :
    prefixBitsLine M P N k =
      match P j (some false), P j (some true) with
      | false, false => ⟨.or 0, Fin.elim0⟩
      | true, true => ⟨.and 0, Fin.elim0⟩
      | false, true => ⟨.and 1, fun _ => .input ⟨2 * j.val + 1, h3⟩⟩
      | true, false => ⟨.not, fun _ => .input ⟨2 * j.val + 1, h3⟩⟩ := by
  unfold prefixBitsLine
  rw [dite_eq_right h1, dite_eq_left h2]
  have hj_eq : (⟨k.val - M, by omega⟩ : Fin M) = j := Fin.ext hj
  dsimp only
  have h3' : 2 * (k.val - M) + 1 < N := by omega
  rw [dite_eq_left h3']
  simp only [hj]

private theorem prefixBitsLine_of_lt_two_M_ge_N {M N : ℕ} {P : Fin M → Option Bool → Bool}
    {k : Fin (3 * M + 1)} (h1 : ¬ k.val < M) (h2 : k.val < 2 * M)
    (j : Fin M) (hj : k.val - M = j.val) (h3 : ¬ 2 * j.val + 1 < N) :
    prefixBitsLine M P N k =
      if P j none then ⟨.and 0, Fin.elim0⟩ else ⟨.or 0, Fin.elim0⟩ := by
  unfold prefixBitsLine
  rw [dite_eq_right h1, dite_eq_left h2]
  have hj_eq : (⟨k.val - M, by omega⟩ : Fin M) = j := Fin.ext hj
  dsimp only
  have h3' : ¬ 2 * (k.val - M) + 1 < N := by omega
  rw [dite_eq_right h3', hj_eq]

private theorem prefixBitsLine_of_lt_three_M_lt_N {M N : ℕ} {P : Fin M → Option Bool → Bool}
    {k : Fin (3 * M + 1)} (h1 : ¬ k.val < M) (h2 : ¬ k.val < 2 * M) (h3 : k.val < 3 * M)
    (j : Fin M) (hj : k.val - 2 * M = j.val) (h4 : 2 * j.val < N) :
    prefixBitsLine M P N k =
      ⟨.and (2 * j.val + 2), fun a =>
        if ha : a.val < 2 * j.val then .input ⟨a.val, by omega⟩
        else if a.val = 2 * j.val then .gate ⟨j.val, by omega⟩
        else .gate ⟨M + j.val, by omega⟩⟩ := by
  unfold prefixBitsLine
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
  dsimp only
  have h4' : 2 * (k.val - 2 * M) < N := by omega
  rw [dite_eq_left h4']
  have hline : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂) (h1a : q₁ < k.val) (h2a : M + q₁ < k.val)
      (h3a : 2 * q₁ < N) (h1b : q₂ < k.val) (h2b : M + q₂ < k.val) (h3b : 2 * q₂ < N),
      (⟨.and (2 * q₁ + 2), fun a =>
        if ha : a.val < 2 * q₁ then .input ⟨a.val, by omega⟩
        else if a.val = 2 * q₁ then .gate ⟨q₁, h1a⟩
        else .gate ⟨M + q₁, h2a⟩⟩ : Line Unbounded.signature N k.val) =
      ⟨.and (2 * q₂ + 2), fun a =>
        if ha : a.val < 2 * q₂ then .input ⟨a.val, by omega⟩
        else if a.val = 2 * q₂ then .gate ⟨q₂, h1b⟩
        else .gate ⟨M + q₂, h2b⟩⟩ := by
    intro q₁ q₂ hq
    subst hq
    intro _ _ _ _ _ _
    rfl
  exact hline hj (by omega) (by omega) h4' (by omega) (by omega) h4

private theorem prefixBitsLine_of_lt_three_M_ge_N {M N : ℕ} {P : Fin M → Option Bool → Bool}
    {k : Fin (3 * M + 1)} (h1 : ¬ k.val < M) (h2 : ¬ k.val < 2 * M) (h3 : k.val < 3 * M)
    (j : Fin M) (hj : k.val - 2 * M = j.val) (h4 : ¬ 2 * j.val < N) :
    prefixBitsLine M P N k = ⟨.or 0, Fin.elim0⟩ := by
  unfold prefixBitsLine
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
  dsimp only
  have h4' : ¬ 2 * (k.val - 2 * M) < N := by omega
  rw [dite_eq_right h4']

private theorem prefixBitsLine_of_ge_three_M {M N : ℕ} {P : Fin M → Option Bool → Bool}
    {k : Fin (3 * M + 1)} (h1 : ¬ k.val < M) (h2 : ¬ k.val < 2 * M) (h3 : ¬ k.val < 3 * M) :
    prefixBitsLine M P N k =
      ⟨.or M, fun j => .gate ⟨2 * M + j.val, by
        have hj : j.val < M := j.isLt
        omega⟩⟩ := by
  unfold prefixBitsLine
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]

private theorem trace_prefixBitsLine_gate1 (M : ℕ) (P : Fin M → Option Bool → Bool) (N : ℕ)
    (x : BitString N) (j : Fin M) (hj : 2 * j.val < N) :
    (Program.ofLines (prefixBitsLine M P N)).trace Unbounded.interpretation x
        (.gate ⟨j.val, by have := j.isLt; omega⟩) = !x ⟨2 * j.val, hj⟩ := by
  rw [trace_ofLines_gate, prefixBitsLine_of_lt_M_lt_N j.isLt hj]
  simp only [Unbounded.interpretation_not, Wire.castLE, Program.trace_input]

private theorem trace_prefixBitsLine_gate2 (M : ℕ) (P : Fin M → Option Bool → Bool) (N : ℕ)
    (x : BitString N) (j : Fin M) :
    (Program.ofLines (prefixBitsLine M P N)).trace Unbounded.interpretation x
        (.gate ⟨M + j.val, by have := j.isLt; omega⟩) =
      P j (if h : 2 * j.val + 1 < N then some (x ⟨2 * j.val + 1, h⟩) else none) := by
  have hlt1 : ¬ M + j.val < M := by omega
  have hlt2 : M + j.val < 2 * M := by
    have := j.isLt
    omega
  have hj : M + j.val - M = j.val := Nat.add_sub_cancel_left M j.val
  rw [trace_ofLines_gate]
  by_cases h3 : 2 * j.val + 1 < N
  · rw [prefixBitsLine_of_lt_two_M_lt_N hlt1 hlt2 j hj h3, dite_eq_left h3]
    cases hf : P j (some false) <;> cases ht : P j (some true) <;>
      cases hx : x ⟨2 * j.val + 1, h3⟩ <;> simp [Wire.castLE, hx, hf, ht]
  · rw [prefixBitsLine_of_lt_two_M_ge_N hlt1 hlt2 j hj h3, dite_eq_right h3]
    cases hn : P j none <;> simp

private theorem trace_prefixBitsLine_gate3 (M : ℕ) (P : Fin M → Option Bool → Bool) (N : ℕ)
    (x : BitString N) (j : Fin M) :
    (Program.ofLines (prefixBitsLine M P N)).trace Unbounded.interpretation x
        (.gate ⟨2 * M + j.val, by have := j.isLt; omega⟩) = true ↔
      ∃ hj : 2 * j.val < N, (∀ r : Fin N, r.val < 2 * j.val → x r = true) ∧
        x ⟨2 * j.val, hj⟩ = false ∧
        P j (if h : 2 * j.val + 1 < N then some (x ⟨2 * j.val + 1, h⟩) else none) = true := by
  have h1 : ¬ 2 * M + j.val < M := by omega
  have h2 : ¬ 2 * M + j.val < 2 * M := by omega
  have h3 : 2 * M + j.val < 3 * M := by
    have := j.isLt
    omega
  have hj : 2 * M + j.val - 2 * M = j.val := Nat.add_sub_cancel_left (2 * M) j.val
  rw [trace_ofLines_gate]
  by_cases h4 : 2 * j.val < N
  · rw [prefixBitsLine_of_lt_three_M_lt_N h1 h2 h3 j hj h4]
    simp only [Unbounded.interpretation_and, decide_eq_true_eq]
    constructor
    · intro hall
      refine ⟨h4, fun r hr => ?_, ?_, ?_⟩
      · have h := hall ⟨r.val, by omega⟩
        simpa [hr, Wire.castLE] using h
      · have h := hall ⟨2 * j.val, by omega⟩
        simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte, Wire.castLE, Fin.castLE_mk] at h
        rw [trace_prefixBitsLine_gate1 M P N x j h4] at h
        simpa using h
      · have h := hall ⟨2 * j.val + 1, by omega⟩
        have hne1 : ¬ 2 * j.val + 1 < 2 * j.val := by omega
        have hne2 : 2 * j.val + 1 ≠ 2 * j.val := by omega
        simp only [hne1, ↓reduceDIte, hne2, ↓reduceIte, Wire.castLE, Fin.castLE_mk] at h
        rwa [trace_prefixBitsLine_gate2 M P N x j] at h
    · rintro ⟨_, hones, hzero, hP⟩ a
      by_cases ha : a.val < 2 * j.val
      · simp only [ha, ↓reduceDIte, Wire.castLE, Program.trace_input]
        exact hones ⟨a.val, by omega⟩ ha
      · simp only [ha, ↓reduceDIte]
        by_cases heq : a.val = 2 * j.val
        · simp only [heq, ↓reduceIte, Wire.castLE, Fin.castLE_mk]
          rw [trace_prefixBitsLine_gate1 M P N x j h4, hzero]
          rfl
        · simp only [heq, ↓reduceIte, Wire.castLE, Fin.castLE_mk]
          exact (trace_prefixBitsLine_gate2 M P N x j).trans hP
  · rw [prefixBitsLine_of_lt_three_M_ge_N h1 h2 h3 j hj h4]
    simp [h4]

private theorem eval_prefixBitsCircuit (M : ℕ) (P : Fin M → Option Bool → Bool) (N : ℕ)
    (x : BitString N) :
    (prefixBitsCircuit M P N).eval Unbounded.interpretation x 0 = true ↔
      ∃ (j : Fin M) (hj : 2 * j.val < N), (∀ r : Fin N, r.val < 2 * j.val → x r = true) ∧
        x ⟨2 * j.val, hj⟩ = false ∧
        P j (if h : 2 * j.val + 1 < N then some (x ⟨2 * j.val + 1, h⟩) else none) = true := by
  change (Program.ofLines (prefixBitsLine M P N)).trace Unbounded.interpretation x
      (.gate (Fin.last (3 * M))) = true ↔ _
  have h1 : ¬ (Fin.last (3 * M)).val < M := by simp; omega
  have h2 : ¬ (Fin.last (3 * M)).val < 2 * M := by simp; omega
  have h3 : ¬ (Fin.last (3 * M)).val < 3 * M := by simp
  rw [trace_ofLines_gate, prefixBitsLine_of_ge_three_M h1 h2 h3]
  simp only [Unbounded.interpretation_or, decide_eq_true_eq, Wire.castLE]
  exact exists_congr fun j => trace_prefixBitsLine_gate3 M P N x j

private theorem computableInLogSpace_prefixBitsLine_branch (M : ℕ)
    (P : Fin M → Option Bool → Bool) (k : Fin (3 * M + 1))
    (h1 : ¬ k.val < M) (h2 : ¬ k.val < 2 * M) (h3 : k.val < 3 * M) :
    ComputableInLogSpace (fun N => (prefixBitsLine M P N k).code) encUnary
      (Circuit.encGate Unbounded.encOp) := by
  let j : Fin M := ⟨k.val - 2 * M, by omega⟩
  have hcode (N : ℕ) : (prefixBitsLine M P N k).code =
      if decide (2 * j.val < N) then
        (.and (2 * j.val + 2),
          List.ofFn fun a : Fin (2 * j.val + 2) =>
            if a.val < 2 * j.val then a.val
            else if a.val = 2 * j.val then N + j.val
            else N + (M + j.val))
      else (.or 0, []) := by
    by_cases h4 : 2 * j.val < N
    · rw [prefixBitsLine_of_lt_three_M_lt_N h1 h2 h3 j rfl h4]
      simp only [h4, decide_true, ↓reduceIte, Line.code]
      congr 1
      congr 1
      funext a
      by_cases ha : a.val < 2 * j.val
      · simp [ha, Wire.toNat]
      · simp only [ha, ↓reduceDIte, ↓reduceIte]
        by_cases heq : a.val = 2 * j.val <;> simp [heq, Wire.toNat]
    · rw [prefixBitsLine_of_lt_three_M_ge_N h1 h2 h3 j rfl h4]
      simp [h4, Line.code]
  have hwires : ComputableInLogSpace
      (fun N : ℕ => List.ofFn fun a : Fin (2 * j.val + 2) =>
        if a.val < 2 * j.val then a.val
        else if a.val = 2 * j.val then N + j.val
        else N + (M + j.val)) encUnary (encList encNat) := by
    refine computableInLogSpace_listOfFn _ fun a => ?_
    by_cases ha : a.val < 2 * j.val
    · simp only [ha, ↓reduceIte]
      exact ComputableInLogSpace.const a.val
    · simp only [ha, ↓reduceIte]
      by_cases heq : a.val = 2 * j.val
      · simp only [heq, ↓reduceIte]
        have hadd : ComputableInLogSpace (fun N : ℕ => N + j.val) encUnary encUnary := by logspace
        exact ComputableInLogSpace.unaryToBinary hadd
      · simp only [heq, ↓reduceIte]
        have hadd : ComputableInLogSpace (fun N : ℕ => N + (M + j.val)) encUnary encUnary := by
          logspace
        exact ComputableInLogSpace.unaryToBinary hadd
  have hcond : ComputableInLogSpace (fun N : ℕ => decide (2 * j.val < N)) encUnary encBool := by
    logspace
  exact (ComputableInLogSpace.ite hcond
    (ComputableInLogSpace.pair
      (computableInLogSpace_unboundedOp_const (.and (2 * j.val + 2))) hwires)
    (ComputableInLogSpace.const (Unbounded.Op.or 0, ([] : List ℕ)))).congr_fun hcode

private theorem computableInLogSpace_notEvenLine (k : ℕ)
    (f : ℕ → Unbounded.Op × List ℕ)
    (hlt : ∀ N, 2 * k < N → f N = (.not, [2 * k]))
    (hge : ∀ N, ¬ 2 * k < N → f N = (.or 0, [])) :
    ComputableInLogSpace f encUnary (Circuit.encGate Unbounded.encOp) := by
  have hcode (N : ℕ) : f N =
      if decide (2 * k < N) then (.not, [2 * k]) else (.or 0, []) := by
    by_cases h2 : 2 * k < N
    · simp [h2, hlt N h2]
    · simp [h2, hge N h2]
  have hcond : ComputableInLogSpace (fun N : ℕ => decide (2 * k < N)) encUnary encBool := by
    logspace
  exact (ComputableInLogSpace.ite hcond
    (ComputableInLogSpace.const (Unbounded.Op.not, [2 * k]))
    (ComputableInLogSpace.const (Unbounded.Op.or 0, ([] : List ℕ)))).congr_fun hcode

private theorem computableInLogSpace_prefixBitsLine (M : ℕ) (P : Fin M → Option Bool → Bool)
    (k : Fin (3 * M + 1)) :
    ComputableInLogSpace (fun N => (prefixBitsLine M P N k).code) encUnary
      (Circuit.encGate Unbounded.encOp) := by
  by_cases h1 : k.val < M
  · refine computableInLogSpace_notEvenLine k.val _ (fun N h2 => ?_) (fun N h2 => ?_)
    · rw [prefixBitsLine_of_lt_M_lt_N h1 h2]
      simp [Line.code, Wire.toNat]
    · rw [prefixBitsLine_of_lt_M_ge_N h1 h2]
      simp [Line.code]
  · by_cases h2 : k.val < 2 * M
    · let j : Fin M := ⟨k.val - M, by omega⟩
      let gYes : Unbounded.Op × List ℕ :=
        match P j (some false), P j (some true) with
        | false, false => (.or 0, [])
        | true, true => (.and 0, [])
        | false, true => (.and 1, [2 * j.val + 1])
        | true, false => (.not, [2 * j.val + 1])
      let gNo : Unbounded.Op × List ℕ := if P j none then (.and 0, []) else (.or 0, [])
      have hcode (N : ℕ) : (prefixBitsLine M P N k).code =
          if decide (2 * j.val + 1 < N) then gYes else gNo := by
        by_cases h3 : 2 * j.val + 1 < N
        · rw [prefixBitsLine_of_lt_two_M_lt_N h1 h2 j rfl h3]
          simp only [h3, decide_true, ↓reduceIte, gYes]
          cases hf : P j (some false) <;> cases ht : P j (some true) <;>
            simp [Line.code, Wire.toNat]
        · rw [prefixBitsLine_of_lt_two_M_ge_N h1 h2 j rfl h3]
          simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte, gNo]
          cases hn : P j none <;> simp [Line.code]
      have hcond : ComputableInLogSpace (fun N : ℕ => decide (2 * j.val + 1 < N))
          encUnary encBool := by logspace
      exact (ComputableInLogSpace.ite hcond
        (ComputableInLogSpace.const gYes) (ComputableInLogSpace.const gNo)).congr_fun hcode
    · by_cases h3 : k.val < 3 * M
      · exact computableInLogSpace_prefixBitsLine_branch M P k h1 h2 h3
      · have hcode (N : ℕ) : (prefixBitsLine M P N k).code =
            (.or M, List.ofFn fun j : Fin M => N + (2 * M + j.val)) := by
          rw [prefixBitsLine_of_ge_three_M h1 h2 h3]
          simp [Line.code, Wire.toNat]
        have hwires : ComputableInLogSpace
            (fun N : ℕ => List.ofFn fun j : Fin M => N + (2 * M + j.val))
            encUnary (encList encNat) := by
          refine computableInLogSpace_listOfFn _ fun j => ?_
          have hadd : ComputableInLogSpace (fun N : ℕ => N + (2 * M + j.val))
              encUnary encUnary := by logspace
          exact ComputableInLogSpace.unaryToBinary hadd
        exact (ComputableInLogSpace.pair (computableInLogSpace_unboundedOp_const (.or M))
          hwires).congr_fun hcode

/-- Any language of pairs `encProd encUnary encBits (j, x)` constrained by a bounded index `j < M`
and the optional first bit `x.head?` belongs to `LogspaceUniformAC 0`. -/
private theorem prefixBitsLang_mem_LogspaceUniformAC_zero (M : ℕ)
    (P : Fin M → Option Bool → Bool) :
    ({w : List Bool | ∃ (j : Fin M) (x : List Bool),
      w = encProd encUnary encBits (j.val, x) ∧ P j x.head? = true} : Language Bool) ∈
      LogspaceUniformAC 0 := by
  let L : Language Bool := {w : List Bool | ∃ (j : Fin M) (x : List Bool),
    w = encProd encUnary encBits (j.val, x) ∧ P j x.head? = true}
  change L ∈ LogspaceUniformAC 0
  refine ⟨prefixBitsCircuit M P,
    isLogspaceUniform_unbounded_ofLines (prefixBitsLine M P)
      (computableInLogSpace_prefixBitsLine M P),
    3 * M + 1, fun N => ⟨?_, ?_⟩⟩
  · refine Circuit.computes_single_iff.mpr fun x => ?_
    rw [Bool.eq_iff_iff, eval_prefixBitsCircuit, Language.slice_eq_true_iff]
    change _ ↔ ∃ (j : Fin M) (x' : List Bool),
      List.ofFn x = encProd encUnary encBits (j.val, x') ∧ P j x'.head? = true
    constructor
    · rintro ⟨j, hj, hones, hzero, hP⟩
      refine ⟨j, (List.ofFn x).drop (2 * j.val + 1), ?_, ?_⟩
      · rw [eq_encProd_encUnary_encBits_iff]
        refine ⟨by simpa using hj, fun r hr => ?_, ?_, rfl⟩
        · rw [List.getElem?_ofFn, dite_eq_left (by omega)]
          exact congrArg some (hones ⟨r, by omega⟩ hr)
        · rw [List.getElem?_ofFn, dite_eq_left hj]
          exact congrArg some hzero
      · have hhead : ((List.ofFn x).drop (2 * j.val + 1)).head? =
            if h : 2 * j.val + 1 < N then some (x ⟨2 * j.val + 1, h⟩) else none := by
          rw [List.head?_drop, List.getElem?_ofFn]
        rwa [hhead]
    · rintro ⟨j, w, hxeq, hP⟩
      rw [eq_encProd_encUnary_encBits_iff] at hxeq
      obtain ⟨hlen, hones, hzero, rfl⟩ := hxeq
      simp only [List.length_ofFn] at hlen
      refine ⟨j, hlen, fun r hr => ?_, ?_, ?_⟩
      · have h := hones r.val hr
        rw [List.getElem?_ofFn, dite_eq_left r.isLt, Option.some.injEq] at h
        exact h
      · rw [List.getElem?_ofFn, dite_eq_left hlen, Option.some.injEq] at hzero
        exact hzero
      · have hhead : ((List.ofFn x).drop (2 * j.val + 1)).head? =
            if h : 2 * j.val + 1 < N then some (x ⟨2 * j.val + 1, h⟩) else none := by
          rw [List.head?_drop, List.getElem?_ofFn]
        rwa [hhead] at hP
  · have hsz : (prefixBitsCircuit M P N).depth ≤ (prefixBitsCircuit M P N).size :=
      Circuit.depth_le_size _
    simpa [prefixBitsCircuit] using hsz

/-- Circuit line family for `prefixUnaryLang M P` at input length `N`. -/
private def prefixUnaryLine (M : ℕ) (P : Fin M → Bool) (N : ℕ)
    (k : Fin (2 * M + 1)) : Line Unbounded.signature N k.val :=
  if h1 : k.val < M then
    if h2 : 2 * k.val < N then
      ⟨.not, fun _ => .input ⟨2 * k.val, h2⟩⟩
    else
      ⟨.or 0, Fin.elim0⟩
  else if h2 : k.val < 2 * M then
    let j : Fin M := ⟨k.val - M, by omega⟩
    if h3 : 2 * j.val < N ∧ P j = true then
      ⟨.and N, fun r => if r.val = 2 * j.val then .gate ⟨j.val, by omega⟩ else .input r⟩
    else
      ⟨.or 0, Fin.elim0⟩
  else
    ⟨.or M, fun j => .gate ⟨M + j.val, by
      have hj : j.val < M := j.isLt
      have hk := k.isLt
      omega⟩⟩

private def prefixUnaryCircuit (M : ℕ) (P : Fin M → Bool) (N : ℕ) :
    Circuit Unbounded.signature N 1 :=
  ⟨Program.ofLines (prefixUnaryLine M P N), fun _ => .gate (Fin.last (2 * M))⟩

private theorem prefixUnaryLine_of_lt_M_lt_N {M N : ℕ} {P : Fin M → Bool}
    {k : Fin (2 * M + 1)} (h1 : k.val < M) (h2 : 2 * k.val < N) :
    prefixUnaryLine M P N k = ⟨.not, fun _ => .input ⟨2 * k.val, h2⟩⟩ := by
  unfold prefixUnaryLine
  rw [dite_eq_left h1, dite_eq_left h2]

private theorem prefixUnaryLine_of_lt_M_ge_N {M N : ℕ} {P : Fin M → Bool}
    {k : Fin (2 * M + 1)} (h1 : k.val < M) (h2 : ¬ 2 * k.val < N) :
    prefixUnaryLine M P N k = ⟨.or 0, Fin.elim0⟩ := by
  unfold prefixUnaryLine
  rw [dite_eq_left h1, dite_eq_right h2]

private theorem prefixUnaryLine_of_lt_two_M_pos {M N : ℕ} {P : Fin M → Bool}
    {k : Fin (2 * M + 1)} (h1 : ¬ k.val < M) (h2 : k.val < 2 * M)
    (j : Fin M) (hj : k.val - M = j.val) (h3 : 2 * j.val < N ∧ P j = true) :
    prefixUnaryLine M P N k =
      ⟨.and N, fun r => if r.val = 2 * j.val then .gate ⟨j.val, by omega⟩ else .input r⟩ := by
  unfold prefixUnaryLine
  rw [dite_eq_right h1, dite_eq_left h2]
  have hj_eq : (⟨k.val - M, by omega⟩ : Fin M) = j := Fin.ext hj
  dsimp only
  have h3' : 2 * (k.val - M) < N ∧ P ⟨k.val - M, by omega⟩ = true := by
    rw [hj_eq, hj]
    exact h3
  rw [dite_eq_left h3']
  simp only [hj]

private theorem prefixUnaryLine_of_lt_two_M_neg {M N : ℕ} {P : Fin M → Bool}
    {k : Fin (2 * M + 1)} (h1 : ¬ k.val < M) (h2 : k.val < 2 * M)
    (j : Fin M) (hj : k.val - M = j.val) (h3 : ¬ (2 * j.val < N ∧ P j = true)) :
    prefixUnaryLine M P N k = ⟨.or 0, Fin.elim0⟩ := by
  unfold prefixUnaryLine
  rw [dite_eq_right h1, dite_eq_left h2]
  have hj_eq : (⟨k.val - M, by omega⟩ : Fin M) = j := Fin.ext hj
  dsimp only
  have h3' : ¬ (2 * (k.val - M) < N ∧ P ⟨k.val - M, by omega⟩ = true) := by
    rw [hj_eq, hj]
    exact h3
  rw [dite_eq_right h3']

private theorem prefixUnaryLine_of_ge_two_M {M N : ℕ} {P : Fin M → Bool}
    {k : Fin (2 * M + 1)} (h1 : ¬ k.val < M) (h2 : ¬ k.val < 2 * M) :
    prefixUnaryLine M P N k =
      ⟨.or M, fun j => .gate ⟨M + j.val, by
        have hj : j.val < M := j.isLt
        omega⟩⟩ := by
  unfold prefixUnaryLine
  rw [dite_eq_right h1, dite_eq_right h2]

private theorem trace_prefixUnaryLine_gate1 (M : ℕ) (P : Fin M → Bool) (N : ℕ)
    (x : BitString N) (j : Fin M) (hj : 2 * j.val < N) :
    (Program.ofLines (prefixUnaryLine M P N)).trace Unbounded.interpretation x
        (.gate ⟨j.val, by have := j.isLt; omega⟩) = !x ⟨2 * j.val, hj⟩ := by
  rw [trace_ofLines_gate, prefixUnaryLine_of_lt_M_lt_N j.isLt hj]
  simp only [Unbounded.interpretation_not, Wire.castLE, Program.trace_input]

private theorem trace_prefixUnaryLine_gate2 (M : ℕ) (P : Fin M → Bool) (N : ℕ)
    (x : BitString N) (j : Fin M) :
    (Program.ofLines (prefixUnaryLine M P N)).trace Unbounded.interpretation x
        (.gate ⟨M + j.val, by have := j.isLt; omega⟩) = true ↔
      ∃ hj : 2 * j.val < N, P j = true ∧ x ⟨2 * j.val, hj⟩ = false ∧
        ∀ r : Fin N, r.val ≠ 2 * j.val → x r = true := by
  have h1 : ¬ M + j.val < M := by omega
  have h2 : M + j.val < 2 * M := by
    have := j.isLt
    omega
  have hj : M + j.val - M = j.val := Nat.add_sub_cancel_left M j.val
  rw [trace_ofLines_gate]
  by_cases h3 : 2 * j.val < N ∧ P j = true
  · rw [prefixUnaryLine_of_lt_two_M_pos h1 h2 j hj h3]
    simp only [Unbounded.interpretation_and, decide_eq_true_eq]
    constructor
    · intro hall
      refine ⟨h3.1, h3.2, ?_, fun r hr => ?_⟩
      · have h := hall ⟨2 * j.val, h3.1⟩
        simp only [↓reduceIte, Wire.castLE, Fin.castLE_mk] at h
        rw [trace_prefixUnaryLine_gate1 M P N x j h3.1] at h
        simpa using h
      · have h := hall r
        simpa [hr, Wire.castLE] using h
    · rintro ⟨_, _, hzero, hall⟩ r
      by_cases hr : r.val = 2 * j.val
      · simp only [hr, ↓reduceIte, Wire.castLE, Fin.castLE_mk]
        rw [trace_prefixUnaryLine_gate1 M P N x j h3.1, hzero]
        rfl
      · simp only [hr, ↓reduceIte, Wire.castLE, Program.trace_input, hall r hr]
  · rw [prefixUnaryLine_of_lt_two_M_neg h1 h2 j hj h3]
    simp only [Unbounded.interpretation_or, IsEmpty.exists_iff, decide_false,
      Bool.false_eq_true, false_iff]
    rintro ⟨h2j, hP, -⟩
    exact h3 ⟨h2j, hP⟩

private theorem eval_prefixUnaryCircuit (M : ℕ) (P : Fin M → Bool) (N : ℕ) (x : BitString N) :
    (prefixUnaryCircuit M P N).eval Unbounded.interpretation x 0 = true ↔
      ∃ (j : Fin M) (hj : 2 * j.val < N), P j = true ∧ x ⟨2 * j.val, hj⟩ = false ∧
        ∀ r : Fin N, r.val ≠ 2 * j.val → x r = true := by
  change (Program.ofLines (prefixUnaryLine M P N)).trace Unbounded.interpretation x
      (.gate (Fin.last (2 * M))) = true ↔ _
  have h1 : ¬ (Fin.last (2 * M)).val < M := by simp; omega
  have h2 : ¬ (Fin.last (2 * M)).val < 2 * M := by simp
  rw [trace_ofLines_gate, prefixUnaryLine_of_ge_two_M h1 h2]
  simp only [Unbounded.interpretation_or, decide_eq_true_eq, Wire.castLE]
  exact exists_congr fun j => trace_prefixUnaryLine_gate2 M P N x j

private theorem computableInLogSpace_prefixUnaryLine_mid (M : ℕ) (P : Fin M → Bool)
    (k : Fin (2 * M + 1)) (h1 : ¬ k.val < M) (h2 : k.val < 2 * M) :
    ComputableInLogSpace (fun N => (prefixUnaryLine M P N k).code) encUnary
      (Circuit.encGate Unbounded.encOp) := by
  let j : Fin M := ⟨k.val - M, by omega⟩
  by_cases hP : P j = true
  · have hcode (N : ℕ) : (prefixUnaryLine M P N k).code =
        if decide (2 * j.val < N) then
          (.and N, (List.range N).map fun r =>
            (fun p : ℕ × ℕ => if decide (p.2 = 2 * j.val) then p.1 + j.val else p.2) (N, r))
        else (.or 0, []) := by
      by_cases h3 : 2 * j.val < N
      · rw [prefixUnaryLine_of_lt_two_M_pos h1 h2 j rfl ⟨h3, hP⟩]
        simp only [h3, decide_true, ↓reduceIte, Line.code]
        congr 1
        refine List.ext_getElem (by simp) fun r hr₁ hr₂ => ?_
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        by_cases hr : r = 2 * j.val <;> simp [hr, Wire.toNat]
      · rw [prefixUnaryLine_of_lt_two_M_neg h1 h2 j rfl (fun h => h3 h.1)]
        simp [h3, Line.code]
    have hwires : ComputableInLogSpace
        (fun N : ℕ => (List.range N).map fun r =>
          (fun p : ℕ × ℕ => if decide (p.2 = 2 * j.val) then p.1 + j.val else p.2) (N, r))
        encUnary (encList encNat) := by
      have hbody : ComputableInLogSpace
          (fun p : ℕ × ℕ => if decide (p.2 = 2 * j.val) then p.1 + j.val else p.2)
          (encProd encUnary encUnary) encNat := by
        have hcond : ComputableInLogSpace (fun p : ℕ × ℕ => decide (p.2 = 2 * j.val))
            (encProd encUnary encUnary) encBool := by logspace
        have hadd : ComputableInLogSpace (fun p : ℕ × ℕ => p.1 + j.val)
            (encProd encUnary encUnary) encUnary := by logspace
        have hsnd : ComputableInLogSpace (fun p : ℕ × ℕ => p.2)
            (encProd encUnary encUnary) encUnary := by logspace
        exact ComputableInLogSpace.unaryToBinary (ComputableInLogSpace.ite hcond hadd hsnd)
      exact ComputableInLogSpace.map_range .unary
        (ComputableInLogSpace.id (encIn := encUnary)) hbody
    have hcond : ComputableInLogSpace (fun N : ℕ => decide (2 * j.val < N)) encUnary encBool := by
      logspace
    exact (ComputableInLogSpace.ite hcond
      (ComputableInLogSpace.pair computableInLogSpace_unboundedOp_and hwires)
      (ComputableInLogSpace.const (Unbounded.Op.or 0, ([] : List ℕ)))).congr_fun hcode
  · have hcode (N : ℕ) : (prefixUnaryLine M P N k).code = (.or 0, []) := by
      rw [prefixUnaryLine_of_lt_two_M_neg h1 h2 j rfl (fun h => hP h.2)]
      rfl
    exact (ComputableInLogSpace.const (Unbounded.Op.or 0, ([] : List ℕ))).congr_fun hcode

private theorem computableInLogSpace_prefixUnaryLine (M : ℕ) (P : Fin M → Bool)
    (k : Fin (2 * M + 1)) :
    ComputableInLogSpace (fun N => (prefixUnaryLine M P N k).code) encUnary
      (Circuit.encGate Unbounded.encOp) := by
  by_cases h1 : k.val < M
  · refine computableInLogSpace_notEvenLine k.val _ (fun N h2 => ?_) (fun N h2 => ?_)
    · rw [prefixUnaryLine_of_lt_M_lt_N h1 h2]
      simp [Line.code, Wire.toNat]
    · rw [prefixUnaryLine_of_lt_M_ge_N h1 h2]
      simp [Line.code]
  · by_cases h2 : k.val < 2 * M
    · exact computableInLogSpace_prefixUnaryLine_mid M P k h1 h2
    · have hcode (N : ℕ) : (prefixUnaryLine M P N k).code =
          (.or M, List.ofFn fun j : Fin M => N + (M + j.val)) := by
        rw [prefixUnaryLine_of_ge_two_M h1 h2]
        simp [Line.code, Wire.toNat]
      have hwires : ComputableInLogSpace
          (fun N : ℕ => List.ofFn fun j : Fin M => N + (M + j.val))
          encUnary (encList encNat) := by
        refine computableInLogSpace_listOfFn _ fun j => ?_
        have hadd : ComputableInLogSpace (fun N : ℕ => N + (M + j.val))
            encUnary encUnary := by logspace
        exact ComputableInLogSpace.unaryToBinary hadd
      exact (ComputableInLogSpace.pair (computableInLogSpace_unboundedOp_const (.or M))
        hwires).congr_fun hcode

/-- Any language of pairs `encProd encUnary encUnary (j, k)` constrained by a bounded index `j < M`
belongs to `LogspaceUniformAC 0`. -/
private theorem prefixUnaryLang_mem_LogspaceUniformAC_zero (M : ℕ) (P : Fin M → Bool) :
    ({w : List Bool | ∃ (j : Fin M) (k : ℕ),
      w = encProd encUnary encUnary (j.val, k) ∧ P j = true} : Language Bool) ∈
      LogspaceUniformAC 0 := by
  let L : Language Bool := {w : List Bool | ∃ (j : Fin M) (k : ℕ),
    w = encProd encUnary encUnary (j.val, k) ∧ P j = true}
  change L ∈ LogspaceUniformAC 0
  refine ⟨prefixUnaryCircuit M P,
    isLogspaceUniform_unbounded_ofLines (prefixUnaryLine M P)
      (computableInLogSpace_prefixUnaryLine M P),
    2 * M + 1, fun N => ⟨?_, ?_⟩⟩
  · refine Circuit.computes_single_iff.mpr fun x => ?_
    rw [Bool.eq_iff_iff, eval_prefixUnaryCircuit, Language.slice_eq_true_iff]
    change _ ↔ ∃ (j : Fin M) (k : ℕ),
      List.ofFn x = encProd encUnary encUnary (j.val, k) ∧ P j = true
    constructor
    · rintro ⟨j, hj, hP, hzero, hall⟩
      refine ⟨j, N - (2 * j.val + 1), ?_, hP⟩
      rw [eq_encProd_encUnary_encUnary_iff]
      refine ⟨by simpa using hj, by simp, ?_, fun r hr hne => ?_⟩
      · rw [List.getElem?_ofFn, dite_eq_left hj]
        exact congrArg some hzero
      · simp only [List.length_ofFn] at hr
        rw [List.getElem?_ofFn, dite_eq_left hr]
        exact congrArg some (hall ⟨r, hr⟩ hne)
    · rintro ⟨j, k, hxeq, hP⟩
      rw [eq_encProd_encUnary_encUnary_iff] at hxeq
      obtain ⟨hlen, -, hzero, hall⟩ := hxeq
      simp only [List.length_ofFn] at hlen
      refine ⟨j, hlen, hP, ?_, fun r hr => ?_⟩
      · rw [List.getElem?_ofFn, dite_eq_left hlen, Option.some.injEq] at hzero
        exact hzero
      · have h := hall r.val (by simp) hr
        rw [List.getElem?_ofFn, dite_eq_left r.isLt, Option.some.injEq] at h
        exact h
  · have hsz : (prefixUnaryCircuit M P N).depth ≤ (prefixUnaryCircuit M P N).size :=
      Circuit.depth_le_size _
    simpa [prefixUnaryCircuit] using hsz

private theorem getD_false_eq_true_iff (l : List Bool) (j : ℕ) :
    l.getD j false = true ↔ l[j]? = some true := by
  rw [List.getD_eq_getElem?_getD]
  cases l[j]? with
  | none => simp
  | some b => cases b <;> simp

private theorem headQueryLang_mem_LogspaceUniformAC_zero {β : Type} (encOut : β ↪ List Bool)
    (f : List Bool → β) (hdep : ∀ w₁ w₂ : List Bool, w₁.head? = w₂.head? → f w₁ = f w₂)
    (Q : List Bool → ℕ → Bool) (hQ : ∀ l j, Q l j = true → j < l.length) :
    ({w : List Bool | ∃ (x : List Bool) (j : ℕ),
      w = encProd encUnary encBits (j, x) ∧ Q (encOut (f x)) j = true} : Language Bool) ∈
      LogspaceUniformAC 0 := by
  let lut : Option Bool → List Bool
    | none => encOut (f [])
    | some false => encOut (f [false])
    | some true => encOut (f [true])
  let M := max (lut none).length (max (lut (some false)).length (lut (some true)).length)
  have heq (w : List Bool) : encOut (f w) = lut w.head? := by
    cases w with
    | nil => rfl
    | cons b bs =>
      cases b
      · exact congrArg encOut (hdep (false :: bs) [false] rfl)
      · exact congrArg encOut (hdep (true :: bs) [true] rfl)
  have hlen_le (w : List Bool) : (encOut (f w)).length ≤ M := by
    rw [heq w]
    cases w.head? with
    | none => exact le_max_left _ _
    | some b =>
      cases b
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
  let P : Fin M → Option Bool → Bool := fun j ob => Q (lut ob) j.val
  have hlang : ({w : List Bool | ∃ (x : List Bool) (j : ℕ),
      w = encProd encUnary encBits (j, x) ∧ Q (encOut (f x)) j = true} : Language Bool) =
      {w | ∃ (j : Fin M) (x : List Bool),
        w = encProd encUnary encBits (j.val, x) ∧ P j x.head? = true} := by
    ext w
    constructor
    · rintro ⟨x, j, rfl, hj⟩
      refine ⟨⟨j, (hQ _ _ hj).trans_le (hlen_le x)⟩, x, rfl, ?_⟩
      simpa [P, heq x] using hj
    · rintro ⟨j, x, rfl, hj⟩
      refine ⟨x, j.val, rfl, ?_⟩
      simpa [P, heq x] using hj
  rw [hlang]
  exact prefixBitsLang_mem_LogspaceUniformAC_zero M P

/-- Any function `f : List Bool → β` whose value depends only on `w.head?` is bit-computable in
`LogspaceUniformAC 0`. -/
private theorem bitComputableIn_AC0_of_head {β : Type} (encOut : β ↪ List Bool)
    (f : List Bool → β) (hdep : ∀ w₁ w₂ : List Bool, w₁.head? = w₂.head? → f w₁ = f w₂) :
    BitComputableIn (LogspaceUniformAC 0) encBits encOut f := by
  let M := max (encOut (f [])).length
    (max (encOut (f [false])).length (encOut (f [true])).length)
  refine ⟨⟨fun _ => M, by fun_prop, fun w => ?_⟩, ?_, ?_⟩
  · cases w with
    | nil => exact le_max_left _ _
    | cons b bs =>
      cases b
      · rw [hdep (false :: bs) [false] rfl]
        exact (le_max_left _ _).trans (le_max_right _ _)
      · rw [hdep (true :: bs) [true] rfl]
        exact (le_max_right _ _).trans (le_max_right _ _)
  · have hbit : outputBitLanguage encBits encOut f =
        {w | ∃ (x : List Bool) (j : ℕ),
          w = encProd encUnary encBits (j, x) ∧ (encOut (f x)).getD j false = true} := by
      ext w
      simp only [outputBitLanguage, encBitQuery, getD_false_eq_true_iff]
    rw [hbit]
    refine headQueryLang_mem_LogspaceUniformAC_zero encOut f hdep (fun l j => l.getD j false)
      fun l j hj => ?_
    rw [getD_false_eq_true_iff] at hj
    by_contra hge
    rw [List.getElem?_eq_none (not_lt.mp hge)] at hj
    cases hj
  · have hlen : outputLenLanguage encBits encOut f =
        {w | ∃ (x : List Bool) (j : ℕ),
          w = encProd encUnary encBits (j, x) ∧ decide (j < (encOut (f x)).length) = true} := by
      ext w
      simp only [outputLenLanguage, encBitQuery, decide_eq_true_eq]
    rw [hlen]
    exact headQueryLang_mem_LogspaceUniformAC_zero encOut f hdep
      (fun l j => decide (j < l.length)) (fun _ _ h => of_decide_eq_true h)

/-- Any constant function `fun _ : ℕ => c` from unary inputs is bit-computable in
`LogspaceUniformAC 0`. -/
private theorem bitComputableIn_AC0_const_unary {β : Type} (encOut : β ↪ List Bool) (c : β) :
    BitComputableIn (LogspaceUniformAC 0) encUnary encOut (fun _ : ℕ => c) := by
  let w0 := encOut c
  let M := w0.length
  refine ⟨⟨fun _ => M, by fun_prop, fun _ => le_rfl⟩, ?_, ?_⟩
  · let Pbit : Fin M → Bool := fun j => w0.getD j.val false
    have hlang : outputBitLanguage encUnary encOut (fun _ : ℕ => c) =
        {w | ∃ (j : Fin M) (k : ℕ),
          w = encProd encUnary encUnary (j.val, k) ∧ Pbit j = true} := by
      ext w
      constructor
      · rintro ⟨k, j, rfl, hj⟩
        have hlt : j < M := by
          by_contra hge
          rw [List.getElem?_eq_none (not_lt.mp hge)] at hj
          cases hj
        exact ⟨⟨j, hlt⟩, k, rfl, (getD_false_eq_true_iff w0 j).mpr hj⟩
      · rintro ⟨j, k, rfl, hj⟩
        exact ⟨k, j.val, rfl, (getD_false_eq_true_iff w0 j.val).mp hj⟩
    rw [hlang]
    exact prefixUnaryLang_mem_LogspaceUniformAC_zero M Pbit
  · have hlang : outputLenLanguage encUnary encOut (fun _ : ℕ => c) =
        {w | ∃ (j : Fin M) (k : ℕ),
          w = encProd encUnary encUnary (j.val, k) ∧ (fun _ : Fin M => true) j = true} := by
      ext w
      constructor
      · rintro ⟨k, j, rfl, hj⟩
        exact ⟨⟨j, hj⟩, k, rfl, rfl⟩
      · rintro ⟨j, k, rfl, -⟩
        exact ⟨k, j.val, rfl, j.isLt⟩
    rw [hlang]
    exact prefixUnaryLang_mem_LogspaceUniformAC_zero M (fun _ => true)

end UniformAC0Helpers

/-! ### Part 2: Concrete simple analytic flow (`firstBitLang ∈ CLOGAC0 ⊆ CLOG ⊆ CP`) -/

private theorem hasDerivAt_pi_iff {ι : Type*} [Finite ι] {f : ℝ → ι → ℝ} {f' : ι → ℝ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i, HasDerivAt (fun s => f s i) (f' i) t := by
  have := Fintype.ofFinite ι
  simp only [hasDerivAt_iff_hasFDerivAt]
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.toSpanSingleton ℝ (f' i) := by
    ext x
    simp
  rw [hpi]
  exact hasFDerivAt_pi

/-- Non-trivial input-reading decision problem: bitstrings whose first bit is `true`. -/
@[expose] def firstBitLang : Set (List Bool) :=
  {w | w.headD false = true}

/-- The 1-coordinate linear relaxation vector field `F(x; u) = u₀ - x₀`. -/
@[expose] def firstBitField (_k : ℕ) : VectorFieldFormula 1 1 :=
  fun _ => VectorFieldExpr.sub (.param 0) (.var 0)

/-- Evaluation of `firstBitField` is `x ↦ u₀ - x₀`. -/
theorem evalField_firstBitField (k : ℕ) (u : Fin 1 → ℚ) (x : Fin 1 → ℝ) :
    evalField (firstBitField k) u x 0 = (u 0 : ℝ) - x 0 := by
  simp [evalField, firstBitField, VectorFieldExpr.eval]

/-- `firstBitField` satisfies the elementary-formula restriction `IsElementaryFamily`. -/
theorem isElementaryFamily_firstBitField : IsElementaryFamily firstBitField where
  exists_constSet := ⟨∅, fun _ i => by
    rw [Fin.fin_one_eq_zero i]
    simp [firstBitField, VectorFieldExpr.consts]⟩
  exists_degBound := ⟨1, fun _ i => by
    rw [Fin.fin_one_eq_zero i]
    simp only [firstBitField, VectorFieldExpr.toMvPolynomial_sub, VectorFieldExpr.toMvPolynomial]
    total_degree⟩
  exists_coeffBound := ⟨1, by norm_num, fun _ i m => by
    rw [Fin.fin_one_eq_zero i]
    simp only [firstBitField, VectorFieldExpr.toMvPolynomial_sub, VectorFieldExpr.toMvPolynomial]
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
    split_ifs <;> norm_num⟩
  noParamMul _ i := by
    rw [Fin.fin_one_eq_zero i]
    simpa [firstBitField, VectorFieldExpr.toMvPolynomial] using
      noParamMultiplier_param_sub_var (0 : Fin 1) (0 : Fin 1)

/-- Negative anti-clock-multiplier check 1: multiplying `u₀ - x₀` by the input-dependent rate
factor `1 + u₀²` violates `IsElementaryFamily` (specifically `NoParamMultiplier`). -/
theorem not_isElementaryFamily_paramScaledFirstBitField :
    ¬ IsElementaryFamily (dim := fun _ => 1) (paramDim := fun _ => 1)
      (fun _ _ => .mul (.add (.const 1) (.mul (.param 0) (.param 0)))
        (VectorFieldExpr.sub (.param 0) (.var 0))) := by
  intro hF
  have hno := hF.noParamMul 0 0
  set q : MvPolynomial (Fin 1) ℚ := MvPolynomial.C 1 + MvPolynomial.X 0 * MvPolynomial.X 0
  have hpoly : (VectorFieldExpr.mul (.add (.const 1) (.mul (.param 0) (.param 0)))
      (VectorFieldExpr.sub (.param 0) (.var 0)) : VectorFieldExpr 1 1).toMvPolynomial =
      MvPolynomial.rename Sum.inr q *
        (VectorFieldExpr.sub (.param 0) (.var 0) : VectorFieldExpr 1 1).toMvPolynomial := by
    simp [q, VectorFieldExpr.toMvPolynomial]
  have hdeg : 0 < q.totalDegree := by
    have hcoeff : q.coeff (Finsupp.single (0 : Fin 1) 2) = 1 := by
      have hne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single (0 : Fin 1) 2 := by
        intro h
        have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h
        simp at this
      rw [show q = MvPolynomial.C 1 + MvPolynomial.X 0 ^ 2 by simp [q, sq]]
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
        MvPolynomial.coeff_X_pow]
      simp [hne]
    have hmem : Finsupp.single (0 : Fin 1) 2 ∈ q.support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; norm_num)
    have hle : (Finsupp.single (0 : Fin 1) 2).sum (fun _ e => e) ≤ q.totalDegree :=
      Finset.le_sup (f := fun s : Fin 1 →₀ ℕ => s.sum fun _ e => e) hmem
    simp only [Finsupp.sum_single_index] at hle
    omega
  rw [hpoly] at hno
  exact not_noParamMultiplier_mul_nonconst q hdeg _ hno

/-- Negative anti-clock-multiplier check 2: multiplying `u₀ - x₀` by a size-dependent factor
`(k + 1 : ℚ)` violates `IsElementaryFamily` (unbounded monomial coefficients). -/
theorem not_isElementaryFamily_sizeScaledFirstBitField :
    ¬ IsElementaryFamily (dim := fun _ => 1) (paramDim := fun _ => 1)
      (fun k => smulField ((k + 1 : ℕ) : ℚ) (firstBitField k)) := by
  refine not_isElementaryFamily_of_unbounded_coeff _ fun B => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt B
  refine ⟨k, 0, Finsupp.single (Sum.inl (0 : Fin 1)) 1, ?_⟩
  have hne : Finsupp.single (Sum.inr (0 : Fin 1)) 1 ≠
      Finsupp.single (Sum.inl (0 : Fin 1)) 1 := by
    intro h
    have := congrArg (fun f : (Fin 1 ⊕ Fin 1) →₀ ℕ => f (Sum.inl 0)) h
    simp at this
  simp only [smulField, firstBitField, VectorFieldExpr.toMvPolynomial_smulConst,
    VectorFieldExpr.toMvPolynomial_sub, VectorFieldExpr.toMvPolynomial, MvPolynomial.coeff_C_mul]
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
  simp only [hne, ↓reduceIte, zero_sub, mul_neg, mul_one, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg (α := ℚ) (k + 1))]
  have hlt : (k : ℚ) < ((k + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.lt_succ_self k
  exact hk.trans hlt

/-- Parameter extraction for `firstBitLang`: `1` if `w.headD false = true`, else `0`. -/
@[expose] def firstBitParams (w : List Bool) : Fin 1 → ℚ :=
  fun _ => if w.headD false then 1 else 0

/-- Constant rational initial state `1 / 2`. -/
@[expose] def firstBitInit (_w : List Bool) : Fin 1 → ℚ :=
  fun _ => 1 / 2

/-- Attracting fixed point `(u₀)` of the relaxation flow. -/
@[expose] def firstBitAttractor (w : List Bool) : Fin 1 → ℝ :=
  fun _ => (firstBitParams w 0 : ℝ)

/-- Closed-form analytic trajectory `x(t) = u₀ + (1/2 - u₀) * exp (-t)`. -/
noncomputable def firstBitTrajectory (w : List Bool) (t : ℝ) : Fin 1 → ℝ :=
  fun _ => (firstBitParams w 0 : ℝ) +
    ((1 / 2 : ℝ) - (firstBitParams w 0 : ℝ)) * Real.exp (-t)

/-- Uniqueness of trajectories for the 1D linear relaxation ODE `x'(t) = u₀ - x(t)`. -/
private theorem eq_linearRelax_of_isODETrajectory (k : ℕ) (u : Fin 1 → ℚ)
    {x₀ : Fin 1 → ℝ} {γ : ℝ → (Fin 1 → ℝ)}
    (hγ : IsODETrajectory (evalField (firstBitField k) u) x₀ γ) {t : ℝ} (ht : 0 ≤ t) :
    γ t 0 - (u 0 : ℝ) = (x₀ 0 - (u 0 : ℝ)) * Real.exp (-t) := by
  let g : ℝ → ℝ := fun s => Real.exp s * (γ s 0 - (u 0 : ℝ))
  have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := by
    intro s hs
    have hγ0 : HasDerivAt (fun r => γ r 0) ((u 0 : ℝ) - γ s 0) s := by
      have hpi := (hasDerivAt_pi_iff.mp (hγ.deriv s hs)) 0
      rwa [evalField_firstBitField] at hpi
    have hsub : HasDerivAt (fun r => γ r 0 - (u 0 : ℝ)) ((u 0 : ℝ) - γ s 0) s :=
      hγ0.sub_const _
    have hprod := (Real.hasDerivAt_exp s).mul hsub
    have hzero : Real.exp s * (γ s 0 - (u 0 : ℝ)) + Real.exp s * ((u 0 : ℝ) - γ s 0) = 0 := by
      ring
    rw [hzero] at hprod
    exact hprod.hasDerivWithinAt
  have hconst := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun s hs => (hg_deriv s hs).differentiableWithinAt)
    (fun s hs => by
      have hu := uniqueDiffOn_Ici (0 : ℝ) s hs
      rw [(hg_deriv s hs).hasFDerivWithinAt.fderivWithin hu]
      simp)
    ht Set.self_mem_Ici
  have heq : Real.exp t * (γ t 0 - (u 0 : ℝ)) = x₀ 0 - (u 0 : ℝ) := by
    simpa [g, hγ.init, Real.exp_zero] using hconst
  calc
    γ t 0 - (u 0 : ℝ) = Real.exp (-t) * (Real.exp t * (γ t 0 - (u 0 : ℝ))) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = (x₀ 0 - (u 0 : ℝ)) * Real.exp (-t) := by rw [heq, mul_comm]

/-- Closed-form trajectory `firstBitTrajectory w` solves `firstBitField`. -/
private theorem isODETrajectory_firstBit (w : List Bool) :
    IsODETrajectory (evalField (firstBitField 1) (firstBitParams w))
      (fun i => (firstBitInit w i : ℝ)) (firstBitTrajectory w) where
  init := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    simp only [firstBitTrajectory, firstBitInit, neg_zero, Real.exp_zero, mul_one, add_sub_cancel]
    norm_num
  deriv t _ := by
    rw [hasDerivAt_pi_iff]
    intro i
    rw [Fin.fin_one_eq_zero i, evalField_firstBitField]
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [Function.comp_def, mul_neg_one] using
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have hmul := hexp.const_mul ((1 / 2 : ℝ) - (firstBitParams w 0 : ℝ))
    have hadd := hmul.const_add (firstBitParams w 0 : ℝ)
    exact hadd.congr_deriv (by simp only [firstBitTrajectory]; ring)

/-- The unit closed ball around `firstBitAttractor w` is a forward-invariant exponentially
attracting region for `firstBitField`. -/
private theorem attracts_firstBit (w : List Bool) :
    AttractsExponentiallyOn (evalField (firstBitField 1) (firstBitParams w))
      (Metric.closedBall (firstBitAttractor w) 1) (firstBitAttractor w) where
  attractor_mem := Metric.mem_closedBall_self zero_le_one
  fixedPoint := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    simp [evalField_firstBitField, firstBitAttractor]
  forwardInvariant x₀ hx₀ γ hγ t ht := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx₀ ⊢
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Fin.fin_one_eq_zero i]
    have huniq := eq_linearRelax_of_isODETrajectory 1 (firstBitParams w) hγ ht
    have hinit : |x₀ 0 - (firstBitParams w 0 : ℝ)| ≤ 1 := by
      have h := (pi_norm_le_iff_of_nonneg zero_le_one).mp hx₀ 0
      simpa [firstBitAttractor] using h
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp only [Pi.sub_apply, firstBitAttractor, Real.norm_eq_abs, huniq, abs_mul,
      abs_of_pos (Real.exp_pos (-t))]
    nlinarith [Real.exp_pos (-t)]
  exponential x₀ _ γ hγ := by
    refine ⟨|x₀ 0 - (firstBitParams w 0 : ℝ)|, 1, abs_nonneg _, zero_lt_one, fun t ht => ?_⟩
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
    intro i
    rw [Fin.fin_one_eq_zero i]
    have huniq := eq_linearRelax_of_isODETrajectory 1 (firstBitParams w) hγ ht
    simp only [Pi.sub_apply, firstBitAttractor, Real.norm_eq_abs, huniq, abs_mul,
      abs_of_pos (Real.exp_pos (-t)), neg_one_mul, le_refl]

/-- The Jacobian of `firstBitField` at any point is the 1×1 matrix `[-1]`. -/
private theorem jacobianMatrix_firstBitField (k : ℕ) (u : Fin 1 → ℚ) (x : Fin 1 → ℝ) :
    jacobianMatrix (evalField (firstBitField k) u) x =
      Matrix.diagonal (fun _ : Fin 1 => (-1 : ℝ)) := by
  let L : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ => -(ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1))
  have hfd : HasFDerivAt (evalField (firstBitField k) u) L x := by
    rw [hasFDerivAt_pi]
    intro i
    rw [Fin.fin_one_eq_zero i]
    have hfn : (fun y : Fin 1 → ℝ => evalField (firstBitField k) u y 0) =
        fun y => (u 0 : ℝ) - y 0 := funext fun y => evalField_firstBitField k u y
    rw [hfn]
    have hsub := (hasFDerivAt_const (u 0 : ℝ) x).sub
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).hasFDerivAt
    exact hsub.congr_fderiv (by simp)
  ext i j
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, jacobianMatrix_apply, hfd.fderiv]
  simp [L]

/-- Complete `ac0Discipline` continuous-time system deciding `firstBitLang` in logarithmic
normalized halting time (`≤ log 2`). -/
noncomputable def firstBitSystem : ContinuousTimeSystem encBits ac0Discipline Bool where
  shape := fun _ => 1
  dim := fun _ => 1
  dim_pos := fun _ => zero_lt_one
  dim_poly := by fun_prop
  paramDim := fun _ => 1
  paramDim_poly := by fun_prop
  params := firstBitParams
  field := firstBitField
  elementary := isElementaryFamily_firstBitField
  shape_uniform := bitComputableIn_AC0_of_head encUnary (fun _ => 1) (fun _ _ _ => rfl)
  params_uniform := bitComputableIn_AC0_of_head encRatList
    (fun w => List.ofFn (firstBitParams w)) fun w₁ w₂ h => by
      simp [firstBitParams, h]
  field_uniform := bitComputableIn_AC0_const_unary encFieldSpec ⟨1, 1, firstBitField 1⟩
  formula_depth := ⟨2, fun _ i => by
    rw [Fin.fin_one_eq_zero i]
    simp [ac0Discipline, firstBitField, VectorFieldExpr.sub, VectorFieldExpr.depth]⟩
  init := firstBitInit
  init_uniform := (bitComputableIn_AC0_of_head encRatList
    (fun w => List.ofFn (firstBitInit w)) (fun _ _ _ => rfl)).of_ac0_to_nc1.of_nc1_to_nc
  attractor := firstBitAttractor
  region := fun w => Metric.closedBall (firstBitAttractor w) 1
  init_mem_region w := by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Fin.fin_one_eq_zero i]
    simp only [Pi.sub_apply, firstBitInit, firstBitAttractor, firstBitParams, Real.norm_eq_abs]
    cases w.headD false <;> norm_num
  attracts := attracts_firstBit
  precision := fun _ => 1 / 4
  precision_pos := fun _ => by norm_num
  trajectory := firstBitTrajectory
  isTrajectory := isODETrajectory_firstBit
  readout := fun _ x => decide (1 / 2 ≤ x 0)
  ref := [true]
  refStable := by
    rw [jacobianMatrix_firstBitField]
    exact isHurwitzStable_diagonal zero_lt_one fun _ => by norm_num

/-- The reference characteristic time of `firstBitSystem` is `1`. -/
theorem firstBitSystem_refCharacteristicTime :
    firstBitSystem.refCharacteristicTime = 1 := by
  rw [ContinuousTimeSystem.refCharacteristicTime]
  have hjac : jacobianMatrix
      (evalField (firstBitSystem.field (firstBitSystem.shape firstBitSystem.ref))
        (firstBitSystem.params firstBitSystem.ref))
      (firstBitSystem.attractor firstBitSystem.ref) =
      Matrix.diagonal (fun _ : Fin 1 => (-1 : ℝ)) :=
    jacobianMatrix_firstBitField 1 (firstBitParams [true]) (firstBitAttractor [true])
  have hcongr :
      characteristicTime
        (jacobianMatrix
          (evalField (firstBitSystem.field (firstBitSystem.shape firstBitSystem.ref))
            (firstBitSystem.params firstBitSystem.ref))
          (firstBitSystem.attractor firstBitSystem.ref))
        firstBitSystem.refStable =
      characteristicTime (Matrix.diagonal (fun _ : Fin 1 => (-1 : ℝ)))
        (isHurwitzStable_diagonal zero_lt_one fun _ => by norm_num) := by
    congr 1
  rw [hcongr, characteristicTime_fin_one, inv_one]

/-- **`firstBitLang ∈ CLOGAC0 encBits`**: the concrete 1D relaxation flow witnesses non-vacuity
and input-reading membership in the §7 `AC⁰`-uniform logarithmic class. -/
theorem firstBitLang_mem_CLOGAC0 : firstBitLang ∈ CLOGAC0 encBits := by
  refine ⟨firstBitSystem, 1, 0, zero_le_one, le_rfl, ?_, ?_⟩
  · intro w
    dsimp only [ContinuousTimeSystem.haltingRegion, firstBitSystem]
    intro x hx
    have hx' : x ∈ Metric.closedBall (firstBitAttractor w) (1 / 4) := hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx'
    have hx0 := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp hx' 0
    simp only [Pi.sub_apply, firstBitAttractor, firstBitParams, Real.norm_eq_abs, abs_le] at hx0
    have hind : indicator firstBitLang w = w.headD false := by
      simp [indicator, firstBitLang]
    rw [hind]
    cases hb : w.headD false
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero, sub_zero] at hx0
      exact decide_eq_false (by linarith)
    · simp only [hb, ↓reduceIte, Rat.cast_one] at hx0
      exact decide_eq_true (by linarith)
  · intro w
    rw [ContinuousTimeSystem.normalizedHaltingTime, firstBitSystem_refCharacteristicTime, div_one,
      one_mul, add_zero]
    have hlog2 : Real.log 2 ≤ Real.log (((encBits w).length : ℝ) + 2) := by
      refine Real.log_le_log zero_lt_two ?_
      have hnn : (0 : ℝ) ≤ ((encBits w).length : ℝ) := Nat.cast_nonneg _
      linarith
    refine (haltingTime_le_of_entersAndStays (T := Real.log 2) ?_).trans hlog2
    refine ⟨Real.log_nonneg one_le_two, fun t ht => ?_⟩
    change firstBitTrajectory w t ∈ Metric.closedBall (firstBitAttractor w) (1 / 4)
    rw [Metric.mem_closedBall, dist_eq_norm,
      pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    intro i
    rw [Fin.fin_one_eq_zero i]
    simp only [Pi.sub_apply, firstBitTrajectory, firstBitAttractor, firstBitParams,
      add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
    have hcoef : |(1 / 2 : ℝ) - ((if w.headD false = true then 1 else 0 : ℚ) : ℝ)| = 1 / 2 := by
      cases w.headD false <;> norm_num
    have hexp : Real.exp (-t) ≤ 1 / 2 := by
      rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      have h2 : (2 : ℝ) ≤ Real.exp t := by
        rw [← Real.exp_log zero_lt_two]
        exact Real.exp_le_exp.mpr ht
      exact inv_anti₀ zero_lt_two h2
    rw [hcoef]
    linarith

/-- **`firstBitLang ∈ CLOG encBits`**. -/
theorem firstBitLang_mem_CLOG : firstBitLang ∈ CLOG encBits :=
  CLOGAC0_subset_CLOG firstBitLang_mem_CLOGAC0

/-- **`firstBitLang ∈ CP encBits`**. -/
theorem firstBitLang_mem_CP : firstBitLang ∈ CP encBits :=
  CLOG_subset_CP firstBitLang_mem_CLOG

/-! ### Part 3: The paper's maximum-finding (`MAX`) flow and milestone hypotheses -/

/-- An instance of the integer maximum-finding problem (`MAX`): a list of at least two positive
integers with a unique maximum entry at `maxIdx`. -/
structure MaxInstance where
  /-- The input list of positive integers `c₀, ..., c_{m-1}`. -/
  entries : List ℤ
  /-- At least two entries (ensuring a non-degenerate simplex comparison). -/
  two_le_length : 2 ≤ entries.length
  /-- Every entry is strictly positive (ensuring negative radial Jacobian eigenvalue `-c_k < 0`). -/
  pos : ∀ i : Fin entries.length, 0 < entries[i]
  /-- Index of the unique maximum entry. -/
  maxIdx : Fin entries.length
  /-- Strict maximality of `entries[maxIdx]`. -/
  strict_max : ∀ j : Fin entries.length, j ≠ maxIdx → entries[j] < entries[maxIdx]

/-- Two `MaxInstance`s with equal entry lists are equal (the unique maximum index is determined). -/
theorem MaxInstance.ext_entries {a b : MaxInstance} (h : a.entries = b.entries) : a = b := by
  cases a with
  | mk ea h2a hpa ia hsa =>
    cases b with
    | mk eb h2b hpb ib hsb =>
      dsimp only at h
      subst h
      have hi : ia = ib := by
        by_contra hne
        have h1 := hsa ib (Ne.symm hne)
        have h2 := hsb ia hne
        omega
      subst hi
      rfl

/-- Binary encoding of `MaxInstance` using the general integer-list encoding `encIntList`. -/
@[expose] def encMaxInstance : MaxInstance ↪ List Bool where
  toFun a := encIntList a.entries
  inj' _ _ h := MaxInstance.ext_entries (encIntList.injective h)

/-- The target function of `MAX`: return the index `a.maxIdx.val` of the unique maximum entry. -/
@[expose] def maxIndexFun (a : MaxInstance) : ℕ :=
  a.maxIdx.val

/-- Rational parameters extracted from a `MaxInstance`. -/
@[expose] def maxParams (a : MaxInstance) : Fin a.entries.length → ℚ :=
  fun i => (a.entries[i] : ℚ)

/-- The open standard `(m - 1)`-simplex `{x ∈ ℝ^m | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}`. -/
@[expose] def openSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}

/-- The simplex replicator / gradient vector field for `MAX` ([BenHurSiegelmannFishman2002]):
for `m ≥ 2`, `F_i(x; c) = x_i * (c_i - ∑_j c_j * x_j)`; for `m = 1`, `1 - x₀`. -/
@[expose] def maxVectorField (m : ℕ) : VectorFieldFormula m m :=
  if m = 1 then
    fun i => VectorFieldExpr.sub (.const 1) (.var i)
  else
    fun i => .mul (.var i) (.sub (.param i) (.sum m fun j => .mul (.param j) (.var j)))

/-- Evaluation formula for `maxVectorField m` when `2 ≤ m`. -/
theorem evalField_maxVectorField {m : ℕ} (hm : 2 ≤ m) (c : Fin m → ℚ) (x : Fin m → ℝ)
    (i : Fin m) :
    evalField (maxVectorField m) c x i = x i * ((c i : ℝ) - ∑ j : Fin m, (c j : ℝ) * x j) := by
  have hne : m ≠ 1 := by omega
  simp [evalField, maxVectorField, hne, VectorFieldExpr.eval]

/-- `maxVectorField` has constant `AC⁰` unbounded-sum algebraic depth (`≤ 5`). -/
theorem hasFormulaDepth_ac0_maxVectorField :
    ac0Discipline.HasFormulaDepth maxVectorField := by
  refine ⟨5, fun m i => ?_⟩
  simp only [ac0Discipline, Bool.false_eq_true, ↓reduceIte, mul_one]
  by_cases h1 : m = 1
  · simp [maxVectorField, h1, VectorFieldExpr.sub, VectorFieldExpr.depth]
  · simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.sub, VectorFieldExpr.depth,
      max_self, zero_add]
    have hsup : Finset.univ.sup (fun _ : Fin m => (1 : ℕ)) ≤ 1 :=
      Finset.sup_le fun _ _ => le_rfl
    have h3 : Finset.univ.sup (fun _ : Fin m => (1 : ℕ)) + 1 + 1 ≤ 3 := by omega
    exact Nat.succ_le_succ (max_le (Nat.zero_le _)
      (Nat.succ_le_succ (max_le (Nat.zero_le _) h3)))

private theorem maxVectorField_totalDegree (m : ℕ) (i : Fin m) :
    (maxVectorField m i).toMvPolynomial.totalDegree ≤ 3 := by
  by_cases h1 : m = 1
  · simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.toMvPolynomial_sub,
      VectorFieldExpr.toMvPolynomial]
    total_degree
  · simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.toMvPolynomial,
      VectorFieldExpr.toMvPolynomial_sub]
    total_degree

private theorem maxVectorField_coeff_abs_le (m : ℕ) (i : Fin m) (s : (Fin m ⊕ Fin m) →₀ ℕ) :
    |(maxVectorField m i).toMvPolynomial.coeff s| ≤ 1 := by
  by_cases h1 : m = 1
  · simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.toMvPolynomial_sub,
      VectorFieldExpr.toMvPolynomial]
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_X]
    split_ifs <;> norm_num
  · simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.toMvPolynomial,
      VectorFieldExpr.toMvPolynomial_sub, mul_sub, Finset.mul_sum]
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_sum]
    have hterm1 : (MvPolynomial.X (R := ℚ) (Sum.inl i) * MvPolynomial.X (Sum.inr i)).coeff s =
        if Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 = s then 1 else 0 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        MvPolynomial.coeff_monomial]
    have hterm2 (j : Fin m) :
        (MvPolynomial.X (R := ℚ) (Sum.inl i) *
          (MvPolynomial.X (Sum.inr j) * MvPolynomial.X (Sum.inl j))).coeff s =
        if Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 +
            Finsupp.single (Sum.inl j) 1 = s then 1 else 0 := by
      rw [← mul_assoc, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
        MvPolynomial.coeff_monomial]
    simp_rw [hterm1, hterm2]
    by_cases hA : Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 = s
    · have hB : ∀ j : Fin m,
          Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 +
            Finsupp.single (Sum.inl j) 1 ≠ s := by
        intro j heq
        have hsum := congrArg (fun f : (Fin m ⊕ Fin m) →₀ ℕ => f.sum fun _ e => e)
          (heq.trans hA.symm)
        repeat rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hsum
        simp only [Finsupp.sum_single_index] at hsum
        omega
      simp only [hA, ↓reduceIte, hB, Finset.sum_const_zero, sub_zero, abs_one, le_refl]
    · simp only [hA, ↓reduceIte, zero_sub, abs_neg]
      by_cases hEx : ∃ j : Fin m,
          Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 +
            Finsupp.single (Sum.inl j) 1 = s
      · obtain ⟨j₀, hj₀⟩ := hEx
        have huniq : ∀ j : Fin m,
            Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 +
              Finsupp.single (Sum.inl j) 1 = s → j = j₀ := by
          intro j hj
          have h := congrArg (fun f : (Fin m ⊕ Fin m) →₀ ℕ => f (Sum.inr j)) (hj.trans hj₀.symm)
          simp only [Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
            zero_add, add_zero, Sum.inr.injEq] at h
          by_contra hne
          rw [ite_eq_right (Ne.symm hne)] at h
          exact one_ne_zero h
        have hsum : (∑ j : Fin m,
            if Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 +
              Finsupp.single (Sum.inl j) 1 = s then (1 : ℚ) else 0) = 1 := by
          rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ j₀)
            (fun j _ hjne => ite_eq_right fun h => hjne (huniq j h))]
          simp [hj₀]
        rw [hsum, abs_one]
      · push Not at hEx
        simp [hEx]

private theorem maxVectorField_noParamMultiplier_eval_half {m : ℕ} (i : Fin m) :
    MvPolynomial.eval₂ MvPolynomial.C
      (Sum.elim (fun a => MvPolynomial.C (Pi.single i (1 / 2 : ℚ) a)) MvPolynomial.X)
      ((MvPolynomial.X (R := ℚ) (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin m) ℚ) *
        (MvPolynomial.X (Sum.inr i) -
          ∑ r : Fin m, MvPolynomial.X (Sum.inr r) * MvPolynomial.X (Sum.inl r))) =
    MvPolynomial.C (1 / 4 : ℚ) * MvPolynomial.X i := by
  rw [sub_eq_add_neg, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_neg,
    MvPolynomial.eval₂_sum]
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Sum.elim_inl, Sum.elim_inr,
    Pi.single_eq_same]
  have hsum : (∑ r : Fin m, MvPolynomial.X r * MvPolynomial.C (Pi.single i (1 / 2 : ℚ) r)) =
      MvPolynomial.X i * MvPolynomial.C (1 / 2 : ℚ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hri
      simp [Pi.single_eq_of_ne hri]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hsum]
  have hhalf : (1 : MvPolynomial (Fin m) ℚ) - MvPolynomial.C (1 / 2 : ℚ) =
      MvPolynomial.C (1 / 2 : ℚ) := by
    rw [← map_one MvPolynomial.C, ← map_sub]
    norm_num
  have hq : MvPolynomial.C (σ := Fin m) (1 / 2 : ℚ) * MvPolynomial.C (1 / 2 : ℚ) =
      MvPolynomial.C (1 / 4 : ℚ) := by
    rw [← map_mul]
    norm_num
  calc
    MvPolynomial.C (1 / 2 : ℚ) * (MvPolynomial.X i + -(MvPolynomial.X i * MvPolynomial.C (1 / 2)))
      = MvPolynomial.C (1 / 2 : ℚ) * (MvPolynomial.X i * (1 - MvPolynomial.C (1 / 2 : ℚ))) := by
          ring
    _ = (MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.C (1 / 2 : ℚ)) * MvPolynomial.X i := by
          rw [hhalf]
          ring
    _ = MvPolynomial.C (1 / 4 : ℚ) * MvPolynomial.X i := by rw [hq]

private theorem maxVectorField_noParamMultiplier_eval_pair {m : ℕ} {i j : Fin m} (hji : j ≠ i) :
    MvPolynomial.eval₂ MvPolynomial.C
      (Sum.elim
        (fun a => MvPolynomial.C
          ((Pi.single (M := fun _ => ℚ) i 1 + Pi.single (M := fun _ => ℚ) j 1) a))
        MvPolynomial.X)
      ((MvPolynomial.X (R := ℚ) (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin m) ℚ) *
        (MvPolynomial.X (Sum.inr i) -
          ∑ r : Fin m, MvPolynomial.X (Sum.inr r) * MvPolynomial.X (Sum.inl r))) =
    MvPolynomial.C (-1 : ℚ) * MvPolynomial.X j := by
  rw [sub_eq_add_neg, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_neg,
    MvPolynomial.eval₂_sum]
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Sum.elim_inl, Sum.elim_inr,
    Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hji.symm, add_zero, map_one, one_mul]
  have hsum : (∑ r : Fin m, MvPolynomial.X r *
      MvPolynomial.C
        (Pi.single (M := fun _ => ℚ) i (1 : ℚ) r + Pi.single (M := fun _ => ℚ) j (1 : ℚ) r)) =
      MvPolynomial.X i + MvPolynomial.X j := by
    have hsplit (r : Fin m) :
        MvPolynomial.X r * MvPolynomial.C
          (Pi.single (M := fun _ => ℚ) i (1 : ℚ) r + Pi.single (M := fun _ => ℚ) j 1 r) =
        MvPolynomial.X r * MvPolynomial.C (Pi.single (M := fun _ => ℚ) i (1 : ℚ) r) +
          MvPolynomial.X r * MvPolynomial.C (Pi.single (M := fun _ => ℚ) j (1 : ℚ) r) := by
      rw [map_add, mul_add]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hs₁ : (∑ r : Fin m, MvPolynomial.X r * MvPolynomial.C (Pi.single i (1 : ℚ) r)) =
        MvPolynomial.X i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri
        simp [Pi.single_eq_of_ne hri]
      · intro h
        exact absurd (Finset.mem_univ i) h
    have hs₂ : (∑ r : Fin m, MvPolynomial.X r * MvPolynomial.C (Pi.single j (1 : ℚ) r)) =
        MvPolynomial.X j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hrj
        simp [Pi.single_eq_of_ne hrj]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [hs₁, hs₂]
  rw [hsum, map_neg, map_one]
  ring

private theorem maxVectorField_noParamMultiplier (m : ℕ) (i : Fin m) :
    NoParamMultiplier (maxVectorField m i).toMvPolynomial := by
  by_cases h0 : m = 0
  · subst h0
    exact Fin.elim0 i
  · by_cases h1 : m = 1
    · simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.toMvPolynomial_sub,
        VectorFieldExpr.toMvPolynomial]
      refine noParamMultiplier_of_eval_state_eq_C (fun _ => 0) one_ne_zero ?_
      rw [sub_eq_add_neg, MvPolynomial.eval₂_add, MvPolynomial.eval₂_neg, MvPolynomial.eval₂_C,
        MvPolynomial.eval₂_X]
      simp
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨j, hji⟩ : ∃ j : Fin m, j ≠ i := by
        by_cases hi0 : i.val = 0
        · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
          have hv := congrArg Fin.val h
          dsimp only at hv
          omega
        · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
          have hv := congrArg Fin.val h
          dsimp only at hv
          omega
      simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.toMvPolynomial,
        VectorFieldExpr.toMvPolynomial_sub]
      exact noParamMultiplier_of_two_distinct_params hji.symm
        (Pi.single i (1 / 2)) (Pi.single i 1 + Pi.single j 1)
        (c₁ := 1 / 4) (c₂ := -1) (by norm_num) (by norm_num)
        (maxVectorField_noParamMultiplier_eval_half i)
        (maxVectorField_noParamMultiplier_eval_pair hji)

/-- **`maxVectorField` satisfies the elementary-formula restriction `IsElementaryFamily`** across
all dimensions `m`: constants lie in `{1}`, total degree is at most `3`, every monomial
coefficient has absolute value at most `1`, and `NoParamMultiplier` holds on every coordinate. -/
theorem isElementaryFamily_maxVectorField : IsElementaryFamily maxVectorField where
  exists_constSet := ⟨{1}, fun m i => by
    by_cases h1 : m = 1
    · simp [maxVectorField, h1, VectorFieldExpr.consts]
    · simp only [maxVectorField, h1, ↓reduceIte, VectorFieldExpr.sub, VectorFieldExpr.consts,
        Finset.empty_union, Finset.union_empty]
      intro x hx
      simp at hx⟩
  exists_degBound := ⟨3, maxVectorField_totalDegree⟩
  exists_coeffBound := ⟨1, zero_le_one, maxVectorField_coeff_abs_le⟩
  noParamMul := maxVectorField_noParamMultiplier

/-- Closed-form softmax trajectory `x_i(t) = exp (c_i * t) / ∑_j exp (c_j * t)` for the `MAX`
replicator ODE starting from the uniform simplex center `(1 / m, ..., 1 / m)`. -/
noncomputable def maxTrajectory {m : ℕ} (c : Fin m → ℚ) (t : ℝ) (i : Fin m) : ℝ :=
  Real.exp ((c i : ℝ) * t) / ∑ j : Fin m, Real.exp ((c j : ℝ) * t)

private theorem sum_exp_pos {m : ℕ} (hm : 0 < m) (c : Fin m → ℚ) (t : ℝ) :
    0 < ∑ j : Fin m, Real.exp ((c j : ℝ) * t) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- At `t = 0`, `maxTrajectory c 0` is the uniform point `(1 / m, ..., 1 / m)`. -/
theorem maxTrajectory_zero {m : ℕ} (c : Fin m → ℚ) (i : Fin m) :
    maxTrajectory c 0 i = ((m : ℝ))⁻¹ := by
  simp [maxTrajectory, Real.exp_zero]

/-- For every `t : ℝ`, `maxTrajectory c t` lies in the open standard simplex `openSimplex m`. -/
theorem maxTrajectory_mem_openSimplex {m : ℕ} (hm : 0 < m) (c : Fin m → ℚ) (t : ℝ) :
    maxTrajectory c t ∈ openSimplex m := by
  have hden := sum_exp_pos hm c t
  refine ⟨fun i => div_pos (Real.exp_pos _) hden, ?_⟩
  simp only [maxTrajectory, ← Finset.sum_div]
  exact div_self hden.ne'

/-- **`maxTrajectory c` solves the `MAX` replicator ODE** for every `2 ≤ m`. -/
theorem isODETrajectory_maxTrajectory {m : ℕ} (hm : 2 ≤ m) (c : Fin m → ℚ) :
    IsODETrajectory (evalField (maxVectorField m) c) (fun _ => ((m : ℝ))⁻¹)
      (maxTrajectory c) where
  init := funext fun i => maxTrajectory_zero c i
  deriv t _ := by
    rw [hasDerivAt_pi_iff]
    intro i
    rw [evalField_maxVectorField hm]
    have hden_pos : 0 < ∑ j : Fin m, Real.exp ((c j : ℝ) * t) :=
      sum_exp_pos (by omega) c t
    have hexp (j : Fin m) :
        HasDerivAt (fun s : ℝ => Real.exp ((c j : ℝ) * s))
          (Real.exp ((c j : ℝ) * t) * (c j : ℝ)) t := by
      have hmul : HasDerivAt (fun s : ℝ => (c j : ℝ) * s) (c j : ℝ) t :=
        hasDerivAt_const_mul (c j : ℝ)
      simpa only [Function.comp_def] using (Real.hasDerivAt_exp ((c j : ℝ) * t)).comp t hmul
    have hsum_deriv :
        HasDerivAt (fun s : ℝ => ∑ j : Fin m, Real.exp ((c j : ℝ) * s))
          (∑ j : Fin m, Real.exp ((c j : ℝ) * t) * (c j : ℝ)) t :=
      HasDerivAt.fun_sum fun j _ => hexp j
    have hdiv := (hexp i).div hsum_deriv hden_pos.ne'
    refine hdiv.congr_deriv ?_
    simp only [maxTrajectory]
    set Z : ℝ := ∑ j : Fin m, Real.exp ((c j : ℝ) * t)
    have hZ : Z ≠ 0 := hden_pos.ne'
    have hcomm : ∑ j : Fin m, (c j : ℝ) * Real.exp ((c j : ℝ) * t) =
        ∑ j : Fin m, Real.exp ((c j : ℝ) * t) * (c j : ℝ) :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [mul_div_assoc', ← Finset.sum_div, hcomm]
    change (Real.exp ((c i : ℝ) * t) * (c i : ℝ) * Z -
        Real.exp ((c i : ℝ) * t) * ∑ j : Fin m, Real.exp ((c j : ℝ) * t) * (c j : ℝ)) / Z ^ 2 =
      Real.exp ((c i : ℝ) * t) / Z *
        ((c i : ℝ) - (∑ j : Fin m, Real.exp ((c j : ℝ) * t) * (c j : ℝ)) / Z)
    field_simp [hZ]

/-- **Exponential convergence of `maxTrajectory`**: when `k` is a unique maximum with integer gap
`c_j + 1 ≤ c_k` for all `j ≠ k`, `‖maxTrajectory c t - Pi.single k 1‖ ≤ m * exp (-t)`. -/
theorem maxTrajectory_norm_sub_le {m : ℕ} (c : Fin m → ℚ) (k : Fin m)
    (hgap : ∀ j : Fin m, j ≠ k → (c j : ℝ) + 1 ≤ (c k : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    ‖maxTrajectory c t - Pi.single k (1 : ℝ)‖ ≤ (m : ℝ) * Real.exp (-t) := by
  have hden_pos : 0 < ∑ j : Fin m, Real.exp ((c j : ℝ) * t) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨k, Finset.mem_univ k⟩
  have hterm_le (j : Fin m) (hjk : j ≠ k) :
      Real.exp ((c j : ℝ) * t) / ∑ r : Fin m, Real.exp ((c r : ℝ) * t) ≤ Real.exp (-t) := by
    have hk_le : Real.exp ((c k : ℝ) * t) ≤ ∑ r : Fin m, Real.exp ((c r : ℝ) * t) :=
      Finset.single_le_sum (f := fun r : Fin m => Real.exp ((c r : ℝ) * t))
        (fun r _ => (Real.exp_pos _).le) (Finset.mem_univ k)
    have h1 : Real.exp ((c j : ℝ) * t) / ∑ r : Fin m, Real.exp ((c r : ℝ) * t) ≤
        Real.exp ((c j : ℝ) * t) / Real.exp ((c k : ℝ) * t) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hk_le
    have h2 : Real.exp ((c j : ℝ) * t) / Real.exp ((c k : ℝ) * t) ≤ Real.exp (-t) := by
      rw [← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      have hg := hgap j hjk
      nlinarith
    exact h1.trans h2
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg m) (Real.exp_pos _).le)]
  intro i
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  by_cases hik : i = k
  · subst hik
    simp only [Pi.single_eq_same]
    have hsum_one : ∑ r : Fin m, maxTrajectory c t r = 1 :=
      (maxTrajectory_mem_openSimplex (Nat.pos_of_ne_zero (by have := i.isLt; omega)) c t).2
    have hle1 : maxTrajectory c t i ≤ 1 := by
      rw [← hsum_one]
      exact Finset.single_le_sum (f := fun r : Fin m => maxTrajectory c t r)
        (fun r _ => (div_pos (Real.exp_pos _) hden_pos).le) (Finset.mem_univ i)
    rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
    have hcompl : 1 - maxTrajectory c t i =
        ∑ r ∈ Finset.univ.erase i, maxTrajectory c t r := by
      have h := Finset.add_sum_erase Finset.univ (fun r => maxTrajectory c t r) (Finset.mem_univ i)
      linarith
    rw [hcompl]
    calc
      ∑ r ∈ Finset.univ.erase i, maxTrajectory c t r
        ≤ ∑ _r ∈ Finset.univ.erase i, Real.exp (-t) :=
          Finset.sum_le_sum fun r hr => hterm_le r (Finset.ne_of_mem_erase hr)
      _ = ((Finset.univ.erase i).card : ℝ) * Real.exp (-t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * Real.exp (-t) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have hcard : (Finset.univ.erase i).card ≤ m := by
            calc
              (Finset.univ.erase i).card ≤ (Finset.univ : Finset (Fin m)).card :=
                Finset.card_le_card (Finset.erase_subset _ _)
              _ = m := Fintype.card_fin m
          exact_mod_cast hcard
  · simp only [Pi.single_eq_of_ne hik, sub_zero]
    have hpos_i : 0 < maxTrajectory c t i := div_pos (Real.exp_pos _) hden_pos
    rw [abs_of_pos hpos_i]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      have : 1 ≤ m := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by have := i.isLt; omega))
      exact_mod_cast this
    calc
      maxTrajectory c t i ≤ Real.exp (-t) := hterm_le i hik
      _ = 1 * Real.exp (-t) := (one_mul _).symm
      _ ≤ (m : ℝ) * Real.exp (-t) := mul_le_mul_of_nonneg_right hm1 (Real.exp_pos _).le

/-- **Logarithmic upper bound on the `MAX` halting time**: `maxTrajectory c` enters and stays in
`Metric.closedBall (Pi.single k 1) (1 / 4)` within time `Real.log (4 * m)`. -/
theorem haltingTime_maxTrajectory_le {m : ℕ} (hm : 1 ≤ m) (c : Fin m → ℚ) (k : Fin m)
    (hgap : ∀ j : Fin m, j ≠ k → (c j : ℝ) + 1 ≤ (c k : ℝ)) :
    haltingTime (maxTrajectory c) (Metric.closedBall (Pi.single k (1 : ℝ)) (1 / 4)) ≤
      Real.log (4 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1 : (1 : ℝ) ≤ 4 * (m : ℝ) := by cast_linarith [hm]
  have hentry := entersAndStays_closedBall_of_exp_bound (C := (m : ℝ)) (α := 1) (ε := 1 / 4)
    hm_pos.le zero_lt_one (by norm_num) (fun t ht => by
      simpa only [neg_one_mul] using maxTrajectory_norm_sub_le c k hgap ht)
  have hmax_eq : max (0 : ℝ) (Real.log ((m : ℝ) / (1 / 4)) / 1) = Real.log (4 * (m : ℝ)) := by
    rw [div_one, show (m : ℝ) / (1 / 4) = 4 * (m : ℝ) by ring]
    exact max_eq_right (Real.log_nonneg h1)
  rw [hmax_eq] at hentry
  exact haltingTime_le_of_entersAndStays hentry

/-- **Matching logarithmic lower bound on unit-gap `MAX` instances**: when `c_k = 2` and `c_j = 1`
for all `j ≠ k` (`m ≥ 3`), the halting time into `Metric.closedBall (Pi.single k 1) (1 / 4)` is at
least `Real.log (3 * (m - 1))`. -/
theorem le_haltingTime_maxTrajectory_unitGap {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    let c : Fin m → ℚ := fun j => if j = k then 2 else 1
    Real.log (3 * ((m : ℝ) - 1)) ≤
      haltingTime (maxTrajectory c) (Metric.closedBall (Pi.single k (1 : ℝ)) (1 / 4)) := by
  intro c
  have hgap : ∀ j : Fin m, j ≠ k → (c j : ℝ) + 1 ≤ (c k : ℝ) := fun j hjk => by
    simp only [c, hjk, ↓reduceIte, Rat.cast_one, Rat.cast_ofNat]
    norm_num
  have hne : {T : ℝ | EntersAndStays (maxTrajectory c)
      (Metric.closedBall (Pi.single k (1 : ℝ)) (1 / 4)) T}.Nonempty :=
    nonempty_entersAndStays_of_convergesExponentially
      ⟨(m : ℝ), 1, Nat.cast_nonneg m, zero_lt_one, fun t ht => by
        simpa only [neg_one_mul] using maxTrajectory_norm_sub_le c k hgap ht⟩
      (by norm_num)
  have hpos : (0 : ℝ) < 3 * ((m : ℝ) - 1) := by cast_linarith [hm]
  have hlt_all : ∀ t : ℝ, t < Real.log (3 * ((m : ℝ) - 1)) →
      t ≤ haltingTime (maxTrajectory c) (Metric.closedBall (Pi.single k (1 : ℝ)) (1 / 4)) := by
    intro t ht
    refine le_haltingTime_of_not_mem hne fun hmem => ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have hk_le := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp hmem k
    simp only [Pi.sub_apply, Pi.single_eq_same, Real.norm_eq_abs, abs_le] at hk_le
    have hsum : ∑ j : Fin m, Real.exp ((c j : ℝ) * t) =
        Real.exp (2 * t) + ((m : ℝ) - 1) * Real.exp t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hrest : ∑ j ∈ Finset.univ.erase k, Real.exp ((c j : ℝ) * t) =
          ((m : ℝ) - 1) * Real.exp t := by
        rw [Finset.sum_congr rfl (g := fun _ => Real.exp t)
            (fun j hj => by simp [c, Finset.ne_of_mem_erase hj]),
          Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_fin, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      simp [c, hrest]
    have hden_pos : 0 < Real.exp (2 * t) + ((m : ℝ) - 1) * Real.exp t := by
      rw [← hsum]
      exact sum_exp_pos (by omega) c t
    have hxk : maxTrajectory c t k =
        Real.exp (2 * t) / (Real.exp (2 * t) + ((m : ℝ) - 1) * Real.exp t) := by
      simp [maxTrajectory, c, hsum]
    have hge34 : (3 : ℝ) / 4 ≤
        Real.exp (2 * t) / (Real.exp (2 * t) + ((m : ℝ) - 1) * Real.exp t) := by
      linarith [hk_le.1, hxk]
    have hmul := (le_div_iff₀ hden_pos).mp hge34
    have h2t : Real.exp (2 * t) = Real.exp t * Real.exp t := by
      rw [← Real.exp_add, two_mul]
    have hexp_lt : Real.exp t < 3 * ((m : ℝ) - 1) := by
      rw [← Real.exp_log hpos]
      exact Real.exp_lt_exp.mpr ht
    nlinarith [h2t, hmul, hexp_lt, Real.exp_pos t]
  by_contra hlt
  push Not at hlt
  have h1 := hlt_all
    ((haltingTime (maxTrajectory c) (Metric.closedBall (Pi.single k (1 : ℝ)) (1 / 4)) +
      Real.log (3 * ((m : ℝ) - 1))) / 2)
    (by linarith)
  linarith

/-- Fixed 2-element reference instance `[1, 2]` (unique maximum at index `1`) for the `MAX` flow. -/
@[expose] def maxRefInstance : MaxInstance where
  entries := [1, 2]
  two_le_length := le_rfl
  pos i := by fin_cases i <;> decide
  maxIdx := 1
  strict_max j hj := by fin_cases j <;> simp_all

/-- The 2×2 Jacobian of the `MAX` vector field at the reference instance `[1, 2]` and attractor
`![0, 1]` is the lower-triangular matrix `![![-1, 0], ![-1, -2]]`. -/
theorem jacobianMatrix_maxRef :
    jacobianMatrix (evalField (maxVectorField 2) (maxParams maxRefInstance))
      (Pi.single (M := fun _ => ℝ) maxRefInstance.maxIdx (1 : ℝ)) =
    Matrix.of ![![(-1 : ℝ), 0], ![-1, -2]] := by
  let cRef : Fin 2 → ℚ := maxParams maxRefInstance
  let xStar : Fin 2 → ℝ := Pi.single (M := fun _ => ℝ) (1 : Fin 2) 1
  let L0 : (Fin 2 → ℝ) →L[ℝ] ℝ := -(ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2))
  let L1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    -(ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) -
      (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![L0, L1]
  have hc0 : (cRef 0 : ℝ) = 1 := by simp [cRef, maxParams, maxRefInstance]
  have hc1 : (cRef 1 : ℝ) = 2 := by simp [cRef, maxParams, maxRefInstance]
  have hfd : HasFDerivAt (evalField (maxVectorField 2) cRef) L xStar := by
    rw [hasFDerivAt_pi]
    intro i
    have hcoord (y : Fin 2 → ℝ) :
        evalField (maxVectorField 2) cRef y i = y i * ((cRef i : ℝ) - (y 0 + 2 * y 1)) := by
      rw [evalField_maxVectorField le_rfl, Fin.sum_univ_two, hc0, hc1, one_mul]
    let Llin : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2) +
        (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)
    have hlin : HasFDerivAt (fun y : Fin 2 → ℝ => y 0 + 2 * y 1) Llin xStar :=
      Llin.hasFDerivAt
    have hmul := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).hasFDerivAt.mul
      ((hasFDerivAt_const (cRef i : ℝ) xStar).sub hlin)
    have hfn : (fun y : Fin 2 → ℝ => evalField (maxVectorField 2) cRef y i) =
        fun y => y i * ((cRef i : ℝ) - (y 0 + 2 * y 1)) :=
      funext hcoord
    rw [hfn]
    refine hmul.congr_fderiv ?_
    ext v
    fin_cases i
    · simp [L0, Llin, xStar, hc0]
      ring
    · simp [L1, Llin, xStar, hc1]
      ring
  ext i j
  rw [jacobianMatrix_apply]
  change fderiv ℝ (evalField (maxVectorField 2) cRef) xStar (Pi.single j 1) i = _
  rw [hfd.fderiv]
  fin_cases i <;> fin_cases j <;> simp [L, L0, L1]

private theorem charpoly_maxRefJacobian :
    ((Matrix.of ![![(-1 : ℝ), 0], ![-1, -2]]).map (algebraMap ℝ ℂ)).charpoly =
      (Polynomial.X + 1) * (Polynomial.X + 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_one, map_zero,
    map_ofNat]
  ring

/-- The reference Jacobian of the `MAX` flow at `[1, 2]` is Hurwitz-stable. -/
theorem isHurwitzStable_maxRefJacobian :
    IsHurwitzStable
      (jacobianMatrix (evalField (maxVectorField 2) (maxParams maxRefInstance))
        (Pi.single (M := fun _ => ℝ) maxRefInstance.maxIdx (1 : ℝ))) := by
  rw [jacobianMatrix_maxRef]
  refine ⟨by decide, fun μ hμ => ?_⟩
  rw [charpoly_maxRefJacobian, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
    mul_eq_zero] at hμ
  rcases hμ with h1 | h2
  · have : μ = -1 := eq_neg_of_add_eq_zero_left h1
    rw [this]
    norm_num
  · have : μ = -2 := eq_neg_of_add_eq_zero_left h2
    rw [this]
    norm_num

/-- The reference characteristic time of the `MAX` flow at `[1, 2]` is `1`. -/
theorem characteristicTime_maxRefJacobian :
    characteristicTime
      (jacobianMatrix (evalField (maxVectorField 2) (maxParams maxRefInstance))
        (Pi.single (M := fun _ => ℝ) maxRefInstance.maxIdx (1 : ℝ)))
      isHurwitzStable_maxRefJacobian = 1 := by
  rw [characteristicTime_eq, spectralDecayRate_eq]
  have hset : eigenvalueNegReals
      (jacobianMatrix (evalField (maxVectorField 2) (maxParams maxRefInstance))
        (Pi.single (M := fun _ => ℝ) maxRefInstance.maxIdx (1 : ℝ))) = {1, 2} := by
    ext r
    rw [mem_eigenvalueNegReals_iff, jacobianMatrix_maxRef, charpoly_maxRefJacobian]
    simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat, mul_eq_zero, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨μ, h1 | h2, rfl⟩
      · left
        have : μ = -1 := eq_neg_of_add_eq_zero_left h1
        rw [this]
        norm_num
      · right
        have : μ = -2 := eq_neg_of_add_eq_zero_left h2
        rw [this]
        norm_num
    · rintro (rfl | rfl)
      · exact ⟨-1, Or.inl (by ring), by norm_num⟩
      · exact ⟨-2, Or.inr (by ring), by norm_num⟩
  have hmin : (eigenvalueNegReals
      (jacobianMatrix (evalField (maxVectorField 2) (maxParams maxRefInstance))
        (Pi.single (M := fun _ => ℝ) maxRefInstance.maxIdx (1 : ℝ)))).min'
      (eigenvalueNegReals_nonempty _ isHurwitzStable_maxRefJacobian.1) = 1 := by
    apply le_antisymm
    · exact Finset.min'_le _ 1 (by rw [hset]; simp)
    · rw [Finset.le_min'_iff]
      intro r hr
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> norm_num
  rw [hmin, inv_one]

/-- Readout map for `MAX`: returns the index of the first coordinate strictly exceeding `1 / 2`. -/
noncomputable def maxReadout (m : ℕ) (x : Fin m → ℝ) : ℕ :=
  (List.finRange m).findIdx fun i => decide (1 / 2 < x i)

/-- On the `1 / 4`-precision neighborhood of `Pi.single k 1`, `maxReadout m` recovers `k.val`. -/
theorem maxReadout_eq_of_mem_closedBall {m : ℕ} (k : Fin m) {x : Fin m → ℝ}
    (hx : x ∈ Metric.closedBall (Pi.single (M := fun _ => ℝ) k (1 : ℝ)) (1 / 4)) :
    maxReadout m x = k.val := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hcoord (i : Fin m) : |x i - Pi.single (M := fun _ => ℝ) k (1 : ℝ) i| ≤ 1 / 4 := by
    simpa [Real.norm_eq_abs] using
      (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp hx i
  have hk_true : decide (1 / 2 < x k) = true := by
    have hk := abs_le.mp (by simpa using hcoord k)
    exact decide_eq_true (by linarith)
  have hother (j : Fin m) (hjk : j ≠ k) : decide (1 / 2 < x j) = false := by
    have hj := abs_le.mp (by simpa [Pi.single_eq_of_ne hjk] using hcoord j)
    exact decide_eq_false (by linarith)
  unfold maxReadout
  rw [List.findIdx_eq (by simp [k.isLt])]
  refine ⟨by simpa using hk_true, fun j hj => ?_⟩
  have hjk : (List.finRange m)[j]'(by simp; omega) ≠ k := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [List.getElem_finRange, Fin.val_cast] at hval
    omega
  exact hother _ hjk

/-- **Remaining hypotheses for the full `MAX ∈ FCLOG` milestone**
([BenHurSiegelmannFishman2002], §§4 and 7):
the algebraic elementarity (`isElementaryFamily_maxVectorField`), `AC⁰` depth
(`hasFormulaDepth_ac0_maxVectorField`), closed-form trajectory (`isODETrajectory_maxTrajectory`),
`Θ(log m)` halting bounds (`haltingTime_maxTrajectory_le`, `le_haltingTime_maxTrajectory_unitGap`),
reference Jacobian (`characteristicTime_maxRefJacobian`), and readout correctness
(`maxReadout_eq_of_mem_closedBall`) are already proved above. Completing the unconditional
`MAX ∈ FCLOG` theorem requires compiling the uniform circuit families for `encMaxInstance` and
extending exponential convergence from `maxTrajectory` to arbitrary initial states in
`openSimplex`. -/
structure MaxFlowHypotheses (D : UniformityDiscipline) : Prop where
  /-- Uniform extraction of `a.entries.length` in `D.paramClass`. -/
  shape_uniform : BitComputableIn D.paramClass encMaxInstance encUnary (fun a => a.entries.length)
  /-- Uniform extraction of rational parameters `maxParams a` in `D.paramClass`. -/
  params_uniform : BitComputableIn D.paramClass encMaxInstance encRatList
    (fun a => List.ofFn (maxParams a))
  /-- Uniform generation of `maxVectorField (max m 1)` in `D.fieldClass`
  (agreeing with `maxVectorField m` for every valid instance size `m ≥ 1`). -/
  field_uniform : BitComputableIn D.fieldClass encUnary encFieldSpec
    (fun m => ⟨max m 1, max m 1, maxVectorField (max m 1)⟩)
  /-- Uniform `D.initClass` (`NC`) initialization of `(1 / m, ..., 1 / m)`. -/
  init_uniform : BitComputableIn D.initClass encMaxInstance encRatList
    (fun a => List.ofFn fun _ : Fin a.entries.length => ((a.entries.length : ℚ))⁻¹)
  /-- Full open-simplex forward invariance and exponential attraction to `Pi.single a.maxIdx 1`. -/
  attracts_simplex : ∀ a : MaxInstance,
    AttractsExponentiallyOn (evalField (maxVectorField a.entries.length) (maxParams a))
      (openSimplex a.entries.length) (Pi.single a.maxIdx (1 : ℝ))

private theorem length_le_length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  induction l with
  | nil => simp
  | cons a l ih => enc_len

private theorem max_attracts_cast (a : MaxInstance) {n : ℕ} (hn : n = a.entries.length)
    (hatt : AttractsExponentiallyOn (evalField (maxVectorField a.entries.length) (maxParams a))
      (openSimplex a.entries.length) (Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ))) :
    AttractsExponentiallyOn (evalField (maxVectorField n) (fun i => maxParams a (Fin.cast hn i)))
      {x | (fun i => x (Fin.cast hn.symm i)) ∈ openSimplex a.entries.length}
      (fun i => Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ) (Fin.cast hn i)) := by
  subst hn
  exact hatt

private theorem max_isTrajectory_cast (a : MaxInstance) {n : ℕ} (hn : n = a.entries.length) :
    IsODETrajectory (evalField (maxVectorField n) (fun i => maxParams a (Fin.cast hn i)))
      (fun _ => (((a.entries.length : ℚ)⁻¹ : ℚ) : ℝ))
      (fun t i => maxTrajectory (maxParams a) t (Fin.cast hn i)) := by
  subst hn
  simpa using isODETrajectory_maxTrajectory a.two_le_length (maxParams a)

private theorem max_readout_cast (a : MaxInstance) {n : ℕ} (hn : n = a.entries.length)
    (x : Fin n → ℝ)
    (hx : x ∈ Metric.closedBall
      (fun i : Fin n => Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ) (Fin.cast hn i)) (1 / 4)) :
    maxReadout n x = a.maxIdx.val := by
  subst hn
  exact maxReadout_eq_of_mem_closedBall a.maxIdx hx

private theorem max_haltingTime_cast (a : MaxInstance) {n : ℕ} (hn : n = a.entries.length) :
    haltingTime (fun t i => maxTrajectory (maxParams a) t (Fin.cast hn i))
      (Metric.closedBall
        (fun i : Fin n => Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ) (Fin.cast hn i))
        (1 / 4)) ≤
      Real.log (4 * (a.entries.length : ℝ)) := by
  subst hn
  refine haltingTime_maxTrajectory_le (by have := a.two_le_length; omega) (maxParams a) a.maxIdx ?_
  intro j hjk
  have hlt : a.entries[j] < a.entries[a.maxIdx] := a.strict_max j hjk
  have hle : a.entries[j] + 1 ≤ a.entries[a.maxIdx] := by omega
  have hcast : ((a.entries[j] : ℚ) : ℝ) + 1 ≤ ((a.entries[a.maxIdx] : ℚ) : ℝ) := by
    exact_mod_cast hle
  simpa [maxParams] using hcast

private theorem max_length_eq (a : MaxInstance) : max a.entries.length 1 = a.entries.length := by
  have := a.two_le_length
  exact max_eq_left (by omega)

/-- Assemble the `MAX` continuous-time system from `MaxFlowHypotheses ac0Discipline`. -/
private noncomputable def maxSystem (H : MaxFlowHypotheses ac0Discipline) :
    ContinuousTimeSystem encMaxInstance ac0Discipline ℕ where
  shape := fun a => a.entries.length
  dim := fun m => max m 1
  dim_pos := fun m => Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1)
  dim_poly := by
    refine PolynomiallyBounded.of_forall_le 1 1 fun m => ?_
    have : max m 1 ≤ m + 1 := max_le (Nat.le_succ m) (Nat.le_add_left 1 m)
    simp
  paramDim := fun m => max m 1
  paramDim_poly := by
    refine PolynomiallyBounded.of_forall_le 1 1 fun m => ?_
    have : max m 1 ≤ m + 1 := max_le (Nat.le_succ m) (Nat.le_add_left 1 m)
    simp
  params := fun a i => maxParams a (Fin.cast (max_length_eq a) i)
  field := fun m => maxVectorField (max m 1)
  elementary := {
    exists_constSet := by
      obtain ⟨C, hC⟩ := isElementaryFamily_maxVectorField.exists_constSet
      exact ⟨C, fun m i => hC (max m 1) i⟩
    exists_degBound := by
      obtain ⟨D, hD⟩ := isElementaryFamily_maxVectorField.exists_degBound
      exact ⟨D, fun m i => hD (max m 1) i⟩
    exists_coeffBound := by
      obtain ⟨B, hB, hc⟩ := isElementaryFamily_maxVectorField.exists_coeffBound
      exact ⟨B, hB, fun m i s => hc (max m 1) i s⟩
    noParamMul := fun m i => isElementaryFamily_maxVectorField.noParamMul (max m 1) i
  }
  shape_uniform := H.shape_uniform
  params_uniform := by
    have heq : (fun a : MaxInstance => List.ofFn fun i : Fin (max a.entries.length 1) =>
        maxParams a (Fin.cast (max_length_eq a) i)) = fun a => List.ofFn (maxParams a) := by
      funext a
      refine List.ext_getElem (by simp [max_length_eq a]) fun i h₁ h₂ => ?_
      simp
    rw [heq]
    exact H.params_uniform
  field_uniform := H.field_uniform
  formula_depth := by
    obtain ⟨c, hc⟩ := hasFormulaDepth_ac0_maxVectorField
    exact ⟨c, fun m i => hc (max m 1) i⟩
  init := fun a _ => ((a.entries.length : ℚ))⁻¹
  init_uniform := by
    have heq : (fun a : MaxInstance => List.ofFn fun _ : Fin (max a.entries.length 1) =>
        ((a.entries.length : ℚ))⁻¹) =
        fun a => List.ofFn fun _ : Fin a.entries.length => ((a.entries.length : ℚ))⁻¹ := by
      funext a
      refine List.ext_getElem (by simp [max_length_eq a]) fun i h₁ h₂ => ?_
      simp
    rw [heq]
    exact H.init_uniform
  attractor := fun a i =>
    Pi.single (M := fun _ => ℝ) a.maxIdx (1 : ℝ) (Fin.cast (max_length_eq a) i)
  region := fun a =>
    {x | (fun i : Fin a.entries.length => x (Fin.cast (max_length_eq a).symm i)) ∈
      openSimplex a.entries.length}
  init_mem_region := fun a => by
    have hpos : (0 : ℝ) < (a.entries.length : ℝ) := by
      have := a.two_le_length
      exact_mod_cast (by omega : 0 < a.entries.length)
    refine ⟨fun _ => by simpa using inv_pos.mpr hpos, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Rat.cast_inv, Rat.cast_natCast]
    exact mul_inv_cancel₀ hpos.ne'
  attracts := fun a => max_attracts_cast a (max_length_eq a) (H.attracts_simplex a)
  precision := fun _ => 1 / 4
  precision_pos := fun _ => by norm_num
  trajectory := fun a t i => maxTrajectory (maxParams a) t (Fin.cast (max_length_eq a) i)
  isTrajectory := fun a => max_isTrajectory_cast a (max_length_eq a)
  readout := fun m x => maxReadout (max m 1) x
  ref := maxRefInstance
  refStable := isHurwitzStable_maxRefJacobian

/-- **Conditional step toward `MAX ∈ FCLOG`** (not the unconditional MAX theorem, which remains
for a later milestone compiling the uniform circuits and proving general-initial-condition simplex
attraction): given `MaxFlowHypotheses ac0Discipline`, the maximum-finding function `maxIndexFun`
lies in `FCLOGAC0 encMaxInstance`. -/
theorem maxIndex_mem_FCLOGAC0_of_hypotheses (H : MaxFlowHypotheses ac0Discipline) :
    maxIndexFun ∈ FCLOGAC0 encMaxInstance := by
  let S := maxSystem H
  have htau : S.refCharacteristicTime = 1 := characteristicTime_maxRefJacobian
  refine ⟨S, 1, Real.log 4, zero_le_one, Real.log_nonneg (by norm_num), ?_, ?_⟩
  · intro a x hx
    exact max_readout_cast a (max_length_eq a) x hx
  · intro a
    rw [ContinuousTimeSystem.normalizedHaltingTime, htau, div_one, one_mul]
    have hhalt : S.haltingTimeAt a ≤ Real.log (4 * (a.entries.length : ℝ)) :=
      max_haltingTime_cast a (max_length_eq a)
    have hm_pos : (0 : ℝ) < (a.entries.length : ℝ) := by
      have := a.two_le_length
      exact_mod_cast (by omega : 0 < a.entries.length)
    have hlen : a.entries.length ≤ (encMaxInstance a).length :=
      length_le_length_encList encIntBin a.entries
    have hlog_le : Real.log (a.entries.length : ℝ) ≤
        Real.log (((encMaxInstance a).length : ℝ) + 2) := by
      refine Real.log_le_log hm_pos ?_
      cast_linarith [hlen]
    have hmul : Real.log (4 * (a.entries.length : ℝ)) =
        Real.log 4 + Real.log (a.entries.length : ℝ) :=
      Real.log_mul (by norm_num) hm_pos.ne'
    linarith

/-- **Conditional step toward `MAX ∈ FCLOG`**: combining `maxIndex_mem_FCLOGAC0_of_hypotheses`
with `FCLOGAC0_subset_FCLOG` places `maxIndexFun` in `FCLOG encMaxInstance`. -/
theorem maxIndex_mem_FCLOG_of_hypotheses (H : MaxFlowHypotheses ac0Discipline) :
    maxIndexFun ∈ FCLOG encMaxInstance :=
  FCLOGAC0_subset_FCLOG (maxIndex_mem_FCLOGAC0_of_hypotheses H)

end Cslib.Complexity.ContinuousTime
