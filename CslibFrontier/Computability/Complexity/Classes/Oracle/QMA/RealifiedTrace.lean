/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.A0PP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.UnitaryOracle
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.Trace
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Circuit.Quantum.AcceptOperator
import CslibFrontier.Computability.Circuit.Quantum.RealEncoding
import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Counting
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.Products
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.LinearAlgebra.CubeSum
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Shared realification, trace-of-powers, and `A₀PP^A` engine for unitary-oracle `QMA`

For any real-valued unitary oracle `U : UnitaryOracle` whose well-formed queries act as signed
computational-basis monomials (`|z⟩ ↦ (±1) |z'⟩`) determined by a length-preserving action
`qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool`, every `QMA^U` verifier is
simulated on one extra qubit by Aharonov's real translation
(`Cslib.Quantum.PhaseGateCode.realCodes`, [Aharonov][Aharonov2003]) while oracle queries remain
real and leave the encoding qubit untouched.

This module provides an **intermediate oracle-independent step** (not a standalone cited endpoint;
instantiated for concrete phase and permutation oracles in `A0PPContainment.lean` and
`Collapse.lean`), factoring the shared machinery for coherent permutation oracles
(`Cslib.Quantum.languageUnitaryOracle A`) and diagonal phase oracles
(`Cslib.Quantum.languagePhaseOracle A`):

1. Realification of unitary-oracle circuits (`toRealUCodes`, `realHadamardCount`,
   `realSimulates_toRealUCodes`) and signed Feynman path-sum expansion.
2. The positive realified acceptance operator `Cslib.Quantum.realAcceptOp` on `m + 1` witness
   qubits, preserving completeness on `realEncode ψ` and soundness on all complex unit witnesses.
3. The closed-path integer trace gap `Cslib.Quantum.realTraceGap` satisfying
   `Re Tr(Q_x^d) = realTraceGap / 2^{hd}` and `c^d ≤ Re Tr(Q_x^d) ≤ 2^{m + 1} s^d`.
4. `FP^A` path-loop certification, `GapPWithOracle A` membership of `realTraceGap`, and the
   conditional containment step `QMAWithUnitaryOracle_subset_A0PPWithOracle_of_realMonomial`
   (after [Vyalyi][Vyalyi2003], [Marriott and Watrous][MarriottWatrous2005], and
   [Aaronson and Kuperberg][AaronsonKuperberg2007]).

## Main definitions

* `Cslib.Quantum.realHadamardCount`: Hadamard count of a realified unitary-oracle circuit.
* `Cslib.Quantum.realAcceptOp`: positive realified acceptance operator on `m + 1` witness qubits.
* `Cslib.Quantum.realTraceGap`: closed-path integer trace gap `2^{hd} Re Tr(Q_x^d)`.

## Main results

* `Cslib.Quantum.isPositive_realAcceptOp`, `Cslib.Quantum.re_inner_realAcceptOp_realEncode`,
  `Cslib.Quantum.re_inner_realAcceptOp_le`: positivity, completeness, and soundness of
  `realAcceptOp`.
* `Cslib.Quantum.re_trace_realAcceptOp_pow`, `Cslib.Quantum.pow_mul_le_realTraceGap`,
  `Cslib.Quantum.realTraceGap_le`, `Cslib.Quantum.realTraceGap_nonneg`,
  `Cslib.Quantum.re_trace_realAcceptOp_pow_bounds`: trace-of-powers eigenvalue gap bounds.
* `Cslib.Complexity.realTraceGap_mem_GapPWithOracle`: `realTraceGap ∈ GapPWithOracle A`.
* `Cslib.Complexity.QMAWithUnitaryOracle_subset_A0PPWithOracle_of_realMonomial`:
  `QMA^U ⊆ A₀PP^A` for any `FP^A`-simulable real monomial unitary oracle `U`.

## References

* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007]
* [D. Aharonov, *A simple proof that Toffoli and Hadamard are quantum universal*][Aharonov2003]
* [C. Marriott, J. Watrous, *Quantum Arthur–Merlin games*][MarriottWatrous2005]
* [M. Vyalyi, *QMA = PP implies that PP contains PH*][Vyalyi2003], ECCC TR03-021
-/

public section

namespace Cslib.Quantum

open Finset Matrix Module Turing.MultiTapeTM

/-! ### Realification of unitary-oracle circuits against real-valued oracles -/

/-- Number of Hadamard gates in the realified circuit obtained from `codes`: each controlled phase
gate expands to two Hadamards, each elementary Hadamard contributes one, and classical gates and
oracle queries contribute none. -/
@[expose] def realHadamardCount : UnitaryOracleCircuit → ℕ
  | [] => 0
  | .gate (true, _) :: gs => realHadamardCount gs + 2
  | .gate (false, (true, _, _)) :: gs => realHadamardCount gs + 1
  | .gate (false, (false, _, _)) :: gs => realHadamardCount gs
  | .query _ :: gs => realHadamardCount gs

/-- A realified unitary-oracle instruction: either a real elementary gate (`Sum.inl`) or a
coherent unitary-oracle query (`Sum.inr`). -/
private abbrev RealUInst := GateCode ⊕ UnitaryOracleQueryCode

private abbrev encRealUInst : RealUInst ↪ List Bool :=
  encSum encGateCode encUnitaryOracleQueryCode

private def realUInstToGate : RealUInst → UnitaryOracleGateCode
  | .inl g => .gate (false, g)
  | .inr q => .query q

private def toRealUCodes (r : ℕ) (codes : UnitaryOracleCircuit) : List RealUInst :=
  codes.flatMap fun
    | .gate c => (PhaseGateCode.realCodes r c).map Sum.inl
    | .query q => [Sum.inr q]

private def RealUInstWellFormed (m : ℕ) : RealUInst → Prop
  | .inl g => g.WellFormed m
  | .inr q => q.WellFormed m

private def realUHadamardCount : List RealUInst → ℕ
  | [] => 0
  | .inl (true, _, _) :: gs => realUHadamardCount gs + 1
  | .inl (false, _, _) :: gs => realUHadamardCount gs
  | .inr _ :: gs => realUHadamardCount gs

private theorem realUHadamardCount_append (gs₁ gs₂ : List RealUInst) :
    realUHadamardCount (gs₁ ++ gs₂) = realUHadamardCount gs₁ + realUHadamardCount gs₂ := by
  induction gs₁ with
  | nil => simp only [List.nil_append, realUHadamardCount, zero_add]
  | cons inst rest ih =>
    cases inst with
    | inl g =>
      obtain ⟨hflag, _, _⟩ := g
      cases hflag
      · simp only [List.cons_append, realUHadamardCount, ih]
      · simp only [List.cons_append, realUHadamardCount, ih]; omega
    | inr q =>
      simp only [List.cons_append, realUHadamardCount, ih]

private theorem realUHadamardCount_toRealUCodes (r : ℕ) (codes : UnitaryOracleCircuit) :
    realUHadamardCount (toRealUCodes r codes) = realHadamardCount codes := by
  induction codes with
  | nil => rfl
  | cons inst rest ih =>
    cases inst with
    | gate c =>
      have hcons : toRealUCodes r (.gate c :: rest) =
          (PhaseGateCode.realCodes r c).map Sum.inl ++ toRealUCodes r rest :=
        List.flatMap_cons
      rw [hcons, realUHadamardCount_append, ih]
      rcases c with ⟨_ | _, g⟩
      · rcases g with ⟨_ | _, t, cs⟩
        · simp only [PhaseGateCode.realCodes, Bool.false_eq_true, ↓reduceIte, List.map_cons,
            List.map_nil, realUHadamardCount, realHadamardCount, zero_add]
        · simp only [PhaseGateCode.realCodes, Bool.false_eq_true, ↓reduceIte, List.map_cons,
            List.map_nil, realUHadamardCount, realHadamardCount]
          omega
      · rcases g with ⟨_ | _, t, cs⟩ <;>
          (simp only [PhaseGateCode.realCodes, ↓reduceIte, PhaseGateCode.phaseCodes,
            Bool.false_eq_true, List.map_cons, List.map_nil, realUHadamardCount,
            realHadamardCount]; omega)
    | query q =>
      have hcons : toRealUCodes r (.query q :: rest) =
          [Sum.inr q] ++ toRealUCodes r rest :=
        List.flatMap_cons
      rw [hcons, realUHadamardCount_append, ih]
      simp only [realUHadamardCount, realHadamardCount, zero_add]

private theorem realUHadamardCount_eq_countP (gs : List RealUInst) :
    realUHadamardCount gs = gs.countP fun inst => inst.elim (fun g => g.1) (fun _ => false) := by
  induction gs with
  | nil => rfl
  | cons inst gs ih =>
    cases inst with
    | inl g =>
      obtain ⟨_ | _, _, _⟩ := g <;>
        (rw [realUHadamardCount, List.countP_cons, ih]; simp)
    | inr q =>
      simp [realUHadamardCount, ih]

private theorem wellFormed_toRealUCodes {m : ℕ} {codes : UnitaryOracleCircuit}
    (hcodes : ∀ inst ∈ codes, inst.WellFormed m) :
    ∀ inst ∈ toRealUCodes m codes, RealUInstWellFormed (m + 1) inst := by
  intro inst hinst
  obtain ⟨c, hc, hmem⟩ := List.mem_flatMap.mp hinst
  have hwf := hcodes c hc
  cases c with
  | gate pc =>
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmem
    have hreal := PhaseGateCode.wellFormed_toRealCodes (m := m) (gs := [pc])
      (fun c' hc' => (List.mem_singleton.mp hc') ▸ hwf)
    exact hreal g (by simpa only [PhaseGateCode.toRealCodes, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] using hg)
  | query q =>
    rw [List.mem_singleton.mp hmem]
    exact ⟨hwf.1, fun w hw => Nat.lt_succ_of_lt (hwf.2.1 w hw),
      fun c' hc' => ⟨Nat.lt_succ_of_lt (hwf.2.2 c' hc').1, (hwf.2.2 c' hc').2⟩⟩

private theorem im_inv_eq_zero {k : ℕ} (U : Gate k)
    (hU : ∀ y x, ((U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    (y x : Fin k → Bool) :
    (((U⁻¹ : Gate k) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0 := by
  have hinv : ((U⁻¹ : Gate k) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) =
      (U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)ᴴ := rfl
  rw [hinv, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im, hU x y, neg_zero]

private theorem im_controlledGate_eq_zero {k : ℕ} (U : Gate k)
    (hU : ∀ y x, ((U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    (y x : Fin (k + 1) → Bool) :
    ((Gate.controlledGate U : Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ) y x).im = 0 := by
  rw [Gate.controlledGate_apply]
  split_ifs
  · exact Complex.zero_im
  · exact Complex.one_im
  · exact Complex.zero_im
  · exact hU _ _

private theorem query_toPlacedGate_succ {m : ℕ} (U : UnitaryOracle) (q : UnitaryOracleQueryCode)
    (hq : q.WellFormed m) (hq' : q.WellFormed (m + 1)) :
    q.toPlacedGate U hq' = (q.toPlacedGate U hq).mapWires Fin.castSuccEmb := by
  rcases q with ⟨inv, ctrl, wires⟩
  cases ctrl with
  | none =>
    simp only [UnitaryOracleQueryCode.toPlacedGate, PlacedGate.mapWires]
    congr 1
  | some c =>
    simp only [UnitaryOracleQueryCode.toPlacedGate, PlacedGate.mapWires]
    congr 1

private theorem realSimulates_toRealUCodes {m : ℕ} (U : UnitaryOracle)
    (hU : ∀ k y x, ((U k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    {codes : UnitaryOracleCircuit} (hcodes : ∀ inst ∈ codes, inst.WellFormed m) :
    (UnitaryOracleCircuit.toCircuit (m + 1) U
      ((toRealUCodes m codes).map realUInstToGate)).RealSimulates
      (UnitaryOracleCircuit.toCircuit m U codes) := by
  induction codes with
  | nil => exact Circuit.RealSimulates.nil
  | cons inst rest ih =>
    simp only [toRealUCodes, List.flatMap_cons, List.map_append,
      UnitaryOracleCircuit.toCircuit_append]
    have hwf := hcodes inst List.mem_cons_self
    have hrest : UnitaryOracleCircuit.toCircuit m U (inst :: rest) =
        UnitaryOracleCircuit.toCircuit m U [inst] ++
          UnitaryOracleCircuit.toCircuit m U rest :=
      List.filterMap_append (l := [inst]) (l' := rest)
    rw [hrest]
    refine Circuit.RealSimulates.append ?_
      (ih fun c hc => hcodes c (List.mem_cons_of_mem _ hc))
    cases inst with
    | gate c =>
      have hmap : ((PhaseGateCode.realCodes m c).map Sum.inl).map realUInstToGate =
          (PhaseGateCode.toRealCodes m [c]).map fun g => UnitaryOracleGateCode.gate (false, g) := by
        simp [PhaseGateCode.toRealCodes, List.map_map, realUInstToGate]
      rw [hmap, UnitaryOracleCircuit.toCircuit_map_gateCode]
      have hpc : UnitaryOracleCircuit.toCircuit m U [.gate c] = Circuit.ofPhaseCodes m [c] :=
        UnitaryOracleCircuit.toCircuit_map_gate m U [c]
      rw [hpc]
      exact PhaseGateCode.realSimulates_toRealCodes fun c' hc' =>
        (List.mem_singleton.mp hc') ▸ hwf
    | query q =>
      have hq : q.WellFormed m := hwf
      have hq' : q.WellFormed (m + 1) :=
        ⟨hq.1, fun w hw => Nat.lt_succ_of_lt (hq.2.1 w hw),
          fun c' hc' => ⟨Nat.lt_succ_of_lt (hq.2.2 c' hc').1, (hq.2.2 c' hc').2⟩⟩
      simp only [List.map_cons, List.map_nil, realUInstToGate, UnitaryOracleCircuit.toCircuit,
        List.filterMap_cons, List.filterMap_nil, UnitaryOracleGateCode.toPlacedGate?,
        dite_eq_left hq, dite_eq_left hq']
      rw [query_toPlacedGate_succ U q hq hq']
      refine PlacedGate.realSimulates_mapWires_castSuccEmb _ fun y x => ?_
      rcases q with ⟨inv, ctrl, wires⟩
      cases ctrl with
      | none =>
        simp only [UnitaryOracleQueryCode.toPlacedGate]
        cases inv <;> [exact hU wires.length y x; exact im_inv_eq_zero _ (hU wires.length) y x]
      | some c =>
        simp only [UnitaryOracleQueryCode.toPlacedGate]
        cases inv
        · exact im_controlledGate_eq_zero _ (hU wires.length) y x
        · exact im_controlledGate_eq_zero _ (im_inv_eq_zero _ (hU wires.length)) y x

private theorem computableInPolyTime_toRealUCodes {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → ℕ} {codes : γ → UnitaryOracleCircuit}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hcodes : ComputableInPolyTime codes encIn (encList encUnitaryOracleGateCode)) :
    ComputableInPolyTime (fun c => toRealUCodes (r c) (codes c))
      encIn (encList encRealUInst) := by
  have hsum : ComputableInPolyTime
      (fun g : UnitaryOracleGateCode => match g with | .gate c => Sum.inl c | .query q => .inr q)
      encUnitaryOracleGateCode (encSum encPhaseGateCode encUnitaryOracleQueryCode) :=
    ComputableInPolyTime.id'.of_enc_eq fun g => by cases g <;> rfl
  have hstep : ComputableInPolyTime
      (fun p : γ × UnitaryOracleGateCode =>
        (match p.2 with | .gate c => Sum.inl c | .query q => Sum.inr q).elim
          (fun c => (PhaseGateCode.realCodes (r p.1) c).map Sum.inl)
          (fun q => [Sum.inr q]))
      (encProd encIn encUnitaryOracleGateCode) (encList encRealUInst) := by
    refine ComputableInPolyTime.sumElimWithInput
      (hsum.comp (ComputableInPolyTime.snd _ _)) ?_ ?_
    · unfold PhaseGateCode.realCodes PhaseGateCode.phaseCodes
      fun_prop
    · fun_prop
  have hstep' : ComputableInPolyTime
      (fun p : γ × UnitaryOracleGateCode =>
        match p.2 with
        | .gate c => (PhaseGateCode.realCodes (r p.1) c).map Sum.inl
        | .query q => [Sum.inr q])
      (encProd encIn encUnitaryOracleGateCode) (encList encRealUInst) :=
    hstep.of_enc_eq fun ⟨_, g⟩ => by cases g <;> rfl
  unfold toRealUCodes
  exact ComputableInPolyTime.flatMapWith hstep' ComputableInPolyTime.id' hcodes

/-! ### Signed Feynman path sum for real monomial unitary oracles -/

private noncomputable def realPathStep
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool) :
    (List Bool × List Bool × Bool) → RealUInst → List Bool × List Bool × Bool
  | st, .inl g => pathStep st g
  | (s, π, σ), .inr q =>
    let res := qAction q s
    (res.1, π, σ ^^ res.2)

private noncomputable def realPathRun
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (gs : List RealUInst) (x π : List Bool) : List Bool × Bool :=
  match gs.foldl (realPathStep qAction) (x, π, false) with
  | (s, _, σ) => (s, σ)

private noncomputable def realPathGap
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (gs : List RealUInst) (x y : List Bool) : ℤ :=
  ∑ π : Fin (realUHadamardCount gs) → Bool,
    match realPathRun qAction gs x (List.ofFn π) with
    | (s, σ) => if s = y then (if σ then -1 else 1) else 0

private noncomputable def realPairGap
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (gs : List RealUInst) (x x' : List Bool) : ℤ :=
  ∑ π : Fin (realUHadamardCount gs) → Bool,
    ∑ π' : Fin (realUHadamardCount gs) → Bool,
      let r₁ := realPathRun qAction gs x (List.ofFn π)
      let r₂ := realPathRun qAction gs x' (List.ofFn π')
      if r₁.1 = r₂.1 ∧ r₁.1.headD false = true then
        (if r₁.2 ^^ r₂.2 then -1 else 1) else 0

private theorem length_foldl_realPathStep
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (hqLen : ∀ q s, (qAction q s).1.length = s.length)
    (gs : List RealUInst) (s π : List Bool) (σ : Bool) :
    (gs.foldl (realPathStep qAction) (s, π, σ)).1.length = s.length := by
  induction gs generalizing s π σ with
  | nil => rfl
  | cons inst gs ih =>
    cases inst with
    | inl g =>
      obtain ⟨_ | _, _, _⟩ := g <;>
        simp only [List.foldl_cons, realPathStep, pathStep, ih, List.length_set]
    | inr q =>
      simp only [List.foldl_cons, realPathStep, ih, hqLen]

private noncomputable def realTerm
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (gs : List RealUInst) (x y : List Bool) (σ : Bool) (π : List Bool) : ℤ :=
  if (gs.foldl (realPathStep qAction) (x, π, σ)).1 = y then
    (if (gs.foldl (realPathStep qAction) (x, π, σ)).2.2 then -1 else 1)
  else 0

private theorem sgn_mul_run_realU_apply {m : ℕ} (U : UnitaryOracle)
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (hqEval : ∀ {k : ℕ} (q : UnitaryOracleQueryCode) (hq : q.WellFormed k) (z : Fin k → Bool),
      ∃ z' : Fin k → Bool, List.ofFn z' = (qAction q (List.ofFn z)).1 ∧
        (q.toPlacedGate U hq).eval (ket z) =
          (if (qAction q (List.ofFn z)).2 then (-1 : ℂ) else 1) • ket z')
    (gs : List RealUInst) (hgs : ∀ inst ∈ gs, RealUInstWellFormed m inst)
    (x y : Fin m → Bool) (σ : Bool) :
    (if σ then (-1 : ℂ) else 1) *
        (Circuit.run
          (UnitaryOracleCircuit.toCircuit m U (gs.map realUInstToGate)) x).ofLp y =
      (∑ π : Fin (realUHadamardCount gs) → Bool,
        (realTerm qAction gs (List.ofFn x) (List.ofFn y) σ (List.ofFn π) : ℂ)) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ realUHadamardCount gs := by
  induction gs generalizing x σ with
  | nil =>
    have hterm (π : List Bool) : realTerm qAction [] (List.ofFn x) (List.ofFn y) σ π =
        if x = y then (if σ then -1 else 1) else 0 := by
      by_cases h : x = y <;> simp [realTerm, h]
    simp only [List.map_nil, UnitaryOracleCircuit.toCircuit, List.filterMap_nil, Circuit.run,
      Circuit.eval_nil, ket_apply, hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    simp only [realUHadamardCount, pow_zero, one_smul, mul_one]
    rcases eq_or_ne x y with rfl | hne
    · cases σ <;> simp
    · simp [hne, Ne.symm hne]
  | cons inst gs ih =>
    have hgs' : ∀ i ∈ gs, RealUInstWellFormed m i :=
      fun i hi => hgs i (List.mem_cons_of_mem _ hi)
    have hwf := hgs inst List.mem_cons_self
    cases inst with
    | inr q =>
      have hq : q.WellFormed m := hwf
      obtain ⟨x', hx', heval⟩ := hqEval q hq x
      simp only [List.map_cons, realUInstToGate, UnitaryOracleCircuit.toCircuit,
        List.filterMap_cons, UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hq,
        Circuit.run, Circuit.eval_cons]
      rw [heval, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
      have hsgn : (if σ then (-1 : ℂ) else 1) *
          (if (qAction q (List.ofFn x)).2 then (-1 : ℂ) else 1) =
          if σ ^^ (qAction q (List.ofFn x)).2 then (-1 : ℂ) else 1 := by
        cases σ <;> cases (qAction q (List.ofFn x)).2 <;> simp
      rw [hsgn, ← Circuit.run, ← UnitaryOracleCircuit.toCircuit, ih hgs' x']
      simp only [realUHadamardCount, realTerm, List.foldl_cons, realPathStep, hx']
      rfl
    | inl g =>
      obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hwf)
      have hrun (z : Fin m → Bool) :
          Circuit.run (UnitaryOracleCircuit.toCircuit m U
            ((Sum.inl g :: gs).map realUInstToGate)) z =
          Circuit.eval (UnitaryOracleCircuit.toCircuit m U (gs.map realUInstToGate))
            (pg.eval (ket z)) := by
        rw [List.map_cons, realUInstToGate, UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
          UnitaryOracleGateCode.toPlacedGate?, PhaseGateCode.toPlacedGate?, hpg,
          Circuit.run, Circuit.eval_cons, ← UnitaryOracleCircuit.toCircuit]
      obtain ⟨hflag, t, cs⟩ := g
      cases hflag
      · have ht : t < m := hwf.2.2 t List.mem_cons_self
        rw [hrun, GateCode.eval_toPlacedGate_ket hpg ht, ← Circuit.run, ih hgs']
        simp only [realUHadamardCount, realTerm, List.foldl_cons, realPathStep, pathStep,
          List.getD_ofFn_of_lt x ht false, List.set_ofFn x ⟨t, ht⟩]
        rfl
      · have ht : t < m := hwf.1
        cases hwf.2
        have hterm (c : Bool) (π' : Fin (realUHadamardCount gs) → Bool) :
            realTerm qAction (Sum.inl (true, t, []) :: gs) (List.ofFn x) (List.ofFn y) σ
              (List.ofFn (Fin.cons c π' : Fin (realUHadamardCount gs + 1) → Bool)) =
            realTerm qAction gs (List.ofFn (Function.update x ⟨t, ht⟩ c)) (List.ofFn y)
              (σ ^^ (x ⟨t, ht⟩ && c)) (List.ofFn π') := by
          simp only [realTerm, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.foldl_cons,
            realPathStep, pathStep, List.headD_cons, List.tail_cons,
            List.getD_ofFn_of_lt x ht false, List.set_ofFn x ⟨t, ht⟩]
        rw [hrun, GateCode.eval_toPlacedGate_hadamard_ket hpg ht, map_sum, realUHadamardCount,
          ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_mul,
          WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Fin.consEquiv_apply, hterm, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul]
        have hih := ih hgs' (Function.update x ⟨t, ht⟩ c) (σ ^^ (x ⟨t, ht⟩ && c))
        have hsgn : (if σ ^^ (x ⟨t, ht⟩ && c) then (-1 : ℂ) else 1) =
            (if σ then (-1 : ℂ) else 1) * (if x ⟨t, ht⟩ && c then (-1 : ℂ) else 1) := by
          cases σ <;> cases (x ⟨t, ht⟩ && c) <;> simp
        rw [Circuit.run, hsgn] at hih
        rw [pow_succ]
        linear_combination (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * hih

private theorem sum_accepting_star_run_realU_mul_run {m : ℕ} (U : UnitaryOracle)
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (hqLen : ∀ q s, (qAction q s).1.length = s.length)
    (hqEval : ∀ {k : ℕ} (q : UnitaryOracleQueryCode) (hq : q.WellFormed k) (z : Fin k → Bool),
      ∃ z' : Fin k → Bool, List.ofFn z' = (qAction q (List.ofFn z)).1 ∧
        (q.toPlacedGate U hq).eval (ket z) =
          (if (qAction q (List.ofFn z)).2 then (-1 : ℂ) else 1) • ket z')
    (gs : List RealUInst) (hgs : ∀ inst ∈ gs, RealUInstWellFormed m inst)
    (hm : 0 < m) (x x' : Fin m → Bool) :
    ∑ y ∈ accepting m,
        star ((Circuit.run
          (UnitaryOracleCircuit.toCircuit m U (gs.map realUInstToGate)) x).ofLp y) *
        (Circuit.run
          (UnitaryOracleCircuit.toCircuit m U (gs.map realUInstToGate)) x').ofLp y =
      (realPairGap qAction gs (List.ofFn x) (List.ofFn x') : ℂ) / 2 ^ realUHadamardCount gs := by
  have hamp (z y : Fin m → Bool) :
      (Circuit.run
        (UnitaryOracleCircuit.toCircuit m U (gs.map realUInstToGate)) z).ofLp y =
      (realPathGap qAction gs (List.ofFn z) (List.ofFn y) : ℂ) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ realUHadamardCount gs := by
    have h := sgn_mul_run_realU_apply U qAction hqEval gs hgs z y false
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h
    rw [h, realPathGap, Int.cast_sum]
    rfl
  have hr : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ realUHadamardCount gs *
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ realUHadamardCount gs = 1 / 2 ^ realUHadamardCount gs := by
    rw [← mul_pow, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    simp
  simp only [hamp, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal, map_intCast]
  have hsum :
      ∑ y ∈ accepting m,
          realPathGap qAction gs (List.ofFn x) (List.ofFn y) *
            realPathGap qAction gs (List.ofFn x') (List.ofFn y) =
        realPairGap qAction gs (List.ofFn x) (List.ofFn x') := by
    simp only [realPathGap, Finset.sum_mul_sum, realPairGap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π' _ => ?_
    have hs : (realPathRun qAction gs (List.ofFn x) (List.ofFn π)).1.length = m := by
      unfold realPathRun
      rcases hr : gs.foldl (realPathStep qAction) (List.ofFn x, List.ofFn π, false) with ⟨s, _, σ⟩
      have hlen := length_foldl_realPathStep qAction hqLen gs (List.ofFn x) (List.ofFn π) false
      rw [hr] at hlen
      simpa using hlen
    rcases hr₁ : realPathRun qAction gs (List.ofFn x) (List.ofFn π) with ⟨s, σ⟩
    rcases hr₂ : realPathRun qAction gs (List.ofFn x') (List.ofFn π') with ⟨s', σ'⟩
    rw [hr₁] at hs
    dsimp only at hs ⊢
    let y₀ : Fin m → Bool := fun i => s.getD i false
    have hs₀ : s = List.ofFn y₀ := List.ext_getElem (by simp [hs])
      fun i h₁ _ => by simp [y₀, List.getD_eq_getElem?_getD, h₁]
    have hiff (y : Fin m → Bool) : s = List.ofFn y ↔ y = y₀ := by
      rw [hs₀, List.ofFn_inj, eq_comm]
    simp only [hiff, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' (accepting m) y₀]
    have hacc : y₀ ∈ accepting m ↔ s.headD false = true := by
      rw [mem_accepting hm]
      rcases s with _ | ⟨b₀, _⟩
      · simp at hs; omega
      · rfl
    by_cases h₀ : y₀ ∈ accepting m
    · simp only [h₀, ↓reduceIte, ← hs₀, hacc.mp h₀, and_true]
      rcases eq_or_ne s s' with rfl | hne
      · cases σ <;> cases σ' <;> simp
      · simp [hne, Ne.symm hne]
    · simp only [h₀, ↓reduceIte, mt hacc.mpr h₀, Bool.false_eq_true, and_false]
  rw [← hsum, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => by
    rw [Int.cast_mul, div_eq_mul_one_div, ← hr]
    ring

/-! ### Realified witness embedding, acceptance operator, and trace-of-powers bounds -/

private def realWitnessEmb (V : UniformUnitaryOracleVerifierFamily) (ℓ : ℕ) :
    Fin ((V.description ℓ).witnessLength + 1) ↪ Fin ((V.description ℓ).width + 1) where
  toFun := Fin.lastCases (Fin.last (V.description ℓ).width)
    (fun i => (V.witnessQubits ℓ i).castSucc)
  inj' i j := by
    refine Fin.lastCases ?_ (fun i₀ => ?_) i
    · refine Fin.lastCases (fun _ => rfl) (fun j₀ hij => ?_) j
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hij
      exact absurd hij.symm (Fin.castSucc_ne_last _)
    · refine Fin.lastCases (fun hij => ?_) (fun j₀ hij => ?_) j
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hij
        exact absurd hij (Fin.castSucc_ne_last _)
      · simp only [Fin.lastCases_castSucc] at hij
        exact congrArg Fin.castSucc ((V.witnessQubits ℓ).injective (Fin.castSucc_injective _ hij))

@[simp] private theorem realWitnessEmb_last (V : UniformUnitaryOracleVerifierFamily) (ℓ : ℕ) :
    realWitnessEmb V ℓ (Fin.last (V.description ℓ).witnessLength) =
      Fin.last (V.description ℓ).width :=
  Fin.lastCases_last (motive := fun _ => Fin ((V.description ℓ).width + 1))

@[simp] private theorem realWitnessEmb_castSucc (V : UniformUnitaryOracleVerifierFamily) (ℓ : ℕ)
    (i : Fin (V.description ℓ).witnessLength) :
    realWitnessEmb V ℓ i.castSucc = (V.witnessQubits ℓ i).castSucc :=
  Fin.lastCases_castSucc (motive := fun _ => Fin ((V.description ℓ).width + 1)) i

private def realReg (w m : ℕ) (x u : List Bool) : List Bool :=
  x ++ u.take m ++ List.replicate (w - (x.length + m)) false ++ [u.getD m false]

private theorem ofFn_glue_realWitnessEmb (V : UniformUnitaryOracleVerifierFamily) (x : List Bool)
    (u : Fin ((V.description x.length).witnessLength + 1) → Bool) :
    List.ofFn (glue (realWitnessEmb V x.length) u
        (inputState ((V.description x.length).width + 1) x)) =
      realReg (V.description x.length).width (V.description x.length).witnessLength x
        (List.ofFn u) := by
  unfold realReg
  have hle : x.length + (V.description x.length).witnessLength ≤ (V.description x.length).width :=
    (V.wellFormed x.length).input_le
  have hlen_xm : (x ++ (List.ofFn u).take (V.description x.length).witnessLength).length =
      x.length + (V.description x.length).witnessLength := by
    simp only [List.length_append, List.length_take, List.length_ofFn]
    omega
  have hlen_prefix : (x ++ (List.ofFn u).take (V.description x.length).witnessLength ++
      List.replicate ((V.description x.length).width -
        (x.length + (V.description x.length).witnessLength)) false).length =
      (V.description x.length).width := by
    rw [List.length_append, hlen_xm, List.length_replicate]
    omega
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_append, hlen_prefix, List.length_singleton]
  · intro j hj₁ hj₂
    simp only [List.length_ofFn] at hj₁
    rw [List.getElem_ofFn]
    by_cases hj_last : j = (V.description x.length).width
    · subst hj_last
      have hlast : realWitnessEmb V x.length (Fin.last (V.description x.length).witnessLength) =
          ⟨(V.description x.length).width, hj₁⟩ :=
        Fin.ext (by simp only [realWitnessEmb_last, Fin.val_last])
      rw [← hlast, glue_apply_emb, List.getElem_append_right hlen_prefix.le,
        List.getElem_singleton,
        List.getD_ofFn_of_lt u (Nat.lt_succ_self (V.description x.length).witnessLength) false]
      rfl
    · have hjw : j < (V.description x.length).width := by omega
      rw [List.getElem_append_left (hlen_prefix.symm ▸ hjw)]
      by_cases hjx : j < x.length
      · have hnot : ∀ i : Fin ((V.description x.length).witnessLength + 1),
            realWitnessEmb V x.length i ≠ ⟨j, hj₁⟩ := by
          intro i
          refine Fin.lastCases ?_ (fun i₀ => ?_) i
          · intro h
            have hv := congrArg Fin.val h
            simp only [realWitnessEmb_last, Fin.val_last] at hv
            omega
          · intro h
            have hv := congrArg Fin.val h
            simp only [realWitnessEmb_castSucc, Fin.val_castSucc,
              UniformUnitaryOracleVerifierFamily.witnessQubits, blockEmb_apply_val] at hv
            omega
        rw [glue_of_not _ _ _ hnot, inputState, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hjx, Option.getD_some,
          List.getElem_append_left (show j < _ by rw [hlen_xm]; omega),
          List.getElem_append_left hjx]
      · by_cases hjm : j < x.length + (V.description x.length).witnessLength
        · have hi : j - x.length < (V.description x.length).witnessLength := by omega
          have hemb : realWitnessEmb V x.length
              (Fin.castSucc (⟨j - x.length, hi⟩ : Fin (V.description x.length).witnessLength)) =
              ⟨j, hj₁⟩ := by
            apply Fin.ext
            simp only [realWitnessEmb_castSucc, Fin.val_castSucc,
              UniformUnitaryOracleVerifierFamily.witnessQubits, blockEmb_apply_val]
            omega
          rw [← hemb, glue_apply_emb,
            List.getElem_append_left (show j < _ by rw [hlen_xm]; omega),
            List.getElem_append_right (not_lt.mp hjx), List.getElem_take, List.getElem_ofFn]
          rfl
        · have hnot : ∀ i : Fin ((V.description x.length).witnessLength + 1),
              realWitnessEmb V x.length i ≠ ⟨j, hj₁⟩ := by
            intro i
            refine Fin.lastCases ?_ (fun i₀ => ?_) i
            · intro h
              have hv := congrArg Fin.val h
              simp only [realWitnessEmb_last, Fin.val_last] at hv
              omega
            · intro h
              have hv := congrArg Fin.val h
              simp only [realWitnessEmb_castSucc, Fin.val_castSucc,
                UniformUnitaryOracleVerifierFamily.witnessQubits, blockEmb_apply_val] at hv
              have hi0 := i₀.isLt
              omega
          rw [glue_of_not _ _ _ hnot, inputState, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (not_lt.mp hjx), Option.getD_none,
            List.getElem_append_right (show _ ≤ j by rw [hlen_xm]; omega),
            List.getElem_replicate]

private theorem embedState_realWitnessEmb_realEncode (V : UniformUnitaryOracleVerifierFamily)
    (x : List Bool) (ψ : Qubits (V.description x.length).witnessLength) :
    embedState (realWitnessEmb V x.length)
        (inputState ((V.description x.length).width + 1) x) (realEncode ψ) =
      realEncode (V.initialState x ψ) := by
  let w := (V.description x.length).width
  let m := (V.description x.length).witnessLength
  have hle : x.length ≤ w := Nat.le_trans (Nat.le_add_right _ _) (V.wellFormed x.length).input_le
  ext z
  rw [← Fin.snoc_init_self z]
  set y := Fin.init z
  set b := z (Fin.last w)
  rw [embedState_apply, realEncode_apply_snoc, UniformUnitaryOracleVerifierFamily.initialState,
    embedState_apply]
  have hagree :
      AgreeOff (realWitnessEmb V x.length) (Fin.snoc y b) (inputState (w + 1) x) ↔
      AgreeOff (V.witnessQubits x.length) y (inputState w x) := by
    constructor
    · intro h j hj
      have hnot : ∀ i : Fin (m + 1), realWitnessEmb V x.length i ≠ j.castSucc := by
        intro i
        refine Fin.lastCases ?_ (fun i₀ => ?_) i
        · intro heq
          rw [realWitnessEmb_last] at heq
          exact Fin.castSucc_ne_last j heq.symm
        · intro heq
          rw [realWitnessEmb_castSucc] at heq
          exact hj i₀ (Fin.castSucc_injective _ heq)
      have hstep := h j.castSucc hnot
      rw [Fin.snoc_castSucc, inputState_succ hle, Fin.snoc_castSucc] at hstep
      exact hstep
    · intro h j
      refine Fin.lastCases ?_ (fun j₀ => ?_) j
      · intro hnot
        have hlast := hnot (Fin.last m)
        rw [realWitnessEmb_last] at hlast
        exact absurd rfl hlast
      · intro hnot
        have hnot₀ : ∀ i : Fin m, V.witnessQubits x.length i ≠ j₀ := fun i hi =>
          hnot i.castSucc (by rw [realWitnessEmb_castSucc, hi])
        rw [Fin.snoc_castSucc, inputState_succ hle, Fin.snoc_castSucc]
        exact h j₀ hnot₀
  by_cases ha : AgreeOff (V.witnessQubits x.length) y (inputState w x)
  · rw [ite_eq_left (hagree.mpr ha), ite_eq_left ha]
    have hcomp : Fin.snoc y b ∘ realWitnessEmb V x.length =
        Fin.snoc (y ∘ V.witnessQubits x.length) b := by
      funext i
      refine Fin.lastCases ?_ (fun i₀ => ?_) i
      · simp only [Function.comp_apply, realWitnessEmb_last, Fin.snoc_last]
      · simp only [Function.comp_apply, realWitnessEmb_castSucc, Fin.snoc_castSucc]
    rw [hcomp, realEncode_apply_snoc]
  · rw [ite_eq_right (mt hagree.mp ha), ite_eq_right ha]
    cases b <;> simp

private noncomputable def realAcceptMap (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle) (x : List Bool) :
    Qubits ((V.description x.length).witnessLength + 1) →ₗ[ℂ]
      EuclideanSpace ℂ (accepting ((V.description x.length).width + 1)) :=
  restrictOutcomes (accepting ((V.description x.length).width + 1)) ∘ₗ
    (Circuit.eval
      (UnitaryOracleCircuit.toCircuit ((V.description x.length).width + 1) U
        ((toRealUCodes (V.description x.length).width
          (V.description x.length).instructions).map realUInstToGate))).toLinearMap ∘ₗ
    (embedState (realWitnessEmb V x.length)
      (inputState ((V.description x.length).width + 1) x)).toLinearMap

/-- **Realified acceptance operator** `Q_x = B_x† B_x` on `m + 1` witness qubits for a uniform
unitary-oracle verifier `V` querying a real-valued unitary oracle `U` on input `x`. -/
noncomputable def realAcceptOp (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle) (x : List Bool) :
    Qubits ((V.description x.length).witnessLength + 1) →ₗ[ℂ]
      Qubits ((V.description x.length).witnessLength + 1) :=
  (realAcceptMap V U x).adjoint ∘ₗ realAcceptMap V U x

/-- The realified acceptance operator `realAcceptOp V U x` is positive. -/
theorem isPositive_realAcceptOp (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle) (x : List Bool) : (realAcceptOp V U x).IsPositive :=
  LinearMap.isPositive_adjoint_comp_self _

private theorem re_inner_realAcceptOp (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle) (x : List Bool)
    (Φ : Qubits ((V.description x.length).witnessLength + 1)) :
    RCLike.re (inner ℂ Φ (realAcceptOp V U x Φ)) =
      measureProb
        (Circuit.eval
          (UnitaryOracleCircuit.toCircuit ((V.description x.length).width + 1) U
            ((toRealUCodes (V.description x.length).width
              (V.description x.length).instructions).map realUInstToGate))
          (embedState (realWitnessEmb V x.length)
            (inputState ((V.description x.length).width + 1) x) Φ))
        (accepting ((V.description x.length).width + 1)) := by
  rw [realAcceptOp, LinearMap.re_inner_adjoint_comp_self_apply, realAcceptMap]
  exact norm_restrictOutcomes_sq _ _

/-- On any real-encoded witness `realEncode ψ`, the quadratic form of `realAcceptOp V U x` equals
the acceptance probability `V.acceptProb U x ψ` whenever `U` is real-valued. -/
theorem re_inner_realAcceptOp_realEncode (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle)
    (hU : ∀ k y x, ((U k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    (x : List Bool) (ψ : Qubits (V.description x.length).witnessLength) :
    RCLike.re (inner ℂ (realEncode ψ) (realAcceptOp V U x (realEncode ψ))) =
      V.acceptProb U x ψ := by
  rw [re_inner_realAcceptOp, embedState_realWitnessEmb_realEncode,
    (realSimulates_toRealUCodes U hU (V.wellFormed x.length).instructions).eval_realEncode _,
    show accepting ((V.description x.length).width + 1) =
      univ.filter (fun z : Fin ((V.description x.length).width + 1) → Bool =>
        Fin.init z ∈ accepting (V.description x.length).width) from
      onesAt_succ (by simpa using (V.wellFormed x.length).width_pos),
    measureProb_realEncode]
  rfl

private theorem norm_realEncode_sq {m : ℕ} (ψ : Qubits m) :
    ‖realEncode ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [← measureProb_univ, ← measureProb_univ]
  have huniv : (univ : Finset (Fin (m + 1) → Bool)) =
      univ.filter (fun z : Fin (m + 1) → Bool => Fin.init z ∈ (univ : Finset (Fin m → Bool))) := by
    simp
  rw [huniv, measureProb_realEncode]

private theorem norm_realEncode {m : ℕ} (ψ : Qubits m) : ‖realEncode ψ‖ = ‖ψ‖ := by
  have hsq := norm_realEncode_sq ψ
  nlinarith [norm_nonneg (realEncode ψ), norm_nonneg ψ]

private theorem measureProb_realEncode_add_I_smul {m : ℕ} (u v : Qubits m)
    (S : Finset (Fin m → Bool)) :
    measureProb (realEncode u + Complex.I • realEncode v)
        (univ.filter fun z : Fin (m + 1) → Bool => Fin.init z ∈ S) =
      measureProb u S + measureProb v S := by
  rw [← measureProb_realEncode u S, ← measureProb_realEncode v S]
  unfold measureProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    realEncode_apply]
  cases z (Fin.last m) <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring)

private theorem acceptProb_le_mul_norm_sq (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle) (x : List Bool) {s : ℝ}
    (hs : ∀ φ : Qubits (V.description x.length).witnessLength,
      ‖φ‖ = 1 → V.acceptProb U x φ ≤ s)
    (ψ : Qubits (V.description x.length).witnessLength) :
    V.acceptProb U x ψ ≤ s * ‖ψ‖ ^ 2 := by
  by_cases h0 : ψ = 0
  · subst h0
    have hrun0 : V.run U x 0 = 0 := by simp [UniformUnitaryOracleVerifierFamily.run]
    have hprob0 : V.acceptProb U x 0 = 0 := by
      simp [UniformUnitaryOracleVerifierFamily.acceptProb, hrun0, measureProb]
    rw [hprob0, norm_zero, zero_pow two_ne_zero, mul_zero]
  · have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr h0
    let φ : Qubits (V.description x.length).witnessLength := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
    have hφ : ‖φ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    have hψ_eq : ψ = (‖ψ‖ : ℂ) • φ := by
      simp only [φ, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne',
        Complex.ofReal_one, one_smul]
    have hrun_eq : V.run U x ψ = (‖ψ‖ : ℂ) • V.run U x φ := by
      conv_lhs => rw [hψ_eq]
      simp only [UniformUnitaryOracleVerifierFamily.run, map_smul]
    have hprob_eq : V.acceptProb U x ψ = ‖ψ‖ ^ 2 * V.acceptProb U x φ := by
      simp only [UniformUnitaryOracleVerifierFamily.acceptProb, hrun_eq, measureProb,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hpos.le, mul_pow, ← Finset.mul_sum]
    rw [hprob_eq, mul_comm s]
    exact mul_le_mul_of_nonneg_left (hs φ hφ) (sq_nonneg _)

/-- Soundness lifts from `m`-qubit witnesses to every unit state on the `(m + 1)`-qubit realified
witness space by decomposing `Φ = realEncode ψR + i • realEncode ψI`. -/
theorem re_inner_realAcceptOp_le (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle)
    (hU : ∀ k y x, ((U k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    (x : List Bool) {s : ℝ}
    (hs : ∀ ψ : Qubits (V.description x.length).witnessLength,
      ‖ψ‖ = 1 → V.acceptProb U x ψ ≤ s)
    (Φ : Qubits ((V.description x.length).witnessLength + 1)) (hΦ : ‖Φ‖ = 1) :
    RCLike.re (inner ℂ Φ (realAcceptOp V U x Φ)) ≤ s := by
  let m := (V.description x.length).witnessLength
  let w := (V.description x.length).width
  let ψR : Qubits m := WithLp.toLp 2 fun y =>
    ⟨(Φ.ofLp (Fin.snoc y false)).re, (Φ.ofLp (Fin.snoc y true)).re⟩
  let ψI : Qubits m := WithLp.toLp 2 fun y =>
    ⟨(Φ.ofLp (Fin.snoc y false)).im, (Φ.ofLp (Fin.snoc y true)).im⟩
  have hΦ_eq : Φ = realEncode ψR + Complex.I • realEncode ψI := by
    ext z
    rw [← Fin.snoc_init_self z]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      realEncode_apply_snoc]
    cases z (Fin.last m)
    · simp only [Bool.false_eq_true, ↓reduceIte, ψR, ψI]
      rw [mul_comm Complex.I]
      exact (Complex.re_add_im _).symm
    · simp only [↓reduceIte, ψR, ψI]
      rw [mul_comm Complex.I]
      exact (Complex.re_add_im _).symm
  have hnorm_sum : ‖ψR‖ ^ 2 + ‖ψI‖ ^ 2 = 1 := by
    have h1 : ‖Φ‖ ^ 2 = 1 := by rw [hΦ, one_pow]
    rw [← h1, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      sum_bitString_succ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [ψR, ψI, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [re_inner_realAcceptOp, hΦ_eq, map_add, map_smul, map_add, map_smul,
    embedState_realWitnessEmb_realEncode, embedState_realWitnessEmb_realEncode,
    (realSimulates_toRealUCodes U hU (V.wellFormed x.length).instructions).eval_realEncode _,
    (realSimulates_toRealUCodes U hU (V.wellFormed x.length).instructions).eval_realEncode _,
    show accepting (w + 1) =
      univ.filter (fun z : Fin (w + 1) → Bool => Fin.init z ∈ accepting w) from
      onesAt_succ (by simpa using (V.wellFormed x.length).width_pos),
    measureProb_realEncode_add_I_smul]
  have hR := acceptProb_le_mul_norm_sq V U x hs ψR
  have hI := acceptProb_le_mul_norm_sq V U x hs ψI
  calc V.acceptProb U x ψR + V.acceptProb U x ψI
      ≤ s * ‖ψR‖ ^ 2 + s * ‖ψI‖ ^ 2 := add_le_add hR hI
    _ = s * (‖ψR‖ ^ 2 + ‖ψI‖ ^ 2) := by ring
    _ = s := by rw [hnorm_sum, mul_one]

private theorem inner_ket_realAcceptOp_ket (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle)
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (hqLen : ∀ q s, (qAction q s).1.length = s.length)
    (hqEval : ∀ {k : ℕ} (q : UnitaryOracleQueryCode) (hq : q.WellFormed k) (z : Fin k → Bool),
      ∃ z' : Fin k → Bool, List.ofFn z' = (qAction q (List.ofFn z)).1 ∧
        (q.toPlacedGate U hq).eval (ket z) =
          (if (qAction q (List.ofFn z)).2 then (-1 : ℂ) else 1) • ket z')
    (x : List Bool) (u v : Fin ((V.description x.length).witnessLength + 1) → Bool) :
    inner ℂ (ket u) (realAcceptOp V U x (ket v)) =
      (realPairGap qAction
          (toRealUCodes (V.description x.length).width (V.description x.length).instructions)
          (realReg (V.description x.length).width (V.description x.length).witnessLength x
            (List.ofFn u))
          (realReg (V.description x.length).width (V.description x.length).witnessLength x
            (List.ofFn v)) : ℂ) /
        2 ^ realHadamardCount (V.description x.length).instructions := by
  have hmap (z : Fin ((V.description x.length).witnessLength + 1) → Bool) :
      realAcceptMap V U x (ket z) =
        restrictOutcomes (accepting ((V.description x.length).width + 1))
          (Circuit.run
            (UnitaryOracleCircuit.toCircuit ((V.description x.length).width + 1) U
              ((toRealUCodes (V.description x.length).width
                (V.description x.length).instructions).map realUInstToGate))
            (glue (realWitnessEmb V x.length) z
              (inputState ((V.description x.length).width + 1) x))) := by
    change restrictOutcomes _ (Circuit.eval _ (embedState _ _ (ket z))) = _
    rw [embedState_ket]
    rfl
  rw [realAcceptOp, LinearMap.comp_apply, LinearMap.adjoint_inner_right, hmap, hmap,
    inner_restrictOutcomes, sum_accepting_star_run_realU_mul_run U qAction hqLen hqEval _
      (wellFormed_toRealUCodes (V.wellFormed x.length).instructions) (Nat.succ_pos _),
    ofFn_glue_realWitnessEmb, ofFn_glue_realWitnessEmb, realUHadamardCount_toRealUCodes]

/-- **Closed-path trace gap** of a realified unitary-oracle verifier `V` with monomial query action
`qAction` on input `x` and exponent `d`: the integer `2^{hd} Re Tr(Q_x^d)` computed as a sum over
closed paths of length `d` through `(m + 1)`-bit realified witness strings of products of pair
gaps. -/
noncomputable def realTraceGap
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (V : UniformUnitaryOracleVerifierFamily) (x : List Bool) (d : ℕ) : ℤ :=
  ∑ p : Fin (d + 1) → Fin ((V.description x.length).witnessLength + 1) → Bool,
    if p 0 = p (Fin.last d) then
      ∏ i : Fin d, realPairGap qAction
        (toRealUCodes (V.description x.length).width (V.description x.length).instructions)
        (realReg (V.description x.length).width (V.description x.length).witnessLength x
          (List.ofFn (p i.castSucc)))
        (realReg (V.description x.length).width (V.description x.length).witnessLength x
          (List.ofFn (p i.succ)))
    else 0

/-- **`Re Tr(Q_x^d) = realTraceGap qAction V x d / 2^{hd}`**: exact trace-of-powers identity for
any real monomial unitary oracle `U`. -/
theorem re_trace_realAcceptOp_pow (V : UniformUnitaryOracleVerifierFamily) (U : UnitaryOracle)
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (hqLen : ∀ q s, (qAction q s).1.length = s.length)
    (hqEval : ∀ {k : ℕ} (q : UnitaryOracleQueryCode) (hq : q.WellFormed k) (z : Fin k → Bool),
      ∃ z' : Fin k → Bool, List.ofFn z' = (qAction q (List.ofFn z)).1 ∧
        (q.toPlacedGate U hq).eval (ket z) =
          (if (qAction q (List.ofFn z)).2 then (-1 : ℂ) else 1) • ket z')
    (x : List Bool) (d : ℕ) :
    RCLike.re (LinearMap.trace ℂ _ (realAcceptOp V U x ^ d)) =
      (realTraceGap qAction V x d : ℝ) /
        2 ^ (realHadamardCount (V.description x.length).instructions * d) := by
  have htr :
      LinearMap.trace ℂ _ (realAcceptOp V U x ^ d) =
        (realTraceGap qAction V x d : ℂ) /
          2 ^ (realHadamardCount (V.description x.length).instructions * d) := by
    rw [LinearMap.trace_pow_eq_sum (EuclideanSpace.basisFun _ ℂ), realTraceGap, Int.cast_sum,
      sum_div]
    refine sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [Int.cast_prod, pow_mul,
        ← Fin.prod_const d ((2 : ℂ) ^ realHadamardCount (V.description x.length).instructions),
        ← prod_div_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
      exact inner_ket_realAcceptOp_ket V U qAction hqLen hqEval x _ _
    · simp
  rw [htr]
  simpa using Complex.ofReal_re ((realTraceGap qAction V x d : ℝ) /
    2 ^ (realHadamardCount (V.description x.length).instructions * d))

/-- **Completeness trace-power bound**: if some unit witness is accepted with probability at least
`c ≥ 0`, then `c^d * 2^{hd} ≤ realTraceGap qAction V x d`. -/
theorem pow_mul_le_realTraceGap (V : UniformUnitaryOracleVerifierFamily) (U : UnitaryOracle)
    (hU : ∀ k y x, ((U k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (hqLen : ∀ q s, (qAction q s).1.length = s.length)
    (hqEval : ∀ {k : ℕ} (q : UnitaryOracleQueryCode) (hq : q.WellFormed k) (z : Fin k → Bool),
      ∃ z' : Fin k → Bool, List.ofFn z' = (qAction q (List.ofFn z)).1 ∧
        (q.toPlacedGate U hq).eval (ket z) =
          (if (qAction q (List.ofFn z)).2 then (-1 : ℂ) else 1) • ket z')
    (x : List Bool) {c : ℝ} (hc : 0 ≤ c)
    (h : ∃ ψ : Qubits (V.description x.length).witnessLength,
      ‖ψ‖ = 1 ∧ c ≤ V.acceptProb U x ψ) (d : ℕ) :
    c ^ d * 2 ^ (realHadamardCount (V.description x.length).instructions * d) ≤
      realTraceGap qAction V x d := by
  obtain ⟨ψ, hψ, hcψ⟩ := h
  have hΦ : ‖realEncode ψ‖ = 1 := (norm_realEncode ψ).trans hψ
  have hle : c ≤ RCLike.re (inner ℂ (realEncode ψ) (realAcceptOp V U x (realEncode ψ))) := by
    rwa [re_inner_realAcceptOp_realEncode V U hU]
  have hpow := (isPositive_realAcceptOp V U x).pow_le_re_trace_pow hΦ hc hle d
  rwa [re_trace_realAcceptOp_pow V U qAction hqLen hqEval, le_div_iff₀ (by positivity)] at hpow

/-- **Soundness trace-power bound**: if every unit witness is accepted with probability at most `s`,
then `realTraceGap qAction V x d ≤ 2^{m + 1} * s^d * 2^{hd}`. -/
theorem realTraceGap_le (V : UniformUnitaryOracleVerifierFamily) (U : UnitaryOracle)
    (hU : ∀ k y x, ((U k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (hqLen : ∀ q s, (qAction q s).1.length = s.length)
    (hqEval : ∀ {k : ℕ} (q : UnitaryOracleQueryCode) (hq : q.WellFormed k) (z : Fin k → Bool),
      ∃ z' : Fin k → Bool, List.ofFn z' = (qAction q (List.ofFn z)).1 ∧
        (q.toPlacedGate U hq).eval (ket z) =
          (if (qAction q (List.ofFn z)).2 then (-1 : ℂ) else 1) • ket z')
    (x : List Bool) {s : ℝ}
    (h : ∀ ψ : Qubits (V.description x.length).witnessLength,
      ‖ψ‖ = 1 → V.acceptProb U x ψ ≤ s) (d : ℕ) :
    (realTraceGap qAction V x d : ℝ) ≤
      2 ^ ((V.description x.length).witnessLength + 1) * s ^ d *
        2 ^ (realHadamardCount (V.description x.length).instructions * d) := by
  have hpow := (isPositive_realAcceptOp V U x).re_trace_pow_le
    (fun Φ hΦ => re_inner_realAcceptOp_le V U hU x h Φ hΦ) d
  rwa [re_trace_realAcceptOp_pow V U qAction hqLen hqEval, div_le_iff₀ (by positivity),
    finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at hpow

/-- **Nonnegativity of `realTraceGap`**: since `realAcceptOp V U x` is positive, every power has
nonnegative integer trace gap. -/
theorem realTraceGap_nonneg (V : UniformUnitaryOracleVerifierFamily) (U : UnitaryOracle)
    (hU : ∀ k y x, ((U k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (hqLen : ∀ q s, (qAction q s).1.length = s.length)
    (hqEval : ∀ {k : ℕ} (q : UnitaryOracleQueryCode) (hq : q.WellFormed k) (z : Fin k → Bool),
      ∃ z' : Fin k → Bool, List.ofFn z' = (qAction q (List.ofFn z)).1 ∧
        (q.toPlacedGate U hq).eval (ket z) =
          (if (qAction q (List.ofFn z)).2 then (-1 : ℂ) else 1) • ket z')
    (x : List Bool) (d : ℕ) :
    0 ≤ realTraceGap qAction V x d := by
  have hlow := pow_mul_le_realTraceGap V U hU qAction hqLen hqEval x (c := 0) le_rfl
    ⟨ket 0, norm_ket _, V.acceptProb_nonneg _ _ _⟩ d
  have hnn : (0 : ℝ) ≤ realTraceGap qAction V x d :=
    (mul_nonneg (pow_nonneg le_rfl _) (by positivity)).trans hlow
  exact_mod_cast hnn

/-- **Two-sided trace-of-powers eigenvalue gap** for any real monomial unitary oracle on a finite
instance `x`: if some unit witness achieves acceptance probability `≥ c ≥ 0` and every unit witness
achieves acceptance probability `≤ s`, then `c^d ≤ Re Tr(Q_x^d) ≤ 2^{m + 1} s^d`. -/
theorem re_trace_realAcceptOp_pow_bounds (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle)
    (hU : ∀ k y x, ((U k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (hqLen : ∀ q s, (qAction q s).1.length = s.length)
    (hqEval : ∀ {k : ℕ} (q : UnitaryOracleQueryCode) (hq : q.WellFormed k) (z : Fin k → Bool),
      ∃ z' : Fin k → Bool, List.ofFn z' = (qAction q (List.ofFn z)).1 ∧
        (q.toPlacedGate U hq).eval (ket z) =
          (if (qAction q (List.ofFn z)).2 then (-1 : ℂ) else 1) • ket z')
    (x : List Bool) {c s : ℝ} (hc : 0 ≤ c)
    (hcomp : ∃ ψ : Qubits (V.description x.length).witnessLength,
      ‖ψ‖ = 1 ∧ c ≤ V.acceptProb U x ψ)
    (hsound : ∀ ψ : Qubits (V.description x.length).witnessLength,
      ‖ψ‖ = 1 → V.acceptProb U x ψ ≤ s) (d : ℕ) :
    c ^ d ≤ RCLike.re (LinearMap.trace ℂ _ (realAcceptOp V U x ^ d)) ∧
      RCLike.re (LinearMap.trace ℂ _ (realAcceptOp V U x ^ d)) ≤
        2 ^ ((V.description x.length).witnessLength + 1) * s ^ d := by
  have hden : (0 : ℝ) < 2 ^ (realHadamardCount (V.description x.length).instructions * d) := by
    positivity
  rw [re_trace_realAcceptOp_pow V U qAction hqLen hqEval, le_div_iff₀ hden, div_le_iff₀ hden]
  exact ⟨pow_mul_le_realTraceGap V U hU qAction hqLen hqEval x hc hcomp d,
    realTraceGap_le V U hU qAction hqLen hqEval x hsound d⟩

end Cslib.Quantum

namespace Cslib.Complexity

open Finset Probability Quantum _root_.Turing.MultiTapeTM

/-! ### Shared `FP^A` path-loop certification and `GapP^A` trace-gap membership -/

/-- Loop state `(gates, state, path, sign)` for stepping through a realified unitary trace. -/
private structure RealPathLoopState where
  /-- Remaining realified unitary and oracle instructions to execute. -/
  gates : List RealUInst
  /-- Current computational-basis state bitstring. -/
  state : List Bool
  /-- Remaining path coin bitstring for branching gates. -/
  path : List Bool
  /-- Accumulated real phase sign (`false` = `+1`, `true` = `−1`). -/
  sign : Bool

/-- Private right-nested `encProd` framing for `RealPathLoopState`: `gates`
(`encList encRealUInst`), `state` (`encBits`), `path` (`encBits`), and `sign` (`encBool`) in
field order, matching
`encProd (encList encRealUInst) (encProd encBits (encProd encBits encBool))` bit-for-bit. -/
private enc_structure encRealPathLoopState : RealPathLoopState where
  gates : (encList encRealUInst), state : encBits, path : encBits, sign : encBool

private def realPathLoopPopStep
    (qProg : UnitaryOracleQueryCode × List Bool → WordQueryComp Unit (List Bool × Bool))
    (st : RealPathLoopState) : WordQueryComp Unit RealPathLoopState :=
  match st.gates with
  | [] => pure st
  | .inl g :: rest =>
    let (s', π', σ') := pathStep (st.state, st.path, st.sign) g
    pure ⟨rest, s', π', σ'⟩
  | .inr q :: rest =>
    (fun (s', b) => ⟨rest, s', st.path, st.sign ^^ b⟩) <$> qProg (q, st.state)

private theorem interpret_realPathLoopPopStep (A : Set (List Bool))
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (qProg : UnitaryOracleQueryCode × List Bool → WordQueryComp Unit (List Bool × Bool))
    (hqProg_interp : ∀ q s,
      OracleComp.interpret (m := Id) (languageOracle A) (qProg (q, s)) = qAction q s)
    (st : RealPathLoopState) :
    OracleComp.interpret (m := Id) (languageOracle A) (realPathLoopPopStep qProg st) =
      match st.gates with
      | [] => st
      | inst :: rest =>
        let (s', π', σ') := realPathStep qAction (st.state, st.path, st.sign) inst
        ⟨rest, s', π', σ'⟩ := by
  rcases st with ⟨_ | ⟨g | q, rest⟩, s, π, σ⟩
  · rfl
  · rfl
  · simp only [realPathLoopPopStep, realPathStep, OracleComp.interpret_map]
    change (⟨rest,
      (OracleComp.interpret (m := Id) (languageOracle A) (qProg (q, s))).1,
      π,
      σ ^^ (OracleComp.interpret (m := Id) (languageOracle A) (qProg (q, s))).2⟩ :
      RealPathLoopState) = _
    rw [hqProg_interp]

private theorem iterate_interpret_realPathLoopPopStep (A : Set (List Bool))
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (qProg : UnitaryOracleQueryCode × List Bool → WordQueryComp Unit (List Bool × Bool))
    (hqProg_interp : ∀ q s,
      OracleComp.interpret (m := Id) (languageOracle A) (qProg (q, s)) = qAction q s)
    (gs : List RealUInst) (s π : List Bool) (σ : Bool) :
    OracleComp.interpret (m := Id) (languageOracle A)
      (OracleComp.iterate gs.length (realPathLoopPopStep qProg) ⟨gs, s, π, σ⟩) =
      let (s', π', σ') := gs.foldl (realPathStep qAction) (s, π, σ)
      ⟨[], s', π', σ'⟩ := by
  induction gs generalizing s π σ with
  | nil => rfl
  | cons inst rest ih =>
    rw [List.length_cons, OracleComp.iterate_succ_bind, OracleComp.interpret_bind]
    change OracleComp.interpret (m := Id) (languageOracle A)
      (OracleComp.iterate rest.length (realPathLoopPopStep qProg)
        (OracleComp.interpret (m := Id) (languageOracle A)
          (realPathLoopPopStep qProg ⟨inst :: rest, s, π, σ⟩))) = _
    rw [interpret_realPathLoopPopStep A qAction qProg hqProg_interp, List.foldl_cons]
    dsimp only
    rcases realPathStep qAction (s, π, σ) inst with ⟨s₁, π₁, σ₁⟩
    exact ih s₁ π₁ σ₁

private theorem length_encRealPathLoopState_step_le
    (qProg : UnitaryOracleQueryCode × List Bool → WordQueryComp Unit (List Bool × Bool))
    (hqProg_len : ∀ q s res,
      res ∈ OracleComp.support (OracleComp.interpret ProbOracleComp.query (qProg (q, s))) →
        res.1.length ≤ s.length)
    (st next : RealPathLoopState)
    (hnext : next ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query (realPathLoopPopStep qProg st))) :
    (encRealPathLoopState next).length ≤ (encRealPathLoopState st).length + 0 := by
  rcases st with ⟨_ | ⟨g | q, rest⟩, s, π, σ⟩
  · dsimp only [realPathLoopPopStep] at hnext
    rw [OracleComp.interpret_pure] at hnext
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hnext
    omega
  · dsimp only [realPathLoopPopStep] at hnext
    rw [OracleComp.interpret_pure] at hnext
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hnext
    have htail : (encList encRealUInst rest).length <
        (encList encRealUInst (Sum.inl g :: rest)).length := by
      simp only [encList_cons, List.length_append, length_delimit]; omega
    have hp : (encProd encBits (encProd encBits encBool) (pathStep (s, π, σ) g)).length ≤
        (encProd encBits (encProd encBits encBool) (s, π, σ)).length := by
      obtain ⟨_ | _, t, cs⟩ := g <;> simp [pathStep]
    rcases hps : pathStep (s, π, σ) g with ⟨s', π', σ'⟩
    rw [hps] at hp
    enc_len [encRealPathLoopState_apply, encRealPathLoopStateFields] at hp ⊢
  · dsimp only [realPathLoopPopStep] at hnext
    have htail : (encList encRealUInst rest).length <
        (encList encRealUInst (Sum.inr q :: rest)).length := by
      simp only [encList_cons, List.length_append, length_delimit]; omega
    rw [OracleComp.interpret_map] at hnext
    obtain ⟨res, hres, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
    have hlen := hqProg_len q s res hres
    enc_len [encRealPathLoopState_apply, encRealPathLoopStateFields]

private theorem computableInPolyTimeWithOracle_realPathRun {γ : Type} {encIn : γ ↪ List Bool}
    (A : Set (List Bool))
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (qProg : UnitaryOracleQueryCode × List Bool → WordQueryComp Unit (List Bool × Bool))
    (hqProg_ppt : IsOraclePPTOn (encProd encUnitaryOracleQueryCode encBits)
      (encProd encBits encBool)
      (fun p => OracleComp.interpret ProbOracleComp.query (qProg p)))
    (hqProg_len : ∀ q s res,
      res ∈ OracleComp.support (OracleComp.interpret ProbOracleComp.query (qProg (q, s))) →
        res.1.length ≤ s.length)
    (hqProg_interp : ∀ q s,
      OracleComp.interpret (m := Id) (languageOracle A) (qProg (q, s)) = qAction q s)
    {gs : γ → List RealUInst} {x π : γ → List Bool}
    (hgs : ComputableInPolyTime gs encIn (encList encRealUInst))
    (hx : ComputableInPolyTime x encIn encBits)
    (hπ : ComputableInPolyTime π encIn encBits) :
    ComputableInPolyTimeWithOracle A (fun c => realPathRun qAction (gs c) (x c) (π c))
      encIn (encProd encBits encBool) := by
  let defaultInst : RealUInst := Sum.inl (false, 0, [])
  let defaultQ : UnitaryOracleQueryCode := ⟨false, none, []⟩
  have hstep_eq (st : RealPathLoopState) :
      OracleComp.interpret ProbOracleComp.query (realPathLoopPopStep qProg st) =
      if st.gates.isEmpty then pure st
      else if ((st.gates.headD defaultInst).getLeft?).isSome then
        let (s', π', σ') := pathStep (st.state, st.path, st.sign)
          (((st.gates.headD defaultInst).getLeft?).getD (false, 0, []))
        pure ⟨st.gates.tail, s', π', σ'⟩
      else
        let q := ((st.gates.headD defaultInst).getRight?).getD defaultQ
        (fun (s', b) => ⟨st.gates.tail, s', st.path, st.sign ^^ b⟩) <$>
          OracleComp.interpret ProbOracleComp.query (qProg (q, st.state)) := by
    rcases st with ⟨_ | ⟨g | q, rest⟩, s, π', σ⟩
    · rfl
    · rfl
    · simp only [realPathLoopPopStep, List.isEmpty_cons, List.headD_cons, Sum.getLeft?_inr,
        Option.isSome_none, List.tail_cons, Sum.getRight?_inr, Option.getD_some,
        Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_map]
  have hstep_ppt : IsOraclePPTOn encRealPathLoopState encRealPathLoopState
      (fun st => OracleComp.interpret ProbOracleComp.query (realPathLoopPopStep qProg st)) := by
    have hst : ComputableInPolyTime (id : RealPathLoopState → RealPathLoopState)
        encRealPathLoopState encRealPathLoopState := ComputableInPolyTime.id'
    have hlist := encRealPathLoopState_gates_polyTime hst
    have hs := encRealPathLoopState_state_polyTime hst
    have hpi := encRealPathLoopState_path_polyTime hst
    have hsig := encRealPathLoopState_sign_polyTime hst
    have hinner := hs.prod (hpi.prod hsig)
    have htail : ComputableInPolyTime (fun st : RealPathLoopState => st.gates.tail)
        encRealPathLoopState (encList encRealUInst) := by fun_prop
    have hhd : ComputableInPolyTime (fun st : RealPathLoopState => st.gates.headD defaultInst)
        encRealPathLoopState encRealUInst :=
      (ComputableInPolyTime.headD (encA := encRealUInst) defaultInst).comp hlist
    have hleft : ComputableInPolyTime
        (fun st : RealPathLoopState => (st.gates.headD defaultInst).getLeft?)
        encRealPathLoopState (encOption encGateCode) :=
      ComputableInPolyTime.sumGetLeft? hhd
    have hright : ComputableInPolyTime
        (fun st : RealPathLoopState => (st.gates.headD defaultInst).getRight?)
        encRealPathLoopState (encOption encUnitaryOracleQueryCode) :=
      ComputableInPolyTime.sumGetRight? hhd
    have hgetG : ComputableInPolyTime
        (fun st : RealPathLoopState =>
          ((st.gates.headD defaultInst).getLeft?).getD (false, 0, []))
        encRealPathLoopState encGateCode := by fun_prop
    have hpstep := computableInPolyTime_pathStep.comp (hinner.prod hgetG)
    have hq : ComputableInPolyTime
        (fun st : RealPathLoopState =>
          ((st.gates.headD defaultInst).getRight?).getD defaultQ)
        encRealPathLoopState encUnitaryOracleQueryCode := by fun_prop
    have hupd : ComputableInPolyTime
        (fun p : RealPathLoopState × (List Bool × Bool) =>
          (⟨p.1.gates.tail, p.2.1, p.1.path, p.1.sign ^^ p.2.2⟩ : RealPathLoopState))
        (encProd encRealPathLoopState (encProd encBits encBool)) encRealPathLoopState := by
      have hp0 := ComputableInPolyTime.fst encRealPathLoopState (encProd encBits encBool)
      have hres := ComputableInPolyTime.snd encRealPathLoopState (encProd encBits encBool)
      exact encRealPathLoopState_mk_polyTime (htail.comp hp0) hres.fst' (hpi.comp hp0)
        (ComputableInPolyTime.bool_xor.comp ((hsig.comp hp0).prod hres.snd'))
    have hgate : ComputableInPolyTime
        (fun st : RealPathLoopState =>
          let (s', π', σ') := pathStep (st.state, st.path, st.sign)
            (((st.gates.headD defaultInst).getLeft?).getD (false, 0, []))
          (⟨st.gates.tail, s', π', σ'⟩ : RealPathLoopState))
        encRealPathLoopState encRealPathLoopState :=
      encRealPathLoopState_mk_polyTime htail hpstep.fst' hpstep.snd'.fst' hpstep.snd'.snd'
    simp only [hstep_eq]
    refine IsOraclePPTOn.cond (by fun_prop) hst.isOraclePPTOn ?_
    refine IsOraclePPTOn.cond (ComputableInPolyTime.optionIsSome hleft)
      hgate.isOraclePPTOn ?_
    exact (hqProg_ppt.preprocess (hq.prod hs)).map_with hupd
  have hcount : ComputableInPolyTime (fun c => (gs c).length) encIn encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun c => (⟨gs c, x c, π c, false⟩ : RealPathLoopState))
      encIn encRealPathLoopState :=
    encRealPathLoopState_mk_polyTime hgs hx hπ (.const false)
  have hiter_ppt := IsOraclePPTOn.iterate_of_bounded_growth hcount hinit hstep_ppt
    (growth := 0) (length_encRealPathLoopState_step_le qProg hqProg_len)
  have hprog_ppt : IsOraclePPTOn encIn encRealPathLoopState
      (fun c => OracleComp.interpret ProbOracleComp.query
        (OracleComp.iterate (gs c).length (realPathLoopPopStep qProg)
          ⟨gs c, x c, π c, false⟩)) := by
    simpa only [OracleComp.interpret_iterate] using hiter_ppt
  have hraw : ComputableInPolyTimeWithOracle A
      (fun c =>
        let (s', π', σ') := (gs c).foldl (realPathStep qAction) (x c, π c, false)
        (⟨[], s', π', σ'⟩ : RealPathLoopState))
      encIn encRealPathLoopState :=
    ⟨fun c => OracleComp.iterate (gs c).length (realPathLoopPopStep qProg)
        ⟨gs c, x c, π c, false⟩,
     hprog_ppt,
     fun c => iterate_interpret_realPathLoopPopStep A qAction qProg hqProg_interp
       (gs c) (x c) (π c) false⟩
  convert hraw.map (g := fun st : RealPathLoopState => (st.state, st.sign))
    (output := encProd encBits encBool) (by fun_prop) using 1
  funext c
  unfold realPathRun
  rcases (gs c).foldl (realPathStep qAction) (x c, π c, false) with ⟨s, _, σ⟩
  rfl

private theorem computableInPolyTime_realHadamardCount_verifier {α : Type} {enc : α ↪ List Bool}
    (V : UniformUnitaryOracleVerifierFamily) :
    ComputableInPolyTime
      (fun a : α => realHadamardCount (V.description (enc a).length).instructions)
      enc encUnary := by
  open scoped UnitaryOracleCircuitDescription in
  have hdesc : ComputableInPolyTime (fun a : α => V.description (enc a).length)
      enc encUnitaryOracleCircuitDescription :=
    V.computableInPolyTime_description.comp (ComputableInPolyTime.encoding_length enc)
  have hW : ComputableInPolyTime (fun a : α => (V.description (enc a).length).width)
      enc encUnary := by fun_prop
  have hgs : ComputableInPolyTime
      (fun a : α => toRealUCodes (V.description (enc a).length).width
        (V.description (enc a).length).instructions)
      enc (encList encRealUInst) :=
    computableInPolyTime_toRealUCodes hW (by fun_prop)
  have hpred : ComputableInPolyTime
      (fun inst : RealUInst => inst.elim (fun g => g.1) (fun _ => false))
      encRealUInst encBool :=
    ComputableInPolyTime.sumElim (by fun_prop) (.const false)
  have hcount : ComputableInPolyTime
      (fun a : α => realUHadamardCount (toRealUCodes (V.description (enc a).length).width
        (V.description (enc a).length).instructions))
      enc encUnary := by
    simp only [realUHadamardCount_eq_countP]
    exact ComputableInPolyTime.countPWithInput hgs (hpred.comp (ComputableInPolyTime.snd _ _))
  simpa only [realUHadamardCount_toRealUCodes] using hcount

private theorem interpret_mapM {m : Type → Type} [Monad m] [LawfulMonad m]
    {ι α β : Type} {spec : OracleSpec ι} (oracle : (q : ι) → m (spec q))
    (f : α → OracleComp spec β) (xs : List α) :
    OracleComp.interpret oracle (xs.mapM f) =
      xs.mapM (fun a => OracleComp.interpret oracle (f a)) := by
  induction xs with
  | nil => simp [OracleComp.interpret_pure]
  | cons a xs ih =>
    simp only [List.mapM_cons, OracleComp.interpret_bind, OracleComp.interpret_pure, ih]

private theorem mapM_id_eq_map {α β : Type} (f : α → β) (xs : List α) :
    xs.mapM (m := Id) f = xs.map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mapM_cons, List.map_cons, ih]
    rfl

private theorem gapPWithOracle_zero_mem {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)} :
    (0 : α → ℤ) ∈ GapPWithOracle A enc :=
  ⟨0, SharpPWithOracle.zero_mem, 0, SharpPWithOracle.zero_mem, fun _ => by simp⟩

private theorem gapPWithOracle_add_mem {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}
    {g₁ g₂ : α → ℤ} (h₁ : g₁ ∈ GapPWithOracle A enc) (h₂ : g₂ ∈ GapPWithOracle A enc) :
    g₁ + g₂ ∈ GapPWithOracle A enc := by
  obtain ⟨f₁, hf₁, f₂, hf₂, hg₁⟩ := h₁
  obtain ⟨f₃, hf₃, f₄, hf₄, hg₂⟩ := h₂
  refine ⟨f₁ + f₃, SharpPWithOracle.add_mem hf₁ hf₃, f₂ + f₄, SharpPWithOracle.add_mem hf₂ hf₄,
    fun a => ?_⟩
  rw [Pi.add_apply, hg₁ a, hg₂ a, Pi.add_apply, Pi.add_apply]
  push_cast
  ring

private theorem gapPWithOracle_mul_mem {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}
    {g₁ g₂ : α → ℤ} (h₁ : g₁ ∈ GapPWithOracle A enc) (h₂ : g₂ ∈ GapPWithOracle A enc) :
    g₁ * g₂ ∈ GapPWithOracle A enc := by
  obtain ⟨f₁, hf₁, f₂, hf₂, hg₁⟩ := h₁
  obtain ⟨f₃, hf₃, f₄, hf₄, hg₂⟩ := h₂
  refine ⟨f₁ * f₃ + f₂ * f₄,
    SharpPWithOracle.add_mem (SharpPWithOracle.mul_mem hf₁ hf₃) (SharpPWithOracle.mul_mem hf₂ hf₄),
    f₁ * f₄ + f₂ * f₃,
    SharpPWithOracle.add_mem (SharpPWithOracle.mul_mem hf₁ hf₄) (SharpPWithOracle.mul_mem hf₂ hf₃),
    fun a => ?_⟩
  simp only [Pi.mul_apply, Pi.add_apply, hg₁ a, hg₂ a]
  push_cast
  ring

private theorem sharpPWithOracle_ite_mem {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}
    {c : α → Bool} {f g : α → ℕ}
    (hc : ComputableInPolyTime c enc encBool)
    (hf : f ∈ SharpPWithOracle A enc) (hg : g ∈ SharpPWithOracle A enc) :
    (fun a => if c a then f a else g a) ∈ SharpPWithOracle A enc := by
  have htrue : (fun a => (c a).toNat) ∈ SharpPWithOracle A enc :=
    mem_SharpPWithOracle_of_polyTime
      (((ComputableInPolyTime.of_finite Bool.toNat).comp hc).computableInPolyTimeWithOracle A)
  have hfalse : (fun a => (!c a).toNat) ∈ SharpPWithOracle A enc :=
    mem_SharpPWithOracle_of_polyTime
      (((ComputableInPolyTime.of_finite (fun b : Bool => (!b).toNat)).comp hc
        ).computableInPolyTimeWithOracle A)
  convert SharpPWithOracle.add_mem (SharpPWithOracle.mul_mem htrue hf)
    (SharpPWithOracle.mul_mem hfalse hg) using 1
  funext a
  cases h : c a <;> simp [h]

private theorem gapPWithOracle_ite_mem {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}
    {c : α → Bool} {f g : α → ℤ}
    (hc : ComputableInPolyTime c enc encBool)
    (hf : f ∈ GapPWithOracle A enc) (hg : g ∈ GapPWithOracle A enc) :
    (fun a => if c a then f a else g a) ∈ GapPWithOracle A enc := by
  obtain ⟨f₁, hf₁, f₂, hf₂, hf⟩ := hf
  obtain ⟨g₁, hg₁, g₂, hg₂, hg⟩ := hg
  refine ⟨_, sharpPWithOracle_ite_mem hc hf₁ hg₁, _, sharpPWithOracle_ite_mem hc hf₂ hg₂,
    fun a => ?_⟩
  cases h : c a
  · simpa only [h, Bool.false_eq_true, ↓reduceIte] using hg a
  · simpa only [h, ↓reduceIte] using hf a

private theorem computableInPolyTimeWithOracle_indexedProductVerifier
    {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}
    {r k : α → ℕ} {V : (α × ℕ) × List Bool → Bool}
    (hr : ComputableInPolyTime r enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hV : ComputableInPolyTimeWithOracle A V (encProd (encProd enc encUnary) encBits) encBool) :
    ComputableInPolyTimeWithOracle A (SharpP.indexedProductVerifier r k V)
      (encProd enc encBits) encBool := by
  obtain ⟨prog, hprog, hprog_eq⟩ := hV
  have hmapM : IsOraclePPTOn (encProd enc encBits) (encList encBool)
      (fun x : α × List Bool => (List.range (r x.1)).mapM fun i =>
        OracleComp.interpret ProbOracleComp.query
          (prog ((x.1, i), BitString.listRow (k x.1) i x.2))) := by
    refine IsOraclePPTOn.mapM_with_of_bounded_output (0 : ℕ)
      (list := fun x : α × List Bool => List.range (r x.1)) (by fun_prop)
      (hprog.preprocess (input := encProd (encProd enc encBits) encUnary)
        (prepare := fun p : (α × List Bool) × ℕ =>
          ((p.1.1, p.2), BitString.listRow (k p.1.1) p.2 p.1.2)) (by fun_prop))
      (bound := fun _ => 1) (.const 1) fun _ _ res _ => by
        simp only [encBool_apply, List.length_singleton, le_refl]
  have hlist : ComputableInPolyTimeWithOracle A
      (fun x : α × List Bool =>
        (List.range (r x.1)).map fun i => V ((x.1, i), BitString.listRow (k x.1) i x.2))
      (encProd enc encBits) (encList encBool) := by
    refine ⟨fun x => (List.range (r x.1)).mapM fun i =>
        prog ((x.1, i), BitString.listRow (k x.1) i x.2), ?_, fun x => ?_⟩
    · simpa only [interpret_mapM] using hmapM
    · rw [interpret_mapM, mapM_id_eq_map]
      exact List.map_congr_left fun i _ => hprog_eq _
  convert hlist.map (g := fun bs : List Bool => bs.all id) (output := encBool) (by fun_prop) using 1
  funext x
  simp only [SharpP.indexedProductVerifier, List.all_map]
  rfl

private theorem sharpPWithOracle_prod_range_mem
    {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}
    {f : α × ℕ → ℕ} {r : α → ℕ}
    (hf : f ∈ SharpPWithOracle A (encProd enc encUnary))
    (hr : ComputableInPolyTime r enc encUnary) :
    (fun a => ∏ i ∈ range (r a), f (a, i)) ∈ SharpPWithOracle A enc := by
  obtain ⟨p, V, hV, hf⟩ := hf
  let width : α × ℕ → ℕ := fun x => p.eval ((encProd enc encUnary) x).length
  let k : α → ℕ := fun a => p.eval (2 * (enc a).length + 1 + r a)
  let W := padVerifier width V
  have hk : ComputableInPolyTime k enc encUnary := by dsimp [k]; fun_prop
  have hwidth : ComputableInPolyTime width (encProd enc encUnary) encUnary := by
    dsimp [width]; fun_prop
  have hW : ComputableInPolyTimeWithOracle A W
      (encProd (encProd enc encUnary) encBits) encBool :=
    computableInPolyTimeWithOracle_padVerifier hwidth hV
  convert mem_SharpPWithOracle_of_polyTime_length
    (computableInPolyTimeWithOracle_indexedProductVerifier hr hk hW)
    (ComputableInPolyTime.unary_mul.comp (hr.prod hk)) using 1
  ext a
  change _ = acceptCount (SharpP.indexedProductVerifier r k W) a (r a * k a)
  rw [SharpP.acceptCount_indexedProductVerifier]
  apply prod_congr rfl
  intro i hi
  have hle : width (a, i) ≤ k a := by
    simp only [width, k, length_encProd, encUnary_apply, List.length_replicate]
    exact p.eval_mono (by lia [mem_range.mp hi])
  rw [acceptCount_padVerifier_of_le width V hle, hf]

private theorem gapPWithOracle_prod_range_mem
    {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}
    {g : α × ℕ → ℤ} {r : α → ℕ}
    (hg : g ∈ GapPWithOracle A (encProd enc encUnary))
    (hr : ComputableInPolyTime r enc encUnary) :
    (fun a => ∏ i ∈ range (r a), g (a, i)) ∈ GapPWithOracle A enc := by
  obtain ⟨f₁, h₁, f₂, h₂, hg⟩ := hg
  let select : (α × List Bool) × ℕ → ℕ := fun x =>
    if x.1.2.getD x.2 false then f₂ (x.1.1, x.2) else f₁ (x.1.1, x.2)
  have hreindex : ComputableInPolyTime
      (fun x : (α × List Bool) × ℕ => (x.1.1, x.2))
      (encProd (encProd enc encBits) encUnary) (encProd enc encUnary) := by fun_prop
  have hselect : select ∈ SharpPWithOracle A (encProd (encProd enc encBits) encUnary) :=
    sharpPWithOracle_ite_mem (by fun_prop)
      (SharpPWithOracle.comp_mem h₂ hreindex) (SharpPWithOracle.comp_mem h₁ hreindex)
  have hprod := sharpPWithOracle_prod_range_mem hselect (hr.comp (.fst enc encBits))
  have hsign : ComputableInPolyTime
      (fun x : α × List Bool => (-1 : ℤ) ^ x.2.countP id)
      (encProd enc encBits) encIntBin := by fun_prop
  have hsum := GapPWithOracle.sum_bits_mem
    (gapPWithOracle_mul_mem
      (mem_GapPWithOracle_of_polyTime (hsign.computableInPolyTimeWithOracle A))
      (SharpPWithOracle.natCast_mem_GapPWithOracle hprod)) hr
  convert hsum using 1
  ext a
  rw [← Fin.prod_univ_eq_prod_range]
  simp only [hg]
  rw [prod_sub_eq_sum]
  apply sum_congr rfl
  intro w _
  simp only [Pi.mul_apply, Function.comp_apply, Nat.cast_prod]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro i _
  simp [select, List.getD, i.isLt]

/-- **The closed-path trace gap of any `FP^A`-simulable real monomial unitary-oracle verifier is in
`GapPWithOracle A`** for every polynomial-time unary exponent `d`. -/
theorem realTraceGap_mem_GapPWithOracle {α : Type} {enc : α ↪ List Bool}
    (A : Set (List Bool)) (V : UniformUnitaryOracleVerifierFamily)
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (qProg : UnitaryOracleQueryCode × List Bool → WordQueryComp Unit (List Bool × Bool))
    (hqProg_ppt : IsOraclePPTOn (encProd encUnitaryOracleQueryCode encBits)
      (encProd encBits encBool)
      (fun p => OracleComp.interpret ProbOracleComp.query (qProg p)))
    (hqProg_len : ∀ q s res,
      res ∈ OracleComp.support (OracleComp.interpret ProbOracleComp.query (qProg (q, s))) →
        res.1.length ≤ s.length)
    (hqProg_interp : ∀ q s,
      OracleComp.interpret (m := Id) (languageOracle A) (qProg (q, s)) = qAction q s)
    {d : α → ℕ} (hd : ComputableInPolyTime d enc encUnary) :
    (fun a => realTraceGap qAction V (enc a) (d a)) ∈ GapPWithOracle A enc := by
  open scoped UnitaryOracleCircuitDescription in
  have hdesc : ComputableInPolyTime (fun a : α => V.description (enc a).length)
      enc encUnitaryOracleCircuitDescription :=
    V.computableInPolyTime_description.comp (ComputableInPolyTime.encoding_length enc)
  let W : α → ℕ := fun a => (V.description (enc a).length).width
  let m : α → ℕ := fun a => (V.description (enc a).length).witnessLength
  let gs : α → List RealUInst := fun a =>
    toRealUCodes (W a) (V.description (enc a).length).instructions
  let h : α → ℕ := fun a => realUHadamardCount (gs a)
  have hW : ComputableInPolyTime W enc encUnary := by dsimp only [W]; fun_prop
  have hm : ComputableInPolyTime m enc encUnary := by dsimp only [m]; fun_prop
  have hgs : ComputableInPolyTime gs enc (encList encRealUInst) :=
    computableInPolyTime_toRealUCodes hW (by fun_prop)
  have hh : ComputableInPolyTime h enc encUnary := by
    simpa only [h, gs, realUHadamardCount_toRealUCodes] using
      computableInPolyTime_realHadamardCount_verifier (enc := enc) V
  -- Step 1: pair gap as a `GapPWithOracle A` function on `((α × List Bool) × ℕ)`
  let encIdx := encProd (encProd enc encBits) encUnary
  let reg : (α × List Bool) × ℕ → List Bool := fun x =>
    realReg (W x.1.1) (m x.1.1) (enc x.1.1) (BitString.listBlock (m x.1.1 + 1) x.1.2 x.2)
  have hreg : ComputableInPolyTime reg encIdx encBits := by
    dsimp only [reg, realReg, BitString.listBlock]
    fun_prop
  let reg' : (α × List Bool) × ℕ → List Bool := fun x => reg (x.1, x.2 + 1)
  have hreg' : ComputableInPolyTime reg' encIdx encBits := hreg.comp (by fun_prop)
  let encProd2 := encProd (encProd encIdx encBits) encBits
  have hx2 : ComputableInPolyTime
      (fun p : (((α × List Bool) × ℕ) × List Bool) × List Bool => p.1.1) encProd2 encIdx :=
    (ComputableInPolyTime.fst encIdx encBits).comp (ComputableInPolyTime.fst _ _)
  have ha2 : ComputableInPolyTime
      (fun p : (((α × List Bool) × ℕ) × List Bool) × List Bool => p.fst.fst.fst.fst) encProd2 enc :=
    (ComputableInPolyTime.fst enc encBits).comp
      ((ComputableInPolyTime.fst (encProd enc encBits) encUnary).comp hx2)
  have hπ1 : ComputableInPolyTime
      (fun p : (((α × List Bool) × ℕ) × List Bool) × List Bool => p.1.2) encProd2 encBits :=
    (ComputableInPolyTime.snd encIdx encBits).comp (ComputableInPolyTime.fst _ _)
  have hπ2 : ComputableInPolyTime
      (fun p : (((α × List Bool) × ℕ) × List Bool) × List Bool => p.2) encProd2 encBits :=
    ComputableInPolyTime.snd _ _
  have hrun₁ := computableInPolyTimeWithOracle_realPathRun A qAction qProg hqProg_ppt hqProg_len
    hqProg_interp (hgs.comp ha2) (hreg.comp hx2) hπ1
  have hrun₂ := computableInPolyTimeWithOracle_realPathRun A qAction qProg hqProg_ppt hqProg_len
    hqProg_interp (hgs.comp ha2) (hreg'.comp hx2) hπ2
  let pairTerm : (List Bool × Bool) × (List Bool × Bool) → ℤ := fun rr =>
    if rr.1.1 = rr.2.1 ∧ rr.1.1.headD false = true then
      (if rr.1.2 ^^ rr.2.2 then -1 else 1) else 0
  have hpairTerm_pt : ComputableInPolyTime pairTerm
      (encProd (encProd encBits encBool) (encProd encBits encBool)) encIntBin := by
    dsimp only [pairTerm]
    fun_prop
  have hT_gap : (fun p : (((α × List Bool) × ℕ) × List Bool) × List Bool =>
      pairTerm (realPathRun qAction (gs p.fst.fst.fst.fst) (reg p.1.1) p.1.2,
                realPathRun qAction (gs p.fst.fst.fst.fst) (reg' p.1.1) p.2)) ∈
      GapPWithOracle A encProd2 :=
    mem_GapPWithOracle_of_polyTime ((hrun₁.prod hrun₂).map hpairTerm_pt)
  have hpairGap : (fun x : (α × List Bool) × ℕ => realPairGap qAction (gs x.1.1) (reg x) (reg' x)) ∈
      GapPWithOracle A encIdx := by
    have hha1 : ComputableInPolyTime (fun p : ((α × List Bool) × ℕ) × List Bool => h p.1.1.1)
        (encProd encIdx encBits) encUnary :=
      hh.comp ((ComputableInPolyTime.fst enc encBits).comp
        ((ComputableInPolyTime.fst (encProd enc encBits) encUnary).comp
          (ComputableInPolyTime.fst encIdx encBits)))
    have hha0 : ComputableInPolyTime (fun x : (α × List Bool) × ℕ => h x.1.1) encIdx encUnary :=
      hh.comp ((ComputableInPolyTime.fst enc encBits).comp
        (ComputableInPolyTime.fst (encProd enc encBits) encUnary))
    exact GapPWithOracle.sum_bits_mem (GapPWithOracle.sum_bits_mem hT_gap hha1) hha0
  -- Step 2: product over `d` steps and sum over closed paths of `(d + 1) * (m + 1)` bits
  have hprod := gapPWithOracle_prod_range_mem hpairGap
    (r := fun x : α × List Bool => d x.1) (by fun_prop)
  let closed : α × List Bool → Bool := fun x =>
    decide (BitString.listBlock (m x.1 + 1) x.2 0 = BitString.listBlock (m x.1 + 1) x.2 (d x.1))
  have hclosed : ComputableInPolyTime closed (encProd enc encBits) encBool := by
    dsimp only [closed, BitString.listBlock]
    fun_prop
  have hsum := GapPWithOracle.sum_bits_mem
    (gapPWithOracle_ite_mem hclosed hprod gapPWithOracle_zero_mem)
    (r := fun a => (d a + 1) * (m a + 1)) (by fun_prop)
  convert hsum using 2 with a
  rw [realTraceGap]
  refine (Fintype.sum_equiv BitString.blocksEquiv _ _ fun w => ?_).symm
  have hblock (i : ℕ) (hi : i < d a + 1) :
      BitString.listBlock (m a + 1) (List.ofFn w) i = List.ofFn (BitString.block w ⟨i, hi⟩) :=
    BitString.listBlock_ofFn w ⟨i, hi⟩
  rw [BitString.blocksEquiv_apply]
  refine if_congr ?_ ?_ rfl
  · change decide (_ = _) = true ↔ _
    rw [decide_eq_true_iff, hblock 0 (by omega), hblock (d a) (by omega), List.ofFn_inj]
    exact Iff.rfl
  · rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [gs, reg, reg']
    rw [hblock i (Nat.lt_succ_of_lt i.isLt), hblock (i + 1) (Nat.succ_lt_succ i.isLt)]
    rfl

/-! ### Bernoulli separation and `QMA^U ⊆ A₀PP^A` -/

/-- Intermediate oracle-independent step (not a standalone cited endpoint; instantiated in
`A0PPContainment.lean` and `Collapse.lean`): **`QMA^U ⊆ A₀PP^A`** for any caller-supplied
`FP^A`-simulable real monomial unitary oracle `U`. With realified witness width `m + 1` and trace
exponent `J = 2 (m + 2)`, setting `g₀ = 6^J · realTraceGap` and `T₀ = (3 · 2^h)^J` gives `T₀ < g₀`
on yes-instances (`c = 2 / 3`) and `0 ≤ g₀ ∧ 2 g₀ ≤ T₀` on no-instances (`s = 1 / 3`). Doubling to
`g = g₀ + g₀` and `T = 2 T₀ + 1` satisfies both strict inequalities of `A0PPWithOracle A`. -/
theorem QMAWithUnitaryOracle_subset_A0PPWithOracle_of_realMonomial {α : Type}
    (A : Set (List Bool)) (U : UnitaryOracle)
    (hU : ∀ k y x, ((U k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (hqLen : ∀ q s, (qAction q s).1.length = s.length)
    (hqEval : ∀ {k : ℕ} (q : UnitaryOracleQueryCode) (hq : q.WellFormed k) (z : Fin k → Bool),
      ∃ z' : Fin k → Bool, List.ofFn z' = (qAction q (List.ofFn z)).1 ∧
        (q.toPlacedGate U hq).eval (ket z) =
          (if (qAction q (List.ofFn z)).2 then (-1 : ℂ) else 1) • ket z')
    (qProg : UnitaryOracleQueryCode × List Bool → WordQueryComp Unit (List Bool × Bool))
    (hqProg_ppt : IsOraclePPTOn (encProd encUnitaryOracleQueryCode encBits)
      (encProd encBits encBool)
      (fun p => OracleComp.interpret ProbOracleComp.query (qProg p)))
    (hqProg_len : ∀ q s res,
      res ∈ OracleComp.support (OracleComp.interpret ProbOracleComp.query (qProg (q, s))) →
        res.1.length ≤ s.length)
    (hqProg_interp : ∀ q s,
      OracleComp.interpret (m := Id) (languageOracle A) (qProg (q, s)) = qAction q s)
    (enc : α ↪ List Bool) :
    QMAWithUnitaryOracle U enc ⊆ A0PPWithOracle A enc := by
  rintro L ⟨V, hV⟩
  open scoped UnitaryOracleCircuitDescription in
  have hdesc : ComputableInPolyTime (fun a : α => V.description (enc a).length)
      enc encUnitaryOracleCircuitDescription :=
    V.computableInPolyTime_description.comp (ComputableInPolyTime.encoding_length enc)
  let m : α → ℕ := fun a => (V.description (enc a).length).witnessLength
  let h : α → ℕ := fun a => realHadamardCount (V.description (enc a).length).instructions
  let J : α → ℕ := fun a => 2 * (m a + 2)
  have hm : ComputableInPolyTime m enc encUnary := by dsimp only [m]; fun_prop
  have hh : ComputableInPolyTime h enc encUnary :=
    computableInPolyTime_realHadamardCount_verifier (enc := enc) V
  have hJ : ComputableInPolyTime J enc encUnary := by dsimp only [J]; fun_prop
  let g₀ : α → ℤ := fun a => (6 : ℤ) ^ J a * realTraceGap qAction V (enc a) (J a)
  let T₀ : α → ℤ := fun a => ((3 : ℤ) * 2 ^ h a) ^ J a
  have h6J : ComputableInPolyTime (fun a : α => (6 : ℤ) ^ J a) enc encIntBin := by fun_prop
  have hT₀ : ComputableInPolyTime T₀ enc encIntBin := by dsimp only [T₀]; fun_prop
  have hg₀ : g₀ ∈ GapPWithOracle A enc :=
    gapPWithOracle_mul_mem
      (mem_GapPWithOracle_of_polyTime (h6J.computableInPolyTimeWithOracle A))
      (realTraceGap_mem_GapPWithOracle A V qAction qProg hqProg_ppt hqProg_len hqProg_interp hJ)
  have hT : ComputableInPolyTime (fun a => 2 * T₀ a + 1) enc encIntBin := by fun_prop
  refine ⟨g₀ + g₀, gapPWithOracle_add_mem hg₀ hg₀, fun a => 2 * T₀ a + 1,
    hT.computableInPolyTimeWithOracle A, fun a => ?_⟩
  have hTr : (T₀ a : ℝ) = (3 : ℝ) ^ J a * 2 ^ (h a * J a) := by
    simp only [T₀]
    push_cast
    rw [mul_pow, ← pow_mul]
  have hJpos : J a ≠ 0 := by dsimp only [J]; omega
  change (a ∈ L → 2 * T₀ a + 1 < g₀ a + g₀ a) ∧
    (a ∉ L → 0 ≤ g₀ a + g₀ a ∧ 2 * (g₀ a + g₀ a) < 2 * T₀ a + 1)
  constructor
  · intro ha
    have hlow := pow_mul_le_realTraceGap V U hU qAction hqLen hqEval (enc a)
      (by norm_num : (0 : ℝ) ≤ 2 / 3) ((hV a).1 ha) (J a)
    have hlt : (3 : ℝ) ^ J a < ((2 / 3 : ℝ) * 6) ^ J a :=
      pow_lt_pow_left₀ (by norm_num) (by positivity) hJpos
    rw [mul_pow] at hlt
    have hreal : (T₀ a : ℝ) < (6 : ℝ) ^ J a * realTraceGap qAction V (enc a) (J a) := by
      rw [hTr]
      calc (3 : ℝ) ^ J a * 2 ^ (h a * J a)
          < (2 / 3 : ℝ) ^ J a * (6 : ℝ) ^ J a * 2 ^ (h a * J a) := by gcongr
        _ = (6 : ℝ) ^ J a * ((2 / 3 : ℝ) ^ J a * 2 ^ (h a * J a)) := by ring
        _ ≤ (6 : ℝ) ^ J a * realTraceGap qAction V (enc a) (J a) :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
    have hgt : T₀ a < g₀ a := by exact_mod_cast hreal
    omega
  · intro hna
    have hup := realTraceGap_le V U hU qAction hqLen hqEval (enc a) ((hV a).2 hna) (J a)
    have hbern : (2 : ℝ) ^ (m a + 1 + 1) * (2 : ℝ) ^ (2 * (m a + 1 + 1)) ≤
        ((2 : ℝ) + 1) ^ (2 * (m a + 1 + 1)) :=
      Real.two_pow_mul_pow_le (B := 2) (by omega) (m a + 1)
    have hreal : 2 * (6 : ℝ) ^ J a * realTraceGap qAction V (enc a) (J a) ≤ (T₀ a : ℝ) := by
      rw [hTr]
      calc 2 * (6 : ℝ) ^ J a * realTraceGap qAction V (enc a) (J a)
          ≤ 2 * (6 : ℝ) ^ J a *
              (2 ^ (m a + 1) * (1 / 3 : ℝ) ^ J a * 2 ^ (h a * J a)) := by gcongr
        _ = 2 ^ (m a + 1 + 1) * ((1 / 3 : ℝ) * 6) ^ J a * 2 ^ (h a * J a) := by
            rw [mul_pow]; ring
        _ = 2 ^ (m a + 1 + 1) * (2 : ℝ) ^ J a * 2 ^ (h a * J a) := by norm_num
        _ ≤ (3 : ℝ) ^ J a * 2 ^ (h a * J a) := by
            have h3 : (2 : ℝ) ^ (m a + 1 + 1) * (2 : ℝ) ^ J a ≤ (3 : ℝ) ^ J a := by
              simpa only [J, show m a + 2 = m a + 1 + 1 from rfl,
                show (2 : ℝ) + 1 = 3 by norm_num] using hbern
            gcongr
    have hle : 2 * g₀ a ≤ T₀ a := by
      have hreal' :
          (2 * ((6 : ℤ) ^ J a * realTraceGap qAction V (enc a) (J a)) : ℝ) ≤ (T₀ a : ℝ) := by
        cast_linarith
      exact_mod_cast hreal'
    have hg₀_nonneg : 0 ≤ g₀ a :=
      mul_nonneg (pow_nonneg (by decide) _)
        (realTraceGap_nonneg V U hU qAction hqLen hqEval (enc a) (J a))
    omega

end Cslib.Complexity
