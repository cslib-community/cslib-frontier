/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormulaEquiv
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormulaPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.StepMachineCompiler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Streaming quasilinear-time, polylog-space Cook–Levin reduction to `SAT`

Constructs a streaming `StepMachine` reduction from any `A ∈ NTIME encBits id` to `SAT` (`encCNF`)
in quasilinear time `O((n + 2) * (log₂ (n + 2) + 1)^d)` and polylogarithmic workspace
`O((log₂ (n + 2) + 1)^d)` (`ComputableInBigO`, with uncharged write-only output tape), outputting
constant-width Bitonic-trace 3-CNF formulas of encoded length
`O((n + 2) * (log₂ (n + 2) + 1)^d)`.

This strengthens the quasilinear-workspace bound of
`Cslib.Complexity.CookLevin.Quasilinear.exists_cnf_quasilinear_of_mem_NTIME_id` to polylogarithmic
workspace by streaming the `LinTable` clauses directly onto the output tape in four passes
(counting `|x|`, emitting input-independent clauses, emitting input-dependent clauses while
re-scanning `x`, and emitting the framed list terminator). For `MultiTapeTM` `SAT` time–space lower
bounds, see `CslibFrontier.Computability.Complexity.Classes.TimeSpace.Satisfiability` and
`CslibFrontier.Computability.Complexity.Classes.TimeSpace.SATCrossingSequence`.

## Main results

* `Cslib.Complexity.computableInBigO_formula`: streaming `ComputableInBigO` implementation of
  `LinTable.formula` in time `O((n + 2) * (log₂ (n + 2) + 1)^d)` and workspace
  `O((log₂ (n + 2) + 1)^d)`.
* `Cslib.Complexity.exists_quasilinear_tisp_reduce_SAT`: every `A ∈ NTIME encBits id` reduces to
  `SAT` (`encCNF`) in quasilinear time and polylogarithmic workspace with quasilinear encoded
  formula length.

## References

* [L. Fortnow, *Time-space tradeoffs for satisfiability*][Fortnow2000]
* [L. Fortnow, R. Lipton, D. van Melkebeek, A. Viglas, *Time-space lower bounds for
  satisfiability*][FortnowLiptonVanMelkebeekViglas2005]
* [R. J. Lipton, A. Viglas, *On the complexity of SAT*][LiptonViglas1999]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM
open Cslib.Logic.PL Cslib.Complexity.TimeSpace Cslib.Complexity.TimeSpace.LinTable

/-! ### Streaming quasilinear `StepMachine` reduction to `SAT` -/

/-- State `(phase, (n, idx))` of the 4-phase streaming formula emitter. -/
private abbrev EmitState := ℕ × (ℕ × ℕ)

private abbrev encEmitState : EmitState ↪ List Bool :=
  encProd encNat (encProd encNat encNat)

/-- Step transition of the 4-phase streaming emitter for `encCNF (tbl.formula x)`. -/
private def emitStep (tbl : LinTable) (q : EmitState) (a : Option Bool) :
    EmitState × SignType × List Bool :=
  let ph := q.1
  let n := q.2.1
  let i := q.2.2
  if ph == 0 then
    if a.isSome then ((0, (n + 1, 0)), 1, [])
    else ((1, (n, n)), 0, [])
  else if ph == 1 then
    if i == 0 then ((2, (n, 0)), 0, [])
    else ((1, (n, i - 1)), -1, [])
  else if ph == 2 then
    if decide (i < tbl.numIndepClauses n) then
      ((2, (n, i + 1)), 0, frameClause (tbl.indepClauseAt n i))
    else ((3, (n, 0)), 0, [])
  else if ph == 3 then
    if a.isSome then
      let b := a.getD false
      ((3, (n, i + 1)), 1,
        frameClause (tbl.inputClauseAt n i b 0) ++ frameClause (tbl.inputClauseAt n i b 1))
    else ((4, (n, i)), 0, [])
  else ((4, (n, i)), 0, [])

/-- Four-phase streaming `StepMachine` emitting `encCNF (tbl.formula x)` directly to the
write-only output tape using only `O(log n)`-bit binary counters in its state. -/
private def emitterMachine (tbl : LinTable) : StepMachine EmitState Bool Bool where
  init := (0, (0, 0))
  halt q := decide (4 ≤ q.1)
  step q a :=
    let r := emitStep tbl q a
    ⟨r.1, r.2.1, r.2.2⟩

private theorem polyTime_emitterHalt (tbl : LinTable) :
    ComputableInPolyTime (emitterMachine tbl).halt encEmitState encBool :=
  ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 4)
    (ComputableInPolyTime.fst encNat (encProd encNat encNat))

private theorem polyTime_emitterStep (tbl : LinTable) :
    ComputableInPolyTime (fun p : EmitState × Option Bool => (emitterMachine tbl).step p.1 p.2)
      (encProd encEmitState (encOption encBool))
      (StepMachine.encAction encEmitState) := by
  open ComputableInPolyTime in
  let encIn := encProd encEmitState (encOption encBool)
  have hq := fst encEmitState (encOption encBool)
  have ha := snd encEmitState (encOption encBool)
  have hph := hq.fst'
  have hn := hq.snd'.fst'
  have hi := hq.snd'.snd'
  have hc0 : ComputableInPolyTime (fun _ : EmitState × Option Bool => (0 : ℕ)) encIn encNat :=
    const 0
  have hc1 : ComputableInPolyTime (fun _ : EmitState × Option Bool => (1 : ℕ)) encIn encNat :=
    const 1
  have hc2 : ComputableInPolyTime (fun _ : EmitState × Option Bool => (2 : ℕ)) encIn encNat :=
    const 2
  have hc3 : ComputableInPolyTime (fun _ : EmitState × Option Bool => (3 : ℕ)) encIn encNat :=
    const 3
  have hc4 : ComputableInPolyTime (fun _ : EmitState × Option Bool => (4 : ℕ)) encIn encNat :=
    const 4
  have hisSome : ComputableInPolyTime (fun p : EmitState × Option Bool => p.2.isSome)
      encIn encBool := (of_finite (Option.isSome : Option Bool → Bool)).comp ha
  have hgetD : ComputableInPolyTime (fun p : EmitState × Option Bool => p.2.getD false)
      encIn encBool := (of_finite (fun o : Option Bool => o.getD false)).comp ha
  have hmv0 : ComputableInPolyTime (fun _ : EmitState × Option Bool => (0 : SignType))
      encIn encSign := const 0
  have hmv1 : ComputableInPolyTime (fun _ : EmitState × Option Bool => (1 : SignType))
      encIn encSign := const 1
  have hmvm : ComputableInPolyTime (fun _ : EmitState × Option Bool => (-1 : SignType))
      encIn encSign := const (-1)
  have hnil : ComputableInPolyTime (fun _ : EmitState × Option Bool => ([] : List Bool))
      encIn encBits := const []
  have hbr0 := hisSome.ite
    ((hc0.prod ((binary_add' hn hc1).prod hc0)).prod (hmv1.prod hnil))
    ((hc1.prod (hn.prod hn)).prod (hmv0.prod hnil))
  have hbr1 := (beq hi hc0).ite
    ((hc2.prod (hn.prod hc0)).prod (hmv0.prod hnil))
    ((hc1.prod (hn.prod (binary_sub' hi hc1))).prod (hmvm.prod hnil))
  have hindCl := tbl.polyTime_frameIndepClause.comp (hn.prod hi)
  have hbr2 := (binary_lt' hi (tbl.polyTime_numIndepClauses.comp hn)).ite
    ((hc2.prod (hn.prod (binary_add' hi hc1))).prod (hmv0.prod hindCl))
    ((hc3.prod (hn.prod hc0)).prod (hmv0.prod hnil))
  have hin0 := tbl.polyTime_frameInputClause.comp ((hn.prod hi).prod (hgetD.prod hc0))
  have hin1 := tbl.polyTime_frameInputClause.comp ((hn.prod hi).prod (hgetD.prod hc1))
  have hbr3 := hisSome.ite
    ((hc3.prod (hn.prod (binary_add' hi hc1))).prod (hmv1.prod (bitsAppend hin0 hin1)))
    ((hc4.prod (hn.prod hi)).prod (hmv0.prod hnil))
  have hbr4 := (hc4.prod (hn.prod hi)).prod (hmv0.prod hnil)
  have hall := (beq hph hc0).ite hbr0 <| (beq hph hc1).ite hbr1 <|
    (beq hph hc2).ite hbr2 <| (beq hph hc3).ite hbr3 hbr4
  exact hall.of_enc_eq fun _ =>
    (StepMachine.encAction_apply encEmitState _).trans <|
      congrArg (encProd encEmitState (encProd encSign encBits)) rfl

private theorem emitterMachine_resourceCertificate (tbl : LinTable) :
    ∃ d : ℕ, (emitterMachine tbl).ResourceCertificate encEmitState
      (fun q => ((encEmitState q).length + 1) ^ d)
      (fun q => ((encEmitState q).length + 1) ^ d) := by
  obtain ⟨d₁, h₁⟩ := (polyTime_emitterHalt tbl).exists_computableInO_pow
  obtain ⟨d₂, h₂⟩ := (polyTime_emitterStep tbl).exists_computableInO_pow
  let d := max d₁ d₂
  have hlen_pair : ∀ p : EmitState × Option Bool,
      (encProd encEmitState (encOption encBool) p).length + 1 ≤
        6 * ((encEmitState p.1).length + 1) := by
    intro p
    rw [length_encProd]
    have ho : (encOption encBool p.2).length ≤ 2 := by
      cases p.2 with
      | none => decide
      | some b => cases b <;> decide
    omega
  refine ⟨d, ?_, ?_⟩
  · refine h₁.mono 1 (fun q => ?_) (fun q => ?_) <;>
      · have hle : ((encEmitState q).length + 1) ^ d₁ ≤ ((encEmitState q).length + 1) ^ d :=
          Nat.pow_le_pow_right (by omega) (le_max_left d₁ d₂)
        omega
  · refine h₂.mono (6 ^ d) (fun p => ?_) (fun p => ?_) <;>
      calc ((encProd encEmitState (encOption encBool) p).length + 1) ^ d₂
          ≤ ((encProd encEmitState (encOption encBool) p).length + 1) ^ d :=
              Nat.pow_le_pow_right (by omega) (le_max_right d₁ d₂)
        _ ≤ (6 * ((encEmitState p.1).length + 1)) ^ d :=
              Nat.pow_le_pow_left (hlen_pair p) d
        _ = 6 ^ d * ((encEmitState p.1).length + 1) ^ d := mul_pow _ _ _
        _ ≤ 6 ^ d * (((encEmitState p.1).length + 1) ^ d + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)

/-! #### Exact 4-phase trace verification of `emitterMachine` -/

private theorem encCNF_append (l₁ l₂ : CNF ℕ) : encCNF (l₁ ++ l₂) = encCNF l₁ ++ encCNF l₂ :=
  encList_append _ l₁ l₂

private theorem encCNF_singleton (cl : Clause ℕ) : encCNF [cl] = frameClause cl := by
  simp only [encCNF, encList_cons, encList_nil, List.append_nil, frameClause]

private theorem emitter_halt_eq (tbl : LinTable) (q : EmitState) :
    (emitterMachine tbl).halt q = decide (4 ≤ q.1) := rfl

private theorem emitter_step_eq (tbl : LinTable) (q : EmitState) (a : Option Bool) :
    (emitterMachine tbl).step q a =
      ⟨(emitStep tbl q a).1, (emitStep tbl q a).2.1, (emitStep tbl q a).2.2⟩ := rfl

private theorem emitter_phase0 (tbl : LinTable) (x : List Bool) (j : ℕ) (hj : j ≤ x.length) :
    ((emitterMachine tbl).run x j).state = (0, (j, 0)) ∧
    ((emitterMachine tbl).run x j).pos.val = j + 1 ∧
    ((emitterMachine tbl).run x j).out = [] := by
  induction j with
  | zero => simp [StepMachine.run, StepMachine.initCfg, emitterMachine]
  | succ j ih =>
    obtain ⟨hs, hp, ho⟩ := ih (by omega)
    have hj' : j < x.length := by omega
    have hsym : inputSymbolAt x ((emitterMachine tbl).run x j).pos = some x[j] := by
      simp [inputSymbolAt, hp, List.getElem?_eq_getElem hj']
    have hnh : (emitterMachine tbl).halt ((emitterMachine tbl).run x j).state = false := by
      rw [emitter_halt_eq, hs]; rfl
    rw [(emitterMachine tbl).run_succ_of_not_halt hnh]
    dsimp only [StepMachine.stepAt, StepMachine.Action.apply]
    rw [emitter_step_eq, hs, hsym, ho]
    dsimp only [emitStep]
    simp only [beq_self_eq_true, Option.isSome_some, ↓reduceIte, List.append_nil]
    have hmv := val_moveInputPos_eq ((emitterMachine tbl).run x j).pos (1 : SignType)
    simp only [hp, SignType.coe_one] at hmv
    exact ⟨trivial, by omega, trivial⟩

private theorem emitter_phase0_end (tbl : LinTable) (x : List Bool) :
    ((emitterMachine tbl).run x (x.length + 1)).state = (1, (x.length, x.length)) ∧
    ((emitterMachine tbl).run x (x.length + 1)).pos.val = x.length + 1 ∧
    ((emitterMachine tbl).run x (x.length + 1)).out = [] := by
  obtain ⟨hs, hp, ho⟩ := emitter_phase0 tbl x x.length le_rfl
  have hsym : inputSymbolAt x ((emitterMachine tbl).run x x.length).pos = none := by
    simp [inputSymbolAt, hp]
  have hnh : (emitterMachine tbl).halt ((emitterMachine tbl).run x x.length).state = false := by
    rw [emitter_halt_eq, hs]; rfl
  rw [(emitterMachine tbl).run_succ_of_not_halt hnh]
  dsimp only [StepMachine.stepAt, StepMachine.Action.apply]
  rw [emitter_step_eq, hs, hsym, ho]
  dsimp only [emitStep]; simp only [beq_self_eq_true, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, moveInputPos_zero, List.append_nil]
  exact ⟨trivial, hp, trivial⟩

private theorem emitter_phase1 (tbl : LinTable) (x : List Bool) (j : ℕ) (hj : j ≤ x.length) :
    ((emitterMachine tbl).run x (x.length + 1 + j)).state = (1, (x.length, x.length - j)) ∧
    ((emitterMachine tbl).run x (x.length + 1 + j)).pos.val = x.length + 1 - j ∧
    ((emitterMachine tbl).run x (x.length + 1 + j)).out = [] := by
  induction j with
  | zero => simpa using emitter_phase0_end tbl x
  | succ j ih =>
    obtain ⟨hs, hp, ho⟩ := ih (by omega)
    have hne : (x.length - j == 0) = false := beq_eq_false_iff_ne.2 (by omega)
    have hnh : (emitterMachine tbl).halt
        ((emitterMachine tbl).run x (x.length + 1 + j)).state = false := by
      rw [emitter_halt_eq, hs]; rfl
    rw [show x.length + 1 + (j + 1) = (x.length + 1 + j) + 1 by omega,
      (emitterMachine tbl).run_succ_of_not_halt hnh]
    dsimp only [StepMachine.stepAt, StepMachine.Action.apply]
    rw [emitter_step_eq, hs, ho]
    dsimp only [emitStep]; simp only [hne, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
      ↓reduceIte, List.append_nil]
    have hmv := val_moveInputPos_eq ((emitterMachine tbl).run x (x.length + 1 + j)).pos (-1)
    simp only [hp, SignType.coe_neg, SignType.coe_one] at hmv
    refine ⟨?_, by omega, trivial⟩
    simp only [Prod.mk.injEq, true_and]; omega

private theorem emitter_phase1_end (tbl : LinTable) (x : List Bool) :
    ((emitterMachine tbl).run x (2 * x.length + 2)).state = (2, (x.length, 0)) ∧
    ((emitterMachine tbl).run x (2 * x.length + 2)).pos.val = 1 ∧
    ((emitterMachine tbl).run x (2 * x.length + 2)).out = [] := by
  obtain ⟨hs, hp, ho⟩ := emitter_phase1 tbl x x.length le_rfl
  rw [Nat.sub_self] at hs
  have hnh : (emitterMachine tbl).halt
      ((emitterMachine tbl).run x (x.length + 1 + x.length)).state = false := by
    rw [emitter_halt_eq, hs]; rfl
  rw [show 2 * x.length + 2 = (x.length + 1 + x.length) + 1 by omega,
    (emitterMachine tbl).run_succ_of_not_halt hnh]
  dsimp only [StepMachine.stepAt, StepMachine.Action.apply]
  rw [emitter_step_eq, hs, ho]
  dsimp only [emitStep]; simp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, moveInputPos_zero, List.append_nil]
  exact ⟨trivial, by omega, trivial⟩

private theorem emitter_phase2 (tbl : LinTable) (x : List Bool) (j : ℕ)
    (hj : j ≤ tbl.numIndepClauses x.length) :
    ((emitterMachine tbl).run x (2 * x.length + 2 + j)).state = (2, (x.length, j)) ∧
    ((emitterMachine tbl).run x (2 * x.length + 2 + j)).pos.val = 1 ∧
    ((emitterMachine tbl).run x (2 * x.length + 2 + j)).out =
      encCNF ((List.range j).map (tbl.indepClauseAt x.length)) := by
  induction j with
  | zero => simpa [encCNF] using emitter_phase1_end tbl x
  | succ j ih =>
    obtain ⟨hs, hp, ho⟩ := ih (by omega)
    have hjlt : j < tbl.numIndepClauses x.length := by omega
    have hnh : (emitterMachine tbl).halt
        ((emitterMachine tbl).run x (2 * x.length + 2 + j)).state = false := by
      rw [emitter_halt_eq, hs]; rfl
    rw [show 2 * x.length + 2 + (j + 1) = (2 * x.length + 2 + j) + 1 by omega,
      (emitterMachine tbl).run_succ_of_not_halt hnh]
    dsimp only [StepMachine.stepAt, StepMachine.Action.apply]
    rw [emitter_step_eq, hs, ho]
    dsimp only [emitStep]; simp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
      decide_eq_true hjlt, ↓reduceIte, moveInputPos_zero]
    refine ⟨trivial, hp, ?_⟩
    rw [List.range_succ, List.map_append, List.map_singleton, encCNF_append, encCNF_singleton]

private theorem emitter_phase2_end (tbl : LinTable) (x : List Bool) :
    let r2 := 2 * x.length + 2 + tbl.numIndepClauses x.length + 1
    ((emitterMachine tbl).run x r2).state = (3, (x.length, 0)) ∧
    ((emitterMachine tbl).run x r2).pos.val = 1 ∧
    ((emitterMachine tbl).run x r2).out =
      encCNF ((List.range (tbl.numIndepClauses x.length)).map (tbl.indepClauseAt x.length)) := by
  obtain ⟨hs, hp, ho⟩ := emitter_phase2 tbl x (tbl.numIndepClauses x.length) le_rfl
  have hnh : (emitterMachine tbl).halt
      ((emitterMachine tbl).run x (2 * x.length + 2 + tbl.numIndepClauses x.length)).state =
        false := by
    rw [emitter_halt_eq, hs]; rfl
  dsimp only
  rw [(emitterMachine tbl).run_succ_of_not_halt hnh]
  dsimp only [StepMachine.stepAt, StepMachine.Action.apply]
  rw [emitter_step_eq, hs, ho]
  dsimp only [emitStep]; simp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
    lt_irrefl, decide_false, ↓reduceIte, moveInputPos_zero, List.append_nil]
  exact ⟨trivial, hp, trivial⟩

private theorem emitter_phase3 (tbl : LinTable) (x : List Bool) (j : ℕ) (hj : j ≤ x.length) :
    let r2 := 2 * x.length + 2 + tbl.numIndepClauses x.length + 1
    ((emitterMachine tbl).run x (r2 + j)).state = (3, (x.length, j)) ∧
    ((emitterMachine tbl).run x (r2 + j)).pos.val = j + 1 ∧
    ((emitterMachine tbl).run x (r2 + j)).out =
      encCNF ((List.range (tbl.numIndepClauses x.length)).map (tbl.indepClauseAt x.length) ++
        (List.range (2 * j)).map fun idx =>
          tbl.inputClauseAt x.length (idx / 2) (x.getD (idx / 2) false) (idx % 2)) := by
  intro r2
  induction j with
  | zero => simpa [r2] using emitter_phase2_end tbl x
  | succ j ih =>
    obtain ⟨hs, hp, ho⟩ := ih (by omega)
    have hj' : j < x.length := by omega
    have hsym : inputSymbolAt x ((emitterMachine tbl).run x (r2 + j)).pos = some x[j] := by
      simp [inputSymbolAt, hp, List.getElem?_eq_getElem hj']
    have hnh :
        (emitterMachine tbl).halt ((emitterMachine tbl).run x (r2 + j)).state = false := by
      rw [emitter_halt_eq, hs]; rfl
    rw [show r2 + (j + 1) = (r2 + j) + 1 by omega,
      (emitterMachine tbl).run_succ_of_not_halt hnh]
    dsimp only [StepMachine.stepAt, StepMachine.Action.apply]
    rw [emitter_step_eq, hs, hsym, ho]
    dsimp only [emitStep]; simp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
      Option.isSome_some, Option.getD_some, ↓reduceIte]
    have hmv := val_moveInputPos_eq ((emitterMachine tbl).run x (r2 + j)).pos (1 : SignType)
    simp only [hp, SignType.coe_one] at hmv
    refine ⟨trivial, by omega, ?_⟩
    have hget : x.getD j false = x[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, List.range_succ, List.range_succ]
    simp only [List.map_append, List.map_singleton, encCNF_append, encCNF_singleton,
      List.append_assoc, show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega,
      show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega, hget]

private def emitterRounds (tbl : LinTable) (x : List Bool) : ℕ :=
  3 * x.length + tbl.numIndepClauses x.length + 4

private theorem emitter_finish (tbl : LinTable) (x : List Bool) :
    ((emitterMachine tbl).run x (emitterRounds tbl x)).state = (4, (x.length, x.length)) ∧
    ((emitterMachine tbl).run x (emitterRounds tbl x)).out = encCNF (tbl.formula x) := by
  obtain ⟨hs, hp, ho⟩ := emitter_phase3 tbl x x.length le_rfl
  set r3 := 2 * x.length + 2 + tbl.numIndepClauses x.length + 1 + x.length
  have hsym : inputSymbolAt x ((emitterMachine tbl).run x r3).pos = none := by
    simp [inputSymbolAt, hp]
  have hnh : (emitterMachine tbl).halt ((emitterMachine tbl).run x r3).state = false := by
    rw [emitter_halt_eq, hs]; rfl
  have hr : emitterRounds tbl x = r3 + 1 := by dsimp only [emitterRounds, r3]; omega
  rw [hr, (emitterMachine tbl).run_succ_of_not_halt hnh]
  dsimp only [StepMachine.stepAt, StepMachine.Action.apply]
  rw [emitter_step_eq, hs, hsym, ho]
  dsimp only [emitStep]; simp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
    Option.isSome_none, ↓reduceIte, List.append_nil]
  exact ⟨trivial, rfl⟩

private theorem emitter_haltsAt (tbl : LinTable) (x : List Bool) :
    (emitterMachine tbl).HaltsAt x (emitterRounds tbl x) := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [emitter_halt_eq, (emitter_finish tbl x).1]; rfl
  · dsimp only [emitterRounds] at hi
    rw [emitter_halt_eq]
    by_cases h0 : i ≤ x.length
    · rw [(emitter_phase0 tbl x i h0).1]; simp
    · by_cases h1 : i ≤ 2 * x.length + 1
      · have hs := (emitter_phase1 tbl x (i - (x.length + 1)) (by omega)).1
        rw [show x.length + 1 + (i - (x.length + 1)) = i by omega] at hs
        rw [hs]; simp
      · by_cases h2 : i ≤ 2 * x.length + 2 + tbl.numIndepClauses x.length
        · have hs := (emitter_phase2 tbl x (i - (2 * x.length + 2)) (by omega)).1
          rw [show 2 * x.length + 2 + (i - (2 * x.length + 2)) = i by omega] at hs
          rw [hs]; simp
        · have hs := (emitter_phase3 tbl x
            (i - (2 * x.length + 2 + tbl.numIndepClauses x.length + 1)) (by omega)).1
          rw [show 2 * x.length + 2 + tbl.numIndepClauses x.length + 1 +
            (i - (2 * x.length + 2 + tbl.numIndepClauses x.length + 1)) = i by omega] at hs
          rw [hs]; simp

private theorem size_le_mul_log2_add_one {A B : ℕ} {n : ℕ}
    (h : A ≤ B * (n + 2) * (Nat.log2 (n + 2) + 1) ^ 3) :
    A.size ≤ (B.size + 6) * (Nat.log2 (n + 2) + 1) := by
  set L := Nat.log2 (n + 2) + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hn2 : n + 2 < 2 ^ L := by
    dsimp only [L]; rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by omega) _
  have hL3 : L ^ 3 ≤ 2 ^ (3 * L) := by
    calc L ^ 3 ≤ (2 ^ L) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3
      _ = 2 ^ (3 * L) := by rw [← pow_mul, mul_comm]
  have hB : B < 2 ^ B.size := Nat.lt_size_self B
  have hlt : A < 2 ^ (B.size + 4 * L) := by
    have h1 : B * (n + 2) < 2 ^ B.size * 2 ^ L := Nat.mul_lt_mul'' hB hn2
    have h2 : B * (n + 2) * L ^ 3 < 2 ^ B.size * 2 ^ L * 2 ^ (3 * L) :=
      (Nat.mul_lt_mul_of_pos_right h1 (by positivity)).trans_le (Nat.mul_le_mul_left _ hL3)
    have hpow : 2 ^ B.size * 2 ^ L * 2 ^ (3 * L) = 2 ^ (B.size + 4 * L) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    exact h.trans_lt (hpow ▸ h2)
  have hsz := Nat.size_le.2 hlt
  nlinarith

private theorem emitter_state_len_le (tbl : LinTable) :
    ∃ K : ℕ, ∀ (x : List Bool) (i : ℕ), i ≤ emitterRounds tbl x →
      (encEmitState ((emitterMachine tbl).run x i).state).length + 1 ≤
        K * (Nat.log2 (x.length + 2) + 1) := by
  obtain ⟨C, hC⟩ := tbl.exists_numIndepClauses_le
  let K0 := (C + 1).size + 6
  refine ⟨8 * K0 + 20, fun x i hi => ?_⟩
  let n := x.length
  set L := Nat.log2 (n + 2) + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL3 : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L hL1
  have hbounds : ((emitterMachine tbl).run x i).state.1 ≤ 4 ∧
      ((emitterMachine tbl).run x i).state.2.1 ≤ n ∧
      ((emitterMachine tbl).run x i).state.2.2 ≤ max n (tbl.numIndepClauses n) := by
    dsimp only [emitterRounds] at hi
    by_cases h0 : i ≤ n
    · rw [(emitter_phase0 tbl x i h0).1]; dsimp only [n] at *; omega
    · by_cases h1 : i ≤ 2 * n + 1
      · have hs := (emitter_phase1 tbl x (i - (x.length + 1)) (by dsimp only [n] at *; omega)).1
        rw [show x.length + 1 + (i - (x.length + 1)) = i by dsimp only [n] at *; omega] at hs
        rw [hs]; exact ⟨by omega, le_rfl, (Nat.sub_le _ _).trans (le_max_left _ _)⟩
      · by_cases h2 : i ≤ 2 * n + 2 + tbl.numIndepClauses n
        · have hs := (emitter_phase2 tbl x (i - (2 * x.length + 2))
            (by dsimp only [n] at *; omega)).1
          rw [show 2 * x.length + 2 + (i - (2 * x.length + 2)) = i by
            dsimp only [n] at *; omega] at hs
          have hsub : i - (2 * n + 2) ≤ tbl.numIndepClauses n := by omega
          rw [hs]; exact ⟨by omega, le_rfl, hsub.trans (le_max_right _ _)⟩
        · by_cases h3 : i ≤ 3 * n + tbl.numIndepClauses n + 3
          · have hs := (emitter_phase3 tbl x
              (i - (2 * x.length + 2 + tbl.numIndepClauses x.length + 1))
              (by dsimp only [n] at *; omega)).1
            rw [show 2 * x.length + 2 + tbl.numIndepClauses x.length + 1 +
              (i - (2 * x.length + 2 + tbl.numIndepClauses x.length + 1)) = i by
                dsimp only [n] at *; omega] at hs
            have hsub : i - (2 * x.length + 2 + tbl.numIndepClauses x.length + 1) ≤ n := by
              dsimp only [n] at *; omega
            rw [hs]; exact ⟨by omega, le_rfl, hsub.trans (le_max_left _ _)⟩
          · have heq : i = emitterRounds tbl x := by
              dsimp only [emitterRounds, n] at h3 hi ⊢; omega
            rw [heq, (emitter_finish tbl x).1]
            exact ⟨le_rfl, le_rfl, le_max_left _ _⟩
  obtain ⟨hph, hn', hi'⟩ := hbounds
  have h1 : (encNat ((emitterMachine tbl).run x i).state.1).length ≤ 3 := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size hph).trans (by decide)
  have h2 : (encNat ((emitterMachine tbl).run x i).state.2.1).length ≤ L := by
    rw [length_encNat_eq_size]
    refine Nat.size_le.2 (lt_of_le_of_lt (hn'.trans (by omega : n ≤ n + 2)) ?_)
    dsimp only [L]; rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by omega) _
  have h3 : (encNat ((emitterMachine tbl).run x i).state.2.2).length ≤ K0 * L := by
    rw [length_encNat_eq_size]
    refine size_le_mul_log2_add_one (B := C + 1) ?_
    have hCi := hC n
    have hmax : max n (tbl.numIndepClauses n) ≤ (C + 1) * (n + 2) * L ^ 3 := by
      have hnL : n ≤ (n + 2) * L ^ 3 := by nlinarith
      rcases le_total n (tbl.numIndepClauses n) with hle | hle
      · rw [max_eq_right hle]
        have hstep : C * (n + 2) * L ^ 3 ≤ (C + 1) * (n + 2) * L ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ C))
        exact hCi.trans hstep
      · rw [max_eq_left hle]
        exact hnL.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < C + 1) |>.trans_eq (by ring))
    exact hi'.trans hmax
  simp only [encEmitState, length_encProd]
  nlinarith

/-- Any `tbl : LinTable` has its `formula` map computable in uncharged quasilinear time and
polylogarithmic workspace (`ComputableInBigO`). -/
theorem computableInBigO_formula (tbl : LinTable) :
    ∃ d : ℕ, ComputableInBigO tbl.formula encBits encCNF
      (fun x => (x.length + 2) * (Nat.log2 (x.length + 2) + 1) ^ d)
      (fun x => (Nat.log2 (x.length + 2) + 1) ^ d) := by
  obtain ⟨d₀, hcert⟩ := emitterMachine_resourceCertificate tbl
  obtain ⟨K, hK⟩ := emitter_state_len_le tbl
  obtain ⟨Cr, hCr⟩ := tbl.exists_numIndepClauses_le
  have hcomp := hcert.computableInBigO (encIn := encBits) (encOut := encCNF) tbl.formula
    (emitterRounds tbl) (emitter_haltsAt tbl) (fun x => (emitter_finish tbl x).2.symm)
    (tMax := fun x => (K * (Nat.log2 (x.length + 2) + 1)) ^ d₀)
    (sMax := fun x => (K * (Nat.log2 (x.length + 2) + 1)) ^ d₀)
    (fun x i hi => ⟨Nat.pow_le_pow_left (hK x i hi) d₀, Nat.pow_le_pow_left (hK x i hi) d₀⟩)
  refine ⟨d₀ + 3, hcomp.weaken ?_ ?_⟩
  · refine ⟨(Cr + 4) * (2 * K ^ d₀ + 2) + 2, fun x => ?_⟩
    let n := x.length
    set L := Nat.log2 (n + 2) + 1
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have h1L3 : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L hL1
    have h1Ld : 1 ≤ L ^ d₀ := Nat.one_le_pow d₀ L hL1
    have h1L3d : 1 ≤ L ^ (d₀ + 3) := Nat.one_le_pow (d₀ + 3) L hL1
    have hr_le : emitterRounds tbl x + 1 ≤ (Cr + 4) * (n + 2) * L ^ 3 := by
      dsimp only [emitterRounds, n]
      have h1 : tbl.numIndepClauses x.length ≤ Cr * (x.length + 2) * L ^ 3 := hCr x.length
      have h2 : 3 * x.length + 5 ≤ 4 * (x.length + 2) := by omega
      have h3 : 4 * (x.length + 2) ≤ 4 * (x.length + 2) * L ^ 3 := Nat.le_mul_of_pos_right _ h1L3
      have h4 : Cr * (x.length + 2) * L ^ 3 + 4 * (x.length + 2) * L ^ 3 =
          (Cr + 4) * (x.length + 2) * L ^ 3 := by ring
      omega
    have hpowK : (K * L) ^ d₀ = K ^ d₀ * L ^ d₀ := mul_pow K L d₀
    have hts : (K * L) ^ d₀ + (K * L) ^ d₀ + 1 ≤ (2 * K ^ d₀ + 1) * L ^ d₀ := by
      rw [hpowK]; nlinarith
    have hprod : (emitterRounds tbl x + 1) * ((K * L) ^ d₀ + (K * L) ^ d₀ + 1) ≤
        ((Cr + 4) * (2 * K ^ d₀ + 1)) * ((n + 2) * L ^ (d₀ + 3)) := by
      calc (emitterRounds tbl x + 1) * ((K * L) ^ d₀ + (K * L) ^ d₀ + 1)
          ≤ ((Cr + 4) * (n + 2) * L ^ 3) * ((2 * K ^ d₀ + 1) * L ^ d₀) :=
              Nat.mul_le_mul hr_le hts
        _ = ((Cr + 4) * (2 * K ^ d₀ + 1)) * ((n + 2) * (L ^ d₀ * L ^ 3)) := by ring
        _ = ((Cr + 4) * (2 * K ^ d₀ + 1)) * ((n + 2) * L ^ (d₀ + 3)) := by rw [← pow_add]
    have hn_le : (encBits x).length ≤ (n + 2) * L ^ (d₀ + 3) := by
      simp only [encBits_apply]; nlinarith
    have hcoef : (Cr + 4) * (2 * K ^ d₀ + 1) + 1 ≤ (Cr + 4) * (2 * K ^ d₀ + 2) + 2 := by nlinarith
    have hsum : (emitterRounds tbl x + 1) * ((K * L) ^ d₀ + (K * L) ^ d₀ + 1) +
        (encBits x).length ≤ ((Cr + 4) * (2 * K ^ d₀ + 1) + 1) * ((n + 2) * L ^ (d₀ + 3)) := by
      nlinarith
    exact hsum.trans (by
      calc _ ≤ ((Cr + 4) * (2 * K ^ d₀ + 2) + 2) * ((n + 2) * L ^ (d₀ + 3)) :=
            Nat.mul_le_mul_right _ hcoef
        _ ≤ ((Cr + 4) * (2 * K ^ d₀ + 2) + 2) * ((n + 2) * L ^ (d₀ + 3) + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ _))
  · refine ⟨K ^ d₀ + 1, fun x => ?_⟩
    set L := Nat.log2 (x.length + 2) + 1
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hLmono : L ^ d₀ ≤ L ^ (d₀ + 3) := Nat.pow_le_pow_right hL1 (by omega)
    calc (K * L) ^ d₀ = K ^ d₀ * L ^ d₀ := mul_pow K L d₀
      _ ≤ (K ^ d₀ + 1) * L ^ (d₀ + 3) := Nat.mul_le_mul (Nat.le_succ _) hLmono
      _ ≤ (K ^ d₀ + 1) * (L ^ (d₀ + 3) + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- **Quasilinear `TISP`-preserving Cook–Levin reduction for `NTIME(n)`:**
every language `A ∈ NTIME encBits id` reduces to `SAT` (`encCNF`) via a function
`f : List Bool → CNF ℕ` computable in uncharged quasilinear time
`O((n + 2) * (log₂ (n + 2) + 1)^d)` and polylogarithmic workspace
`O((log₂ (n + 2) + 1)^d)` (`ComputableInBigO`), with encoded formula length
`|encCNF (f x)| ≤ c * (|x| + 2) * (log₂ (|x| + 2) + 1)^d` ([Fortnow2000]; [LiptonViglas1999];
[FortnowLiptonVanMelkebeekViglas2005]). -/
theorem exists_quasilinear_tisp_reduce_SAT {A : Set (List Bool)}
    (hA : A ∈ NTIME encBits id) :
    ∃ (f : List Bool → CNF ℕ) (c d : ℕ),
      (∀ x, x ∈ A ↔ f x ∈ SAT) ∧
      ComputableInBigO f encBits encCNF
        (fun x => (x.length + 2) * (Nat.log2 (x.length + 2) + 1) ^ d)
        (fun x => (Nat.log2 (x.length + 2) + 1) ^ d) ∧
      (∀ x, (encCNF (f x)).length ≤
        c * (x.length + 2) * (Nat.log2 (x.length + 2) + 1) ^ d) := by
  obtain ⟨tbl, hiff⟩ := exists_linTable_of_mem_NTIME_id hA
  obtain ⟨d₀, hcomp⟩ := computableInBigO_formula tbl
  obtain ⟨c, hlen⟩ := tbl.exists_length_encCNF_formula_le
  let d := max d₀ 4
  refine ⟨tbl.formula, c, d,
    fun x => (hiff x).trans (tbl.formula_mem_ThreeSAT_iff_mem_SAT x), ?_, fun x => ?_⟩
  · refine hcomp.weaken ⟨1, fun x => ?_⟩ ⟨1, fun x => ?_⟩
    · have h1 : (Nat.log2 (x.length + 2) + 1) ^ d₀ ≤ (Nat.log2 (x.length + 2) + 1) ^ d :=
        Nat.pow_le_pow_right (by omega) (le_max_left d₀ 4)
      have h2 := Nat.mul_le_mul_left (x.length + 2) h1
      dsimp only [d] at h2 ⊢; omega
    · have h1 : (Nat.log2 (x.length + 2) + 1) ^ d₀ ≤ (Nat.log2 (x.length + 2) + 1) ^ d :=
        Nat.pow_le_pow_right (by omega) (le_max_left d₀ 4)
      dsimp only [d] at h1 ⊢; omega
  · have h1 : (Nat.log2 (x.length + 2) + 1) ^ 4 ≤ (Nat.log2 (x.length + 2) + 1) ^ d :=
      Nat.pow_le_pow_right (by omega) (le_max_right d₀ 4)
    exact (hlen x).trans (Nat.mul_le_mul_left (c * (x.length + 2)) h1)

end Cslib.Complexity
