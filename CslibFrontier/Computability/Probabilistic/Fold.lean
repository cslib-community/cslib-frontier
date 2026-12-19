/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Composition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.Flatten

/-!
# Strict PPT list folds

An ordinary `List.foldlM` is strict PPT when its list and initial accumulator are computable in
polynomial time, its step is strict PPT, and every supported step increases the encoded
accumulator by a polynomially bounded (or constant) amount. The oracle rule charges request
construction and reply access, and preserves shared oracle state. The closed rule specializes it
without introducing a second fold implementation.

## Main results

* `Cslib.Probability.IsOraclePPTOn.foldlM_of_bounded_growth`: certify an oracle list fold with
  constant per-step accumulator growth.
* `Cslib.Probability.IsOraclePPTOn.foldlMWith_of_bounded_growth`: certify a captured-input oracle
  list fold with input-dependent polynomial growth and no caller-supplied fallback element.
* `Cslib.Probability.IsPPTOn.foldlM_of_bounded_growth`: certify a closed list fold.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

private def foldStep {ι : Type} {spec : OracleSpec ι} {Item Acc : Type} (fallback : Item)
    (step : Acc → Item → OracleComp spec Acc) (state : List Item × Acc) :
    OracleComp spec (List Item × Acc) :=
  (fun next => (state.1.tail, next)) <$> step state.2 (state.1.headD fallback)

private theorem iterate_foldStep_eq_foldlM {ι : Type} {spec : OracleSpec ι} {Item Acc : Type}
    (fallback : Item) (step : Acc → Item → OracleComp spec Acc) (list : List Item) (acc : Acc) :
    Prod.snd <$> OracleComp.iterate list.length (foldStep fallback step) (list, acc) =
      list.foldlM step acc := by
  induction list generalizing acc with
  | nil => simp
  | cons item rest ih =>
    simp [OracleComp.iterate_succ_bind, foldStep, List.foldlM_cons,
      ← ih, map_bind, bind_map_left]

/-- Fold a strict oracle PPT step over an efficiently computed list. Constant growth bounds every
supported outcome, including under arbitrary external replies. The fallback only totalizes the
internal loop step; an empty list never executes it. -/
theorem IsOraclePPTOn.foldlM_of_bounded_growth
    {Operation α Item Acc : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {element : Item ↪ List Bool} {output : Acc ↪ List Bool}
    (fallback : Item) {list : α → List Item} {initial : α → Acc}
    {step : Acc → Item → FunctionOracleComp Operation Acc}
    (hlist : ComputableInPolyTime list input (encList element))
    (hinitial : ComputableInPolyTime initial input output)
    (hstep : IsOraclePPTOn (encProd output element) output (Function.uncurry step))
    {growth : ℕ} (hgrowth : ∀ acc item, ∀ next ∈ OracleComp.support (step acc item),
      (output next).length ≤ (output acc).length + growth) :
    IsOraclePPTOn input output (fun a => (list a).foldlM step (initial a)) := by
  have hloopStep : IsOraclePPTOn (encProd (encList element) output)
      (encProd (encList element) output) (foldStep fallback step) :=
    (hstep.preprocess (prepare := fun s : List Item × Acc => (s.2, s.1.headD fallback))
      (by polytime)).pair' (by polytime)
  have hloop := IsOraclePPTOn.iterate_of_bounded_growth
    (count := fun a => (list a).length) (initial := fun a => (list a, initial a))
    (by polytime) (by polytime) hloopStep
      (growth := growth) fun ⟨items, acc⟩ next hnext => by
        obtain ⟨nextAcc, hnextAcc, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
        have htail : (encList element items.tail).length ≤ (encList element items).length :=
          ((List.tail_sublist items).flatMap (delimit ∘ element)).length_le
        have hacc := hgrowth acc (items.headD fallback) nextAcc hnextAcc
        simp only [encProd_apply, List.length_append, length_delimit]
        omega
  simpa only [Function.comp_apply, iterate_foldStep_eq_foldlM] using
    hloop.map (f := Prod.snd) (by polytime)

/-- The input of a captured-input fold step: the outer input, then the accumulator, then the
current item. Each `encProd` frames its first part, so this is
`encProd input (encProd accEnc element)`. -/
abbrev encFoldStepInput {α Acc Item : Type} (input : α ↪ List Bool)
    (accEnc : Acc ↪ List Bool) (element : Item ↪ List Bool) :
    α × Acc × Item ↪ List Bool :=
  encProd input (encProd accEnc element)

/-- Captured-input oracle `List.foldlM` with input-dependent polynomial accumulator growth and no
caller-supplied fallback element. -/
theorem IsOraclePPTOn.foldlMWith_of_bounded_growth
    {Operation α Item Acc : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {element : Item ↪ List Bool} {accEnc : Acc ↪ List Bool}
    {list : α → List Item} {initial : α → Acc}
    {step : α → Acc → Item → FunctionOracleComp Operation Acc} {growth : α → ℕ}
    (hlist : ComputableInPolyTime list input (encList element))
    (hinitial : ComputableInPolyTime initial input accEnc)
    (hstep : IsOraclePPTOn (encFoldStepInput input accEnc element) accEnc
      (fun ⟨a, acc, x⟩ => step a acc x))
    (hpoly : PolyBounded (fun a => (input a).length) growth)
    (hgrowth : ∀ a acc item, ∀ next ∈ OracleComp.support (step a acc item),
      (accEnc next).length ≤ (accEnc acc).length + growth a) :
    IsOraclePPTOn input accEnc (fun a => (list a).foldlM (step a) (initial a)) := by
  have : Finite Operation := hstep.finite_operations
  rcases isEmpty_or_nonempty Item with _ | ⟨⟨fallback⟩⟩
  · convert hinitial.isOraclePPTOn (Operation := Operation) using 1
    funext a
    cases list a with | nil => rfl | cons x _ => exact isEmptyElim x
  · let encState := encProd (encList element) accEnc
    have hloopStep : IsOraclePPTOn (encProd input encState) encState
        (fun p : α × List Item × Acc => foldStep fallback (step p.1) p.2) :=
      (hstep.preprocess (prepare := fun p : α × List Item × Acc =>
        (p.1, p.2.2, p.2.1.headD fallback)) (by polytime)).map_with
        (f := fun (p : α × List Item × Acc) next => (p.2.1.tail, next)) (by polytime)
    have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
      (count := fun a => (list a).length) (step := fun a => foldStep fallback (step a))
      (hcount := by polytime) (hinitial := hlist.prod hinitial)
      hloopStep hpoly fun a ⟨items, acc⟩ next hnext => by
        obtain ⟨nextAcc, hnextAcc, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
        have htail : (encList element items.tail).length ≤ (encList element items).length :=
          ((List.tail_sublist items).flatMap (delimit ∘ element)).length_le
        have hacc := hgrowth a acc (items.headD fallback) nextAcc hnextAcc
        enc_len
    simpa only [iterate_foldStep_eq_foldlM] using
      hloop.map (ComputableInPolyTime.snd (encList element) accEnc)

/-- Fold a strict PPT step over an efficiently computed list, with a constant bound on the
encoded accumulator's growth on every supported execution. -/
theorem IsPPTOn.foldlM_of_bounded_growth
    {α Item Acc : Type}
    {input : α ↪ List Bool} {element : Item ↪ List Bool} {output : Acc ↪ List Bool}
    (fallback : Item) {list : α → List Item} {initial : α → Acc}
    {step : Acc → Item → ProbComp Acc}
    (hlist : ComputableInPolyTime list input (encList element))
    (hinitial : ComputableInPolyTime initial input output)
    (hstep : IsPPTOn (encProd output element) output (Function.uncurry step))
    {growth : ℕ} (hgrowth : ∀ acc item,
      ∀ next ∈ (ProbComp.eval (step acc item)).support,
      (output next).length ≤ (output acc).length + growth) :
    IsPPTOn input output (fun a => (list a).foldlM step (initial a)) := by
  have hloop := IsOraclePPTOn.foldlM_of_bounded_growth (Operation := Empty) fallback
    (step := fun acc item => ProbOracleComp.sample (step acc item))
    hlist hinitial hstep.isOraclePPTOn
    (fun acc item next hnext => hgrowth acc item next
      ((ProbOracleComp.support_sample _).subset hnext))
  have hsample (items : List Item) (acc : Acc) :
      ProbOracleComp.sample (spec := fun _ : Empty × List Bool => List Bool)
        (items.foldlM step acc) =
      items.foldlM (fun acc item => ProbOracleComp.sample (step acc item)) acc := by
    induction items generalizing acc with
    | nil => rfl
    | cons item rest ih =>
      simp only [List.foldlM_cons, ProbOracleComp.sample_bind, ih]
  exact IsOraclePPTOn.isPPTOn (by simpa only [← hsample] using hloop)

end Cslib.Probability
