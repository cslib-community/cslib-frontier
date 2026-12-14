/-
Copyright (c) 2026 Christian Reitwiessner et al. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Core
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.VectorField
import CslibFrontier.Computability.Circuit.Boolean.UniformTC
import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Builder
import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.EvalHigh
import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.EvalLow
import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Semantics
import CslibFrontier.Computability.Complexity.Classes.LogSpace
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Circuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Tactic.LogSpace

/-!
# Uniform Boolean circuit constructions for the `MAX` continuous-time flow

Discharges all five `nc1Discipline` circuit-compilation obligations for both bounded-entry `MAX`
(`BoundedMaxInstance B`, feeding raw `a.entries` directly into the replicator ODE) and
arbitrary-bit-width `MAX` (`MaxInstance`, precomputing the unique-maximum indicator in
`nc1Discipline.paramClass = LogspaceUniformNC 1` into `{2, 3}`):

* `maxField_uniform`: `LogspaceUniformAC 0 ⊆ LogspaceUniformNC 1` generation of `maxVectorField`
  via `mem_LogspaceUniformAC_zero_unaryQuery` and logspace unary-pair tokenization.
* `maxDecode_uniform`: `LogspaceUniformAC 0 ⊆ LogspaceUniformNC 1` decoding of `List.findIdx id`
  via `mem_LogspaceUniformAC_zero_of_dnf_range`.
* `maxShape_uniform`, `boundedMaxShape_uniform`, `maxIndicatorParams_uniform`,
  `boundedMaxParams_uniform`: `LogspaceUniformTC 0 ⊆ LogspaceUniformNC 1` uniform extraction of
  shape and parameters from `encIntList`, compiled via a shared layered `TC⁰` builder
  (`LayeredTCSpec`) and `Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots`.
* `maxInit_uniform`, `boundedMaxInit_uniform`: `LogspaceUniformNCAll` initialization of the simplex
  barycenter `(1/m, ..., 1/m)` via `L ⊆ NL ⊆ LogspaceUniformNC 2 ⊆ LogspaceUniformNCAll`
  (`NL_subset_logspaceUniformNC_two`) and logspace transducers.

## References

* [A. Ben-Hur, H. T. Siegelmann, S. Fishman,
  *A Theory of Complexity for Continuous Time Systems*][BenHurSiegelmannFishman2002]
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM


/-! ### Part 6: Uniformity theorems (`NC¹` shape/params and `NC` init via `L ⊆ NL ⊆ NC²`) -/

private theorem mem_TC0_of_maxTC (q : MaxTCQuery) (L : Language Bool)
    (hout : ∀ (N : ℕ) (x : BitString N), evalL q 21 N x 0 0 0 0 = true ↔ List.ofFn x ∈ L) :
    L ∈ LogspaceUniformTC 0 :=
  (maxTC q).mem_logspaceUniformTC_zero L (maxVal q) (fun _ x i => by simp [maxVal, i.isLt])
    (maxTC_hval_gate q) fun N x => by
      dsimp [maxTC]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      exact hout N x

private theorem shape_uniform_of_tc {α : Type} (enc : α ↪ List Bool) (q : MaxTCQuery)
    (len : α → ℕ) (hle : ∀ a, len a ≤ (enc a).length)
    (heval : ∀ (N : ℕ) (x : BitString N), evalL q 21 N x 0 0 0 0 = true ↔
      ∃ (a : α) (k : ℕ), List.ofFn x = encBitQuery enc (k, a) ∧ k < len a) :
    BitComputableIn nc1Discipline.paramClass enc encUnary len := by
  refine ⟨⟨fun L => L, by fun_prop, fun a => by simpa [encUnary_apply] using hle a⟩, ?_, ?_⟩
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one (mem_TC0_of_maxTC q _ fun N x => ?_)
    rw [heval N x]
    simp only [outputBitLanguage, encUnary_apply]
    refine exists_congr fun a => exists_congr fun k => and_congr_right fun _ =>
      ⟨fun hk => by simp [hk], fun hk => by by_cases hlt : k < len a <;> simp_all⟩
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one (mem_TC0_of_maxTC q _ fun N x => ?_)
    rw [heval N x]
    simp only [outputLenLanguage, encUnary_apply, List.length_replicate]
    rfl

/-- Uniform `NC¹` extraction of the input dimension `a.entries.length` for arbitrary-bit-width
`MaxInstance`. -/
theorem maxShape_uniform :
    BitComputableIn nc1Discipline.paramClass encMaxInstance encUnary
      (fun a => a.entries.length) :=
  shape_uniform_of_tc encMaxInstance .shape (fun a => a.entries.length)
    (fun a => length_le_length_encList encIntBin a.entries) fun _ x => shape_eval x

/-- Uniform `NC¹` extraction of the input dimension `a.entries.length` for bounded-entry
`BoundedMaxInstance B`. -/
theorem boundedMaxShape_uniform (B : ℕ) :
    BitComputableIn nc1Discipline.paramClass (encBoundedMaxInstance B) encUnary
      (fun a => a.entries.length) :=
  shape_uniform_of_tc (encBoundedMaxInstance B) (.shapeB B) (fun a => a.entries.length)
    (fun a => length_le_length_encList encIntBin a.entries) fun _ x => shapeB_eval B x

/-- Uniform `NC¹` extraction of the unique-maximum `{2, 3}` indicator parameters
`maxIndicatorParams a` for arbitrary-bit-width `MaxInstance`. -/
theorem maxIndicatorParams_uniform :
    BitComputableIn nc1Discipline.paramClass encMaxInstance encRatList
      (fun a => List.ofFn (maxIndicatorParams a)) := by
  refine ⟨⟨fun L => 17 * L, by fun_prop, fun a => ?_⟩, ?_, ?_⟩
  · rw [encRatList_indicator_length]
    exact Nat.mul_le_mul_left 17 (length_le_length_encList encIntBin a.entries)
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC .indicatorBit _ fun N x => ?_)
    rw [indicatorBit_eval]
    simp only [outputBitLanguage]
    rfl
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC .indicatorLen _ fun N x => ?_)
    rw [indicatorLen_eval]
    simp only [outputLenLanguage]
    rfl

/-- Uniform `NC¹` extraction of the rational parameters `maxParams a.toMaxInstance` for
bounded-entry `BoundedMaxInstance B`. -/
theorem boundedMaxParams_uniform (B : ℕ) :
    BitComputableIn nc1Discipline.paramClass (encBoundedMaxInstance B) encRatList
      (fun a => List.ofFn (maxParams a.toMaxInstance)) := by
  refine ⟨⟨fun L => 5 * L, by fun_prop, fun a => ?_⟩, ?_, ?_⟩
  · rw [encRatList_maxParams_length]
    have henc : ((encBoundedMaxInstance B) a).length = (encIntList a.entries).length := rfl
    have hl : a.entries.length ≤ (encIntList a.entries).length :=
      length_le_length_encList encIntBin a.entries
    dsimp only
    omega
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC (.boundedBit B) _ fun N x => ?_)
    rw [boundedBit_eval]
    simp only [outputBitLanguage]
    rfl
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC (.boundedLen B) _ fun N x => ?_)
    rw [boundedLen_eval]
    simp only [outputLenLanguage]
    rfl

private def takeHeaderT : Transducer Bool Bool where
  q₀ := true
  step q b := (q && b, if q && b then [true] else [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem takeHeaderT_run_false (w : List Bool) : takeHeaderT.run false w = [] := by
  induction w with | nil => rfl | cons b w ih => simpa [takeHeaderT] using ih

private theorem takeHeaderT_run (n : ℕ) (rest : List Bool) :
    takeHeaderT.run true (List.replicate n true ++ false :: rest) = List.replicate n true := by
  induction n with
  | zero => simpa [takeHeaderT] using takeHeaderT_run_false rest
  | succ n ih => simpa [takeHeaderT, Transducer.run_cons, List.replicate_succ] using ih

private def dropHeaderT : Transducer Bool Bool where
  q₀ := false
  step
    | false, true => (false, [])
    | false, false => (true, [])
    | true, b => (true, [b])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem dropHeaderT_run_true (w : List Bool) : dropHeaderT.run true w = w := by
  induction w with | nil => rfl | cons b w ih => simpa [dropHeaderT] using ih

private theorem dropHeaderT_run (n : ℕ) (rest : List Bool) :
    dropHeaderT.run false (List.replicate n true ++ false :: rest) = rest := by
  induction n with
  | zero => simpa [dropHeaderT] using dropHeaderT_run_true rest
  | succ n ih => simpa [dropHeaderT, Transducer.run_cons, List.replicate_succ] using ih

private def frameCount'T : Transducer Bool Bool where
  q₀ := false
  step
    | false, true => (true, [])
    | false, false => (false, [true])
    | true, _ => (false, [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem frameCount'T_run_delimit (w rest : List Bool) :
    frameCount'T.run false (delimit w ++ rest) = true :: frameCount'T.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [delimit_cons, Transducer.run_cons, frameCount'T] using ih

private theorem frameCount'T_run_encIntList (l : List ℤ) :
    frameCount'T.run false (encIntList l) = List.replicate l.length true := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [encIntList, encList_cons, frameCount'T_run_delimit, ← encIntList, ih, List.length_cons,
      List.replicate_succ]

private theorem delimit_replicate_true (k : ℕ) :
    delimit (List.replicate k true) = List.replicate (2 * k) true ++ [false] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, delimit_cons, ih, show 2 * (k + 1) = 2 + 2 * k by omega,
      List.replicate_add]
    rfl

private def wOf (w : List Bool) : BitString w.length := fun i => w[i.val]

private def wBit (w : List Bool) (r : ℕ) : Bool := (w.drop r).headD false

private theorem xBit_wOf (w : List Bool) (r : ℕ) : xBit (wOf w) r = wBit w r := by
  by_cases hr : r < w.length
  · simp [xBit, wOf, wBit, hr, List.head?_drop]
  · simp [xBit, wBit, hr, List.drop_eq_nil_of_le (Nat.le_of_not_lt hr)]

private theorem ofFn_wOf (w : List Bool) : List.ofFn (wOf w) = w :=
  List.ext_getElem (by simp) fun _ _ _ => by simp [wOf]

private theorem logspace_any_lt {α : Type} {enc : α ↪ List Bool}
    {r : α → ℕ} {p : α × ℕ → Bool}
    (hr : ComputableInLogSpace r enc encUnary)
    (hp : ComputableInLogSpace p (encProd enc encUnary) encBool) :
    ComputableInLogSpace (fun a => decide (∃ j < r a, p (a, j) = true)) enc encBool :=
  ((ComputableInLogSpace.bitsAny _root_.id).comp' (hr.mapToBits_range hp)).congr_fun fun _ =>
    Bool.eq_iff_iff.mpr (by simp [List.any_eq_true])

private theorem logspace_all_lt {α : Type} {enc : α ↪ List Bool}
    {r : α → ℕ} {p : α × ℕ → Bool}
    (hr : ComputableInLogSpace r enc encUnary)
    (hp : ComputableInLogSpace p (encProd enc encUnary) encBool) :
    ComputableInLogSpace (fun a => decide (∀ j < r a, p (a, j) = true)) enc encBool :=
  ((ComputableInLogSpace.bitsAll _root_.id).comp' (hr.mapToBits_range hp)).congr_fun fun _ =>
    Bool.eq_iff_iff.mpr (by simp [List.all_eq_true])

private theorem logspace_boolEq {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInLogSpace f enc encBool) (hg : ComputableInLogSpace g enc encBool) :
    ComputableInLogSpace (fun a => decide (f a = g a)) enc encBool :=
  (ComputableInLogSpace.of_finite (encIn := encProd encBool encBool)
    fun p : Bool × Bool => decide (p.1 = p.2)).comp' (ComputableInLogSpace.pair hf hg)

private theorem logspace_wBit :
    ComputableInLogSpace (fun p : List Bool × ℕ => wBit p.1 p.2)
      (encProd encBits encUnary) encBool := by
  unfold wBit
  logspace

private theorem logspace_pFirstFalse :
    ComputableInLogSpace (fun p : List Bool × ℕ => pFirstFalse (wOf p.1) p.2)
      (encProd encBits encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace
        (fun p : List Bool × ℕ => decide (p.2 < p.1.length)) _ encBool)
      (ComputableInLogSpace.bool_not logspace_wBit))
    (logspace_all_lt
      (by logspace : ComputableInLogSpace (fun p : List Bool × ℕ => p.2) _ encUnary)
      (logspace_wBit.comp' (by logspace : ComputableInLogSpace
        (fun x : (List Bool × ℕ) × ℕ => (x.1.1, x.2)) _ (encProd encBits encUnary))))).congr_fun
    fun p => by simp [pFirstFalse, xBit_wOf, Bool.and_assoc]

private theorem logspace_pTermSpan :
    ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => pTermSpan (wOf q.1.1) q.1.2 q.2)
      (encProd (encProd encBits encUnary) encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
          decide (q.1.2 < q.2) && decide (q.2 < q.1.1.length) &&
            decide ((q.2 - q.1.2) % 2 = 1)) _ encBool)
      (ComputableInLogSpace.bool_and
        (ComputableInLogSpace.bool_not (logspace_wBit.comp' (by logspace :
          ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => (q.1.1, q.1.2))
            _ (encProd encBits encUnary))))
        (ComputableInLogSpace.bool_not (logspace_wBit.comp' (by logspace :
          ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => (q.1.1, q.2))
            _ (encProd encBits encUnary))))))
    (logspace_all_lt
      (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => q.2) _ encUnary)
      (ComputableInLogSpace.bool_or
        (ComputableInLogSpace.bool_not (by logspace : ComputableInLogSpace
          (fun x : ((List Bool × ℕ) × ℕ) × ℕ => decide (x.1.1.2 < x.2)) _ encBool))
        (logspace_wBit.comp' (by logspace : ComputableInLogSpace
          (fun x : ((List Bool × ℕ) × ℕ) × ℕ => (x.1.1.1, x.2))
          _ (encProd encBits encUnary)))))).congr_fun fun q => by
    rw [Bool.eq_iff_iff]
    simp only [pTermSpan, xBit_wOf, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, ← imp_iff_not_or, and_assoc]

private theorem logspace_pIsTerm :
    ComputableInLogSpace (fun p : List Bool × ℕ => pIsTerm (wOf p.1) p.2)
      (encProd encBits encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (by logspace : ComputableInLogSpace
      (fun p : List Bool × ℕ => decide (p.2 < p.1.length)) _ encBool)
    (logspace_any_lt
      (by logspace : ComputableInLogSpace (fun p : List Bool × ℕ => p.2) _ encUnary)
      (logspace_pTermSpan.comp' (by logspace : ComputableInLogSpace
        (fun x : (List Bool × ℕ) × ℕ => ((x.1.1, x.2), x.1.2))
        _ (encProd (encProd encBits encUnary) encUnary))))).congr_fun fun p => by
    simp [pIsTerm]

private theorem logspace_pValidPrefix :
    ComputableInLogSpace (fun w : List Bool => pValidPrefix (wOf w)) encBits encBool :=
  (logspace_any_lt
    (by logspace : ComputableInLogSpace (fun w : List Bool => w.length) _ encUnary)
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace
        (fun p : List Bool × ℕ => decide (2 * p.2 + 1 < p.1.length)) _ encBool)
      (logspace_pFirstFalse.comp' (by logspace : ComputableInLogSpace
        (fun p : List Bool × ℕ => (p.1, 2 * p.2)) _ (encProd encBits encUnary))))).congr_fun
    fun w => by
    rw [Bool.eq_iff_iff]
    simp [pValidPrefix, decide_eq_true_eq, Bool.and_eq_true]

private theorem logspace_pIsStart :
    ComputableInLogSpace (fun p : List Bool × ℕ => pIsStart (wOf p.1) p.2)
      (encProd encBits encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (by logspace : ComputableInLogSpace
      (fun p : List Bool × ℕ => decide (1 ≤ p.2) && decide (p.2 < p.1.length)) _ encBool)
    (ComputableInLogSpace.bool_or
      (logspace_pFirstFalse.comp' (by logspace : ComputableInLogSpace
        (fun p : List Bool × ℕ => (p.1, p.2 - 1)) _ (encProd encBits encUnary)))
      (logspace_pIsTerm.comp' (by logspace : ComputableInLogSpace
        (fun p : List Bool × ℕ => (p.1, p.2 - 1)) _ (encProd encBits encUnary))))).congr_fun
    fun p => by
      rw [Bool.eq_iff_iff]
      simp [pIsStart, decide_eq_true_eq, Bool.and_eq_true, and_assoc]

private theorem logspace_pTwoOrMore :
    ComputableInLogSpace (fun w : List Bool => pTwoOrMore (wOf w)) encBits encBool :=
  (logspace_any_lt
    (by logspace : ComputableInLogSpace (fun w : List Bool => w.length - 1) _ encUnary)
    logspace_pIsTerm).congr_fun fun w => by simp [pTwoOrMore]

private theorem logspace_pIsFrame :
    ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => pIsFrame (wOf q.1.1) q.1.2 q.2)
      (encProd (encProd encBits encUnary) encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
          decide (1 ≤ q.1.2) && decide (q.1.2 < q.2) && decide (q.2 < q.1.1.length)) _ encBool)
      (ComputableInLogSpace.bool_and
        (logspace_pIsStart.comp' (by logspace : ComputableInLogSpace
          (fun q : (List Bool × ℕ) × ℕ => (q.1.1, q.1.2)) _ (encProd encBits encUnary)))
        (logspace_pIsTerm.comp' (by logspace : ComputableInLogSpace
          (fun q : (List Bool × ℕ) × ℕ => (q.1.1, q.2)) _ (encProd encBits encUnary)))))
    (logspace_all_lt
      (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => q.2) _ encUnary)
      (ComputableInLogSpace.bool_or
        (ComputableInLogSpace.bool_not (by logspace : ComputableInLogSpace
          (fun x : ((List Bool × ℕ) × ℕ) × ℕ => decide (x.1.1.2 ≤ x.2)) _ encBool))
        (ComputableInLogSpace.bool_not (logspace_pIsTerm.comp' (by logspace :
          ComputableInLogSpace (fun x : ((List Bool × ℕ) × ℕ) × ℕ => (x.1.1.1, x.2))
            _ (encProd encBits encUnary))))))).congr_fun
    fun q => by
    rw [Bool.eq_iff_iff]
    simp only [pIsFrame, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, ← imp_iff_not_or, and_assoc]
    exact ⟨fun ⟨h1, h2, h3, hs, ht, ha⟩ =>
        ⟨h1, h2, h3, hs, ht, fun r hr1 hr2 => ha r hr2 hr1⟩,
      fun ⟨h1, h2, h3, hs, ht, ha⟩ => ⟨h1, h2, h3, hs, ht, fun r hr2 hr1 => ha r hr1 hr2⟩⟩

private theorem logspace_pGoodData :
    ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => pGoodData (wOf q.1.1) q.1.2 q.2)
      (encProd (encProd encBits encUnary) encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
        decide (1 ≤ q.1.2) && decide (q.1.2 + 4 ≤ q.2) && decide (q.2 < q.1.1.length) &&
          decide ((q.2 - q.1.2) % 2 = 0)) _ encBool)
    (ComputableInLogSpace.bool_and
      (ComputableInLogSpace.bool_not (logspace_wBit.comp' (by logspace :
        ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => (q.1.1, q.1.2 + 1))
          _ (encProd encBits encUnary))))
      (logspace_wBit.comp' (by logspace : ComputableInLogSpace
        (fun q : (List Bool × ℕ) × ℕ => (q.1.1, q.2 - 1)) _ (encProd encBits encUnary))))).congr_fun
    fun q => by
    rw [Bool.eq_iff_iff]
    simp [pGoodData, xBit_wOf, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem logspace_pWinsAt :
    ComputableInLogSpace (fun x : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ =>
        pWinsAt (wOf x.1.1.1.1) x.1.1.1.2 x.1.1.2 x.1.2 x.2)
      (encProd (encProd (encProd (encProd encBits encUnary) encUnary) encUnary) encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace (fun x : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ =>
          decide (x.1.1.1.2 < x.1.1.1.1.length) && decide (1 ≤ x.1.1.2) &&
            decide (x.1.1.2 < x.1.2) && decide (x.1.2 < x.1.1.1.1.length) &&
            decide (3 ≤ x.2) && decide (x.2 < x.1.2 - x.1.1.2) &&
            decide (x.2 % 2 = 1) &&
            decide (x.1.1.1.2 + (x.1.2 - x.1.1.2) < x.1.1.1.1.length)) _ encBool)
      (ComputableInLogSpace.bool_and
        (ComputableInLogSpace.bool_not (logspace_wBit.comp' (by logspace :
          ComputableInLogSpace (fun x : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ =>
            (x.1.1.1.1, x.1.1.1.2 + x.2)) _ (encProd encBits encUnary))))
        (logspace_wBit.comp' (by logspace : ComputableInLogSpace
          (fun x : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => (x.1.1.1.1, x.1.1.2 + x.2))
          _ (encProd encBits encUnary)))))
    (logspace_all_lt
      (by logspace : ComputableInLogSpace
        (fun x : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => x.1.2 - x.1.1.2) _ encUnary)
      (ComputableInLogSpace.bool_or
        (ComputableInLogSpace.bool_not (by logspace : ComputableInLogSpace
          (fun y : ((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => decide (y.1.2 < y.2)) _ encBool))
        (ComputableInLogSpace.bool_or
          (ComputableInLogSpace.bool_not (by logspace : ComputableInLogSpace
            (fun y : ((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
              decide (y.2 % 2 = 1)) _ encBool))
          (logspace_boolEq
            (logspace_wBit.comp' (by logspace : ComputableInLogSpace
              (fun y : ((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
                (y.1.1.1.1.1, y.1.1.1.1.2 + y.2)) _ (encProd encBits encUnary)))
            (logspace_wBit.comp' (by logspace : ComputableInLogSpace
              (fun y : ((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
                (y.1.1.1.1.1, y.1.1.1.2 + y.2)) _ (encProd encBits encUnary)))))))).congr_fun
    fun x => by
    rw [Bool.eq_iff_iff]
    simp only [pWinsAt, xBit_wOf, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, ← imp_iff_not_or, and_assoc]

private theorem logspace_pSameLenBeats :
    ComputableInLogSpace (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
        pSameLenBeats (wOf q.1.1.1) q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encBits encUnary) encUnary) encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (by logspace : ComputableInLogSpace (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
        decide (q.1.1.2 < q.1.1.1.length) && decide (1 ≤ q.1.2) &&
          decide (q.1.2 < q.2) && decide (q.2 < q.1.1.1.length) &&
          !decide (q.1.1.2 = q.1.2) &&
          decide (q.1.1.2 + (q.2 - q.1.2) < q.1.1.1.length)) _ encBool)
    (logspace_any_lt
      (by logspace : ComputableInLogSpace
        (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.2 - q.1.2) _ encUnary)
      (ComputableInLogSpace.bool_and
        (by logspace : ComputableInLogSpace (fun x : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ =>
            decide (3 ≤ x.2) && decide (x.2 % 2 = 1)) _ encBool)
        logspace_pWinsAt))).congr_fun fun q => by
    rw [Bool.eq_iff_iff]
    simp [pSameLenBeats, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem logspace_pLenExists :
    ComputableInLogSpace (fun p : List Bool × ℕ => pLenExists (wOf p.1) p.2)
      (encProd encBits encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (by logspace : ComputableInLogSpace
      (fun p : List Bool × ℕ => decide (p.2 < p.1.length)) _ encBool)
    (logspace_any_lt
      (by logspace : ComputableInLogSpace (fun p : List Bool × ℕ => p.1.length) _ encUnary)
      (ComputableInLogSpace.bool_and
        (by logspace : ComputableInLogSpace (fun x : (List Bool × ℕ) × ℕ =>
            decide (1 ≤ x.2) && decide (x.2 + x.1.2 < x.1.1.length)) _ encBool)
        (logspace_pIsFrame.comp' (by logspace : ComputableInLogSpace
          (fun x : (List Bool × ℕ) × ℕ => ((x.1.1, x.2), x.2 + x.1.2))
          _ (encProd (encProd encBits encUnary) encUnary)))))).congr_fun fun p => by
    rw [Bool.eq_iff_iff]
    simp [pLenExists, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem logspace_pBadFrame :
    ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => pBadFrame (wOf q.1.1) q.1.2 q.2)
      (encProd (encProd encBits encUnary) encUnary) encBool :=
  (ComputableInLogSpace.ite_decide (by logspace : ComputableInLogSpace
      (fun q : (List Bool × ℕ) × ℕ => decide (q.1.2 = q.2)) _ encBool)
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
          decide (1 ≤ q.1.2) && decide (q.1.2 < q.1.1.length)) _ encBool)
      (ComputableInLogSpace.bool_and
        (logspace_pIsStart.comp' (by logspace : ComputableInLogSpace
          (fun q : (List Bool × ℕ) × ℕ => (q.1.1, q.1.2)) _ (encProd encBits encUnary)))
        (logspace_pIsTerm.comp' (by logspace : ComputableInLogSpace
          (fun q : (List Bool × ℕ) × ℕ => (q.1.1, q.1.2)) _ (encProd encBits encUnary)))))
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
          decide (1 ≤ q.1.2) && decide (q.1.2 < q.2) &&
            decide (q.2 < q.1.1.length)) _ encBool)
      (ComputableInLogSpace.bool_and logspace_pIsFrame
        (ComputableInLogSpace.bool_not logspace_pGoodData)))).congr_fun fun q => by
    simp only [pBadFrame]
    split_ifs <;> simp [Bool.and_assoc]

private theorem logspace_pLenGe :
    ComputableInLogSpace (fun p : List Bool × ℕ => pLenGe (wOf p.1) p.2)
      (encProd encBits encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (by logspace : ComputableInLogSpace
      (fun p : List Bool × ℕ => decide (p.2 ≤ p.1.length)) _ encBool)
    (logspace_any_lt
      (by logspace : ComputableInLogSpace (fun p : List Bool × ℕ => p.1.length) _ encUnary)
      (ComputableInLogSpace.bool_and
        (by logspace : ComputableInLogSpace
          (fun x : (List Bool × ℕ) × ℕ => decide (x.1.2 ≤ x.2)) _ encBool)
        (logspace_pLenExists.comp' (by logspace : ComputableInLogSpace
          (fun x : (List Bool × ℕ) × ℕ => (x.1.1, x.2))
          _ (encProd encBits encUnary)))))).congr_fun fun p => by
    rw [Bool.eq_iff_iff]
    simp [pLenGe, Bool.and_eq_true, decide_eq_true_eq]

private theorem logspace_pBeatsOrNotFrame :
    ComputableInLogSpace (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
        pBeatsOrNotFrame (wOf q.1.1.1) q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encBits encUnary) encUnary) encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (by logspace : ComputableInLogSpace (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
        decide (q.1.1.2 < q.1.1.1.length) && decide (1 ≤ q.1.2) &&
          decide (q.1.2 < q.2) && decide (q.2 < q.1.1.1.length)) _ encBool)
    (ComputableInLogSpace.bool_or
      (by logspace : ComputableInLogSpace (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
          decide (q.1.1.2 = q.1.2) || decide (q.1.1.2 = 0)) _ encBool)
      (ComputableInLogSpace.ite_decide (by logspace : ComputableInLogSpace
          (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
            decide (q.1.1.2 + (q.2 - q.1.2) < q.1.1.1.length)) _ encBool)
        (ComputableInLogSpace.bool_or
          (ComputableInLogSpace.bool_not (logspace_pIsFrame.comp' (by logspace :
            ComputableInLogSpace (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
              ((q.1.1.1, q.1.1.2), q.1.1.2 + (q.2 - q.1.2)))
              _ (encProd (encProd encBits encUnary) encUnary))))
          logspace_pSameLenBeats)
        (ComputableInLogSpace.const true)))).congr_fun fun q => by
    rw [Bool.eq_iff_iff]
    simp [pBeatsOrNotFrame, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, and_assoc]

private theorem logspace_pAnyBad :
    ComputableInLogSpace (fun w : List Bool => pAnyBad (wOf w)) encBits encBool :=
  (logspace_any_lt
    (by logspace : ComputableInLogSpace (fun w : List Bool => w.length) _ encUnary)
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace
        (fun p : List Bool × ℕ => decide (p.2 < p.1.length)) _ encBool)
      (logspace_any_lt
        (by logspace : ComputableInLogSpace (fun p : List Bool × ℕ => p.1.length) _ encUnary)
        logspace_pBadFrame))).congr_fun fun w => by
    simp [pAnyBad, pBadAtS]

private theorem logspace_pStrictMax :
    ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => pStrictMax (wOf q.1.1) q.1.2 q.2)
      (encProd (encProd encBits encUnary) encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
        decide (1 ≤ q.1.2) && decide (q.1.2 < q.2) && decide (q.2 < q.1.1.length)) _ encBool)
    (ComputableInLogSpace.bool_and logspace_pIsFrame
      (ComputableInLogSpace.bool_and
        (ComputableInLogSpace.bool_not (logspace_pLenGe.comp' (by logspace :
          ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
            (q.1.1, q.2 - q.1.2 + 1)) _ (encProd encBits encUnary))))
        (ComputableInLogSpace.bool_and
          (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
              decide (1 ≤ q.1.2) && decide (q.1.2 < q.2) &&
                decide (q.2 < q.1.1.length)) _ encBool)
          (logspace_all_lt
            (by logspace : ComputableInLogSpace
              (fun q : (List Bool × ℕ) × ℕ => q.1.1.length) _ encUnary)
            (logspace_pBeatsOrNotFrame.comp' (by logspace : ComputableInLogSpace
              (fun x : ((List Bool × ℕ) × ℕ) × ℕ => (((x.1.1.1, x.2), x.1.1.2), x.1.2))
              _ (encProd (encProd (encProd encBits encUnary) encUnary) encUnary)))))))).congr_fun
    fun q => by
    rw [Bool.eq_iff_iff]
    simp [pStrictMax, pAllSameLenBeats, Bool.and_eq_true,
      decide_eq_true_eq, and_assoc]

private theorem logspace_pValidCore :
    ComputableInLogSpace (fun w : List Bool => pValidCore (wOf w)) encBits encBool :=
  (ComputableInLogSpace.bool_and logspace_pValidPrefix
    (ComputableInLogSpace.bool_and
      (ComputableInLogSpace.bool_and
        (by logspace : ComputableInLogSpace (fun w : List Bool => decide (0 < w.length)) _ encBool)
        (logspace_pIsTerm.comp' (by logspace : ComputableInLogSpace
          (fun w : List Bool => (w, w.length - 1)) _ (encProd encBits encUnary))))
      (ComputableInLogSpace.bool_and logspace_pTwoOrMore
        (ComputableInLogSpace.bool_and (ComputableInLogSpace.bool_not logspace_pAnyBad)
          (logspace_any_lt
            (by logspace : ComputableInLogSpace (fun w : List Bool => w.length) _ encUnary)
            (ComputableInLogSpace.bool_and
              (by logspace : ComputableInLogSpace (fun p : List Bool × ℕ =>
                  decide (1 ≤ p.2) && decide (p.2 < p.1.length)) _ encBool)
              (logspace_any_lt
                (by logspace : ComputableInLogSpace
                  (fun p : List Bool × ℕ => p.1.length) _ encUnary)
                logspace_pStrictMax))))))).congr_fun fun w => by
    simp [pValidCore, pUniqueMax, pStrictMaxAtS, Bool.and_assoc]

private theorem logspace_pEqB (B : ℕ) :
    ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ => pEqB B (wOf q.1.1) q.1.2 q.2)
      (encProd (encProd encBits encUnary) encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
        decide (1 ≤ q.1.2) && decide (q.1.2 < q.2) && decide (q.2 < q.1.1.length) &&
          decide (q.2 - q.1.2 = 2 * (B.size + 1))) _ encBool)
    (logspace_all_lt (ComputableInLogSpace.const B.size) (logspace_boolEq
      (logspace_wBit.comp' (by logspace : ComputableInLogSpace
        (fun x : ((List Bool × ℕ) × ℕ) × ℕ => (x.1.1.1, x.1.1.2 + 3 + 2 * x.2))
        _ (encProd encBits encUnary)))
      (computableInLogSpace_unaryTestBit.comp' (by logspace : ComputableInLogSpace
        (fun x : ((List Bool × ℕ) × ℕ) × ℕ => (x.2, B))
        _ (encProd encUnary encUnary)))))).congr_fun fun q => by
    rw [Bool.eq_iff_iff]
    simp [pEqB, xBit_wOf, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem logspace_pLtBAt (B : ℕ) :
    ComputableInLogSpace (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
        pLtBAt B (wOf q.1.1.1) q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encBits encUnary) encUnary) encUnary) encBool :=
  (ComputableInLogSpace.bool_and
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
          decide (1 ≤ q.1.1.2) && decide (q.1.1.2 < q.1.2) &&
            decide (q.1.2 < q.1.1.1.length) &&
            decide (q.1.2 - q.1.1.2 = 2 * (B.size + 1)) && decide (q.2 < B.size)) _ encBool)
      (ComputableInLogSpace.bool_and
        (computableInLogSpace_unaryTestBit.comp' (by logspace : ComputableInLogSpace
          (fun q : ((List Bool × ℕ) × ℕ) × ℕ => (q.2, B)) _ (encProd encUnary encUnary)))
        (ComputableInLogSpace.bool_not (logspace_wBit.comp' (by logspace :
          ComputableInLogSpace (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
            (q.1.1.1, q.1.1.2 + 3 + 2 * q.2)) _ (encProd encBits encUnary))))))
    (logspace_all_lt
      (by logspace : ComputableInLogSpace
        (fun q : ((List Bool × ℕ) × ℕ) × ℕ => B.size - q.2) _ encUnary)
      (ComputableInLogSpace.bool_or
        (ComputableInLogSpace.bool_not (by logspace : ComputableInLogSpace
          (fun x : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => decide (1 ≤ x.2)) _ encBool))
        (logspace_boolEq
          (logspace_wBit.comp' (by logspace : ComputableInLogSpace
            (fun x : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ =>
              (x.1.1.1.1, x.1.1.1.2 + 3 + 2 * (x.1.2 + x.2))) _ (encProd encBits encUnary)))
          (computableInLogSpace_unaryTestBit.comp' (by logspace : ComputableInLogSpace
            (fun x : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => (x.1.2 + x.2, B))
            _ (encProd encUnary encUnary))))))).congr_fun fun q => by
    rw [Bool.eq_iff_iff]
    simp only [pLtBAt, xBit_wOf, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, ← imp_iff_not_or, and_assoc]

private theorem logspace_pAnyBadB (B : ℕ) :
    ComputableInLogSpace (fun w : List Bool => pAnyBadB B (wOf w)) encBits encBool :=
  let hpLeB : ComputableInLogSpace
      (fun q : (List Bool × ℕ) × ℕ => pLeB B (wOf q.1.1) q.1.2 q.2)
      (encProd (encProd encBits encUnary) encUnary) encBool :=
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
          decide (1 ≤ q.1.2) && decide (q.1.2 < q.2) &&
            decide (q.2 < q.1.1.length)) _ encBool)
      (ComputableInLogSpace.bool_or
        (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
            decide (q.2 - q.1.2 < 2 * (B.size + 1))) _ encBool)
        (ComputableInLogSpace.bool_and
          (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
              decide (q.2 - q.1.2 = 2 * (B.size + 1))) _ encBool)
          (ComputableInLogSpace.bool_or (logspace_pEqB B)
            (logspace_any_lt (ComputableInLogSpace.const B.size) (logspace_pLtBAt B)))))).congr_fun
      fun q => by
        rw [Bool.eq_iff_iff]
        simp [pLeB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]
  (logspace_any_lt
    (by logspace : ComputableInLogSpace (fun w : List Bool => w.length) _ encUnary)
    (ComputableInLogSpace.bool_and
      (by logspace : ComputableInLogSpace
        (fun p : List Bool × ℕ => decide (p.2 < p.1.length)) _ encBool)
      (logspace_any_lt
        (by logspace : ComputableInLogSpace (fun p : List Bool × ℕ => p.1.length) _ encUnary)
        (ComputableInLogSpace.bool_and
          (by logspace : ComputableInLogSpace (fun q : (List Bool × ℕ) × ℕ =>
              decide (1 ≤ q.1.2) && decide (q.1.2 < q.2) &&
                decide (q.2 < q.1.1.length)) _ encBool)
          (ComputableInLogSpace.bool_and logspace_pIsFrame
            (ComputableInLogSpace.bool_not hpLeB)))))).congr_fun fun w => by
    simp [pAnyBadB, pBadBAtS, pBadFrameB, Bool.and_assoc]

private theorem logspace_invRatBit :
    ComputableInLogSpace (fun p : ℕ × ℕ => invRatBit p.2 p.1)
      (encProd encUnary encUnary) encBool :=
  (ComputableInLogSpace.ite_decide (by logspace : ComputableInLogSpace
      (fun p : ℕ × ℕ => decide (p.1 = 2 * p.2.size + 10)) _ encBool)
    (ComputableInLogSpace.const false)
    (ComputableInLogSpace.ite_decide (by logspace : ComputableInLogSpace
        (fun p : ℕ × ℕ => decide (p.1 % 2 = 0)) _ encBool)
      (ComputableInLogSpace.const true)
      (ComputableInLogSpace.ite (by
          logspace : ComputableInLogSpace (fun p : ℕ × ℕ =>
            decide (p.1 / 2 = 0) || decide (p.1 / 2 = 2) || decide (p.1 / 2 = 3)) _ encBool)
        (ComputableInLogSpace.const true)
        (ComputableInLogSpace.ite_decide (by logspace : ComputableInLogSpace
            (fun p : ℕ × ℕ => decide (p.1 / 2 < 5)) _ encBool)
          (ComputableInLogSpace.const false)
          (computableInLogSpace_unaryTestBit.comp' (by logspace : ComputableInLogSpace
            (fun p : ℕ × ℕ => (p.1 / 2 - 5, p.2)) _ (encProd encUnary encUnary))))))).congr_fun
    fun p => by simp [invRatBit, Bool.or_eq_true, decide_eq_true_eq, Bool.or_assoc]

private theorem mem_NC_of_valid_pred {α : Type} (enc : α ↪ List Bool) (lenFn : α → ℕ)
    (hdrop : ∀ a k, encBitQuery enc (k, a) = List.replicate (2 * k) true ++ false :: enc a)
    (hcount : ∀ a, frameCount'T.run false (enc a) = List.replicate (lenFn a) true)
    (valid : List Bool → Bool) (hvalid : ComputableInLogSpace valid encBits encBool)
    (hvalid_iff : ∀ w, valid w = true ↔ ∃ (a : α) (k : ℕ), w = encBitQuery enc (k, a))
    (pred : ℕ → ℕ → Bool)
    (hpred : ComputableInLogSpace (fun p : ℕ × ℕ => pred p.1 p.2)
      (encProd encUnary encUnary) encBool) :
    {w : List Bool | ∃ a k, w = encBitQuery enc (k, a) ∧ pred k (lenFn a) = true} ∈
      LogspaceUniformNCAll := by
  have hK : ComputableInLogSpace (fun w : List Bool => (takeHeaderT.run true w).length / 2)
      encBits encUnary :=
    ComputableInLogSpace.unaryDiv
      (ComputableInLogSpace.bitsLength.comp (takeHeaderT.computableInLogSpace fun _ => rfl))
      (ComputableInLogSpace.const 2)
  have hd : ComputableInLogSpace (dropHeaderT.run false) encBits encBits :=
    dropHeaderT.computableInLogSpace fun _ => rfl
  have hf : ComputableInLogSpace (frameCount'T.run false) encBits encBits :=
    frameCount'T.computableInLogSpace fun _ => rfl
  have hM : ComputableInLogSpace
      (fun w : List Bool => (frameCount'T.run false (dropHeaderT.run false w)).length)
      encBits encUnary :=
    ComputableInLogSpace.bitsLength.comp (hf.comp hd)
  have hP := hpred.comp' (ComputableInLogSpace.pair hK hM)
  have hKM : ∀ (a : α) (k : ℕ),
      (takeHeaderT.run true (encBitQuery enc (k, a))).length / 2 = k ∧
      (frameCount'T.run false (dropHeaderT.run false (encBitQuery enc (k, a)))).length =
        lenFn a := fun a k =>
    ⟨by rw [hdrop, takeHeaderT_run, List.length_replicate]
        omega,
     by rw [hdrop, dropHeaderT_run, hcount, List.length_replicate]⟩
  refine mem_LogspaceUniformNCAll.mpr ⟨2, NL_subset_logspaceUniformNC_two (L_subset_NL
    ⟨_, ComputableInLogSpace.bool_and hvalid hP, fun w => ?_⟩)⟩
  simp only [Set.mem_ofPred_eq, Bool.and_eq_true]
  refine ⟨fun ⟨a, k, hw, hk⟩ => ?_, fun ⟨hv, hchk⟩ => ?_⟩
  · refine ⟨(hvalid_iff w).mpr ⟨a, k, hw⟩, ?_⟩
    subst hw
    rwa [(hKM a k).1, (hKM a k).2]
  · obtain ⟨a, k, rfl⟩ := (hvalid_iff w).mp hv
    rw [(hKM a k).1, (hKM a k).2] at hchk
    exact ⟨a, k, rfl, hchk⟩

private theorem init_uniform_of_valid {α : Type} (enc : α ↪ List Bool) (lenFn : α → ℕ)
    (h2 : ∀ a, 2 ≤ lenFn a) (hlen : ∀ a, lenFn a ≤ (enc a).length)
    (hdrop : ∀ a k, encBitQuery enc (k, a) = List.replicate (2 * k) true ++ false :: enc a)
    (hcount : ∀ a, frameCount'T.run false (enc a) = List.replicate (lenFn a) true)
    (valid : List Bool → Bool) (hvalid : ComputableInLogSpace valid encBits encBool)
    (hvalid_iff : ∀ w, valid w = true ↔ ∃ (a : α) (k : ℕ), w = encBitQuery enc (k, a)) :
    BitComputableIn nc1Discipline.initClass enc encRatList
      (fun a => List.ofFn fun _ : Fin (lenFn a) => ((lenFn a : ℚ))⁻¹) := by
  have hlenP : ComputableInLogSpace (fun p : ℕ × ℕ => decide (p.1 < p.2 * (2 * p.2.size + 11)))
      (encProd encUnary encUnary) encBool := by logspace
  have hbitP : ComputableInLogSpace (fun p : ℕ × ℕ =>
      decide (p.1 < p.2 * (2 * p.2.size + 11)) && invRatBit p.2 (p.1 % (2 * p.2.size + 11)))
      (encProd encUnary encUnary) encBool :=
    ComputableInLogSpace.bool_and hlenP (logspace_invRatBit.comp' (by
      logspace : ComputableInLogSpace (fun p : ℕ × ℕ =>
        (p.1 % (2 * p.2.size + 11), p.2)) _ (encProd encUnary encUnary)))
  refine ⟨⟨fun L => 2 * L ^ 2 + 11 * L, by fun_prop, fun a => ?_⟩, ?_, ?_⟩
  · have hm : 0 < lenFn a := Nat.lt_of_lt_of_le (by omega) (h2 a)
    have hl := hlen a
    rw [encRatList_inv_length (lenFn a) hm]
    calc lenFn a * (2 * (lenFn a).size + 11)
        ≤ lenFn a * (2 * lenFn a + 11) := Nat.mul_le_mul_left _
          (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.size_le.mpr Nat.lt_two_pow_self)) 11)
      _ ≤ (enc a).length * (2 * (enc a).length + 11) :=
          Nat.mul_le_mul hl (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hl) 11)
      _ = 2 * (enc a).length ^ 2 + 11 * (enc a).length := by ring
  · suffices h : outputBitLanguage enc encRatList
        (fun a => List.ofFn fun _ : Fin (lenFn a) => ((lenFn a : ℚ))⁻¹) =
      {w | ∃ a k, w = encBitQuery enc (k, a) ∧
        (decide (k < lenFn a * (2 * (lenFn a).size + 11)) &&
          invRatBit (lenFn a) (k % (2 * (lenFn a).size + 11))) = true} by
      rw [h]
      exact mem_NC_of_valid_pred enc lenFn hdrop hcount valid hvalid hvalid_iff
        (fun k m =>
          decide (k < m * (2 * m.size + 11)) && invRatBit m (k % (2 * m.size + 11))) hbitP
    ext w
    simp only [outputBitLanguage]
    refine exists_congr fun a => exists_congr fun k => and_congr_right fun _ => ?_
    have hm : 0 < lenFn a := Nat.lt_of_lt_of_le (by omega) (h2 a)
    rw [encRatList_inv_getElem?_iff (lenFn a) hm k]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  · suffices h : outputLenLanguage enc encRatList
        (fun a => List.ofFn fun _ : Fin (lenFn a) => ((lenFn a : ℚ))⁻¹) =
      {w | ∃ a k, w = encBitQuery enc (k, a) ∧
        decide (k < lenFn a * (2 * (lenFn a).size + 11)) = true} by
      rw [h]
      exact mem_NC_of_valid_pred enc lenFn hdrop hcount valid hvalid hvalid_iff
        (fun k m => decide (k < m * (2 * m.size + 11))) hlenP
    ext w
    simp only [outputLenLanguage]
    refine exists_congr fun a => exists_congr fun k => and_congr_right fun _ => ?_
    have hm : 0 < lenFn a := Nat.lt_of_lt_of_le (by omega) (h2 a)
    rw [encRatList_inv_length (lenFn a) hm]
    simp only [decide_eq_true_eq]

private theorem encBitQuery_eq {α : Type} (enc : α ↪ List Bool) (a : α) (k : ℕ) :
    encBitQuery enc (k, a) = List.replicate (2 * k) true ++ false :: enc a := by
  dsimp only [encBitQuery]
  rw [encProd_apply, encUnary_apply, delimit_replicate_true, List.append_assoc]
  rfl

/-- Uniform `NC` (`LogspaceUniformNCAll`) initialization of the simplex barycenter `(1/m, ..., 1/m)`
for arbitrary-bit-width `MaxInstance`, via `L ⊆ NL ⊆ LogspaceUniformNC 2`. -/
theorem maxInit_uniform :
    BitComputableIn nc1Discipline.initClass encMaxInstance encRatList
      (fun a => List.ofFn fun _ : Fin a.entries.length => ((a.entries.length : ℚ))⁻¹) :=
  init_uniform_of_valid encMaxInstance (fun a => a.entries.length) (fun a => a.two_le_length)
    (fun a => length_le_length_encList encIntBin a.entries) (encBitQuery_eq encMaxInstance)
    (fun a => frameCount'T_run_encIntList a.entries) (fun w => pValidCore (wOf w))
    logspace_pValidCore fun w =>
      ⟨fun h => by
         obtain ⟨a, k, hx⟩ := pValidCore_mp (wOf w) h
         exact ⟨a, k, by simpa [ofFn_wOf] using hx⟩,
       fun ⟨a, k, hw⟩ => pValidCore_mpr (wOf w) a k (by simpa [ofFn_wOf] using hw)⟩

/-- Uniform `NC` (`LogspaceUniformNCAll`) initialization of the simplex barycenter `(1/m, ..., 1/m)`
for bounded-entry `BoundedMaxInstance B`, via `L ⊆ NL ⊆ LogspaceUniformNC 2`. -/
theorem boundedMaxInit_uniform (B : ℕ) :
    BitComputableIn nc1Discipline.initClass (encBoundedMaxInstance B) encRatList
      (fun a => List.ofFn fun _ : Fin a.entries.length => ((a.entries.length : ℚ))⁻¹) :=
  init_uniform_of_valid (encBoundedMaxInstance B) (fun a => a.entries.length)
    (fun a => a.two_le_length) (fun a => length_le_length_encList encIntBin a.entries)
    (encBitQuery_eq (encBoundedMaxInstance B))
    (fun a => frameCount'T_run_encIntList a.entries)
    (fun w => pValidCore (wOf w) && !pAnyBadB B (wOf w))
    (ComputableInLogSpace.bool_and logspace_pValidCore
      (ComputableInLogSpace.bool_not (logspace_pAnyBadB B)))
    fun w => ⟨fun h => by
        simp only [Bool.and_eq_true] at h
        obtain ⟨a, k, hx⟩ := pValidCore_mp (wOf w) h.1
        rw [ofFn_wOf] at hx
        exact ⟨⟨a, (pAnyBadB_of_encProd_iff B (wOf w) a
          (by simpa [ofFn_wOf] using hx)).mp h.2⟩, k, hx⟩,
      fun ⟨a, k, hw⟩ => by
        have hw' : List.ofFn (wOf w) = encProd encUnary encMaxInstance (k, a.toMaxInstance) := by
          rw [ofFn_wOf, hw, encBitQuery_eq, encProd_apply, encUnary_apply, delimit_replicate_true,
            List.append_assoc]
          rfl
        exact Bool.and_eq_true_iff.mpr ⟨pValidCore_mpr (wOf w) a.toMaxInstance k hw',
          (pAnyBadB_of_encProd_iff B (wOf w) a.toMaxInstance hw').mpr a.le_bound⟩⟩

end Cslib.Complexity.ContinuousTime
