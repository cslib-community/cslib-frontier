/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.BinOutputDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowTaskSpace

/-!
# Task selection for the row output expression

The task kind selects a score, preparation, plain bin, copy bin, or correction
expression. All of these branches return a stream in the same port-value unit.
The auxiliary score used by the incoming gate retains its unit-interval scale.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib Cslib.RowCompression Cslib.SignedDigitStream Cslib.StreamArithmetic
open Matrix.FourthRootHierarchyParams
open Matrix.FourthRootHierarchyParams.NormalizedRow

/-- Select the row expression using the stored task and fixed constants. -/
def RowTaskData.outputExpr {m : ℕ} (τ : RowTaskData m) (s c ζBits rounds : ℕ) :
    NumExpr RowOutputInput :=
  let score := NumExpr.mul (.const 1 (2 ^ c)) (unitRowExpr s .score)
  let prep := NumExpr.mul (.const 1 (2 ^ c)) (unitRowExpr s .preparation)
  let bin routing := rowDecoderExpr s ζBits
    (binEntryExpr s c rounds m (decide (τ.frame.a = 0)) routing)
  let corr := rowDecoderExpr s ζBits (correctionEntryExpr s c rounds)
  match τ.kind, τ.prep with
  | .score _, _ => score
  | _, true => prep
  | .bin, false => bin .unrouted
  | .copyBin j, false => bin (copyBinRouting τ.stage τ.frame.a (decide (j = 0)))
  | .pilotCorr _, false | .corr _, false => corr

/-- The unit-score factor is an existing node of the score's port-value expression.
Starting the numeric controller there bypasses its port scaling. -/
def RowTaskData.unitScoreNode {m : ℕ} (τ : RowTaskData m) (s c ζBits rounds i : ℕ)
    (hscore : τ.kind = .score i) :
    {node : NumNode RowOutputInput // node ∈ (τ.outputExpr s c ζBits rounds).nodes} :=
  ⟨.main (unitRowExpr s .score), by
    apply NumExpr.child_mem_nodes (τ.outputExpr s c ζBits rounds).main_mem_nodes (b := true)
    simp only [outputExpr, hscore, NumNode.child, Bool.cond_true]⟩

/-- The selected node is the main node of the unit-score expression. -/
theorem RowTaskData.unitScoreNode_val {m : ℕ} (τ : RowTaskData m) (s c ζBits rounds i : ℕ)
    (hscore : τ.kind = .score i) :
    (τ.unitScoreNode s c ζBits rounds i hscore).val = .main (unitRowExpr s .score) := by
  unfold unitScoreNode
  rfl

/-- The selected expression gives the task's row function on the final signals and rank.
The second-signal unit includes the exact dyadic sensitivity of the estimator. -/
theorem RowTaskData.outputExpr_spec {P : ℕ} [Fact P.Prime] (τ : RowTask P concreteParams)
    (p : EstimatorParams) (s c ζBits : ℕ) {a : RowOutputInput → ℝ}
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (ha : ∀ i, |a i| ≤ 1)
    (hs : max (entryCap concreteParams) 16 ≤ (2 : ℝ) ^ s)
    (hrounds : concreteParams.k + 2 ≤ 2 ^ s)
    (hc : 2 * max (entryCap concreteParams) 16 ≤ (2 : ℝ) ^ c)
    (hcQ : 2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ c) :
    let expr := (ofTask τ).outputExpr s c ζBits concreteParams.k
    expr.Valid a ∧
      (2 : ℝ) ^ c * expr.eval a =
        taskFn p τ (2 ^ s * a .first) (2 ^ s * a .second) (2 ^ s * a .rank) := by
  let x := (2 : ℝ) ^ s * a .first
  let v := (2 : ℝ) ^ s * a .second
  let q := (2 : ℝ) ^ s * a .rank
  have hdecoded (entry : NumExpr RowOutputInput) (φ : ℝ → ℝ)
      (h : entry.Valid a ∧ |entry.eval a| ≤ 1 / 2 ∧ (2 : ℝ) ^ c * entry.eval a = φ x) :
      (rowDecoderExpr s ζBits entry).Valid a ∧
        (2 : ℝ) ^ c * (rowDecoderExpr s ζBits entry).eval a =
          entryOutput concreteParams φ p.ζ x v q := by
    obtain ⟨hvalid, hval⟩ := rowDecoderExpr_spec s ζBits h.1 h.2.1 (ha .second) (ha .rank)
    have hden : (2 : ℝ) ^ (s + ζBits) * a .second = v / p.ζ := by
      rw [hζ, div_eq_mul_inv, inv_inv, pow_add]
      dsimp only [v]
      ring
    refine ⟨hvalid, ?_⟩
    rw [hval, hden, entryOutput, ← mul_div_assoc, ← mul_assoc, h.2.2]
  have hunit (kind : UnitRowOutput) :
      let expr := NumExpr.mul (.const 1 (2 ^ c)) (unitRowExpr s kind)
      expr.Valid a ∧ (2 : ℝ) ^ c * expr.eval a = (unitRowExpr s kind).eval a := by
    obtain ⟨hv, -⟩ := unitRowExpr_spec s kind (ha .first) (ha .rank)
    refine ⟨⟨⟨one_le_pow₀ (by decide), by positivity⟩, hv⟩, ?_⟩
    simp only [NumExpr.eval, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_div, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ c ≠ 0), one_mul]
  have hscore : (unitRowExpr s .score).eval a = concreteParams.ϕ x * concreteParams.ρ q :=
    (unitRowExpr_spec s .score (ha .first) (ha .rank)).2
  have hprep : (unitRowExpr s .preparation).eval a =
      polynomialPrepCutoff4 concreteParams.θ x * concreteParams.ρ q :=
    (unitRowExpr_spec s .preparation (ha .first) (ha .rank)).2
  have hbin (symbol : Option (Fin (concreteParams.m + 1))) :=
    let routing := symbol.elim BinRouting.unrouted fun j =>
      copyBinRouting τ.stage τ.frame.a (decide (j = 0))
    let entry := binEntryExpr s c concreteParams.k concreteParams.m (decide (τ.frame.a = 0)) routing
    let route := symbol.elim (fun _ : ℝ => 1) (copyRoute concreteParams τ.stage)
    hdecoded entry (binFn concreteParams τ.frame.a route)
      (binEntryExpr_spec s c τ.stage τ.frame.a symbol (ha .first) hs hc)
  have hcorr := hdecoded (correctionEntryExpr s c concreteParams.k)
    concreteParams.toHierarchyParams.atomCutoff
    (correctionEntryExpr_spec s c (ha .first) hrounds hcQ)
  cases hk : τ.kind <;> cases hp : τ.prep <;>
    simp only [outputExpr, ofTask, RowFrameData.ofFrame, hk, hp, taskFn, RowTask.entryFn] <;>
    first
    | exact ⟨(hunit .score).1, (hunit .score).2.trans hscore⟩
    | exact ⟨(hunit .preparation).1, (hunit .preparation).2.trans hprep⟩
    | exact hbin none
    | exact hbin (some _)
    | exact hcorr

/-- The selected task's digit stream on the clamped row and its retained positions, a
normalised stream. Column gates and the table-budget guard are applied by the caller. -/
theorem RetentionInputDigits.taskOutputDigits_value {ι : Type} (x : RetentionInputDigits ι)
    {P : ℕ} [Fact P.Prime] (τ : RowTask P concreteParams) (p : EstimatorParams)
    (b c ζBits : ℕ) {mask : Finset ι} {z : ℝ} {w : ι → Fin 2 → ℝ}
    {pos : ℕ → Option ι} {K count : ℕ}
    (hlist : PosList mask z w count pos) (hK : 0 < K) (hz0 : 0 ≤ z)
    (hnorm : ∀ y i, |streamVal (fun t => (x.entry y i t).val)| ≤ 1)
    (hw : ∀ y i, (2 : ℝ) ^ (b + 3) * streamVal (fun t => (x.entry y i t).val) = w y i)
    (hzNorm : |streamVal (fun t => (x.oldDefault t).val)| ≤ 1)
    (hz : (2 : ℝ) ^ (b + 3) * streamVal (fun t => (x.oldDefault t).val) = z)
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹)
    (hs : max (entryCap concreteParams) 16 ≤ (2 : ℝ) ^ (b + 3))
    (hrounds : concreteParams.k + 2 ≤ 2 ^ (b + 3))
    (hc : 2 * max (entryCap concreteParams) 16 ≤ (2 : ℝ) ^ c)
    (hcQ : 2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ c)
    (y : ι) :
    let expr := (RowTaskData.ofTask τ).outputExpr (b + 3) c ζBits concreteParams.k
    |streamVal (fun t => (x.rowOutputDigits expr pos K count (some y) t).val)| ≤ 1 ∧
      (2 : ℝ) ^ c * streamVal (fun t => (x.rowOutputDigits expr pos K count (some y) t).val) =
        taskFn p τ (w y 0) (w y 1) (firstRank mask K z w) := by
  intro expr
  obtain ⟨hrNorm, hr⟩ := x.finalRankDigits_spec hlist hK (by positivity) hz0 hnorm hw hzNorm hz
  let a i := streamVal fun t => (x.rowOutputOperand pos K count (some y) i t).val
  have ha (i : RowOutputInput) : |a i| ≤ 1 := by
    cases i
    · exact hnorm y 0
    · exact hnorm y 1
    · exact hrNorm
  obtain ⟨hvalid, hval⟩ := RowTaskData.outputExpr_spec τ p (b + 3) c ζBits hζ ha hs hrounds hc hcQ
  unfold RetentionInputDigits.rowOutputDigits
  rw [NumExpr.streamVal_dig _ hvalid]
  refine ⟨NumExpr.abs_eval_le_one hvalid, ?_⟩
  rw [hval, show (2 : ℝ) ^ (b + 3) * a .first = _ from hw y 0,
    show (2 : ℝ) ^ (b + 3) * a .second = _ from hw y 1,
    show (2 : ℝ) ^ (b + 3) * a .rank = _ from hr]

end Matrix.HierarchyParams.H4RankEnvironment
