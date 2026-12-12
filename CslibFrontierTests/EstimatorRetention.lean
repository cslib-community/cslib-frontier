/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.BinOutputDigits
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedEntry
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedRowDigits
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DetectorLineDigits
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.FinalRankProc
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetentionInputProc
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowAccess
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-! # Boundary checks for the estimator's signed-digit retention comparison -/

open Matrix.HierarchyParams.H4RankEnvironment
open Cslib.SignedDigitStream Cslib.StreamArithmetic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

-- A hole reads zero. An unlisted endpoint reads the first-coordinate default, even if a
-- position outside the scan range names it. A listed endpoint reads its own coordinate.
example :
    let x : ClampedRowDigits ℕ :=
      ⟨fun i => if i = 1 then some 4 else if i = 2 then some 7 else none,
        fun _ _ => unitBitDigit 3, unitBitDigit 2⟩
    x.read (some 0) 0 2 = zeroDig ∧ x.lookup 2 7 0 2 = unitBitDigit 2 2 ∧
      x.lookup 2 7 1 2 = zeroDig ∧ x.lookup 2 4 0 3 = unitBitDigit 3 3 := by
  intro x
  simp [x, ClampedRowDigits.read, ClampedRowDigits.lookup, List.range_succ, List.find?]

-- Either operand can supply the positive digit. Two zero operands give zero,
-- and the read preserves the initial state in each case.
example :
    let input (positive : Option ℕ) (q : Option IndexedDigitOffset) (s : ℕ) :=
      ((IndexedDigitOffset.decodeRequest 0 q).elim zeroDig fun (i, j) =>
        if j = 0 ∧ positive = some i then toDig 1 else zeroDig, s)
    (finalRankMaximumProc.script 0).run (input (some 0)) 7 = (toDig 1, 7) ∧
      (finalRankMaximumProc.script 0).run (input (some 1)) 7 = (toDig 1, 7) ∧
        (finalRankMaximumProc.script 0).run (input none) 7 = (zeroDig, 7) := by
  decide

-- A zero preparation weight can still have a correction precursor port.
example :
    RowAccessClass.correction.Admits 1 (2 / 5) 0 ∧
      Cslib.polynomialPrepCutoff4 (1 : ℝ) (2 / 5) = 0 ∧
      Cslib.polynomialAuxCutoff4 (1 : ℝ) (2 / 5) 0 = 1 := by
  have h : RowAccessClass.correction.Admits 1 (2 / 5) 0 := by
    norm_num [RowAccessClass.Admits, RowAccessClass.entryThreshold, RowAccessClass.rankThreshold]
  exact ⟨h, Cslib.polynomialPrepCutoff4_eq_zero (by norm_num) (by norm_num),
    RowAccessClass.auxiliary_one_of_correction (by norm_num) (by norm_num) (by norm_num) h⟩

open Matrix.FourthRootHierarchyParams Cslib in
-- A unit detector score lies below the auxiliary exposure threshold.
example :
    let v := concreteParams.θ / 200
    concreteParams.ϕ v * concreteParams.ρ 0 = 1 ∧
      RowAccessClass.score.Admits concreteParams.θ v 0 ∧
      ¬RowAccessClass.auxiliary.Admits concreteParams.θ v 0 := by
  intro v
  have entry : concreteParams.ϕ v = 1 := by
    unfold v
    rw [concreteParams, concrete_ϕ, concrete_θ, polynomialSwitch4_of_ge]
    all_goals norm_num
  have rank : concreteParams.ρ 0 = 1 := concreteParams.ρ_one 0 concreteParams.η_pos.le
  refine ⟨by rw [entry, rank, one_mul], ?_, ?_⟩
  · apply RowAccessClass.score_of_ne_zero (v := v) (r := 0)
    · rw [sub_self, abs_zero]
      positivity
    · rw [sub_self, abs_zero]
      positivity
    · rw [entry, rank, one_mul]
      exact one_ne_zero
  · intro admits
    have cutoff := admits.1
    change concreteParams.θ / 10 < concreteParams.θ / 200 at cutoff
    linarith [concreteParams.θ_pos]

open Cslib.RowCompression in
-- The padded rank rejects an omitted default of one, even when the real row contains
-- fewer positions than the requested rank.
example (c : RowAccessClass) :
    let s := Finset.range 1
    let row : ℕ → Fin 2 → ℝ := fun _ => defaultEntry 1
    let r := firstRank s 2 1 row
    ¬c.Admits 1 1 r := by
  intro s row r h
  have hlt : r < 1 :=
    RowAccessClass.rank_lt_entry (by norm_num) (by norm_num) (by norm_num) h
  exact (not_lt_of_ge default_le_firstRank) hlt

-- A hole provides no endpoint even if every real candidate would pass the auxiliary test.
example :
    let entry : ℕ → ℝ := fun _ => 1 / 5
    let pos (i : ℕ) := if i = 0 then some 3 else none
    RowAccessClass.auxiliary.position 1 entry 0 pos 0 = some 3 ∧
      RowAccessClass.auxiliary.position 1 entry 0 pos 1 = none := by
  intro entry pos
  constructor
  · apply RowAccessClass.position_eq_some_iff.mpr
    refine ⟨rfl, ?_⟩
    norm_num [entry, RowAccessClass.Admits, RowAccessClass.entryThreshold,
      RowAccessClass.rankThreshold]
  · rw [RowAccessClass.position]
    rfl

-- A prefix tying the strict entry cutoff is rejected. Increasing that prefix admits the port
-- with the same rank prefix. Both executions restore the caller.
example :
    let c := RowAccessClass.correction
    let read (place : ℕ) (rank : Bool) (j : ℕ) :=
      if rank then zeroDig else unitBitDigit place j
    let oracle (place : ℕ) (q : Option (Bool × ℕ)) (s : Bool) :=
      (q.elim zeroDig (fun (rank, j) => read place rank j), s)
    ((c.exposureProc (4 / 3) 0 4).script ()).run (oracle 4) true = (false, true) ∧
      ((c.exposureProc (4 / 3) 0 4).script ()).run (oracle 3) false = (true, false) := by
  intro c read oracle
  constructor
  · rw [RowAccessClass.run_exposureProc c (by norm_num) 0 4 (read 4) _ _ (fun _ _ _ => rfl) rfl]
    norm_num [c, read, RowAccessClass.Admits, RowAccessClass.entryThreshold,
      RowAccessClass.rankThreshold, streamPrefix, Finset.sum_range_succ, unitBitDigit, toDig,
      zeroDig]
  · rw [RowAccessClass.run_exposureProc c (by norm_num) 0 4 (read 3) _ _ (fun _ _ _ => rfl) rfl]
    norm_num [c, read, RowAccessClass.Admits, RowAccessClass.entryThreshold,
      RowAccessClass.rankThreshold, streamPrefix, Finset.sum_range_succ, unitBitDigit, toDig,
      zeroDig]

-- A floor digit is one only at the sum of the floor shift and the input-unit exponent.
example :
    (retentionFloorDigit 3 2 1 21).val = 0 ∧
      (retentionFloorDigit 3 2 1 22).val = 1 ∧
      (retentionFloorDigit 3 2 1 23).val = 0 := by
  decide

-- The first group makes no old-entry request, and the increment begins at three times the slack.
example :
    retentionInputRequest ⟨true, 2, 6⟩ (some (0, 6)) = none ∧
      retentionInputRequest ⟨true, 2, 6⟩ (some (1, 5)) = none ∧
      retentionInputRequest ⟨true, 2, 6⟩ (some (1, 6)) = some (1, 0) ∧
      retentionInputRequest ⟨false, 2, 6⟩ (some (0, 6)) = some (0, 6) := by
  decide

private theorem query_space :
    ComputableInSpace (some : ℕ × ℕ → Option (ℕ × ℕ)) (encPair encNat encNat)
      (encOption (encPair encNat encNat)) fun q => (encPair encNat encNat q).length :=
  budget_optionSome (budget_id (.refl _))

private def last (j : ℕ) : Dig := if j = 16 then ⟨1, by decide⟩ else zeroDig

private def accept (size : ℕ → Dig) :
    (Unit ⊕ Option (ℕ × ℕ)) → Bool → (Bool ⊕ Dig) × Bool
  | .inl (), b => (.inl true, b)
  | .inr (some (0, j)), b => (.inr (size j), b)
  | .inr _, b => (.inr zeroDig, b)

-- A tie rejects a representative, including when both streams are zero.
example :
    ((retentionProc (encFinite Dig) query_space 0 0 0).script 1).run
      (accept fun _ => zeroDig) false = (false, false) := by
  rw [run_retentionProc _ query_space 0 0 0 1 true (fun _ => zeroDig) (fun _ => zeroDig)
    rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl]
  simp [retentionDecision]

-- A strict difference at the final allowed place changes the decision.
example :
    ((retentionProc (encFinite Dig) query_space 0 0 0).script 1).run (accept last) true =
      (true, true) := by
  rw [run_retentionProc _ query_space 0 0 0 1 true last (fun _ => zeroDig)
    rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl]
  norm_num [retentionDecision, retentionPlace, streamPrefix, Finset.sum_range_succ, last, zeroDig]

private def reject : (Unit ⊕ Option (ℕ × ℕ)) → Bool → (Bool ⊕ Dig) × Bool
  | .inl (), b => (.inl false, b)
  | .inr none, b => (.inr zeroDig, b)
  | .inr (some _), b => (.inr zeroDig, !b)

-- A rejected representative test requires no correct digit answers or digit state restoration.
example :
    ((retentionProc (encFinite Dig) query_space 0 0 0).script 1).run reject false =
      (false, false) := by
  simpa only [retentionDecision, Bool.false_and] using
    (run_retentionProc _ query_space 0 0 0 1 false (fun _ => zeroDig) (fun _ => zeroDig)
      (oracle := reject) (s := false) rfl (by simp) (by simp) rfl)


-- A shift by two clips a half of either sign to the corresponding unit endpoint.
-- A smaller input stays between the two bounds.
example :
    (shiftClipDigit 2 (unitBitDigit 1) 0).val = 1 ∧
      (shiftClipDigit 2 (fun j => negDig (unitBitDigit 1 j)) 0).val = -1 ∧
      (shiftClipDigit 2 (unitBitDigit 3) 1).val = 1 := by
  decide

-- The native procedure clips the positive half after scaling and preserves the caller state.
example :
    (shiftClipProc.script (0, 2)).run
      (fun q (state : Bool) => (q.elim zeroDig (unitBitDigit 1), state)) true =
        (toDig 1, true) := by
  rw [run_shiftClipProc (x := unitBitDigit 1) 0 2 (fun _ _ => rfl) rfl]
  refine Prod.ext ?_ rfl
  decide


-- A large first rank is capped at three times the threshold. A zero first rank leaves the
-- threshold as the default. Both results are in four times the input unit.
example :
    let a (rank : ℝ) : DefaultDigitInput → ℝ
      | .threshold => 1 / 8
      | .oldDefault => 0
      | .firstRank => rank
    defaultQuarterExpr.eval (a 1) = 3 / 32 ∧ defaultQuarterExpr.eval (a 0) = 1 / 32 := by
  norm_num [defaultQuarterExpr, NumExpr.eval, max_def, min_def]


-- Zero radius forces the default. A unit signal with a large radius is preserved.
-- The four operands are in their respective units when the input unit is one.
example :
    let a (threshold size default : ℝ) : EntryUpdateInput → ℝ
      | .threshold => threshold
      | .halfSize => size
      | .coordinate => 1
      | .quarterDefault => default
    entryUpdateExpr.eval (a (1 / 2) (1 / 4) (1 / 8)) = 1 / 128 ∧
      entryUpdateExpr.eval (a 0 (1 / 2) 0) = 1 / 64 := by
  norm_num [entryUpdateExpr, NumExpr.eval, max_def, min_def]


-- At rank zero the row gate is open. The clipped denominator is one half at
-- second signal zero and one at second signal one.
example :
    let a (v : ℝ) : RowOutputInput → ℝ
      | .second => v
      | _ => 0
    let expr := rowDecoderExpr 0 0 (.const 1 2)
    expr.eval (a 0) = 1 ∧ expr.eval (a 1) = 1 / 2 := by
  intro a expr
  have he (v : ℝ) : (NumExpr.const 1 2).Valid (a v) := ⟨by decide, by decide⟩
  have hb (v : ℝ) : |(NumExpr.const 1 2).eval (a v)| ≤ 1 / 2 := by norm_num [NumExpr.eval]
  have h (v : ℝ) (hv : |v| ≤ 1) :=
    (rowDecoderExpr_spec 0 0 (he v) (hb v) (a := a v) hv (by norm_num [a])).2
  have hρ := Matrix.FourthRootHierarchyParams.concreteParams.ρ_one 0
    Matrix.FourthRootHierarchyParams.concreteParams.η_pos.le
  constructor
  · rw [show expr.eval (a 0) = _ from h 0 (by norm_num)]
    norm_num [a, NumExpr.eval, hρ,
      Matrix.FourthRootHierarchyParams.NormalizedRow.clip, min_def, max_def]
  · rw [show expr.eval (a 1) = _ from h 1 (by norm_num)]
    norm_num [a, NumExpr.eval, hρ,
      Matrix.FourthRootHierarchyParams.NormalizedRow.clip, min_def, max_def]


-- The two neighboring offsets fall on opposite sides of the routing transition.
example :
    copyBinRouting 6 7 false = .uniform ∧ copyBinRouting 6 8 true = .transition true ∧
      copyBinRouting 6 9 false = .onlyPrimary false ∧ copyBinRouting 100 0 true = .uniform := by
  decide

open Cslib.RowCompression in
-- A single score in row unit two becomes one half in vector units before ranking.
example :
    (streamVal fun t =>
      (detectorLineDigits (fun _ => some ()) (fun _ => unitBitDigit 2) 1 1 1 t).val) =
        (1 / 2 : ℝ) := by
  let score (_ : Unit) : ℝ := 1 / 2
  have hp : PosList (Finset.univ : Finset Unit) 0 (fun x => defaultEntry (score x)) 1
      (fun _ => some ()) :=
    ⟨fun _ hi _ hj _ _ _ => by omega, fun _ _ _ _ => Finset.mem_univ _,
      fun x h => False.elim (h 0 (by decide) (by cases x; rfl))⟩
  have hs (x : Unit) :
      (streamVal fun t => (shiftClipDigit 1 (unitBitDigit 2) t).val) = score x := by
    rw [shiftClipDigit_value, streamVal_unitBitDigit, shiftClipVal, zpow_natCast]
    norm_num [score]
  unfold detectorLineDigits
  rw [columnRankDigits_value _ (by decide) hp (fun _ => by norm_num [score]) hs]
  apply le_antisymm (Finset.kthLargest_le (by norm_num) (fun _ _ => le_rfl))
  rw [Finset.le_kthLargest_iff (by decide) (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num [score, Finset.univ_unique]
