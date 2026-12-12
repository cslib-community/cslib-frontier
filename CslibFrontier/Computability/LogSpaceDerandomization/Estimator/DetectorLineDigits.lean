/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ColumnGateDigits
public import CslibFrontier.Computability.StreamArithmetic.ShiftClipProc

/-!
# Digits of a detector line

A detector line reads an order statistic of the score column. Before
comparison, each score leaves the port-value unit and enters the vector's
unit interval. This shift is exact because a score table is bounded by one.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib Cslib.Probability Cslib.RowCompression Cslib.SignedDigitStream Cslib.StreamArithmetic
open Matrix.FourthRootHierarchyParams Turing.MultiTapeTM Finset

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]

private theorem rowEst_score_mem (p : EstimatorParams) (B : HierarchyBase HP)
    (R : ℕ → Estimates P HP) (M i : ℕ) (v : VecTask P) (σ : Environment P 3) (x y : ZMod P) :
    rowEst p B R M (v.score i) σ x y ∈ Set.Icc 0 1 := by
  let τ := v.score (HP := HP) i
  have hn : τ.detectors.isSome = false := rfl
  by_cases ho : Open p.A M τ.rank τ.frame.a τ.frame.u
  · rw [rowEst, ite_eq_left ho, hn]
    simp only [preTable, VecTask.score, RowTask.masked, Bool.false_eq_true, false_and,
      ↓reduceIte, mul_one, taskTable, rowTable, taskFn]
    exact ⟨mul_nonneg (HP.ϕ_nonneg _) (HP.ρ_nonneg _),
      (mul_le_of_le_one_left (HP.ρ_nonneg _) (HP.ϕ_le_one _)).trans (HP.ρ_le_one _)⟩
  · rw [rowEst, ite_eq_right ho]
    exact ⟨le_rfl, zero_le_one⟩

open Classical in
/-- A detector line is zero when its score row closes at the trial's budget. -/
theorem detectorLine_eq_zero_of_closed (B : HierarchyBase HP) (p : EstimatorParams)
    (R : ℕ → Estimates P HP) (M i : ℕ) (v : VecTask P) (σ : Environment P 3) (y : ZMod P)
    (q : Bool × Fin (HP.m + 1)) (hkind : v.kind = .detector i)
    (closed : ¬Open p.A M (v.score (HP := HP) i).rank v.scoreFrame.a v.scoreFrame.u) :
    v.line (rowEst p B R M) (R M).vec (v.weights (R M).vec) q σ y = 0 := by
  rw [VecTask.line, hkind]
  refine le_antisymm (kthLargest_le le_rfl fun x _ => ?_) kthLargest_nonneg
  exact le_of_eq (ite_eq_right closed)

open Classical in
/-- An open detector score reads the final clamped first coordinate and its
default-padded rank. Its row has no column multiplier. -/
theorem rowEst_score_eq_clamped (p : EstimatorParams) (B : HierarchyBase HP)
    (R : ℕ → Estimates P HP) (M b i : ℕ) (v : VecTask P)
    (σ : Environment P 3) (x y : ZMod P)
    (hopen : Open p.A M (v.score (HP := HP) i).rank v.scoreFrame.a v.scoreFrame.u)
    (hb : HP.θ + 64 * (scaleCount HP + 1) * lineCap HP ≤ (2 : ℝ) ^ b)
    (hζ0 : 0 ≤ p.ζ) (hζ1 : p.ζ ≤ 1) (hR : ∀ j, (R j).Shaped) :
    let τ := v.score (HP := HP) i
    let state := taskClampedState p B R M b τ σ x
    let targets : Finset (ZMod P) := {z | v.scoreFrame.Y (copyBase P HP) v.scoreFrame.a σ z}
    rowEst p B R M τ σ x y =
      HP.ϕ (state.row y 0) * HP.ρ (firstRank targets HP.K state.defaultValue state.row) := by
  intro τ state targets
  have hn : τ.detectors.isSome = false := rfl
  have openRow : Open p.A M τ.rank τ.frame.a τ.frame.u := hopen
  rw [rowEst, ite_eq_left openRow, hn]
  simp only [preTable, τ, VecTask.score, RowTask.masked, Bool.false_eq_true, false_and,
    ↓reduceIte, mul_one, taskFn]
  obtain ⟨_, score⟩ := exists_score_rowFunction HP
  rw [taskTable_eq_taskClamped score le_rfl (by intros; rfl) hb hζ0 hζ1 hR]
  rfl

private theorem streamVal_detectorScore {c : ℕ} {read : ℕ → Dig} {score : ℝ}
    (hs : score ∈ Set.Icc 0 1)
    (hr : (2 : ℝ) ^ c * streamVal (fun t => (read t).val) = score) :
    (streamVal fun t => (shiftClipDigit c read t).val) = score := by
  have h := shiftClipDigit_value_mul c (R := 1) (input := read) zero_le_one
    (by simpa only [one_mul] using hr)
  rwa [one_mul, min_eq_right hs.2, max_eq_right (by linarith [hs.1])] at h

/-- The rank of the score column after converting the row digits to the vector unit. -/
noncomputable def detectorLineDigits {V : Type} (pos : ℕ → Option V) (read : V → ℕ → Dig)
    (c k count t : ℕ) : Dig :=
  columnRankDigits pos (fun x => shiftClipDigit c (read x)) k count t

noncomputable section

local instance : Fintype Dig := Fintype.ofFinite Dig

/-- Read a predecessor score through the shift and clamp, then restore the target cursor.
An absent rank operand is answered locally. -/
def detectorLineReply {S : Type} {K : ℕ} (c : ℕ)
    (down : ℕ → S → Option (Fin K × S)) (score : ℕ → S → Dig × S) (up : Fin K → S → S)
    (q : Option (ℕ × ℕ)) (s : S) : Dig × S :=
  match q with
  | none => (zeroDig, s)
  | some (i, j) =>
    let scaled (z : S) := (shiftClipProc.script (j, c)).run
      (fun p state => p.elim (zeroDig, state) fun b => score b state) z
    ((ProductVisit.proc K zeroDig).script ()).run
      (ProductVisit.oracle (fun _ => true) (down i) (fun _ => true) scaled up) s

/-- The detector rank procedure returns the specified digit when the predecessor callbacks
implement the list and the row reads restore their source cursor. -/
theorem run_detectorLineDigits {V S : Type} {K : ℕ} {encQ : Option (ℕ × ℕ) ↪ List Bool}
    (hQ : ComputableInSpace (fun q : ℕ × ℕ => some q) (encPair encNat encNat) encQ
      fun q => (encPair encNat encNat q).length)
    (pos : ℕ → Option V) (read : V → ℕ → Dig) (c k count t : ℕ) (cursor : S → V)
    (down : ℕ → S → Option (Fin K × S)) (score : ℕ → S → Dig × S) (up : Fin K → S → S)
    (s : S) (hdown : ∀ i, (down i s).map (fun (_, z) => cursor z) = pos i)
    (hscore : ∀ j z, score j z = (read (cursor z) j, z))
    (hup : ∀ {i token z}, down i s = some (token, z) → up token z = s) :
    ((rankProc encDig hQ).script ⟨t, count, k⟩).run (detectorLineReply c down score up) s =
      (detectorLineDigits pos read c k count t, s) := by
  unfold detectorLineDigits
  refine run_columnRankDigits hQ pos (fun x => shiftClipDigit c (read x)) k count t
    (detectorLineReply c down score up) s ?_ rfl ?_
  · intro i j
    apply run_columnScoreDigits pos (fun x => shiftClipDigit c (read x)) cursor
      down _ up i j s (hdown i) _ hup
    intro z
    exact run_shiftClipProc j c (fun b _ => hscore b z) rfl
  · intro x
    rw [shiftClipDigit_value]
    exact abs_shiftClipVal_le_one _ _

end

open Classical in
/-- A nonzero detector score passes the exposure test on the clamped row, giving
the coverage premise for the positive score bucket count. -/
theorem detectorScore_admits (B : HierarchyBase concreteParams)
    (p : EstimatorParams) (E : ℕ → Estimates P concreteParams)
    (M i b : ℕ) (v : VecTask P) (σ : Environment P 3) (x y : ZMod P) (entry rank : ℝ)
    (hb : concreteParams.θ + 64 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ b) (hζ0 : 0 ≤ p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ j, (E j).Shaped) :
    let τ := v.score (HP := concreteParams) i
    let row := taskClampedState p B E M b τ σ x
    let terminals : Finset (ZMod P) := {z | τ.frame.Y (copyBase P concreteParams) τ.frame.a σ z}
    |row.row y 0 - entry| ≤ concreteParams.θ / 10000 →
    |firstRank terminals concreteParams.K row.defaultValue row.row - rank| ≤
      concreteParams.θ / 10000 →
    rowEst p B E M τ σ x y ≠ 0 →
    RowAccessClass.score.Admits concreteParams.θ entry rank := by
  intro τ row terminals he hr hscore
  have opened : Open p.A M τ.rank τ.frame.a τ.frame.u := by
    by_contra closed
    apply hscore
    rw [rowEst, ite_eq_right closed]
  have scoreEq := rowEst_score_eq_clamped p B E M b i v σ x y opened hb hζ0 hζ1 hE
  exact RowAccessClass.score_of_ne_zero he hr (scoreEq ▸ hscore)

open Classical in
/-- The order statistic of the listed estimates equals the detector line. The list
covers each nonzero score in the retained source mask, and each score stream uses
the row unit `2 ^ c`. -/
theorem detectorLineDigits_value (B : HierarchyBase HP) (p : EstimatorParams)
    (R : ℕ → Estimates P HP) (M i c : ℕ) (v : VecTask P) (σ : Environment P 3) (y : ZMod P)
    (hkind : v.kind = .detector i) {pos : ℕ → Option (ZMod P)} {count : ℕ}
    (read : ZMod P → ℕ → Dig) (q : Bool × Fin (HP.m + 1)) :
    let score x := rowEst p B R M (v.score i) σ x y
    PosList {x | v.scoreFrame.X (copyBase P HP) σ x} 0
      (fun x => defaultEntry (score x)) count pos →
    (∀ x, (2 : ℝ) ^ c * streamVal (fun t => (read x t).val) = score x) →
    (streamVal fun t => (detectorLineDigits pos read c HP.J count t).val) =
      v.line (rowEst p B R M) (R M).vec (v.weights (R M).vec) q σ y := by
  intro score hpos hread
  rw [VecTask.line, hkind]
  refine columnRankDigits_value _ HP.J_pos hpos (rowEst_score_mem p B R M i v σ · y) ?_
  exact fun x => streamVal_detectorScore (rowEst_score_mem p B R M i v σ x y) (hread x)

open Classical in
/-- The detector line is the rank stream obtained by scanning positive buckets on the score
frame. The buckets use the same shifted stream on each retained source, and saturate at the
detector rank. Each count is taken in the detector trial's environment. -/
theorem detectorBucketRankDigit_value (B : HierarchyBase HP) (p : EstimatorParams)
    (R : ℕ → Estimates P HP) (M i c : ℕ) (v : VecTask P) (σ : Environment P 3) (y : ZMod P)
    (hkind : v.kind = .detector i) (read : ZMod P → ℕ → Dig) (count : ℕ → ℕ → ℕ)
    (q : Bool × Fin (HP.m + 1)) :
    let score x := rowEst p B R M (v.score i) σ x y
    let shifted x := shiftClipDigit c (read x)
    let sources : Finset (ZMod P) := {x | v.scoreFrame.X (copyBase P HP) σ x}
    (∀ t bucket, 0 < bucket → bucket ≤ 2 ^ t →
      count t bucket = min HP.J #{x ∈ sources | scoreWord (shifted x) t = bucket}) →
    (∀ x, (2 : ℝ) ^ c * streamVal (fun t => (read x t).val) = score x) →
    (streamVal fun t => (scoreBucketRankDigit count HP.J t).val) =
      v.line (rowEst p B R M) (R M).vec (v.weights (R M).vec) q σ y := by
  intro score shifted sources hcount hread
  have hscore x := rowEst_score_mem p B R M i v σ x y
  have hshift x : (streamVal fun t => (shifted x t).val) = score x :=
    streamVal_detectorScore (hscore x) (hread x)
  have hval := streamVal_scoreBucketRankDigit sources shifted HP.J_pos count hcount
    (fun x _ => (hshift x).trans_le (hscore x).2)
  simp_rw [hshift] at hval
  rw [VecTask.line, hkind]
  exact hval

open Classical in
/-- Bucket counts through the requested place bound the error of the detector prefix.
The source streams are in the detector's unit interval. -/
theorem abs_detectorBucketRankPrefix_sub_lt (B : HierarchyBase HP) (p : EstimatorParams)
    (R : ℕ → Estimates P HP) (M i T : ℕ) (v : VecTask P) (σ : Environment P 3) (y : ZMod P)
    (hkind : v.kind = .detector i) (read : ZMod P → ℕ → Dig) (count : ℕ → ℕ → ℕ)
    (q : Bool × Fin (HP.m + 1)) :
    let score x := rowEst p B R M (v.score i) σ x y
    let sources : Finset (ZMod P) := {x | v.scoreFrame.X (copyBase P HP) σ x}
    (∀ t ≤ T, ∀ bucket, 0 < bucket → bucket ≤ 2 ^ t →
      count t bucket = min HP.J #{x ∈ sources | scoreWord (read x) t = bucket}) →
    (∀ x ∈ sources, (streamVal fun t => (read x t).val) = score x) →
    |streamPrefix (fun t => (scoreBucketRankDigit count HP.J t).val) T -
      v.line (rowEst p B R M) (R M).vec (v.weights (R M).vec) q σ y| < 2 / (2 : ℝ) ^ T := by
  intro score sources hcount hread
  rw [VecTask.line, hkind]
  change |_ - kthLargest HP.J sources score| < _
  rw [← kthLargest_congr (k := HP.J) hread]
  exact abs_scoreBucketRankPrefix_sub_lt sources read HP.J_pos count T hcount
    (fun x hx => (hread x hx).trans_le (rowEst_score_mem p B R M i v σ x y).2)

open Classical in
/-- The tour of the detector's score column gives the detector line when its eligible starts
are exactly the score ports arriving at the target. The score must use the same unit-interval digit
stream at its source and during assembly. The rank uses the trial's source mask and environment. -/
theorem detectorTourRankDigit_value (B : HierarchyBase HP) (p : EstimatorParams)
    (e₀ : ZMod P → ℝ) {N : ℕ} (Q : PortSystem B (estimates p B e₀) N)
    (M i : ℕ) (v : VecTask P) (σ : Environment P 3) (y : ZMod P)
    (hkind : v.kind = .detector i) (hcover : Q.CoversRowsAt M)
    {S κ ι φ β : Type} (motion : Tour S κ ι φ β)
    {LegalMotion : κ → Prop} {LegalCursor : S → Prop} (hs : motion.Sound LegalMotion LegalCursor)
    (cursor : ZMod P ↪ S) (address : ZMod P → Fin N → Option κ)
    (target : κ) (htarget : LegalMotion target)
    (hy : LegalCursor (cursor y)) {h : ℕ} (hb : motion.Below h (cursor y, target))
    (read : ZMod P → ℕ → Dig) (readPort : κ → S → ℕ → Dig)
    (eligible : S → κ → Prop)
    (q : Bool × Fin (HP.m + 1)) :
    let E := estimates p B e₀ M
    let score x := E.row (v.score i) σ x y
    let sources : Finset (ZMod P) := {x | v.scoreFrame.X (copyBase P HP) σ x}
    let port x i' := Q.pos (v.score i) M σ x i' = some y
    let count t bucket := min HP.J ((ScoreTerminalTour.tour motion t readPort).marks true
      (h + (2 * (t + 5) + 2)) ((bucket, cursor y), .motion target)).length
    (∀ x, streamVal (fun t => (read x t).val) = score x) →
    (∀ s a, LegalMotion a ∧ LegalCursor s ∧ motion.mark a = true ∧
      motion.Reach (s, a) (cursor y, target) ∧ eligible s a ↔
        ∃ x ∈ sources, ∃ i', s = cursor x ∧ address x i' = some a ∧ port x i') →
    (∀ s a, ¬eligible s a → streamVal (fun j => (readPort a s j).val) = 0) →
    (∀ x i', x ∈ sources → port x i' →
      ∃ a, address x i' = some a ∧ readPort a (cursor x) = read x) →
    (streamVal fun t => (scoreBucketRankDigit count HP.J t).val) =
      v.line E.row E.vec (v.weights E.vec) q σ y := by
  intro E score sources port count hread hreach hzero hreadPort
  have hscore (x : ZMod P) : score x ∈ Set.Icc 0 1 := by
    change (estimates p B e₀ M).row (v.score i) σ x y ∈ Set.Icc 0 1
    rw [estimates_row_eq]
    exact rowEst_score_mem p B _ M i v σ x y
  have hc t bucket (hpos : 0 < bucket) :
      count t bucket = min HP.J #{x ∈ sources | scoreWord (read x) t = bucket} := by
    apply congrArg (min HP.J)
    apply ScoreTerminalTour.marks_sourceBucket_length motion t readPort hs htarget hy hb
      sources port cursor address read eligible hreach ?_ ?_ ?_ true
    · intro s a hw
      by_contra hn
      exact hpos.ne' (hw.symm.trans (scoreWord_eq_zero (hzero s a hn) t))
    · intro x i' hx hi
      obtain ⟨a, ha, hd⟩ := hreadPort x i' hx hi
      exact ⟨a, ha, congrArg (scoreWord · t) hd⟩
    · intro x _ hw
      have hn : score x ≠ 0 := by
        intro hz
        exact hpos.ne' (hw.symm.trans (scoreWord_eq_zero ((hread x).trans hz) t))
      obtain ⟨index, hp⟩ := hcover (v.score i) σ x y hn
      exact ⟨index, hp, fun index' hp' => Q.pos_inj (v.score i) M σ x index' index y hp' hp⟩
  have hval := streamVal_scoreBucketRankDigit sources read HP.J_pos count
    (fun t bucket hp _ => hc t bucket hp) (fun x _ => (hread x).trans_le (hscore x).2)
  simp_rw [hread] at hval
  rw [VecTask.line, hkind]
  exact hval

end Matrix.HierarchyParams.H4RankEnvironment
