/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedRows
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorLineDigits
-- Unfolds the unexposed `VecCallData.midpointRewardDigit` to show that it reads zero at a source
-- whose symbol is not the line's copy symbol.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.MidpointRewardDigits

/-!
# Vector digits computed from the reads

The machine answers a vector call at budget `M` from its own reads below `M`. The guarded
estimate request selects the base reward, zero, or the clamped prefix of the vector's lines at
the budgets below `M`, in the unit `2 ^ (c + r)`. A reward line is a midpoint or parent reward
read at the copy parent. A detector line is the rank of the scores of the score frame's sources,
taken from saturated counts of the score buckets, and zero when the score row is closed. Each
source's score is the unit score of its clamped row at the target, evaluated on the streams that
the reads generate, as the gate counts of `cappedRowDigits` are.

These digits are defined here from the reads below `M` alone. When the reads agree below `M`
with a port system covering below `M`, they represent the vector at `M`. With the row digits of
`cappedRowRead`, the reads built budget by budget therefore agree at every budget with one port
system whose positions are `cappedPos`.

## Main definitions

* `cappedLineDigit`: the digits of a vector line at a budget, from the reads.
* `cappedVecRead`: the digits of a stored vector call, from the reads below its clock.

## Main results

* `cappedVecRead_congr`: the vector digits at clock `M` read only calls below `M`.
* `cappedReads_vector`: reads built with `cappedVecRead` answer every vector call by it.
* `cappedLineDigit_value`: under agreement below `M`, the line digits at a budget below `M`
  represent the line of the estimates there.
* `cappedVecRead_value`: under agreement below `M`, the digits represent the vector at `M`.
* `PortSystem.exists_cappedPos_readAgrees`: reads built from `cappedPositionRead`,
  `cappedRowRead` and `cappedVecRead` agree at every budget with one port system whose
  positions are `cappedPos` and which covers every budget.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal

open Cslib Cslib.Complexity Cslib.Probability Cslib.RowCompression NormalizedMoments
open Matrix.FourthRootHierarchyParams Cslib.SignedDigitStream Cslib.StreamArithmetic
open Finset

noncomputable section

variable {α : Type} {enc : α ↪ List Bool} {P : ℕ} [Fact P.Prime]
  (F : PairedTimeLayerFamily enc) (a : α) (N : ℕ) (p : EstimatorParams)
  (ζBits ηBits c margin : ℕ)

open Classical in
/-- The digits of line `i` of vector task `v` at budget `b`, environment `σ` and cursor `x`, in
the unit `2 ^ (c + r)`, computed from the reads at clock `b`. A detector line is zero when its
score row is closed at `b`, and otherwise the rank of the scores of the sources of the score
frame, through saturated counts of their score buckets; the score of source `z` is the unit score
at `x` of the clamped score row from `z`, on the streams `encodedStreams` generated from the
reads. A reward line is the midpoint reward or, delayed into the common unit, the parent reward,
selected by the numbered line. -/
@[expose] def cappedLineDigit (r : ℕ) (read : DescriptorRead concreteParams.m) (v : VecTask P)
    (b : ℕ) (σ : Environment P 3) (x : ZMod P) (i : ℕ) : ℕ → Dig :=
  let w : VecCallData := ⟨.ofTask v, b, ofEnv σ⟩
  match v.kind with
  | .detector d =>
    let τ := v.score (HP := concreteParams) d
    let score (z : ZMod P) : ℕ → Dig :=
      (encodedStreams F a N p read ζBits ηBits c margin τ b σ z).rowOutputDigits
        (unitRowExpr (c + 4 + margin + 3) .score)
        (encodedPos F a N p ζBits ηBits c margin read τ b σ z) concreteParams.K
        (compatibleCapacity concreteParams.K 1 0) (some x)
    let sources : Finset (ZMod P) := {z | v.scoreFrame.X (copyBase P concreteParams) σ z}
    let count (t q : ℕ) := min concreteParams.J #{z ∈ sources | scoreWord (score z) t = q}
    if Open p.A b τ.rank v.scoreFrame.a v.scoreFrame.u then
      delayDigit (c + r) (scoreBucketRankDigit count concreteParams.J)
    else fun _ => zeroDig
  | .reward =>
    let q := VecKind.reward.lineAt concreteParams.m i
    if q.1 then
      w.midpointRewardDigit P concreteParams.k N r q.2 read.position read.row read.vector x.val
    else delayDigit (c + r) (w.parentRewardDigit P concreteParams.k q.2 read.vector x.val)

/-- The digits of a stored vector call at a natural-number cursor `z`, computed from the reads
below the call's clock. The guarded estimate request selects the base reward digits `base z`,
zero, or the clamped prefix of the lines `cappedLineDigit` in the unit `2 ^ (c + r)`. The
lines read the reads restricted to clocks below the call's clock. -/
@[expose] def cappedVecRead (r : ℕ) (base : ℕ → ℕ → Dig)
    (read : DescriptorRead concreteParams.m) (w : VecCallData) (z : ℕ) : ℕ → Dig :=
  let low := read.splice ⟨fun _ _ => none, fun _ _ _ => zeroDig, fun _ _ _ => zeroDig⟩ w.clock
  let v : VecTask P := ⟨w.task.role, w.task.u, w.task.ss.map (↑), w.task.stage, w.task.kind⟩
  w.vectorEstimateDigit P concreteParams.m concreteParams.k p.A p.walk (c + r) z (base z)
    fun i line => cappedLineDigit (P := P) F a N p ζBits ηBits c margin r low v line.clock
      (toEnv P line.environment) z i

/-- Restricting to clocks below `M` forgets every difference at clocks `M` and above. -/
private theorem splice_eq_of_eqBelow {read read' fresh : DescriptorRead concreteParams.m}
    {M : ℕ} (h : read.EqBelow read' M) : read.splice fresh M = read'.splice fresh M := by
  simp only [DescriptorRead.splice, DescriptorRead.mk.injEq]
  refine ⟨funext fun r => ?_, funext fun r => ?_, funext fun w => ?_⟩
  · split_ifs with hr
    exacts [h.position r hr, rfl]
  · split_ifs with hr
    exacts [h.row r hr, rfl]
  · split_ifs with hr
    exacts [h.vector w hr, rfl]

/-- Agreement below `M` survives restricting the reads to clocks below `M`. -/
private theorem agrees_splice {B : HierarchyBase concreteParams}
    {E : ℕ → Estimates P concreteParams} {Q : PortSystem B E N}
    {read fresh : DescriptorRead concreteParams.m} {M : ℕ}
    (h : read.Agrees Q c M 1) : (read.splice fresh M).Agrees Q c M 1 where
  position τ clock σ port z hdepth hclock := by
    have hlt : clock < M := by omega
    simp only [DescriptorRead.splice, hlt, ↓reduceIte]
    exact h.position τ clock σ port z hdepth hclock
  row τ clock σ port x hclock := by
    have hlt : clock < M := by omega
    simp only [DescriptorRead.splice, hlt, ↓reduceIte]
    exact h.row τ clock σ port x hclock
  vector τ clock σ x hclock := by
    have hlt : clock < M := by omega
    simp only [DescriptorRead.splice, hlt, ↓reduceIte]
    exact h.vector τ clock σ x hclock

variable {F a N p ζBits ηBits c margin} in
/-- **The vector digits at clock `M` read only calls below `M`.** -/
theorem cappedVecRead_congr {read read' : DescriptorRead concreteParams.m} (r : ℕ)
    (base : ℕ → ℕ → Dig) (w : VecCallData) (h : read.EqBelow read' w.clock) :
    cappedVecRead (P := P) F a N p ζBits ηBits c margin r base read w =
      cappedVecRead (P := P) F a N p ζBits ηBits c margin r base read' w := by
  unfold cappedVecRead
  rw [splice_eq_of_eqBelow h]

/-- Reads built with the vector digits `cappedVecRead` answer every vector call by
`cappedVecRead` of themselves. -/
theorem cappedReads_vector (precision K r : ℕ) (base : ℕ → ℕ → Dig)
    (rowStep :
      ℕ → DescriptorRead concreteParams.m → RowCallData concreteParams.m → ℕ → ℕ → Dig)
    (w : VecCallData) :
    let read := cappedReads (P := P) F a N p ζBits ηBits c margin precision K rowStep
      (fun _ => cappedVecRead (P := P) F a N p ζBits ηBits c margin r base)
    read.vector w = cappedVecRead (P := P) F a N p ζBits ηBits c margin r base read w :=
  DescriptorRead.ofSteps_vector (fun _ _ _ h w hw => by
    subst hw
    exact cappedVecRead_congr r base w h) w

open Classical in
/-- A line of a vector task over shaped estimates is bounded by `K` table entries: a midpoint
reward sums at most `K` nonzero entries of its correction row. -/
private theorem abs_line_le (E : Estimates P concreteParams) (hE : E.Shaped) (v : VecTask P)
    (q : Bool × Fin (concreteParams.m + 1)) (σ : Environment P 3) (x : ZMod P) :
    |v.line E.row E.vec (v.weights E.vec) q σ x| ≤
      concreteParams.K * tableCap concreteParams := by
  have hcap : (0 : ℝ) ≤ tableCap concreteParams := zero_le_one.trans one_le_tableCap
  have hK : (1 : ℝ) ≤ concreteParams.K := by
    exact_mod_cast HierarchyBase.K_pos (HP := concreteParams)
  have hone : (1 : ℝ) ≤ concreteParams.K * tableCap concreteParams :=
    one_le_mul_of_one_le_of_one_le hK one_le_tableCap
  rw [VecTask.line]
  split
  · rw [abs_of_nonneg kthLargest_nonneg]
    exact (kthLargest_le hcap fun z _ => ((hE.row _).mem σ z x).2).trans
      (le_mul_of_one_le_left hcap hK)
  · split_ifs with hs hq
    · let u := HierarchyBase.parent concreteParams x
      let τ := v.corr (HP := concreteParams) q.2
      let s : Finset (ZMod P) :=
        {z | (v.corrFrame q.2).Y (copyBase P concreteParams) (v.stage - 1) σ z}
      have hw := copyWeightFn_mem q.2 ((v.weights E.vec) q.2 σ u)
      have hmid := midScale_mem (P := P) (v.stage - 1)
      have hterm (z : ZMod P) : 0 ≤ E.row τ σ u z * E.vec v.next σ z :=
        mul_nonneg ((hE.row τ).mem σ u z).1 (hE.vec v.next σ z).1
      have hsum : ∑ z ∈ s, E.row τ σ u z * E.vec v.next σ z ≤
          concreteParams.K * tableCap concreteParams := by
        rw [← sum_filter_ne_zero]
        calc
          _ ≤ ∑ _z ∈ s.filter (fun z => E.row τ σ u z * E.vec v.next σ z ≠ 0),
              tableCap concreteParams := by
            refine sum_le_sum fun z _ => ?_
            exact (mul_le_of_le_one_right ((hE.row τ).mem σ u z).1 (hE.vec v.next σ z).2).trans
              ((hE.row τ).mem σ u z).2
          _ ≤ concreteParams.K * tableCap concreteParams := by
            rw [sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ hcap
            have hrow := (hE.row τ).row σ u
            have hsub : s.filter (fun z => E.row τ σ u z * E.vec v.next σ z ≠ 0) ⊆
                ({y ∈ ({y | τ.frame.Y (copyBase P concreteParams) τ.frame.a σ y} :
                  Finset (ZMod P)) | E.row τ σ u y ≠ 0}) := by
              intro z hz
              simp only [s, mem_filter, mem_univ, true_and] at hz ⊢
              exact ⟨hz.1, left_ne_zero_of_mul hz.2⟩
            exact_mod_cast (card_le_card hsub).trans hrow
      have hnn : 0 ≤ ∑ z ∈ s, E.row τ σ u z * E.vec v.next σ z := sum_nonneg fun z _ => hterm z
      rw [abs_of_nonneg (mul_nonneg hw.1 (mul_nonneg hmid.1 hnn))]
      exact (mul_le_of_le_one_left (mul_nonneg hmid.1 hnn) hw.2).trans
        ((mul_le_of_le_one_left hnn hmid.2).trans hsum)
    · have hw := copyWeightFn_mem q.2
        ((v.weights E.vec) q.2 σ (HierarchyBase.parent concreteParams x))
      have hv := hE.vec (v.same q.2) σ (HierarchyBase.parent concreteParams x)
      rw [abs_of_nonneg (mul_nonneg hw.1 hv.1)]
      exact ((mul_le_of_le_one_left hv.1 hw.2).trans hv.2).trans hone
    · simpa using hone.trans' zero_le_one

section Value

/-- Agreement below `M` gives agreement below every budget `b ≤ M`, at every positive slack. -/
private theorem agrees_lower {B : HierarchyBase concreteParams}
    {E : ℕ → Estimates P concreteParams} {Q : PortSystem B E N}
    {read : DescriptorRead concreteParams.m} {M b d : ℕ}
    (h : read.Agrees Q c M 1) (hb : b ≤ M) (hd : 0 < d) : read.Agrees Q c b d where
  position τ clock σ port z hdepth hclock := h.position τ clock σ port z hdepth (by omega)
  row τ clock σ port x hclock := h.row τ clock σ port x (by omega)
  vector τ clock σ x hclock := h.vector τ clock σ x (by omega)

variable [NeZero N] {e₀ : ZMod P → ℝ} {precision K : ℕ}

open Classical in
/-- **The line digits represent the line.** If the reads agree below `M` with a port system
covering below `M`, the digits of each line at a budget `b < M` represent the line of the
estimates at `b`, in the unit `2 ^ (c + r)`. A detector's scores are evaluated on the clamped
score rows generated from the reads, which `hθ` fits into the clamp unit; a midpoint reward sums
at most `N ≤ 2 ^ r` ports. -/
theorem cappedLineDigit_value
    (Q : PortSystem (F.hierarchyBase concreteParams a)
      (estimates p (F.hierarchyBase concreteParams a) e₀) N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    {M b r : ℕ} (hb : b < M) (hcover : ∀ k < M, Q.CoversRowsAt k)
    (hc : 3 ≤ c) (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hbb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hθ : concreteParams.θ + 64 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (estimates p (F.hierarchyBase concreteParams a) e₀ m).Shaped)
    (hN : N ≤ 2 ^ r) (read : DescriptorRead concreteParams.m) (hread : read.Agrees Q c M 1)
    (v : VecTask P) (σ : Environment P 3) (x : ZMod P) (i : ℕ) :
    let E := estimates p (F.hierarchyBase concreteParams a) e₀ b
    (2 : ℝ) ^ (c + r) * streamVal (fun t =>
      (cappedLineDigit (P := P) F a N p ζBits ηBits c margin r read v b σ x i t).val) =
      v.line E.row E.vec (v.weights E.vec) (v.kind.lineAt concreteParams.m i) σ x := by
  intro E
  have hdelay (s : ℕ → Dig) :
      (2 : ℝ) ^ (c + r) * streamVal (fun t => (delayDigit (c + r) s t).val) =
        streamVal (fun t => (s t).val) := by
    rw [streamVal_delayDigit, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hb1 : b + 1 ≤ M := hb
  have hcap : tableCap concreteParams ≤ (2 : ℝ) ^ c := tableCap_le_lineCap.trans hline
  unfold cappedLineDigit
  cases hk : v.kind with
  | detector d =>
    dsimp only
    let τ := v.score (HP := concreteParams) d
    by_cases hopen : Open p.A b τ.rank v.scoreFrame.a v.scoreFrame.u
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hopen), hdelay]
      have hζ0 : 0 < p.ζ := by rw [hζ]; positivity
      have hζ1 : p.ζ ≤ 1 := by
        rw [hζ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have hreads (j : ℕ) (_ : j < groups b) :=
        agrees_lower N c hread hb.le (dyadicSlack_pos (groups b) j)
      have hscore (z : ZMod P) : (streamVal fun t =>
          ((encodedStreams F a N p read ζBits ηBits c margin τ b σ z).rowOutputDigits
            (unitRowExpr (c + 4 + margin + 3) .score)
            (encodedPos F a N p ζBits ηBits c margin read τ b σ z) concreteParams.K
            (compatibleCapacity concreteParams.K 1 0) (some x) t).val) =
          rowEst p (F.hierarchyBase concreteParams a)
            (estimates p (F.hierarchyBase concreteParams a) e₀) b τ σ z x := by
        obtain ⟨hlist, dz, hnorm, hw, hzNorm, hz⟩ := encodedStreams_inputs F a N p ζBits ηBits c
          margin Q hP hbase (fun hk => hcover _ (hk.trans hb)) hc hline hbb hζ hη hE read hreads
          τ σ z
        rw [rowEst_score_eq_clamped p _ _ b (c + 4 + margin) d v σ z x hopen hθ hζ0.le hζ1 hE]
        exact (encodedStreams F a N p read ζBits ηBits c margin τ b σ z).unitRowDigits_value
          (c + 4 + margin) .score hlist (NormalizedRow.rank_pos concreteParams) dz hnorm hw
          hzNorm hz x
      have h := detectorBucketRankDigit_value _ p _ b d v σ x hk _ _
        (VecKind.reward.lineAt concreteParams.m i) (fun _ _ _ _ => rfl) fun z _ => hscore z
      rw [← estimates_row_eq] at h
      simpa only [VecTask.line, hk] using h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hopen)]
      have h := detectorLine_eq_zero_of_closed (F.hierarchyBase concreteParams a) p
        (estimates p (F.hierarchyBase concreteParams a) e₀) b d v σ x
        (v.kind.lineAt concreteParams.m i) hk hopen
      rw [← estimates_row_eq, hk] at h
      simp [E, h, streamVal, zeroDig]
  | reward =>
    dsimp only
    set q := VecKind.reward.lineAt concreteParams.m i
    have hpos (port : Fin N) :=
      hread.position (v.corr (HP := concreteParams) q.2) b σ port
        (HierarchyBase.parent concreteParams x) le_top hb1
    have hrow (port : Fin N) :=
      hread.row (v.corr (HP := concreteParams) q.2) b σ port
        (HierarchyBase.parent concreteParams x) hb1
    split_ifs with hq
    · have hq' : q = (true, q.2) := Prod.ext (by simpa using hq) rfl
      by_cases hs : HierarchyBase.symbol concreteParams x = q.2
      · rw [hq']
        refine VecCallData.midpointRewardDigit_value Q v b c r σ x q.2 hk hs (hcover b hb)
          (hE b) hN hcap read.position read.row read.vector (fun port => ?_) (fun port => ?_)
          fun w z => hread.vector w b σ z hb1
        · rw [VecCallData.correctionCall_ofTask]
          exact hpos port
        · rw [VecCallData.correctionCall_ofTask]
          exact hrow port
      · simp [VecTask.line, hk, hs, VecCallData.midpointRewardDigit, CopyParentRead.digit,
          copyEnter_of_symbol_ne q.2 x hs, streamVal, zeroDig]
    · have hq' : q = (false, q.2) := Prod.ext (by simpa using hq) rfl
      rw [hdelay, hq']
      exact VecCallData.parentRewardDigit_value E v b σ x q.2 read.vector hk (hE b)
        fun _ w => hread.vector w b σ _ hb1

open Classical in
/-- **The vector digits represent the vector.** If the reads agree below `M` with a port system
covering below `M`, and the base digits represent the initial reward `e₀`, the digits of every
vector call at `M` represent the vector of the estimates at `M`. The lines use the unit
`2 ^ (c + r)`, which bounds every line since `K ≤ N ≤ 2 ^ r` and `tableCap ≤ lineCap ≤ 2 ^ c`;
the detector scores are evaluated on clamped rows as in `cappedLineDigit_value`. -/
theorem cappedVecRead_value
    (Q : PortSystem (F.hierarchyBase concreteParams a)
      (estimates p (F.hierarchyBase concreteParams a) e₀) N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hQbase : ∀ x q, Q.base x q = F.basePort a P x q.val) {M r : ℕ}
    (hcover : ∀ k < M, Q.CoversRowsAt k) (hc : 3 ≤ c) (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hθ : concreteParams.θ + 64 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (estimates p (F.hierarchyBase concreteParams a) e₀ m).Shaped)
    (hcapN : compatibleCapacity concreteParams.K 1 0 ≤ N) (hN : N ≤ 2 ^ r)
    (base : ℕ → ℕ → Dig) (hbase : ∀ x : ZMod P, (streamVal fun t => (base x.val t).val) = e₀ x)
    (read : DescriptorRead concreteParams.m) (hread : read.Agrees Q c M 1) (v : VecTask P)
    (σ : Environment P 3) (x : ZMod P) :
    (streamVal fun t => (cappedVecRead (P := P) F a N p ζBits ηBits c margin r base read
      ⟨.ofTask v, M, ofEnv σ⟩ x.val t).val) =
      (estimates p (F.hierarchyBase concreteParams a) e₀ M).vec v σ x := by
  let B := F.hierarchyBase concreteParams a
  have hcap : tableCap concreteParams ≤ (2 : ℝ) ^ c := tableCap_le_lineCap.trans hline
  let low := read.splice ⟨fun _ _ => none, fun _ _ _ => zeroDig, fun _ _ _ => zeroDig⟩ M
  have hlow : low.Agrees Q c M 1 := agrees_splice N c hread
  let E' : ℕ → Estimates P concreteParams :=
    fun m => if m < M then estimates p B e₀ m else ⟨0, 0⟩
  have hE' (m : ℕ) : (E' m).Shaped := by
    unfold E'
    split_ifs
    · exact hE m
    · exact ⟨fun τ => shape_zero τ, fun _ _ _ => ⟨le_rfl, zero_le_one⟩⟩
  have hv : (⟨(VecTaskData.ofTask v).role, (VecTaskData.ofTask v).u,
      (VecTaskData.ofTask v).ss.map (↑), (VecTaskData.ofTask v).stage,
      (VecTaskData.ofTask v).kind⟩ : VecTask P) = v := by
    cases v
    simp [VecTaskData.ofTask, Function.comp_def]
  have hKr : (concreteParams.K : ℝ) * tableCap concreteParams ≤ (2 : ℝ) ^ (c + r) := by
    have hK : (concreteParams.K : ℝ) ≤ 2 ^ r := by
      exact_mod_cast ((compatibleCapacity_bounds _ 1 0).1.trans hcapN).trans hN
    rw [pow_add, mul_comm ((2 : ℝ) ^ c)]
    exact mul_le_mul hK hcap (zero_le_one.trans one_le_tableCap) (by positivity)
  have hvec : (estimates p B e₀ M).vec v σ x = vecEst p e₀ E' M v σ x := by
    rw [estimates_eq]
    rfl
  rw [hvec]
  unfold cappedVecRead
  simp only [hv, ZMod.natCast_zmod_val]
  refine vectorEstimateDigit_value p E' e₀ v M (c + r) σ x (base x.val) _ (fun _ => hbase x)
    (fun _ i b hbM env => ?_) fun _ i b env => (abs_line_le _ (hE' b) v _ env x).trans hKr
  have h := cappedLineDigit_value F a N p ζBits ηBits c margin Q hP hQbase hbM hcover hc hline
    hb hθ hζ hη hE hN low hlow v env x i.val
  rw [VecKind.lineAt_val] at h
  simpa only [E', hbM, ↓reduceIte, toEnv_ofEnv] using h

open Classical in
/-- **One port system agreeing with the reads built from the reads.** Reads built budget by
budget with the positions `cappedPositionRead`, the row digits `cappedRowRead` and the vector
digits `cappedVecRead` agree at every budget with the port system whose positions are
`cappedPos`, which covers every budget. The vector lines use the unit `2 ^ (c + r)` with
`N ≤ 2 ^ r`, and the base digits represent the initial reward `e₀`. -/
theorem PortSystem.exists_cappedPos_readAgrees
    (Q₀ : PortSystem (F.hierarchyBase concreteParams a)
      (estimates p (F.hierarchyBase concreteParams a) e₀) N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q₀.base x q = F.basePort a P x q.val)
    (hcapN : compatibleCapacity concreteParams.K 1 0 ≤ N) {r : ℕ} (hN : N ≤ 2 ^ r)
    (hc : 3 ≤ c) (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hθ : concreteParams.θ + 64 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (estimates p (F.hierarchyBase concreteParams a) e₀ m).Shaped)
    (hprec : 6 * (2 : ℝ) ^ (c + 4 + margin + 3) ≤ concreteParams.θ / 10000 * 2 ^ precision)
    (hK : colCap concreteParams ≤ K + 1)
    (hs : max (entryCap concreteParams) 16 ≤ (2 : ℝ) ^ (c + 4 + margin + 3))
    (hrounds : concreteParams.k + 2 ≤ 2 ^ (c + 4 + margin + 3))
    (hcE : 2 * max (entryCap concreteParams) 16 ≤ (2 : ℝ) ^ c)
    (hcQ : 2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ c)
    (htable : ∀ M τ σ x y,
      taskTable p (F.hierarchyBase concreteParams a)
        (estimates p (F.hierarchyBase concreteParams a) e₀) M τ (taskFn p τ) σ x y =
      taskClamped p (F.hierarchyBase concreteParams a)
        (estimates p (F.hierarchyBase concreteParams a) e₀) M (c + 4 + margin) τ (taskFn p τ)
        σ x y)
    (base : ℕ → ℕ → Dig)
    (hbase₀ : ∀ x : ZMod P, (streamVal fun t => (base x.val t).val) = e₀ x) :
    let read := cappedReads (P := P) F a N p ζBits ηBits c margin precision K
      (fun _ => cappedRowRead (P := P) F a N p ζBits ηBits c margin precision K)
      (fun _ => cappedVecRead (P := P) F a N p ζBits ηBits c margin r base)
    ∃ Q : PortSystem (F.hierarchyBase concreteParams a)
      (estimates p (F.hierarchyBase concreteParams a) e₀) N,
      Q.base = Q₀.base ∧
      (∀ M τ, Q.pos τ M = cappedPos F a N p ζBits ηBits c margin precision K read τ M) ∧
      ∀ M, Q.CoversRowsAt M ∧ read.Agrees Q c M 1 := by
  intro read
  refine PortSystem.exists_cappedPos_readAgrees_of_vectors F a N p ζBits ηBits c margin Q₀ hP
    hbase hcapN hc hline hb hθ hζ hη hE hprec hK hs hrounds hcE hcQ htable _ read rfl
    fun M Q hQb hcov _ hagree v σ x => ?_
  rw [cappedReads_vector]
  exact cappedVecRead_value F a N p ζBits ηBits c margin Q hP (fun x q => hQb ▸ hbase x q) hcov
    hc hline hb hθ hζ hη hE hcapN hN base hbase₀ read hagree v σ x

end Value

end

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal
