/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedReads
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowEstimateDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.TaskOutputDigits

/-!
# Row digits computed from the reads

The machine answers a row call at budget `M` from its own reads below `M`. It finds the port's
position by `cappedPos`, checks the estimate request at that position and, for an accepted
request, evaluates the row output on the generated input streams of the clamped row. A narrow
task multiplies it by the incoming gate, from saturated counts of rounded auxiliary scores of
the clamped rows of all sources, and by the terminal multiplier, from the detector reads at the
previous budget.

These digits are defined here from the reads alone. When the reads agree below `M` with a port
system covering below `M` whose positions at `M` are `cappedPos`, they represent the port value
at `M`. The row reads of `cappedReads` can therefore be built with these digits, and only the
vector reads remain to be supplied.

## Main definitions

* `cappedRowDigits`: the digits of a port at budget `M`, from the reads.
* `cappedRowRead`: the same digits on stored calls and natural-number cursors.

## Main results

* `cappedRowDigits_congr`: the digits at budget `M` read only calls below `M`.
* `cappedReads_row`: reads built with `cappedRowRead` answer every row call by it.
* `encodedStreams_inputs`: under agreement below `M`, the streams and positions computed from
  the reads are valid inputs of the row output digits at `M`.
* `cappedRowDigits_value`: under agreement below `M`, the digits represent the port value.
* `PortSystem.exists_cappedPos_readAgrees_of_vectors`: a step towards the evaluator's port
  system. If the vector reads at each clock are correct once the positions and lower answers
  are, one port system with the positions `cappedPos` covers every budget and agrees at every
  budget with the reads built from `cappedRowRead`.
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
/-- The digits of port `port` of a row at budget `M` and cursor `x`, computed from the reads.
A port without a position `cappedPos` reads zero. Otherwise the estimate request at the position
`y` selects the row output on the generated streams of the clamped row (`encodedStreams`) in the
port unit `2 ^ c`, or for a narrow task its product with the incoming gate and the terminal
multiplier. The gate counts the sources whose rounded auxiliary score, computed from the same
streams, falls into each bucket, saturated at `colCap`. The multiplier reads the terminal
detectors of the call at cursor `y`. -/
@[expose] def cappedRowDigits (precision K : ℕ) (read : DescriptorRead concreteParams.m)
    (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port : Fin N) (x : ZMod P) :
    ℕ → Dig :=
  (cappedPos F a N p ζBits ηBits c margin precision K read τ M σ x port).elim
    (fun _ => zeroDig) fun y =>
    let s := c + 4 + margin + 3
    let cap := compatibleCapacity concreteParams.K 1 0
    let output (x : ZMod P) (expr : NumExpr RowOutputInput) :=
      (encodedStreams F a N p read ζBits ηBits c margin τ M σ x).rowOutputDigits expr
        (encodedPos F a N p ζBits ηBits c margin read τ M σ x) concreteParams.K cap (some y)
    let sources : Finset (ZMod P) := {x | τ.frame.X (copyBase P concreteParams) σ x}
    let count (t q : ℕ) := min (colCap concreteParams)
      #{x ∈ sources | scoreWord (output x (unitRowExpr s .auxiliary)) t = q}
    let operand : NarrowOutputInput → ℕ → Dig
      | .row => output x ((RowTaskData.ofTask τ).outputExpr s c ζBits concreteParams.k)
      | .gate => columnGateFromRankDigits (scoreBucketRankDigit count (colCap concreteParams))
      | .multiplier => (⟨.ofTask τ, M, ofEnv σ, port.val⟩ : RowCallData concreteParams.m)
          |>.columnMultiplierDigits concreteParams.k fun v => read.vector v y.val
    fun t => rowEstimateDigit
      ((RowTaskData.ofTask τ).estimateRequest P concreteParams.k p.A M (ofEnv σ) y.val t) operand

variable {F a N p ζBits ηBits c margin} in
open Classical in
/-- **The row digits at budget `M` read only calls below `M`.** The positions and streams read
only lower calls, and the multiplier reads the previous budget, which exists whenever the
estimate request is accepted. -/
theorem cappedRowDigits_congr {read read' : DescriptorRead concreteParams.m} {M : ℕ}
    (h : read.EqBelow read' M) (precision K : ℕ) (τ : RowTask P concreteParams)
    (σ : Environment P 3) (port : Fin N) (x : ZMod P) :
    cappedRowDigits F a N p ζBits ηBits c margin precision K read τ M σ port x =
      cappedRowDigits F a N p ζBits ηBits c margin precision K read' τ M σ port x := by
  have streams (x : ZMod P) :=
    encodedStreams_congr F a N p ζBits ηBits c margin τ σ x h
  have pos (x : ZMod P) := encodedPos_congr (F := F) (a := a) (N := N) (p := p)
    (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) h τ σ x
  unfold cappedRowDigits
  rw [cappedPos_congr h]
  cases cappedPos F a N p ζBits ηBits c margin precision K read' τ M σ x port with
  | none => rfl
  | some y =>
    funext t
    simp only [Option.elim_some, RowTaskData.estimateRequest_ofTask]
    split
    · next hopen =>
      have hM : 0 < M := (Nat.zero_le _).trans_lt hopen.1
      congr 1
      funext i
      cases i
      · simp only [streams, pos]
      · simp only [streams, pos]
      · refine RowCallData.columnMultiplierDigits_congr _ _ fun l => ?_
        change read.vector _ y.val = read'.vector _ y.val
        rw [RowCallData.terminalDetectorCall_ofTask,
          h.vector ⟨_, M - 1, _⟩ (Nat.sub_lt hM Nat.one_pos)]
    · rw [rowEstimateDigit_none, rowEstimateDigit_none]

/-- The digits `cappedRowDigits` on a stored call, at the call's own clock and a natural-number
cursor. A call that stores an invalid frame or a port of at least `N` reads zero. -/
@[expose] def cappedRowRead (precision K : ℕ) (read : DescriptorRead concreteParams.m)
    (r : RowCallData concreteParams.m) (z : ℕ) : ℕ → Dig :=
  if h : r.task.frame.source ≠ r.task.frame.terminal ∧ r.task.frame.a ≤ r.task.frame.t ∧
      r.port < N then
    cappedRowDigits (P := P) F a N p ζBits ηBits c margin precision K read
      (r.task.toTask h.1 h.2.1) r.clock (toEnv P r.environment) ⟨r.port, h.2.2⟩ z
  else fun _ => zeroDig

/-- On the stored call of a semantic task, environment, port and cursor, the read digits are
`cappedRowDigits`. -/
theorem cappedRowRead_ofTask (precision K : ℕ) (read : DescriptorRead concreteParams.m)
    (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port : Fin N) (x : ZMod P) :
    cappedRowRead (P := P) F a N p ζBits ηBits c margin precision K read
        ⟨.ofTask τ, M, ofEnv σ, port.val⟩ x.val =
      cappedRowDigits F a N p ζBits ηBits c margin precision K read τ M σ port x := by
  rw [cappedRowRead,
    dite_eq_left_of_eq_true (eq_true ⟨τ.frame.ne, τ.frame.usage_le, port.isLt⟩)]
  simp only [RowTaskData.toTask_ofTask, toEnv_ofEnv, ZMod.natCast_zmod_val]

variable {F a N p ζBits ηBits c margin} in
/-- The read digits of a call read only calls below its clock. -/
theorem cappedRowRead_congr {read read' : DescriptorRead concreteParams.m} (precision K : ℕ)
    (r : RowCallData concreteParams.m) (h : read.EqBelow read' r.clock) :
    cappedRowRead (P := P) F a N p ζBits ηBits c margin precision K read r =
      cappedRowRead (P := P) F a N p ζBits ηBits c margin precision K read' r := by
  funext z
  simp only [cappedRowRead, cappedRowDigits_congr h]

/-- Reads built with the row digits `cappedRowRead` answer every row call by `cappedRowRead` of
themselves. -/
theorem cappedReads_row (precision K : ℕ)
    (vecStep : ℕ → DescriptorRead concreteParams.m → VecCallData → ℕ → ℕ → Dig)
    (r : RowCallData concreteParams.m) :
    let read := cappedReads (P := P) F a N p ζBits ηBits c margin precision K
      (fun _ => cappedRowRead (P := P) F a N p ζBits ηBits c margin precision K) vecStep
    read.row r = cappedRowRead (P := P) F a N p ζBits ηBits c margin precision K read r :=
  DescriptorRead.ofSteps_row (fun _ _ _ h r hr => by
    subst hr
    exact cappedRowRead_congr precision K r h) r

section Value

variable [NeZero N] {e₀ : ZMod P → ℝ} {precision K : ℕ}

open Classical in
/-- **The streams computed from the reads are valid row inputs.** If the reads agree below `M`
with a port system covering below `M`, the streams `encodedStreams` of a row at `M` represent
its final clamped row and default in the unit `2 ^ (c + 7 + margin)`, are normalised, and the
positions `encodedPos` list that row. These are the premises of the row output digits. -/
theorem encodedStreams_inputs {E : ℕ → Estimates P concreteParams}
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    {M : ℕ} (hcover : ∀ {k}, k < M → Q.CoversRowsAt k)
    (hc : 3 ≤ c) (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (E m).Shaped) (read : DescriptorRead concreteParams.m)
    (hreads : ∀ j < groups M, read.Agrees Q c M (dyadicSlack (groups M) j))
    (τ : RowTask P concreteParams) (σ : Environment P 3) (z : ZMod P) :
    let s := encodedStreams F a N p read ζBits ηBits c margin τ M σ z
    let state := taskClampedState p (F.hierarchyBase concreteParams a) E M (c + 4 + margin) τ σ z
    let U : ℝ := 2 ^ (c + 4 + margin + 3)
    PosList {w | τ.frame.Y (copyBase P concreteParams) τ.frame.a σ w} state.defaultValue
        state.row (compatibleCapacity concreteParams.K 1 0)
        (encodedPos F a N p ζBits ηBits c margin read τ M σ z) ∧ 0 ≤ state.defaultValue ∧
      (∀ w ν, |streamVal (fun t => (s.entry w ν t).val)| ≤ 1) ∧
      (∀ w ν, U * streamVal (fun t => (s.entry w ν t).val) = state.row w ν) ∧
      |streamVal (fun t => (s.oldDefault t).val)| ≤ 1 ∧
      U * streamVal (fun t => (s.oldDefault t).val) = state.defaultValue := by
  intro s state U
  have agree (j : ℕ) (hj : j < groups M) := (hreads j hj).position
  have hstreams := digitStreamInputs_eq_encodedStreams Q hP hbase p read ζBits ηBits c margin
    τ σ z hcover agree
  have hkeep := digitStreamKeep_eq_encodedKeep Q hP hbase p read ζBits ηBits c margin
    ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, 0⟩)⟩ z.val
    (fun _ hr => by cases hr; exact fun _ hk => hcover hk) (fun _ hr => by cases hr; exact agree)
  obtain ⟨hrow, hdefault⟩ := digitStreamInputs_value Q hP hbase p τ σ z hcover hc hline hb hζ
    hη hE read hreads
  obtain ⟨hlist, dz, hnorm, hzNorm⟩ := digitStreamInputs_posList Q hP hbase p τ P p.roof 0 σ z
    hcover hc hline hb hζ hη hE read hreads
  rw [hkeep, descriptorCandidateRow_pos_eq_encoded Q hP hbase p τ hcover σ z read.position _
    agree] at hlist
  rw [hstreams] at hrow hdefault hnorm hzNorm
  exact ⟨hlist, dz, hnorm, hrow, hzNorm, hdefault⟩

open Classical in
/-- **The row digits represent the port value.** If the reads agree below `M` with a port
system covering below `M` whose positions at `M` are `cappedPos`, the digits of every port at
`M` represent its value in the port unit `2 ^ c`. The row output is evaluated on the clamped
rows, which are the tables at `M` by `htable`, in the stream unit `2 ^ (c + 7 + margin)`;
`hs`, `hrounds`, `hcE` and `hcQ` fit the row functions into these units. -/
theorem cappedRowDigits_value
    (Q : PortSystem (F.hierarchyBase concreteParams a)
      (estimates p (F.hierarchyBase concreteParams a) e₀) N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    {M : ℕ} (hcover : ∀ {k}, k < M → Q.CoversRowsAt k)
    (hc : 3 ≤ c) (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hθ : concreteParams.θ + 64 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (estimates p (F.hierarchyBase concreteParams a) e₀ m).Shaped)
    (hs : max (entryCap concreteParams) 16 ≤ (2 : ℝ) ^ (c + 4 + margin + 3))
    (hrounds : concreteParams.k + 2 ≤ 2 ^ (c + 4 + margin + 3))
    (hcE : 2 * max (entryCap concreteParams) 16 ≤ (2 : ℝ) ^ c)
    (hcQ : 2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ c)
    (htable : ∀ τ σ x y,
      taskTable p (F.hierarchyBase concreteParams a)
        (estimates p (F.hierarchyBase concreteParams a) e₀) M τ (taskFn p τ) σ x y =
      taskClamped p (F.hierarchyBase concreteParams a)
        (estimates p (F.hierarchyBase concreteParams a) e₀) M (c + 4 + margin) τ (taskFn p τ)
        σ x y)
    (read : DescriptorRead concreteParams.m) (hread : read.Agrees Q c M 1)
    (hpos : ∀ τ, Q.pos τ M = cappedPos F a N p ζBits ηBits c margin precision K read τ M)
    (τ : RowTask P concreteParams) (σ : Environment P 3) (port : Fin N) (x : ZMod P) :
    (2 : ℝ) ^ c * streamVal (fun t =>
      (cappedRowDigits F a N p ζBits ηBits c margin precision K read τ M σ port x t).val) =
      Q.val τ M σ x port := by
  have hζ0 : 0 < p.ζ := by rw [hζ]; positivity
  have hζ1 : p.ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hreads (j : ℕ) (_ : j < groups M) := hread.mono (dyadicSlack_pos (groups M) j)
  have inputs (z : ZMod P) := encodedStreams_inputs F a N p ζBits ηBits c margin Q hP hbase
    hcover hc hline hb hζ hη hE read hreads τ σ z
  rw [PortSystem.val, hpos]
  unfold cappedRowDigits
  cases cappedPos F a N p ζBits ηBits c margin precision K read τ M σ x port with
  | none => simp [streamVal, zeroDig]
  | some y =>
    dsimp only [Option.elim]
    rw [estimates_row_eq]
    obtain ⟨hlist, dz, hnorm, hw, hzNorm, hz⟩ := inputs x
    have output := (encodedStreams F a N p read ζBits ηBits c margin τ M σ x).taskOutputDigits_value
      τ p (c + 4 + margin) c ζBits hlist (NormalizedRow.rank_pos concreteParams) dz hnorm hw
      hzNorm hz hζ hs hrounds hcE hcQ y
    refine rowEstimateDigit_value p τ M c σ x y _ (fun _ => output.2.trans (htable τ σ x y).symm)
      (fun _ _ => output.1) (fun _ _ => ?_) (fun enabled _ => ?_)
    · refine taskGateDigits_value p M (c + 4 + margin) τ σ y hθ hζ0.le hζ1 hE _
        (fun z => (encodedStreams F a N p read ζBits ηBits c margin τ M σ z).rowOutputDigits
          (unitRowExpr (c + 4 + margin + 3) .auxiliary)
          (encodedPos F a N p ζBits ηBits c margin read τ M σ z) concreteParams.K
          (compatibleCapacity concreteParams.K 1 0) (some y))
        (fun _ _ _ _ => rfl) fun z => ?_
      obtain ⟨hlist, dz, hnorm, hw, hzNorm, hz⟩ := inputs z
      exact (encodedStreams F a N p read ζBits ηBits c margin τ M σ z).unitRowDigits_value
        (c + 4 + margin) .auxiliary hlist (NormalizedRow.rank_pos concreteParams) dz hnorm hw
        hzNorm hz y
    · have hM : 0 < M := (Nat.zero_le _).trans_lt enabled.1
      refine RowCallData.columnMultiplierDigits_value τ M port.val σ y
        (fun v => read.vector v y.val) (hE (M - 1)) fun _ _ i _ => ?_
      rw [RowCallData.terminalDetectorCall_ofTask]
      exact hread.vector _ (M - 1) σ y (by omega)

open Classical in
/-- **One port system agreeing with reads whose rows are computed from the reads**, a step
towards the evaluator's port system: it assumes that the reads answer each clock's vectors
correctly once their positions and lower answers are right. Reads built with the positions
`cappedPositionRead` and the row digits `cappedRowRead` agree at every budget with the port
system whose positions are `cappedPos`, which covers every budget, provided that at each clock
`M` the vector reads agree with every port system that covers below `M`, has the positions
`cappedPos` through `M`, and agrees with the reads below `M`. -/
theorem PortSystem.exists_cappedPos_readAgrees_of_vectors
    (Q₀ : PortSystem (F.hierarchyBase concreteParams a)
      (estimates p (F.hierarchyBase concreteParams a) e₀) N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q₀.base x q = F.basePort a P x q.val)
    (hcapN : compatibleCapacity concreteParams.K 1 0 ≤ N)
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
    (vecStep : ℕ → DescriptorRead concreteParams.m → VecCallData → ℕ → ℕ → Dig)
    (read : DescriptorRead concreteParams.m)
    (hread : read = cappedReads (P := P) F a N p ζBits ηBits c margin precision K
      (fun _ => cappedRowRead (P := P) F a N p ζBits ηBits c margin precision K) vecStep)
    (hvecs : ∀ M (Q : PortSystem (F.hierarchyBase concreteParams a)
        (estimates p (F.hierarchyBase concreteParams a) e₀) N), Q.base = Q₀.base →
      (∀ k < M, Q.CoversRowsAt k) →
      (∀ k ≤ M, ∀ τ,
        Q.pos τ k = cappedPos F a N p ζBits ηBits c margin precision K read τ k) →
      read.Agrees Q c M 1 →
      ∀ v σ (x : ZMod P),
        (streamVal fun t => (read.vector ⟨.ofTask v, M, ofEnv σ⟩ x.val t).val) =
          (estimates p (F.hierarchyBase concreteParams a) e₀ M).vec v σ x) :
    ∃ Q : PortSystem (F.hierarchyBase concreteParams a)
      (estimates p (F.hierarchyBase concreteParams a) e₀) N,
      Q.base = Q₀.base ∧
      (∀ M τ, Q.pos τ M = cappedPos F a N p ζBits ηBits c margin precision K read τ M) ∧
      ∀ M, Q.CoversRowsAt M ∧ read.Agrees Q c M 1 := by
  subst hread
  refine PortSystem.exists_cappedPos_readAgrees_of_rows F a N p ζBits ηBits c margin Q₀ hP hbase
    hcapN hc hline hb hθ hζ hη hE hprec hK htable _
    (cappedReads_position F a N p ζBits ηBits c margin precision K _ vecStep)
    fun M Q hQb hcov hpos hagree => ⟨fun τ σ port x => ?_, hvecs M Q hQb hcov hpos hagree⟩
  rw [cappedReads_row, cappedRowRead_ofTask]
  exact cappedRowDigits_value F a N p ζBits ηBits c margin Q hP (fun x q => hQb ▸ hbase x q)
    (fun hk => hcov _ hk) hc hline hb hθ hζ hη hE hs hrounds hcE hcQ (htable M) _ hagree
    (fun τ => hpos M le_rfl τ) τ σ port x

end Value

end

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal
