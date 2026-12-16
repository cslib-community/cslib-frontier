/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedReads
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowEstimateDigits

/-!
# Row digits computed from the reads

A row port at budget `M` is answered from the reads below `M`. Its position is `cappedPos`. The
estimate request at that position is checked, and an accepted request evaluates the row output
on the streams of the clamped row computed from the reads. A narrow task multiplies it by the
incoming gate and by the terminal multiplier. The gate comes from saturated counts of rounded
auxiliary scores of the clamped rows of all sources. The multiplier comes from the detector
reads at the previous budget.

These digits are defined here from the reads alone. Suppose the reads agree below `M` with a
port system that covers below `M` and has the positions `cappedPos` at `M`. Then the digits
represent the port value at `M`. The row reads of `cappedReads` can therefore be built with
these digits, and only the vector reads remain to be supplied.

## Main definitions

* `cappedRowDigits`: the digits of a port at budget `M`, from the reads.
* `cappedRowRead`: the same digits on stored calls and natural-number cursors.

## Main results

* `cappedRowDigits_congr`: the digits at budget `M` read only the calls below `M`.
* `cappedReads_row`: reads built with `cappedRowRead` answer every row call by it.
* `cappedRowDigits_value`: under agreement below `M`, the digits represent the port value.
* `PortSystem.exists_cappedPos_readAgrees_of_vectors`: if the vector reads at each clock are
  correct once the positions and lower answers are, one port system with the positions
  `cappedPos` covers every budget. It agrees at every budget with the reads built from
  `cappedRowRead`.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.RowCompression Cslib.SignedDigitStream
open NormalizedMoments Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

variable {P : ℕ} [Fact P.Prime]

open Classical in
/-- The digits of port `port` of a row at budget `M` and cursor `x`, computed from the reads.
A port without a position `cappedPos` reads zero. Otherwise the estimate request at the position
`y` selects one of two outputs, in the port unit `2 ^ c`. The first is the row output on the
streams `encodedStreams` of the clamped row. For a narrow task, it is that output times the
incoming gate and the terminal multiplier. The gate counts the sources whose rounded auxiliary
score, computed from the same streams, falls into each bucket, saturated at the incoming cap.
The multiplier reads the terminal detectors of the call at cursor `y`. -/
@[expose] noncomputable def cappedRowDigits (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port : Fin N) (x : ZMod P) :
    ℕ → Dig :=
  (cappedPos read p N ζBits ηBits c margin precision K τ M σ x port).elim
    (fun _ => zeroDig) fun y =>
    let s := c + 4 + margin + 3
    let output (x : ZMod P) (expr : NumExpr RowOutputInput) :=
      (encodedStreams read p N ζBits ηBits c margin τ M σ x).rowOutputDigits expr
        (encodedPos read p N ζBits ηBits c margin τ M σ x) concreteParams.K
        (compatibleCapacity concreteParams.K 1 0) (some y)
    let sources : Finset (ZMod P) := {x | τ.frame.X (copyBase P concreteParams) σ x}
    let count (t q : ℕ) := min concreteParams.incomingCap
      #{x ∈ sources | scoreWord (output x (unitRowExpr s .auxiliary)) t = q}
    let operand : NarrowOutputInput → ℕ → Dig
      | .row => output x ((RowTaskData.ofTask τ).outputExpr s c ζBits concreteParams.k)
      | .gate => columnGateFromRankDigits (scoreBucketRankDigit count concreteParams.incomingCap)
      | .multiplier => (⟨.ofTask τ, M, ofEnv σ, port.val⟩ : RowCallData concreteParams.m)
          |>.columnMultiplierDigits concreteParams.k fun v => read.vector v y.val
    fun t => rowEstimateDigit
      ((RowTaskData.ofTask τ).estimateRequest P concreteParams.k p.A M (ofEnv σ) y.val t) operand

/-- **The row digits at budget `M` read only the calls below `M`.** The positions and streams
read only lower calls. The multiplier reads the previous budget, which exists whenever the
estimate request is accepted. -/
theorem cappedRowDigits_congr {read read' : DescriptorRead concreteParams.m} {M : ℕ}
    (h : read.EqBelow read' M) (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (τ : RowTask P concreteParams) (σ : Environment P 3) (port : Fin N) (x : ZMod P) :
    cappedRowDigits read p N ζBits ηBits c margin precision K τ M σ port x =
      cappedRowDigits read' p N ζBits ηBits c margin precision K τ M σ port x := by
  have streams : encodedStreams read p N ζBits ηBits c margin τ M σ =
      encodedStreams read' p N ζBits ηBits c margin τ M σ := by
    funext x
    simp only [encodedStreams, encodedRowDigits_congr h]
  have pos : encodedPos read p N ζBits ηBits c margin τ M σ =
      encodedPos read' p N ζBits ηBits c margin τ M σ := by
    funext x
    simp only [encodedPos, encodedRowDigits_congr h]
  unfold cappedRowDigits
  rw [cappedPos_congr h, streams, pos]
  cases cappedPos read' p N ζBits ηBits c margin precision K τ M σ x port with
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
      · rfl
      · rfl
      · refine RowCallData.columnMultiplierDigits_congr _ _ fun l => ?_
        rw [RowCallData.terminalDetectorCall_ofTask,
          h.vector ⟨_, M - 1, _⟩ (Nat.sub_lt hM Nat.one_pos)]
    · rw [rowEstimateDigit_none, rowEstimateDigit_none]

variable (P) in
/-- The digits `cappedRowDigits` on a stored call, at the call's own clock and a natural-number
cursor. A call that stores an invalid frame or a port of at least `N` reads zero. -/
@[expose] noncomputable def cappedRowRead (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (r : RowCallData concreteParams.m) (z : ℕ) : ℕ → Dig :=
  if h : r.task.frame.source ≠ r.task.frame.terminal ∧ r.task.frame.a ≤ r.task.frame.t ∧
      r.port < N then
    cappedRowDigits read p N ζBits ηBits c margin precision K (r.task.toTask h.1 h.2.1) r.clock
      (toEnv P r.environment) ⟨r.port, h.2.2⟩ z
  else fun _ => zeroDig

/-- On the stored call of a task, environment, port and cursor, the read digits are
`cappedRowDigits`. -/
theorem cappedRowRead_ofTask (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
    {N : ℕ} (ζBits ηBits c margin precision K : ℕ) (τ : RowTask P concreteParams) (M : ℕ)
    (σ : Environment P 3) (port : Fin N) (x : ZMod P) :
    cappedRowRead P read p N ζBits ηBits c margin precision K
        ⟨.ofTask τ, M, ofEnv σ, port.val⟩ x.val =
      cappedRowDigits read p N ζBits ηBits c margin precision K τ M σ port x := by
  rw [cappedRowRead,
    dite_eq_left_of_eq_true (eq_true ⟨τ.frame.ne, τ.frame.usage_le, port.isLt⟩)]
  simp only [RowTaskData.toTask_ofTask, toEnv_ofEnv, ZMod.natCast_zmod_val]

/-- The read digits of a call read only the calls below its clock. -/
theorem cappedRowRead_congr {read read' : DescriptorRead concreteParams.m}
    (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (r : RowCallData concreteParams.m) (h : read.EqBelow read' r.clock) :
    cappedRowRead P read p N ζBits ηBits c margin precision K r =
      cappedRowRead P read' p N ζBits ηBits c margin precision K r := by
  funext z
  simp only [cappedRowRead, cappedRowDigits_congr h]

/-- **Reads built with the row digits `cappedRowRead` answer every row call by `cappedRowRead`
of themselves.** -/
theorem cappedReads_row (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (basePort : ℕ → ℕ → Option ℕ) (baseCount : ℕ → ℕ → ℕ)
    (vecStep : ℕ → DescriptorRead concreteParams.m → VecCallData → ℕ → ℕ → Dig)
    (r : RowCallData concreteParams.m) :
    let read := cappedReads P p N ζBits ηBits c margin precision K basePort baseCount
      (fun _ read => cappedRowRead P read p N ζBits ηBits c margin precision K) vecStep
    read.row r = cappedRowRead P read p N ζBits ηBits c margin precision K r :=
  DescriptorRead.ofSteps_row (fun _ _ _ h r hr => by
    subst hr
    exact cappedRowRead_congr p N ζBits ηBits c margin precision K r h) r

variable {N : ℕ} [NeZero N] {B : HierarchyBase concreteParams}

open Classical in
/-- **The row digits represent the port value.** Suppose the reads agree below `M` with a port
system that covers below `M` and has the positions `cappedPos` at `M`. Then the digits of every
port at `M` represent its value in the port unit `2 ^ c`. The row output is evaluated on the
clamped rows, in the stream unit `2 ^ (c + 7 + margin)`, and these are the tables at `M` by
`htable`. The hypotheses `hs`, `hrounds`, `hcE` and `hcQ` fit the row functions into these
units. -/
theorem cappedRowDigits_value (p : EstimatorParams) (e₀ : ZMod P → ℝ)
    (Q : PortSystem P B N) {M ζBits ηBits c margin precision K : ℕ}
    (hcover : ∀ {m}, m < M → Q.CoversRowsAt (estimates p B e₀) m)
    (hc : 3 ≤ c) (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 2 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hθ : concreteParams.θ + 2 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (estimates p B e₀ m).Shaped)
    (hs : max (entryCap concreteParams) 16 ≤ (2 : ℝ) ^ (c + 4 + margin + 3))
    (hrounds : concreteParams.k + 2 ≤ 2 ^ (c + 4 + margin + 3))
    (hcE : 2 * max (entryCap concreteParams) 16 ≤ (2 : ℝ) ^ c)
    (hcQ : 2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ c)
    (htable : ∀ τ σ x y,
      taskTable p B (estimates p B e₀) M τ (taskFn p τ) σ x y =
        taskClamped p B (estimates p B e₀) M (c + 4 + margin) τ (taskFn p τ) σ x y)
    (read : DescriptorRead concreteParams.m) (hread : read.Agrees Q (estimates p B e₀) c M 1)
    (hpos : ∀ τ, Q.pos τ M = cappedPos read p N ζBits ηBits c margin precision K τ M)
    (τ : RowTask P concreteParams) (σ : Environment P 3) (port : Fin N) (x : ZMod P) :
    (2 : ℝ) ^ c * streamVal (fun t =>
      (cappedRowDigits read p N ζBits ηBits c margin precision K τ M σ port x t).val) =
      Q.val (estimates p B e₀) τ M σ x port := by
  have hζ0 : 0 < p.ζ := by
    rw [hζ]
    positivity
  have hζ1 : p.ζ ≤ 1 := by
    rw [hζ]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hreads (j : ℕ) (_ : j < groups M) := hread.mono (dyadicSlack_pos (groups M) j)
  have inputs (z : ZMod P) :=
    encodedStreams_inputs Q p τ σ z hcover hc hline hb hζ hη hE hreads
  have values (z : ZMod P) :=
    encodedStreams_value Q p τ σ z hcover hc hline hb hζ hη hE hreads
  rw [PortSystem.val, hpos]
  unfold cappedRowDigits
  cases cappedPos read p N ζBits ηBits c margin precision K τ M σ x port with
  | none => simp [streamVal, zeroDig]
  | some y =>
    dsimp only [Option.elim]
    rw [estimates_row_eq]
    obtain ⟨hlist, dz, hnorm, hzNorm⟩ := inputs x
    obtain ⟨hw, hz⟩ := values x
    have output := (encodedStreams read p N ζBits ηBits c margin τ M σ x).taskOutputDigits_value
      τ p (c + 4 + margin) c ζBits hlist (NormalizedRow.rank_pos concreteParams) dz hnorm hw
      hzNorm hz hζ hs hrounds hcE hcQ y
    refine rowEstimateDigit_value p τ M c σ x y _ (fun _ => output.2.trans (htable τ σ x y).symm)
      (fun _ _ => output.1) (fun _ _ => ?_) (fun enabled _ => ?_)
    · refine taskGateDigits_value p M (c + 4 + margin) τ σ y hθ hζ0.le hζ1 hE _
        (fun z => (encodedStreams read p N ζBits ηBits c margin τ M σ z).rowOutputDigits
          (unitRowExpr (c + 4 + margin + 3) .auxiliary)
          (encodedPos read p N ζBits ηBits c margin τ M σ z) concreteParams.K
          (compatibleCapacity concreteParams.K 1 0) (some y))
        (fun _ _ _ _ => rfl) fun z => ?_
      obtain ⟨hlist, dz, hnorm, hzNorm⟩ := inputs z
      obtain ⟨hw, hz⟩ := values z
      exact (encodedStreams read p N ζBits ηBits c margin τ M σ z).unitRowDigits_value
        (c + 4 + margin) .auxiliary hlist (NormalizedRow.rank_pos concreteParams) dz hnorm hw
        hzNorm hz y
    · have hM : 0 < M := (Nat.zero_le _).trans_lt enabled.1
      refine RowCallData.columnMultiplierDigits_value τ M port.val σ y
        (fun v => read.vector v y.val) (hE (M - 1)) fun _ _ i _ => ?_
      rw [RowCallData.terminalDetectorCall_ofTask]
      exact hread.vector _ (M - 1) σ y (by omega)

open Classical in
/-- **One port system agreeing with reads whose rows are computed from the reads.** This
assumes that the reads answer each clock's vectors correctly once their positions and lower
answers are right. Consider reads built with the positions `cappedPositionRead` and the row
digits `cappedRowRead`, agreeing with `Q₀` on the base ports. Suppose that at each clock `M`
their vectors agree with every port system that covers below `M`, has the positions
`cappedPos` through `M`, and agrees with the reads below `M`. Then the port system with the
positions `cappedPos` covers every budget and agrees with the reads at every budget. -/
theorem PortSystem.exists_cappedPos_readAgrees_of_vectors (p : EstimatorParams)
    (e₀ : ZMod P → ℝ) (Q₀ : PortSystem P B N)
    {ζBits ηBits c margin precision K : ℕ}
    (hcapN : compatibleCapacity concreteParams.K 1 0 ≤ N)
    (hc : 3 ≤ c) (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 2 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hθ : concreteParams.θ + 2 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (estimates p B e₀ m).Shaped)
    (hprec : 6 * (2 : ℝ) ^ (c + 4 + margin + 3) ≤ concreteParams.θ / 10000 * 2 ^ precision)
    (hK : concreteParams.incomingCap ≤ K + 1)
    (hs : max (entryCap concreteParams) 16 ≤ (2 : ℝ) ^ (c + 4 + margin + 3))
    (hrounds : concreteParams.k + 2 ≤ 2 ^ (c + 4 + margin + 3))
    (hcE : 2 * max (entryCap concreteParams) 16 ≤ (2 : ℝ) ^ c)
    (hcQ : 2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ c)
    (htable : ∀ M τ σ x y,
      taskTable p B (estimates p B e₀) M τ (taskFn p τ) σ x y =
        taskClamped p B (estimates p B e₀) M (c + 4 + margin) τ (taskFn p τ) σ x y)
    (basePort : ℕ → ℕ → Option ℕ) (baseCount : ℕ → ℕ → ℕ)
    (vecStep : ℕ → DescriptorRead concreteParams.m → VecCallData → ℕ → ℕ → Dig)
    (read : DescriptorRead concreteParams.m)
    (hread : read = cappedReads P p N ζBits ηBits c margin precision K basePort baseCount
      (fun _ read => cappedRowRead P read p N ζBits ηBits c margin precision K) vecStep)
    (h₀ : read.Agrees Q₀ (estimates p B e₀) c 0 1)
    (hvecs : ∀ M (Q : PortSystem P B N), Q.base = Q₀.base →
      (∀ k < M, Q.CoversRowsAt (estimates p B e₀) k) →
      (∀ k ≤ M, ∀ τ, Q.pos τ k = cappedPos read p N ζBits ηBits c margin precision K τ k) →
      read.Agrees Q (estimates p B e₀) c M 1 →
      ∀ v σ (x : ZMod P),
        (streamVal fun t => (read.vector ⟨.ofTask v, M, ofEnv σ⟩ x.val t).val) =
          (estimates p B e₀ M).vec v σ x) :
    ∃ Q : PortSystem P B N, Q.base = Q₀.base ∧
      (∀ M τ, Q.pos τ M = cappedPos read p N ζBits ηBits c margin precision K τ M) ∧
      ∀ M, Q.CoversRowsAt (estimates p B e₀) M ∧ read.Agrees Q (estimates p B e₀) c M 1 := by
  subst hread
  refine PortSystem.exists_cappedPos_readAgrees_of_rows p e₀ Q₀ hcapN hc hline hb hθ hζ hη hE
    hprec hK htable _ h₀
    (cappedReads_position p N ζBits ηBits c margin precision K basePort baseCount _ vecStep)
    fun M Q hQb hcov hpos hagree => ⟨fun τ σ port x => ?_, hvecs M Q hQb hcov hpos hagree⟩
  rw [cappedReads_row, cappedRowRead_ofTask]
  exact cappedRowDigits_value p e₀ Q (fun hk => hcov _ hk) hc hline hb hθ hζ hη hE hs hrounds
    hcE hcQ (htable M) _ hagree (fun τ => hpos M le_rfl τ) τ σ port x

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
