/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedMotion
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedVectors
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Decision
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.BasePorts
-- Unfolds `DescriptorRead.incrementDigits` to match the machine's descriptor increments.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorDigits
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Induction
-- Names the private space proofs `readOperands_inSpace`, `exactOrRecursive_inSpace` and
-- `floorOrSupplied_inSpace` of `systemWithNativeOperands`, to apply the shared evaluator's lemmas.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal

/-!
# The start estimate from the reads built budget by budget

The reads of an input are built budget by budget: positions, row digits and vector digits at each
budget are computed from the reads below it (`cappedPositionRead`, `cappedRowRead`,
`cappedVecRead`). The vector digits at the start task, the estimator budget and the primary copy of
the start vertex represent the start estimate exactly, for every environment. A prefix of seven
digits is therefore within `1 / 8` of it.

The constants of the reads (`ReaderParams`) depend only on the hierarchy parameters, and constants
meeting the precision conditions exist (`ReaderParams.exists_valid`).

This is the mathematical content of an evaluator. What remains for
`PairedTimeLayerFamily.EvaluatorInLogSpace` is that the digit prefix is computed by a machine in
logarithmic space. Towards this, the machine's recursive terminal motion, with the retention
bits and the correction test computed from the reads, returns at every correction row the
position that the reads store there, and a row machine whose lower calls return the reads'
endpoints and digits computes the retention bits and the final row-output digits of the reads.
That row machine answers the exposure test's ordinal probes and row reads with the reads'
retention bits and digits, so the motion with the machine's exposure test reads the reads'
positions.

## Main definitions

* `ReaderParams`, `ReaderParams.Valid`: the constants of the reads and their precision conditions.
* `PairedTimeLayerFamily.rewardDigits`: the digits of the reward of an input.
* `PairedTimeLayerFamily.idealReads`: the reads of an input built budget by budget.
* `PairedTimeLayerFamily.idealStartDigits`: their digits of the start estimate.

## Main results

* `ReaderParams.exists_valid`: valid constants exist.
* `PairedTimeLayerFamily.streamVal_idealStartDigits`: the digits represent the start estimate.
* `PairedTimeLayerFamily.abs_idealStartPrefix_sub_startEstimate_lt`: a prefix of seven digits is
  within `1 / 8` of the start estimate.
* `PairedTimeLayerFamily.recursiveMotion_left_eq_cappedPositionRead`: at correction rows, the
  machine's recursive motion returns the positions of the reads.
* `PairedTimeLayerFamily.recursiveMotion_left_eq_cappedPositionRead_of_exposureReplies`: the
  same, with the motion's exposure test computed as the machine does, from row replies that agree
  with the reads' row-output operands.
* `PairedTimeLayerFamily.clampedRows_values_ideal`: the machine's retention bits, clamped reads
  and final row-output digits are those of the reads, given its lower-budget visits and digits.
* `PairedTimeLayerFamily.exposureReplies_ideal`: the row machine answers the exposure test's
  ordinal probes, no-op, first-signal reads and padded rank with the reads' retention bits and
  digits.
* `PairedTimeLayerFamily.recursiveMotion_left_eq_cappedPositionRead_of_machine`: at correction
  rows, the recursive motion with the exposure test computed from the row machine's replies
  returns the positions of the reads.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal

open Matrix.FourthRootHierarchyParams Cslib.RowCompression NormalizedMoments

/-- The constants of the reads built budget by budget. They do not depend on the input. -/
structure ReaderParams where
  /-- The row digits use the unit `2 ^ c`. -/
  c : ℕ
  /-- The rows are clamped at the exponent `c + 4 + margin`. -/
  margin : ℕ
  /-- The bits of precision of the compressed rows. -/
  precision : ℕ
  /-- The bound on the columns of a capped row, up to one. The machine's capped motion uses it
  also as the capacity of its source tours. -/
  K : ℕ
  /-- The number of ports of a row. -/
  N : ℕ
  /-- The vector lines use the unit `2 ^ (c + r)`. -/
  r : ℕ

/-- The precision conditions on the constants of the reads. They concern the hierarchy
parameters `concreteParams` only. -/
structure ReaderParams.Valid (q : ReaderParams) : Prop where
  /-- There are enough ports for the capped rows. -/
  capacity : compatibleCapacity concreteParams.K 1 0 ≤ q.N
  /-- The column bound covers the ports of a capped row, as the capped motion needs. -/
  motion : compatibleCapacity concreteParams.K 1 0 ≤ q.K
  /-- The sum of the ports of a row fits into the vector unit. -/
  ports : q.N ≤ 2 ^ q.r
  three_le : 3 ≤ q.c
  /-- The lines fit into the row unit. -/
  line : lineCap concreteParams ≤ (2 : ℝ) ^ q.c
  /-- The entries fit into the row unit. -/
  entry : 2 * max (entryCap concreteParams) 16 ≤ (2 : ℝ) ^ q.c
  /-- The atom scale fits into the row unit. -/
  atom : 2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ q.c
  /-- The clamping range covers the increments and the saturation threshold of the decoders. -/
  clamp : max 1 (max concreteParams.toHierarchyParams.atomCap (max (entryCap concreteParams) 16)) +
      64 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
    (2 : ℝ) ^ (q.c + 4 + q.margin)
  /-- The rounds of the score ranks fit into the clamped range. -/
  rounds : concreteParams.k + 2 ≤ 2 ^ (q.c + 4 + q.margin + 3)
  /-- The precision of the compressed rows resolves the clamped range. -/
  precision : 6 * (2 : ℝ) ^ (q.c + 4 + q.margin + 3) ≤
    concreteParams.θ / 10000 * 2 ^ q.precision
  /-- The column bound covers the columns of a row. -/
  columns : colCap concreteParams ≤ q.K + 1

namespace ReaderParams

/-- **Valid constants of the reads exist.** -/
theorem exists_valid : ∃ q : ReaderParams, q.Valid := by
  obtain ⟨c₀, hc₀⟩ := pow_unbounded_of_one_lt (max (lineCap concreteParams)
    (max (2 * max (entryCap concreteParams) 16)
      (2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap))) one_lt_two
  obtain ⟨margin, hmargin⟩ := pow_unbounded_of_one_lt
    (max 1 (max concreteParams.toHierarchyParams.atomCap (max (entryCap concreteParams) 16)) +
      64 * (scaleCount concreteParams + 1) * lineCap concreteParams) one_lt_two
  set c := c₀ + concreteParams.k + 3
  have hθ : 0 < concreteParams.θ / 10000 := by
    have := concreteParams.θ_pos
    positivity
  obtain ⟨precision, hprec⟩ := pow_unbounded_of_one_lt
    (6 * (2 : ℝ) ^ (c + 4 + margin + 3) / (concreteParams.θ / 10000)) one_lt_two
  have hc : (2 : ℝ) ^ c₀ ≤ 2 ^ c := pow_le_pow_right₀ one_le_two (by omega)
  have hcm : (2 : ℝ) ^ margin ≤ 2 ^ (c + 4 + margin) :=
    pow_le_pow_right₀ one_le_two (by omega)
  refine ⟨⟨c, margin, precision,
    max (colCap concreteParams) (compatibleCapacity concreteParams.K 1 0),
    compatibleCapacity concreteParams.K 1 0, compatibleCapacity concreteParams.K 1 0⟩,
    le_rfl, le_max_right _ _, Nat.lt_two_pow_self.le, Nat.le_add_left 3 _, ?_, ?_, ?_,
    (hmargin.trans_le hcm).le, ?_, ?_, (le_max_left _ _).trans (Nat.le_succ _)⟩
  · exact (le_max_left _ _).trans (hc₀.le.trans hc)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (hc₀.le.trans hc)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (hc₀.le.trans hc)
  · exact (show concreteParams.k + 2 ≤ c + 4 + margin + 3 by omega).trans
      Nat.lt_two_pow_self.le
  · rw [div_lt_iff₀ hθ] at hprec
    change 6 * (2 : ℝ) ^ (c + 4 + margin + 3) ≤ concreteParams.θ / 10000 * 2 ^ precision
    linarith

end ReaderParams

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal

namespace Cslib.Complexity.PairedTimeLayerFamily

open Matrix Cslib.Probability Matrix.HierarchyParams Matrix.HierarchyParams.H4RankEnvironment
  Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal Matrix.FourthRootHierarchyParams
  Cslib.SignedDigitStream Cslib.StreamArithmetic NormalizedMoments Cslib.RowCompression

variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc)

/-- The digits of the reward of an input at a cursor `z`: the digit `1` in the first place if
the input accepts from `z`, and zero digits otherwise. -/
@[expose] def rewardDigits (a : α) (z t : ℕ) : Dig :=
  if t = 0 ∧ F.acceptBool a z = true then ⟨1, by decide⟩ else zeroDig

/-- The reward digits represent the reward on the field. -/
theorem streamVal_rewardDigits {P : ℕ} (a : α) (y : ZMod P) :
    (streamVal fun t => (F.rewardDigits a y.val t).val) = F.fieldReward P a y := by
  unfold streamVal fieldReward
  rw [tsum_eq_single 0 fun t ht => by simp [rewardDigits, ht, zeroDig]]
  cases h : F.acceptBool a y.val <;> simp [rewardDigits, h, zeroDig]

variable (q : ReaderParams) (s : StartParams)

/-- The reads of an input built budget by budget, with the constants `q` and the estimator
parameters of `s`: positions `cappedPositionRead`, row digits `cappedRowRead` and vector digits
`cappedVecRead` with the reward digits `rewardDigits`, each computed from the reads below its
budget. -/
@[expose] noncomputable def idealReads (a : α) : DescriptorRead concreteParams.m :=
  cappedReads (P := F.modulus s a) F a q.N (s.toParams (F.logSize a)) s.ζBits s.ηBits q.c
    q.margin q.precision q.K
    (fun _ => cappedRowRead (P := F.modulus s a) F a q.N (s.toParams (F.logSize a)) s.ζBits
      s.ηBits q.c q.margin q.precision q.K)
    (fun _ => cappedVecRead (P := F.modulus s a) F a q.N (s.toParams (F.logSize a)) s.ζBits
      s.ηBits q.c q.margin q.r (F.rewardDigits a))

/-- The digits that the reads of an input give for the start task at the estimator budget, an
environment and the primary copy of the start vertex. -/
@[expose] noncomputable def idealStartDigits (a : α) (σ : Environment (F.modulus s a) 3) :
    ℕ → Dig :=
  (F.idealReads q s a).vector
    ⟨.ofTask (startTask (F.modulus s a) (F.logSize a)), 8 * s.budget * F.logSize a, ofEnv σ⟩
    (F.startCopy concreteParams a)

variable {F q s}

open Classical in
/-- The facts shared by the results on the reads: the bounds that valid constants give, and one
port system with the positions `cappedPos` that covers every budget and agrees with the reads at
every budget. -/
private theorem idealSetup (hq : q.Valid) (hs : s.Valid concreteParams) (a : α) :
    let P := F.modulus s a
    let p := s.toParams (F.logSize a)
    let B := F.hierarchyBase concreteParams a
    let E := estimates p B (F.fieldReward P a)
    B.size 0 ≤ P ∧ (∀ m, (E m).Shaped) ∧
    32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (q.c + 4 + q.margin) ∧
    concreteParams.θ + 64 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ (q.c + 4 + q.margin) ∧
    (∀ M τ σ x y, taskTable p B E M τ (taskFn p τ) σ x y =
      taskClamped p B E M (q.c + 4 + q.margin) τ (taskFn p τ) σ x y) ∧
    ∃ Q : PortSystem B E q.N, (∀ x i, Q.base x i = F.basePort a P x i.val) ∧
      (∀ M τ, Q.pos τ M = cappedPos F a q.N p s.ζBits s.ηBits q.c q.margin q.precision q.K
        (F.idealReads q s a) τ M) ∧
      ∀ M, Q.CoversRowsAt M ∧ (F.idealReads q s a).Agrees Q q.c M 1 := by
  intro P p B E
  let L := F.logSize a
  have hK := HierarchyBase.K_pos (HP := concreteParams)
  have hN2 : 2 ≤ q.N := by
    refine le_trans ?_ hq.capacity
    unfold compatibleCapacity
    nlinarith [Nat.one_le_two_pow (n := 64 * dyadicSlack 1 0)]
  have : NeZero q.N := ⟨by omega⟩
  obtain ⟨h0, -, -⟩ := hs L P B (F.three_le_logSize a) (F.dim_le_two_pow a) (lt_modulus a)
    (modulus_le a)
  have hdim : F.dim a ≤ P := by simpa [B, HierarchyBase.size, hierarchyBase] using h0
  have hζ0 : 0 < p.ζ := by
    change 0 < ((2 : ℝ) ^ s.ζBits)⁻¹
    positivity
  have hζ1 : p.ζ ≤ 1 := by
    change ((2 : ℝ) ^ s.ζBits)⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have he (y : ZMod P) : F.fieldReward P a y ∈ Set.Icc 0 1 := by
    unfold fieldReward
    cases F.acceptBool a y.val <;> simp
  have hE (m : ℕ) := shaped_estimates (B := B) hζ0 he m
  let Q₀ : PortSystem B E q.N :=
    { pos := fun _ _ _ _ _ => none
      base := fun x i => F.basePort a P x i.val
      pos_inj := by simp
      base_inj := fun _ _ _ _ h h' => Fin.ext (basePort_inj hdim h h')
      base_cover := fun _ _ h => by
        obtain ⟨i, hi, h⟩ := basePort_cover h0 h
        exact ⟨⟨i, by omega⟩, h⟩ }
  have hcap := hq.clamp
  have hθ : concreteParams.θ ≤
      max 1 (max concreteParams.toHierarchyParams.atomCap (max (entryCap concreteParams) 16)) :=
    concreteParams.θ_lt_θ₂.le.trans ((le_max_right _ _).trans
      (concreteParams.toHierarchyParams.atomCap_gt.le.trans
        ((le_max_left _ _).trans (le_max_right _ _))))
  have hline := lineCap_nonneg (HP := concreteParams)
  have hscale : (0 : ℝ) ≤ scaleCount concreteParams := Nat.cast_nonneg _
  have hc7 : (2 : ℝ) ^ q.c ≤ 2 ^ (q.c + 4 + q.margin + 3) :=
    pow_le_pow_right₀ one_le_two (by omega)
  have hb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      2 ^ (q.c + 4 + q.margin) := by
    nlinarith [le_max_left (1 : ℝ) (max concreteParams.toHierarchyParams.atomCap
      (max (entryCap concreteParams) 16))]
  have hθc : concreteParams.θ + 64 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ (q.c + 4 + q.margin) := by
    nlinarith
  have htable (M : ℕ) (τ : RowTask P concreteParams) (σ : Environment P 3) (x y : ZMod P) :=
    taskTable_eq_taskClamped_of_le (B := B) (M := M) hcap hζ0 hζ1 hE τ σ x y
  obtain ⟨Q, hQb, hQpos, hQ⟩ := PortSystem.exists_cappedPos_readAgrees F a q.N p s.ζBits s.ηBits
    q.c q.margin Q₀ h0 (fun _ _ => rfl) hq.capacity hq.ports hq.three_le hq.line hb hθc rfl rfl
    hE hq.precision hq.columns
    (by linarith [hq.entry, le_max_right (entryCap concreteParams) 16]) hq.rounds hq.entry hq.atom
    htable (F.rewardDigits a) (F.streamVal_rewardDigits a)
  exact ⟨h0, hE, hb, hθc, htable, Q, fun x i => by rw [hQb], hQpos, hQ⟩

/-- **The reads represent the start estimate.** For valid constants of the reads and of the
estimator, the digits that the reads built budget by budget give at the start task, the estimator
budget and the primary copy of the start vertex represent the start estimate, in every
environment. -/
theorem streamVal_idealStartDigits (hq : q.Valid) (hs : s.Valid concreteParams) (a : α)
    (σ : Environment (F.modulus s a) 3) :
    (streamVal fun t => (F.idealStartDigits q s a σ t).val) =
      F.startEstimate concreteParams s a σ := by
  let P := F.modulus s a
  let L := F.logSize a
  let p := s.toParams L
  have hK := HierarchyBase.K_pos (HP := concreteParams)
  have hN2 : 2 ≤ q.N := by
    refine le_trans ?_ hq.capacity
    unfold compatibleCapacity
    nlinarith [Nat.one_le_two_pow (n := 64 * dyadicSlack 1 0)]
  have : NeZero q.N := ⟨by omega⟩
  obtain ⟨h0, hE, hb, hθc, -, Q, hQb, -, hQ⟩ := idealSetup hq hs a
  have hlt := (three_quarters_startEstimate (F := F) hs a).1
  have hx : ((F.startCopy concreteParams a : ℕ) : ZMod P).val = F.startCopy concreteParams a :=
    ZMod.val_cast_of_lt hlt
  have h := cappedVecRead_value F a q.N p s.ζBits s.ηBits q.c q.margin Q h0 hQb
    (fun k _ => (hQ k).1) hq.three_le hq.line hb hθc rfl rfl hE
    hq.capacity hq.ports (F.rewardDigits a) (F.streamVal_rewardDigits a) (F.idealReads q s a)
    (hQ (8 * s.budget * L)).2 (startTask P L) σ (F.startCopy concreteParams a : ZMod P)
  rw [hx] at h
  unfold idealStartDigits startEstimate
  rw [idealReads, cappedReads_vector]
  exact h

/-- **A digit prefix approximates the start estimate.** For valid constants, the first seven
digits that the reads give for the start estimate are within `1 / 8` of it, in every
environment. This is the approximation that `EvaluatorInLogSpace.of_approx` takes, with the
approximation `fun ⟨a, σ⟩ (j : Fin 7) => F.idealStartDigits q s a σ j`. -/
theorem abs_idealStartPrefix_sub_startEstimate_lt (hq : q.Valid) (hs : s.Valid concreteParams)
    (a : α) (σ : Environment (F.modulus s a) 3) :
    |∑ j : Fin 7, ((F.idealStartDigits q s a σ j).val : ℝ) / 2 ^ (j : ℕ) -
      F.startEstimate concreteParams s a σ| < 1 / 8 := by
  have h := abs_streamVal_sub_streamPrefix_le (isSignedStream_val (F.idealStartDigits q s a σ)) 6
  rw [streamVal_idealStartDigits hq hs, abs_sub_comm] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => ((F.idealStartDigits q s a σ j).val : ℝ) / 2 ^ j)]
  exact h.trans_lt (by norm_num)

open Classical SourceTour SourceTour.GuardedMotion.Stack.ActiveTrail in
/-- **The machine's recursive motion reads the positions of the reads at correction rows.**
The recursive terminal motion with the retention bits `encodedKeep` of the reads built budget
by budget, and the correction test `SourceTour.retainedExposure` on the streams `encodedStreams`
and positions `encodedPos` of these reads at the outer source of each correction row, returns at
the canonical call of every correction task within the depth bound the position
`cappedPositionRead` that the reads store for that call.

This is a step towards a machine computing the reads: the machine's lookups along row ports,
which a terminal contour makes only at correction rows, are the reads' positions. A row of
other kind is not read through the motion; its contour enters through the row's retained
descriptor, selected by the same bits `encodedKeep`. The exposure test is a parameter, fixed only
at correction rows, where the motion uses it. -/
theorem recursiveMotion_left_eq_cappedPositionRead (hq : q.Valid) (hs : s.Valid concreteParams)
    (a : α) (depth : ℕ) (hN : 0 < q.N) (hdepth : 20 + 8 * concreteParams.k ≤ depth)
    (exposed : Context concreteParams.m → ℕ × Node q.K → Bool) :
    let P := F.modulus s a
    let p := s.toParams (F.logSize a)
    let read := F.idealReads q s a
    let keep := encodedKeep F a q.N P p read s.ζBits s.ηBits q.c q.margin
    let resolve := keptSelect p.walk concreteParams.K q.N keep
    let accept (root : Context concreteParams.m) := exposedSourceGuard p concreteParams.k q.N root
      (scopedKeptOrdinal p.walk concreteParams.K q.N keep) (exposed root)
    let motion := terminalRecursivePairedRowMotion p concreteParams.k q.N depth F a resolve accept
      hN hdepth fun row => ⟨P, p.roof, some (Row.ofCall row)⟩
    let root (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port : ℕ) :
        Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩
    (∀ τ σ M (port : ℕ) (x : ZMod P) k, τ.kind.isCorrection = true →
      τ.kind.depth concreteParams.k ≤ depth →
      exposed (root τ M σ port) (x.val, k) = retainedExposure concreteParams.m p.walk
        concreteParams.K q.N (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩).query k .correction
        concreteParams.θ (q.c + 4 + q.margin) q.precision (keep (root τ M σ 0) x.val)
        (encodedStreams F a q.N p read s.ζBits s.ηBits q.c q.margin τ M σ x)
        (encodedPos F a q.N p s.ζBits s.ηBits q.c q.margin read τ M σ x)) →
    ∀ (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port : Fin q.N)
      (x : ZMod P), τ.kind.isCorrection = true → τ.kind.depth concreteParams.k ≤ depth →
      (motion.left ⟨.ofTask τ, M, ofEnv σ, port.val⟩ x.val).map Prod.snd =
        cappedPositionRead (P := P) F a q.N p s.ζBits s.ηBits q.c q.margin q.precision q.K read
          ⟨.ofTask τ, M, ofEnv σ, port.val⟩ x.val := by
  intro P p read keep resolve accept motion root hexposed τ M σ port x hk hd
  have : NeZero q.N := ⟨hN.ne'⟩
  obtain ⟨h0, hE, hb, hθc, htable, Q, hQb, hQpos, hQ⟩ := idealSetup hq hs a
  have hread (M : ℕ) (j : ℕ) (_ : j < groups M) :
      read.Agrees Q q.c M (dyadicSlack (groups M) j) :=
    (hQ M).2.mono (dyadicSlack_pos _ j)
  have hkeep : digitStreamKeep Q p read s.ζBits s.ηBits q.c q.margin = keep :=
    digitStreamKeep_eq_encodedKeep_of_agrees F a q.N p s.ζBits s.ηBits q.c q.margin Q h0 hQb read
      (fun M => (hQ M).1) fun M => (hQ M).2
  -- The candidate positions of the port system are those computed from the reads.
  have hpos (τ : RowTask P concreteParams) (M : ℕ) (hcover : ∀ {k}, k < M → Q.CoversRowsAt k)
      (σ : Environment P 3) (x : ZMod P) :
      (descriptorCandidateRow Q p τ M hcover σ x (keep (root τ M σ 0) x.val)).pos
        (compatibleCapacity concreteParams.K (groups M)) (groups M) =
        encodedPos F a q.N p s.ζBits s.ηBits q.c q.margin read τ M σ x := by
    rw [descriptorCandidateRow_pos_eq_encoded Q h0 hQb p τ hcover σ x read.position _
      fun j hj => (hread M j hj).position]
    rfl
  have main := terminalRecursivePairedRowMotion_correctionReadAgrees Q h0 hQb p read
    hq.three_le hq.line hb rfl rfl hE (M + 1) (fun _ => (hQ _).1) (fun M _ => hread M) depth hN
    hdepth exposed (encodedStreams F a q.N p read s.ζBits s.ηBits q.c q.margin)
    (q.c + 4 + q.margin) q.precision hq.motion hq.capacity
  simp only [hkeep] at main
  have h := main ?_ ?_ ?_ τ M σ port x hk (by exact_mod_cast hd) (Nat.lt_succ_self M)
  · refine h.trans ?_
    rw [hQpos, cappedPositionRead_ofTask]
  · -- A row of other kind holds its positions cut at the capacity and the source mask.
    intro τ σ M _ i z w hk _ hw
    rw [hQpos] at hw
    rw [hpos]
    simp only [cappedPos, hk, Bool.false_eq_true, ↓reduceIte] at hw
    split_ifs at hw
    exact hw
  · -- A correction row is the capped view of the same positions.
    intro τ σ M _ hk _
    obtain ⟨Q₁, -, -, hports, -⟩ := PortSystem.exists_capAt_coversRowsAt p (F.fieldReward P a) Q
      h0 hQb (fun _ => (hQ _).1) hq.capacity hq.three_le hq.line hb hθc rfl rfl hE read (hread M)
      hq.precision hq.columns (htable M)
    simp +zetaDelta only [hpos]
    refine ⟨Q₁, fun x i => hports τ σ x i, funext fun x => funext fun i => ?_⟩
    have hrow : Q₁.pos τ M σ = fun x (i : Fin q.N) =>
        if τ.frame.X (copyBase P concreteParams) σ x ∧
            i.val < compatibleCapacity concreteParams.K 1 0 then
          encodedPos F a q.N p s.ζBits s.ηBits q.c q.margin read τ M σ x i.val
        else none :=
      funext fun x => funext fun i => hports τ σ x i
    simp only [PortSystem.capPos, PortSystem.inCount, hrow, hQpos, cappedPos, hk, ↓reduceIte]
    rfl
  · intro τ σ M _ port x k hk hd
    rw [hpos]
    exact hexposed τ σ M port x k hk hd

open Classical SourceTour in
/-- The exposure test reads its row data only through the first signals of the listed ordinals
below the capacity and through the padded rank, each to the prefix precision. Row data with the
same such digits give the same test. -/
private theorem retainedExposure_congr {ι ι' : Type} {K : ℕ} (m walk capacity N : ℕ)
    (q : KeptVisitInput) (k : Node K) (c : RowAccessClass) (θ : ℝ) (b precision : ℕ)
    (keep : ℕ → ℕ → Bool) {x : RetentionInputDigits ι} {x' : RetentionInputDigits ι'}
    {pos : ℕ → Option ι} {pos' : ℕ → Option ι'}
    (hfirst : ∀ i < compatibleCapacity capacity 1 0, ∀ j ≤ precision,
      x.firstRankOperand pos i j = x'.firstRankOperand pos' i j)
    (hrank : ∀ j ≤ precision,
      x.finalRankDigits pos capacity (compatibleCapacity capacity 1 0) j =
        x'.finalRankDigits pos' capacity (compatibleCapacity capacity 1 0) j) :
    retainedExposure m walk capacity N q k c θ b precision keep x pos =
      retainedExposure m walk capacity N q k c θ b precision keep x' pos' := by
  have prefix_congr (f g : ℕ → Dig) (h : ∀ j ≤ precision, f j = g j) :
      streamPrefix (fun j => (f j).val) precision =
        streamPrefix (fun j => (g j).val) precision :=
    Finset.sum_congr rfl fun j hj => by
      dsimp only
      rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  unfold retainedExposure
  dsimp only
  rw [prefix_congr _ _ hrank]
  cases retainedOrdinal m walk capacity N q k keep with
  | none => simp only [Option.getD_none, lt_self_iff_false, ite_false, Option.any_none]
  | some i =>
    simp only [Option.getD_some]
    split_ifs with hi
    · simp only [Option.any_some, prefix_congr _ _ (hfirst i hi)]
    · rfl

open Classical SourceTour SourceTour.GuardedMotion.Stack.ActiveTrail in
/-- **The machine's exposure test discharges the exposure premise of the recursive motion.**
This is `recursiveMotion_left_eq_cappedPositionRead` with its premise on the exposure test
replaced by the form in which the machine computes it. At the outer source of a correction row
the machine's exposure checker `routedRetainedExposureProc` (run by `outerExposureProc`) returns
`SourceTour.retainedExposure` on the retention bits and the row data `xs`, `ps` that its row
evaluator's replies reflect (`routedRetainedExposureProc_runsTo`), and the scored terminal stack
runs the motion's guard for an `exposed` equal to this value (`scoredTerminal_exposure_calls`).
With the retention bits `encodedKeep`, the test is the one on the reads' streams `encodedStreams`
and positions `encodedPos` as soon as the row data agree with these where the test reads them:
the first signals of the listed ordinals below the capacity, and the padded rank, to the prefix
precision.

These replies are the row-output operands `rowOutputOperand … .first` and `… .rank`, which
`clampedRows_values_ideal` shows the row machine returns in the final group of the row (with
precision `q.precision`). `recursiveMotion_left_eq_cappedPositionRead_of_machine` discharges this
premise for the row machine's replies. -/
theorem recursiveMotion_left_eq_cappedPositionRead_of_exposureReplies (hq : q.Valid)
    (hs : s.Valid concreteParams) (a : α) (depth : ℕ) (hN : 0 < q.N)
    (hdepth : 20 + 8 * concreteParams.k ≤ depth)
    (exposed : Context concreteParams.m → ℕ × Node q.K → Bool) :
    let P := F.modulus s a
    let p := s.toParams (F.logSize a)
    let read := F.idealReads q s a
    let keep := encodedKeep F a q.N P p read s.ζBits s.ηBits q.c q.margin
    let resolve := keptSelect p.walk concreteParams.K q.N keep
    let accept (root : Context concreteParams.m) := exposedSourceGuard p concreteParams.k q.N root
      (scopedKeptOrdinal p.walk concreteParams.K q.N keep) (exposed root)
    let motion := terminalRecursivePairedRowMotion p concreteParams.k q.N depth F a resolve accept
      hN hdepth fun row => ⟨P, p.roof, some (Row.ofCall row)⟩
    let root (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port : ℕ) :
        Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩
    let cap := compatibleCapacity concreteParams.K 1 0
    let streams τ M σ x := encodedStreams F a q.N p read s.ζBits s.ηBits q.c q.margin τ M σ x
    let pos τ M σ x := encodedPos F a q.N p s.ζBits s.ηBits q.c q.margin read τ M σ x
    (∀ τ σ M (port : ℕ) (x : ZMod P) k, τ.kind.isCorrection = true →
      τ.kind.depth concreteParams.k ≤ depth →
      ∃ (ι : Type) (xs : RetentionInputDigits ι) (ps : ℕ → Option ι),
        exposed (root τ M σ port) (x.val, k) = retainedExposure concreteParams.m p.walk
          concreteParams.K q.N (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩).query k .correction
          concreteParams.θ (q.c + 4 + q.margin) q.precision (keep (root τ M σ 0) x.val) xs ps ∧
        (∀ i < cap, ∀ j ≤ q.precision, xs.firstRankOperand ps i j =
          (streams τ M σ x).rowOutputOperand (pos τ M σ x) concreteParams.K cap
            (pos τ M σ x i) .first j) ∧
        ∀ j ≤ q.precision, xs.finalRankDigits ps concreteParams.K cap j =
          (streams τ M σ x).rowOutputOperand (pos τ M σ x) concreteParams.K cap none .rank j) →
    ∀ (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port : Fin q.N)
      (x : ZMod P), τ.kind.isCorrection = true → τ.kind.depth concreteParams.k ≤ depth →
      (motion.left ⟨.ofTask τ, M, ofEnv σ, port.val⟩ x.val).map Prod.snd =
        cappedPositionRead (P := P) F a q.N p s.ζBits s.ηBits q.c q.margin q.precision q.K read
          ⟨.ofTask τ, M, ofEnv σ, port.val⟩ x.val := by
  intro P p read keep resolve accept motion root cap streams pos hreplies
  refine recursiveMotion_left_eq_cappedPositionRead hq hs a depth hN hdepth exposed ?_
  intro τ σ M port x k hk hd
  obtain ⟨ι, xs, ps, hexposed, hfirst, hrank⟩ := hreplies τ σ M port x k hk hd
  rw [hexposed]
  exact retainedExposure_congr _ _ _ _ _ _ _ _ _ _ _ hfirst hrank

open ContributionStack Turing.MultiTapeTM Cslib.Catalytic in
/-- **The machine's clamped rows are those of the reads.** For valid constants, a row machine
whose parameters are those of the reads built budget by budget computes, at the row of a task `τ`
at budget `M` in environment `σ` and cursor `x`, the retention bits `encodedKeep` of the reads at
every group, and in the final group the row-output digits of the streams `encodedStreams` and the
final positions `encodedPos` of the reads. Intermediate clamped reads are those of the reads'
candidate row `encodedCandidateRow` after each group.

This instantiates `ContributionStack.systemWithNativeOperands_clampedRows_values` with the reads
`idealReads`: its hypotheses on candidate counts, endpoints, increments and their norms hold for
the reads. The remaining hypotheses concern the machine: its catalytic memory, and that its
lower-budget descriptor visits and operand digits return the reads' endpoints and digits. -/
theorem clampedRows_values_ideal (hq : q.Valid) (hs : s.Valid concreteParams) (a : α)
    (rounds : ℕ) (widths : α → VertexWidths)
    (hw : ComputableInSpace widths enc encVertexWidths fun a => Nat.log2 (enc a).length)
    (hwidth : (fun a => (widths a).size) ≼ fun a => Nat.log2 (enc a).length)
    (init : α → Context concreteParams.m)
    (hinit : ComputableInSpace init enc encContext fun a => Nat.log2 (enc a).length)
    (depth : ℕ) (hN : 0 < q.N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (init a).ValidEnvironment) (hgroup : ∀ a, (init a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (init a).row, r.task.kind.depth rounds ≤ depth)
    (lookup : (Invocation concreteParams.m concreteParams.K × ℕ × VertexMemory) × α →
      Reply concreteParams.K × ℕ × VertexMemory)
    (hlookup : ComputableInSpace lookup
      (encPair (encReadRegisters concreteParams.m concreteParams.K) enc)
      (encPair (encReply concreteParams.K) encState)
      fun x => (encReadRegisters concreteParams.m concreteParams.K x.1).length +
        Nat.log2 (enc x.2).length)
    (rate offset readRate groupRate : ℕ) {limit : α → ℕ}
    (hlimit : ComputableInSpace limit enc encNat fun a => Nat.log2 (enc a).length)
    (hlimitSize : limit ≼ fun a => Nat.log2 (enc a).length)
    {readValue : (Parameters concreteParams.m concreteParams.K × ℕ × VertexMemory) × α →
      Dig × ℕ × VertexMemory}
    (hvalue : ComputableInSpace readValue
      (encPair (encOperandRegisters concreteParams.m concreteParams.K) enc)
      (encPair encDig encState)
      fun x => (encOperandRegisters concreteParams.m concreteParams.K x.1).length +
        Nat.log2 (enc x.2).length)
    {p : EstimatorParams} (hp : s.toParams (F.logSize a) = p)
    (hmodulus : (init a).modulus = F.modulus s a) (hroof : (init a).roof = p.roof)
    {B digitBits : ℕ} (hwidths : widths a = vertexWidths B digitBits)
    (hbits : F.modulus s a ≤ 2 ^ digitBits)
    (τ : RowTask (F.modulus s a) concreteParams) (M : ℕ) (σ : Environment (F.modulus s a) 3)
    (x : ZMod (F.modulus s a))
    (hrate : readRate + clampedUpdateOverhead concreteParams.m p.walk q.N ≤ groupRate)
    (hbackRate : groupRate ≤ 2 * readRate)
    (hretentionRate : retentionExpressionRate concreteParams.m p.walk q.N (q.c + 4 + q.margin)
      s.ηBits ≤ groupRate)
    (hceiling : offset + groupRate * (M + 1) ≤ rate * ((init a).rowBudget + 1))
    (hexponent : τ.frame.a ≤ limit a) :
    let P := F.modulus s a
    let read := F.idealReads q s a
    let K := concreteParams.K
    let b := q.c + 4 + q.margin
    let sys := systemWithNativeOperands
      (ForwardTerminal.system concreteParams.m p.walk K q.N b s.ηBits rounds p enc F widths hw
        hwidth init hinit depth hN hdepth henv hgroup hkind lookup hlookup)
      F p.walk q.N rate p.walk s.ζBits q.margin q.c b s.ηBits limit hlimit hlimitSize readValue
      hvalue
    let countAt := descriptorCandidateCount concreteParams.m p.walk K q.N (groups M)
    let row (g i : ℕ) : Row concreteParams.m := ⟨.ofTask τ, ofEnv σ, ⟨M, g, i⟩⟩
    let slack g := dyadicSlack (groups M) g
    let DAt g j := Desc.ofNat concreteParams.m q.N (slack g) j
    let count g := descCount concreteParams.m p.walk q.N (slack g)
    let endpoint g j := (DAt g j).encodedEndpoint F a p (.ofTask τ) q.N M (slack g) P (ofEnv σ)
      x.val read.position
    let X := encodedCandidateRow F a q.N p τ M σ x read.position fun _ _ => false
    let increment := read.incrementDigits F a p τ q.N M s.ζBits q.c q.margin σ x
    let keep := encodedKeep F a q.N P p read s.ζBits s.ηBits q.c q.margin
      ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, 0⟩)⟩ x.val
    let streams := encodedStreams F a q.N p read s.ζBits s.ηBits q.c q.margin τ M σ x
    let pos := encodedPos F a q.N p s.ζBits s.ηBits q.c q.margin read τ M σ x
    ∀ (A : sys.Meaning a),
      (∀ live : ℕ × VertexMemory, A.Inv live → live.1 = x.val →
        ∃ memory : VertexCatState B digitBits, live.2 = VertexMemory.ofState memory) →
      (∀ g < groups M, ∀ j < count g, (DAt g j).kind ≠ .exact →
        ∀ (action : CandidateEndpointAction) (stack : List sys.Frame) (live : ℕ × VertexMemory),
          let child := sys.par ((.inl (.inl (.visit (.inr j))), stack), a)
          A.Inv live → live.1 = x.val →
          A.Occurs child → child.forward.context.row = some (row g j) →
          child.forward.action = action →
          (∀ v < P, child.forward.resolveEndpoint (init a) p rounds q.N v = some v) →
          let out := (endpoint g j).elim ((false, 0), live.2)
            (fun z => action.runNative (widths a) z live.2)
          A.value child live = (comparisonReply out.1, live.1, out.2)) →
      (∀ g < groups M, ∀ c (signal : Fin 2) j, j < count g →
        (DAt g j).kind ≠ .exact → signal = (DAt g j).kind.signal → (endpoint g j).isSome →
        ∀ t ≤ offset + groupRate * slack g, ∀ u ≤ t + 20,
        ∀ (stack : List sys.Frame) (live : ℕ × VertexMemory),
          let operand := sys.par ((operandRoute t true u, stack), a)
          A.Inv live → live.1 = x.val →
          A.Occurs operand → operand.forward.context.row = some (row g c) →
          operand.call = some ⟨signal, j, t⟩ →
          readValue ((operand, live), a) = ((DAt g j).portDigits F a q.c p (.ofTask τ) q.N M
            (slack g) P (ofEnv σ) x.val read u, live)) →
      ∀ g < groups M, ∀ live : ℕ × VertexMemory, A.Inv live → live.1 = x.val →
        let OnRow (c : ℕ) (route : Route K) (reply : Reply K) := ∀ stack : List sys.Frame,
          let i := sys.par ((route, stack), a)
          A.Occurs i → i.forward.context.row = some (row g c) → A.value i live = (reply, live)
        (∀ c < countAt g, OnRow c (.inl (.inl (.kept (.inl (some c)))))
          (.inl (.inr (.inr (keep g c))))) ∧
        (∀ c ordinal (call : RowSignalRead) (currentGroup : Bool) (route : Route K),
          route.replay = (if currentGroup then ordinal.map rawInputStep
            else (clampedReadRoute ordinal call false).replay) →
          sys.kind route = sys.kind (clampedReadRoute none ⟨0, 0⟩ true) →
          call.place ≤ offset + readRate * slack g →
          ∀ stack : List sys.Frame,
            let i := sys.par ((route, stack), a)
            A.Occurs i → i.forward.context.row = some (row g c) → i.signalRead = call →
            i.clampedEntry = some ⟨ordinal, call⟩ → i.placeReady = true →
            A.value i live = (.inr
              ((ClampedRowDigits.iterate X K b s.ηBits M increment (g + 1)).read
                ordinal call.signal call.place), live)) ∧
        ∀ c ordinal (precision : ℕ), g + 1 = groups M →
          ordinal < compatibleCapacity K 1 0 →
          precision + 24 ≤ offset + readRate * slack g →
          ∀ waiting : List sys.Frame,
            (sys.par ((finalRankRoute false 0, waiting), a)).forward.context.row =
              some (row g c) →
            ∀ input t, t ≤ precision →
              A.Occurs (sys.par ((rowOutputLeafRoute ordinal input t, waiting), a)) →
              let digit := streams.rowOutputOperand pos K (compatibleCapacity K 1 0)
                (pos ordinal) input t
              A.value (sys.par ((rowOutputLeafRoute ordinal input t, waiting), a)) live =
                (.inr digit, live) := by
  intro P read K b sys countAt row slack DAt count endpoint X increment keep streams pos A
    typedMemory visits digits
  subst hp
  set p := s.toParams (F.logSize a)
  have : NeZero q.N := ⟨hN.ne'⟩
  obtain ⟨h0, hE, hb, -, -, Q, hQb, -, hQ⟩ := idealSetup hq hs a
  have hdim : F.dim a ≤ P := by
    simpa [HierarchyBase.size, hierarchyBase] using h0
  have hread (j : ℕ) : read.Agrees Q q.c M (dyadicSlack (groups M) j) :=
    (hQ M).2.mono (dyadicSlack_pos _ j)
  let vertex : ZMod P ↪ ℕ := ⟨ZMod.val, ZMod.val_injective P⟩
  let n := compatibleCapacity K (groups M)
  let Y := ClampedRowDigits.candidateRow X K b s.ηBits M increment
  have hY : Y = { X with keep := Y.keep } := ClampedRowDigits.candidateRow_eq ..
  -- The reads' endpoints are those of the port system.
  have hendpoint (g j : ℕ) :
      (Y.cand n g (CandidateRow.oldLen n g + j)).map vertex = endpoint g j := by
    have hcand : Y.cand n g (CandidateRow.oldLen n g + j) = X.term g j := by
      rw [hY]
      change candPos _ _ (X.term g) _ = _
      simp [candPos]
    have he : endpoint g j = _ := (DAt g j).encodedEndpoint_eq_pos Q h0 hQb p τ σ x
      read.position (hread g).position le_top le_top
    rw [hcand]
    change (Option.map Nat.cast (endpoint g j)).map ZMod.val = _
    rw [he, Option.map_map, Option.map_map]
    congr 1
    funext y
    simp
  -- The retention bits of the generated candidate row are those of the reads.
  have hkeep : keep = Y.keep :=
    encodedKeep_ofTask F a q.N P p read s.ζBits s.ηBits q.c q.margin P p.roof τ σ _ x
  have general := ContributionStack.systemWithNativeOperands_clampedRows_values F p.walk K q.N b
    s.ηBits rounds p widths hw hwidth init hinit depth hN hdepth henv hgroup hkind lookup hlookup
    rate offset readRate groupRate s.ζBits q.margin q.c hlimit hlimitSize hvalue X increment
    vertex ⟨.ofTask τ, ofEnv σ, ⟨M, 0, 0⟩⟩ x.val hwidths
    (fun z => (ZMod.val_lt z).trans_le hbits) (hmodulus ▸ hdim) hroof read hrate hbackRate
    hretentionRate hceiling hexponent
  rw [hmodulus] at general
  dsimp only at general
  intro g hg live hInv hcursor
  obtain ⟨hkept, hread', hfinal⟩ := general
    (fun g _ => (CandidateRow.count_eq Y n g).trans
      (congrArg (CandidateRow.oldLen n g + ·) (congrFun (congrArg CandidateRow.terms hY) g)))
    (fun g _ j _ => (hendpoint g j).symm) (fun _ _ _ _ => rfl)
    (fun g hg y signal => (descriptorDigits_increment Q h0 hQb p τ σ x y signal
      (fun _ => (hQ _).1) hg hq.three_le hq.line hb rfl hE read (hread g)).1)
    A typedMemory
    (fun g hg j hj hk action stack live hInv hcursor occurs hrow haction hresolve => by
      have h := visits g hg j hj hk action stack live hInv hcursor occurs hrow haction
        hresolve
      rw [← hendpoint, Option.elim_map] at h
      exact h)
    (fun g hg c signal y j hj hk hsignal hy t ht u hu stack live hInv hcursor occurs hrow hcall =>
      digits g hg c signal j hj hk hsignal
        (by rw [← hendpoint, Option.isSome_map]; exact Option.isSome_iff_exists.mpr ⟨y, hy⟩)
        t ht u hu stack live hInv hcursor occurs hrow hcall)
    g hg live hInv hcursor
  have hpos : (ClampedRowDigits.iterate X K b s.ηBits M increment (groups M)).position = pos := by
    rw [ClampedRowDigits.iterate_position]
    change Y.pos n (groups M) =
      (encodedCandidateRow F a q.N p τ M σ x read.position keep).pos n (groups M)
    congr 1
    exact CandidateRow.eq_of_data (by rw [hY]; rfl) (by rw [hY]; rfl) hkeep.symm
  refine ⟨fun c hc => by rw [hkeep]; exact hkept c hc, hread', ?_⟩
  intro c ordinal precision hlast hord hplace waiting hrow input t ht occurs
  rw [← hpos]
  exact hfinal c ordinal precision hlast hord hplace waiting hrow input t ht occurs

open ContributionStack Turing.MultiTapeTM Cslib.Catalytic in
/-- **The machine answers the exposure test's row requests with the reads.** Under the
hypotheses of `clampedRows_values_ideal`, let the arithmetic stack's waiting frames replay the
entry of the row of a task `τ` at budget `M` in environment `σ` with port `port`; a row entry lies
in the row's final group. Then the row machine's answers to the requests that the exposure checker
`routedRetainedExposureProc` sends through the ordinal stack (`.inr (.inr route)`) are:

* at a single-group ordinal probe `keepProbe` under a group request `ordinalGroup`, the retention
  bit `encodedKeep` of the reads in the replayed group, or `false` for the empty probe;
* at the arithmetic no-op, the zero digit;
* at the first-signal read `clampedReadRoute (some i) ⟨0, j⟩ true` below the capacity, the digit
  `firstRankOperand` of the reads' streams `encodedStreams` and positions `encodedPos`;
* at the padded rank `finalRankRoute false j`, the digit `finalRankDigits` of the same streams.

The digit places are bounded by the precision `q.precision` of the test. The rate condition
`q.precision + 24 ≤ offset + readRate` is the precision side condition of
`clampedRows_values_ideal` in the final group, whose slack is one; it concerns the machine's rates,
not the constants of the reads. The retention bits `encodedKeep` do not depend on the port. -/
theorem exposureReplies_ideal (hq : q.Valid) (hs : s.Valid concreteParams) (a : α)
    (rounds : ℕ) (widths : α → VertexWidths)
    (hw : ComputableInSpace widths enc encVertexWidths fun a => Nat.log2 (enc a).length)
    (hwidth : (fun a => (widths a).size) ≼ fun a => Nat.log2 (enc a).length)
    (init : α → Context concreteParams.m)
    (hinit : ComputableInSpace init enc encContext fun a => Nat.log2 (enc a).length)
    (depth : ℕ) (hN : 0 < q.N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (init a).ValidEnvironment) (hgroup : ∀ a, (init a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (init a).row, r.task.kind.depth rounds ≤ depth)
    (lookup : (Invocation concreteParams.m concreteParams.K × ℕ × VertexMemory) × α →
      Reply concreteParams.K × ℕ × VertexMemory)
    (hlookup : ComputableInSpace lookup
      (encPair (encReadRegisters concreteParams.m concreteParams.K) enc)
      (encPair (encReply concreteParams.K) encState)
      fun x => (encReadRegisters concreteParams.m concreteParams.K x.1).length +
        Nat.log2 (enc x.2).length)
    (rate offset readRate groupRate : ℕ) {limit : α → ℕ}
    (hlimit : ComputableInSpace limit enc encNat fun a => Nat.log2 (enc a).length)
    (hlimitSize : limit ≼ fun a => Nat.log2 (enc a).length)
    {readValue : (Parameters concreteParams.m concreteParams.K × ℕ × VertexMemory) × α →
      Dig × ℕ × VertexMemory}
    (hvalue : ComputableInSpace readValue
      (encPair (encOperandRegisters concreteParams.m concreteParams.K) enc)
      (encPair encDig encState)
      fun x => (encOperandRegisters concreteParams.m concreteParams.K x.1).length +
        Nat.log2 (enc x.2).length)
    {p : EstimatorParams} (hp : s.toParams (F.logSize a) = p)
    (hmodulus : (init a).modulus = F.modulus s a) (hroof : (init a).roof = p.roof)
    {B digitBits : ℕ} (hwidths : widths a = vertexWidths B digitBits)
    (hbits : F.modulus s a ≤ 2 ^ digitBits)
    (τ : RowTask (F.modulus s a) concreteParams) (M : ℕ) (σ : Environment (F.modulus s a) 3)
    (x : ZMod (F.modulus s a)) (port : ℕ)
    (hrate : readRate + clampedUpdateOverhead concreteParams.m p.walk q.N ≤ groupRate)
    (hbackRate : groupRate ≤ 2 * readRate)
    (hretentionRate : retentionExpressionRate concreteParams.m p.walk q.N (q.c + 4 + q.margin)
      s.ηBits ≤ groupRate)
    (hceiling : offset + groupRate * (M + 1) ≤ rate * ((init a).rowBudget + 1))
    (hexponent : τ.frame.a ≤ limit a)
    (hplace : q.precision + 24 ≤ offset + readRate) :
    let P := F.modulus s a
    let read := F.idealReads q s a
    let K := concreteParams.K
    let b := q.c + 4 + q.margin
    let sys := systemWithNativeOperands
      (ForwardTerminal.system concreteParams.m p.walk K q.N b s.ηBits rounds p enc F widths hw
        hwidth init hinit depth hN hdepth henv hgroup hkind lookup hlookup)
      F p.walk q.N rate p.walk s.ζBits q.margin q.c b s.ηBits limit hlimit hlimitSize readValue
      hvalue
    let countAt := descriptorCandidateCount concreteParams.m p.walk K q.N (groups M)
    let row (g i : ℕ) : Row concreteParams.m := ⟨.ofTask τ, ofEnv σ, ⟨M, g, i⟩⟩
    let slack g := dyadicSlack (groups M) g
    let DAt g j := Desc.ofNat concreteParams.m q.N (slack g) j
    let count g := descCount concreteParams.m p.walk q.N (slack g)
    let endpoint g j := (DAt g j).encodedEndpoint F a p (.ofTask τ) q.N M (slack g) P (ofEnv σ)
      x.val read.position
    let cap := compatibleCapacity K 1 0
    let keep := encodedKeep F a q.N P p read s.ζBits s.ηBits q.c q.margin
      ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩ x.val
    let streams := encodedStreams F a q.N p read s.ζBits s.ηBits q.c q.margin τ M σ x
    let pos := encodedPos F a q.N p s.ζBits s.ηBits q.c q.margin read τ M σ x
    ∀ (A : sys.Meaning a),
      (∀ live : ℕ × VertexMemory, A.Inv live → live.1 = x.val →
        ∃ memory : VertexCatState B digitBits, live.2 = VertexMemory.ofState memory) →
      (∀ g < groups M, ∀ j < count g, (DAt g j).kind ≠ .exact →
        ∀ (action : CandidateEndpointAction) (stack : List sys.Frame) (live : ℕ × VertexMemory),
          let child := sys.par ((.inl (.inl (.visit (.inr j))), stack), a)
          A.Inv live → live.1 = x.val →
          A.Occurs child → child.forward.context.row = some (row g j) →
          child.forward.action = action →
          (∀ v < P, child.forward.resolveEndpoint (init a) p rounds q.N v = some v) →
          let out := (endpoint g j).elim ((false, 0), live.2)
            (fun z => action.runNative (widths a) z live.2)
          A.value child live = (comparisonReply out.1, live.1, out.2)) →
      (∀ g < groups M, ∀ c (signal : Fin 2) j, j < count g →
        (DAt g j).kind ≠ .exact → signal = (DAt g j).kind.signal → (endpoint g j).isSome →
        ∀ t ≤ offset + groupRate * slack g, ∀ u ≤ t + 20,
        ∀ (stack : List sys.Frame) (live : ℕ × VertexMemory),
          let operand := sys.par ((operandRoute t true u, stack), a)
          A.Inv live → live.1 = x.val →
          A.Occurs operand → operand.forward.context.row = some (row g c) →
          operand.call = some ⟨signal, j, t⟩ →
          readValue ((operand, live), a) = ((DAt g j).portDigits F a q.c p (.ofTask τ) q.N M
            (slack g) P (ofEnv σ) x.val read u, live)) →
      ∀ (waiting : List sys.Frame) (live : ℕ × VertexMemory),
        A.Inv live → live.1 = x.val →
        (sys.par ((.inl (.inl (.row .enter)), waiting), a)).context.row =
          some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩) →
        (∀ (address : TerminalFrame.OrdinalRequest) (index : Option ℕ),
          let group := address.replay (row (groups M - 1) port).query
          let child := sys.par ((keepProbe index, (.inl (.inl (.ordinalGroup address)), none) ::
            waiting), a)
          address.lag ≤ groups M - 1 →
          (index.elim True fun i => i < countAt group.producingGroup) →
          A.Occurs child →
          A.value child live =
            (.inl (.inr (.inr (index.elim false (keep group.producingGroup)))), live)) ∧
        (A.Occurs (sys.par ((.inl (.inr none), waiting), a)) →
          A.value (sys.par ((.inl (.inr none), waiting), a)) live = (.inr zeroDig, live)) ∧
        (∀ i < cap, ∀ j ≤ q.precision,
          A.Occurs (sys.par ((clampedReadRoute (some i) ⟨0, j⟩ true, waiting), a)) →
          A.value (sys.par ((clampedReadRoute (some i) ⟨0, j⟩ true, waiting), a)) live =
            (.inr (streams.firstRankOperand pos i j), live)) ∧
        ∀ j ≤ q.precision, A.Occurs (sys.par ((finalRankRoute false j, waiting), a)) →
          A.value (sys.par ((finalRankRoute false j, waiting), a)) live =
            (.inr (streams.finalRankDigits pos K cap j), live) := by
  intro P read K b sys countAt row slack DAt count endpoint cap keep streams pos A
    typedMemory visits digits waiting live hInv hcursor hrow
  have values := clampedRows_values_ideal hq hs a rounds widths hw hwidth init hinit depth hN
    hdepth henv hgroup hkind lookup hlookup rate offset readRate groupRate hlimit hlimitSize hvalue
    hp hmodulus hroof hwidths hbits τ M σ x hrate hbackRate hretentionRate hceiling hexponent A
    typedMemory visits digits
  have hlast : groups M - 1 < groups M := Nat.sub_lt (Nat.succ_pos _) Nat.one_pos
  obtain ⟨-, -, hfinal⟩ := values (groups M - 1) hlast live hInv hcursor
  have hslack : slack (groups M - 1) = 1 := dyadicSlack_last (Nat.log 2 M)
  have hplace' : q.precision + 24 ≤ offset + readRate * slack (groups M - 1) := by
    rw [hslack, Nat.mul_one]
    exact hplace
  have hgroups : groups M - 1 + 1 = groups M := Nat.sub_add_cancel (Nat.succ_pos _)
  have hcap : 0 < cap := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  -- The native operand reader is an instance of the shared evaluator's reader.
  have hoperand := readOperands_inSpace q.N p.walk s.ζBits q.margin rate limit hlimit hlimitSize _
    (exactOrRecursive_inSpace F q.N q.c _ (floorOrSupplied_inSpace b s.ηBits readValue hvalue))
  -- The retention bits do not depend on the row's port.
  have hkeep : keep = encodedKeep F a q.N P p read s.ζBits s.ηBits q.c q.margin
      ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, 0⟩)⟩ x.val := by
    subst hp
    exact (encodedKeep_ofTask F a q.N P _ read s.ζBits s.ηBits q.c q.margin P _ τ σ _ x).trans
      (encodedKeep_ofTask F a q.N P _ read s.ζBits s.ηBits q.c q.margin P _ τ σ ⟨M, _, 0⟩ x).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro address index group child hlag hindex occurs
    exact system_ordinalKeepProbe_value F concreteParams.m p.walk K q.N b s.ηBits rounds p widths
      hw hwidth init hinit depth hN hdepth henv hgroup hkind lookup hlookup (hoperand := hoperand)
      rate
      (row (groups M - 1) port) keep live hlast A hInv
      (fun g hg i hi stack occurs hrow => by
        rw [hkeep]
        exact (values g hg live hInv hcursor).1 i hi stack occurs hrow)
      waiting address index hrow hlag hindex occurs
  · intro occurs
    have idle := system_arithmeticIdle _ (hread := hoperand) p.walk q.N rate a waiting live
    rw [A.value_leaf ((A.kind_eq _ waiting occurs.1).symm.trans idle.1),
      ← A.leaf_eq _ waiting live occurs.1 idle.1 hInv]
    exact idle.2
  · intro i hi j hj occurs
    exact hfinal port i q.precision hgroups hi hplace' waiting hrow .first j hj occurs
  · intro j hj occurs
    exact hfinal port 0 q.precision hgroups hcap hplace' waiting hrow .rank j hj occurs

open Classical SourceTour SourceTour.GuardedMotion.Stack.ActiveTrail ContributionStack
  Turing.MultiTapeTM Cslib.Catalytic in
/-- **The machine's recursive motion reads the positions of the reads at correction rows.** This
is `recursiveMotion_left_eq_cappedPositionRead` with the exposure test computed as the machine
computes it. At each correction row, the machine's exposure checker returns
`SourceTour.retainedExposure` on the retention bits `encodedKeep` and the row data `xs`, `ps` that
the replies of its row machine report (`routedRetainedExposureProc_runsTo`,
`scoredTerminal_exposure_calls`). Those replies are the answers of the row machine of
`clampedRows_values_ideal` at the first-signal reads and the padded rank, on waiting frames that
replay the row's entry. Then the motion returns at the canonical call of every correction task
within the depth bound the position `cappedPositionRead` that the reads store for that call.

The remaining hypotheses concern the machine: its rates (`hrate`, `hbackRate`, `hretentionRate`,
the row ceiling and the precision condition `hplace`), its catalytic memory, its lower-budget
descriptor visits and operand digits, and that the exposure's row requests occur on waiting frames
that replay the row's entry. What this does not show is that the scored stack's history replays
that entry (the stack takes this as `Context.ScopeReplay`). -/
theorem recursiveMotion_left_eq_cappedPositionRead_of_machine (hq : q.Valid)
    (hs : s.Valid concreteParams) (a : α) (depth : ℕ) (hN : 0 < q.N)
    (hdepth : 20 + 8 * concreteParams.k ≤ depth)
    (exposed : Context concreteParams.m → ℕ × Node q.K → Bool)
    (rounds : ℕ) (widths : α → VertexWidths)
    (hw : ComputableInSpace widths enc encVertexWidths fun a => Nat.log2 (enc a).length)
    (hwidth : (fun a => (widths a).size) ≼ fun a => Nat.log2 (enc a).length)
    (init : α → Context concreteParams.m)
    (hinit : ComputableInSpace init enc encContext fun a => Nat.log2 (enc a).length)
    (machineDepth : ℕ) (hmachineDepth : 20 + 8 * rounds ≤ machineDepth)
    (henv : ∀ a, (init a).ValidEnvironment) (hgroup : ∀ a, (init a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (init a).row, r.task.kind.depth rounds ≤ machineDepth)
    (lookup : (Invocation concreteParams.m concreteParams.K × ℕ × VertexMemory) × α →
      Reply concreteParams.K × ℕ × VertexMemory)
    (hlookup : ComputableInSpace lookup
      (encPair (encReadRegisters concreteParams.m concreteParams.K) enc)
      (encPair (encReply concreteParams.K) encState)
      fun x => (encReadRegisters concreteParams.m concreteParams.K x.1).length +
        Nat.log2 (enc x.2).length)
    (rate offset readRate groupRate : ℕ) {limit : α → ℕ}
    (hlimit : ComputableInSpace limit enc encNat fun a => Nat.log2 (enc a).length)
    (hlimitSize : limit ≼ fun a => Nat.log2 (enc a).length)
    {readValue : (Parameters concreteParams.m concreteParams.K × ℕ × VertexMemory) × α →
      Dig × ℕ × VertexMemory}
    (hvalue : ComputableInSpace readValue
      (encPair (encOperandRegisters concreteParams.m concreteParams.K) enc)
      (encPair encDig encState)
      fun x => (encOperandRegisters concreteParams.m concreteParams.K x.1).length +
        Nat.log2 (enc x.2).length)
    (hmodulus : (init a).modulus = F.modulus s a)
    (hroof : (init a).roof = (s.toParams (F.logSize a)).roof)
    {B digitBits : ℕ} (hwidths : widths a = vertexWidths B digitBits)
    (hbits : F.modulus s a ≤ 2 ^ digitBits)
    (hrate : readRate + clampedUpdateOverhead concreteParams.m (s.toParams (F.logSize a)).walk q.N ≤
      groupRate)
    (hbackRate : groupRate ≤ 2 * readRate)
    (hretentionRate : retentionExpressionRate concreteParams.m (s.toParams (F.logSize a)).walk q.N
      (q.c + 4 + q.margin) s.ηBits ≤ groupRate)
    (hplace : q.precision + 24 ≤ offset + readRate) :
    let P := F.modulus s a
    let p := s.toParams (F.logSize a)
    let read := F.idealReads q s a
    let K := concreteParams.K
    let cap := compatibleCapacity K 1 0
    let keep := encodedKeep F a q.N P p read s.ζBits s.ηBits q.c q.margin
    let resolve := keptSelect p.walk K q.N keep
    let accept (root : Context concreteParams.m) := exposedSourceGuard p concreteParams.k q.N root
      (scopedKeptOrdinal p.walk K q.N keep) (exposed root)
    let motion := terminalRecursivePairedRowMotion p concreteParams.k q.N depth F a resolve accept
      hN hdepth fun row => ⟨P, p.roof, some (Row.ofCall row)⟩
    let root (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port : ℕ) :
        Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩
    let sys := systemWithNativeOperands
      (ForwardTerminal.system concreteParams.m p.walk K q.N (q.c + 4 + q.margin) s.ηBits rounds p
        enc F widths hw hwidth init hinit machineDepth hN hmachineDepth henv hgroup hkind lookup
        hlookup)
      F p.walk q.N rate p.walk s.ζBits q.margin q.c (q.c + 4 + q.margin) s.ηBits limit hlimit
      hlimitSize readValue hvalue
    ∀ (A : sys.Meaning a),
    (∀ τ σ M (port : ℕ) (x : ZMod P) k, τ.kind.isCorrection = true →
      τ.kind.depth concreteParams.k ≤ depth →
      let row (g i : ℕ) : Row concreteParams.m := ⟨.ofTask τ, ofEnv σ, ⟨M, g, i⟩⟩
      let slack g := dyadicSlack (groups M) g
      let DAt g j := Desc.ofNat concreteParams.m q.N (slack g) j
      let count g := descCount concreteParams.m p.walk q.N (slack g)
      let endpoint g j := (DAt g j).encodedEndpoint F a p (.ofTask τ) q.N M (slack g) P
        (ofEnv σ) x.val read.position
      offset + groupRate * (M + 1) ≤ rate * ((init a).rowBudget + 1) ∧ τ.frame.a ≤ limit a ∧
      (∀ live : ℕ × VertexMemory, A.Inv live → live.1 = x.val →
        ∃ memory : VertexCatState B digitBits, live.2 = VertexMemory.ofState memory) ∧
      (∀ g < groups M, ∀ j < count g, (DAt g j).kind ≠ .exact →
        ∀ (action : CandidateEndpointAction) (stack : List sys.Frame) (live : ℕ × VertexMemory),
          let child := sys.par ((.inl (.inl (.visit (.inr j))), stack), a)
          A.Inv live → live.1 = x.val →
          A.Occurs child → child.forward.context.row = some (row g j) →
          child.forward.action = action →
          (∀ v < P, child.forward.resolveEndpoint (init a) p rounds q.N v = some v) →
          let out := (endpoint g j).elim ((false, 0), live.2)
            (fun z => action.runNative (widths a) z live.2)
          A.value child live = (comparisonReply out.1, live.1, out.2)) ∧
      (∀ g < groups M, ∀ c (signal : Fin 2) j, j < count g →
        (DAt g j).kind ≠ .exact → signal = (DAt g j).kind.signal → (endpoint g j).isSome →
        ∀ t ≤ offset + groupRate * slack g, ∀ u ≤ t + 20,
        ∀ (stack : List sys.Frame) (live : ℕ × VertexMemory),
          let operand := sys.par ((operandRoute t true u, stack), a)
          A.Inv live → live.1 = x.val →
          A.Occurs operand → operand.forward.context.row = some (row g c) →
          operand.call = some ⟨signal, j, t⟩ →
          readValue ((operand, live), a) = ((DAt g j).portDigits F a q.c p (.ofTask τ) q.N M
            (slack g) P (ofEnv σ) x.val read u, live)) ∧
      ∃ (ι : Type) (xs : RetentionInputDigits ι) (ps : ℕ → Option ι)
        (waiting : List sys.Frame) (live : ℕ × VertexMemory),
        exposed (root τ M σ port) (x.val, k) = retainedExposure concreteParams.m p.walk K q.N
          (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩).query k .correction concreteParams.θ
          (q.c + 4 + q.margin) q.precision (keep (root τ M σ 0) x.val) xs ps ∧
        A.Inv live ∧ live.1 = x.val ∧
        (sys.par ((.inl (.inl (.row .enter)), waiting), a)).context.row =
          some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩) ∧
        (∀ i < cap, ∀ j ≤ q.precision,
          let entry := sys.par ((clampedReadRoute (some i) ⟨0, j⟩ true, waiting), a)
          A.Occurs entry ∧ (A.value entry live).1 = .inr (xs.firstRankOperand ps i j)) ∧
        ∀ j ≤ q.precision,
          let rank := sys.par ((finalRankRoute false j, waiting), a)
          A.Occurs rank ∧ (A.value rank live).1 = .inr (xs.finalRankDigits ps K cap j)) →
    ∀ (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port : Fin q.N)
      (x : ZMod P), τ.kind.isCorrection = true → τ.kind.depth concreteParams.k ≤ depth →
      (motion.left ⟨.ofTask τ, M, ofEnv σ, port.val⟩ x.val).map Prod.snd =
        cappedPositionRead (P := P) F a q.N p s.ζBits s.ηBits q.c q.margin q.precision q.K read
          ⟨.ofTask τ, M, ofEnv σ, port.val⟩ x.val := by
  intro P p read K cap keep resolve accept motion root sys A hmachine
  refine recursiveMotion_left_eq_cappedPositionRead_of_exposureReplies hq hs a depth hN hdepth
    exposed ?_
  intro τ σ M port x k hk hd
  obtain ⟨hceiling, hexponent, typedMemory, visits, digits, ι, xs, ps, waiting, live, hexposed,
    hInv, hcursor, hrow, hfirst, hrank⟩ := hmachine τ σ M port x k hk hd
  have replies := exposureReplies_ideal hq hs a rounds widths hw hwidth init hinit machineDepth hN
    hmachineDepth henv hgroup hkind lookup hlookup rate offset readRate groupRate hlimit
    hlimitSize hvalue rfl hmodulus hroof hwidths hbits τ M σ x port hrate hbackRate
    hretentionRate hceiling hexponent hplace A typedMemory visits digits waiting live hInv hcursor
    hrow
  refine ⟨ι, xs, ps, hexposed, fun i hi j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨occurs, value⟩ := hfirst i hi j hj
    rw [replies.2.2.1 i hi j hj occurs] at value
    exact (Sum.inr.inj value).symm
  · obtain ⟨occurs, value⟩ := hrank j hj
    rw [replies.2.2.2 j hj occurs] at value
    exact (Sum.inr.inj value).symm

end Cslib.Complexity.PairedTimeLayerFamily
