/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedVectors
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Decision
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.BasePorts
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Induction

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
logarithmic space.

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
  let B := F.hierarchyBase concreteParams a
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
  let Q₀ : PortSystem B (estimates p B (F.fieldReward P a)) q.N :=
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
  obtain ⟨Q, hQb, -, hQ⟩ := PortSystem.exists_cappedPos_readAgrees F a q.N p s.ζBits s.ηBits
    q.c q.margin Q₀ h0 (fun _ _ => rfl) hq.capacity hq.ports hq.three_le hq.line hb hθc rfl rfl
    hE hq.precision hq.columns
    (by linarith [hq.entry, le_max_right (entryCap concreteParams) 16]) hq.rounds hq.entry hq.atom
    (fun _ τ σ x y => taskTable_eq_taskClamped_of_le hcap hζ0 hζ1 hE τ σ x y)
    (F.rewardDigits a) (F.streamVal_rewardDigits a)
  have hlt := (three_quarters_startEstimate (F := F) hs a).1
  have hx : ((F.startCopy concreteParams a : ℕ) : ZMod P).val = F.startCopy concreteParams a :=
    ZMod.val_cast_of_lt hlt
  have h := cappedVecRead_value F a q.N p s.ζBits s.ηBits q.c q.margin Q h0
    (fun x i => by rw [hQb]) (fun k _ => (hQ k).1) hq.three_le hq.line hb hθc rfl rfl hE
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

end Cslib.Complexity.PairedTimeLayerFamily
