/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedPorts
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetainedHistory
-- Unfolds the private `representatives` and `keep` of `ClampedRowDigits.iterate` to show that it
-- reads only the enumeration of its candidate row.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedRowDigits

/-!
# Capped extension of a port system by one budget

The machine reads a correction row through the capped view `PortSystem.capPos` of its final
candidate positions. The exposure test of that view uses finite prefixes of the first signal
and of the padded rank of the final clamped row, read from the input streams that the
retention digits generate. This file shows that these prefixes approximate the clamped row
within `θ / 10000` at the stream precision, and extends a port system by one budget with the
candidate positions, such that capping its correction rows preserves coverage.

The machine computes candidate endpoints with `Desc.encodedEndpoint` from its own lower position
reads, not from the port system. The candidates, retention bits and streams of the extension are
therefore stated through `encodedCandidateRow`, `encodedKeep` and `encodedStreams`, which use only
the earlier reads. They agree with the port-system versions when those reads agree with it.

## Main definitions

* `digitStreamInputs`: the input streams of a row's final clamped state, generated from the
  earlier reads.
* `encodedCandidateRow`, `encodedKeep`, `encodedStreams`: the candidates, retention bits and
  input streams computed from the earlier reads alone.

## Main results

* `digitStreamInputs_value`: the streams represent the final clamped row and its default.
* `digitStreamInputs_posList`: the final candidate positions list the clamped row, and the
  streams are normalised.
* `digitStreamInputs_approx`: the prefixes read by the exposure test approximate the first
  signal and the padded rank of the clamped row.
* `encodedKeep_ofTask`: the retention bits computed from the reads at a row depend only on its
  task, budget and environment.
* `digitStreamKeep_eq_encodedKeep`, `digitStreamInputs_eq_encodedStreams`,
  `descriptorCandidateRow_pos_eq_encoded`: with agreeing position reads, the port-system
  retention bits, streams and candidate positions are those computed from the reads.
* `PortSystem.exists_capAt_coversRowsAt`: a port system covering below a budget extends by the
  final candidate positions computed from the reads at that budget, and capping the correction
  rows of the extension preserves coverage.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal

open Cslib Cslib.Complexity Cslib.Probability Cslib.RowCompression NormalizedMoments
open Matrix.FourthRootHierarchyParams Cslib.SignedDigitStream Cslib.StreamArithmetic

noncomputable section

variable {α : Type} {enc : α ↪ List Bool} {P N : ℕ} [Fact P.Prime] [NeZero N]
  {F : PairedTimeLayerFamily enc} {a : α} {E : ℕ → Estimates P concreteParams}

open Classical in
/-- The input streams of the final clamped row of a task, generated from the earlier reads:
the coordinate and default streams of `ClampedRowDigits.iterate` after the last group, with
the retention bits of `digitStreamKeep` and clamp exponent `c + 4 + margin`. Without port
coverage below the budget, every stream is zero. -/
@[expose] noncomputable def digitStreamInputs
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N) (p : EstimatorParams)
    (read : DescriptorRead concreteParams.m) (ζBits ηBits c margin : ℕ)
    (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (x : ZMod P) :
    RetentionInputDigits (ZMod P) :=
  if h : ∀ k < M, Q.CoversRowsAt k then
    let final := ClampedRowDigits.iterate
      (descriptorCandidateRow Q p τ M (fun hk => h _ hk) σ x fun _ _ => false)
      concreteParams.K (c + 4 + margin) ηBits M
      (read.incrementDigits F a p τ N M ζBits c margin σ x) (groups M)
    ⟨final.coordinate, final.defaultDigit⟩
  else ⟨fun _ _ _ => zeroDig, fun _ => zeroDig⟩

/-- **The generated streams represent the final clamped row** and its default, in the unit
`2 ^ (c + 7 + margin)` of the last group, when the earlier reads agree with the port system.
The coordinate stream of every endpoint is exact, listed or not. -/
theorem digitStreamInputs_value
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (τ : RowTask P concreteParams) {M ζBits ηBits c margin : ℕ}
    (σ : Environment P 3) (x : ZMod P) (hcover : ∀ {k}, k < M → Q.CoversRowsAt k)
    (hc : 3 ≤ c) (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (E m).Shaped) (read : DescriptorRead concreteParams.m)
    (hread : ∀ j < groups M, read.Agrees Q c M (dyadicSlack (groups M) j)) :
    let s := digitStreamInputs Q p read ζBits ηBits c margin τ M σ x
    let state := taskClampedState p (F.hierarchyBase concreteParams a) E M (c + 4 + margin) τ σ x
    let U : ℝ := 2 ^ (c + 4 + margin + 3)
    (∀ z ν, U * streamVal (fun t => (s.entry z ν t).val) = state.row z ν) ∧
      U * streamVal (fun t => (s.oldDefault t).val) = state.defaultValue := by
  intro s state U
  let X := descriptorCandidateRow Q p τ M hcover σ x fun _ _ => false
  let inc := read.incrementDigits F a p τ N M ζBits c margin σ x
  have hs : s = ⟨(ClampedRowDigits.iterate X concreteParams.K (c + 4 + margin) ηBits M inc
      (groups M)).coordinate, (ClampedRowDigits.iterate X concreteParams.K (c + 4 + margin)
      ηBits M inc (groups M)).defaultDigit⟩ :=
    dite_eq_left fun _ hk => hcover hk
  have hζ0 : 0 < p.ζ := by rw [hζ]; positivity
  have hζ1 : p.ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hΔ k (hk : k < groups M) y ν := abs_taskRowIncrement_le_clampRange
    (B := F.hierarchyBase concreteParams a) (E := E) (p := p) (M := M) hb hζ0.le hζ1 hE
    τ σ x y hk ν
  have hinc k (hk : k < groups M) y ν := (descriptorDigits_increment Q hP hbase p τ σ x y ν
    hcover hk hc hline hb hζ hE read (hread k hk)).2
  obtain ⟨-, -, hdefault, hentry⟩ := ClampedRowDigits.iterate_spec X concreteParams.K _ ηBits M
    inc HierarchyBase.K_pos hΔ hinc (groups M) le_rfl
  have hunit : clampRange (c + 4 + margin) M (groups M - 1) = U := clampRange_last _ M
  rw [hunit] at hdefault hentry
  rw [hs]
  refine ⟨fun z ν => ?_, ?_⟩
  · have h := hentry (Nat.succ_pos _) z ν
    rw [← hη] at h
    exact h
  · rw [← hη] at hdefault
    exact hdefault

/-- A prefix through `precision` of a scaled digit stream is within `6 U / 2 ^ precision` of
its value. -/
private theorem abs_scaled_sub_prefix_le {U θ : ℝ} {precision : ℕ} (hU : 0 ≤ U)
    (hprec : 6 * U ≤ θ * 2 ^ precision) (d : ℕ → Dig) :
    |U * streamVal (fun j => (d j).val) - U * streamPrefix (fun j => (d j).val) precision| ≤
      θ := by
  have h := abs_streamVal_sub_streamPrefix_le (isSignedStream_val d) precision
  rw [← mul_sub, abs_mul, abs_of_nonneg hU]
  have hpow : (0 : ℝ) < 2 ^ precision := by positivity
  calc U * |streamVal (fun j => (d j).val) - streamPrefix (fun j => (d j).val) precision|
      ≤ U * (6 / 2 ^ precision) := mul_le_mul_of_nonneg_left h hU
    _ = 6 * U / 2 ^ precision := by ring
    _ ≤ θ := (div_le_iff₀ hpow).mpr hprec

open Classical in
/-- **The generated streams are valid inputs of the row output digits.** The final candidate
positions list the final clamped row with its nonnegative default, and every generated stream is
normalised. With `digitStreamInputs_value`, these are the premises of the row output and rank
digits. -/
theorem digitStreamInputs_posList
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (τ : RowTask P concreteParams) {M ζBits ηBits c margin : ℕ}
    (modulus roof port : ℕ) (σ : Environment P 3) (x : ZMod P)
    (hcover : ∀ {k}, k < M → Q.CoversRowsAt k)
    (hc : 3 ≤ c) (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (E m).Shaped) (read : DescriptorRead concreteParams.m)
    (hread : ∀ j < groups M, read.Agrees Q c M (dyadicSlack (groups M) j)) :
    let keep := digitStreamKeep Q p read ζBits ηBits c margin
      ⟨modulus, roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩ x.val
    let pos := (descriptorCandidateRow Q p τ M hcover σ x keep).pos
      (compatibleCapacity concreteParams.K (groups M)) (groups M)
    let s := digitStreamInputs Q p read ζBits ηBits c margin τ M σ x
    let state := taskClampedState p (F.hierarchyBase concreteParams a) E M (c + 4 + margin) τ σ x
    PosList {z | τ.frame.Y (copyBase P concreteParams) τ.frame.a σ z} state.defaultValue
        state.row (compatibleCapacity concreteParams.K 1 0) pos ∧ 0 ≤ state.defaultValue ∧
      (∀ z ν, |streamVal (fun t => (s.entry z ν t).val)| ≤ 1) ∧
      |streamVal (fun t => (s.oldDefault t).val)| ≤ 1 := by
  intro keep pos s state
  let U : ℝ := 2 ^ (c + 4 + margin + 3)
  have hU : (0 : ℝ) < U := by positivity
  obtain ⟨hrow, hdefault⟩ := digitStreamInputs_value Q hP hbase p τ σ x hcover hc hline hb hζ hη
    hE read hread
  have htests := descriptorCandidateRow_digitStreamKeep_tests Q hP hbase p τ modulus roof port
    σ x hcover hc hline hb hζ hη hE read hread
  have listed := descriptorCandidateRow_final_posList Q p τ hcover σ x keep _ htests
  have hR (j : ℕ) : 0 ≤ clampRange (c + 4 + margin) M j := by unfold clampRange; positivity
  have dz : 0 ≤ state.defaultValue :=
    clampedIterate_default_nonneg le_rfl fun j _ => hR j
  have norm_of_value (d : ℕ → Dig) (value : ℝ)
      (eq : U * streamVal (fun j => (d j).val) = value) (hv : |value| ≤ U) :
      |streamVal (fun j => (d j).val)| ≤ 1 := by
    rw [← eq, abs_mul, abs_of_pos hU] at hv
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using hv) hU
  have finalGroup : groups M - 1 + 1 = groups M := by
    change Nat.log 2 M + 1 - 1 + 1 = Nat.log 2 M + 1
    omega
  have coordinateBound (z : ZMod P) (ν : Fin 2) : |state.row z ν| ≤ U := by
    dsimp only [state, taskClampedState, clampedState]
    rw [← finalGroup]
    exact (abs_clampedIterate_le ⟨0, 0⟩ _ (hR _) z ν).trans_eq (clampRange_last _ M)
  have defaultBound : state.defaultValue ≤ U := by
    dsimp only [state, taskClampedState, clampedState]
    rw [← finalGroup]
    exact (clampedIterate_default_le ⟨0, 0⟩ _).trans_eq (clampRange_last _ M)
  exact ⟨listed, dz, fun z ν => norm_of_value _ _ (hrow z ν) (coordinateBound z ν),
    norm_of_value _ _ hdefault ((abs_of_nonneg dz).trans_le defaultBound)⟩

open Classical in
/-- **The exposure test reads approximations of the clamped row.** At the stream precision,
the prefixes of the generated first signal and of the final rank, padded with the default, are
within `θ / 10000` of the first signal and padded rank of the final clamped row. The rank reads
the final candidate positions under the retention bits of `digitStreamKeep`. These are the
approximation premises of `PortSystem.coversRowsAt_capAt`. -/
theorem digitStreamInputs_approx
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (τ : RowTask P concreteParams) {M ζBits ηBits c margin : ℕ}
    (modulus roof port : ℕ) (σ : Environment P 3) (x : ZMod P)
    (hcover : ∀ {k}, k < M → Q.CoversRowsAt k)
    (hc : 3 ≤ c) (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (E m).Shaped) (read : DescriptorRead concreteParams.m)
    (hread : ∀ j < groups M, read.Agrees Q c M (dyadicSlack (groups M) j)) {precision : ℕ}
    (hprec : 6 * (2 : ℝ) ^ (c + 4 + margin + 3) ≤ concreteParams.θ / 10000 * 2 ^ precision) :
    let keep := digitStreamKeep Q p read ζBits ηBits c margin
      ⟨modulus, roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩ x.val
    let pos := (descriptorCandidateRow Q p τ M hcover σ x keep).pos
      (compatibleCapacity concreteParams.K (groups M)) (groups M)
    let s := digitStreamInputs Q p read ζBits ηBits c margin τ M σ x
    let state := taskClampedState p (F.hierarchyBase concreteParams a) E M (c + 4 + margin) τ σ x
    let U : ℝ := 2 ^ (c + 4 + margin + 3)
    (∀ y, |state.row y 0 - U * streamPrefix (fun j => (s.entry y 0 j).val) precision| ≤
      concreteParams.θ / 10000) ∧
    |firstRank {z | τ.frame.Y (copyBase P concreteParams) τ.frame.a σ z} concreteParams.K
        state.defaultValue state.row -
      U * streamPrefix (fun j => (s.finalRankDigits pos concreteParams.K
        (compatibleCapacity concreteParams.K 1 0) j).val) precision| ≤
      concreteParams.θ / 10000 := by
  intro keep pos s state U
  have hU : (0 : ℝ) < U := by positivity
  obtain ⟨hrow, hdefault⟩ := digitStreamInputs_value Q hP hbase p τ σ x hcover hc hline hb hζ hη
    hE read hread
  have near := abs_scaled_sub_prefix_le hU.le hprec
  refine ⟨fun y => ?_, ?_⟩
  · rw [← hrow y 0]
    exact near _
  · obtain ⟨listed, dz, hnorm, hzNorm⟩ := digitStreamInputs_posList Q hP hbase p τ modulus roof
      port σ x hcover hc hline hb hζ hη hE read hread
    have rankValue := (s.finalRankDigits_spec (K := concreteParams.K) listed
      (NormalizedRow.rank_pos concreteParams) hU dz hnorm hrow hzNorm hdefault).2
    rw [← rankValue]
    exact near _

section Encoded

/-! ### Candidates from encoded endpoints

The definitions above read the candidate endpoints `descPos Q` of a port system. The machine
computes them by `Desc.encodedEndpoint` from its own lower position reads instead. The versions
below use only these reads, and agree with the port-system versions when the reads agree with
the port system below the budget. -/

/-- A row's candidates enumerated by the encoded endpoints of numbered descriptors, read through
`position`, with the supplied retention test. It carries no mask or increment invariant: only its
enumeration and retention bits are read, by `ClampedRowDigits.iterate` and `CandidateRow.pos`. -/
@[expose] noncomputable def encodedCandidateRow (F : PairedTimeLayerFamily enc) (a : α) (N : ℕ)
    (p : EstimatorParams)
    (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (x : ZMod P)
    (position : RowCallData concreteParams.m → ℕ → Option ℕ) (keep : ℕ → ℕ → Bool) :
    CandidateRow (Finset.univ : Finset (ZMod P)) fun _ _ _ => 0 where
  terms j := descCount concreteParams.m p.walk N (dyadicSlack (groups M) j)
  term j e := ((Desc.ofNat concreteParams.m N (dyadicSlack (groups M) j) e).encodedEndpoint F a p
    (.ofTask τ) N M (dyadicSlack (groups M) j) P (ofEnv σ) x.val position).map Nat.cast
  keep := keep
  mem _ _ _ _ _ := Finset.mem_univ _
  cover _ _ _ := rfl

open Classical in
/-- The retention bits generated from the reads alone: `digitStreamKeep` with the candidates of
`encodedCandidateRow` and no coverage condition. A context without a row or with an invalid
stored frame keeps nothing. -/
@[expose] noncomputable def encodedKeep (F : PairedTimeLayerFamily enc) (a : α) (N P : ℕ)
    [Fact P.Prime] (p : EstimatorParams)
    (read : DescriptorRead concreteParams.m) (ζBits ηBits c margin : ℕ)
    (scope : Context concreteParams.m) (x : ℕ) : ℕ → ℕ → Bool :=
  match scope.row with
  | none => fun _ _ => false
  | some r =>
    let M := r.query.budget
    if h : r.task.frame.source ≠ r.task.frame.terminal ∧ r.task.frame.a ≤ r.task.frame.t then
      let τ : RowTask P concreteParams := r.task.toTask h.1 h.2
      let σ := toEnv P r.environment
      (ClampedRowDigits.candidateRow
        (encodedCandidateRow F a N p τ M σ (x : ZMod P) read.position fun _ _ => false)
        concreteParams.K (c + 4 + margin) ηBits M
        (read.incrementDigits F a p τ N M ζBits c margin σ x)).keep
    else fun _ _ => false

/-- The retention bits `encodedKeep` at a row of a task `τ` are those of the candidate row
`encodedCandidateRow` of `τ` at the row's budget. They do not depend on the row's group or
ordinal, nor on the modulus and roof of the context. -/
theorem encodedKeep_ofTask (F : PairedTimeLayerFamily enc) (a : α) (N P : ℕ) [Fact P.Prime]
    (p : EstimatorParams) (read : DescriptorRead concreteParams.m)
    (ζBits ηBits c margin modulus roof : ℕ) (τ : RowTask P concreteParams) (σ : Environment P 3)
    (query : KeptVisitInput) (x : ZMod P) :
    encodedKeep F a N P p read ζBits ηBits c margin
        ⟨modulus, roof, some ⟨.ofTask τ, ofEnv σ, query⟩⟩ x.val =
      (ClampedRowDigits.candidateRow
        (encodedCandidateRow F a N p τ query.budget σ x read.position fun _ _ => false)
        concreteParams.K (c + 4 + margin) ηBits query.budget
        (read.incrementDigits F a p τ N query.budget ζBits c margin σ x)).keep := by
  have valid : (RowTaskData.ofTask τ).frame.source ≠ (RowTaskData.ofTask τ).frame.terminal ∧
      (RowTaskData.ofTask τ).frame.a ≤ (RowTaskData.ofTask τ).frame.t :=
    ⟨τ.frame.ne, τ.frame.usage_le⟩
  unfold encodedKeep
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true valid)]
  simp only [RowTaskData.toTask_ofTask, toEnv_ofEnv, ZMod.natCast_zmod_val]

/-- The input streams of a row's final clamped state generated from the reads alone:
`digitStreamInputs` with the candidates of `encodedCandidateRow`. -/
@[expose] noncomputable def encodedStreams (F : PairedTimeLayerFamily enc) (a : α) (N : ℕ)
    (p : EstimatorParams)
    (read : DescriptorRead concreteParams.m) (ζBits ηBits c margin : ℕ)
    (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (x : ZMod P) :
    RetentionInputDigits (ZMod P) :=
  let final := ClampedRowDigits.iterate
    (encodedCandidateRow F a N p τ M σ x read.position fun _ _ => false)
    concreteParams.K (c + 4 + margin) ηBits M
    (read.incrementDigits F a p τ N M ζBits c margin σ x) (groups M)
  ⟨final.coordinate, final.defaultDigit⟩

/-- The retained lists of a candidate row are determined by its enumeration and retention bits. -/
private theorem CandidateRow.pos_congr {ι : Type} {s s' : Finset ι}
    {Δ Δ' : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow s Δ) (Y : CandidateRow s' Δ') (n : ℕ → ℕ)
    (hc : X.terms = Y.terms) (ht : X.term = Y.term) (hk : X.keep = Y.keep) :
    X.pos n = Y.pos n := by
  revert hc ht hk
  obtain ⟨terms, term, keep, -, -⟩ := X
  obtain ⟨terms', term', keep', -, -⟩ := Y
  rintro ⟨⟩ ⟨⟩ ⟨⟩
  funext j
  induction j with
  | zero => rfl
  | succ j ih =>
    funext o
    rw [CandidateRow.pos, CandidateRow.pos, ih]

/-- `ClampedRowDigits.iterate` reads only the enumeration of its candidate row. -/
private theorem ClampedRowDigits.iterate_congr {ι : Type} {s s' : Finset ι}
    {Δ Δ' : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow s Δ) (Y : CandidateRow s' Δ')
    (hc : X.terms = Y.terms) (ht : X.term = Y.term) (K b ηBits M : ℕ)
    (increment : ℕ → ι → Fin 2 → ℕ → Dig) :
    ClampedRowDigits.iterate X K b ηBits M increment =
      ClampedRowDigits.iterate Y K b ηBits M increment := by
  revert hc ht
  obtain ⟨terms, term, keep, -, -⟩ := X
  obtain ⟨terms', term', keep', -, -⟩ := Y
  rintro ⟨⟩ ⟨⟩
  funext j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [ClampedRowDigits.iterate, ClampedRowDigits.iterate, ih]
    rfl

/-- The generated retention bits read only the enumeration of the candidate row. -/
private theorem ClampedRowDigits.candidateRow_keep_congr {ι : Type} {s s' : Finset ι}
    {Δ Δ' : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow s Δ) (Y : CandidateRow s' Δ')
    (hc : X.terms = Y.terms) (ht : X.term = Y.term) (K b ηBits M : ℕ)
    (increment : ℕ → ι → Fin 2 → ℕ → Dig) :
    (ClampedRowDigits.candidateRow X K b ηBits M increment).keep =
      (ClampedRowDigits.candidateRow Y K b ηBits M increment).keep := by
  have hiter := ClampedRowDigits.iterate_congr X Y hc ht K b ηBits M increment
  revert hc ht hiter
  obtain ⟨terms, term, keep, -, -⟩ := X
  obtain ⟨terms', term', keep', -, -⟩ := Y
  rintro ⟨⟩ ⟨⟩ hiter
  funext j c
  change ClampedRowDigits.keep _ K b ηBits M increment _ j c =
    ClampedRowDigits.keep _ K b ηBits M increment _ j c
  rw [hiter]
  rfl

/-- **The encoded candidates are the endpoints of the port system** when the position reads
agree with it at every group's slack. Then the enumeration of `encodedCandidateRow` is that of
`descriptorCandidateRow`. -/
theorem encodedCandidateRow_term (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (τ : RowTask P concreteParams) {M : ℕ}
    (hcover : ∀ {k}, k < M → Q.CoversRowsAt k) (σ : Environment P 3) (x : ZMod P)
    (position : RowCallData concreteParams.m → ℕ → Option ℕ) (keep keep' : ℕ → ℕ → Bool)
    (hpos : ∀ j < groups M, Q.PositionReadAgrees M (dyadicSlack (groups M) j) ⊤ position) :
    (encodedCandidateRow F a N p τ M σ x position keep).term =
      (descriptorCandidateRow Q p τ M hcover σ x keep').term := by
  funext j e
  have hlast : dyadicSlack (groups M) j = dyadicSlack (groups M) (min j (groups M - 1)) := by
    unfold dyadicSlack groups
    congr 1
    omega
  have agree : Q.PositionReadAgrees M (dyadicSlack (groups M) j) ⊤ position := by
    rw [hlast]
    exact hpos _ (by unfold groups; omega)
  change Option.map Nat.cast (Desc.encodedEndpoint _ F a p _ N M _ P _ x.val position) =
    descPos Q p τ M σ x j e
  have hid : (Nat.cast ∘ ZMod.val : ZMod P → ZMod P) = id := funext ZMod.natCast_zmod_val
  rw [Desc.encodedEndpoint_eq_pos Q hP hbase _ p τ σ x position agree le_top le_top,
    Option.map_map, hid, Option.map_id]
  rfl

/-- The final candidate positions of the encoded candidates are those of the port system. -/
theorem descriptorCandidateRow_pos_eq_encoded
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (τ : RowTask P concreteParams) {M : ℕ}
    (hcover : ∀ {k}, k < M → Q.CoversRowsAt k) (σ : Environment P 3) (x : ZMod P)
    (position : RowCallData concreteParams.m → ℕ → Option ℕ) (keep : ℕ → ℕ → Bool)
    (hpos : ∀ j < groups M, Q.PositionReadAgrees M (dyadicSlack (groups M) j) ⊤ position)
    (n : ℕ → ℕ) :
    (descriptorCandidateRow Q p τ M hcover σ x keep).pos n =
      (encodedCandidateRow F a N p τ M σ x position keep).pos n :=
  CandidateRow.pos_congr _ _ n rfl
    (encodedCandidateRow_term Q hP hbase p τ hcover σ x position keep keep hpos).symm rfl

open Classical in
/-- **The generated retention bits are computed from the reads alone.** For a row context
whose budget is covered below, and whose position reads agree with the port system at every
group's slack, `digitStreamKeep` equals `encodedKeep`. -/
theorem digitStreamKeep_eq_encodedKeep
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (read : DescriptorRead concreteParams.m) (ζBits ηBits c margin : ℕ)
    (scope : Context concreteParams.m) (x : ℕ)
    (hcover : ∀ r ∈ scope.row, ∀ k < r.query.budget, Q.CoversRowsAt k)
    (hpos : ∀ r ∈ scope.row, ∀ j < groups r.query.budget,
      Q.PositionReadAgrees r.query.budget (dyadicSlack (groups r.query.budget) j) ⊤
        read.position) :
    digitStreamKeep Q p read ζBits ηBits c margin scope x =
      encodedKeep F a N P p read ζBits ηBits c margin scope x := by
  rcases scope with ⟨modulus, roof, _ | r⟩
  · rfl
  have cover := hcover r rfl
  have agree := hpos r rfl
  unfold digitStreamKeep encodedKeep
  dsimp only
  by_cases valid : r.task.frame.source ≠ r.task.frame.terminal ∧ r.task.frame.a ≤ r.task.frame.t
  · rw [dite_eq_left_of_eq_true (eq_true ⟨valid, cover⟩), dite_eq_left_of_eq_true (eq_true valid)]
    let τ : RowTask P concreteParams := r.task.toTask valid.1 valid.2
    let σ := toEnv P r.environment
    let z : ZMod P := x
    exact ClampedRowDigits.candidateRow_keep_congr
      (descriptorCandidateRow Q p τ r.query.budget (fun hk => cover _ hk) σ z fun _ _ => false)
      (encodedCandidateRow F a N p τ r.query.budget σ z read.position fun _ _ => false) rfl
      (encodedCandidateRow_term Q hP hbase p τ (fun hk => cover _ hk) σ z read.position _ _
        agree).symm _ _ _ _ _
  · rw [dite_eq_right_of_eq_false (eq_false fun h => valid h.1),
      dite_eq_right_of_eq_false (eq_false valid)]

open Classical in
/-- **The generated input streams are computed from the reads alone.** Under coverage below the
budget and agreeing position reads at every group's slack, `digitStreamInputs` equals
`encodedStreams`. -/
theorem digitStreamInputs_eq_encodedStreams
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (read : DescriptorRead concreteParams.m) (ζBits ηBits c margin : ℕ)
    (τ : RowTask P concreteParams) {M : ℕ} (σ : Environment P 3) (x : ZMod P)
    (hcover : ∀ {k}, k < M → Q.CoversRowsAt k)
    (hpos : ∀ j < groups M, Q.PositionReadAgrees M (dyadicSlack (groups M) j) ⊤ read.position) :
    digitStreamInputs Q p read ζBits ηBits c margin τ M σ x =
      encodedStreams F a N p read ζBits ηBits c margin τ M σ x := by
  unfold digitStreamInputs encodedStreams
  rw [dite_eq_left_of_eq_true (eq_true fun _ hk => hcover hk), ClampedRowDigits.iterate_congr
    (descriptorCandidateRow Q p τ M (fun hk => hcover hk) σ x fun _ _ => false)
    (encodedCandidateRow F a N p τ M σ x read.position fun _ _ => false) rfl
    (encodedCandidateRow_term Q hP hbase p τ hcover σ x read.position _ _ hpos).symm]

end Encoded

open Classical in
/-- **A capped extension by one budget.** A port system covering below `M`, whose earlier reads
agree with it, extends to `M` by the final candidate positions of each row, cut at the capacity
and the source mask. The positions, their retention bits and the streams of the exposure test are
computed from the reads alone (`encodedCandidateRow`, `encodedKeep`, `encodedStreams`). The
extension covers the rows of budget `M`, and so does the extension with its correction rows at
`M` replaced by their capped view `PortSystem.capAt`, with column cap `K ≥ colCap - 1` and the
stream prefixes at `precision` as approximations of the first signal and padded rank. -/
theorem PortSystem.exists_capAt_coversRowsAt (p : EstimatorParams) (e₀ : ZMod P → ℝ)
    (Q : PortSystem (F.hierarchyBase concreteParams a)
      (estimates p (F.hierarchyBase concreteParams a) e₀) N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    {M ζBits ηBits c margin precision K : ℕ} (hcover : ∀ {k}, k < M → Q.CoversRowsAt k)
    (hcapN : compatibleCapacity concreteParams.K 1 0 ≤ N)
    (hc : 3 ≤ c) (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hθ : concreteParams.θ + 64 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (estimates p (F.hierarchyBase concreteParams a) e₀ m).Shaped)
    (read : DescriptorRead concreteParams.m)
    (hread : ∀ j < groups M, read.Agrees Q c M (dyadicSlack (groups M) j))
    (hprec : 6 * (2 : ℝ) ^ (c + 4 + margin + 3) ≤ concreteParams.θ / 10000 * 2 ^ precision)
    (hK : colCap concreteParams ≤ K + 1) :
    let B := F.hierarchyBase concreteParams a
    let E := estimates p B e₀
    let b := c + 4 + margin
    let cap := compatibleCapacity concreteParams.K 1 0
    let keep (τ : RowTask P concreteParams) (σ : Environment P 3) :=
      encodedKeep F a N P p read ζBits ηBits c margin
        ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, 0⟩)⟩
    let pos (τ : RowTask P concreteParams) (σ : Environment P 3) (x : ZMod P) :=
      (encodedCandidateRow F a N p τ M σ x read.position (keep τ σ x.val)).pos
        (compatibleCapacity concreteParams.K (groups M)) (groups M)
    let streams (τ : RowTask P concreteParams) (σ : Environment P 3) (x : ZMod P) :=
      encodedStreams F a N p read ζBits ηBits c margin τ M σ x
    let U : ℝ := 2 ^ (b + 3)
    let entry (τ : RowTask P concreteParams) (σ : Environment P 3) (x z : ZMod P) :=
      U * streamPrefix (fun j => ((streams τ σ x).entry z 0 j).val) precision
    let rank (τ : RowTask P concreteParams) (σ : Environment P 3) (x : ZMod P) :=
      U * streamPrefix (fun j =>
        ((streams τ σ x).finalRankDigits (pos τ σ x) concreteParams.K cap j).val) precision
    (∀ τ σ x y, taskTable p B E M τ (taskFn p τ) σ x y =
      taskClamped p B E M b τ (taskFn p τ) σ x y) →
    ∃ Q' : PortSystem B E N, Q'.base = Q.base ∧ (∀ m < M, ∀ τ, Q'.pos τ m = Q.pos τ m) ∧
      (∀ τ σ x i, Q'.pos τ M σ x i =
        if τ.frame.X (copyBase P concreteParams) σ x ∧ i.val < cap then pos τ σ x i.val
        else none) ∧
      Q'.CoversRowsAt M ∧ (Q'.capAt M K entry rank).CoversRowsAt M := by
  intro B E b cap keep pos streams U entry rank htable
  have hζ0 : 0 < p.ζ := by rw [hζ]; positivity
  have hζ1 : p.ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have agree (j : ℕ) (hj : j < groups M) := (hread j hj).position
  let owner (τ : RowTask P concreteParams) (σ : Environment P 3) : Context concreteParams.m :=
    ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, 0⟩)⟩
  have hkeep (τ : RowTask P concreteParams) (σ : Environment P 3) (x : ℕ) :
      digitStreamKeep Q p read ζBits ηBits c margin (owner τ σ) x = keep τ σ x :=
    digitStreamKeep_eq_encodedKeep Q hP hbase p read ζBits ηBits c margin (owner τ σ) x
      (fun _ hr => by cases hr; exact fun _ hk => hcover hk) (fun _ hr => by cases hr; exact agree)
  have hpos (τ : RowTask P concreteParams) (σ : Environment P 3) (x : ZMod P) :
      (descriptorCandidateRow Q p τ M hcover σ x
        (digitStreamKeep Q p read ζBits ηBits c margin (owner τ σ) x.val)).pos
        (compatibleCapacity concreteParams.K (groups M)) (groups M) = pos τ σ x := by
    rw [hkeep, descriptorCandidateRow_pos_eq_encoded Q hP hbase p τ hcover σ x read.position _
      agree]
  have hstreams (τ : RowTask P concreteParams) (σ : Environment P 3) (x : ZMod P) :
      digitStreamInputs Q p read ζBits ηBits c margin τ M σ x = streams τ σ x :=
    digitStreamInputs_eq_encodedStreams Q hP hbase p read ζBits ηBits c margin τ σ x hcover agree
  obtain ⟨Q', hbase', hsame, hcov, hports⟩ := PortSystem.exists_at_of_retained p e₀ Q hcover
    hcapN b hζ0 (fun τ σ x =>
      digitStreamKeep Q p read ζBits ηBits c margin (owner τ σ) x.val) htable
    (fun τ σ x _ => descriptorCandidateRow_digitStreamKeep_tests Q hP hbase p τ P p.roof 0 σ x
      hcover hc hline hb hζ hη hE read hread)
  have approx (τ : RowTask P concreteParams) (σ : Environment P 3) (x : ZMod P) := by
    have h := digitStreamInputs_approx Q hP hbase p τ P p.roof 0 σ x hcover hc hline hb hζ hη hE
      read hread hprec
    dsimp only at h
    rw [hpos, hstreams] at h
    exact h
  refine ⟨Q', hbase', hsame, fun τ σ x i => (hports τ σ x i).trans (by rw [hpos]), hcov, ?_⟩
  exact PortSystem.coversRowsAt_capAt p b hθ hζ0 hζ1 hE (fun τ σ _ => htable τ σ)
    (fun τ σ _ x _ y => (approx τ σ x).1 y) (fun τ σ _ x _ => (approx τ σ x).2) hK hcov

end

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal
