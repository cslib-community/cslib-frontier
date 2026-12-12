/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedPorts
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetainedHistory

/-!
# Capped extension of a port system by one budget

The machine reads a correction row through the capped view `PortSystem.capPos` of its final
candidate positions. The exposure test of that view uses finite prefixes of the first signal
and of the padded rank of the final clamped row, read from the input streams that the
retention digits generate. This file shows that these prefixes approximate the clamped row
within `θ / 10000` at the stream precision, and extends a port system by one budget with the
candidate positions, such that capping its correction rows preserves coverage.

## Main definitions

* `digitStreamInputs`: the input streams of a row's final clamped state, generated from the
  earlier reads.

## Main results

* `digitStreamInputs_value`: the streams represent the final clamped row and its default.
* `digitStreamInputs_approx`: the prefixes read by the exposure test approximate the first
  signal and the padded rank of the clamped row.
* `PortSystem.exists_capAt_coversRowsAt`: a port system covering below a budget extends by its
  final candidate positions at that budget, and capping the correction rows of the extension
  preserves coverage.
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
  · have htests := descriptorCandidateRow_digitStreamKeep_tests Q hP hbase p τ modulus roof port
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
    have rankValue := (s.finalRankDigits_spec (K := concreteParams.K) listed
      (NormalizedRow.rank_pos concreteParams) hU dz
      (fun z ν => norm_of_value _ _ (hrow z ν) (coordinateBound z ν)) hrow
      (norm_of_value _ _ hdefault ((abs_of_nonneg dz).trans_le defaultBound)) hdefault).2
    rw [← rankValue]
    exact near _

open Classical in
/-- **A capped extension by one budget.** A port system covering below `M`, whose earlier reads
agree with it, extends to `M` by the final candidate positions of each row under the retention
bits of `digitStreamKeep`, cut at the capacity and the source mask. The extension covers the
rows of budget `M`, and so does the extension with its correction rows at `M` replaced by their
capped view `PortSystem.capAt`, with column cap `K ≥ colCap - 1` and the stream prefixes at
`precision` as approximations of the first signal and padded rank. -/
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
      digitStreamKeep Q p read ζBits ηBits c margin
        ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, 0⟩)⟩
    let pos (τ : RowTask P concreteParams) (σ : Environment P 3) (x : ZMod P) :=
      (descriptorCandidateRow Q p τ M hcover σ x (keep τ σ x.val)).pos
        (compatibleCapacity concreteParams.K (groups M)) (groups M)
    let streams (τ : RowTask P concreteParams) (σ : Environment P 3) (x : ZMod P) :=
      digitStreamInputs Q p read ζBits ηBits c margin τ M σ x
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
  obtain ⟨Q', hbase', hsame, hcov, hports⟩ := PortSystem.exists_at_of_retained p e₀ Q hcover
    hcapN b hζ0 (fun τ σ x => keep τ σ x.val) htable
    (fun τ σ x _ => descriptorCandidateRow_digitStreamKeep_tests Q hP hbase p τ P p.roof 0 σ x
      hcover hc hline hb hζ hη hE read hread)
  have approx (τ : RowTask P concreteParams) (σ : Environment P 3) (x : ZMod P) :=
    digitStreamInputs_approx Q hP hbase p τ P p.roof 0 σ x hcover hc hline hb hζ hη hE read hread
      hprec
  refine ⟨Q', hbase', hsame, hports, hcov, ?_⟩
  exact PortSystem.coversRowsAt_capAt p b hθ hζ0 hζ1 hE (fun τ σ _ => htable τ σ)
    (fun τ σ _ x _ y => (approx τ σ x).1 y) (fun τ σ _ x _ => (approx τ σ x).2) hK hcov

end

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal
