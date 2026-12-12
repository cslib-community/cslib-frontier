/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ColumnGateDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DetectorLineDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetainedScoreProc
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowOutputStack
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorSpace
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ExactMoveSpace
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RecursiveVisit

/-!
# Retained histories and score buckets

A successful lookup in the final retained list identifies the descriptor that first
supplied the position. Its natural-number endpoint, evaluated using agreeing lower
port lookups, is the endpoint of the retained entry. The lookups need to agree, and to return
retained positions, only at calls that store a canonical task and environment whose kind depth
is within a bound, as a replaying machine guarantees. The guarded column tour
uses these histories to count distinct sources in a positive score bucket, for any exposure
class whose test admits every nonzero score (`nativeRetainedBucketCount_eq_card`), in
particular for detector scores (`nativeDetectorBucketCount_eq_card`). The count reads the lower
motion only below the row's clock (`SourceTour.nativeRetainedBucketCount_congr_below`), so the
row's own ports may be its uncapped retained positions even where the motion caps them.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal

open Cslib Cslib.Complexity Cslib.Probability Cslib.RowCompression NormalizedMoments
open Turing.MultiTapeTM Matrix.FourthRootHierarchyParams ContributionStack
open Cslib.SignedDigitStream Cslib.StreamArithmetic Finset

noncomputable section

variable {α : Type} {enc : α ↪ List Bool} {P N K : ℕ} [Fact P.Prime] [NeZero N]
  {F : PairedTimeLayerFamily enc} {a : α} {E : ℕ → Estimates P concreteParams}

private theorem descriptorFinalAddress
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (p : EstimatorParams) (τ : RowTask P concreteParams) (M b : ℕ)
    (σ : Environment P 3) (x : ZMod P) (ordinal : ℕ)
    (hcover : ∀ {k}, k < M → Q.CoversRowsAt k) (keep : ℕ → ℕ → Bool) :
    let X := descriptorCandidateRow Q p τ M hcover σ x keep
    let n := compatibleCapacity concreteParams.K (groups M)
    let j := groups M - 1
    let value := X.pos n (groups M) ordinal
    let address := TerminalFrame.resolveKept concreteParams.m p.walk concreteParams.K N M keep
      j ordinal
    (∀ k < groups M, X.Tests n (fun _ => concreteParams.K)
      (dyadicFloor p.η (groups M)) (clampRange b M) k) →
    value = address.bind (fun f => X.term (j - f.groupLag) f.descriptor) ∧
      value.isSome = address.isSome := by
  intro X n j value address htests
  have hgroups : 0 < groups M := Nat.succ_pos _
  have hj : j < groups M := by dsimp only [j]; omega
  have hlast : j + 1 = groups M := by dsimp only [j]; omega
  have hrep k (hk : k ≤ j) c (hc : c < X.count n k) (hkeep : X.keep k c = true) :
      IsRep (X.cand n k) c := by
    obtain ⟨z, hz, _⟩ := (htests k (hk.trans_lt hj)).sound c hc hkeep
    by_contra hn
    simp [CandidateRow.repPos, hn] at hz
  have h := TerminalFrame.resolveKept_term concreteParams.m p.walk concreteParams.K N M X
    (j := j) (fun _ _ => rfl) hrep ordinal
  rw [hlast] at h
  exact h

/-- The selected descriptor at its original producing group has endpoint `y` exactly
when the final retained lookup returns `y`. This uses the encoded exact or recursive visit
and preserves holes in the retained list. -/
theorem retainedLookup_eq_some_iff_descriptor
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (τ : RowTask P concreteParams) (M b : ℕ)
    (σ : Environment P 3) (x y : ZMod P) (ordinal : ℕ)
    (hcover : ∀ {k}, k < M → Q.CoversRowsAt k)
    (keep : ℕ → ℕ → Bool) (lookup : RowCallData concreteParams.m → ℕ → Option ℕ) {depth : ℕ∞}
    (hlookup : ∀ j < groups M, Q.PositionReadAgrees M (dyadicSlack (groups M) j) depth lookup)
    (hroom : ((20 + 8 * concreteParams.k : ℕ) : ℕ∞) ≤ depth)
    (hkind : (τ.kind.depth concreteParams.k : ℕ∞) ≤ depth) :
    let q := (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, ordinal⟩).query
    let X := descriptorCandidateRow Q p τ M hcover σ x keep
    let n := compatibleCapacity concreteParams.K (groups M)
    (∀ j < groups M, X.Tests n (fun _ => concreteParams.K)
      (dyadicFloor p.η (groups M)) (clampRange b M) j) →
    (X.pos n (groups M) ordinal = some y ↔
    ∃ f ∈ TerminalFrame.candidates concreteParams.m p.walk N q,
      TerminalFrame.resolveKept concreteParams.m p.walk concreteParams.K N M keep
        q.producingGroup ordinal = some f ∧
      let d := f.slack q
      let D := Desc.ofNat concreteParams.m N d f.descriptor
      if D.kind = .exact then
        ∃ port, D.exactVisit F a p (.ofTask τ) N M d P (ofEnv σ) x.val = (some port, y.val)
      else D.recursiveVisit p (.ofTask τ) concreteParams.k N M d P (ofEnv σ) lookup x.val =
        some y.val) := by
  intro q X n htests
  let j := groups M - 1
  have hj : j < groups M := by
    have hg : 0 < groups M := Nat.succ_pos _
    dsimp only [j]
    omega
  have hselected := (descriptorFinalAddress Q p τ M b σ x ordinal hcover keep htests).1
  change X.pos n (groups M) ordinal = _ at hselected
  have endpoint (f : TerminalFrame) :
      let d := f.slack q
      let D := Desc.ofNat concreteParams.m N d f.descriptor
      X.term (j - f.groupLag) f.descriptor = some y ↔
        if D.kind = .exact then
          ∃ port, D.exactVisit F a p (.ofTask τ) N M d P (ofEnv σ) x.val = (some port, y.val)
        else D.recursiveVisit p (.ofTask τ) concreteParams.k N M d P (ofEnv σ) lookup x.val =
          some y.val := by
    intro d D
    have hreads : Q.PositionReadAgrees M d depth lookup :=
      hlookup (j - f.groupLag) ((Nat.sub_le _ _).trans_lt hj)
    have agree := D.encodedEndpoint_eq_pos Q hP hbase p τ σ x lookup hreads hroom hkind
    change D.pos Q p τ M d σ x = some y ↔ _
    have spec := D.encodedEndpoint_eq_some_iff (F := F) (a := a) p (.ofTask τ) N M d P (ofEnv σ)
      x.val y.val lookup
    rw [← spec, agree, ← Option.map_some]
    exact (Option.map_injective (ZMod.val_injective P)).eq_iff.symm
  rw [hselected, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨f, selected, hterm⟩
    exact ⟨f, TerminalFrame.resolveKept_mem_candidates concreteParams.m p.walk
      concreteParams.K N keep selected, selected, (endpoint f).mp hterm⟩
  · rintro ⟨f, _, selected, hvisit⟩
    exact ⟨f, selected, (endpoint f).mpr hvisit⟩

private theorem sourceFits_of_prelude {m : ℕ} (D : Desc m) (p : EstimatorParams)
    (task : RowTaskData m) (M d P : ℕ) (σ : EnvData 3) (x : ℕ) {visit : DescVisitData}
    (found : D.visitPrelude p task M d P σ x = some visit) :
    task.frame.sourceFits P m visit.word σ x = true :=
  (Option.filter_eq_some_iff.mp found).2

private theorem resolvesOrigin_sourceFits {m K : ℕ} (p : EstimatorParams) (rounds N : ℕ)
    (left : RowCallData m → ℕ → Option (Fin K × ℕ))
    (select : Context m → ℕ → Option TerminalFrame)
    {parent : Context m} {row : Row m} {x u v port : ℕ} {origin : ExactOrigin}
    (hrow : parent.row = some row) (hsize : F.dim a ≤ parent.modulus)
    (found : ResolvesOrigin F a p rounds N left select parent x origin u v port) :
    x < parent.modulus ∧
      ∃ word, row.task.frame.sourceFits parent.modulus m word row.environment x = true := by
  have owner_eq (f : TerminalFrame) {owner : Context m}
      (valid : f.owner p N parent = some owner) :
      owner = {parent with row := some (f.ownerRow row)} := by
    simp only [TerminalFrame.owner, hrow, bind, Option.bind_some] at valid
    split at valid
    · exact (Option.some.inj valid).symm
    · cases valid
  cases found with
  | exact selected step =>
    rename_i f
    cases valid : f.owner p N parent with
    | none => simp [ExactOrigin.move, ExactOrigin.context, TerminalFrame.replay, valid] at step
    | some owner =>
      have ownerEq := owner_eq f valid
      subst owner
      let r := f.ownerRow row
      let D := Desc.ofNat m N r.slack r.query.ordinal
      have move : D.exactVisit F a {p with roof := parent.roof} row.task N row.query.budget
          r.slack parent.modulus row.environment x = (some port, v) := by
        simpa [ExactOrigin.move, ExactOrigin.context, TerminalFrame.replay, valid, r, D,
          TerminalFrame.ownerRow] using step
      have edge := D.exactVisit_outPort F a _ _ _ _ _ _ _ _ move
      refine ⟨(F.bounds_of_outPortNat_eq_some a edge).1.trans_le hsize, ?_⟩
      cases pre : D.visitPrelude {p with roof := parent.roof} row.task row.query.budget
          r.slack parent.modulus row.environment x with
      | none => simp [Desc.exactVisit, pre] at move
      | some visit => exact ⟨visit.word, sourceFits_of_prelude D _ _ _ _ _ _ _ pre⟩
  | child selected read entry child =>
    rename_i f call y token inner
    cases valid : f.owner p N parent with
    | none => simp [TerminalFrame.sourceEntry, TerminalFrame.sourceOwner, read, valid] at entry
    | some owner =>
      have ownerEq := owner_eq f valid
      subst owner
      let r := f.ownerRow row
      let D := Desc.ofNat m N r.slack r.query.ordinal
      have enter : (D.sourceEntry {p with roof := parent.roof} row.task rounds N row.query.budget
          r.slack parent.modulus row.environment left x).isSome = true := by
        simpa [TerminalFrame.sourceEntry, TerminalFrame.sourceOwner, read, valid, r, D,
          TerminalFrame.ownerRow] using congrArg Option.isSome entry
      have fieldRange : x < parent.modulus := by
        by_contra outside
        unfold Desc.sourceEntry at enter
        split at enter
        · cases chosen : D.productLeftCall {p with roof := parent.roof} row.task rounds N
              row.query.budget r.slack parent.modulus row.environment with
          | none => simp [chosen] at enter
          | some leftCall =>
            simp [chosen, Desc.pairedSourcePass, outside] at enter
        · simp [Desc.directSourceEntry, outside] at enter
      refine ⟨fieldRange, ?_⟩
      cases pre : D.visitPrelude {p with roof := parent.roof} row.task row.query.budget
          r.slack parent.modulus row.environment x with
      | none =>
        have reject : (D.sourceEntry {p with roof := parent.roof} row.task rounds N row.query.budget
            r.slack parent.modulus row.environment left x) = none := by
          unfold Desc.sourceEntry
          split
          · cases D.productLeftCall {p with roof := parent.roof} row.task rounds N row.query.budget
                r.slack parent.modulus row.environment with
            | none => rfl
            | some leftCall =>
              cases left leftCall x <;> simp [Desc.pairedSourcePass, Desc.productVisitSource, pre]
          · cases kind : D.kind <;>
              simp [Desc.directSourceEntry, Desc.copyVisitEntry, Desc.singleVisitCall, kind, pre]
        simp [reject] at enter
      | some visit => exact ⟨visit.word, sourceFits_of_prelude D _ _ _ _ _ _ _ pre⟩

section DigitStreamKeep

open Classical in
/-- The retention bits generated by the canonical digit streams for a scoped row at a
cursor. The stored task and environment are read over `ZMod P`, and the bits are those of
`ClampedRowDigits.candidateRow` in `PortSystem.exists_at_of_digitStreams`, with clamp
exponent `c + 4 + margin`. A context without a row, with an invalid stored frame or without
port coverage below its budget keeps nothing. Only the row's task, environment and budget
are used: its modulus and ordinal are ignored. -/
@[expose] noncomputable def digitStreamKeep
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N) (p : EstimatorParams)
    (read : DescriptorRead concreteParams.m) (ζBits ηBits c margin : ℕ)
    (scope : Context concreteParams.m) (x : ℕ) : ℕ → ℕ → Bool :=
  match scope.row with
  | none => fun _ _ => false
  | some r =>
    let M := r.query.budget
    if h : (r.task.frame.source ≠ r.task.frame.terminal ∧ r.task.frame.a ≤ r.task.frame.t) ∧
        ∀ k < M, Q.CoversRowsAt k then
      let τ : RowTask P concreteParams := r.task.toTask h.1.1 h.1.2
      let σ := toEnv P r.environment
      (ClampedRowDigits.candidateRow
        (descriptorCandidateRow Q p τ M (fun hk => h.2 _ hk) σ (x : ZMod P) fun _ _ => false)
        concreteParams.K (c + 4 + margin) ηBits M
        (read.incrementDigits F a p τ N M ζBits c margin σ x)).keep
    else fun _ _ => false

/-- The generated retention bits do not depend on the row's selected ordinal. -/
theorem digitStreamKeep_withOrdinal
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N) (p : EstimatorParams)
    (read : DescriptorRead concreteParams.m) (ζBits ηBits c margin : ℕ)
    (scope : Context concreteParams.m) (ordinal : ℕ) :
    digitStreamKeep Q p read ζBits ηBits c margin (scope.withOrdinal ordinal) =
      digitStreamKeep Q p read ζBits ηBits c margin scope := by
  rcases scope with ⟨_, _, _ | _⟩ <;> rfl

open Classical in
/-- At a typed row entry, the generated retention bits are those of the canonical
candidate row of `PortSystem.exists_at_of_digitStreams`. -/
theorem digitStreamKeep_ofCall
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N) (p : EstimatorParams)
    (read : DescriptorRead concreteParams.m) (ζBits ηBits c margin modulus roof : ℕ)
    (τ : RowTask P concreteParams) (M port : ℕ) (σ : Environment P 3) (x : ZMod P)
    (hcover : ∀ {k}, k < M → Q.CoversRowsAt k) :
    digitStreamKeep Q p read ζBits ηBits c margin
        ⟨modulus, roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩ x.val =
      (ClampedRowDigits.candidateRow
        (descriptorCandidateRow Q p τ M hcover σ x fun _ _ => false)
        concreteParams.K (c + 4 + margin) ηBits M
        (read.incrementDigits F a p τ N M ζBits c margin σ x)).keep := by
  have valid : ((RowTaskData.ofTask τ).frame.source ≠ (RowTaskData.ofTask τ).frame.terminal ∧
      (RowTaskData.ofTask τ).frame.a ≤ (RowTaskData.ofTask τ).frame.t) ∧
      ∀ k < M, Q.CoversRowsAt k := ⟨⟨τ.frame.ne, τ.frame.usage_le⟩, fun _ hk => hcover hk⟩
  let generated (τ : RowTask P concreteParams) (σ : Environment P 3) (x : ZMod P) :=
    (ClampedRowDigits.candidateRow
      (descriptorCandidateRow Q p τ M hcover σ x fun _ _ => false)
      concreteParams.K (c + 4 + margin) ηBits M
      (read.incrementDigits F a p τ N M ζBits c margin σ x)).keep
  change dite _ _ _ = generated τ σ x
  split
  · change generated ((RowTaskData.ofTask τ).toTask _ _) (toEnv P (ofEnv σ))
      ((x.val : ℕ) : ZMod P) = generated τ σ x
    rw [RowTaskData.toTask_ofTask, toEnv_ofEnv, ZMod.natCast_zmod_val]
  · exact absurd valid ‹_›

open Classical in
/-- The generated retention bits pass every group's buffered test when the earlier reads agree
with the port system at each group's slack. This is the test premise of the retained-lookup
bridge for the owner of a typed row call. -/
theorem descriptorCandidateRow_digitStreamKeep_tests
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
    ∀ j < groups M, (descriptorCandidateRow Q p τ M hcover σ x keep).Tests
      (compatibleCapacity concreteParams.K (groups M)) (fun _ => concreteParams.K)
      (dyadicFloor p.η (groups M)) (clampRange (c + 4 + margin) M) j := by
  intro keep j hj
  let X := descriptorCandidateRow Q p τ M hcover σ x fun _ _ => false
  let inc := read.incrementDigits F a p τ N M ζBits c margin σ x
  have hζ0 : 0 < p.ζ := by rw [hζ]; positivity
  have hζ1 : p.ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hrow : descriptorCandidateRow Q p τ M hcover σ x keep =
      ClampedRowDigits.candidateRow X concreteParams.K (c + 4 + margin) ηBits M inc := by
    rw [show keep = _ from digitStreamKeep_ofCall Q p read ζBits ηBits c margin modulus roof
      τ M port σ x hcover]
    exact (ClampedRowDigits.candidateRow_eq X concreteParams.K _ ηBits M inc).symm
  rw [hrow, hη]
  have hΔ k (hk : k < groups M) y ν := abs_taskRowIncrement_le_clampRange
    (B := F.hierarchyBase concreteParams a) (E := E) (p := p) (M := M) hb hζ0.le hζ1 hE
    τ σ x y hk ν
  have hinc k (hk : k < groups M) y ν := (descriptorDigits_increment Q hP hbase p τ σ x y ν
    hcover hk hc hline hb hζ hE read (hread k hk)).2
  exact (ClampedRowDigits.iterate_spec X concreteParams.K _ ηBits M inc
    HierarchyBase.K_pos hΔ hinc (groups M) le_rfl).1 j hj

omit [Fact P.Prime] in
/-- Only the first-stage bin task has lines of exact entries. -/
private theorem bin_of_exact_mem_lineSet {n pad k : ℕ} {τ : RowTask P concreteParams}
    (h : .exact k ∈ lineSet n pad τ) : τ.kind = .bin ∧ τ.stage = 0 := by
  obtain ⟨_, l, κ, _⟩ := τ
  cases κ <;> cases l <;> simp only [lineSet, mem_insert, mem_union, mem_image] at h <;>
    first | exact ⟨rfl, rfl⟩ | (split_ifs at h <;> simp at h) | simp at h

open Classical in
/-- **Exact descriptors are never retained outside the first-stage bin task.** At a typed
row call whose task is not the bin task of stage zero, every address that the retention
bits of `digitStreamKeep` resolve names a recursive descriptor. An exact descriptor names
a line of exact entries, which only that task has, so it has no endpoint and fails the
representative test of every retention decision.

Correction tasks (`RowKind.corr`, `RowKind.pilotCorr`) satisfy the hypothesis. The root
of a terminal contour over such a row therefore never takes the exact-selection edge,
which skips the outer exposure guard
(`GuardedMotion.Stack.ActiveTrail.terminalGraph_marks_accept`). -/
theorem digitStreamKeep_resolveKept_recursive
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N) (p : EstimatorParams)
    (read : DescriptorRead concreteParams.m) (ζBits ηBits c margin modulus roof : ℕ)
    (τ : RowTask P concreteParams) (M port : ℕ) (σ : Environment P 3)
    (hcover : ∀ {k}, k < M → Q.CoversRowsAt k) (hτ : ¬ (τ.kind = .bin ∧ τ.stage = 0))
    (x j o : ℕ) {f : TerminalFrame}
    (h : TerminalFrame.resolveKept concreteParams.m p.walk concreteParams.K N M
      (digitStreamKeep Q p read ζBits ηBits c margin
        ⟨modulus, roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩ x) j o = some f) :
    (DescriptorTerminal.kindAt concreteParams.m f.descriptor).isSome = true := by
  let z : ZMod P := x
  have cursor : digitStreamKeep Q p read ζBits ηBits c margin
      ⟨modulus, roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩ x =
      digitStreamKeep Q p read ζBits ηBits c margin
        ⟨modulus, roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩ z.val := by
    unfold digitStreamKeep
    rw [ZMod.natCast_zmod_val]
  rw [cursor, digitStreamKeep_ofCall Q p read ζBits ηBits c margin modulus roof τ M port σ z
    hcover] at h
  let X := descriptorCandidateRow Q p τ M hcover σ z fun _ _ => false
  let Y := ClampedRowDigits.candidateRow X concreteParams.K (c + 4 + margin) ηBits M
    (read.incrementDigits F a p τ N M ζBits c margin σ z)
  have same := ClampedRowDigits.candidateRow_eq X concreteParams.K (c + 4 + margin) ηBits M
    (read.incrementDigits F a p τ N M ζBits c margin σ z)
  obtain ⟨value, some⟩ := TerminalFrame.resolveKept_term concreteParams.m p.walk
    concreteParams.K N M Y (j := j) (fun k _ => congrArg (fun Z => Z.terms k) same)
    (fun k _ c _ => ClampedRowDigits.candidateRow_keep_isRep X concreteParams.K _ ηBits M _ k c)
    o
  change (Y.pos _ (j + 1) o).isSome = (TerminalFrame.resolveKept concreteParams.m p.walk
    concreteParams.K N M Y.keep j o).isSome at some
  change Y.pos _ (j + 1) o = (TerminalFrame.resolveKept concreteParams.m p.walk
    concreteParams.K N M Y.keep j o).bind _ at value
  rw [h, Option.isSome_some] at some
  rw [h, Option.bind_some] at value
  rw [value] at some
  let d := dyadicSlack (groups M) (j - f.groupLag)
  let D := Desc.ofNat concreteParams.m N d f.descriptor
  have endpoint : (D.pos Q p τ M d σ z).isSome = true := by
    rwa [congrArg (fun Z => Z.term (j - f.groupLag) f.descriptor) same] at some
  rw [DescriptorTerminal.kindAt_eq concreteParams.m N d, Option.isSome_iff_ne_none]
  intro exact
  have exactKind : D.kind = .exact :=
    (DescriptorTerminal.kindAt_eq_none_iff concreteParams.m N d f.descriptor).mp
      ((DescriptorTerminal.kindAt_eq concreteParams.m N d f.descriptor).trans exact)
  unfold Desc.pos at endpoint
  split_ifs at endpoint with admissible
  · have fits := admissible.1.kind_fits
    rw [DescKind.Fits, exactKind] at fits
    exact hτ (bin_of_exact_mem_lineSet fits.1)
  · simp at endpoint

end DigitStreamKeep

open Classical in
/-- The final candidate positions list the clamped row of a source, and streams that represent
the clamped row in the unit `2 ^ (b + 3)` are normalized. -/
private theorem clampedStreams (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (p : EstimatorParams) (τ : RowTask P concreteParams) (M b : ℕ)
    (hcover : ∀ {k}, k < M → Q.CoversRowsAt k) (σ : Environment P 3) (x : ZMod P)
    (keep : ℕ → ℕ → Bool) (streams : RetentionInputDigits (ZMod P)) :
    let X := descriptorCandidateRow Q p τ M hcover σ x keep
    let n := compatibleCapacity concreteParams.K (groups M)
    let state := taskClampedState p (F.hierarchyBase concreteParams a) E M b τ σ x
    let terminals : Finset (ZMod P) := {z | τ.frame.Y (copyBase P concreteParams) τ.frame.a σ z}
    let U : ℝ := 2 ^ (b + 3)
    (∀ j < groups M, X.Tests n (fun _ => concreteParams.K) (dyadicFloor p.η (groups M))
      (clampRange b M) j) →
    (∀ z ν, U * streamVal (fun j => (streams.entry z ν j).val) = state.row z ν) →
    U * streamVal (fun j => (streams.oldDefault j).val) = state.defaultValue →
    PosList terminals state.defaultValue state.row (compatibleCapacity concreteParams.K 1 0)
        (X.pos n (groups M)) ∧
      0 ≤ state.defaultValue ∧
      (∀ z ν, |streamVal (fun j => (streams.entry z ν j).val)| ≤ 1) ∧
      |streamVal (fun j => (streams.oldDefault j).val)| ≤ 1 := by
  intro X n state terminals U htests hrow hdefault
  have scalePos : 0 < U := by dsimp [U]; positivity
  have rangeNonneg (j : ℕ) : 0 ≤ clampRange b M j := by unfold clampRange; positivity
  have finalGroup : groups M - 1 + 1 = groups M := by
    change Nat.log 2 M + 1 - 1 + 1 = Nat.log 2 M + 1
    omega
  have listed := descriptorCandidateRow_final_posList Q p τ hcover σ x keep b htests
  have dz : 0 ≤ state.defaultValue :=
    clampedIterate_default_nonneg le_rfl (fun j _ => rangeNonneg j)
  have coordinateBound (z : ZMod P) (ν : Fin 2) : |state.row z ν| ≤ U := by
    dsimp only [state, taskClampedState, clampedState]
    rw [← finalGroup]
    exact (abs_clampedIterate_le ⟨0, 0⟩ _ (rangeNonneg _) z ν).trans_eq (clampRange_last b M)
  have defaultBound : state.defaultValue ≤ U := by
    dsimp only [state, taskClampedState, clampedState]
    rw [← finalGroup]
    exact (clampedIterate_default_le ⟨0, 0⟩ _).trans_eq (clampRange_last b M)
  have norm_of_value (read : ℕ → Dig) (value : ℝ)
      (eq : U * streamVal (fun j => (read j).val) = value) (hv : |value| ≤ U) :
      |streamVal (fun j => (read j).val)| ≤ 1 := by
    rw [← eq, abs_mul, abs_of_pos scalePos] at hv
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using hv) scalePos
  exact ⟨listed, dz, fun z ν => norm_of_value _ _ (hrow z ν) (coordinateBound z ν),
    norm_of_value _ _ hdefault ((abs_of_nonneg dz).trans_le defaultBound)⟩

section RetainedLookup

variable (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
  (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
  (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
  (p : EstimatorParams) (b bound : ℕ) (hcover : ∀ m < bound, Q.CoversRowsAt m)
  (keep : Context concreteParams.m → ℕ → ℕ → ℕ → Bool)
  (lookup : RowCallData concreteParams.m → ℕ → Option ℕ)
  (left : RowCallData concreteParams.m → ℕ → Option (Fin K × ℕ))
  (hleft : ∀ row x, (left row x).map Prod.snd = lookup row x)
  (depth : ℕ∞) (hroom : ((20 + 8 * concreteParams.k : ℕ) : ℕ∞) ≤ depth)
  (hlookup : ∀ M ≤ bound, ∀ j < groups M,
    Q.PositionReadAgrees M (dyadicSlack (groups M) j) depth lookup)
  (hrows : ∀ (τ : RowTask P concreteParams) (σ : Environment P 3) (M port x y : ℕ)
    (hM : M ≤ bound), (τ.kind.depth concreteParams.k : ℕ∞) ≤ depth →
    lookup ⟨.ofTask τ, M, ofEnv σ, port⟩ x = some y →
      ∃ z w : ZMod P, x = z.val ∧ y = w.val ∧
        let owner : Context concreteParams.m :=
          ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩
        let X := descriptorCandidateRow Q p τ M (fun {k} hk => hcover k (hk.trans_le hM)) σ z
          (keep owner z.val)
        let n := compatibleCapacity concreteParams.K (groups M)
        (∀ j < groups M, X.Tests n (fun _ => concreteParams.K)
          (dyadicFloor p.η (groups M)) (clampRange b M) j) ∧
        X.pos n (groups M) port = some w)

include Q hP hbase b hcover hleft hroom hlookup hrows

/-- If successful encoded reads at canonical calls within the depth bound return positions of
the retained lists, a successful read at such a call reconstructs an exact origin whose checked
terminal returns reach its position. The lower read must agree with the same mathematical port
system, including missing ports. Calls storing a non-canonical task or environment, or a task
deeper than the bound, are never needed: the reconstruction descends only through children of
canonical calls, which are canonical and stay within the bound. -/
theorem exists_resolvesOrigin_of_retainedLookup
    (τ : RowTask P concreteParams) (σ : Environment P 3) (M port : ℕ) (hM : M ≤ bound)
    (hkind : (τ.kind.depth concreteParams.k : ℕ∞) ≤ depth)
    {x y : ℕ} (h : lookup ⟨.ofTask τ, M, ofEnv σ, port⟩ x = some y) :
    let call : RowCallData concreteParams.m := ⟨.ofTask τ, M, ofEnv σ, port⟩
    let owner : Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall call)⟩
    let select (parent : Context concreteParams.m) (source : ℕ) :=
      parent.query.bind fun q => TerminalFrame.resolveKept concreteParams.m p.walk
        concreteParams.K N q.budget (keep parent source) q.producingGroup q.ordinal
    ∃ (o : ExactOrigin) (u v port : ℕ),
      ResolvesOrigin F a p concreteParams.k N left select owner x o u v port ∧
      TerminalFrame.completionEndpoint p concreteParams.k N owner o.stack v = some y := by
  intro call owner select
  classical
  -- Restrict the reads to canonical calls within the depth bound.
  let good (c : RowCallData concreteParams.m) : Prop :=
    ∃ (τ' : RowTask P concreteParams) (σ' : Environment P 3), c.task = .ofTask τ' ∧
      c.environment = ofEnv σ' ∧ (τ'.kind.depth concreteParams.k : ℕ∞) ≤ depth
  let lookup' (c : RowCallData concreteParams.m) (s : ℕ) : Option ℕ :=
    if good c then lookup c s else none
  let left' (c : RowCallData concreteParams.m) (s : ℕ) : Option (Fin K × ℕ) :=
    if good c then left c s else none
  have hleft' (c : RowCallData concreteParams.m) (s : ℕ) :
      (left' c s).map Prod.snd = lookup' c s := by
    by_cases hc : good c
    · simp only [left', lookup', ite_eq_left hc, hleft]
    · simp only [left', lookup', ite_eq_right hc, Option.map_none]
  have hle (c : RowCallData concreteParams.m) (s : ℕ) (r : Fin K × ℕ)
      (hr : left' c s = some r) : left c s = some r := by
    by_cases hc : good c
    · simpa only [left', ite_eq_left hc] using hr
    · simp only [left', ite_eq_right hc, reduceCtorEq] at hr
  have hagree (M' : ℕ) (hM' : M' ≤ bound) (j : ℕ) (hj : j < groups M') :
      Q.PositionReadAgrees M' (dyadicSlack (groups M') j) depth lookup' := by
    intro task clock env q z hd hclock
    have hc : good ⟨.ofTask task, clock, ofEnv env, q.val⟩ := ⟨task, env, rfl, rfl, hd⟩
    simp only [lookup', ite_eq_left hc]
    exact hlookup M' hM' j hj task clock env q z hd hclock
  have hcall : lookup' call x = some y := by
    simp only [lookup', ite_eq_left (show good call from ⟨τ, σ, rfl, rfl, hkind⟩)]
    exact h
  let base : Context concreteParams.m := ⟨P, p.roof, none⟩
  refine (fun H => ?_) (exists_resolvesOrigin_of_lookup p concreteParams.k N F a
    base lookup' left' select hleft' bound ?_ call hM hcall)
  · obtain ⟨o, u, v, q, horigin, hend⟩ := H
    exact ⟨o, u, v, q, ResolvesOrigin.mono_left F a p concreteParams.k N left' select hle horigin,
      hend⟩
  rintro ⟨task, M', env, ord⟩ source target hM' hsuccess
  by_cases hc : good ⟨task, M', env, ord⟩
  swap
  · simp only [lookup', ite_eq_right hc, reduceCtorEq] at hsuccess
  simp only [lookup', ite_eq_left hc] at hsuccess
  obtain ⟨τ', σ', htask, henv, hd⟩ := hc
  obtain rfl : task = .ofTask τ' := htask
  obtain rfl : env = ofEnv σ' := henv
  obtain ⟨z, w, rfl, rfl, htests, hpos⟩ := hrows τ' σ' M' ord source target hM' hd hsuccess
  let parent : Context concreteParams.m :=
    ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ', M', ofEnv σ', ord⟩)⟩
  obtain ⟨f, hf, hselected, hvisit⟩ :=
    (retainedLookup_eq_some_iff_descriptor Q hP hbase p τ' M' b σ' z w ord
      (fun {k} hk => hcover k (hk.trans_le hM')) (keep parent z.val) lookup' (hagree M' hM')
      hroom hd htests).mp hpos
  refine ⟨z.val_lt, w.val_lt, f, hf, ?_, ?_⟩
  · have hq : parent.query = some (Row.ofCall ⟨.ofTask τ', M', ofEnv σ', ord⟩).query :=
      Context.query_of_row rfl
    change select parent z.val = some f
    simp only [select, hq, Option.bind_some]
    exact hselected
  · exact hvisit

/-- A successful lookup at a canonical call within the depth bound of an agreeing retained list
determines exactly one completion mark for the source and retained ordinal. Every lookup
contributing to the same column can use one common root ordinal for the traversal. -/
theorem existsUnique_complete_mark_of_retainedLookup
    (back : RowCallData concreteParams.m → Fin K → ℕ → Option ℕ)
    (inverse : ∀ row x y i, left row x = some (i, y) ↔ back row i y = some x)
    (τ : RowTask P concreteParams) (σ : Environment P 3) (M port : ℕ) (hM : M ≤ bound)
    (hkind : (τ.kind.depth concreteParams.k : ℕ∞) ≤ depth)
    {x y : ℕ} (h : lookup ⟨.ofTask τ, M, ofEnv σ, port⟩ x = some y) (columnOrdinal : ℕ)
    (forward : Bool) :
    let call : RowCallData concreteParams.m := ⟨.ofTask τ, M, ofEnv σ, port⟩
    let owner : Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall call)⟩
    let q := (Row.ofCall call).query
    let ordinal := SourceTour.scopedKeptOrdinal p.walk concreteParams.K N keep
    let root := owner.withOrdinal columnOrdinal
    let g := SourceTour.retainedGraph p concreteParams.k N root left back F a ordinal
    ∃! k : SourceTour.Node K,
      (x, k) ∈ g.marks forward (2 * TerminalFrame.stackClock p concreteParams.k N root [] + 3)
        (y, .motion (.complete [])) ∧
      SourceTour.retainedAddress k = TerminalFrame.resolveKept concreteParams.m p.walk
        concreteParams.K N q.budget (keep owner x) q.producingGroup q.ordinal := by
  intro call owner q ordinal root g
  dsimp only [g, root]
  rw [SourceTour.retainedGraph_withOrdinal, TerminalFrame.stackClock_nil_withOrdinal]
  have hq : owner.query = some q := Context.query_of_row rfl
  have horigin := exists_resolvesOrigin_of_retainedLookup Q hP hbase p b bound hcover keep lookup
    left hleft depth hroom hlookup hrows τ σ M port hM hkind h
  have hmark := (SourceTour.existsUnique_complete_mark_iff p concreteParams.k N owner left back
    F a inverse concreteParams.K keep x y forward).mp horigin
  simpa only [hq, Option.bind_some] using hmark

/-- A completion mark at the selected address of an agreeing retained list reaches the
endpoint returned by that lookup. A selected address cannot represent a hole. -/
theorem retainedLookup_eq_of_complete_mark
    (back : RowCallData concreteParams.m → Fin K → ℕ → Option ℕ)
    (inverse : ∀ row x y i, left row x = some (i, y) ↔ back row i y = some x)
    (τ : RowTask P concreteParams) (σ : Environment P 3) (M port : ℕ) (hM : M ≤ bound)
    (hkind : (τ.kind.depth concreteParams.k : ℕ∞) ≤ depth)
    (x : ZMod P) (y columnOrdinal : ℕ) (forward : Bool) (k : SourceTour.Node K)
    (f : TerminalFrame) :
    let call : RowCallData concreteParams.m := ⟨.ofTask τ, M, ofEnv σ, port⟩
    let owner : Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall call)⟩
    let q := (Row.ofCall call).query
    let root := owner.withOrdinal columnOrdinal
    let X := descriptorCandidateRow Q p τ M (fun {j} hj => hcover j (hj.trans_le hM)) σ x
      (keep owner x.val)
    let n := compatibleCapacity concreteParams.K (groups M)
    let ordinal := SourceTour.scopedKeptOrdinal p.walk concreteParams.K N keep
    let g := SourceTour.retainedGraph p concreteParams.k N root left back F a ordinal
    (∀ j < groups M, X.Tests n (fun _ => concreteParams.K)
      (dyadicFloor p.η (groups M)) (clampRange b M) j) →
    lookup call x.val = (X.pos n (groups M) port).map ZMod.val →
    TerminalFrame.resolveKept concreteParams.m p.walk concreteParams.K N q.budget
      (keep owner x.val) q.producingGroup port = some f →
    SourceTour.retainedAddress k = some f →
    (x.val, k) ∈ g.marks forward (2 * TerminalFrame.stackClock p concreteParams.k N root [] + 3)
      (y, .motion (.complete [])) → lookup call x.val = some y := by
  intro call owner q root X n ordinal g htest hlookup' hf hk hm
  have h := (descriptorFinalAddress Q p τ M b σ x port (fun {j} hj => hcover j (hj.trans_le hM))
    (keep owner x.val) htest).2
  change (X.pos n (groups M) port).isSome = _ at h
  rw [show TerminalFrame.resolveKept concreteParams.m p.walk concreteParams.K N M
    (keep owner x.val) (groups M - 1) port = some f from hf, Option.isSome_some] at h
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
  have hval : lookup call x.val = some z.val := by rw [hlookup', hz, Option.map_some]
  obtain ⟨l, ⟨hl, hla⟩, _⟩ := existsUnique_complete_mark_of_retainedLookup Q hP hbase p b bound
    hcover keep lookup left hleft depth hroom hlookup hrows back inverse τ σ M port hM hkind hval
    columnOrdinal forward
  have hq : owner.query = some q := Context.query_of_row rfl
  dsimp only [g, root] at hm hl
  simp only [SourceTour.retainedGraph_withOrdinal, TerminalFrame.stackClock_nil_withOrdinal]
    at hm hl
  have hf' : TerminalFrame.resolveKept concreteParams.m p.walk concreteParams.K N q.budget
      (keep owner x.val) q.producingGroup q.ordinal = some f := hf
  have he := SourceTour.eq_complete_marks_of_selectedAddress p concreteParams.k N owner
    left back F a inverse concreteParams.K keep forward hm
    (by simpa only [hq, Option.bind_some, hf'] using hk) hl
    (by simpa only [hq, Option.bind_some] using hla)
  exact hval.trans (congrArg (fun r : ℕ × SourceTour.Node K => some r.1) he.symm)

open Classical in
/-- **A retained score tour counts the sources in a positive bucket.** The tour of the row
`τ` at budget `M` starts from the final candidate positions of the row, not from the lower
motion, and keeps the marks that pass the exposure test of the access class `classify`. If
every source with a nonzero score `read x` at the target `y` passes that test, and every kept
mark reads the digits of its source's score, the tour finds each source of a positive bucket
exactly once. Reads through `T + 4` determine every bucket through precision `T`.
With `bound = M`, the coverage premise concerns only earlier budgets. The lookups are needed
only at canonical calls up to the kind-depth bound `depth`, which must admit the task. -/
theorem nativeRetainedBucketCount_eq_card
    (back : RowCallData concreteParams.m → Fin K → ℕ → Option ℕ)
    (inverse : ∀ row x y i, left row x = some (i, y) ↔ back row i y = some x)
    (τ : RowTask P concreteParams) (M : ℕ) (hM : M ≤ bound)
    (hkind : (τ.kind.depth concreteParams.k : ℕ∞) ≤ depth) (σ : Environment P 3) (y : ZMod P)
    (streams : ZMod P → RetentionInputDigits (ZMod P)) (precision T : ℕ)
    (classify : RowAccessClass) (read : ZMod P → ℕ → Dig)
    (readPort : SourceTour.Node K → ℕ → ℕ → Dig)
    (exposed : ℕ × SourceTour.Node K → Bool) :
    let call (i : ℕ) : RowCallData concreteParams.m := ⟨.ofTask τ, M, ofEnv σ, i⟩
    let owner (i : ℕ) : Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall (call i))⟩
    let root := owner 0
    let n := compatibleCapacity concreteParams.K (groups M)
    let cap := compatibleCapacity concreteParams.K 1 0
    let X (x : ZMod P) := descriptorCandidateRow Q p τ M
      (fun {j} hj => hcover j (hj.trans_le hM)) σ x (keep root x.val)
    let pos (x : ZMod P) := (X x).pos n (groups M)
    let sources : Finset (ZMod P) := {x | τ.frame.X (copyBase P concreteParams) σ x}
    let terminals : Finset (ZMod P) := {z | τ.frame.Y (copyBase P concreteParams) τ.frame.a σ z}
    let U : ℝ := 2 ^ (b + 3)
    let ordinal := SourceTour.scopedKeptOrdinal p.walk concreteParams.K N keep
    let g := SourceTour.retainedGraph p concreteParams.k N root left back F a ordinal
    let height := 2 * TerminalFrame.stackClock p concreteParams.k N root [] + 3
    let state (x : ZMod P) := taskClampedState p (F.hierarchyBase concreteParams a) E M b τ σ x
    (∀ (s : ℕ) (i : Fin cap), keep (owner i.val) s = keep root s) →
    (∀ x ∈ sources, ∀ j < groups M, (X x).Tests n (fun _ => concreteParams.K)
      (dyadicFloor p.η (groups M)) (clampRange b M) j) →
    (∀ x ∈ sources, ∀ i : Fin cap, lookup (call i.val) x.val = (pos x i.val).map ZMod.val) →
    (∀ read : ℕ → Dig,
      |U * streamVal (fun j => (read j).val) -
        U * streamPrefix (fun j => (read j).val) precision| ≤ concreteParams.θ / 10000) →
    (∀ x ∈ sources, ∀ z ν, U * streamVal (fun j => ((streams x).entry z ν j).val) =
      (state x).row z ν) →
    (∀ x ∈ sources, U * streamVal (fun j => ((streams x).oldDefault j).val) =
      (state x).defaultValue) →
    (∀ s k, (s, k) ∈ g.marks true height (y.val, .motion (.complete [])) →
      exposed (s, k) = SourceTour.retainedExposure concreteParams.m p.walk concreteParams.K N
        (Row.ofCall (call 0)).query k classify concreteParams.θ b precision
        (keep root s) (streams (s : ZMod P)) (pos (s : ZMod P))) →
    (∀ x ∈ sources, streamVal (fun j => (read x j).val) ≠ 0 → ∀ v r : ℝ,
      |(state x).row y 0 - v| ≤ concreteParams.θ / 10000 →
      |firstRank terminals concreteParams.K (state x).defaultValue (state x).row - r| ≤
        concreteParams.θ / 10000 →
      classify.Admits concreteParams.θ v r) →
    (∀ x ∈ sources, ∀ k (i : ℕ),
      (x.val, k) ∈ g.marks true height (y.val, .motion (.complete [])) →
      exposed (x.val, k) = true →
      SourceTour.retainedOrdinal concreteParams.m p.walk concreteParams.K N
        (Row.ofCall (call 0)).query k (keep root x.val) = some i →
      pos x i = some y → ∀ j ≤ T + 4, readPort k x.val j = read x j) →
    ∀ t ≤ T, ∀ word, 0 < word →
      SourceTour.nativeRetainedBucketCount F a p concreteParams.k N root left back readPort
        ordinal exposed y.val t word =
        (sources.filter fun x => scoreWord (read x) t = word).card := by
  intro call owner root n cap X pos sources terminals U ordinal g height state hstable htests
    hpositions hprecision hrow hdefault hexposed hadmits hdigit
  let entry (x z : ZMod P) := U * streamPrefix (fun j => ((streams x).entry z 0 j).val) precision
  let rank (x : ZMod P) := U * streamPrefix
    (fun j => ((streams x).finalRankDigits (pos x) concreteParams.K cap j).val) precision
  have entryNear (x : ZMod P) (hx : x ∈ sources) :
      |(state x).row y 0 - entry x y| ≤ concreteParams.θ / 10000 := by
    rw [← hrow x hx y 0]
    exact hprecision _
  have rankNear (x : ZMod P) (hx : x ∈ sources) :
      |firstRank terminals concreteParams.K (state x).defaultValue (state x).row - rank x|
        ≤ concreteParams.θ / 10000 := by
    obtain ⟨listed, dz, normEntry, normDefault⟩ := clampedStreams Q p τ M b
      (fun {j} hj => hcover j (hj.trans_le hM)) σ x (keep root x.val) (streams x)
      (htests x hx) (hrow x hx) (hdefault x hx)
    have rankValue := ((streams x).finalRankDigits_spec (K := concreteParams.K)
      listed (NormalizedRow.rank_pos concreteParams) (by positivity) dz normEntry (hrow x hx)
      normDefault (hdefault x hx)).2
    rw [← rankValue]
    exact hprecision _
  have admits (x : ZMod P) (hx : x ∈ sources)
      (nonzero : streamVal (fun j => (read x j).val) ≠ 0) :
      classify.Admits concreteParams.θ (entry x y) (rank x) :=
    hadmits x hx nonzero _ _ (entryNear x hx) (rankNear x hx)
  intro t ht word hword
  let address (x : ZMod P) (i : Fin cap) :=
    TerminalFrame.resolveKept concreteParams.m p.walk concreteParams.K N M
      (keep root x.val) (groups M - 1) i.val
  let selects (x : ZMod P) (i : Fin cap) (k : SourceTour.Node K) :=
    ∃ f, address x i = some f ∧ SourceTour.retainedAddress k = some f
  let sink := SourceTour.Node.motion (K := K) (TerminalTour.Node.complete [])
  let guarded := g.guardMarks exposed
  let start (x : ZMod P) (i : Fin cap) (k : SourceTour.Node K) :=
    (x.val, k) ∈ guarded.marks true height (y.val, sink) ∧ selects x i k
  have hsound := SourceTour.retainedGraph_sound p concreteParams.k N root
    left back F a inverse ordinal
  have hbelow := SourceTour.retainedGraph_complete_below p concreteParams.k N root
    left back F a ordinal y.val
  have hroot (i : ℕ) :
      (⟨P, p.roof, some (Row.ofCall (call i))⟩ : Context concreteParams.m).withOrdinal 0 =
        root := Context.withOrdinal_ofCall P p.roof (call i) 0
  have htarget : SourceTour.Legal p concreteParams.k N F.dIn root sink :=
    SourceTour.legal_complete_nil p concreteParams.k N F.dIn root
  have guardSound : guarded.Sound (SourceTour.Legal p concreteParams.k N F.dIn root)
      (fun _ => True) := hsound.guardSteps g _
  have guardBelow : guarded.Below height (y.val, sink) := hbelow.guardSteps g _
  have rootUnmarked : g.mark sink = false :=
    SourceTour.retainedGraph_mark_complete p concreteParams.k N root left back F a ordinal []
  have target_of_selected (x : ZMod P) (hx : x ∈ sources) (i : Fin cap)
      (k : SourceTour.Node K) (hm : (x.val, k) ∈ g.marks true height (y.val, sink))
      (selection : selects x i k) : pos x i.val = some y := by
    obtain ⟨f, hf, hk⟩ := selection
    have hs := hstable x.val i
    have htest' : ∀ j < groups M,
        (descriptorCandidateRow Q p τ M (fun {v} hv => hcover v (hv.trans_le hM)) σ x
          (keep (owner i.val) x.val)).Tests n (fun _ => concreteParams.K)
          (dyadicFloor p.η (groups M)) (clampRange b M) j := by
      simpa only [hs] using htests x hx
    have hpos' : lookup (call i.val) x.val =
        ((descriptorCandidateRow Q p τ M (fun {v} hv => hcover v (hv.trans_le hM)) σ x
          (keep (owner i.val) x.val)).pos n (groups M) i.val).map ZMod.val := by
      simpa only [hs] using hpositions x hx i
    have hf' : TerminalFrame.resolveKept concreteParams.m p.walk concreteParams.K N M
        (keep (owner i.val) x.val) (groups M - 1) i.val = some f := by
      simpa only [hs] using hf
    have hresult := retainedLookup_eq_of_complete_mark Q hP hbase p b bound hcover keep lookup
      left hleft depth hroom hlookup hrows back inverse τ σ M i.val hM hkind x y.val 0 true k f
      htest' hpos' hf' hk
      (by
        dsimp only [g, height] at hm
        rw [← hroot i.val] at hm
        exact hm)
    exact (Option.map_injective (ZMod.val_injective P)) ((hpositions x hx i).symm.trans hresult)
  have group : (Row.ofCall (call 0)).query.producingGroup <
      groups (Row.ofCall (call 0)).query.budget := by
    change groups M - 1 < groups M
    exact Nat.sub_lt (Nat.succ_pos _) (by decide)
  have selected_iff (x : ZMod P) (i : Fin cap) (k : SourceTour.Node K) :
      selects x i k ↔ SourceTour.retainedOrdinal concreteParams.m p.walk concreteParams.K N
        (Row.ofCall (call 0)).query k (keep root x.val) = some i.val := by
    constructor
    · rintro ⟨f, choose, named⟩
      exact (SourceTour.retainedOrdinal_eq_some_iff concreteParams.m p.walk concreteParams.K N
        _ k _ i.val group named).mpr choose
    · intro chosen
      have recover := chosen
      unfold SourceTour.retainedOrdinal at recover
      obtain ⟨f, named, _⟩ := Option.bind_eq_some_iff.mp recover
      exact ⟨f, (SourceTour.retainedOrdinal_eq_some_iff concreteParams.m p.walk
        concreteParams.K N _ k _ i.val group named).mp chosen, named⟩
  have selected_source (s : ℕ) (i : Fin cap) (k : SourceTour.Node K)
      (hm : (s, k) ∈ g.marks true height (y.val, sink))
      (selection : SourceTour.retainedOrdinal concreteParams.m p.walk concreteParams.K N
        (Row.ofCall (call 0)).query k (keep root s) = some i.val) :
      s < P ∧ (s : ZMod P) ∈ sources := by
    have sameOwner : root.withOrdinal i.val = owner i.val :=
      Context.withOrdinal_ofCall P p.roof (call 0) i.val
    have same : keep (root.withOrdinal i.val) s = keep root s := by
      rw [sameOwner]
      exact hstable s i
    have mark := SourceTour.complete_mark_ordinal_iff p concreteParams.k N root left back F a
      inverse concreteParams.K keep (Row.ofCall (call 0)).query s y.val i.val true
      rfl group same
    obtain ⟨o, u, v, token, origin, _⟩ := mark.1.mpr ⟨k, hm, selection⟩
    rw [sameOwner] at origin
    have hdim : F.dim a ≤ (owner i.val).modulus := (F.size_zero concreteParams a) ▸ hP
    obtain ⟨range, word, fits⟩ := resolvesOrigin_sourceFits p concreteParams.k N left _
      (row := Row.ofCall (call i.val)) rfl hdim origin
    have range' : s < P := range
    have stored : (RowFrameData.ofFrame τ.frame).sourceFits P concreteParams.m
        word (ofEnv σ) s = true := fits
    rw [← ZMod.val_natCast_of_lt range'] at stored
    have admissible := (RowFrameData.sourceFits_ofFrame (HP := concreteParams)
      τ.frame word σ (s : ZMod P)).mp stored
    exact ⟨range', mem_filter.mpr ⟨mem_univ _, admissible.1⟩⟩
  let eligible (s : ℕ) (k : SourceTour.Node K) :=
    ∃ x ∈ sources, s = x.val ∧
      classify.Admits concreteParams.θ (entry x y) (rank x) ∧ ∃ i, selects x i k
  have exposed_iff (s : ℕ) (k : SourceTour.Node K)
      (hm : (s, k) ∈ g.marks true height (y.val, sink)) :
      exposed (s, k) = true ↔ eligible s k := by
    rw [hexposed s k hm]
    constructor
    · intro exposedAt
      let x : ZMod P := s
      obtain ⟨i, z, chosen, endpoint, admits⟩ :=
        (SourceTour.retainedExposure_eq_true_iff concreteParams.m p.walk concreteParams.K N
          _ k classify concreteParams.θ_pos.le b precision _ _ _).mp exposedAt
      obtain ⟨range, hx⟩ := selected_source s i k hm chosen
      have cursor_eq : x.val = s := ZMod.val_natCast_of_lt range
      rw [← cursor_eq] at hm chosen
      have selection := (selected_iff x i k).mpr chosen
      have same := Option.some.inj (endpoint.symm.trans (target_of_selected x hx i k hm selection))
      subst z
      exact ⟨x, hx, cursor_eq.symm, admits, i, selection⟩
    · rintro ⟨x, hx, rfl, admits, i, selection⟩
      rw [ZMod.natCast_zmod_val]
      exact (SourceTour.retainedExposure_eq_true_iff concreteParams.m p.walk
        concreteParams.K N _ k classify concreteParams.θ_pos.le b precision _ _ _).mpr
          ⟨i, y, (selected_iff x i k).mp selection,
            target_of_selected x hx i k hm selection, admits⟩
  have filtered (s : ℕ) (k : SourceTour.Node K) :
      (s, k) ∈ guarded.marks true height (y.val, sink) ↔
        (s, k) ∈ g.marks true height (y.val, sink) ∧ eligible s k := by
    change (s, k) ∈ (g.guardMarks exposed).marks true height (y.val, sink) ↔ _
    rw [g.marks_guardMarks exposed true height (y.val, sink) (by simp [rootUnmarked]),
      List.mem_filter]
    exact and_congr_right (exposed_iff s k)
  let cursor : ZMod P ↪ ℕ := ⟨ZMod.val, ZMod.val_injective P⟩
  refine marks_taskClamped_scoreBucket Q p τ (fun {m} hm => hcover m (hm.trans_le hM)) σ y
    (fun x => keep root x.val) b (fun x hx => htests x (mem_filter.mpr ⟨mem_univ _, hx⟩))
    guarded guardSound cursor start sink htarget trivial guardBelow read readPort
    t hword classify entry rank entryNear rankNear admits ?_ ?_ ?_
  · intro s k
    constructor
    · rintro ⟨hlegal, _, hmark, hreach⟩
      have hg := guardSound.mem_marks_of_reach (b := true) hlegal trivial hmark hreach guardBelow
      obtain ⟨hm, x, hx, rfl, hadmit, i, f, hf, hk⟩ := (filtered s k).mp hg
      have hy := target_of_selected x hx i k hm ⟨f, hf, hk⟩
      exact ⟨x, hx, rfl, i, RowAccessClass.position_eq_some_iff.mpr ⟨hy, hadmit⟩,
        hg, f, hf, hk⟩
    · rintro ⟨x, _, rfl, i, _, hm, _⟩
      obtain ⟨hmark, hlegal, hc, hreach⟩ := guardSound.mem_marks htarget trivial hm
      exact ⟨hlegal, hc, hmark, hreach⟩
  · intro x i hx hi
    have hxpos : pos x i.val = some y := (RowAccessClass.position_eq_some_iff.mp hi).1
    have hget : lookup (call i.val) x.val = some y.val := by
      rw [hpositions x hx i, hxpos, Option.map_some]
    have he := (descriptorFinalAddress Q p τ M b σ x i.val (fun {v} hv => hcover v (hv.trans_le hM))
      (keep root x.val) (htests x hx)).2
    change (pos x i.val).isSome = (address x i).isSome at he
    rw [hxpos, Option.isSome_some, eq_comm] at he
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp he
    obtain ⟨k, ⟨hm, hk⟩, hunique⟩ := existsUnique_complete_mark_of_retainedLookup Q hP hbase
      p b bound hcover keep lookup left hleft depth hroom hlookup hrows back inverse τ σ M i.val hM
      hkind hget 0 true
    simp only at hm hunique
    have haddress : TerminalFrame.resolveKept concreteParams.m p.walk concreteParams.K N M
        (keep (owner i.val) x.val) (groups M - 1) i.val = some f := by
      simpa only [hstable x.val i] using hf
    have sel : selects x i k := ⟨f, hf, hk.trans haddress⟩
    have hg := (filtered x.val k).mpr
      ⟨hm, x, hx, rfl, (RowAccessClass.position_eq_some_iff.mp hi).2, i, sel⟩
    refine ⟨k, ⟨hg, sel⟩, ?_⟩
    rintro l ⟨hl, f', hf', ha⟩
    obtain rfl := Option.some.inj (hf'.symm.trans hf)
    exact hunique l ⟨((filtered x.val l).mp hl).1, ha.trans haddress.symm⟩
  · rintro x i k hx hport ⟨hg, f, selected, haddress⟩
    obtain ⟨hm, accepted⟩ := (filtered x.val k).mp hg
    have chosen := (selected_iff x i k).mp ⟨f, selected, haddress⟩
    have isExposed := (exposed_iff x.val k hm).mpr accepted
    have endpoint := (RowAccessClass.position_eq_some_iff.mp hport).1
    exact scoreWord_congr fun j hj =>
      hdigit x hx k i.val hm isExposed chosen endpoint j (hj.trans (Nat.add_le_add_right ht 4))

open Classical in
/-- The guarded column tour of a detector's score row counts distinct sources in a positive
score bucket, as `nativeRetainedBucketCount_eq_card` with the score test. The source stream is
the detector score of the final clamped row, and it represents the row estimate. At a
target-reaching mark the retained ordinal identifies the target and selects the same digit
stream. -/
theorem nativeDetectorBucketCount_eq_card
    (back : RowCallData concreteParams.m → Fin K → ℕ → Option ℕ)
    (inverse : ∀ row x y i, left row x = some (i, y) ↔ back row i y = some x)
    (v : VecTask P) (detector M : ℕ) (hM : M ≤ bound)
    (hkind : ((10 + 6 * detector : ℕ) : ℕ∞) ≤ depth) (σ : Environment P 3) (y : ZMod P)
    (hopen : Open p.A M (v.score (HP := concreteParams) detector).rank
      v.scoreFrame.a v.scoreFrame.u)
    (hb : concreteParams.θ + 64 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ b) (hζ0 : 0 ≤ p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ j, (E j).Shaped)
    (streams : ZMod P → RetentionInputDigits (ZMod P)) (precision c ζBits T : ℕ)
    (readPort : SourceTour.Node K → ℕ → ℕ → Dig)
    (exposed : ℕ × SourceTour.Node K → Bool) :
    let τ := v.score (HP := concreteParams) detector
    let task := RowTaskData.ofTask τ
    let expr := task.outputExpr (b + 3) c ζBits concreteParams.k
    let unit := task.unitScoreNode (b + 3) c ζBits concreteParams.k detector rfl
    let call (i : ℕ) : RowCallData concreteParams.m := ⟨.ofTask τ, M, ofEnv σ, i⟩
    let owner (i : ℕ) : Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall (call i))⟩
    let root := owner 0
    let n := compatibleCapacity concreteParams.K (groups M)
    let cap := compatibleCapacity concreteParams.K 1 0
    let X (x : ZMod P) := descriptorCandidateRow Q p τ M
      (fun {j} hj => hcover j (hj.trans_le hM)) σ x (keep root x.val)
    let pos (x : ZMod P) := (X x).pos n (groups M)
    let read (x : ZMod P) := (streams x).rowOutputDigits (unitRowExpr (b + 3) .score)
      (pos x) concreteParams.K cap (some y)
    let sources : Finset (ZMod P) := {x | τ.frame.X (copyBase P concreteParams) σ x}
    let U : ℝ := 2 ^ (b + 3)
    let ordinal := SourceTour.scopedKeptOrdinal p.walk concreteParams.K N keep
    let g := SourceTour.retainedGraph p concreteParams.k N root left back F a ordinal
    let height := 2 * TerminalFrame.stackClock p concreteParams.k N root [] + 3
    let state (x : ZMod P) := taskClampedState p (F.hierarchyBase concreteParams a) E M b τ σ x
    (∀ (s : ℕ) (i : Fin cap), keep (owner i.val) s = keep root s) →
    (∀ x ∈ sources, ∀ j < groups M, (X x).Tests n (fun _ => concreteParams.K)
      (dyadicFloor p.η (groups M)) (clampRange b M) j) →
    (∀ x ∈ sources, ∀ i : Fin cap, lookup (call i.val) x.val = (pos x i.val).map ZMod.val) →
    (∀ read : ℕ → Dig,
      |U * streamVal (fun j => (read j).val) -
        U * streamPrefix (fun j => (read j).val) precision| ≤ concreteParams.θ / 10000) →
    (∀ x ∈ sources, ∀ z ν, U * streamVal (fun j => ((streams x).entry z ν j).val) =
      (state x).row z ν) →
    (∀ x ∈ sources, U * streamVal (fun j => ((streams x).oldDefault j).val) =
      (state x).defaultValue) →
    (∀ s k, (s, k) ∈ g.marks true height (y.val, .motion (.complete [])) →
      exposed (s, k) = SourceTour.retainedExposure concreteParams.m p.walk concreteParams.K N
        (Row.ofCall (call 0)).query k .score concreteParams.θ b precision
        (keep root s) (streams (s : ZMod P)) (pos (s : ZMod P))) →
    (∀ x ∈ sources, ∀ k,
      (x.val, k) ∈ g.marks true height (y.val, .motion (.complete [])) →
      exposed (x.val, k) = true → ∀ j ≤ T + 4,
      readPort k x.val j = RowOutputStack.scoreRowDigit expr concreteParams.m p.walk
        concreteParams.K N K .score concreteParams.θ b precision (Row.ofCall (call 0)).query
        k j (keep root x.val) (streams x) (pos x) (some unit)) →
    (∀ x ∈ sources, streamVal (fun j => (read x j).val) =
      rowEst p (F.hierarchyBase concreteParams a) E M τ σ x y) ∧
    ∀ t ≤ T, ∀ word, 0 < word →
      SourceTour.nativeRetainedBucketCount F a p concreteParams.k N root left back readPort
        ordinal exposed y.val t word =
        (sources.filter fun x => scoreWord (read x) t = word).card := by
  intro τ task expr unit call owner root n cap X pos read sources U ordinal g height
    state hstable htests hpositions hprecision hrow hdefault hexposed hdigit
  have readValue (x : ZMod P) (hx : x ∈ sources) :
      streamVal (fun j => (read x j).val) =
        rowEst p (F.hierarchyBase concreteParams a) E M τ σ x y := by
    obtain ⟨listed, dz, normEntry, normDefault⟩ := clampedStreams Q p τ M b
      (fun {j} hj => hcover j (hj.trans_le hM)) σ x (keep root x.val) (streams x)
      (htests x hx) (hrow x hx) (hdefault x hx)
    rw [rowEst_score_eq_clamped p _ E M b detector v σ x y hopen hb hζ0 hζ1 hE]
    exact (streams x).unitRowDigits_value b .score listed
      (NormalizedRow.rank_pos concreteParams) dz normEntry (hrow x hx)
      normDefault (hdefault x hx) y
  refine ⟨readValue, nativeRetainedBucketCount_eq_card Q hP hbase p b bound hcover keep lookup
    left hleft depth hroom hlookup hrows back inverse τ M hM hkind σ y streams precision T .score
    read readPort exposed hstable htests hpositions hprecision hrow hdefault hexposed ?_ ?_⟩
  · intro x hx nonzero entry rank he hr
    exact detectorScore_admits _ p E M detector b v σ x y entry rank hb hζ0 hζ1 hE he hr
      (readValue x hx ▸ nonzero)
  · intro x hx k i hm isExposed chosen endpoint j hj
    have native : SourceTour.retainedExposure concreteParams.m p.walk concreteParams.K N
        (Row.ofCall (call 0)).query k .score concreteParams.θ b precision
        (keep root x.val) (streams x) (pos x) = true := by
      rw [hexposed x.val k hm, ZMod.natCast_zmod_val] at isExposed
      exact isExposed
    rw [hdigit x hx k hm isExposed j hj]
    exact RowOutputStack.scoreRowDigit_eq_unitScoreDigit task rfl p.walk concreteParams.K N
      b c ζBits concreteParams.k precision (Row.ofCall (call 0)).query k
      (keep root x.val) (streams x) native chosen endpoint j

end RetainedLookup

section MotionBelow

namespace SourceTour

variable {m : ℕ}

/-- Source entry and return read the lower motion only at the first read of their record. -/
private theorem sourceEntry_sourceReturn_congr (p : EstimatorParams) (rounds N : ℕ)
    (f : TerminalFrame) (parent : Context m)
    {left left' : RowCallData m → ℕ → Option (Fin K × ℕ)}
    {back back' : RowCallData m → Fin K → ℕ → Option ℕ}
    (agree : ∀ row, f.sourceFirstRead p rounds N parent = some row →
      left row = left' row ∧ back row = back' row) (x y : ℕ) (port : Option (Fin K)) :
    f.sourceEntry p rounds N parent left x = f.sourceEntry p rounds N parent left' x ∧
      f.sourceReturn p rounds N parent back port y =
        f.sourceReturn p rounds N parent back' port y := by
  cases ho : f.sourceOwner p rounds N parent with
  | none => simp [TerminalFrame.sourceEntry, TerminalFrame.sourceReturn, ho]
  | some source =>
    obtain ⟨owner, r⟩ := source
    have hr := TerminalFrame.sourceOwner_row p rounds N ho
    have first :
        (Desc.ofNat m N r.slack r.query.ordinal).productLeftCall {p with roof := owner.roof}
            r.task rounds N r.query.budget r.slack owner.modulus r.environment =
          owner.firstRead p rounds N := by simp [Context.firstRead, hr]
    simp only [TerminalFrame.sourceEntry, TerminalFrame.sourceReturn, ho, bind,
      Option.bind_some, Desc.sourceEntry, Desc.sourceReturn, first]
    by_cases hk : (Desc.ofNat m N r.slack r.query.ordinal).kind = .product
    · simp only [hk, ↓reduceIte]
      cases hc : owner.firstRead p rounds N with
      | none => simp
      | some row =>
        have requested : f.sourceFirstRead p rounds N parent = some row := by
          simp [TerminalFrame.sourceFirstRead, ho, hc]
        obtain ⟨hl, hb⟩ := agree row requested
        simp [hl, hb]
    · simp only [hk, ↓reduceIte, and_self]

/-- The source graph of a root reads the lower motion only at rows below the root's clock. -/
private theorem graph_congr_below {α : Type} {enc : α ↪ List Bool} (p : EstimatorParams)
    (rounds N : ℕ) (root : Context m) {left left' : RowCallData m → ℕ → Option (Fin K × ℕ)}
    {back back' : RowCallData m → Fin K → ℕ → Option ℕ} (F : PairedTimeLayerFamily enc) (a : α)
    (agree : ∀ row, row.clock < TerminalFrame.stackClock p rounds N root [] →
      left row = left' row ∧ back row = back' row) :
    graph p rounds N root left back F a = graph p rounds N root left' back' F a := by
  let t := TerminalTour.graph F a p rounds N root (fun _ => true)
  have congr (o : ExactOrigin) (d : ℕ) {f : TerminalFrame} {parent : Context m}
      (h : focus p rounds N root o d = some (f, parent)) (x y : ℕ) (port : Option (Fin K)) :=
    sourceEntry_sourceReturn_congr p rounds N f parent (left := left) (left' := left')
      (back := back) (back' := back') (fun row requested => by
        obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_, replayed, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        exact agree row (sourceFirstRead_replay_clock_lt p rounds N root replayed requested))
      x y port
  have hs : step p rounds N root left t = step p rounds N root left' t := by
    funext state
    obtain ⟨x, k⟩ := state
    cases k with
    | motion k => rfl
    | source o ts =>
      cases ts with
      | nil => rfl
      | cons token older =>
        simp only [step, enter]
        cases h : focus p rounds N root o older.length with
        | none => rfl
        | some c =>
          obtain ⟨f, parent⟩ := c
          simp only [bind, Option.bind_some, (congr o older.length h x 0 none).1]
  have hp : pre p rounds N root back t = pre p rounds N root back' t := by
    funext state i
    cases i with
    | motion i => rfl
    | entry i =>
      simp only [pre, recover]
      congr 1
      funext c
      cases h : focus p rounds N root c.1 c.2.length with
      | none => rfl
      | some c' =>
        obtain ⟨f, parent⟩ := c'
        simp only [bind, Option.bind_some, (congr c.1 c.2.length h 0 state.1 i).2]
  unfold graph
  rw [hs, hp]

variable {α : Type} {enc : α ↪ List Bool} in
/-- **A retained bucket count reads the lower motion only below the owner's clock.** Two
motions that agree at every row call of an earlier clock give the same count. So the count
for a row at budget `M` may be computed with the lookups of that row replaced, for instance
by its uncapped retained positions. -/
theorem nativeRetainedBucketCount_congr_below (F : PairedTimeLayerFamily enc) (a : α)
    (p : EstimatorParams) (rounds N : ℕ) (owner : Context m)
    {left left' : RowCallData m → ℕ → Option (Fin K × ℕ)}
    {back back' : RowCallData m → Fin K → ℕ → Option ℕ} (read : Node K → ℕ → ℕ → Dig)
    (ordinal : Context m → TerminalFrame → ℕ → Option ℕ) (exposed : ℕ × Node K → Bool)
    (agree : ∀ row, row.clock < TerminalFrame.stackClock p rounds N owner [] →
      left row = left' row ∧ back row = back' row) :
    nativeRetainedBucketCount F a p rounds N owner left back read ordinal exposed =
      nativeRetainedBucketCount F a p rounds N owner left' back' read ordinal exposed := by
  unfold nativeRetainedBucketCount retainedGraph
  rw [graph_congr_below p rounds N owner F a agree]

end SourceTour

end MotionBelow

end
end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal
