/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ReadsBelow

/-!
# Capped positions computed from the reads

The machine reads the ports of a row at budget `M` from the final candidate positions computed
from its own reads below `M`. It cuts them at the capacity and the source mask, and for a row of
correction kind keeps only the exposed ports into columns with at most `K` exposed ports. The
exposure test reads stream prefixes of the clamped row generated from the same reads.

These positions are defined here from the reads alone. When the reads below `M` agree with a
port system covering below `M`, a port system extending it by one budget has exactly these
positions at `M` and covers the rows of `M`.

## Main definitions

* `encodedPos`: the final candidate positions of a row, from the reads.
* `encodedEntry`, `encodedRank`: the stream-prefix approximations of the first signal and the
  padded rank read by the exposure test.
* `cappedPos`: the position of a port at budget `M`, cut and, for correction rows, capped.
* `cappedPositionRead`: the same positions on stored calls and natural-number cursors.
* `cappedReads`: reads built budget by budget with these positions and supplied row and vector
  digit steps.

## Main results

* `cappedPos_congr`: the positions at budget `M` read only calls below `M`.
* `PortSystem.positionReadAgrees_succ`: reads answering clock `M` by `cappedPositionRead` agree
  through `M` with an extension whose positions at `M` are `cappedPos`.
* `PortSystem.exists_cappedPos`: a port system covering below `M` whose reads agree with it
  extends by the positions `cappedPos` at `M`, covering the rows of `M`.
* `PortSystem.exists_cappedPos_readAgrees_of_rows`: a step towards the evaluator's port system.
  If the rows and vectors read at each clock are correct once the positions and lower answers
  are, one port system with the positions `cappedPos` covers every budget and agrees with the
  reads at every budget.
* `digitStreamKeep_eq_encodedKeep_of_agrees`: the retention bits of such a port system are those
  computed from the reads.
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

/-- The final candidate positions of a row at budget `M`, computed from the reads with the
retention bits of `encodedKeep`. -/
@[expose] def encodedPos (read : DescriptorRead concreteParams.m) (τ : RowTask P concreteParams)
    (M : ℕ) (σ : Environment P 3) (x : ZMod P) : ℕ → Option (ZMod P) :=
  (encodedCandidateRow F a N p τ M σ x read.position
    (encodedKeep F a N P p read ζBits ηBits c margin
      ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, 0⟩)⟩ x.val)).pos
    (compatibleCapacity concreteParams.K (groups M)) (groups M)

/-- The approximation of the clamped first signal from `x` to `z` read by the exposure test:
the prefix through `precision` of the generated coordinate stream, in the last clamp unit. -/
@[expose] def encodedEntry (precision : ℕ) (read : DescriptorRead concreteParams.m)
    (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (x z : ZMod P) : ℝ :=
  (2 : ℝ) ^ (c + 4 + margin + 3) * streamPrefix (fun j =>
    ((encodedStreams F a N p read ζBits ηBits c margin τ M σ x).entry z 0 j).val) precision

/-- The approximation of the padded rank of the clamped row at `x` read by the exposure test:
the prefix through `precision` of the final rank stream, in the last clamp unit. -/
@[expose] def encodedRank (precision : ℕ) (read : DescriptorRead concreteParams.m)
    (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (x : ZMod P) : ℝ :=
  (2 : ℝ) ^ (c + 4 + margin + 3) * streamPrefix (fun j =>
    ((encodedStreams F a N p read ζBits ηBits c margin τ M σ x).finalRankDigits
      (encodedPos F a N p ζBits ηBits c margin read τ M σ x) concreteParams.K
      (compatibleCapacity concreteParams.K 1 0) j).val) precision

open Classical in
/-- The position of port `i` of a row at budget `M`, computed from the reads: the final
candidate position, cut at the capacity and the source mask. A row of correction kind keeps
only the exposed ports into columns with at most `K` exposed ports, as `PortSystem.capPos`. -/
@[expose] def cappedPos (precision K : ℕ) (read : DescriptorRead concreteParams.m)
    (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (x : ZMod P) (i : Fin N) :
    Option (ZMod P) :=
  let cut (x : ZMod P) (i : Fin N) : Option (ZMod P) :=
    if τ.frame.X (copyBase P concreteParams) σ x ∧
        i.val < compatibleCapacity concreteParams.K 1 0 then
      encodedPos F a N p ζBits ηBits c margin read τ M σ x i.val
    else none
  let exposed := PortSystem.Exposed τ σ
    (encodedEntry F a N p ζBits ηBits c margin precision read τ M σ)
    (encodedRank F a N p ζBits ηBits c margin precision read τ M σ)
  if τ.kind.isCorrection = true then
    (cut x i).filter fun y => decide (exposed x y ∧
      #{q : ZMod P × Fin N | cut q.1 q.2 = some y ∧ exposed q.1 y} ≤ K)
  else cut x i

variable {F a N p ζBits ηBits c margin} in
/-- The final candidate positions at budget `M` read only calls below `M`. -/
theorem encodedPos_congr {read read' : DescriptorRead concreteParams.m} {M : ℕ}
    (h : read.EqBelow read' M) (τ : RowTask P concreteParams) (σ : Environment P 3)
    (x : ZMod P) :
    encodedPos F a N p ζBits ηBits c margin read τ M σ x =
      encodedPos F a N p ζBits ηBits c margin read' τ M σ x := by
  unfold encodedPos
  rw [encodedKeep_congr F a N P p ζBits ηBits c margin _ _ fun r hr => by cases hr; exact h,
    encodedCandidateRow_congr F a N p τ M σ x h.position]

variable {F a N p ζBits ηBits c margin} in
/-- **The positions at budget `M` read only calls below `M`.** -/
theorem cappedPos_congr {read read' : DescriptorRead concreteParams.m} {M : ℕ}
    (h : read.EqBelow read' M) (precision K : ℕ) (τ : RowTask P concreteParams)
    (σ : Environment P 3) (x : ZMod P) (i : Fin N) :
    cappedPos F a N p ζBits ηBits c margin precision K read τ M σ x i =
      cappedPos F a N p ζBits ηBits c margin precision K read' τ M σ x i := by
  have entry : encodedEntry F a N p ζBits ηBits c margin precision read τ M σ =
      encodedEntry F a N p ζBits ηBits c margin precision read' τ M σ := by
    funext x z
    simp only [encodedEntry, encodedStreams_congr F a N p ζBits ηBits c margin τ σ x h]
  have rank : encodedRank F a N p ζBits ηBits c margin precision read τ M σ =
      encodedRank F a N p ζBits ηBits c margin precision read' τ M σ := by
    funext x
    simp only [encodedRank, encodedStreams_congr F a N p ζBits ηBits c margin τ σ x h,
      encodedPos_congr h]
  have pos : encodedPos F a N p ζBits ηBits c margin read τ M σ =
      encodedPos F a N p ζBits ηBits c margin read' τ M σ :=
    funext (encodedPos_congr h τ σ)
  unfold cappedPos
  rw [entry, rank, pos]

/-- The positions `cappedPos` on a stored call, at the call's own clock and a natural-number
cursor. A call that stores an invalid frame or a port of at least `N` has no position. -/
@[expose] def cappedPositionRead (precision K : ℕ) (read : DescriptorRead concreteParams.m)
    (r : RowCallData concreteParams.m) (z : ℕ) : Option ℕ :=
  if h : r.task.frame.source ≠ r.task.frame.terminal ∧ r.task.frame.a ≤ r.task.frame.t ∧
      r.port < N then
    (cappedPos (P := P) F a N p ζBits ηBits c margin precision K read
      (r.task.toTask h.1 h.2.1) r.clock (toEnv P r.environment) z ⟨r.port, h.2.2⟩).map ZMod.val
  else none

/-- On the stored call of a semantic task, environment, port and cursor, the read position is
`cappedPos`. -/
theorem cappedPositionRead_ofTask (precision K : ℕ) (read : DescriptorRead concreteParams.m)
    (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port : Fin N) (x : ZMod P) :
    cappedPositionRead (P := P) F a N p ζBits ηBits c margin precision K read
        ⟨.ofTask τ, M, ofEnv σ, port.val⟩ x.val =
      (cappedPos F a N p ζBits ηBits c margin precision K read τ M σ x port).map ZMod.val := by
  rw [cappedPositionRead,
    dite_eq_left_of_eq_true (eq_true ⟨τ.frame.ne, τ.frame.usage_le, port.isLt⟩)]
  simp only [RowTaskData.toTask_ofTask, toEnv_ofEnv, ZMod.natCast_zmod_val]

variable {F a N p ζBits ηBits c margin} in
/-- The read positions of a call read only calls below its clock. -/
theorem cappedPositionRead_congr {read read' : DescriptorRead concreteParams.m}
    (precision K : ℕ) (r : RowCallData concreteParams.m) (h : read.EqBelow read' r.clock) :
    cappedPositionRead (P := P) F a N p ζBits ηBits c margin precision K read r =
      cappedPositionRead (P := P) F a N p ζBits ηBits c margin precision K read' r := by
  funext z
  simp only [cappedPositionRead, cappedPos_congr h]

/-- Reads built budget by budget whose positions at each clock are `cappedPositionRead` of the
reads below it. The row and vector digits at each clock are supplied by `rowStep` and `vecStep`
from the reads below it. -/
@[expose] def cappedReads (precision K : ℕ)
    (rowStep :
      ℕ → DescriptorRead concreteParams.m → RowCallData concreteParams.m → ℕ → ℕ → Dig)
    (vecStep : ℕ → DescriptorRead concreteParams.m → VecCallData → ℕ → ℕ → Dig) :
    DescriptorRead concreteParams.m :=
  DescriptorRead.ofSteps fun L read =>
    ⟨cappedPositionRead (P := P) F a N p ζBits ηBits c margin precision K read, rowStep L read,
      vecStep L read⟩

/-- The built reads answer every position by `cappedPositionRead` of themselves. -/
theorem cappedReads_position (precision K : ℕ)
    (rowStep :
      ℕ → DescriptorRead concreteParams.m → RowCallData concreteParams.m → ℕ → ℕ → Dig)
    (vecStep : ℕ → DescriptorRead concreteParams.m → VecCallData → ℕ → ℕ → Dig)
    (r : RowCallData concreteParams.m) :
    (cappedReads (P := P) F a N p ζBits ηBits c margin precision K rowStep vecStep).position r =
      cappedPositionRead (P := P) F a N p ζBits ηBits c margin precision K
        (cappedReads (P := P) F a N p ζBits ηBits c margin precision K rowStep vecStep) r :=
  DescriptorRead.ofSteps_position (fun _ _ _ h r hr => by
    subst hr
    exact cappedPositionRead_congr precision K r h) r

/-- **The reads agree with a capped extension through its budget.** If the reads agree with a
port system below `M`, the extension keeps its ports below `M` and has the positions `cappedPos`
at `M`, and the reads answer the calls of clock `M` by `cappedPositionRead`, then the reads
agree with the extension at every clock up to `M`. -/
theorem PortSystem.positionReadAgrees_succ {B : HierarchyBase concreteParams}
    {E : ℕ → Estimates P concreteParams} {Q Q' : PortSystem B E N} {M precision K : ℕ}
    (read : DescriptorRead concreteParams.m) (hlow : Q.PositionReadAgrees M 1 ⊤ read.position)
    (hsame : ∀ m < M, ∀ τ, Q'.pos τ m = Q.pos τ m)
    (hM : ∀ τ σ x i, Q'.pos τ M σ x i =
      cappedPos F a N p ζBits ηBits c margin precision K read τ M σ x i)
    (hfix : ∀ r : RowCallData concreteParams.m, r.clock = M →
      read.position r = cappedPositionRead (P := P) F a N p ζBits ηBits c margin precision K read
        r) :
    Q'.PositionReadAgrees (M + 1) 1 ⊤ read.position := by
  intro τ clock σ port x _ hclock
  rcases Nat.lt_or_ge clock M with hlt | hge
  · rw [hlow τ clock σ port x le_top (by omega), hsame clock hlt]
  · obtain rfl : clock = M := by omega
    rw [hfix _ rfl, cappedPositionRead_ofTask, hM]

open Classical in
/-- **A capped extension with the positions computed from the reads.** A port system covering
below `M`, whose reads agree with it at every group's slack, extends to `M` by the positions
`cappedPos` and covers the rows of `M`. The extension is the capped extension of
`PortSystem.exists_capAt_coversRowsAt`. -/
theorem PortSystem.exists_cappedPos [NeZero N] (e₀ : ZMod P → ℝ)
    (Q : PortSystem (F.hierarchyBase concreteParams a)
      (estimates p (F.hierarchyBase concreteParams a) e₀) N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    {M precision K : ℕ} (hcover : ∀ {k}, k < M → Q.CoversRowsAt k)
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
    (hK : colCap concreteParams ≤ K + 1)
    (htable : ∀ τ σ x y,
      taskTable p (F.hierarchyBase concreteParams a)
        (estimates p (F.hierarchyBase concreteParams a) e₀) M τ (taskFn p τ) σ x y =
      taskClamped p (F.hierarchyBase concreteParams a)
        (estimates p (F.hierarchyBase concreteParams a) e₀) M (c + 4 + margin) τ (taskFn p τ)
        σ x y) :
    ∃ Q' : PortSystem (F.hierarchyBase concreteParams a)
      (estimates p (F.hierarchyBase concreteParams a) e₀) N,
      Q'.base = Q.base ∧ (∀ m < M, ∀ τ, Q'.pos τ m = Q.pos τ m) ∧
      (∀ τ σ x i, Q'.pos τ M σ x i =
        cappedPos F a N p ζBits ηBits c margin precision K read τ M σ x i) ∧
      Q'.CoversRowsAt M := by
  obtain ⟨Q₁, hbase₁, hsame, hports, -, hcov⟩ :=
    PortSystem.exists_capAt_coversRowsAt p e₀ Q hP hbase hcover hcapN hc hline hb hθ hζ hη hE
      read hread hprec hK htable
  refine ⟨Q₁.capAt M K _ _, hbase₁, fun m hm τ => ?_, fun τ σ x i => ?_, hcov⟩
  · funext σ
    simp only [PortSystem.capAt, Nat.ne_of_lt hm, false_and, ↓reduceIte, hsame m hm τ]
  · by_cases hcorr : τ.kind.isCorrection = true
    · simp only [PortSystem.capAt, hcorr, and_self, ↓reduceIte, PortSystem.capPos,
        PortSystem.inCount, hports, cappedPos]
      rfl
    · rw [Bool.not_eq_true] at hcorr
      simp only [PortSystem.capAt, hcorr, Bool.false_eq_true, and_false, ↓reduceIte, hports,
        cappedPos]
      rfl

section Limit

variable [NeZero N] {e₀ : ZMod P → ℝ} {precision K : ℕ}

open Classical in
/-- **One port system agreeing with reads built budget by budget**, a step towards the
evaluator's port system: it assumes that the reads answer each clock's rows and vectors
correctly once their positions and lower answers are right. Reads whose positions at every clock
are `cappedPositionRead` agree at every budget with the port system whose positions are
`cappedPos`, which covers every budget, provided that at each clock `M` the row and vector reads
agree with every port system that covers below `M`, has the positions `cappedPos` through `M`,
and agrees with the reads below `M`. -/
theorem PortSystem.exists_cappedPos_readAgrees_of_rows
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
    (htable : ∀ M τ σ x y,
      taskTable p (F.hierarchyBase concreteParams a)
        (estimates p (F.hierarchyBase concreteParams a) e₀) M τ (taskFn p τ) σ x y =
      taskClamped p (F.hierarchyBase concreteParams a)
        (estimates p (F.hierarchyBase concreteParams a) e₀) M (c + 4 + margin) τ (taskFn p τ)
        σ x y)
    (read : DescriptorRead concreteParams.m)
    (hfix : ∀ r, read.position r =
      cappedPositionRead (P := P) F a N p ζBits ηBits c margin precision K read r)
    (hrows : ∀ M (Q : PortSystem (F.hierarchyBase concreteParams a)
        (estimates p (F.hierarchyBase concreteParams a) e₀) N), Q.base = Q₀.base →
      (∀ k < M, Q.CoversRowsAt k) →
      (∀ k ≤ M, ∀ τ,
        Q.pos τ k = cappedPos F a N p ζBits ηBits c margin precision K read τ k) →
      read.Agrees Q c M 1 →
      (∀ τ σ (port : Fin N) (x : ZMod P), (2 : ℝ) ^ c * streamVal (fun t =>
        (read.row ⟨.ofTask τ, M, ofEnv σ, port.val⟩ x.val t).val) = Q.val τ M σ x port) ∧
      ∀ v σ (x : ZMod P),
        (streamVal fun t => (read.vector ⟨.ofTask v, M, ofEnv σ⟩ x.val t).val) =
          (estimates p (F.hierarchyBase concreteParams a) e₀ M).vec v σ x) :
    ∃ Q : PortSystem (F.hierarchyBase concreteParams a)
      (estimates p (F.hierarchyBase concreteParams a) e₀) N,
      Q.base = Q₀.base ∧
      (∀ M τ, Q.pos τ M = cappedPos F a N p ζBits ηBits c margin precision K read τ M) ∧
      ∀ M, Q.CoversRowsAt M ∧ read.Agrees Q c M 1 := by
  have stage (M : ℕ) : ∃ Q : PortSystem (F.hierarchyBase concreteParams a)
      (estimates p (F.hierarchyBase concreteParams a) e₀) N, Q.base = Q₀.base ∧
      (∀ k < M, Q.CoversRowsAt k) ∧
      (∀ k < M, ∀ τ,
        Q.pos τ k = cappedPos F a N p ζBits ηBits c margin precision K read τ k) ∧
      read.Agrees Q c M 1 := by
    induction M with
    | zero =>
      exact ⟨Q₀, rfl, fun k hk => absurd hk (Nat.not_lt_zero k),
        fun k hk => absurd hk (Nat.not_lt_zero k),
        ⟨fun _ _ _ _ _ _ h => by omega, fun _ _ _ _ _ h => by omega,
          fun _ _ _ _ h => by omega⟩⟩
    | succ M ih =>
      obtain ⟨Q, hQb, hcov, hpos, hagree⟩ := ih
      obtain ⟨Q', hb', hsame, hM, hcovM⟩ := PortSystem.exists_cappedPos F a N p ζBits ηBits c
        margin e₀ Q hP (fun x q => hQb ▸ hbase x q) (fun hk => hcov _ hk) hcapN hc hline hb hθ
        hζ hη hE read (fun j _ => hagree.mono (dyadicSlack_pos _ j)) hprec hK (htable M)
      have hb'' : Q'.base = Q₀.base := hb'.trans hQb
      have hcov' (k : ℕ) (hk : k < M) : Q'.CoversRowsAt k := fun τ σ x y hy => by
        rw [hsame k hk τ]
        exact hcov k hk τ σ x y hy
      have hpos' (k : ℕ) (hk : k ≤ M) (τ : RowTask P concreteParams) :
          Q'.pos τ k = cappedPos F a N p ζBits ηBits c margin precision K read τ k := by
        rcases hk.lt_or_eq with hk | rfl
        · rw [hsame k hk τ, hpos k hk τ]
        · funext σ x i
          exact hM τ σ x i
      have hagree' : read.Agrees Q' c M 1 := hagree.of_pos_eq fun k hk τ => hsame k (by omega) τ
      obtain ⟨hrow, hvec⟩ := hrows M Q' hb'' hcov' hpos' hagree'
      refine ⟨Q', hb'', fun k hk => ?_, fun k hk τ => hpos' k (by omega) τ, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact hcov' k hk
        · exact hcovM
      refine ⟨PortSystem.positionReadAgrees_succ F a N p ζBits ηBits c margin read
        hagree.position hsame hM fun r _ => hfix r, fun τ clock σ port x hclock => ?_,
        fun v clock σ x hclock => ?_⟩
      · rcases Nat.lt_or_ge clock M with hlt | hge
        · exact hagree'.row τ clock σ port x (by omega)
        · obtain rfl : clock = M := by omega
          exact hrow τ σ port x
      · rcases Nat.lt_or_ge clock M with hlt | hge
        · exact hagree'.vector v clock σ x (by omega)
        · obtain rfl : clock = M := by omega
          exact hvec v σ x
  choose Qs hQb hcov hpos hagree using stage
  refine ⟨{ pos τ k σ := cappedPos F a N p ζBits ηBits c margin precision K read τ k σ
            base := Q₀.base
            pos_inj := fun τ m σ x q q' y h h' => ?_
            base_inj := Q₀.base_inj
            base_cover := Q₀.base_cover }, rfl, fun M τ => rfl, fun M => ⟨?_, ?_⟩⟩
  · rw [← hpos (m + 1) m (Nat.lt_succ_self m) τ] at h h'
    exact (Qs (m + 1)).pos_inj τ m σ x q q' y h h'
  · intro τ σ x y hy
    obtain ⟨q, hq⟩ := hcov (M + 1) M (Nat.lt_succ_self M) τ σ x y hy
    exact ⟨q, (hpos (M + 1) M (Nat.lt_succ_self M) τ ▸ hq :)⟩
  · exact (hagree M).of_pos_eq fun k hk τ => (hpos M k (by omega) τ).symm

open Classical in
/-- With coverage of every budget and reads agreeing at every budget, the retention bits of the
port system are those computed from the reads, at every context. This is the retention premise
of `terminalRecursivePairedRowMotion_correctionReadAgrees` in the form the machine computes. -/
theorem digitStreamKeep_eq_encodedKeep_of_agrees {E : ℕ → Estimates P concreteParams}
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (read : DescriptorRead concreteParams.m) (hcover : ∀ M, Q.CoversRowsAt M)
    (hagree : ∀ M, read.Agrees Q c M 1) :
    digitStreamKeep Q p read ζBits ηBits c margin =
      encodedKeep F a N P p read ζBits ηBits c margin := by
  funext scope x
  exact digitStreamKeep_eq_encodedKeep Q hP hbase p read ζBits ηBits c margin scope x
    (fun _ _ k _ => hcover k)
    fun r _ j _ => ((hagree r.query.budget).mono (dyadicSlack_pos _ j)).position

end Limit

end

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal
