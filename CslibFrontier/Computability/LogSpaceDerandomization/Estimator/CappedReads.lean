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

## Main results

* `cappedPos_congr`: the positions at budget `M` read only calls below `M`.
* `PortSystem.positionReadAgrees_succ`: reads answering clock `M` by `cappedPositionRead` agree
  through `M` with an extension whose positions at `M` are `cappedPos`.
* `PortSystem.exists_cappedPos`: a port system covering below `M` whose reads agree with it
  extends by the positions `cappedPos` at `M`, covering the rows of `M`.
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

end

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal
