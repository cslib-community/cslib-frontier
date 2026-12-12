/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedExtension
-- Unfolds the unexposed `Desc.encodedEndpoint`, `Desc.portDigits` and
-- `DescriptorRead.incrementDigits` to show that they read only lower calls.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorDigits
-- Unfolds the unexposed `Desc.singlePortDigits` to show that it reads only its single lower call.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SinglePortDigit
-- Unfolds the unexposed `RowCallData.sourceDetectorCall` to read its clock.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorCallSpace
-- Unfolds the private `recursiveEndpoint` of `Desc.recursiveVisit` to show that it reads only the
-- positions of its lower row calls.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RecursiveVisit

/-!
# Descriptor reads below a budget

A descriptor at budget `M` and slack `d ≥ 1` reads only row calls whose clock plus `d` is at most
`M`, and vector calls at the same clocks. Its endpoint, value digits and contribution, the row
increment of a group, and the encoded candidates, retention bits and streams of a row at budget
`M` are therefore unchanged when the reads are changed only at clocks `M` and above.

This allows reads to be built budget by budget: a step computes the answers at clock `L` from
the answers below `L`, and the resulting reads answer each clock by the step applied to
themselves.

## Main definitions

* `DescriptorRead.EqBelow`: two reads agree on every call with clock below a budget.
* `DescriptorRead.readBelow`, `DescriptorRead.ofSteps`: the reads built by a step, level by
  level and in the limit.

## Main results

* `DescriptorRead.Agrees.mono`, `DescriptorRead.Agrees.of_pos_eq`: agreement at a larger slack,
  and with a port system having the same ports at the clocks read.
* `DescriptorRead.readBelow_eqBelow`: each level answers the calls below it as the limit does.
* `DescriptorRead.ofSteps_position`, `ofSteps_row`, `ofSteps_vector`: where the step is local,
  the limit answers each clock by the step applied to the limit.
* `Desc.encodedEndpoint_congr`, `Desc.portDigits_congr`, `DescriptorRead.incrementDigits_congr`:
  the endpoint, value digits and increment at budget `M` depend only on the reads below `M`.
* `encodedCandidateRow_congr`, `encodedKeep_congr`, `encodedStreams_congr`: so do the encoded
  candidates, retention bits and streams of a row at budget `M`.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Complexity Cslib.Probability Cslib.RowCompression Cslib.SignedDigitStream
open Cslib.StreamArithmetic Matrix.FourthRootHierarchyParams NormalizedMoments

/-- Two descriptor reads agree on every row and vector call whose clock is below `M`. -/
structure DescriptorRead.EqBelow {m : ℕ} (read read' : DescriptorRead m) (M : ℕ) : Prop where
  /-- The position reads agree below `M`. -/
  position : ∀ r : RowCallData m, r.clock < M → read.position r = read'.position r
  /-- The row digit reads agree below `M`. -/
  row : ∀ r : RowCallData m, r.clock < M → read.row r = read'.row r
  /-- The vector digit reads agree below `M`. -/
  vector : ∀ v : VecCallData, v.clock < M → read.vector v = read'.vector v

namespace DescriptorRead.EqBelow

variable {m M : ℕ} {read read' read'' : DescriptorRead m}

theorem refl (read : DescriptorRead m) (M : ℕ) : read.EqBelow read M :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem symm (h : read.EqBelow read' M) : read'.EqBelow read M :=
  ⟨fun r hr => (h.position r hr).symm, fun r hr => (h.row r hr).symm,
    fun v hv => (h.vector v hv).symm⟩

theorem trans (h : read.EqBelow read' M) (h' : read'.EqBelow read'' M) :
    read.EqBelow read'' M :=
  ⟨fun r hr => (h.position r hr).trans (h'.position r hr),
    fun r hr => (h.row r hr).trans (h'.row r hr),
    fun v hv => (h.vector v hv).trans (h'.vector v hv)⟩

theorem mono {M' : ℕ} (h : read.EqBelow read' M) (hM : M' ≤ M) : read.EqBelow read' M' :=
  ⟨fun r hr => h.position r (hr.trans_le hM), fun r hr => h.row r (hr.trans_le hM),
    fun v hv => h.vector v (hv.trans_le hM)⟩

end DescriptorRead.EqBelow

namespace DescriptorRead

variable {m : ℕ}

/-! ### Reads built budget by budget -/

/-- Answer the calls below `L` as `read` does and every other call as `fresh` does. -/
@[expose] def splice (read fresh : DescriptorRead m) (L : ℕ) : DescriptorRead m where
  position r := if r.clock < L then read.position r else fresh.position r
  row r := if r.clock < L then read.row r else fresh.row r
  vector v := if v.clock < L then read.vector v else fresh.vector v

/-- The reads built below a budget. Level `L + 1` keeps the answers of level `L` below `L` and
answers every other call by `step L` applied to level `L`. Level `0` answers nothing. -/
@[expose] def readBelow (step : ℕ → DescriptorRead m → DescriptorRead m) :
    ℕ → DescriptorRead m
  | 0 => ⟨fun _ _ => none, fun _ _ _ => zeroDig, fun _ _ _ => zeroDig⟩
  | L + 1 => (readBelow step L).splice (step L (readBelow step L)) L

/-- The reads built budget by budget: a call at clock `k` is answered by level `k + 1` of
`readBelow`, that is by `step k` from the answers below `k`. -/
@[expose] def ofSteps (step : ℕ → DescriptorRead m → DescriptorRead m) :
    DescriptorRead m where
  position r := (readBelow step (r.clock + 1)).position r
  row r := (readBelow step (r.clock + 1)).row r
  vector v := (readBelow step (v.clock + 1)).vector v

/-- **Each level is stable**: level `L` answers every call below `L` as `ofSteps` does. -/
theorem readBelow_eqBelow (step : ℕ → DescriptorRead m → DescriptorRead m) (L : ℕ) :
    (readBelow step L).EqBelow (ofSteps step) L := by
  induction L with
  | zero =>
    exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ L ih =>
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun v hv => ?_⟩
    · rw [readBelow.eq_2]
      by_cases hlt : r.clock < L
      · simp only [splice, ite_eq_left hlt]
        exact ih.position r hlt
      · obtain hL : r.clock = L := by omega
        change _ = (readBelow step (r.clock + 1)).position r
        rw [hL, readBelow.eq_2]
    · rw [readBelow.eq_2]
      by_cases hlt : r.clock < L
      · simp only [splice, ite_eq_left hlt]
        exact ih.row r hlt
      · obtain hL : r.clock = L := by omega
        change _ = (readBelow step (r.clock + 1)).row r
        rw [hL, readBelow.eq_2]
    · rw [readBelow.eq_2]
      by_cases hlt : v.clock < L
      · simp only [splice, ite_eq_left hlt]
        exact ih.vector v hlt
      · obtain hL : v.clock = L := by omega
        change _ = (readBelow step (v.clock + 1)).vector v
        rw [hL, readBelow.eq_2]

/-- **The reads built from a step are its fixed point** where the step is local: if its positions
at each clock `L` read only calls below `L`, a position at clock `k` is the step's answer from
the reads themselves. -/
theorem ofSteps_position {step : ℕ → DescriptorRead m → DescriptorRead m}
    (h : ∀ L (read read' : DescriptorRead m), read.EqBelow read' L →
      ∀ r : RowCallData m, r.clock = L → (step L read).position r = (step L read').position r)
    (r : RowCallData m) :
    (ofSteps step).position r = (step r.clock (ofSteps step)).position r := by
  change (readBelow step (r.clock + 1)).position r = _
  simp only [readBelow.eq_2, splice, lt_irrefl, ↓reduceIte]
  exact h _ _ _ (readBelow_eqBelow step r.clock) r rfl

/-- If the row digits of a step at each clock read only calls below it, the built row digits
are the step's answers from the reads themselves. -/
theorem ofSteps_row {step : ℕ → DescriptorRead m → DescriptorRead m}
    (h : ∀ L (read read' : DescriptorRead m), read.EqBelow read' L →
      ∀ r : RowCallData m, r.clock = L → (step L read).row r = (step L read').row r)
    (r : RowCallData m) :
    (ofSteps step).row r = (step r.clock (ofSteps step)).row r := by
  change (readBelow step (r.clock + 1)).row r = _
  simp only [readBelow.eq_2, splice, lt_irrefl, ↓reduceIte]
  exact h _ _ _ (readBelow_eqBelow step r.clock) r rfl

/-- If the vector digits of a step at each clock read only calls below it, the built vector
digits are the step's answers from the reads themselves. -/
theorem ofSteps_vector {step : ℕ → DescriptorRead m → DescriptorRead m}
    (h : ∀ L (read read' : DescriptorRead m), read.EqBelow read' L →
      ∀ v : VecCallData, v.clock = L → (step L read).vector v = (step L read').vector v)
    (v : VecCallData) :
    (ofSteps step).vector v = (step v.clock (ofSteps step)).vector v := by
  change (readBelow step (v.clock + 1)).vector v = _
  simp only [readBelow.eq_2, splice, lt_irrefl, ↓reduceIte]
  exact h _ _ _ (readBelow_eqBelow step v.clock) v rfl

end DescriptorRead

namespace DescriptorRead.Agrees

variable {P N : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {B : HierarchyBase HP} {E : ℕ → Estimates P HP} {read : DescriptorRead HP.m}
  {Q Q' : PortSystem B E N} {c M d : ℕ}

/-- Agreement at a slack gives agreement at every larger slack. -/
theorem mono {d' : ℕ} (h : read.Agrees Q c M d) (hd : d ≤ d') : read.Agrees Q c M d' where
  position τ clock σ port z hdepth hclock := h.position τ clock σ port z hdepth (by omega)
  row τ clock σ port x hclock := h.row τ clock σ port x (by omega)
  vector τ clock σ x hclock := h.vector τ clock σ x (by omega)

/-- Agreement transfers to a port system with the same ports at the clocks it reads. -/
theorem of_pos_eq (h : read.Agrees Q c M d)
    (hpos : ∀ k, k + d ≤ M → ∀ τ, Q'.pos τ k = Q.pos τ k) : read.Agrees Q' c M d where
  position τ clock σ port z hdepth hclock := by
    rw [h.position τ clock σ port z hdepth hclock, hpos clock hclock τ]
  row τ clock σ port x hclock := by
    rw [h.row τ clock σ port x hclock, PortSystem.val, PortSystem.val, hpos clock hclock τ]
  vector := h.vector

end DescriptorRead.Agrees

namespace Desc

variable {m : ℕ}

/-- A recursive visit reads the positions of its lower row calls only, whose clocks pay the
slack. -/
theorem recursiveVisit_congr (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) {lookup lookup' : RowCallData m → ℕ → Option ℕ}
    (h : ∀ r : RowCallData m, r.clock + d ≤ M → lookup r = lookup' r) (x : ℕ) :
    D.recursiveVisit p τ rounds N M d P σ lookup x =
      D.recursiveVisit p τ rounds N M d P σ lookup' x := by
  suffices hend : D.recursiveEndpoint p τ rounds N M d P σ lookup x =
      D.recursiveEndpoint p τ rounds N M d P σ lookup' x by
    unfold recursiveVisit
    rw [hend]
  unfold recursiveEndpoint
  cases hf : D.firstRowCall p τ rounds N M d P σ with
  | none => rfl
  | some first =>
    have h₁ := h first (D.firstRowCall_budget_add_slack_le p τ rounds N M d P σ hf)
    have h₂ (second : RowCallData m)
        (hs : D.secondRowCall p τ rounds N M d P σ = some second) :=
      h second (D.secondRowCall_budget_add_slack_le p τ rounds N M d P σ hs)
    simp only [Option.bind_eq_bind, Option.bind_some, h₁]
    split
    · cases hs : D.secondRowCall p τ rounds N M d P σ with
      | none => simp
      | some second => simp [h₂ second hs]
    · rfl
    · rfl

variable {α : Type} {enc : α ↪ List Bool}

/-- The endpoint of a descriptor reads the positions of its lower row calls only. -/
theorem encodedEndpoint_congr (D : Desc concreteParams.m) (F : PairedTimeLayerFamily enc) (a : α)
    (p : EstimatorParams) (τ : RowTaskData concreteParams.m) (N M d P : ℕ) (σ : EnvData 3)
    (x : ℕ) {position position' : RowCallData concreteParams.m → ℕ → Option ℕ}
    (h : ∀ r : RowCallData concreteParams.m, r.clock + d ≤ M → position r = position' r) :
    D.encodedEndpoint F a p τ N M d P σ x position =
      D.encodedEndpoint F a p τ N M d P σ x position' := by
  unfold encodedEndpoint
  rw [D.recursiveVisit_congr p τ _ N M d P σ h x]

/-- The value digits of a descriptor at slack `d ≥ 1` read only calls below the budget. -/
theorem portDigits_congr (D : Desc concreteParams.m) (F : PairedTimeLayerFamily enc) (a : α)
    (c : ℕ) (p : EstimatorParams) (τ : RowTaskData concreteParams.m) (N M d P : ℕ)
    (σ : EnvData 3) (x : ℕ) {read read' : DescriptorRead concreteParams.m}
    (h : read.EqBelow read' M) (hd : 0 < d) :
    D.portDigits F a c p τ N M d P σ x read = D.portDigits F a c p τ N M d P σ x read' := by
  have first (r : RowCallData concreteParams.m)
      (hr : D.firstRowCall p τ concreteParams.k N M d P σ = some r) : r.clock < M := by
    have := D.firstRowCall_budget_add_slack_le p τ concreteParams.k N M d P σ hr
    omega
  have second (r : RowCallData concreteParams.m)
      (hr : D.secondRowCall p τ concreteParams.k N M d P σ = some r) : r.clock < M := by
    have := D.secondRowCall_budget_add_slack_le p τ concreteParams.k N M d P σ hr
    omega
  have single (r : RowCallData concreteParams.m)
      (hr : D.singlePortCall p τ concreteParams.k N M d P σ = some r) : r.clock < M := by
    rw [singlePortCall_eq] at hr
    split at hr
    · exact first r hr
    · cases hr
  unfold portDigits
  split
  · rfl
  iterate 3
    simp only [singlePortDigits]
    cases hr : D.singlePortCall p τ concreteParams.k N M d P σ with
    | none => rfl
    | some r => simp only [Option.elim_some, h.row r (single r hr)]
  · cases hf : D.firstRowCall p τ concreteParams.k N M d P σ with
    | none => rfl
    | some left =>
      cases hs : D.secondRowCall p τ concreteParams.k N M d P σ with
      | none => simp
      | some right =>
        simp only [Option.bind_eq_bind, Option.bind_some, h.position left (first left hf),
          h.row left (first left hf), h.row right (second right hs)]
  · cases hf : D.firstRowCall p τ concreteParams.k N M d P σ with
    | none => rfl
    | some call =>
      have hv (l : ℕ) := h.vector (call.sourceDetectorCall l) (first call hf)
      simp only [Option.elim_some, h.row call (first call hf), hv]

/-- The signed contribution of a descriptor at slack `d ≥ 1` reads only calls below the
budget. -/
theorem contributionDigits_congr (D : Desc concreteParams.m) (F : PairedTimeLayerFamily enc)
    (a : α) (p : EstimatorParams) (τ : RowTaskData concreteParams.m)
    (N M d P ζBits c margin : ℕ) (σ : EnvData 3) (x y : ℕ) (ν : Fin 2)
    {read read' : DescriptorRead concreteParams.m} (h : read.EqBelow read' M) (hd : 0 < d) :
    D.contributionDigits F a p τ N M d P ζBits c margin σ x y ν read =
      D.contributionDigits F a p τ N M d P ζBits c margin σ x y ν read' := by
  unfold contributionDigits
  rw [D.encodedEndpoint_congr F a p τ N M d P σ x fun r hr => h.position r (by omega),
    D.portDigits_congr F a c p τ N M d P σ x h hd]

end Desc

/-- **The row increment at budget `M` reads only calls below `M`.** Every group has slack at
least one. -/
theorem DescriptorRead.incrementDigits_congr {α : Type} {enc : α ↪ List Bool} {P : ℕ}
    [Fact P.Prime] {read read' : DescriptorRead concreteParams.m} {M : ℕ}
    (h : read.EqBelow read' M) (F : PairedTimeLayerFamily enc) (a : α) (p : EstimatorParams)
    (τ : RowTask P concreteParams) (N ζBits c margin : ℕ) (σ : Environment P 3) (x : ZMod P) :
    read.incrementDigits F a p τ N M ζBits c margin σ x =
      read'.incrementDigits F a p τ N M ζBits c margin σ x := by
  funext j y ν
  unfold incrementDigits
  simp only [Desc.contributionDigits_congr _ F a p _ N M _ P ζBits c margin _ _ _ _ h
    (dyadicSlack_pos _ _)]

namespace ForwardTerminal

variable {α : Type} {enc : α ↪ List Bool} {P : ℕ} [Fact P.Prime]

/-- The encoded candidates at budget `M` read only positions below `M`. -/
theorem encodedCandidateRow_congr (F : PairedTimeLayerFamily enc) (a : α) (N : ℕ)
    (p : EstimatorParams) (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3)
    (x : ZMod P) {position position' : RowCallData concreteParams.m → ℕ → Option ℕ}
    (h : ∀ r : RowCallData concreteParams.m, r.clock < M → position r = position' r)
    (keep : ℕ → ℕ → Bool) :
    encodedCandidateRow F a N p τ M σ x position keep =
      encodedCandidateRow F a N p τ M σ x position' keep := by
  have hend (j e : ℕ) :=
    (Desc.ofNat concreteParams.m N (dyadicSlack (groups M) j) e).encodedEndpoint_congr F a p
      (.ofTask τ) N M (dyadicSlack (groups M) j) P (ofEnv σ) x.val
      fun r hr => h r (by have := dyadicSlack_pos (groups M) j; omega)
  simp only [encodedCandidateRow, hend]

open Classical in
/-- The retention bits of a row context read only calls below its budget. -/
theorem encodedKeep_congr (F : PairedTimeLayerFamily enc) (a : α) (N P : ℕ) [Fact P.Prime]
    (p : EstimatorParams) {read read' : DescriptorRead concreteParams.m}
    (ζBits ηBits c margin : ℕ) (scope : Context concreteParams.m) (x : ℕ)
    (h : ∀ r ∈ scope.row, read.EqBelow read' r.query.budget) :
    encodedKeep F a N P p read ζBits ηBits c margin scope x =
      encodedKeep F a N P p read' ζBits ηBits c margin scope x := by
  rcases scope with ⟨modulus, roof, _ | r⟩
  · rfl
  have hr := h r rfl
  simp only [encodedKeep, encodedCandidateRow_congr F a N p _ _ _ _ hr.position,
    DescriptorRead.incrementDigits_congr hr]

/-- The input streams of a row at budget `M` read only calls below `M`. -/
theorem encodedStreams_congr (F : PairedTimeLayerFamily enc) (a : α) (N : ℕ)
    (p : EstimatorParams) {read read' : DescriptorRead concreteParams.m}
    (ζBits ηBits c margin : ℕ) (τ : RowTask P concreteParams) {M : ℕ} (σ : Environment P 3)
    (x : ZMod P) (h : read.EqBelow read' M) :
    encodedStreams F a N p read ζBits ηBits c margin τ M σ x =
      encodedStreams F a N p read' ζBits ηBits c margin τ M σ x := by
  simp only [encodedStreams, encodedCandidateRow_congr F a N p _ _ _ _ h.position,
    DescriptorRead.incrementDigits_congr h]

end ForwardTerminal

end Matrix.HierarchyParams.H4RankEnvironment
