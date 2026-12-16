/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedExtension

/-!
# Descriptor reads below a budget

A descriptor at budget `M` and slack `d ≥ 1` reads only row calls whose clock plus `d` is at most
`M`, and vector calls at the same clocks. Its endpoint, value digits and contribution, the row
increment of a group, and the digits of the final clamped row of a task at budget `M` are
therefore unchanged when the reads are changed only at clocks `M` and above.

This allows reads to be built budget by budget: a step computes the answers at clock `L` from
the answers below `L`, and the resulting reads answer each clock by the step applied to
themselves.

## Main definitions

* `DescriptorRead.EqBelow`: two reads have the same base ports and agree on every call with clock
  below a budget.
* `DescriptorRead.readBelow`, `DescriptorRead.ofSteps`: the reads built by a step, level by
  level and in the limit.

## Main results

* `DescriptorRead.Agrees.mono`, `DescriptorRead.Agrees.of_pos_eq`: agreement at a larger slack,
  and with a port system having the same ports at the clocks read.
* `DescriptorRead.ofSteps_position`, `DescriptorRead.ofSteps_row`,
  `DescriptorRead.ofSteps_vector`: where the step's positions (rows, vectors) are local, the
  limit answers each position (row, vector) by the step applied to the limit.
* `Desc.encodedEndpoint_congr`, `Desc.portDigits_congr`, `DescriptorRead.incrementDigits_congr`:
  the endpoint, value digits and increment at budget `M` depend only on the reads below `M`.
* `encodedRowDigits_congr`: so do the digits of the final clamped row of a task at budget `M`.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib.RowCompression Cslib.SignedDigitStream
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

namespace DescriptorRead

variable {m : ℕ}

/-- Two descriptor reads have the same base ports and agree on every row and vector call whose
clock is below `M`. -/
structure EqBelow (read read' : DescriptorRead m) (M : ℕ) : Prop where
  /-- The base port targets agree. -/
  basePort : read.basePort = read'.basePort
  /-- The base port weights agree. -/
  baseCount : read.baseCount = read'.baseCount
  /-- The position reads agree below `M`. -/
  position : ∀ r : RowCallData m, r.clock < M → read.position r = read'.position r
  /-- The row digit reads agree below `M`. -/
  row : ∀ r : RowCallData m, r.clock < M → read.row r = read'.row r
  /-- The vector digit reads agree below `M`. -/
  vector : ∀ v : VecCallData, v.clock < M → read.vector v = read'.vector v

/-! ### Reads built budget by budget -/

/-- The base ports of `read`, its answers to the calls below `L`, and the answers of `fresh` to
every other call. -/
@[expose] def splice (read fresh : DescriptorRead m) (L : ℕ) : DescriptorRead m where
  basePort := read.basePort
  baseCount := read.baseCount
  position r := if r.clock < L then read.position r else fresh.position r
  row r := if r.clock < L then read.row r else fresh.row r
  vector v := if v.clock < L then read.vector v else fresh.vector v

/-- The reads built below a budget, with the given base ports. Level `L + 1` keeps the answers
of level `L` below `L` and answers every other call by `step L` applied to level `L`. Level `0`
answers no call. -/
@[expose] def readBelow (basePort : ℕ → ℕ → Option ℕ) (baseCount : ℕ → ℕ → ℕ)
    (step : ℕ → DescriptorRead m → DescriptorRead m) : ℕ → DescriptorRead m
  | 0 => ⟨basePort, baseCount, fun _ _ => none, fun _ _ _ => zeroDig, fun _ _ _ => zeroDig⟩
  | L + 1 => (readBelow basePort baseCount step L).splice
      (step L (readBelow basePort baseCount step L)) L

/-- The reads built budget by budget, with the given base ports: a call at clock `k` is answered
by level `k + 1` of `readBelow`, that is by `step k` from the answers below `k`. -/
@[expose] def ofSteps (basePort : ℕ → ℕ → Option ℕ) (baseCount : ℕ → ℕ → ℕ)
    (step : ℕ → DescriptorRead m → DescriptorRead m) : DescriptorRead m where
  basePort := basePort
  baseCount := baseCount
  position r := (readBelow basePort baseCount step (r.clock + 1)).position r
  row r := (readBelow basePort baseCount step (r.clock + 1)).row r
  vector v := (readBelow basePort baseCount step (v.clock + 1)).vector v

/-- Every level has the given base ports. -/
private theorem readBelow_base (basePort : ℕ → ℕ → Option ℕ) (baseCount : ℕ → ℕ → ℕ)
    (step : ℕ → DescriptorRead m → DescriptorRead m) (L : ℕ) :
    (readBelow basePort baseCount step L).basePort = basePort ∧
      (readBelow basePort baseCount step L).baseCount = baseCount := by
  induction L with
  | zero => exact ⟨rfl, rfl⟩
  | succ L ih => exact ih

/-- **Each level is stable**: level `L` answers every call below `L` as `ofSteps` does. -/
private theorem readBelow_eqBelow (basePort : ℕ → ℕ → Option ℕ) (baseCount : ℕ → ℕ → ℕ)
    (step : ℕ → DescriptorRead m → DescriptorRead m) (L : ℕ) :
    (readBelow basePort baseCount step L).EqBelow (ofSteps basePort baseCount step) L := by
  obtain ⟨hp, hc⟩ := readBelow_base basePort baseCount step L
  induction L with
  | zero =>
    exact ⟨hp, hc, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ L ih =>
    obtain ⟨-, -, ihp, ihr, ihv⟩ := ih (readBelow_base basePort baseCount step L).1
      (readBelow_base basePort baseCount step L).2
    refine ⟨hp, hc, fun r hr => ?_, fun r hr => ?_, fun v hv => ?_⟩
    · rw [readBelow.eq_2]
      by_cases hlt : r.clock < L
      · simp only [splice, ite_eq_left hlt]
        exact ihp r hlt
      · obtain hL : r.clock = L := by omega
        change _ = (readBelow basePort baseCount step (r.clock + 1)).position r
        rw [hL, readBelow.eq_2]
    · rw [readBelow.eq_2]
      by_cases hlt : r.clock < L
      · simp only [splice, ite_eq_left hlt]
        exact ihr r hlt
      · obtain hL : r.clock = L := by omega
        change _ = (readBelow basePort baseCount step (r.clock + 1)).row r
        rw [hL, readBelow.eq_2]
    · rw [readBelow.eq_2]
      by_cases hlt : v.clock < L
      · simp only [splice, ite_eq_left hlt]
        exact ihv v hlt
      · obtain hL : v.clock = L := by omega
        change _ = (readBelow basePort baseCount step (v.clock + 1)).vector v
        rw [hL, readBelow.eq_2]

/-- **The reads built from a step are its fixed point** where the step is local: if its positions
at each clock `L` read only the base ports and the calls below `L`, a position at clock `k` is the
step's answer from the reads themselves. -/
theorem ofSteps_position {basePort : ℕ → ℕ → Option ℕ} {baseCount : ℕ → ℕ → ℕ}
    {step : ℕ → DescriptorRead m → DescriptorRead m}
    (h : ∀ L (read read' : DescriptorRead m), read.EqBelow read' L →
      ∀ r : RowCallData m, r.clock = L → (step L read).position r = (step L read').position r)
    (r : RowCallData m) :
    (ofSteps basePort baseCount step).position r =
      (step r.clock (ofSteps basePort baseCount step)).position r := by
  change (readBelow basePort baseCount step (r.clock + 1)).position r = _
  simp only [readBelow.eq_2, splice, lt_irrefl, ↓reduceIte]
  exact h _ _ _ (readBelow_eqBelow basePort baseCount step r.clock) r rfl

/-- Where the step's row digits at each clock `L` read only the base ports and the calls below
`L`, the built row digits at clock `k` are the step's answers from the reads themselves. -/
theorem ofSteps_row {basePort : ℕ → ℕ → Option ℕ} {baseCount : ℕ → ℕ → ℕ}
    {step : ℕ → DescriptorRead m → DescriptorRead m}
    (h : ∀ L (read read' : DescriptorRead m), read.EqBelow read' L →
      ∀ r : RowCallData m, r.clock = L → (step L read).row r = (step L read').row r)
    (r : RowCallData m) :
    (ofSteps basePort baseCount step).row r =
      (step r.clock (ofSteps basePort baseCount step)).row r := by
  change (readBelow basePort baseCount step (r.clock + 1)).row r = _
  simp only [readBelow.eq_2, splice, lt_irrefl, ↓reduceIte]
  exact h _ _ _ (readBelow_eqBelow basePort baseCount step r.clock) r rfl

/-- Where the step's vector digits at each clock `L` read only the base ports and the calls below
`L`, the built vector digits at clock `k` are the step's answers from the reads themselves. -/
theorem ofSteps_vector {basePort : ℕ → ℕ → Option ℕ} {baseCount : ℕ → ℕ → ℕ}
    {step : ℕ → DescriptorRead m → DescriptorRead m}
    (h : ∀ L (read read' : DescriptorRead m), read.EqBelow read' L →
      ∀ v : VecCallData, v.clock = L → (step L read).vector v = (step L read').vector v)
    (v : VecCallData) :
    (ofSteps basePort baseCount step).vector v =
      (step v.clock (ofSteps basePort baseCount step)).vector v := by
  change (readBelow basePort baseCount step (v.clock + 1)).vector v = _
  simp only [readBelow.eq_2, splice, lt_irrefl, ↓reduceIte]
  exact h _ _ _ (readBelow_eqBelow basePort baseCount step v.clock) v rfl

end DescriptorRead

namespace DescriptorRead.Agrees

variable {P N : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {B : HierarchyBase HP} {E : ℕ → Estimates P HP} {read : DescriptorRead HP.m}
  {Q Q' : PortSystem P B N} {c M d : ℕ}

/-- Agreement at a slack gives agreement at every larger slack. -/
theorem mono {d' : ℕ} (h : read.Agrees Q E c M d) (hd : d ≤ d') : read.Agrees Q E c M d' where
  basePort := h.basePort
  baseCount_le := h.baseCount_le
  stage := h.stage
  position τ clock σ port z hclock := h.position τ clock σ port z (by omega)
  row τ clock σ port x hclock := h.row τ clock σ port x (by omega)
  vector τ clock σ x hclock := h.vector τ clock σ x (by omega)

/-- Agreement transfers to a port system with the same base ports, and the same ports at the
clocks read. -/
theorem of_pos_eq (h : read.Agrees Q E c M d) (hbase : Q'.base = Q.base)
    (hpos : ∀ k, k + d ≤ M → ∀ τ, Q'.pos τ k = Q.pos τ k) : read.Agrees Q' E c M d where
  basePort x q := by
    rw [hbase]
    exact h.basePort x q
  baseCount_le := h.baseCount_le
  stage x q y hy := h.stage x q y (hbase ▸ hy)
  position τ clock σ port z hclock := by
    rw [h.position τ clock σ port z hclock, hpos clock hclock τ]
  row τ clock σ port x hclock := by
    rw [h.row τ clock σ port x hclock, PortSystem.val, PortSystem.val, hpos clock hclock τ]
  vector := h.vector

end DescriptorRead.Agrees

/-! ### Locality of the descriptor reads -/

namespace Desc

variable {m : ℕ}

/-- A visit context leaves the slack of the descriptor below the budget. -/
theorem visitContext_tableBudget_add_slack_le (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (M d P : ℕ) (σ : EnvData 3) {visit : DescVisitData}
    (h : D.visitContext p τ M d P σ = some visit) : visit.tableBudget + d ≤ M := by
  simp only [visitContext] at h
  split at h
  · rename_i hvalid
    cases h
    simp only [admissibleData, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    exact D.budget_add_slack_le hvalid.2.1
  · cases h

/-- The endpoint of the line of a descriptor reads only the positions at the visit's budget and
environment. -/
theorem lineEndpoint_congr (D : Desc m) (port : ℕ → ℕ → Option ℕ) (τ : RowTaskData m)
    (rounds N d P : ℕ) {lookup lookup' : RowCallData m → ℕ → Option ℕ} (visit : DescVisitData)
    (h : ∀ t q, lookup ⟨t, visit.tableBudget, visit.environment, q⟩ =
      lookup' ⟨t, visit.tableBudget, visit.environment, q⟩) (x : ℕ) :
    D.lineEndpoint port τ rounds N d P lookup visit x =
      D.lineEndpoint port τ rounds N d P lookup' visit x := by
  simp only [lineEndpoint, h]

/-- The endpoint of a descriptor reads only the positions of calls whose clocks pay the slack. -/
theorem encodedEndpoint_congr (D : Desc m) (port : ℕ → ℕ → Option ℕ) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3)
    {lookup lookup' : RowCallData m → ℕ → Option ℕ}
    (h : ∀ r : RowCallData m, r.clock + d ≤ M → lookup r = lookup' r) (x : ℕ) :
    D.encodedEndpoint port p τ rounds N M d P σ lookup x =
      D.encodedEndpoint port p τ rounds N M d P σ lookup' x := by
  unfold encodedEndpoint
  cases hv : D.visitPrelude p τ M d P σ x with
  | none => rfl
  | some visit =>
    have hb := D.visitContext_tableBudget_add_slack_le p τ M d P σ
      (visitContext_eq_some_of_visitPrelude hv)
    simp only [Option.bind_some, D.lineEndpoint_congr port τ rounds N d P visit
      (fun t q => h _ hb) x]

/-- The value digits of the line of a descriptor read only the base weights and the calls at the
visit's budget. -/
theorem lineDigits_congr (D : Desc m) {read read' : DescriptorRead m} {L : ℕ}
    (h : read.EqBelow read' L) (c : ℕ) (τ : RowTaskData m) (rounds N d P : ℕ)
    {visit : DescVisitData} (hv : visit.tableBudget < L) (x : ℕ) :
    D.lineDigits read c τ rounds N d P visit x = D.lineDigits read' c τ rounds N d P visit x := by
  have hp (t : RowTaskData m) (q : ℕ) :=
    h.position ⟨t, visit.tableBudget, visit.environment, q⟩ hv
  have hr (t : RowTaskData m) (q : ℕ) := h.row ⟨t, visit.tableBudget, visit.environment, q⟩ hv
  have hvec (t : RowTaskData m) (q l : ℕ) :=
    h.vector (RowCallData.sourceDetectorCall ⟨t, visit.tableBudget, visit.environment, q⟩ l) hv
  simp only [lineDigits, h.baseCount, hp, hr, hvec]

/-- The value digits of a descriptor at slack `d ≥ 1` read only the base weights and the calls
below the budget. -/
theorem portDigits_congr (D : Desc m) {read read' : DescriptorRead m} {M d : ℕ}
    (h : read.EqBelow read' M) (hd : 0 < d) (c : ℕ) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N P : ℕ) (σ : EnvData 3) (x : ℕ) :
    D.portDigits read c p τ rounds N M d P σ x = D.portDigits read' c p τ rounds N M d P σ x := by
  have key (visit : DescVisitData) (hv : D.visitPrelude p τ M d P σ x = some visit) :
      D.lineDigits read c τ rounds N d P visit x = D.lineDigits read' c τ rounds N d P visit x := by
    have hb := D.visitContext_tableBudget_add_slack_le p τ M d P σ
      (visitContext_eq_some_of_visitPrelude hv)
    exact D.lineDigits_congr h c τ rounds N d P (by omega) x
  unfold portDigits
  generalize D.visitPrelude p τ M d P σ x = o at key
  cases o with
  | none => simp only [Option.elim_none]
  | some visit =>
    simp only [Option.elim_some]
    exact key visit rfl

/-- The contribution of a descriptor at slack `d ≥ 1` reads only the base ports and the calls
below the budget. -/
theorem contributionDigits_congr (D : Desc m) {read read' : DescriptorRead m} {M d : ℕ}
    (h : read.EqBelow read' M) (hd : 0 < d) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N P ζBits c margin : ℕ) (σ : EnvData 3) (x y : ℕ) (ν : Fin 2) :
    D.contributionDigits read p τ rounds N M d P ζBits c margin σ x y ν =
      D.contributionDigits read' p τ rounds N M d P ζBits c margin σ x y ν := by
  unfold contributionDigits
  rw [h.basePort, D.encodedEndpoint_congr read'.basePort p τ rounds N M d P σ
    (fun r hr => h.position r (by omega)) x, D.portDigits_congr h hd]

end Desc

/-- **The row increment at budget `M` reads only the base ports and the calls below `M`.** Every
group has slack at least one. -/
theorem DescriptorRead.incrementDigits_congr {m : ℕ} {read read' : DescriptorRead m} {M : ℕ}
    (h : read.EqBelow read' M) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N P ζBits c margin : ℕ) (σ : EnvData 3) (x : ℕ) :
    read.incrementDigits p τ rounds N M P ζBits c margin σ x =
      read'.incrementDigits p τ rounds N M P ζBits c margin σ x := by
  funext j y ν
  unfold incrementDigits
  simp only [Desc.contributionDigits_congr _ h (dyadicSlack_pos _ _)]

variable {P : ℕ} [Fact P.Prime]

/-- The encoded candidates at budget `M` read only the base ports and the positions below `M`. -/
theorem encodedCandidateRow_congr {read read' : DescriptorRead concreteParams.m} {M : ℕ}
    (h : read.EqBelow read' M) (p : EstimatorParams) (N : ℕ) (τ : RowTask P concreteParams)
    (σ : Environment P 3) (x : ZMod P) :
    encodedCandidateRow read p N τ M σ x = encodedCandidateRow read' p N τ M σ x := by
  have hend (j e : ℕ) :=
    (Desc.ofNat concreteParams.m N (dyadicSlack (groups M) j) e).encodedEndpoint_congr
      read'.basePort p (.ofTask τ) concreteParams.k N M (dyadicSlack (groups M) j) P (ofEnv σ)
      (fun r hr => h.position r (by have := dyadicSlack_pos (groups M) j; omega)) x.val
  simp only [encodedCandidateRow, h.basePort, hend]

/-- **The digits of the final clamped row at budget `M` read only the base ports and the calls
below `M`.** So do its final positions and streams. -/
theorem encodedRowDigits_congr {read read' : DescriptorRead concreteParams.m} {M : ℕ}
    (h : read.EqBelow read' M) (p : EstimatorParams) (N ζBits ηBits c margin : ℕ)
    (τ : RowTask P concreteParams) (σ : Environment P 3) (x : ZMod P) :
    encodedRowDigits read p N ζBits ηBits c margin τ M σ x =
      encodedRowDigits read' p N ζBits ηBits c margin τ M σ x := by
  unfold encodedRowDigits
  rw [encodedCandidateRow_congr h, DescriptorRead.incrementDigits_congr h]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
