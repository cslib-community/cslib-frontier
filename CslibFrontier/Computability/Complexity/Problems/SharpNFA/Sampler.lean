/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Basic
public import CslibFrontier.Languages.Probabilistic.Rational
public import Mathlib.Data.Nat.Log

/-!
# A capped word-counting sampler for binary automata

A layer retains sample lists and thinning rates for each state. A word extension is assigned to
its first eligible predecessor before the normalization draw, so its two distinct extensions do
not share that draw. This modifies Algorithms 2 and 4 of [MeelDeColnet2025, pp. 9–10].
The module supplies executable `ProbComp` models for the global-cap and per-replica clipped
samplers together with the two-candidate product law and bounded-count rate update.
Approximation guarantees and Word RAM machine-time bounds remain open and are tracked in
cslib-frontier #9669.

## Main definitions

* `Cslib.Complexity.SharpNFA.SamplerParameters`: replica, batch, and sample-cap parameters.
* `Cslib.Complexity.SharpNFA.StateSamples`: per-state thinning rate and replica word lists.
* `Cslib.Complexity.SharpNFA.normalize`: independent per-extension rational thinning in `ProbComp`.
* `Cslib.Complexity.SharpNFA.rateOfCount`, `Cslib.Complexity.SharpNFA.rateOfSamples`: median-based
  rate update from batch totals.
* `Cslib.Complexity.SharpNFA.sampleState`: single-state normalization, rate update, and thinning
  step.
* `Cslib.Complexity.SharpNFA.runCore`, `Cslib.Complexity.SharpNFA.estimate`: globally capped
  `ProbComp` estimator and its median-of-repetitions wrapper.
* `Cslib.Complexity.SharpNFA.runClippedCore`, `Cslib.Complexity.SharpNFA.clippedParameters`,
  `Cslib.Complexity.SharpNFA.estimateClipped`: per-replica clipped variant and finite-history
  parameter schedule.

## Main results

* `Cslib.Complexity.SharpNFA.normalize_two`: two extensions are retained with the product of their
  individual `ProbComp.bernoulliRat` probabilities.
* `Cslib.Complexity.SharpNFA.rateOfSamples_has_bounded_count`: bounded replica sizes restrict the
  next rate to at most `batchSize * bound + 1` values for a fixed predecessor rate.
* `Cslib.Complexity.SharpNFA.runCore_eq_pure_zero`,
  `Cslib.Complexity.SharpNFA.runClippedCore_eq_pure_zero`: immediate zero-output guard laws on cap
  violation or empty accepted slices.

## References

* [MeelDeColnet2025] Kuldeep S. Meel and Alexis de Colnet, *Towards Practical FPRAS for #NFA:
  Exploiting the Power of Dependence*, PACMMOD 3(2), 2025.
-/

public section

namespace Cslib.Complexity.SharpNFA

/-- Per-run sample and median parameters. -/
structure SamplerParameters where
  /-- Number of replicas per batch. -/
  batchSize : ℕ
  /-- Number of batches. -/
  batches : ℕ
  /-- Cumulative sample limit. The clipped core applies this separately to each replica. -/
  sampleCap : ℕ

/-- Per-state thinning rate and stored word lists across all replicas. -/
structure StateSamples where
  /-- Current thinning rate for the state. -/
  rate : ℚ
  /-- Stored sample word lists indexed by replica. -/
  replicas : Array (List (List Bool))

private def emptySamples : StateSamples := ⟨1, #[]⟩

private def median {α : Type} [LinearOrder α] (fallback : α) (values : List α) : α :=
  (values.mergeSort (fun a b => decide (a ≤ b)))[values.length / 2]?.getD fallback

private def candidates (x : Instance) (j : Fin x.states) (prev : Array StateSamples)
    (r : ℕ) : List ((List Bool) × ℚ) :=
  (List.finRange x.states).flatMap fun i =>
    let source := prev[i.val]?.getD emptySamples
    (source.replicas[r]?.getD []).flatMap fun w =>
      [false, true].filterMap fun b =>
        if x.predecessor (x.reachable w) b j == some i then
          some (w ++ [b], source.rate)
        else none

/-- Retain each eligible extension with a fresh rational coin of rate `rho / prior`
clamped to the unit interval. -/
def normalize (rho : ℚ) (extensions : List (List Bool × ℚ)) :
    ProbComp (List (List Bool)) :=
  extensions.filterMapM fun (w, prior) => do
    let keep ← ProbComp.bernoulliRat (rho / prior)
    pure (if keep then some w else none)

/-- On two candidates, the probability of retaining both is the product of their individual
coin probabilities. In particular, two extensions of one prefix use separate draws. -/
theorem normalize_two (rho p p' : ℚ) (w w' : List Bool) :
    ProbComp.evalRat (normalize rho [(w, p), (w', p')]) [w, w'] =
      ProbComp.evalRat (ProbComp.bernoulliRat (rho / p)) true *
        ProbComp.evalRat (ProbComp.bernoulliRat (rho / p')) true := by
  have h : normalize rho [(w, p), (w', p')] = (do
      let a ← ProbComp.bernoulliRat (rho / p)
      let b ← ProbComp.bernoulliRat (rho / p')
      pure ((if a then [w] else []) ++ (if b then [w'] else []))) := by
    simp only [normalize, List.filterMapM, List.filterMapM.loop, bind_assoc, pure_bind]
    congr 1
    funext a
    cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      List.nil_append, List.cons_append]
    all_goals
      congr 1
      funext b
      cases b <;> rfl
  rw [h, ProbComp.evalRat_bind, Fintype.sum_bool]
  simp [ProbComp.evalRat_map]

/-- The median count determines the next rate once the predecessor rates have been fixed.
A zero median leaves the rate at the minimum predecessor rate. -/
@[expose] def rateOfCount (rho : ℚ) (batchSize middle : ℕ) : ℚ :=
  if middle = 0 then rho else min rho (rho * batchSize / middle)

private def batchTotals (params : SamplerParameters) (size : ℕ → ℕ) : List ℕ :=
  (List.range params.batches).map fun b =>
    (List.range params.batchSize).foldl (fun acc r => acc + size (b * params.batchSize + r)) 0

/-- Estimate the next rate using the median of the integer totals of the replica batches. -/
def rateOfSamples (params : SamplerParameters) (rho : ℚ) (size : ℕ → ℕ) : ℚ :=
  rateOfCount rho params.batchSize (median 0 (batchTotals params size))

/-- Bounded-size replicas give at most `batchSize * bound + 1` possible next rates for a
fixed predecessor rate, since the only new input to the update is a bounded integer. -/
theorem rateOfSamples_has_bounded_count (params : SamplerParameters) (rho : ℚ)
    {size : ℕ → ℕ} {bound : ℕ} (hsize : ∀ i, size i ≤ bound) :
    ∃ middle : Fin (params.batchSize * bound + 1),
      rateOfSamples params rho size = rateOfCount rho params.batchSize middle := by
  have foldBound (b : ℕ) (xs : List ℕ) (acc : ℕ) :
      xs.foldl (fun a r => a + size (b * params.batchSize + r)) acc ≤
        acc + xs.length * bound := by
    induction xs generalizing acc with
    | nil => simp
    | cons r rs ih =>
      simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
      have hr := hsize (b * params.batchSize + r)
      have hi := ih (acc + size (b * params.batchSize + r))
      omega
  let totals := batchTotals params size
  have htotal : ∀ i ∈ totals, i ≤ params.batchSize * bound := by
    intro i hi
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
    simpa only [Nat.zero_add, List.length_range] using foldBound b (List.range params.batchSize) 0
  have hmedian : median 0 totals ≤ params.batchSize * bound := by
    unfold median
    cases h : (totals.mergeSort fun a b => decide (a ≤ b))[totals.length / 2]? with
    | none => exact Nat.zero_le _
    | some i =>
      have hm := List.mem_of_getElem? h
      exact htotal _ ((List.mergeSort_perm _ _).mem_iff.mp hm)
  exact ⟨⟨median 0 totals, Nat.lt_succ_of_le hmedian⟩, rfl⟩

/-- Sample the next thinning rate and thinned replica word lists for state `j` from the previous
layer `prev`, skipping inactive replicas. -/
def sampleState (x : Instance) (params : SamplerParameters) (prev : Array StateSamples)
    (j : Fin x.states) (active : ℕ → Bool := fun _ => true) : ProbComp StateSamples := do
  let rho := (List.finRange x.states).foldl (fun rate i =>
    if x.transition i false j || x.transition i true j then
      min rate (prev[i.val]?.getD emptySamples).rate else rate) 1
  let staged ← (List.range (params.batchSize * params.batches)).toArray.mapM fun r =>
    if active r then normalize rho (candidates x j prev r) else pure []
  let rate := rateOfSamples params rho fun r => (staged[r]?.getD []).length
  let samples ← staged.mapM fun batch =>
    batch.filterM fun _ => ProbComp.bernoulliRat (rate / rho)
  pure ⟨rate, samples⟩

private def sampleLayer (x : Instance) (params : SamplerParameters)
    (prev : Array StateSamples) (total : ℕ) : ProbComp (Option (Array StateSamples × ℕ)) :=
  (List.finRange x.states).foldlM (fun result j =>
    match result with
    | none => pure none
    | some (acc, oldSize) => do
      let next ← sampleState x params prev j
      let size := next.replicas.foldl (fun s ws => s + ws.length) oldSize
      pure (if size ≥ params.sampleCap then none else some (acc.push next, size)))
    (some (#[], total))

private def initialSamples (x : Instance) (count : ℕ) : Array StateSamples :=
  (List.finRange x.states).toArray.map fun i =>
    if i = x.start then ⟨1, Array.replicate count [[]]⟩
    else ⟨1, Array.replicate count []⟩

/-- One capped execution of the estimator with independent draws for distinct extensions.
A cap breach or an empty accepted slice returns zero. -/
def runCore (x : Instance) (params : SamplerParameters) : ProbComp ℚ := do
  let count := params.batchSize * params.batches
  if count ≥ params.sampleCap || !x.reachableAtLength x.length x.accept then return 0
  let last ← (List.range x.length).foldlM (fun state _ =>
    match state with
    | none => pure none
    | some (prev, size) => sampleLayer x params prev size) (some (initialSamples x count, count))
  return match last with
  | none => 0
  | some (rows, _) => (rows[x.accept.val]?.getD emptySamples).rate⁻¹

/-- `runCore` returns `pure 0` when the initial replica count already reaches `params.sampleCap`
or when no word of length `x.length` reaches `x.accept`. -/
theorem runCore_eq_pure_zero {x : Instance} {params : SamplerParameters}
    (h : params.sampleCap ≤ params.batchSize * params.batches ∨
      x.reachableAtLength x.length x.accept = false) :
    runCore x params = pure 0 := by
  have hcond : (decide (params.batchSize * params.batches ≥ params.sampleCap) ||
      !x.reachableAtLength x.length x.accept) = true := by
    rcases h with h | h <;> simp [h]
  simp [runCore, hcond]

/-- Repeat the capped estimator and return the upper median of its estimates. -/
def estimate (x : Instance) (params : SamplerParameters) (repetitions : ℕ) : ProbComp ℚ :=
  median 0 <$> (List.range repetitions).mapM (fun _ => runCore x params)

private def clip (cap used : ℕ) (samples : List (List Bool)) : List (List Bool) × ℕ :=
  if used + samples.length < cap then (samples, used + samples.length) else ([], cap)

private def clippedLayer (x : Instance) (params : SamplerParameters)
    (prev : Array StateSamples) (used : Array ℕ) : ProbComp (Array StateSamples × Array ℕ) :=
  (List.finRange x.states).foldlM (fun (rows, totals) j => do
    let active := fun r => decide (totals[r]?.getD params.sampleCap < params.sampleCap)
    let next ← sampleState x params prev j active
    let kept := next.replicas.mapIdx fun r ws =>
      clip params.sampleCap (totals[r]?.getD params.sampleCap) ws
    pure (rows.push ⟨next.rate, kept.map Prod.fst⟩, kept.map Prod.snd)) (#[], used)

/-- Replace the global abort by permanently discarding each replica at its own cumulative cap.
Discarded replicas contribute empty lists to later batch totals. -/
def runClippedCore (x : Instance) (params : SamplerParameters) : ProbComp ℚ := do
  if params.sampleCap ≤ 1 || !x.reachableAtLength x.length x.accept then return 0
  let count := params.batchSize * params.batches
  let (rows, _) ← (List.range x.length).foldlM (fun (rows, totals) _ =>
    clippedLayer x params rows totals) (initialSamples x count, Array.replicate count 1)
  return (rows[x.accept.val]?.getD emptySamples).rate⁻¹

/-- `runClippedCore` returns `pure 0` when `params.sampleCap ≤ 1` or when no word of length
`x.length` reaches `x.accept`. -/
theorem runClippedCore_eq_pure_zero {x : Instance} {params : SamplerParameters}
    (h : params.sampleCap ≤ 1 ∨ x.reachableAtLength x.length x.accept = false) :
    runClippedCore x params = pure 0 := by
  have hcond : (decide (params.sampleCap ≤ 1) ||
      !x.reachableAtLength x.length x.accept) = true := by
    rcases h with h | h <;> simp [h]
  simp [runClippedCore, hcond]

/-- Parameters for the finite-history analysis with inverse relative error `p`.
The batch count allows a union bound over all possible prior rates.
The accuracy analysis for these parameters is tracked in cslib-frontier #9669. -/
@[expose] def clippedParameters (x : Instance) (p : ℕ) : SamplerParameters :=
  let stateCount := 1 + x.length * x.states
  let batchSize := 64 * (x.length + 1) * (p + 1)^2
  let cap := 16 * batchSize * stateCount
  let branches := 2 * batchSize * cap + 1
  ⟨batchSize, 8 * (Nat.clog 2 (16 * stateCount) + stateCount * Nat.clog 2 branches) + 1, cap⟩

/-- Run the clipped core on independent repetitions and take their upper median. -/
def estimateClipped (x : Instance) (p t : ℕ) : ProbComp ℚ :=
  median 0 <$> (List.range (8 * t + 1)).mapM (fun _ => runClippedCore x (clippedParameters x p))

end Cslib.Complexity.SharpNFA
