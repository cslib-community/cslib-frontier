/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Sequential

/-!
# Count-preserving shared-tape sequencing

The existing sequential compiler preserves List occurrences, including duplicate endpoints.
With nonblocking transition tables, the two native all-branches halting clocks add. This is
sequencing on the same tapes; preparing encoded inputs, copying and clearing remain charged
obligations of the buffered composition compiler.

## Main results

* `Turing.MultiTapeCTM.Nonblocking.seq`: the compiler introduces no stuck local views.
* `Turing.MultiTapeCTM.runList_seq`: exact List bind for the existing sequential compiler.
* `Turing.MultiTapeCTM.HaltsWithin.seq`: native all-branches clocks add.

## References

The shared compiler and its source credit are in `MultiTape.Machine.Sequential`.
-/

public section

namespace Turing.MultiTapeCTM

open Cslib MultiTapeMachine

variable {k : ℕ} {Symbol State₀ State₁ : Type} {input : List Symbol}
  {first : MultiTapeCTM k Symbol State₀} {second : MultiTapeCTM k Symbol State₁}

/-- Sequencing maps each transition occurrence once and introduces no empty live choice lists. -/
theorem Nonblocking.seq (hfirst : first.Nonblocking) (hsecond : second.Nonblocking) :
    Nonblocking (first.seq second) := by
  rintro (state | state) symbol work
  · simpa [MultiTapeMachine.seq] using hfirst state symbol work
  · simpa [MultiTapeMachine.seq] using hsecond state symbol work

/-- Exact native List execution of shared-tape sequencing. Each first-phase occurrence runs its
own continuation, even when several first-phase occurrences have the same final configuration. -/
theorem runList_seq (first : MultiTapeCTM k Symbol State₀) (second : MultiTapeCTM k Symbol State₁)
    (cfg : Config k Symbol State₀ Empty input) (firstTime secondTime : ℕ)
    (hfirst : first.HaltsWithin firstTime cfg.tapes)
    (hsecond : ∀ result ∈ first.runList firstTime cfg.tapes,
      second.HaltsWithin secondTime (result.withState (some second.initial))) :
    runList (first.seq second) (firstTime + secondTime) (Sequential.left second cfg).tapes =
      (first.runList firstTime cfg.tapes).flatMap (fun result =>
        (second.runList secondTime (result.withState (some second.initial))).map
          (fun final => final.mapState (Option.map Sum.inr))) := by
  have h := MultiTapeMachine.interpret_runConfigFrom_seq_list first second
    chooseOccurrence chooseOccurrence_map Empty.elim
    (fun n => List.ofFn (id : Fin n → Fin n)) cfg firstTime secondTime
    (by
      simp only [interpret_runConfigFrom_eq_map_runList, List.forall_mem_map]
      exact fun _ h => hfirst.halted_of_mem_runList h)
    (by
      simp only [interpret_runConfigFrom_eq_map_runList, List.forall_mem_map]
      exact fun _ h₁ _ h₂ => (hsecond _ h₁).halted_of_mem_runList h₂)
  simpa [interpret_runConfigFrom_eq_map_runList, List.map_flatMap, List.flatMap_map,
    List.map_map, Function.comp_def, Config.emptyOracleEquiv, Sequential.start,
    Sequential.right] using congrArg (List.map Config.tapes) h

/-- The terminal count of a sequence sums one continuation count per first-phase
occurrence. Different first-phase paths may reach the same configuration. -/
public theorem branchCount_seq (first : MultiTapeCTM k Symbol State₀)
    (second : MultiTapeCTM k Symbol State₁) (cfg : Config k Symbol State₀ Empty input)
    (firstTime secondTime : ℕ) (hfirst : first.HaltsWithin firstTime cfg.tapes)
    (hsecond : ∀ result ∈ first.runList firstTime cfg.tapes,
      second.HaltsWithin secondTime (result.withState (some second.initial)))
    (verdict : List Symbol → Bool) :
    branchCount (first.seq second) verdict (firstTime + secondTime)
        (Sequential.left second cfg).tapes =
      ((first.runList firstTime cfg.tapes).map (fun result =>
        second.branchCount verdict secondTime (result.withState (some second.initial)))).sum := by
  rw [← countP_runList, runList_seq first second cfg firstTime secondTime hfirst hsecond,
    List.countP_flatMap]
  simp only [List.countP_map, Function.comp_def, Cfg.mapState, Option.isNone_map, countP_runList]

/-- Under the explicit no-stuck table hypotheses, every sequential branch halts within the sum.
The conclusion is the native occurrence-labelled bound, not just a support condition. -/
theorem HaltsWithin.seq (hnonfirst : first.Nonblocking) (hnonsecond : second.Nonblocking)
    (cfg : Config k Symbol State₀ Empty input) (firstTime secondTime : ℕ)
    (hfirst : first.HaltsWithin firstTime cfg.tapes)
    (hsecond : ∀ result ∈ first.runList firstTime cfg.tapes,
      second.HaltsWithin secondTime (result.withState (some second.initial))) :
    MultiTapeCTM.HaltsWithin (first.seq second) (firstTime + secondTime)
      (Sequential.left second cfg).tapes := by
  apply haltsWithin_of_halted _ (hnonfirst.seq hnonsecond).actions_ne_nil
  intro final hfinal
  rw [runList_seq first second cfg firstTime secondTime hfirst hsecond] at hfinal
  obtain ⟨result, hresult, hfinal⟩ := List.mem_flatMap.mp hfinal
  obtain ⟨native, hnative, rfl⟩ := List.mem_map.mp hfinal
  change native.state.map Sum.inr = none
  rw [(hsecond result hresult).halted_of_mem_runList hnative]
  rfl

/-- A deterministic prefix hands its single halted endpoint to a nonblocking continuation,
retaining every continuation occurrence and adding the two native clocks. -/
theorem haltsWithin_runList_ofDeterministic_seq (machine : MultiTapeTM k Symbol State₀)
    (second : MultiTapeCTM k Symbol State₁) (cfg : Config k Symbol State₀ Empty input)
    {t u : ℕ} (hnon : second.Nonblocking) {mid : Cfg k Symbol State₀ input}
    (hmid : machine.runFrom cfg.tapes t = mid) (hhalt : mid.Halted)
    (hnext : second.HaltsWithin u (mid.withState (some second.initial))) :
    let first := ofDeterministic machine
    let start := (Sequential.left second cfg).tapes
    HaltsWithin (first.seq second) (t + u) start ∧
      runList (first.seq second) (t + u) start =
        (second.runList u (mid.withState (some second.initial))).map
          (fun final => final.mapState (Option.map Sum.inr)) := by
  have hfirst : (ofDeterministic machine).HaltsWithin t cfg.tapes := by
    rwa [haltsWithin_ofDeterministic_iff, hmid]
  have hr : (ofDeterministic machine).runList t cfg.tapes = [mid] := by
    rw [runList_ofDeterministic, hmid]
  have hs : ∀ a ∈ (ofDeterministic machine).runList t cfg.tapes,
      second.HaltsWithin u (a.withState (some second.initial)) := by
    simp only [hr, List.mem_singleton]
    rintro a rfl
    exact hnext
  refine ⟨hfirst.seq (nonblocking_ofDeterministic machine) hnon cfg t u hs, ?_⟩
  rw [runList_seq _ _ _ _ _ hfirst hs, hr, List.flatMap_singleton]

/-- A deterministic continuation maps the earlier configurations once each, preserving
occurrences even when distinct paths reach the same endpoint. -/
theorem haltsWithin_runList_seq_ofDeterministic (machine : MultiTapeTM k Symbol State₁)
    (cfg : Config k Symbol State₀ Empty input) {t u : ℕ} (hnon : first.Nonblocking)
    (hfirst : first.HaltsWithin t cfg.tapes)
    (finish : Cfg k Symbol State₀ input → Cfg k Symbol Unit input)
    (hfinish : ∀ result ∈ first.runList t cfg.tapes,
      machine.runFrom (result.withState (some machine.q₀)) u = (finish result).withState none) :
    let next := ofDeterministic machine
    let start := (Sequential.left next cfg).tapes
    HaltsWithin (first.seq next) (t + u) start ∧
      runList (first.seq next) (t + u) start =
        (first.runList t cfg.tapes).map (fun c => (finish c).withState none) := by
  have hnext (result) (hr : result ∈ first.runList t cfg.tapes) :
      (ofDeterministic machine).HaltsWithin u (result.withState (some machine.q₀)) := by
    rw [haltsWithin_ofDeterministic_iff, hfinish result hr]
    rfl
  refine ⟨hfirst.seq hnon (nonblocking_ofDeterministic machine) cfg t u hnext, ?_⟩
  rw [runList_seq first (ofDeterministic machine) cfg t u hfirst hnext]
  trans (first.runList t cfg.tapes).flatMap (fun c => [(finish c).withState none])
  · apply List.flatMap_congr
    intro result hr
    rw [runList_ofDeterministic]
    change [(machine.runFrom (result.withState (some machine.q₀)) u).mapState
      (Option.map Sum.inr)] = _
    rw [hfinish result hr]
    rfl
  · rw [← List.flatMap_singleton' (l := (first.runList t cfg.tapes).map
          (fun c => (finish c).withState none)), List.flatMap_map]

/-- A deterministic continuation preserves a list of indexed first-phase occurrences up to
permutation, including repeated endpoints. -/
theorem haltsWithin_runList_perm_seq_ofDeterministic {α : Type*}
    (machine : MultiTapeTM k Symbol State₁) (cfg : Config k Symbol State₀ Empty input)
    {t u : ℕ} (hnon : first.Nonblocking) (hfirst : first.HaltsWithin t cfg.tapes)
    {indices : List α} {entry : α → Cfg k Symbol State₀ input}
    (hperm : (first.runList t cfg.tapes).Perm (indices.map entry))
    (finish : α → Cfg k Symbol Unit input)
    (hfinish : ∀ a ∈ indices,
      machine.runFrom ((entry a).withState (some machine.q₀)) u = (finish a).withState none) :
    let next := ofDeterministic machine
    let start := (Sequential.left next cfg).tapes
    HaltsWithin (first.seq next) (t + u) start ∧
      (runList (first.seq next) (t + u) start).Perm
        (indices.map fun a => (finish a).withState none) := by
  let post (c : Cfg k Symbol State₀ input) : Cfg k Symbol Unit input :=
    (machine.runFrom (c.withState (some machine.q₀)) u).withState none
  have hs := haltsWithin_runList_seq_ofDeterministic machine cfg hnon hfirst post (fun c hc => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hc)
    dsimp only [post]
    rw [hfinish a ha]
    rfl)
  refine ⟨hs.1, ?_⟩
  rw [hs.2]
  refine (hperm.map _).trans (List.Perm.of_eq ?_)
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  change (post (entry a)).withState none = (finish a).withState none
  dsimp only [post]
  rw [hfinish a ha]
  rfl
end Turing.MultiTapeCTM
