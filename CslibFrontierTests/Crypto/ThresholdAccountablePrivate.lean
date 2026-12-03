/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Threshold.AccountablePrivate
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind

/-!
# Tests for Accountable and Private Threshold Signatures

Concrete executable schemes, Attack Game 22.3 / 22.4 boundary checks, and `assumptions.md`
nonvacuity witnesses for `CslibFrontier.Crypto.Protocols.Threshold.AccountablePrivate`
([BonehShoup2023], Section 22.2.5):

1. **Concrete `(2, 3)` Shamir-like private threshold scheme over `ZMod 5` (`shamir23Scheme`):**
   - Coalition-independent signing (`some (k * (m + 1))`) yields `ptsAdvantage = 0` against
     `regularOfCoalitionIndep` in Attack Game 22.4 (`shamir23Scheme_pts_private`).
   - Negative boundaries: unauthorized `{0}` yields `none` in `signCoalition` and `ptsExperiment`,
     and authorized corrupt `{0, 1}` is rejected with `PMF.pure false` in `unforgeExperiment`.
2. **Toy coalition-tagged `(2, 3)` ATS (`shamir23ATS`, explicitly framing-insecure for `t < n`):**
   - Test-only `toyTagCoalition` wrapper verifies/traces `(S, σ)` (`TraceCorrect`, `TraceSound`),
     yields Attack Game 22.4 distinguishing advantage `≥ 3 / 4` against *every* regular signature
     scheme `S₁`, and proves framing insecurity for `t < n` (`toyTagCoalition_framable`).
3. **`t = n = 3` coexistence (`shamir33ATS`):**
   - Under `AccessStructure.threshold (Fin 3) 3`, `TraceCorrect` and `ptsAdvantage = 0` coexist
     against `regularOfCoalitionIndep`.
4. **Framing, `TraceSound` necessity, and 1-query forwarding witnesses:**
   - `not_victimFramingSecure_framableATS`: nonvacuity witness for
     `AccountableFamily.VictimFramingSecure` in
     `manual/programs-crypto-and-probability/assumptions.md`.
   - `noTraceATS_necessity_of_traceSound`: `unforgeExperiment` succeeds with probability `1` while
     `victimFramingExperiment` has probability `0` when `trace = none`.
   - `sound_reduction_witness`: 1-query `VictimFramingAdversary` exercising `B.toCorrupt` query
     forwarding via `eval_multiVictimFraming_toCorrupt`.
-/

public section

namespace CslibFrontierTests.Crypto.ThresholdAccountablePrivate

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.Threshold
  Cslib.Probability
open scoped ENNReal NNReal

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem piRestrict_pure {m : ℕ} {α : Fin m → Type} (I : Finset (Fin m))
    (f : (i : I) → α i.val) :
    OracleComp.piRestrict I (fun i => (pure (f i) : ProbComp (α i.val))) = pure f := by
  induction m with
  | zero =>
    simp only [OracleComp.piRestrict]
    congr 1; funext i; exact i.val.elim0
  | succ m ih =>
    simp only [OracleComp.piRestrict]
    split_ifs with h0
    · simp only [pure_bind, map_pure, ih]
      congr 1; funext ⟨i, hi⟩
      exact Fin.cases (fun _ => rfl) (fun _ _ => rfl) i hi
    · simp only [map_pure, ih]
      congr 1; funext ⟨i, hi⟩
      exact Fin.cases (fun h => (h0 h).elim) (fun _ _ => rfl) i hi

/-- Test-only coalition-tagging ATS wrapper (explicitly **framing-insecure** whenever `t < n`,
since an authorized coalition can swap the untrusted tag `S` to frame another party). -/
@[expose] def toyTagCoalition {n : ℕ} {PK SK M PartSig Sig : Type}
    (T : ThresholdScheme n PK SK M PartSig Sig) [DecidablePred T.access.authorized] :
    AccountableScheme n PK SK M PartSig (Finset (Fin n) × Sig) where
  access := T.access
  keyGen := T.keyGen
  shareSign := T.shareSign
  combine pk m S shares := (Option.map fun σ => (S, σ)) <$> T.combine pk m S shares
  verify pk m p := decide (T.access.authorized p.fst) && T.verify pk m p.snd
  trace pk m p :=
    if T.access.authorized p.fst && T.verify pk m p.snd then some p.fst else none

private theorem toyTagCoalition_traceSound {n : ℕ} {PK SK M PartSig Sig : Type}
    (T : ThresholdScheme n PK SK M PartSig Sig) [DecidablePred T.access.authorized] :
    (toyTagCoalition T).TraceSound := by
  intro pk sk _ m p hp
  simp only [toyTagCoalition, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨p.fst, by simp [toyTagCoalition, hp.left, hp.right], hp.left⟩

private theorem toyTagCoalition_traceCorrect {n : ℕ} {PK SK M PartSig Sig : Type}
    (T : ThresholdScheme n PK SK M PartSig Sig) [DecidablePred T.access.authorized]
    (hcorr : T.Correct) : (toyTagCoalition T).TraceCorrect := by
  intro pk sk hkeys S hS m optTag hopt
  simp only [toyTagCoalition, ThresholdScheme.signCoalition, ProbComp.eval_bind, ProbComp.eval_map,
    PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hopt
  obtain ⟨shares, hshares, optSig, hcomb, rfl⟩ := hopt
  have hmem : optSig ∈ (ProbComp.eval (T.signCoalition pk sk S m)).support := by
    simp only [ThresholdScheme.signCoalition, ProbComp.eval_bind, PMF.mem_support_bind_iff]
    exact ⟨shares, hshares, hcomb⟩
  obtain ⟨σ, rfl, hver⟩ := hcorr pk sk hkeys S hS m optSig hmem
  have hSa : T.access.authorized S := hS
  exact ⟨(S, σ), rfl, by simp [toyTagCoalition, hSa, hver], by simp [toyTagCoalition, hSa, hver]⟩

/-- Evaluation points `1, 2, 3 ∈ ZMod 5` for the 3-party Shamir toy threshold scheme. -/
@[expose] def shamirPoint (i : Fin 3) : ZMod 5 :=
  (i.val : ZMod 5) + 1

/-- Two-point Lagrange combination at `0` for the first two indices `i₀, i₁ : Fin 3` in `S`. -/
@[expose] def lagrangeCombineTwo (S : Finset (Fin 3)) (shares : (i : S) → ZMod 5) :
    Option (ZMod 5) :=
  match ([0, 1, 2] : List (Fin 3)).filter (· ∈ S) with
  | i₀ :: i₁ :: _ =>
    if hmem : i₀ ∈ S ∧ i₁ ∈ S then
      some (shamirPoint i₁ * (shamirPoint i₁ - shamirPoint i₀)⁻¹ * shares ⟨i₀, hmem.left⟩ +
        (-shamirPoint i₀) * (shamirPoint i₁ - shamirPoint i₀)⁻¹ * shares ⟨i₁, hmem.right⟩)
    else none
  | _ => none

/-- Concrete `(2, 3)` Shamir-like threshold scheme over `ZMod 5` whose combined signature
`k * (m + 1)` is independent of the signing coalition `S` (for `2 ≤ S.card`). -/
@[expose] noncomputable def shamir23Scheme :
    ThresholdScheme 3 (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) where
  access := AccessStructure.threshold (Fin 3) 2
  keyGen := do
    let k ← ProbComp.uniform (ZMod 5)
    let a ← ProbComp.uniform (ZMod 5)
    return (k, fun i => k + a * shamirPoint i)
  shareSign sk m := pure (sk * (m + 1))
  combine _ _ S shares := pure (lagrangeCombineTwo S shares)
  verify pk m σ := decide (σ = pk * (m + 1))

/-- Decidable authorization predicate for `shamir23Scheme`. -/
local instance : DecidablePred shamir23Scheme.access.authorized :=
  inferInstanceAs (DecidablePred (AccessStructure.threshold (Fin 3) 2).authorized)

private theorem lagrangeCombineTwo_eq_of_authorized (k a m : ZMod 5)
    (S : Finset (Fin 3)) (hS : (AccessStructure.threshold (Fin 3) 2).authorized S) :
    lagrangeCombineTwo S (fun i => (k + a * shamirPoint i.val) * (m + 1)) =
      some (k * (m + 1)) := by
  rw [AccessStructure.threshold_authorized_iff] at hS
  have h5 : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
  have h2inv : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
  have hcases : S = {0, 1, 2} ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} :=
    (by decide : ∀ U : Finset (Fin 3), 2 ≤ U.card →
      U = {0, 1, 2} ∨ U = {0, 1} ∨ U = {0, 2} ∨ U = {1, 2}) S hS
  rcases hcases with rfl | rfl | rfl | rfl
  · simp [lagrangeCombineTwo, shamirPoint]; norm_num; ring
  · simp [lagrangeCombineTwo, shamirPoint]; norm_num; ring
  · simp only [lagrangeCombineTwo, Fin.isValue, Finset.mem_insert, Finset.mem_singleton,
      shamirPoint]
    norm_num
    rw [h2inv]; linear_combination (k * (m + 1)) * h5
  · simp [lagrangeCombineTwo, shamirPoint]; norm_num; ring

private theorem shamir23_signCoalition_eq (pk : ZMod 5) (sk : Fin 3 → ZMod 5)
    (hk : ∃ a : ZMod 5, sk = fun i => pk + a * shamirPoint i)
    (S : Finset (Fin 3)) (hS : shamir23Scheme.access.authorized S) (m : ZMod 5) :
    ProbComp.eval (shamir23Scheme.signCoalition pk sk S m) = PMF.pure (some (pk * (m + 1))) := by
  rcases hk with ⟨a, rfl⟩
  simp only [ThresholdScheme.signCoalition, shamir23Scheme, piRestrict_pure, pure_bind,
    ProbComp.eval_pure]
  rw [lagrangeCombineTwo_eq_of_authorized pk a m S hS]

private theorem shamir23_keyGen_support (pk : ZMod 5) (sk : Fin 3 → ZMod 5)
    (hkeys : (pk, sk) ∈ (ProbComp.eval shamir23Scheme.keyGen).support) :
    ∃ a : ZMod 5, sk = fun i => pk + a * shamirPoint i := by
  simp only [shamir23Scheme, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hkeys
  obtain ⟨k, _, a, _, rfl, rfl⟩ := hkeys
  exact ⟨a, rfl⟩

/-- `shamir23Scheme` satisfies threshold correctness across all coalitions of size `≥ 2`. -/
theorem shamir23Scheme_correct : shamir23Scheme.Correct := by
  intro pk sk hkeys S hS m optSig hopt
  rw [shamir23_signCoalition_eq pk sk (shamir23_keyGen_support pk sk hkeys) S hS m,
    PMF.mem_support_pure_iff] at hopt
  subst hopt
  exact ⟨pk * (m + 1), rfl, by simp [shamir23Scheme]⟩

/-- `shamir23Scheme` has coalition-independent signing distributions, so it achieves exact advantage
`0` against `shamir23Scheme.regularOfCoalitionIndep` in Attack Game 22.4. -/
theorem shamir23Scheme_pts_private
    (A : PTSAdversary 3 (ZMod 5) (ZMod 5) (ZMod 5)) :
    shamir23Scheme.ptsAdvantage shamir23Scheme.regularOfCoalitionIndep A = 0 := by
  apply shamir23Scheme.ptsAdvantage_regularOfCoalitionIndep_eq_zero shamir23Scheme_correct
  intro pk sk hkeys S₀ S₁ h₀ h₁ m
  have hk := shamir23_keyGen_support pk sk hkeys
  rw [shamir23_signCoalition_eq pk sk hk S₀ h₀ m, shamir23_signCoalition_eq pk sk hk S₁ h₁ m]

/-- Executable check: signing `m = 2` with `(k, a) = (3, 4)` produces `some 4` uniformly across
`{0, 1}`, `{0, 2}`, `{1, 2}`, and `Finset.univ`, while `{0}` returns `none`. -/
theorem shamir23_concrete_exec :
    let sharesFor (S : Finset (Fin 3)) : (i : S) → ZMod 5 :=
      fun i => (3 + 4 * shamirPoint i.val) * (2 + 1)
    lagrangeCombineTwo {0, 1} (sharesFor {0, 1}) = some 4 ∧
    lagrangeCombineTwo {0, 2} (sharesFor {0, 2}) = some 4 ∧
    lagrangeCombineTwo {1, 2} (sharesFor {1, 2}) = some 4 ∧
    lagrangeCombineTwo Finset.univ (sharesFor Finset.univ) = some 4 ∧
    lagrangeCombineTwo {0} (sharesFor {0}) = none := by
  have h4 : (3 : ZMod 5) * (2 + 1) = 4 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [h4] using lagrangeCombineTwo_eq_of_authorized 3 4 2 {0, 1} (by decide)
  · simpa [h4] using lagrangeCombineTwo_eq_of_authorized 3 4 2 {0, 2} (by decide)
  · simpa [h4] using lagrangeCombineTwo_eq_of_authorized 3 4 2 {1, 2} (by decide)
  · simpa [h4] using lagrangeCombineTwo_eq_of_authorized 3 4 2 Finset.univ (by decide)
  · simp [lagrangeCombineTwo]

/-- Negative boundary test: a `CorruptAdversary` corrupting an authorized coalition `{0, 1}` is
rejected with `PMF.pure false` in `unforgeExperiment`, and querying `ptsExperiment` with
unauthorized `{0}` returns `none` identically for `b = false` and `b = true`. -/
theorem boundaries_corrupt_and_unauthorized :
    let B : ThresholdScheme.CorruptAdversary 3 (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) :=
      { corrupt := {0, 1}, run := fun _ _ => pure (0, 0) }
    let A : PTSAdversary 3 (ZMod 5) (ZMod 5) (ZMod 5) := fun _ => do
      let sigOpt ← ProbOracleComp.query (spec := fun _ : ZMod 5 × Finset (Fin 3) => Option (ZMod 5))
        (2, {0})
      return sigOpt.isSome
    ProbComp.eval (shamir23Scheme.unforgeExperiment B) = PMF.pure false ∧
    shamir23Scheme.ptsAdvantage shamir23Scheme.regularOfCoalitionIndep A = 0 := by
  have hauth : shamir23Scheme.access.authorized ({0, 1} : Finset (Fin 3)) := by decide
  have hunauth : ¬ shamir23Scheme.access.authorized ({0} : Finset (Fin 3)) := by decide
  refine ⟨by simp [ThresholdScheme.unforgeExperiment, hauth, ProbComp.eval_pure], ?_⟩
  have hrun : ∀ b : Bool,
      ProbComp.eval (shamir23Scheme.ptsExperiment shamir23Scheme.regularOfCoalitionIndep
        (fun _ => do
          let sigOpt ← ProbOracleComp.query
            (spec := fun _ : ZMod 5 × Finset (Fin 3) => Option (ZMod 5)) (2, {0})
          return sigOpt.isSome) b) =
      PMF.pure false := by
    intro b
    cases b
    · simp only [ThresholdScheme.ptsExperiment, Bool.false_eq_true, ↓reduceIte, Fin.isValue,
        bind_pure_comp, ProbOracleComp.run_map, ProbOracleComp.run_query, hunauth, map_pure,
        Option.isSome_none, ProbComp.eval_map]
      exact PMF.map_const _ false
    · simp only [ThresholdScheme.ptsExperiment, ↓reduceIte, Fin.isValue, bind_pure_comp,
        ProbOracleComp.run_map, ProbOracleComp.run_query, hunauth, map_pure, Option.isSome_none,
        ProbComp.eval_map]
      exact PMF.map_const _ false
  simp only [ThresholdScheme.ptsAdvantage, Experiment.advantage, hrun false, hrun true,
    Game.advantage_self]

/-- Toy coalition-tagged `(2, 3)` ATS obtained by wrapping `shamir23Scheme` (framing-insecure). -/
@[expose] noncomputable def shamir23ATS :
    AccountableScheme 3 (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (Finset (Fin 3) × ZMod 5) :=
  toyTagCoalition shamir23Scheme

/-- Decidable authorization predicate for `shamir23ATS`. -/
local instance : DecidablePred shamir23ATS.access.authorized :=
  inferInstanceAs (DecidablePred (AccessStructure.threshold (Fin 3) 2).authorized)

/-- `shamir23ATS` satisfies `TraceCorrect` and `TraceSound`, and separates ATS from PTS with
advantage `≥ 3 / 4` against every regular signature scheme `S₁` on `{0, 1}` vs `{1, 2}`. -/
theorem shamir23ATS_trace_and_separation {SK₁ : Type}
    (S₁ : Signature.Scheme (ZMod 5) SK₁ (ZMod 5) (Finset (Fin 3) × ZMod 5)) :
    shamir23ATS.TraceCorrect ∧
    shamir23ATS.TraceSound ∧
    shamir23ATS.trace 3 2 ({0, 1}, 4) = some {0, 1} ∧
    shamir23ATS.trace 3 2 ({1, 2}, 4) = some {1, 2} ∧
    shamir23ATS.verify 3 2 (∅, 4) = false ∧
    shamir23ATS.trace 3 2 (∅, 4) = none ∧
    (3 / 4 : ℝ≥0) ≤ shamir23ATS.toThresholdScheme.ptsAdvantage S₁
      (AccountableScheme.traceSubsetAdversary shamir23ATS {0, 1} {1, 2} 2) := by
  have hc : shamir23ATS.TraceCorrect :=
    toyTagCoalition_traceCorrect shamir23Scheme shamir23Scheme_correct
  have hs : shamir23ATS.TraceSound := toyTagCoalition_traceSound shamir23Scheme
  have hsub : shamir23ATS.TraceSubsetCorrect := fun pk sk hk S hS m opt ho =>
    let ⟨σ, h1, h2, h3⟩ := hc pk sk hk S hS m opt ho
    ⟨σ, S, h1, h2, h3, hS, Finset.Subset.rfl⟩
  have hsep := AccountableScheme.ptsAdvantage_traceSubsetAdversary_ge shamir23ATS hsub
    (S₀ := {0, 1}) (S₁ := {1, 2}) (by decide) (by decide) (by decide) 2 S₁
  refine ⟨hc, hs, ?_, ?_, ?_, ?_, hsep⟩ <;>
    · simp only [shamir23ATS, toyTagCoalition, shamir23Scheme]; decide

/-- Framing insecurity of `toyTagCoalition` when `t < n`: authorized `{1, 2}` frames innocent
party `0` without querying `0`'s share, winning `victimFramingExperiment` with probability `1`. -/
theorem toyTagCoalition_framable :
    let A : AccountableScheme.VictimFramingAdversary 3 (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5)
        (Finset (Fin 3) × ZMod 5) :=
      { victim := 0
        run := fun pk keys => do
          let s₁ ← ProbOracleComp.sample (shamir23Scheme.shareSign (keys ⟨1, by decide⟩) 2)
          let s₂ ← ProbOracleComp.sample (shamir23Scheme.shareSign (keys ⟨2, by decide⟩) 2)
          let σOpt ← ProbOracleComp.sample
            (shamir23Scheme.combine pk 2 {1, 2} fun i =>
              if i.val = 1 then s₁ else s₂)
          return (2, ({0, 1}, σOpt.getD 0)) }
    Experiment.succProbability (AccountableScheme.victimFramingExperiment shamir23ATS A) = 1 := by
  intro A
  have heq : ProbComp.eval (AccountableScheme.victimFramingExperiment shamir23ATS A) =
      PMF.pure true := by
    simp only [AccountableScheme.victimFramingExperiment, A, shamir23ATS, toyTagCoalition,
      shamir23Scheme, ProbOracleComp.runLog, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_lift, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    rw [← PMF.bind_const (ProbComp.eval (ProbComp.uniform (ZMod 5))) (PMF.pure true)]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun pk _ => ?_
    rw [← PMF.bind_const (ProbComp.eval (ProbComp.uniform (ZMod 5))) (PMF.pure true)]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    have hcomb : lagrangeCombineTwo {1, 2} (fun i : ({1, 2} : Finset (Fin 3)) =>
        if i.val = 1 then (pk + a * shamirPoint 1) * (2 + 1)
        else (pk + a * shamirPoint 2) * (2 + 1)) = some (pk * (2 + 1)) := by
      have heqfn : (fun i : ({1, 2} : Finset (Fin 3)) =>
          if i.val = 1 then (pk + a * shamirPoint 1) * (2 + 1)
          else (pk + a * shamirPoint 2) * (2 + 1)) =
          fun i : ({1, 2} : Finset (Fin 3)) => (pk + a * shamirPoint i.val) * (2 + 1) := by
        funext ⟨i, hi⟩
        fin_cases i <;> simp at hi <;> rfl
      rw [heqfn]
      exact lagrangeCombineTwo_eq_of_authorized pk a 2 {1, 2} (by decide)
    simp [hcomb, AccountableScheme.victimFramingWin]
  simp [Experiment.succProbability, Game.succProbability, heq]

/-- Unanimous `(3, 3)` Shamir threshold scheme (`AccessStructure.threshold (Fin 3) 3`). -/
@[expose] noncomputable def shamir33Scheme :
    ThresholdScheme 3 (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) :=
  { shamir23Scheme with access := AccessStructure.threshold (Fin 3) 3 }

/-- Decidable authorization predicate for `shamir33Scheme`. -/
local instance : DecidablePred shamir33Scheme.access.authorized :=
  inferInstanceAs (DecidablePred (AccessStructure.threshold (Fin 3) 3).authorized)

private theorem shamir33Scheme_correct : shamir33Scheme.Correct := by
  intro pk sk hkeys S hS m optSig hopt
  have hS2 : shamir23Scheme.access.authorized S := by
    change (AccessStructure.threshold (Fin 3) 3).authorized S at hS
    change (AccessStructure.threshold (Fin 3) 2).authorized S
    rw [AccessStructure.threshold_authorized_iff] at hS ⊢
    omega
  exact shamir23Scheme_correct pk sk hkeys S hS2 m optSig hopt

/-- Toy coalition-tagged `(3, 3)` ATS where `Finset.univ` is the unique authorized coalition. -/
@[expose] noncomputable def shamir33ATS :
    AccountableScheme 3 (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (Finset (Fin 3) × ZMod 5) :=
  toyTagCoalition shamir33Scheme

/-- Decidable authorization predicate for `shamir33ATS`. -/
local instance : DecidablePred shamir33ATS.access.authorized :=
  inferInstanceAs (DecidablePred (AccessStructure.threshold (Fin 3) 3).authorized)

/-- At `t = n = 3`, `TraceCorrect` and exact Attack Game 22.4 privacy (`ptsAdvantage = 0`)
coexist. -/
theorem shamir33ATS_coexistence
    (A : PTSAdversary 3 (ZMod 5) (ZMod 5) (Finset (Fin 3) × ZMod 5)) :
    shamir33ATS.TraceCorrect ∧
      shamir33ATS.toThresholdScheme.ptsAdvantage
        shamir33ATS.toThresholdScheme.regularOfCoalitionIndep A = 0 := by
  have hc := toyTagCoalition_traceCorrect shamir33Scheme shamir33Scheme_correct
  refine ⟨hc, ?_⟩
  apply shamir33ATS.toThresholdScheme.ptsAdvantage_regularOfCoalitionIndep_eq_zero
  · intro pk sk hk S hS m opt ho
    obtain ⟨σ, h1, h2, -⟩ := hc pk sk hk S hS m opt ho
    exact ⟨σ, h1, h2⟩
  · intro pk sk _ S₀ S₁ h₀ h₁ m
    change (AccessStructure.threshold (Fin 3) 3).authorized S₀ at h₀
    change (AccessStructure.threshold (Fin 3) 3).authorized S₁ at h₁
    rw [AccessStructure.threshold_authorized_iff] at h₀ h₁
    have h0' : S₀ = Finset.univ := Finset.eq_univ_of_card S₀
      (Nat.le_antisymm ((Finset.card_le_univ S₀).trans_eq (Fintype.card_fin 3)) h₀)
    have h1' : S₁ = Finset.univ := Finset.eq_univ_of_card S₁
      (Nat.le_antisymm ((Finset.card_le_univ S₁).trans_eq (Fintype.card_fin 3)) h₁)
    rw [h0', h1']

/-- Trivial framing boundary scheme: `verify` always accepts and `trace` always blames `{0, 1}`. -/
@[expose] def framableATS : AccountableScheme 3 Unit Unit (ZMod 5) Unit Unit where
  access := AccessStructure.threshold (Fin 3) 2
  keyGen := pure ((), fun _ => ())
  shareSign _ _ := pure ()
  combine _ _ _ _ := pure (some ())
  verify _ _ _ := true
  trace _ _ _ := some {0, 1}

/-- Decidable authorization predicate for `framableATS`. -/
local instance : DecidablePred framableATS.access.authorized :=
  inferInstanceAs (DecidablePred (AccessStructure.threshold (Fin 3) 2).authorized)

/-- Family wrapping `framableATS` across all security parameters for nonvacuity testing. -/
@[expose] def framableFamily : AccountableFamily where
  parties _ := 3
  PK _ := Unit
  SK _ := Unit
  M _ := ZMod 5
  PartSig _ := Unit
  Sig _ := Unit
  scheme _ := framableATS.toThresholdScheme
  decAuth _ := inferInstanceAs (DecidablePred (AccessStructure.threshold (Fin 3) 2).authorized)
  decM _ := inferInstanceAs (DecidableEq (ZMod 5))
  trace _ := framableATS.trace

/-- Nonvacuity witness for `AccountableFamily.VictimFramingSecure` in
`manual/programs-crypto-and-probability/assumptions.md`: zero-query adversary targeting
`victim = 0 ∈ {0, 1}` succeeds with probability `1`. -/
theorem not_victimFramingSecure_framableATS :
    ¬ framableFamily.VictimFramingSecure (fun _ => True) := by
  intro hsec
  let B : ∀ (_k : ℕ), AccountableScheme.VictimFramingAdversary 3 Unit Unit (ZMod 5) Unit Unit :=
    fun _ => ⟨0, fun _ _ => pure (0, ())⟩
  have hneg := hsec.negligible_succProbability B True.intro
  have hone : ∀ (k : ℕ), Game.succProbability (ProbComp.eval
      (AccountableScheme.victimFramingExperiment (framableFamily.accScheme k) (B k))) = 1 := by
    intro k
    have heq : ProbComp.eval
        (AccountableScheme.victimFramingExperiment (framableFamily.accScheme k) (B k)) =
        PMF.pure true := by
      simp [AccountableScheme.victimFramingExperiment, framableFamily, framableATS,
        B, ProbOracleComp.runLog_pure, ProbComp.eval_pure, AccountableScheme.victimFramingWin]
      congr 1
    simp [Game.succProbability, heq]
  have hconst : (fun k => Game.succProbability (ProbComp.eval
      (AccountableScheme.victimFramingExperiment (framableFamily.accScheme k) (B k)))) =
      fun _ => 1 := funext hone
  rw [hconst] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- Non-trace-sound boundary scheme: `verify` accepts every forgery (`unforgeExperiment` fails
with probability `1`), yet `trace` always returns `none` so `victimFramingExperiment` has
probability `0` for every adversary—demonstrating why `TraceSound` is essential. -/
@[expose] def noTraceATS : AccountableScheme 3 Unit Unit (ZMod 5) Unit Unit where
  access := AccessStructure.threshold (Fin 3) 2
  keyGen := pure ((), fun _ => ())
  shareSign _ _ := pure ()
  combine _ _ _ _ := pure (some ())
  verify _ _ _ := true
  trace _ _ _ := none

/-- Decidable authorization predicate for `noTraceATS`. -/
local instance : DecidablePred noTraceATS.access.authorized :=
  inferInstanceAs (DecidablePred (AccessStructure.threshold (Fin 3) 2).authorized)

theorem noTraceATS_necessity_of_traceSound
    (B : AccountableScheme.VictimFramingAdversary 3 Unit Unit (ZMod 5) Unit Unit) :
    let A : ThresholdScheme.CorruptAdversary 3 Unit Unit (ZMod 5) Unit Unit :=
      ⟨{0}, fun _ _ => pure (0, ())⟩
    Experiment.succProbability (noTraceATS.toThresholdScheme.unforgeExperiment A) = 1 ∧
    Experiment.succProbability (AccountableScheme.victimFramingExperiment noTraceATS B) = 0 := by
  constructor
  · have hcorrupt : ¬ noTraceATS.access.authorized ({0} : Finset (Fin 3)) := by decide
    have hwin : ProbComp.eval (noTraceATS.toThresholdScheme.unforgeExperiment
        ⟨{0}, fun _ _ => pure (0, ())⟩) = PMF.pure true := by
      rw [ThresholdScheme.unforgeExperiment, ite_eq_right hcorrupt]
      simp [noTraceATS, ProbOracleComp.runLog_pure, ProbComp.eval_pure,
        ThresholdScheme.unforgeWin, ThresholdScheme.queriedHonestParties]
    simp [Experiment.succProbability, Game.succProbability, hwin]
  · have heq : ProbComp.eval (AccountableScheme.victimFramingExperiment noTraceATS B) =
        PMF.pure false := by
      simp only [AccountableScheme.victimFramingExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
      rw [← PMF.bind_const (ProbComp.eval noTraceATS.keyGen) (PMF.pure false)]
      refine congrArg _ (funext fun ⟨pk, sk⟩ => ?_)
      rw [← PMF.bind_const _ (PMF.pure false)]
      refine congrArg _ (funext fun ⟨⟨m, σ⟩, log⟩ => ?_)
      simp [AccountableScheme.victimFramingWin, noTraceATS]
    simp [Experiment.succProbability, Game.succProbability, heq]

/-- Single-query victim-framing adversary for `framableATS` witnessing `sound_reduction_witness`. -/
@[expose] def queryFramingAdv :
    AccountableScheme.VictimFramingAdversary 3 Unit Unit (ZMod 5) Unit Unit :=
  ⟨0, fun _ _ => do let _ ← ProbOracleComp.query 1; return (0, ())⟩

/-- Multi-victim vs. single-victim 1-query forwarding witness: on `framableATS` (`trace` blaming
`{0, 1}`), a 1-query adversary `queryFramingAdv` querying message `1` for `victim = 0` and its
`toCorrupt` embedding both win Attack Game 22.3 with probability `1`. -/
theorem sound_reduction_witness :
    Experiment.succProbability
      (AccountableScheme.victimFramingExperiment framableATS queryFramingAdv) = 1 ∧
    Experiment.succProbability
      (AccountableScheme.multiVictimFramingExperiment framableATS
        queryFramingAdv.toCorrupt) = 1 := by
  have hsingle :
      ProbComp.eval (AccountableScheme.victimFramingExperiment framableATS queryFramingAdv) =
      PMF.pure true := by
    simp only [AccountableScheme.victimFramingExperiment, framableATS, queryFramingAdv,
      ProbOracleComp.runLog_query_bind_pure, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.pure_bind, AccountableScheme.victimFramingWin]
    rw [PMF.bind_map]
    simp only [Function.comp_def, PMF.pure_bind]
    congr 1
  have hb :
      Experiment.succProbability
        (AccountableScheme.victimFramingExperiment framableATS queryFramingAdv) = 1 := by
    simp [Experiment.succProbability, Game.succProbability, hsingle]
  refine ⟨hb, ?_⟩
  have hev := AccountableScheme.eval_multiVictimFraming_toCorrupt framableATS queryFramingAdv
  simpa [Experiment.succProbability, Game.succProbability, hev] using hb

end CslibFrontierTests.Crypto.ThresholdAccountablePrivate
