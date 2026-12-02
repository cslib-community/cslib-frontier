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
import CslibFrontier.Probability.PMF.Bind

/-!
# Tests for Accountable and Private Threshold Signatures

Concrete executable schemes and negative boundary tests for
`CslibFrontier.Crypto.Protocols.Threshold.AccountablePrivate` ([BonehShoup2023], Section 22.2.5,
Definitions 22.8–22.10 and Attack Games 22.3–22.4):

1. **Concrete `(2, 3)` Shamir-like private threshold scheme over `ZMod 5` (`shamir23Scheme`):**
   - Executable Lagrange combination over `{0, 1}`, `{0, 2}`, `{1, 2}`, and `{0, 1, 2}` all
     produce `some (k * (m + 1))`, proving `shamir23Scheme.Correct` and coalition-independence.
   - `shamir23Scheme.privacyAdvantage A = 0` for every `PrivacyAdversary`.
   - Negative boundary tests: unauthorized coalition `{0}` yields `none` in `signCoalition` and in
     `privacyOracle`, and authorized corrupt coalition `{0, 1}` is rejected with `PMF.pure false` in
     both `unforgeExperiment` and `privacyExperiment`.
2. **Coalition-tagged `(2, 3)` ATS
   (`shamir23ATS := AccountableScheme.tagCoalition shamir23Scheme`):**
   - Executable traces recover `some {0, 1}` vs. `some {1, 2}`, while tampered tag `(∅, 0)` is
     rejected by both `verify` and `trace`.
   - Satisfies `TraceCorrect` and `TraceSound`, and yields explicit advantage `1` in Attack
     Game 22.4 via `traceSubsetAdversary`.
3. **`t = n = 3` coexistence (`shamir33ATS`):**
   - Under `AccessStructure.threshold (Fin 3) 3`, `TraceCorrect` and `privacyAdvantage A = 0`
     hold simultaneously.
4. **Framing and `TraceSound` boundary witnesses:**
   - `framableATS` (`verify` accepts all, `trace` blames `{0, 1}`): zero-query victim framing wins
     with probability `1` for `victim = 0` and `0` for `victim = 2`.
   - `noTraceATS` (`verify` accepts all, `trace = none`): `unforgeExperiment` succeeds with
     probability `1`, while `victimFramingExperiment` has probability `0` for every victim,
     demonstrating the necessity of `TraceSound`.
   - Multi- vs. single-victim framing witness `sound_reduction_witness` (reusing `framableATS`):
     exercises `B.toCorrupt` and `eval_multiVictimFraming_toCorrupt` alongside `unforgeExperiment`.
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

/-- Decidable threshold predicate for `shamir23Scheme`. -/
local instance : DecidablePred shamir23Scheme.access.authorized :=
  inferInstanceAs (DecidablePred (AccessStructure.threshold (Fin 3) 2).authorized)

private theorem lagrangeCombineTwo_eq_of_authorized (k a m : ZMod 5)
    (S : Finset (Fin 3)) (hS : (AccessStructure.threshold (Fin 3) 2).authorized S) :
    lagrangeCombineTwo S (fun i => (k + a * shamirPoint i.val) * (m + 1)) =
      some (k * (m + 1)) := by
  rw [AccessStructure.threshold_authorized_iff] at hS
  have h5 : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
  have h2inv : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S
  · have hfilt : ([0, 1, 2] : List (Fin 3)).filter (fun x => decide (x ∈ S)) = [0, 1, 2] := by
      simp [h0, h1, h2]
    dsimp only [lagrangeCombineTwo]
    simp only [hfilt, dite_eq_left, h0, h1, and_self, shamirPoint]
    norm_num
    ring
  · have hfilt : ([0, 1, 2] : List (Fin 3)).filter (fun x => decide (x ∈ S)) = [0, 1] := by
      simp [h0, h1, h2]
    dsimp only [lagrangeCombineTwo]
    simp only [hfilt, dite_eq_left, h0, h1, and_self, shamirPoint]
    norm_num
    ring
  · have hfilt : ([0, 1, 2] : List (Fin 3)).filter (fun x => decide (x ∈ S)) = [0, 2] := by
      simp [h0, h1, h2]
    dsimp only [lagrangeCombineTwo]
    simp only [hfilt, dite_eq_left, h0, h2, and_self, shamirPoint]
    norm_num
    rw [h2inv]
    linear_combination (k * (m + 1)) * h5
  · exfalso
    have hsub : S ⊆ {0} := fun x hx => by
      fin_cases x
      · exact Finset.mem_singleton_self 0
      · exact absurd hx h1
      · exact absurd hx h2
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hcard
    omega
  · have hfilt : ([0, 1, 2] : List (Fin 3)).filter (fun x => decide (x ∈ S)) = [1, 2] := by
      simp [h0, h1, h2]
    dsimp only [lagrangeCombineTwo]
    simp only [hfilt, dite_eq_left, h1, h2, and_self, shamirPoint]
    norm_num
    ring
  · exfalso
    have hsub : S ⊆ {1} := fun x hx => by
      fin_cases x
      · exact absurd hx h0
      · exact Finset.mem_singleton_self 1
      · exact absurd hx h2
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hcard
    omega
  · exfalso
    have hsub : S ⊆ {2} := fun x hx => by
      fin_cases x
      · exact absurd hx h0
      · exact absurd hx h1
      · exact Finset.mem_singleton_self 2
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hcard
    omega
  · exfalso
    have hemp : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      fin_cases x
      · exact h0 hx
      · exact h1 hx
      · exact h2 hx
    subst hemp
    simp only [Finset.card_empty] at hS
    omega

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

/-- `shamir23Scheme` has coalition-independent signing distributions, so every `PrivacyAdversary`
achieves advantage `0` in Attack Game 22.4. -/
theorem shamir23Scheme_privacyAdvantage_eq_zero
    (A : PrivacyAdversary 3 (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5)) :
    shamir23Scheme.privacyAdvantage A = 0 := by
  apply shamir23Scheme.privacyAdvantage_eq_zero_of_coalitionIndep
  intro pk sk hkeys S₀ S₁ h₀ h₁ m
  have hk := shamir23_keyGen_support pk sk hkeys
  rw [shamir23_signCoalition_eq pk sk hk S₀ h₀ m,
    shamir23_signCoalition_eq pk sk hk S₁ h₁ m]

/-- Executable check: signing `m = 2` with key `(k, a) = (3, 4)` produces `3 * (2 + 1) = 4`
uniformly across `{0, 1}`, `{0, 2}`, `{1, 2}`, and `{0, 1, 2}`, while `{0}` returns `none`. -/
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

/-- Negative boundary test: a `PrivacyAdversary` corrupting an authorized coalition `{0, 1}` is
immediately rejected with `PMF.pure false` and advantage `0`. -/
theorem authorized_corrupt_rejected :
    let A : PrivacyAdversary 3 (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) :=
      { corrupt := {0, 1}, run := fun _ _ => pure true }
    let B : ThresholdScheme.CorruptAdversary 3 (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) :=
      { corrupt := {0, 1}, run := fun _ _ => pure (0, 0) }
    ProbComp.eval (shamir23Scheme.privacyExperiment A false) = PMF.pure false ∧
    shamir23Scheme.privacyAdvantage A = 0 ∧
    ProbComp.eval (shamir23Scheme.unforgeExperiment B) = PMF.pure false := by
  have hauth : shamir23Scheme.access.authorized ({0, 1} : Finset (Fin 3)) := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp [ThresholdScheme.privacyExperiment, hauth, ProbComp.eval_pure]
  · simp [ThresholdScheme.privacyAdvantage, ThresholdScheme.privacyExperiment, hauth,
      Experiment.advantage]
  · simp [ThresholdScheme.unforgeExperiment, hauth, ProbComp.eval_pure]

/-- Negative boundary test: querying `privacyOracle` with unauthorized `{0}` returns `none`
identically for `b = false` and `b = true`, even when the adversary distinguishes `none` vs
`some`. -/
theorem unauthorized_challenge_returns_none :
    let A : PrivacyAdversary 3 (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) :=
      { corrupt := ∅
        run := fun _ _ => do
          let sigOpt ← ProbOracleComp.query
            (spec := PrivacySpec 3 (ZMod 5) (ZMod 5) (ZMod 5)) (.inr (2, {0}, {1, 2}))
          return sigOpt.isSome }
    ProbComp.eval (shamir23Scheme.privacyExperiment A false) = PMF.pure false ∧
    ProbComp.eval (shamir23Scheme.privacyExperiment A true) = PMF.pure false ∧
    shamir23Scheme.privacyAdvantage A = 0 := by
  have hunauth : ¬ (shamir23Scheme.access.authorized ({0} : Finset (Fin 3)) ∧
      shamir23Scheme.access.authorized ({1, 2} : Finset (Fin 3))) := by decide
  have hempty : ¬ shamir23Scheme.access.authorized (∅ : Finset (Fin 3)) := by decide
  have hrun : ∀ b : Bool,
      ProbComp.eval (shamir23Scheme.privacyExperiment
        { corrupt := ∅
          run := fun _ _ => do
            let sigOpt ← ProbOracleComp.query
              (spec := PrivacySpec 3 (ZMod 5) (ZMod 5) (ZMod 5)) (.inr (2, {0}, {1, 2}))
            return sigOpt.isSome } b) = PMF.pure false := by
    intro b
    simp only [ThresholdScheme.privacyExperiment, ite_eq_right hempty,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure, privacyOracle,
      ite_eq_right hunauth, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      Option.isSome_none]
    rw [PMF.bind_const]
  exact ⟨hrun false, hrun true, by
    simp only [ThresholdScheme.privacyAdvantage, Experiment.advantage, hrun false, hrun true]
    simp⟩

/-- Coalition-tagged `(2, 3)` ATS obtained by wrapping `shamir23Scheme`. -/
@[expose] noncomputable def shamir23ATS :
    AccountableScheme 3 (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (Finset (Fin 3) × ZMod 5) :=
  AccountableScheme.tagCoalition shamir23Scheme

/-- Decidable threshold predicate for `shamir23ATS`. -/
local instance : DecidablePred shamir23ATS.access.authorized :=
  inferInstanceAs (DecidablePred (AccessStructure.threshold (Fin 3) 2).authorized)

/-- `shamir23ATS` satisfies `TraceCorrect` and `TraceSound`, and separates ATS from PTS with
advantage `1` on `{0, 1}` vs `{1, 2}`. -/
theorem shamir23ATS_trace_and_separation :
    shamir23ATS.TraceCorrect ∧
    shamir23ATS.TraceSound ∧
    shamir23ATS.trace 3 2 ({0, 1}, 4) = some {0, 1} ∧
    shamir23ATS.trace 3 2 ({1, 2}, 4) = some {1, 2} ∧
    shamir23ATS.verify 3 2 (∅, 4) = false ∧
    shamir23ATS.trace 3 2 (∅, 4) = none ∧
    shamir23ATS.toThresholdScheme.privacyAdvantage
      (AccountableScheme.traceSubsetAdversary shamir23ATS {0, 1} {1, 2} 2) = 1 := by
  have hc : shamir23ATS.TraceCorrect :=
    AccountableScheme.tagCoalition_traceCorrect shamir23Scheme shamir23Scheme_correct
  have hs : shamir23ATS.TraceSound := AccountableScheme.tagCoalition_traceSound shamir23Scheme
  have hsub : shamir23ATS.TraceSubsetCorrect :=
    AccountableScheme.traceCorrect_implies_traceSubsetCorrect hc
  have hsep : shamir23ATS.toThresholdScheme.privacyAdvantage
      (AccountableScheme.traceSubsetAdversary shamir23ATS {0, 1} {1, 2} 2) = 1 :=
    AccountableScheme.privacyAdvantage_traceSubsetAdversary_eq_one shamir23ATS hsub
      (by decide) (by decide) (by decide) (by decide) 2
  refine ⟨hc, hs, ?_, ?_, ?_, ?_, hsep⟩
  · simp only [shamir23ATS, AccountableScheme.tagCoalition, shamir23Scheme]
    decide
  · simp only [shamir23ATS, AccountableScheme.tagCoalition, shamir23Scheme]
    decide
  · simp only [shamir23ATS, AccountableScheme.tagCoalition, shamir23Scheme]
    decide
  · simp only [shamir23ATS, AccountableScheme.tagCoalition, shamir23Scheme]
    decide

/-- Unanimous `(3, 3)` Shamir threshold scheme (`AccessStructure.threshold (Fin 3) 3`). -/
@[expose] noncomputable def shamir33Scheme :
    ThresholdScheme 3 (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) :=
  { shamir23Scheme with access := AccessStructure.threshold (Fin 3) 3 }

/-- Decidable threshold predicate for `shamir33Scheme`. -/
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

/-- At `t = n = 3` (`AccessStructure.threshold (Fin 3) 3`), accountability (`TraceCorrect`) and
perfect PTS privacy (`privacyAdvantage = 0`) coexist because `Finset.univ` is the unique
authorized coalition. -/
@[expose] noncomputable def shamir33ATS :
    AccountableScheme 3 (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (Finset (Fin 3) × ZMod 5) :=
  AccountableScheme.tagCoalition shamir33Scheme

/-- Decidable threshold predicate for `shamir33ATS`. -/
local instance : DecidablePred shamir33ATS.access.authorized :=
  inferInstanceAs (DecidablePred (AccessStructure.threshold (Fin 3) 3).authorized)

theorem shamir33ATS_coexistence
    (A : PrivacyAdversary 3 (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (Finset (Fin 3) × ZMod 5)) :
    shamir33ATS.TraceCorrect ∧ shamir33ATS.toThresholdScheme.privacyAdvantage A = 0 :=
  ⟨AccountableScheme.tagCoalition_traceCorrect shamir33Scheme shamir33Scheme_correct,
    shamir33ATS.toThresholdScheme.privacyAdvantage_eq_zero_of_threshold_n rfl A⟩

/-- Trivial framing boundary scheme: `verify` always accepts and `trace` always blames `{0, 1}`. -/
@[expose] def framableATS : AccountableScheme 3 Unit Unit (ZMod 5) Unit Unit where
  access := AccessStructure.threshold (Fin 3) 2
  keyGen := pure ((), fun _ => ())
  shareSign _ _ := pure ()
  combine _ _ _ _ := pure (some ())
  verify _ _ _ := true
  trace _ _ _ := some {0, 1}

/-- Decidable threshold predicate for `framableATS`. -/
local instance : DecidablePred framableATS.access.authorized :=
  inferInstanceAs (DecidablePred (AccessStructure.threshold (Fin 3) 2).authorized)

/-- Zero-query framing succeeds with probability `1` when targeting `victim = 0 ∈ {0, 1}`, and
fails with probability `0` when targeting `victim = 2 ∉ {0, 1}`. -/
theorem framableATS_victim_boundary :
    let A0 : AccountableScheme.VictimFramingAdversary 3 Unit Unit (ZMod 5) Unit Unit :=
      ⟨0, fun _ _ => pure (0, ())⟩
    let A2 : AccountableScheme.VictimFramingAdversary 3 Unit Unit (ZMod 5) Unit Unit :=
      ⟨2, fun _ _ => pure (0, ())⟩
    Experiment.succProbability (AccountableScheme.victimFramingExperiment framableATS A0) = 1 ∧
    Experiment.succProbability (AccountableScheme.victimFramingExperiment framableATS A2) = 0 := by
  constructor
  · exact AccountableScheme.succProbability_victimFraming_eq_one_of framableATS 0 0 ()
      fun _ _ _ => ⟨rfl, {0, 1}, rfl, by decide⟩
  · have hzero : ProbComp.eval (AccountableScheme.victimFramingExperiment framableATS
        ⟨2, fun _ _ => pure (0, ())⟩) = PMF.pure false := by
      simp [AccountableScheme.victimFramingExperiment, framableATS,
        ProbOracleComp.runLog_pure, ProbComp.eval_pure, AccountableScheme.victimFramingWin]
    simp [Experiment.succProbability, Game.succProbability, hzero]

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

/-- Decidable threshold predicate for `noTraceATS`. -/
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
      simp only [noTraceATS, ProbOracleComp.runLog_pure, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind, ThresholdScheme.unforgeWin, ThresholdScheme.queriedHonestParties]
      congr 1
    simp [Experiment.succProbability, Game.succProbability, hwin]
  · exact AccountableScheme.succProbability_victimFraming_eq_zero_of noTraceATS
      (fun _ _ _ => rfl) B

/-- Multi-victim vs. single-victim framing witness: on `framableATS` (`trace` blaming `{0, 1}`),
`B` targeting `victim = 0` and its `B.toCorrupt` embedding both win Attack Game 22.3 with
probability `1`, matching `eval_multiVictimFraming_toCorrupt` and the `unforgeExperiment` witness
for `corrupt = {1}`. -/
theorem sound_reduction_witness :
    let A : ThresholdScheme.CorruptAdversary 3 Unit Unit (ZMod 5) Unit Unit :=
      ⟨{1}, fun _ _ => pure (0, ())⟩
    let B : AccountableScheme.VictimFramingAdversary 3 Unit Unit (ZMod 5) Unit Unit :=
      ⟨0, fun _ _ => pure (0, ())⟩
    Experiment.succProbability (framableATS.toThresholdScheme.unforgeExperiment A) = 1 ∧
    Experiment.succProbability (AccountableScheme.victimFramingExperiment framableATS B) = 1 ∧
    Experiment.succProbability
      (AccountableScheme.multiVictimFramingExperiment framableATS B.toCorrupt) = 1 := by
  constructor
  · have hcorrupt : ¬ framableATS.access.authorized ({1} : Finset (Fin 3)) := by decide
    have hwin : ProbComp.eval (framableATS.toThresholdScheme.unforgeExperiment
        ⟨{1}, fun _ _ => pure (0, ())⟩) = PMF.pure true := by
      rw [ThresholdScheme.unforgeExperiment, ite_eq_right hcorrupt]
      simp only [framableATS, ProbOracleComp.runLog_pure, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind, ThresholdScheme.unforgeWin, ThresholdScheme.queriedHonestParties]
      congr 1
    simp [Experiment.succProbability, Game.succProbability, hwin]
  · have hb : Experiment.succProbability (AccountableScheme.victimFramingExperiment framableATS
        ⟨0, fun _ _ => pure (0, ())⟩) = 1 :=
      AccountableScheme.succProbability_victimFraming_eq_one_of framableATS 0 0 ()
        fun _ _ _ => ⟨rfl, {0, 1}, rfl, by decide⟩
    refine ⟨hb, ?_⟩
    have hev := AccountableScheme.eval_multiVictimFraming_toCorrupt framableATS
      ⟨0, fun _ _ => pure (0, ())⟩
    simpa [Experiment.succProbability, Game.succProbability, hev] using hb

end CslibFrontierTests.Crypto.ThresholdAccountablePrivate
