/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.MPC.Malicious
public import CslibFrontier.Languages.Probabilistic.Notation

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith

/-!
# Canonical Output-Delivery Security Hierarchy for Malicious MPC

This module defines the canonical malicious MPC output-delivery security hierarchy in `ℝ` /
`ℝ≥0` (keeping `ℝ≥0∞` private) extending `Cslib.Crypto.Protocols.MPC.Malicious`
([DodisRabin2007], Section 8.1.1, Definition 8.1, pp. 183–185 and Section 8.4.2, p. 194;
cf. [Goldreich2004], Chapter 7):

1. **Guaranteed Output Delivery (`GuaranteedOutputDelivery`):** all honest parties always receive
   the ideal functionality outputs with `blame = none`.
2. **Fairness (`DetectableFairSecurity` with blame, and `PlainFairSecurity` without blame):**
   the ideal adversary decides whether to abort *before* `f` is evaluated. `DetectableFairSecurity`
   additionally blames a corrupted member `cheater ∈ C` on abort, while `PlainFairSecurity` and
   `IdentifiableAbort` are incomparable branches between `GuaranteedOutputDelivery` and
   `SecureWithAbort .unanimous`.
3. **Security with Identifiable Abort (`IdentifiableAbort`):** the ideal adversary learns `y_C`
   first and then either delivers `y` to all honest parties (`blame = none`) or unanimously aborts
   all honest parties while blaming a member `cheater ∈ C` (`NoFalseAccusation`).
4. **Security with Abort (`SecureWithAbort`, `.unanimous` and `.selective`):** after learning
   `y_C`, the ideal adversary either delivers or aborts (unanimously or selectively).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.StatDistLe`: total-variation closeness in `ℝ` /
  `ℝ≥0` via `Pr[μ, E]`, equivalent to `Game.advantage ≤ ε` over all randomized distinguishers.
* `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.AbortDelivery`,
  `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.IdentifiableAbortOutcome`,
  `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.BlamedRealModel`,
  `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.IdentifiableAbortSimulator`,
  `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.UnanimousAbortSimulator`.
* `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.GuaranteedOutputDelivery`,
  `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.DetectableFairSecurity`,
  `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.PlainFairSecurity`,
  `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.IdentifiableAbort`,
  `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.SecureWithAbort`.

## Main results

* Linear identifiable-abort chain:
  `GuaranteedOutputDelivery.toDetectableFairSecurity`,
  `DetectableFairSecurity.toIdentifiableAbort`, `IdentifiableAbort.toUnanimousAbort`,
  `SecureWithAbort.toSelective`, `IdentifiableAbort.toSecureWithAbort`.
* Plain-fairness branch:
  `GuaranteedOutputDelivery.toPlainFairSecurity`, `DetectableFairSecurity.toPlainFairSecurity`,
  `PlainFairSecurity.toUnanimousAbort`, and exact unanimous promotion
  `SecureWithAbort.toUnanimous_of_all_isFair`.
* `IdentifiableAbort.prob_falseAccusation_le`,
  `IdentifiableAbort.succProbability_falseAccusation_le`,
  `IdentifiableAbort.prob_invalidIdAbort_le`,
  `GuaranteedOutputDelivery.succProbability_nonDelivery_le`.
* Strict reverse separations:
  `exists_fair_not_god`, `exists_identifiableAbort_not_fair`,
  `exists_unanimousAbort_not_identifiableAbort`, `exists_selectiveAbort_not_unanimousAbort`.

## References

* [Y. Dodis and T. Rabin, *Cryptography and Game Theory*][DodisRabin2007], Section 8.1.1
  (Definition 8.1, pp. 183–185) and Section 8.4.2 (detectable abort, p. 194).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Chapter 7 (locator not verified beyond chapter level).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.FairnessAndAbort

open Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Malicious
open Cslib.Probability
open scoped NNReal

universe v

/-! ### 1. Real-valued statistical closeness (`StatDistLe`) -/

section StatDist

/-- Total-variation closeness in `ℝ` / `ℝ≥0`: two discrete distributions `μ, ν : PMF α` are
`ε`-close (`ε : ℝ≥0`) if every event `E : Set α` satisfies `|Pr[μ, E] - Pr[ν, E]| ≤ ε`.
Equivalent privately to `CloseTo μ ν (ε : ℝ≥0∞)` and publicly to uniform `Game.advantage ≤ ε`
over all randomized Boolean distinguishers (`statDistLe_iff_forall_advantage_bind_le`). -/
@[expose] def StatDistLe {α : Type} (μ ν : PMF α) (ε : ℝ≥0) : Prop :=
  ∀ E : Set α, |Pr[μ, E] - Pr[ν, E]| ≤ (ε : ℝ)

private theorem toOuterMeasure_ne_top {α : Type} (μ : PMF α) (E : Set α) :
    μ.toOuterMeasure E ≠ ⊤ := by
  have hle : μ.toOuterMeasure E ≤ 1 := by
    rw [PMF.toOuterMeasure_apply]
    calc ∑' a, E.indicator μ a ≤ ∑' a, μ a :=
          tsum_le_tsum fun a => Set.indicator_le_self E μ a
      _ = 1 := μ.tsum_coe
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hle

private theorem statDistLe_iff_closeTo {α : Type} {μ ν : PMF α} {ε : ℝ≥0} :
    StatDistLe μ ν ε ↔ CloseTo μ ν (ε : ENNReal) := by
  constructor
  · intro h E
    have hE := (abs_sub_le_iff.mp (h E)).1
    have hμ : μ.toOuterMeasure E ≠ ⊤ := toOuterMeasure_ne_top μ E
    have hν : ν.toOuterMeasure E ≠ ⊤ := toOuterMeasure_ne_top ν E
    rw [← ENNReal.toReal_le_toReal hμ (ENNReal.add_ne_top.mpr ⟨hν, ENNReal.coe_ne_top⟩),
      ENNReal.toReal_add hν ENNReal.coe_ne_top, ENNReal.coe_toReal]
    linarith
  · intro h E
    have h1 : Pr[μ, E] ≤ Pr[ν, E] + (ε : ℝ) := by
      have hν : ν.toOuterMeasure E ≠ ⊤ := toOuterMeasure_ne_top ν E
      have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hν, ENNReal.coe_ne_top⟩) (h E)
      rwa [ENNReal.toReal_add hν ENNReal.coe_ne_top, ENNReal.coe_toReal] at hle
    have h2 : Pr[ν, E] ≤ Pr[μ, E] + (ε : ℝ) := by
      have hμ : μ.toOuterMeasure E ≠ ⊤ := toOuterMeasure_ne_top μ E
      have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hμ, ENNReal.coe_ne_top⟩) (h.symm E)
      rwa [ENNReal.toReal_add hμ ENNReal.coe_ne_top, ENNReal.coe_toReal] at hle
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Every distribution is `0`-close to itself. -/
@[simp]
theorem StatDistLe.refl {α : Type} (μ : PMF α) : StatDistLe μ μ 0 := fun E => by simp

/-- `StatDistLe` is symmetric. -/
theorem StatDistLe.symm {α : Type} {μ ν : PMF α} {ε : ℝ≥0} (h : StatDistLe μ ν ε) :
    StatDistLe ν μ ε := fun E => by
  rw [abs_sub_comm]
  exact h E

/-- `StatDistLe` satisfies the triangle inequality in `ℝ≥0`. -/
theorem StatDistLe.trans {α : Type} {μ ξ ν : PMF α} {ε₁ ε₂ : ℝ≥0}
    (h₁ : StatDistLe μ ξ ε₁) (h₂ : StatDistLe ξ ν ε₂) : StatDistLe μ ν (ε₁ + ε₂) := fun E => by
  calc |Pr[μ, E] - Pr[ν, E]|
      = |(Pr[μ, E] - Pr[ξ, E]) + (Pr[ξ, E] - Pr[ν, E])| := by ring_nf
    _ ≤ |Pr[μ, E] - Pr[ξ, E]| + |Pr[ξ, E] - Pr[ν, E]| := abs_add_le _ _
    _ ≤ (ε₁ : ℝ) + (ε₂ : ℝ) := add_le_add (h₁ E) (h₂ E)
    _ = ((ε₁ + ε₂ : ℝ≥0) : ℝ) := by push_cast; rfl

/-- Monotonicity of `StatDistLe` in the error bound `ε : ℝ≥0`. -/
theorem StatDistLe.mono {α : Type} {μ ν : PMF α} {ε₁ ε₂ : ℝ≥0}
    (h : StatDistLe μ ν ε₁) (hle : ε₁ ≤ ε₂) : StatDistLe μ ν ε₂ := fun E =>
  (h E).trans (by exact_mod_cast hle)

/-- Deterministic postprocessing preserves `StatDistLe`. -/
theorem StatDistLe.map {α β : Type} {μ ν : PMF α} {ε : ℝ≥0}
    (h : StatDistLe μ ν ε) (f : α → β) : StatDistLe (μ.map f) (ν.map f) ε :=
  statDistLe_iff_closeTo.mpr ((statDistLe_iff_closeTo.mp h).map f)

/-- Randomized postprocessing by a common kernel preserves `StatDistLe`. -/
theorem StatDistLe.bind_left {α β : Type} {μ ν : PMF α} {ε : ℝ≥0}
    (h : StatDistLe μ ν ε) (k : α → PMF β) : StatDistLe (μ.bind k) (ν.bind k) ε :=
  statDistLe_iff_closeTo.mpr ((statDistLe_iff_closeTo.mp h).bind_left k)

/-- Pointwise `ε`-closeness of continuations on `μ.support` transfers across `PMF.bind`. -/
theorem StatDistLe.bind_right {α β : Type} (μ : PMF α) {k₁ k₂ : α → PMF β} {ε : ℝ≥0}
    (h : ∀ a ∈ μ.support, StatDistLe (k₁ a) (k₂ a) ε) :
    StatDistLe (μ.bind k₁) (μ.bind k₂) ε :=
  statDistLe_iff_closeTo.mpr (CloseTo.bind_right μ fun a ha => statDistLe_iff_closeTo.mp (h a ha))

/-- Two distributions with `StatDistLe μ ν 0` are identical. -/
theorem StatDistLe.eq_of_zero {α : Type} {μ ν : PMF α} (h : StatDistLe μ ν 0) : μ = ν := by
  have hc := statDistLe_iff_closeTo.mp h
  ext x
  have h1 := hc {x}
  have h2 := hc.symm {x}
  simp only [PMF.toOuterMeasure_apply_singleton, ENNReal.coe_zero, add_zero] at h1 h2
  exact le_antisymm h1 h2

/-- `StatDistLe` at error `0` is equivalent to exact `PMF` equality. -/
@[simp, scoped grind =]
theorem statDistLe_zero_iff {α : Type} {μ ν : PMF α} : StatDistLe μ ν 0 ↔ μ = ν :=
  ⟨StatDistLe.eq_of_zero, fun h => h ▸ StatDistLe.refl μ⟩

/-- `StatDistLe` bounds `Game.advantage` for every randomized distinguisher `D : α → Game`. -/
theorem StatDistLe.advantage_bind_le {α : Type} {μ ν : PMF α} {ε : ℝ≥0}
    (h : StatDistLe μ ν ε) (D : α → Game) : Game.advantage (μ.bind D) (ν.bind D) ≤ ε :=
  Game.advantage_bind_le_of_closeTo (statDistLe_iff_closeTo.mp h) D

/-- `StatDistLe` bounds `Game.advantage` for every deterministic Boolean test `f : α → Bool`. -/
theorem StatDistLe.advantage_map_le {α : Type} {μ ν : PMF α} {ε : ℝ≥0}
    (h : StatDistLe μ ν ε) (f : α → Bool) : Game.advantage (μ.map f) (ν.map f) ≤ ε :=
  Game.advantage_map_le_of_closeTo (statDistLe_iff_closeTo.mp h) f

/-- Variational equivalence between `StatDistLe` and uniform `Game.advantage` over all randomized
Boolean distinguishers. -/
theorem statDistLe_iff_forall_advantage_bind_le {α : Type} {μ ν : PMF α} {ε : ℝ≥0} :
    StatDistLe μ ν ε ↔ ∀ D : α → Game, Game.advantage (μ.bind D) (ν.bind D) ≤ ε :=
  statDistLe_iff_closeTo.trans Game.closeTo_iff_forall_advantage_bind_le

/-- If `μ` and `ν` are `ε`-close and `P` holds everywhere on `ν.support`, then the `μ`-probability
of `¬ P` is at most `ε`. -/
theorem StatDistLe.prob_not_le_of_support {α : Type} {μ ν : PMF α} {ε : ℝ≥0}
    {P : α → Prop} (h : StatDistLe μ ν ε) (hsupp : ∀ x ∈ ν.support, P x) :
    Pr[μ, {x | ¬ P x}] ≤ (ε : ℝ) := by
  have hzero : ν.toOuterMeasure {x | ¬ P x} = 0 :=
    Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support ν fun x hx hmem =>
      hmem (hsupp x hx)
  have hE := h {x | ¬ P x}
  rw [hzero, ENNReal.toReal_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hE
  exact hE

/-- If `μ` and `ν` are `ε`-close and `f` returns `false` everywhere on `ν.support`, then
`Game.succProbability (μ.map f) ≤ ε`. -/
theorem StatDistLe.succProbability_map_le_of_support {α : Type} {μ ν : PMF α} {ε : ℝ≥0}
    {f : α → Bool} (h : StatDistLe μ ν ε) (hsupp : ∀ x ∈ ν.support, f x = false) :
    Game.succProbability (μ.map f) ≤ ε := by
  have htrue : (ν.map f) true = 0 := by
    rw [PMF.map_apply, tsum_eq_zero_iff]
    intro x
    by_cases hx : x ∈ ν.support
    · simp [hsupp x hx]
    · simp [(PMF.apply_eq_zero_iff ν x).mpr hx]
  have hpure : ν.map f = PMF.pure false := by
    ext b
    cases b with
    | true => simpa using htrue
    | false =>
      have hsum := Cslib.Probability.PMF.apply_true_add_apply_false (ν.map f)
      rw [htrue, zero_add] at hsum
      simpa using hsum
  simpa [hpure] using h.advantage_map_le f

/-- Coupling outside a bad event: if `f₁` and `f₂` agree on every sample outside `bad` and
`Pr[μ, bad] ≤ ε`, then `μ.map f₁` and `μ.map f₂` are within `StatDistLe _ _ ε`. -/
theorem StatDistLe.of_map_eq_off_bad {α β : Type} (μ : PMF α) (f₁ f₂ : α → β)
    (bad : Set α) {ε : ℝ≥0} (hagree : ∀ x, x ∉ bad → f₁ x = f₂ x)
    (hbad : Pr[μ, bad] ≤ (ε : ℝ)) :
    StatDistLe (μ.map f₁) (μ.map f₂) ε := by
  have hbad_enn : μ.toOuterMeasure bad ≤ (ε : ENNReal) := by
    rw [← ENNReal.toReal_le_toReal (toOuterMeasure_ne_top μ bad) ENNReal.coe_ne_top,
      ENNReal.coe_toReal]
    exact hbad
  refine statDistLe_iff_closeTo.mpr fun E => ?_
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  have hsub : f₁ ⁻¹' E ⊆ (f₂ ⁻¹' E) ∪ bad := fun x hx => by
    by_cases hxb : x ∈ bad
    · exact Or.inr hxb
    · exact Or.inl (by simpa [Set.mem_preimage, hagree x hxb] using hx)
  calc μ.toOuterMeasure (f₁ ⁻¹' E)
      ≤ μ.toOuterMeasure ((f₂ ⁻¹' E) ∪ bad) := μ.toOuterMeasure.mono hsub
    _ ≤ μ.toOuterMeasure (f₂ ⁻¹' E) + μ.toOuterMeasure bad :=
        MeasureTheory.measure_union_le _ _
    _ ≤ μ.toOuterMeasure (f₂ ⁻¹' E) + (ε : ENNReal) := add_le_add le_rfl hbad_enn

/-- Construct `StatDistLe μ ν ε` (in `ℝ≥0`) from a universal `ℝ≥0` distinguishing-advantage bound
across all Boolean tests `D : α → Game`. -/
theorem StatDistLe.of_forall_advantage_bind_le {α : Type} {μ ν : PMF α} {ε : ℝ≥0}
    (h : ∀ D : α → Game, Game.advantage (μ.bind D) (ν.bind D) ≤ ε) : StatDistLe μ ν ε :=
  statDistLe_iff_forall_advantage_bind_le.mpr h

/-- Upper-bound event probability under `μ` by event probability under `ν` plus `ε`. -/
theorem StatDistLe.prob_le_add {α : Type} {μ ν : PMF α} {ε : ℝ≥0}
    (h : StatDistLe μ ν ε) (E : Set α) : Pr[μ, E] ≤ Pr[ν, E] + (ε : ℝ) := by
  have hE := (abs_sub_le_iff.mp (h E)).1
  linarith

scoped grind_pattern StatDistLe.prob_le_add => StatDistLe μ ν ε, Pr[μ, E]

end StatDist

/-! ### 2. Canonical Output-Delivery Security Hierarchy -/

section Hierarchy

/-- Abort delivery discipline for security with abort:
* `selective`: a corrupted coalition may selectively deliver outputs to a subset of honest parties
  while aborting others (matching `MPC.Malicious.idealWithAbort`);
* `unanimous`: either all honest parties receive outputs or all honest parties abort. -/
inductive AbortDelivery where
  | selective
  | unanimous
  deriving DecidableEq, Repr

/-- Joint execution outcome of an MPC protocol with **identifiable abort (ID-Abort)**: pairs an
`ExecutionOutcome` (honest parties' optional outputs and adversary output) with a unanimous public
blame index `blame : Option ι` identifying a cheater on abort (`none` on delivery). -/
@[ext] structure IdentifiableAbortOutcome (ι : Type) (Out : ι → Type) (C : Finset ι)
    (AdvOut : Type) where
  /-- Honest-party outputs (`none` on abort) and adversary output. -/
  outcome : ExecutionOutcome ι Out C AdvOut
  /-- Unanimous blamed party on abort (`some cheater`), or `none` on delivery. -/
  blame : Option ι

namespace IdentifiableAbortOutcome

variable {ι : Type} {Out : ι → Type} {C : Finset ι} {AdvOut : Type}

/-- Convert an `IdentifiableAbortOutcome` into `MPC.Malicious.DetectableOutcome`. -/
@[expose] def toDetectable (o : IdentifiableAbortOutcome ι Out C AdvOut) :
    DetectableOutcome ι Out C AdvOut :=
  ⟨o.outcome, o.blame⟩

/-- Convert an `MPC.Malicious.DetectableOutcome` into `IdentifiableAbortOutcome`. -/
@[expose] def ofDetectable (d : DetectableOutcome ι Out C AdvOut) :
    IdentifiableAbortOutcome ι Out C AdvOut :=
  ⟨d.outcome, d.blame⟩

/-- Round-trip `toDetectable ∘ ofDetectable = id`. -/
@[simp, scoped grind =]
theorem toDetectable_ofDetectable (d : DetectableOutcome ι Out C AdvOut) :
    (ofDetectable d).toDetectable = d := rfl

/-- Round-trip `ofDetectable ∘ toDetectable = id`. -/
@[simp, scoped grind =]
theorem ofDetectable_toDetectable (o : IdentifiableAbortOutcome ι Out C AdvOut) :
    ofDetectable o.toDetectable = o := rfl

/-- Projection of `ofDetectable` onto `outcome`. -/
@[simp, scoped grind =]
theorem outcome_ofDetectable (d : DetectableOutcome ι Out C AdvOut) :
    (ofDetectable d).outcome = d.outcome := rfl

/-- Projection of `ofDetectable` onto `blame`. -/
@[simp, scoped grind =]
theorem blame_ofDetectable (d : DetectableOutcome ι Out C AdvOut) :
    (ofDetectable d).blame = d.blame := rfl

/-- Clean delivery: every honest party receives an output and no party is blamed. -/
@[expose] def Delivered (o : IdentifiableAbortOutcome ι Out C AdvOut) : Prop :=
  o.outcome.Delivered ∧ o.blame = none

/-- Unanimous identifiable abort: all honest parties abort and unanimously blame a corrupted party
`cheater ∈ C`. -/
@[expose] def AbortedWithBlame (o : IdentifiableAbortOutcome ι Out C AdvOut) : Prop :=
  o.outcome.Aborted ∧ ∃ cheater ∈ C, o.blame = some cheater

/-- Zero false accusation: whenever any party `cheater` is blamed, it belongs to the corrupted
coalition `C` (no honest party is ever framed). -/
@[expose] def NoFalseAccusation (o : IdentifiableAbortOutcome ι Out C AdvOut) : Prop :=
  ∀ cheater : ι, o.blame = some cheater → cheater ∈ C

/-- Valid identifiable-abort outcome: either all honest parties receive outputs with `blame = none`,
or all honest parties abort and blame a member of `C`. -/
@[expose] def ValidIdAbort (o : IdentifiableAbortOutcome ι Out C AdvOut) : Prop :=
  o.Delivered ∨ o.AbortedWithBlame

/-- All-or-nothing honest delivery fairness for an `IdentifiableAbortOutcome`. -/
@[expose] def FairOutcome (o : IdentifiableAbortOutcome ι Out C AdvOut) : Prop :=
  o.outcome.IsFair

/-- Clean delivery implies valid identifiable-abort outcome. -/
theorem Delivered.validIdAbort {o : IdentifiableAbortOutcome ι Out C AdvOut} (h : o.Delivered) :
    o.ValidIdAbort := Or.inl h

/-- Unanimous blamed abort implies valid identifiable-abort outcome. -/
theorem AbortedWithBlame.validIdAbort {o : IdentifiableAbortOutcome ι Out C AdvOut}
    (h : o.AbortedWithBlame) : o.ValidIdAbort := Or.inr h

/-- Clean delivery satisfies `NoFalseAccusation`. -/
theorem Delivered.noFalseAccusation {o : IdentifiableAbortOutcome ι Out C AdvOut}
    (h : o.Delivered) : o.NoFalseAccusation := fun _ hc => by
  simp [h.2] at hc

/-- Unanimous blamed abort satisfies `NoFalseAccusation`. -/
theorem AbortedWithBlame.noFalseAccusation {o : IdentifiableAbortOutcome ι Out C AdvOut}
    (h : o.AbortedWithBlame) : o.NoFalseAccusation := fun cheater hc => by
  obtain ⟨_, p, hp, hpeq⟩ := h
  exact Option.some.inj (hc.symm.trans hpeq) ▸ hp

/-- Every valid identifiable-abort outcome satisfies `NoFalseAccusation`. -/
theorem ValidIdAbort.noFalseAccusation {o : IdentifiableAbortOutcome ι Out C AdvOut}
    (h : o.ValidIdAbort) : o.NoFalseAccusation :=
  h.elim Delivered.noFalseAccusation AbortedWithBlame.noFalseAccusation

/-- Every valid identifiable-abort outcome satisfies all-or-nothing honest fairness. -/
theorem ValidIdAbort.fairOutcome {o : IdentifiableAbortOutcome ι Out C AdvOut}
    (h : o.ValidIdAbort) : o.FairOutcome :=
  h.elim (fun hd => hd.1.isFair) (fun ha => ha.1.isFair)

end IdentifiableAbortOutcome

/-- Universe-polymorphic real-world malicious execution model emitting `IdentifiableAbortOutcome`
(honest outputs, adversary output, and unanimous public `blame : Option ι`). -/
structure BlamedRealModel (ι : Type) (In Out : ι → Type) where
  /-- Admitted real-world adversaries controlling static coalition `C`. -/
  Adv : Finset ι → Type v
  /-- Output type of adversary `A`. -/
  AdvOut : {C : Finset ι} → Adv C → Type
  /-- Real joint execution distribution over `IdentifiableAbortOutcome`. -/
  exec : {C : Finset ι} → (A : Adv C) → (∀ i, In i) →
    PMF (IdentifiableAbortOutcome ι Out C (AdvOut A))

namespace BlamedRealModel

variable {ι : Type} {In Out : ι → Type}

/-- Forget the `blame` field to view a `BlamedRealModel` as an `MPC.Malicious.RealModel`. -/
@[expose] noncomputable def toRealModel (real : BlamedRealModel.{v} ι In Out) :
    RealModel.{0, v} ι In Out where
  Adv := real.Adv
  AdvOut := real.AdvOut
  exec A t := (real.exec A t).map IdentifiableAbortOutcome.outcome

/-- Convert a `BlamedRealModel.{0}` to `MPC.Malicious.DetectableFairModel.{0}`. -/
@[expose] noncomputable def toDetectableFairModel (real : BlamedRealModel.{0} ι In Out) :
    DetectableFairModel.{0} ι In Out where
  Adv := real.Adv
  AdvOut := real.AdvOut
  exec A t := (real.exec A t).map IdentifiableAbortOutcome.toDetectable

/-- Lift an `MPC.Malicious.DetectableFairModel.{0}` to `BlamedRealModel.{0}`. -/
@[expose] noncomputable def ofDetectableFairModel (real : DetectableFairModel.{0} ι In Out) :
    BlamedRealModel.{0} ι In Out where
  Adv := real.Adv
  AdvOut := real.AdvOut
  exec A t := (real.exec A t).map IdentifiableAbortOutcome.ofDetectable

/-- Projection lemma for `toRealModel.Adv`. -/
@[simp, scoped grind =]
theorem toRealModel_Adv (real : BlamedRealModel.{v} ι In Out) :
    real.toRealModel.Adv = real.Adv := rfl

/-- Projection lemma for `toRealModel.exec`. -/
@[simp, scoped grind =]
theorem toRealModel_exec (real : BlamedRealModel.{v} ι In Out) {C : Finset ι} (A : real.Adv C)
    (t : ∀ i, In i) :
    real.toRealModel.exec A t = (real.exec A t).map IdentifiableAbortOutcome.outcome := rfl

end BlamedRealModel

/-! #### Ideal simulators and executions across the 4-level hierarchy -/

/-- Ideal execution for **guaranteed output delivery (GOD)**: evaluates `f` and delivers outputs to
every honest party with `blame = none`. -/
@[expose] noncomputable def idealGOD {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type}
    (S : DeliverySimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    PMF (IdentifiableAbortOutcome ι Out C AdvOut) :=
  (idealDelivery f C S t).map fun o => ⟨o, none⟩

/-- Ideal execution for **fairness (with identifiable abort)**: lifts `idealFairDetectable` into
`IdentifiableAbortOutcome` so early abort occurs *before* `f` is evaluated and blames a corrupted
party `cheater ∈ C`. -/
@[expose] noncomputable def idealFairBlamed {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type}
    (S : DetectableFairSimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    PMF (IdentifiableAbortOutcome ι Out C AdvOut) :=
  (idealFairDetectable f C S t).map IdentifiableAbortOutcome.ofDetectable

/-- Ideal-world simulator for **security with identifiable abort (ID-Abort)**: chooses effective
coalition inputs `t'C`, receives `C`'s ideal outputs `y_C` from `f` *first*, and then either
delivers `y` to all honest parties (`Sum.inr a`, `blame = none`) or aborts all honest parties while
unanimously blaming a corrupted member `cheater : C` (`Sum.inl (cheater, a)`). Because `C` is
empty when `C = ∅`, all-honest executions necessarily deliver. -/
structure IdentifiableAbortSimulator (ι : Type) (In Out : ι → Type)
    (C : Finset ι) (AdvOut : Type) where
  /-- Simulator internal state passed from input choice to post-output delivery/abort choice. -/
  State : Type
  /-- Choose effective coalition inputs and internal state given `C`'s true inputs. -/
  chooseInput : ((i : C) → In i.val) → PMF (((i : C) → Option (In i.val)) × State)
  /-- After learning `C`'s ideal outputs `y_C`, either unanimously abort while blaming
  `cheater : C` (`Sum.inl (cheater, a)`) or deliver outputs to all honest parties (`Sum.inr a`). -/
  decideOutcome : State → ((i : C) → Out i.val) → PMF (Sum (C × AdvOut) AdvOut)

/-- Ideal execution `IDEAL_{S, f}^{id-abort}(t)` for **security with identifiable abort**. -/
@[expose] noncomputable def idealIdentifiableAbort {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type}
    (S : IdentifiableAbortSimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    PMF (IdentifiableAbortOutcome ι Out C AdvOut) :=
  (S.chooseInput (fun i => t i.val)).bind fun ⟨t'C, st⟩ =>
    (f (patchOptInput C t t'C)).bind fun y =>
      (S.decideOutcome st (fun i => y i.val)).map fun dec =>
        match dec with
        | .inl ⟨cheater, a⟩ => ⟨⟨fun _ _ => none, a⟩, some cheater.val⟩
        | .inr a => ⟨⟨fun i _ => some (y i), a⟩, none⟩

/-- Ideal-world simulator for **security with unanimous abort**: chooses effective inputs `t'C`,
receives `C`'s ideal outputs `y_C`, and then chooses a single delivery flag `deliv : Bool` shared
by all honest parties (`true` = all receive outputs, `false` = all abort when `C.Nonempty`). -/
structure UnanimousAbortSimulator (ι : Type) (In Out : ι → Type)
    (C : Finset ι) (AdvOut : Type) where
  /-- Simulator internal state. -/
  State : Type
  /-- Choose effective coalition inputs and internal state. -/
  chooseInput : ((i : C) → In i.val) → PMF (((i : C) → Option (In i.val)) × State)
  /-- After learning `C`'s ideal outputs, choose a unanimous delivery flag and `AdvOut`. -/
  decideUnanimous : State → ((i : C) → Out i.val) → PMF (Bool × AdvOut)

/-- Ideal execution `IDEAL_{S, f}^{u-abort}(t)` for **security with unanimous abort**. -/
@[expose] noncomputable def idealUnanimousAbort {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type}
    (S : UnanimousAbortSimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    PMF (ExecutionOutcome ι Out C AdvOut) :=
  (S.chooseInput (fun i => t i.val)).bind fun ⟨t'C, st⟩ =>
    (f (patchOptInput C t t'C)).bind fun y =>
      (S.decideUnanimous st (fun i => y i.val)).map fun ⟨deliv, a⟩ =>
        ⟨fun i _ => if C.Nonempty then (if deliv then some (y i) else none) else some (y i), a⟩

/-- Simulator type indexed by `AbortDelivery` (`selective` vs. `unanimous`). -/
abbrev AbortModeSimulator (mode : AbortDelivery) (ι : Type) (In Out : ι → Type)
    (C : Finset ι) (AdvOut : Type) : Type 1 :=
  match mode with
  | .selective => AbortSimulator ι In Out C AdvOut
  | .unanimous => UnanimousAbortSimulator ι In Out C AdvOut

/-- Ideal execution indexed by `AbortDelivery` (`selective` = `Malicious.idealWithAbort`,
`unanimous` = `idealUnanimousAbort`). -/
@[expose] noncomputable def idealAbortWithMode {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    (mode : AbortDelivery) (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type} :
    AbortModeSimulator mode ι In Out C AdvOut → (∀ i, In i) →
      PMF (ExecutionOutcome ι Out C AdvOut) :=
  match mode with
  | .selective => idealWithAbort f C
  | .unanimous => idealUnanimousAbort f C

/-! #### Exact zero-loss simulator embeddings -/

/-- Embed a `DeliverySimulator` into `DetectableFairSimulator` by never aborting. -/
@[expose] noncomputable def deliveryToDetectableFair {ι : Type} {In Out : ι → Type}
    {C : Finset ι} {AdvOut : Type} (S : DeliverySimulator ι In Out C AdvOut) :
    DetectableFairSimulator ι In Out C AdvOut where
  AbortState := PEmpty
  DeliverState := S.State
  chooseAction tC := (S.chooseInput tC).map Sum.inr
  finishAbort := PEmpty.elim
  finishDeliver := S.finish

/-- Embedding a `DeliverySimulator` into `DetectableFairSimulator` preserves exact ideal laws. -/
@[simp, scoped grind =]
theorem idealFairBlamed_deliveryToDetectableFair {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type}
    (S : DeliverySimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    idealFairBlamed f C (deliveryToDetectableFair S) t = idealGOD f C S t := by
  simp [idealFairBlamed, idealGOD, idealFairDetectable, idealDelivery, deliveryToDetectableFair,
    IdentifiableAbortOutcome.ofDetectable, pmf_norm]

/-- Embed a `DetectableFairSimulator` into `IdentifiableAbortSimulator`: on early abort
`Sum.inl (p, sa)`, submit `⊥` (`none`) for coalition `C`, ignore `y_C`, and abort blaming `p`;
on delivery `Sum.inr (t'C, sd)`, submit `t'C` and deliver to all honest parties. -/
@[expose] noncomputable def detectableFairToIdAbort {ι : Type} {In Out : ι → Type}
    {C : Finset ι} {AdvOut : Type} (S : DetectableFairSimulator ι In Out C AdvOut) :
    IdentifiableAbortSimulator ι In Out C AdvOut where
  State := Sum (C × S.AbortState) S.DeliverState
  chooseInput tC := (S.chooseAction tC).map fun act =>
    match act with
    | .inl ⟨p, sa⟩ => (fun _ => none, .inl ⟨p, sa⟩)
    | .inr ⟨t'C, sd⟩ => (t'C, .inr sd)
  decideOutcome st yC :=
    match st with
    | .inl ⟨p, sa⟩ => (S.finishAbort sa).map fun a => .inl ⟨p, a⟩
    | .inr sd => (S.finishDeliver sd yC).map Sum.inr

/-- Embedding a `DetectableFairSimulator` into `IdentifiableAbortSimulator` preserves exact laws. -/
@[simp, scoped grind =]
theorem idealIdentifiableAbort_detectableFairToIdAbort {ι : Type} {In Out : ι → Type}
    [DecidableEq ι] (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type}
    (S : DetectableFairSimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    idealIdentifiableAbort f C (detectableFairToIdAbort S) t = idealFairBlamed f C S t := by
  simp only [idealIdentifiableAbort, idealFairBlamed, idealFairDetectable,
    detectableFairToIdAbort, pmf_norm]
  peel_binds act
  cases act with
  | inl p =>
    rcases p with ⟨c, sa⟩
    simp only [pmf_norm, PMF.bind_const, IdentifiableAbortOutcome.ofDetectable]
  | inr p =>
    rcases p with ⟨t'C, sd⟩
    simp only [pmf_norm, IdentifiableAbortOutcome.ofDetectable]

/-- Forget the blamed cheater to embed an `IdentifiableAbortSimulator` into
`UnanimousAbortSimulator`. -/
@[expose] noncomputable def idAbortToUnanimous {ι : Type} {In Out : ι → Type}
    {C : Finset ι} {AdvOut : Type} (S : IdentifiableAbortSimulator ι In Out C AdvOut) :
    UnanimousAbortSimulator ι In Out C AdvOut where
  State := S.State
  chooseInput := S.chooseInput
  decideUnanimous st yC := (S.decideOutcome st yC).map fun dec =>
    match dec with
    | .inl ⟨_, a⟩ => (false, a)
    | .inr a => (true, a)

/-- Projecting `idealIdentifiableAbort` onto `outcome` coincides with `idealUnanimousAbort`. -/
@[simp, scoped grind =]
theorem map_outcome_idealIdentifiableAbort {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type}
    (S : IdentifiableAbortSimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    (idealIdentifiableAbort f C S t).map IdentifiableAbortOutcome.outcome =
      idealUnanimousAbort f C (idAbortToUnanimous S) t := by
  simp only [idealIdentifiableAbort, idealUnanimousAbort, idAbortToUnanimous, pmf_norm]
  peel_binds p
  peel_binds y
  peel_binds dec
  cases dec with
  | inl q =>
    have hne : C.Nonempty := ⟨q.1.val, q.1.property⟩
    simp [hne]
  | inr a => simp

/-- Embed a `FairSimulator` into `UnanimousAbortSimulator`. -/
@[expose] noncomputable def fairToUnanimous {ι : Type} {In Out : ι → Type}
    {C : Finset ι} {AdvOut : Type} (S : FairSimulator ι In Out C AdvOut) :
    UnanimousAbortSimulator ι In Out C AdvOut where
  State := Sum S.AbortState S.DeliverState
  chooseInput tC := (S.chooseAction tC).map fun act =>
    match act with
    | .inl sa => (fun _ => none, .inl sa)
    | .inr ⟨t'C, sd⟩ => (t'C, .inr sd)
  decideUnanimous st yC :=
    match st with
    | .inl sa => (S.finishAbort sa).map (false, ·)
    | .inr sd => (S.finishDeliver sd yC).map (true, ·)

/-- Embedding a `FairSimulator` into `UnanimousAbortSimulator` preserves exact ideal laws. -/
@[simp, scoped grind =]
theorem idealUnanimousAbort_fairToUnanimous {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type}
    (S : FairSimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    idealUnanimousAbort f C (fairToUnanimous S) t = idealFair f C S t := by
  simp only [idealUnanimousAbort, idealFair, fairToUnanimous, pmf_norm]
  peel_binds act
  cases act with
  | inl sa =>
    have hne : C.Nonempty := S.abort_nonempty _ sa act_mem
    simp only [hne, pmf_norm, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
  | inr p => simp only [pmf_norm, ↓reduceIte, ite_self]

/-- Embed a `UnanimousAbortSimulator` into `AbortSimulator` (selective abort). -/
@[expose] noncomputable def unanimousToSelective {ι : Type} {In Out : ι → Type}
    {C : Finset ι} {AdvOut : Type} (S : UnanimousAbortSimulator ι In Out C AdvOut) :
    AbortSimulator ι In Out C AdvOut where
  State := S.State
  chooseInput := S.chooseInput
  decideDelivery st yC := (S.decideUnanimous st yC).map fun ⟨deliv, a⟩ => (fun _ _ => deliv, a)

/-- Embedding a `UnanimousAbortSimulator` into `AbortSimulator` preserves exact ideal laws. -/
@[simp, scoped grind =]
theorem idealWithAbort_unanimousToSelective {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    (f : OptFunctionality ι In Out) (C : Finset ι) {AdvOut : Type}
    (S : UnanimousAbortSimulator ι In Out C AdvOut) (t : ∀ i, In i) :
    idealWithAbort f C (unanimousToSelective S) t = idealUnanimousAbort f C S t := by
  simp [idealWithAbort, idealUnanimousAbort, unanimousToSelective, pmf_norm]

/-! #### Support invariants of ideal executions -/

/-- Every supported outcome of `idealGOD` delivers all honest outputs with `blame = none`. -/
theorem delivered_of_mem_support_idealGOD {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    {f : OptFunctionality ι In Out} {C : Finset ι} {AdvOut : Type}
    {S : DeliverySimulator ι In Out C AdvOut} {t : ∀ i, In i}
    {o : IdentifiableAbortOutcome ι Out C AdvOut} (ho : o ∈ (idealGOD f C S t).support) :
    o.Delivered := by
  supp_cases ho [idealGOD, idealDelivery]
  exact ⟨fun _ _ => rfl, rfl⟩

/-- Every supported outcome of `idealIdentifiableAbort` satisfies `ValidIdAbort`. -/
theorem validIdAbort_of_mem_support_idealIdentifiableAbort {ι : Type} {In Out : ι → Type}
    [DecidableEq ι] {f : OptFunctionality ι In Out} {C : Finset ι} {AdvOut : Type}
    {S : IdentifiableAbortSimulator ι In Out C AdvOut} {t : ∀ i, In i}
    {o : IdentifiableAbortOutcome ι Out C AdvOut}
    (ho : o ∈ (idealIdentifiableAbort f C S t).support) : o.ValidIdAbort := by
  supp_cases ho [idealIdentifiableAbort] with ⟨_, -, _, -, dec, -, ho⟩
  cases dec with
  | inl q =>
    subst ho
    exact Or.inr ⟨fun _ _ => rfl, q.1.val, q.1.property, rfl⟩
  | inr a =>
    subst ho
    exact Or.inl ⟨fun _ _ => rfl, rfl⟩

/-- Every supported outcome of `idealIdentifiableAbort` satisfies `NoFalseAccusation`. -/
theorem noFalseAccusation_of_mem_support_idealIdentifiableAbort {ι : Type} {In Out : ι → Type}
    [DecidableEq ι] {f : OptFunctionality ι In Out} {C : Finset ι} {AdvOut : Type}
    {S : IdentifiableAbortSimulator ι In Out C AdvOut} {t : ∀ i, In i}
    {o : IdentifiableAbortOutcome ι Out C AdvOut}
    (ho : o ∈ (idealIdentifiableAbort f C S t).support) : o.NoFalseAccusation :=
  (validIdAbort_of_mem_support_idealIdentifiableAbort ho).noFalseAccusation

/-- Every supported outcome of `idealIdentifiableAbort` with `C = ∅` delivers all outputs. -/
theorem delivered_of_mem_support_idealIdentifiableAbort_empty {ι : Type} {In Out : ι → Type}
    [DecidableEq ι] {f : OptFunctionality ι In Out} {AdvOut : Type}
    {S : IdentifiableAbortSimulator ι In Out ∅ AdvOut} {t : ∀ i, In i}
    {o : IdentifiableAbortOutcome ι Out ∅ AdvOut}
    (ho : o ∈ (idealIdentifiableAbort f ∅ S t).support) : o.Delivered := by
  rcases validIdAbort_of_mem_support_idealIdentifiableAbort ho with hd | ⟨_, c, hc, _⟩
  · exact hd
  · exact (Finset.notMem_empty c hc).elim

/-- Every supported outcome of `idealUnanimousAbort` satisfies all-or-nothing honest delivery. -/
theorem isFair_of_mem_support_idealUnanimousAbort {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    {f : OptFunctionality ι In Out} {C : Finset ι} {AdvOut : Type}
    {S : UnanimousAbortSimulator ι In Out C AdvOut} {t : ∀ i, In i}
    {o : ExecutionOutcome ι Out C AdvOut} (ho : o ∈ (idealUnanimousAbort f C S t).support) :
    o.IsFair := by
  supp_cases ho [idealUnanimousAbort] with ⟨_, -, _, -, ⟨deliv, _⟩, -, rfl⟩
  by_cases hC : C.Nonempty
  · cases deliv
    · exact Or.inr fun _ _ => by simp [hC]
    · exact Or.inl fun _ _ => by simp [hC]
  · exact Or.inl fun _ _ => by simp [hC]

/-! #### The four canonical malicious MPC security notions (all in `ℝ≥0`) -/

/-- **Guaranteed Output Delivery (GOD)** with statistical error `ε : ℝ≥0` against coalitions of
size at most `k`: every honest party always receives the ideal output with `blame = none`. -/
@[expose] def GuaranteedOutputDelivery {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    (k : ℕ) (ε : ℝ≥0) (real : BlamedRealModel.{v} ι In Out)
    (f : OptFunctionality ι In Out) : Prop :=
  ∀ (C : Finset ι), C.card ≤ k → ∀ (A : real.Adv C),
    ∃ S : DeliverySimulator ι In Out C (real.AdvOut A),
      ∀ t : ∀ i, In i, StatDistLe (real.exec A t) (idealGOD f C S t) ε

/-- **Detectable Fair Security (fairness with identifiable abort)** with statistical error `ε : ℝ≥0`
against coalitions of size at most `k`: the ideal adversary must decide whether to abort (blaming a
member of `C`) *before* `f` is evaluated ([DodisRabin2007], Section 8.1.1 & Section 8.4.2). -/
@[expose] def DetectableFairSecurity {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    (k : ℕ) (ε : ℝ≥0) (real : BlamedRealModel.{v} ι In Out)
    (f : OptFunctionality ι In Out) : Prop :=
  ∀ (C : Finset ι), C.card ≤ k → ∀ (A : real.Adv C),
    ∃ S : DetectableFairSimulator ι In Out C (real.AdvOut A),
      ∀ t : ∀ i, In i, StatDistLe (real.exec A t) (idealFairBlamed f C S t) ε

/-- **Plain Fair Security** (without a `blame` field) on `MPC.Malicious.RealModel` with error
`ε : ℝ≥0` against coalitions of size at most `k`. -/
@[expose] def PlainFairSecurity {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    (k : ℕ) (ε : ℝ≥0) (real : RealModel.{0, v} ι In Out)
    (f : OptFunctionality ι In Out) : Prop :=
  ∀ (C : Finset ι), C.card ≤ k → ∀ (A : real.Adv C),
    ∃ S : FairSimulator ι In Out C (real.AdvOut A),
      ∀ t : ∀ i, In i, StatDistLe (real.exec A t) (idealFair f C S t) ε

/-- **Security with Identifiable Abort (ID-Abort)** with statistical error `ε : ℝ≥0` against
coalitions of size at most `k`: the ideal adversary may learn `y_C` first and then either deliver
`y` to all honest parties (`blame = none`) or unanimously abort all honest parties while blaming a
corrupted party `cheater ∈ C`. -/
@[expose] def IdentifiableAbort {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    (k : ℕ) (ε : ℝ≥0) (real : BlamedRealModel.{v} ι In Out)
    (f : OptFunctionality ι In Out) : Prop :=
  ∀ (C : Finset ι), C.card ≤ k → ∀ (A : real.Adv C),
    ∃ S : IdentifiableAbortSimulator ι In Out C (real.AdvOut A),
      ∀ t : ∀ i, In i, StatDistLe (real.exec A t) (idealIdentifiableAbort f C S t) ε

/-- **Security with Abort** (`mode = .unanimous` or `.selective`) with statistical error `ε : ℝ≥0`
against coalitions of size at most `k` on `MPC.Malicious.RealModel`. -/
@[expose] def SecureWithAbort {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    (mode : AbortDelivery) (k : ℕ) (ε : ℝ≥0) (real : RealModel.{0, v} ι In Out)
    (f : OptFunctionality ι In Out) : Prop :=
  ∀ (C : Finset ι), C.card ≤ k → ∀ (A : real.Adv C),
    ∃ S : AbortModeSimulator mode ι In Out C (real.AdvOut A),
      ∀ t : ∀ i, In i, StatDistLe (real.exec A t) (idealAbortWithMode mode f C S t) ε

/-! #### Concrete failure games and the strict implication chain -/

open Classical in
/-- Concrete game testing whether a `BlamedRealModel` execution falsely accuses an honest party
(`o.blame = some cheater` with `cheater ∉ C`). -/
@[expose] noncomputable def falseAccusationGame {ι : Type} {In Out : ι → Type}
    (real : BlamedRealModel.{v} ι In Out) {C : Finset ι} (A : real.Adv C) (t : ∀ i, In i) : Game :=
  (real.exec A t).map fun o => decide (¬ o.NoFalseAccusation)

open Classical in
/-- Concrete game testing whether a `BlamedRealModel` execution fails clean delivery
(`¬ o.Delivered`). -/
@[expose] noncomputable def nonDeliveryGame {ι : Type} {In Out : ι → Type}
    (real : BlamedRealModel.{v} ι In Out) {C : Finset ι} (A : real.Adv C) (t : ∀ i, In i) : Game :=
  (real.exec A t).map fun o => decide (¬ o.Delivered)

/-- **Hierarchy Step 1 (`GOD → DetectableFairSecurity`)**: guaranteed output delivery implies
detectable fair security with the same threshold `k` and error `ε : ℝ≥0`. -/
theorem GuaranteedOutputDelivery.toDetectableFairSecurity {ι : Type} {In Out : ι → Type}
    [DecidableEq ι] {k : ℕ} {ε : ℝ≥0} {real : BlamedRealModel.{v} ι In Out}
    {f : OptFunctionality ι In Out}
    (h : GuaranteedOutputDelivery k ε real f) : DetectableFairSecurity k ε real f := fun C hC A =>
  let ⟨S, hS⟩ := h C hC A
  ⟨deliveryToDetectableFair S, fun t => by
    simpa [idealFairBlamed_deliveryToDetectableFair] using hS t⟩

/-- **Hierarchy Step 2 (`DetectableFairSecurity → IdentifiableAbort`)**: detectable fair security
implies security with identifiable abort with the same threshold `k` and error `ε : ℝ≥0`. -/
theorem DetectableFairSecurity.toIdentifiableAbort {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : BlamedRealModel.{v} ι In Out} {f : OptFunctionality ι In Out}
    (h : DetectableFairSecurity k ε real f) : IdentifiableAbort k ε real f := fun C hC A =>
  let ⟨S, hS⟩ := h C hC A
  ⟨detectableFairToIdAbort S, fun t => by
    simpa [idealIdentifiableAbort_detectableFairToIdAbort] using hS t⟩

/-- Forgetting `blame` projects `DetectableFairSecurity` to `PlainFairSecurity` on
`real.toRealModel`. -/
theorem DetectableFairSecurity.toPlainFairSecurity {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : BlamedRealModel.{v} ι In Out} {f : OptFunctionality ι In Out}
    (h : DetectableFairSecurity k ε real f) : PlainFairSecurity k ε real.toRealModel f :=
  fun C hC A =>
    let ⟨S, hS⟩ := h C hC A
    ⟨S.toFairSimulator, fun t => by
      have hmap := (hS t).map IdentifiableAbortOutcome.outcome
      simpa [BlamedRealModel.toRealModel, idealFairBlamed, PMF.map_comp, Function.comp_def,
        map_outcome_idealFairDetectable] using hmap⟩

/-- **Plain-fairness branch (`GOD → PlainFairSecurity`)**: guaranteed output delivery implies plain
fair security on `real.toRealModel`. -/
theorem GuaranteedOutputDelivery.toPlainFairSecurity {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : BlamedRealModel.{v} ι In Out} {f : OptFunctionality ι In Out}
    (h : GuaranteedOutputDelivery k ε real f) : PlainFairSecurity k ε real.toRealModel f :=
  h.toDetectableFairSecurity.toPlainFairSecurity

/-- Plain fair security implies security with unanimous abort. -/
theorem PlainFairSecurity.toUnanimousAbort {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : RealModel.{0, v} ι In Out} {f : OptFunctionality ι In Out}
    (h : PlainFairSecurity k ε real f) : SecureWithAbort .unanimous k ε real f := fun C hC A =>
  let ⟨S, hS⟩ := h C hC A
  ⟨fairToUnanimous S, fun t => by
    simpa [idealAbortWithMode, idealUnanimousAbort_fairToUnanimous] using hS t⟩

/-- **Hierarchy Step 3 (`IdentifiableAbort → UnanimousAbort`)**: identifiable abort implies security
with unanimous abort on `real.toRealModel` with the same threshold `k` and error `ε : ℝ≥0`. -/
theorem IdentifiableAbort.toUnanimousAbort {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : BlamedRealModel.{v} ι In Out} {f : OptFunctionality ι In Out}
    (h : IdentifiableAbort k ε real f) :
    SecureWithAbort .unanimous k ε real.toRealModel f := fun C hC A =>
  let ⟨S, hS⟩ := h C hC A
  ⟨idAbortToUnanimous S, fun t => by
    have hmap := (hS t).map IdentifiableAbortOutcome.outcome
    simpa [BlamedRealModel.toRealModel, idealAbortWithMode,
      map_outcome_idealIdentifiableAbort] using hmap⟩

/-- **Hierarchy Step 4 (`UnanimousAbort → SelectiveAbort`)**: security with unanimous abort implies
security with selective abort with the same threshold `k` and error `ε : ℝ≥0`. -/
theorem SecureWithAbort.toSelective {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : RealModel.{0, v} ι In Out} {f : OptFunctionality ι In Out}
    (h : SecureWithAbort .unanimous k ε real f) :
    SecureWithAbort .selective k ε real f := fun C hC A =>
  let ⟨S, hS⟩ := h C hC A
  ⟨unanimousToSelective S, fun t => by
    simpa [idealAbortWithMode, idealWithAbort_unanimousToSelective] using hS t⟩

/-- Monotonicity of `SecureWithAbort` in error `ε` and antitonicity in threshold `k`. -/
theorem SecureWithAbort.mono {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    {mode : AbortDelivery} {k₁ k₂ : ℕ} {ε₁ ε₂ : ℝ≥0} {real : RealModel.{0, v} ι In Out}
    {f : OptFunctionality ι In Out} (h : SecureWithAbort mode k₂ ε₁ real f) (hk : k₁ ≤ k₂)
    (hε : ε₁ ≤ ε₂) : SecureWithAbort mode k₁ ε₂ real f := fun C hC A =>
  let ⟨S, hS⟩ := h C (hC.trans hk) A
  ⟨S, fun t => (hS t).mono hε⟩

/-- **Zero-loss promotion from `.selective` to `.unanimous`**: if a protocol is
`SecureWithAbort .selective k ε` and every outcome in its real-execution support is unanimous
(`o.IsFair`, i.e., either all honest parties receive outputs or all abort), then it satisfies
`SecureWithAbort .unanimous k ε` with the exact same error `ε`. -/
theorem SecureWithAbort.toUnanimous_of_all_isFair {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : RealModel.{0, v} ι In Out} {f : OptFunctionality ι In Out}
    (h : SecureWithAbort .selective k ε real f)
    (hfair : ∀ {C : Finset ι}, C.card ≤ k → ∀ (A : real.Adv C) (t : ∀ i, In i)
      {o : ExecutionOutcome ι Out C (real.AdvOut A)},
      o ∈ (real.exec A t).support → o.IsFair) :
    SecureWithAbort .unanimous k ε real f := by
  classical
  intro C hC A
  obtain ⟨S, hS⟩ := h C hC A
  let collapse : ExecutionOutcome ι Out C (real.AdvOut A) →
      ExecutionOutcome ι Out C (real.AdvOut A) := fun o =>
    if o.Delivered then o else ⟨fun _ _ => none, o.advOut⟩
  let Su : UnanimousAbortSimulator ι In Out C (real.AdvOut A) :=
    { State := S.State
      chooseInput := S.chooseInput
      decideUnanimous := fun st yC =>
        (S.decideDelivery st yC).map fun ⟨deliv, a⟩ =>
          (decide (∀ i (hi : i ∉ C), deliv i hi = true), a) }
  refine ⟨Su, fun t => ?_⟩
  have hreal : (real.exec A t).map collapse = real.exec A t := by
    refine (PMF.map_congr_on_support (real.exec A t) collapse id fun o ho => ?_).trans
      (PMF.map_id _)
    rcases hfair hC A t ho with hd | ha
    · exact ite_eq_left hd
    · by_cases hd : o.Delivered
      · exact ite_eq_left hd
      · dsimp only [collapse, id]
        rw [ite_eq_right hd]
        exact ExecutionOutcome.ext (funext fun i => funext fun hi => (ha i hi).symm) rfl
  have hideal : (idealWithAbort f C S t).map collapse = idealUnanimousAbort f C Su t := by
    simp only [idealWithAbort, idealUnanimousAbort, Su, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun ⟨t'C, st⟩ =>
      congrArg (PMF.bind _) (funext fun y =>
        congrArg (PMF.map · _) (funext fun ⟨deliv, a⟩ => ?_)))
    by_cases hCne : C.Nonempty
    · by_cases hall : ∀ i (hi : i ∉ C), deliv i hi = true
      · have hd : (⟨fun i hi => if C.Nonempty then (if deliv i hi then some (y i) else none)
            else some (y i), a⟩ : ExecutionOutcome ι Out C (real.AdvOut A)).Delivered :=
          fun i hi => by simp [hCne, hall i hi]
        dsimp only [collapse]
        rw [ite_eq_left hd]
        exact ExecutionOutcome.ext (funext fun i => funext fun hi => by simp [hCne, hall]) rfl
      · have hnd : ¬ (⟨fun i hi => if C.Nonempty then (if deliv i hi then some (y i) else none)
            else some (y i), a⟩ : ExecutionOutcome ι Out C (real.AdvOut A)).Delivered := by
          intro hd
          apply hall
          intro i hi
          have h1 := hd i hi
          by_cases hb : deliv i hi = true
          · exact hb
          · simp [hCne, hb] at h1
        dsimp only [collapse]
        rw [ite_eq_right hnd]
        simp only [hCne, hall, decide_false, Bool.false_eq_true, ↓reduceIte]
    · have hd : (⟨fun i hi => if C.Nonempty then (if deliv i hi then some (y i) else none)
          else some (y i), a⟩ : ExecutionOutcome ι Out C (real.AdvOut A)).Delivered :=
        fun i hi => by simp [hCne]
      dsimp only [collapse]
      rw [ite_eq_left hd]
      simp only [hCne, ↓reduceIte]
  have hmap := (hS t).map collapse
  simpa only [idealAbortWithMode, hreal, hideal] using hmap

/-- Identifiable abort implies security with selective abort. -/
theorem IdentifiableAbort.toSecureWithAbort {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : BlamedRealModel.{v} ι In Out} {f : OptFunctionality ι In Out}
    (h : IdentifiableAbort k ε real f) :
    SecureWithAbort .selective k ε real.toRealModel f :=
  h.toUnanimousAbort.toSelective

/-- Guaranteed output delivery implies identifiable abort. -/
theorem GuaranteedOutputDelivery.toIdentifiableAbort {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : BlamedRealModel.{v} ι In Out} {f : OptFunctionality ι In Out}
    (h : GuaranteedOutputDelivery k ε real f) : IdentifiableAbort k ε real f :=
  h.toDetectableFairSecurity.toIdentifiableAbort

/-- Guaranteed output delivery implies security with selective abort. -/
theorem GuaranteedOutputDelivery.toSecureWithAbort {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : BlamedRealModel.{v} ι In Out} {f : OptFunctionality ι In Out}
    (h : GuaranteedOutputDelivery k ε real f) :
    SecureWithAbort .selective k ε real.toRealModel f :=
  h.toIdentifiableAbort.toSecureWithAbort

/-- Monotonicity of `IdentifiableAbort` in error `ε` and antitonicity in threshold `k`. -/
theorem IdentifiableAbort.mono {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    {k₁ k₂ : ℕ} {ε₁ ε₂ : ℝ≥0} {real : BlamedRealModel.{v} ι In Out}
    {f : OptFunctionality ι In Out} (h : IdentifiableAbort k₂ ε₁ real f) (hk : k₁ ≤ k₂)
    (hε : ε₁ ≤ ε₂) : IdentifiableAbort k₁ ε₂ real f := fun C hC A =>
  let ⟨S, hS⟩ := h C (hC.trans hk) A
  ⟨S, fun t => (hS t).mono hε⟩

/-- Under `IdentifiableAbort k ε`, the probability of falsely accusing an honest party is at most
`ε`. -/
theorem IdentifiableAbort.prob_falseAccusation_le {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : BlamedRealModel.{v} ι In Out} {f : OptFunctionality ι In Out}
    (h : IdentifiableAbort k ε real f) {C : Finset ι} (hC : C.card ≤ k)
    (A : real.Adv C) (t : ∀ i, In i) :
    Pr[real.exec A t, {o | ¬ o.NoFalseAccusation}] ≤ (ε : ℝ) :=
  let ⟨_, hS⟩ := h C hC A
  (hS t).prob_not_le_of_support fun _ => noFalseAccusation_of_mem_support_idealIdentifiableAbort

/-- Under `IdentifiableAbort k ε`, the `Game.succProbability` of `falseAccusationGame` is at most
`ε : ℝ≥0`. -/
theorem IdentifiableAbort.succProbability_falseAccusation_le {ι : Type} {In Out : ι → Type}
    [DecidableEq ι] {k : ℕ} {ε : ℝ≥0} {real : BlamedRealModel.{v} ι In Out}
    {f : OptFunctionality ι In Out} (h : IdentifiableAbort k ε real f)
    {C : Finset ι} (hC : C.card ≤ k) (A : real.Adv C) (t : ∀ i, In i) :
    Game.succProbability (falseAccusationGame real A t) ≤ ε := by
  classical
  obtain ⟨_, hS⟩ := h C hC A
  exact (hS t).succProbability_map_le_of_support fun o ho =>
    decide_eq_false (not_not.mpr (noFalseAccusation_of_mem_support_idealIdentifiableAbort ho))

/-- Under `IdentifiableAbort k ε`, any violation of `ValidIdAbort` occurs with probability at most
`ε`. -/
theorem IdentifiableAbort.prob_invalidIdAbort_le {ι : Type} {In Out : ι → Type} [DecidableEq ι]
    {k : ℕ} {ε : ℝ≥0} {real : BlamedRealModel.{v} ι In Out} {f : OptFunctionality ι In Out}
    (h : IdentifiableAbort k ε real f) {C : Finset ι} (hC : C.card ≤ k)
    (A : real.Adv C) (t : ∀ i, In i) :
    Pr[real.exec A t, {o | ¬ o.ValidIdAbort}] ≤ (ε : ℝ) :=
  let ⟨_, hS⟩ := h C hC A
  (hS t).prob_not_le_of_support fun _ => validIdAbort_of_mem_support_idealIdentifiableAbort

/-- Under `GuaranteedOutputDelivery k ε`, non-delivery occurs with `Game.succProbability ≤ ε`. -/
theorem GuaranteedOutputDelivery.succProbability_nonDelivery_le {ι : Type} {In Out : ι → Type}
    [DecidableEq ι] {k : ℕ} {ε : ℝ≥0} {real : BlamedRealModel.{v} ι In Out}
    {f : OptFunctionality ι In Out} (h : GuaranteedOutputDelivery k ε real f)
    {C : Finset ι} (hC : C.card ≤ k) (A : real.Adv C) (t : ∀ i, In i) :
    Game.succProbability (nonDeliveryGame real A t) ≤ ε := by
  classical
  obtain ⟨_, hS⟩ := h C hC A
  exact (hS t).succProbability_map_le_of_support fun o ho =>
    decide_eq_false (not_not.mpr (delivered_of_mem_support_idealGOD ho))

/-! #### Strict reverse separations (all four arrows are irreversible) -/

/-- Deterministic 2-party XOR functionality mapping `none` (`⊥`) to `false`. -/
@[expose] noncomputable def twoPartyXorFunc :
    OptFunctionality (Fin 2) (fun _ => Bool) (fun _ => Bool) :=
  OptFunctionality.ofDeterministic fun x _ => Bool.xor ((x 0).getD false) ((x 1).getD false)

/-- Explicit 2-party model separating `DetectableFairSecurity` (and `PlainFairSecurity`) from
`GuaranteedOutputDelivery`: any nonempty coalition `C` may abort before evaluation while blaming
its minimum member. -/
@[expose] noncomputable def earlyAbortModel :
    BlamedRealModel.{0} (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := PUnit
  AdvOut _ := PUnit
  exec {C} _ t :=
    if hC : C.Nonempty then
      PMF.pure ⟨⟨fun _ _ => none, ()⟩, some (C.min' hC)⟩
    else
      PMF.pure ⟨⟨fun _ _ => some (Bool.xor (t 0) (t 1)), ()⟩, none⟩

/-- **Separation 1 (`Fairness ↛ GOD`)**: `earlyAbortModel` satisfies exact (`0`-error)
`DetectableFairSecurity 1 0` (hence `PlainFairSecurity 1 0`), yet fails
`GuaranteedOutputDelivery 1 ε` for every `ε < 1`. -/
theorem exists_fair_not_god :
    DetectableFairSecurity 1 0 earlyAbortModel twoPartyXorFunc ∧
      ∀ ε : ℝ≥0, ε < 1 → ¬ GuaranteedOutputDelivery 1 ε earlyAbortModel twoPartyXorFunc := by
  refine ⟨fun C _ _ => ?_, fun ε hε hgod => ?_⟩
  · by_cases hC : C.Nonempty
    · refine ⟨{
        AbortState := PUnit
        DeliverState := PEmpty
        chooseAction := fun _ => PMF.pure (.inl (⟨C.min' hC, C.min'_mem hC⟩, ()))
        finishAbort := fun _ => PMF.pure ()
        finishDeliver := PEmpty.elim }, fun t => ?_⟩
      simp [earlyAbortModel, hC, idealFairBlamed, idealFairDetectable,
        IdentifiableAbortOutcome.ofDetectable, pmf_norm]
    · refine ⟨{
        AbortState := PEmpty
        DeliverState := PUnit
        chooseAction := fun tC => PMF.pure (.inr (fun i => some (tC i), ()))
        finishAbort := PEmpty.elim
        finishDeliver := fun _ _ => PMF.pure () }, fun t => ?_⟩
      simp [earlyAbortModel, hC, idealFairBlamed, idealFairDetectable, twoPartyXorFunc,
        OptFunctionality.ofDeterministic, IdentifiableAbortOutcome.ofDetectable, pmf_norm]
  · have hbound := hgod.succProbability_nonDelivery_le (C := {0}) (by simp) () (fun _ => false)
    have hone : Game.succProbability (nonDeliveryGame earlyAbortModel (C := {0}) ()
        (fun _ => false)) = 1 := by
      have hnot : ¬ (⟨⟨fun _ _ => none, ()⟩, some (0 : Fin 2)⟩ :
          IdentifiableAbortOutcome (Fin 2) (fun _ => Bool) {0} PUnit).Delivered := by
        rintro ⟨hd, _⟩
        have h1 := hd 1 (by decide)
        simp at h1
      simp [nonDeliveryGame, earlyAbortModel, hnot, Game.succProbability]
    rw [hone] at hbound
    exact not_lt_of_ge hbound hε

/-- Explicit 2-party model separating `IdentifiableAbort` from `FairSecurity`: when `C.Nonempty`,
the adversary learns `t 0 ^^ t 1`, outputs it as `advOut`, and aborts while blaming `C.min'`. -/
@[expose] noncomputable def learnThenAbortModel :
    BlamedRealModel.{0} (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := PUnit
  AdvOut _ := Bool
  exec {C} _ t :=
    if hC : C.Nonempty then
      PMF.pure ⟨⟨fun _ _ => none, Bool.xor (t 0) (t 1)⟩, some (C.min' hC)⟩
    else
      PMF.pure ⟨⟨fun _ _ => some (Bool.xor (t 0) (t 1)), false⟩, none⟩

private theorem idealFair_abort_event_indep_honest
    (S : FairSimulator (Fin 2) (fun _ => Bool) (fun _ => Bool) {0} Bool)
    (t₀ t₁ : Fin 2 → Bool) (h0 : t₀ 0 = t₁ 0) :
    (idealFair twoPartyXorFunc {0} S t₀).toOuterMeasure
        {o | o.honestOut 1 (by decide) = none ∧ o.advOut = true} =
      (idealFair twoPartyXorFunc {0} S t₁).toOuterMeasure
        {o | o.honestOut 1 (by decide) = none ∧ o.advOut = true} := by
  have hrestrict : (fun i : ({0} : Finset (Fin 2)) => t₀ i.val) =
      fun i : ({0} : Finset (Fin 2)) => t₁ i.val := by
    funext ⟨i, hi⟩
    simpa [Finset.mem_singleton.mp hi] using h0
  rw [idealFair, idealFair, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, hrestrict]
  refine tsum_congr fun act => ?_
  cases act with
  | inl sa => rfl
  | inr p =>
    have h0' : ∀ (t : Fin 2 → Bool),
        ((twoPartyXorFunc (patchOptInput {0} t p.1)).bind fun y =>
          (S.finishDeliver p.2 fun i => y i.val).map fun a =>
            ({ honestOut := fun i _ => some (y i), advOut := a } :
              ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool)).toOuterMeasure
            {o | o.honestOut 1 (by decide) = none ∧ o.advOut = true} = 0 := by
      intro t
      refine Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun o ho hmem => ?_
      supp_cases ho
      simp at hmem
    rw [h0' t₀, h0' t₁]

/-- **Separation 2 (`IdentifiableAbort ↛ Fairness`)**: `learnThenAbortModel` satisfies exact
(`0`-error) `IdentifiableAbort 1 0`, yet fails both `PlainFairSecurity 1 ε` and
`DetectableFairSecurity 1 ε` for every `ε < 1 / 2`. -/
theorem exists_identifiableAbort_not_fair :
    IdentifiableAbort 1 0 learnThenAbortModel twoPartyXorFunc ∧
      ∀ ε : ℝ≥0, (ε : ℝ) < 1 / 2 →
        ¬ PlainFairSecurity 1 ε learnThenAbortModel.toRealModel twoPartyXorFunc ∧
        ¬ DetectableFairSecurity 1 ε learnThenAbortModel twoPartyXorFunc := by
  refine ⟨fun C _ _ => ?_, fun ε hε => ?_⟩
  · by_cases hC : C.Nonempty
    · refine ⟨{
        State := PUnit
        chooseInput := fun tC => PMF.pure (fun i => some (tC i), ())
        decideOutcome := fun _ yC =>
          PMF.pure (.inl (⟨C.min' hC, C.min'_mem hC⟩, yC ⟨C.min' hC, C.min'_mem hC⟩)) },
        fun t => ?_⟩
      simp [learnThenAbortModel, hC, idealIdentifiableAbort, twoPartyXorFunc,
        OptFunctionality.ofDeterministic, pmf_norm]
    · refine ⟨{
        State := PUnit
        chooseInput := fun tC => PMF.pure (fun i => some (tC i), ())
        decideOutcome := fun _ _ => PMF.pure (.inr false) }, fun t => ?_⟩
      simp [learnThenAbortModel, hC, idealIdentifiableAbort, twoPartyXorFunc,
        OptFunctionality.ofDeterministic, pmf_norm]
  · have hplain : ¬ PlainFairSecurity 1 ε learnThenAbortModel.toRealModel twoPartyXorFunc := by
      intro hfair
      obtain ⟨S, hS⟩ := hfair {0} (by simp) ()
      let t₀ : Fin 2 → Bool := fun _ => false
      let t₁ : Fin 2 → Bool := fun i => if i = 0 then false else true
      let E : Set (ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool) :=
        {o | o.honestOut 1 (by decide) = none ∧ o.advOut = true}
      have hideal_eq : Pr[idealFair twoPartyXorFunc {0} S t₀, E] =
          Pr[idealFair twoPartyXorFunc {0} S t₁, E] :=
        congrArg ENNReal.toReal (idealFair_abort_event_indep_honest S t₀ t₁ rfl)
      have hreal₀ : Pr[learnThenAbortModel.toRealModel.exec (C := {0}) PUnit.unit t₀, E] = 0 := by
        have hnot : (⟨fun _ _ => none, false⟩ :
            ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool) ∉ E := by simp [E]
        have hne : ({0} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 0
        have hexec : learnThenAbortModel.toRealModel.exec (C := {0}) PUnit.unit t₀ =
            PMF.pure (⟨fun _ _ => none, false⟩ :
              ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool) := by
          simp [learnThenAbortModel, BlamedRealModel.toRealModel, t₀, hne]
        rw [hexec]
        change ((PMF.pure _).toOuterMeasure E).toReal = 0
        rw [PMF.toOuterMeasure_pure_apply]
        simp [hnot]
      have hreal₁ : Pr[learnThenAbortModel.toRealModel.exec (C := {0}) PUnit.unit t₁, E] = 1 := by
        have hmem : (⟨fun _ _ => none, true⟩ :
            ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool) ∈ E := by simp [E]
        have hne : ({0} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 0
        have hexec : learnThenAbortModel.toRealModel.exec (C := {0}) PUnit.unit t₁ =
            PMF.pure (⟨fun _ _ => none, true⟩ :
              ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool) := by
          simp [learnThenAbortModel, BlamedRealModel.toRealModel, t₁, hne]
        rw [hexec]
        change ((PMF.pure _).toOuterMeasure E).toReal = 1
        rw [PMF.toOuterMeasure_pure_apply]
        simp [hmem]
      have hd₀ := hS t₀ E
      have hd₁ := hS t₁ E
      rw [hreal₀] at hd₀
      rw [hreal₁, ← hideal_eq] at hd₁
      have htri := abs_sub_le (1 : ℝ) Pr[idealFair twoPartyXorFunc {0} S t₀, E] 0
      rw [sub_zero, abs_one, abs_sub_comm Pr[idealFair twoPartyXorFunc {0} S t₀, E] 0] at htri
      linarith
    exact ⟨hplain, fun hf => hplain hf.toPlainFairSecurity⟩

/-- Explicit 2-party model separating unanimous abort from identifiable abort: on abort with
`C = {0}`, falsely blames honest party `1`. -/
@[expose] noncomputable def falseBlameAbortModel :
    BlamedRealModel.{0} (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := PUnit
  AdvOut _ := PUnit
  exec {C} _ t :=
    if C.Nonempty then
      PMF.pure ⟨⟨fun _ _ => none, ()⟩, some 1⟩
    else
      PMF.pure ⟨⟨fun _ _ => some (Bool.xor (t 0) (t 1)), ()⟩, none⟩

/-- **Separation 3 (`UnanimousAbort ↛ IdentifiableAbort`)**: `falseBlameAbortModel.toRealModel`
satisfies exact `SecureWithAbort .unanimous 1 0`, yet `falseBlameAbortModel` fails
`IdentifiableAbort 1 ε` for every `ε < 1` (false-accusation probability `= 1`). -/
theorem exists_unanimousAbort_not_identifiableAbort :
    SecureWithAbort .unanimous 1 0 falseBlameAbortModel.toRealModel twoPartyXorFunc ∧
      ∀ ε : ℝ≥0, ε < 1 → ¬ IdentifiableAbort 1 ε falseBlameAbortModel twoPartyXorFunc := by
  refine ⟨fun C _ _ => ?_, fun ε hε hid => ?_⟩
  · refine ⟨{
      State := PUnit
      chooseInput := fun tC => PMF.pure (fun i => some (tC i), ())
      decideUnanimous := fun _ _ => PMF.pure (false, ()) }, fun t => ?_⟩
    by_cases hC : C.Nonempty <;>
      simp [falseBlameAbortModel, BlamedRealModel.toRealModel, idealAbortWithMode,
        idealUnanimousAbort, twoPartyXorFunc, OptFunctionality.ofDeterministic, hC, pmf_norm]
  · have hbound := hid.succProbability_falseAccusation_le (C := {0}) (by simp) () (fun _ => false)
    have hone : Game.succProbability (falseAccusationGame falseBlameAbortModel (C := {0}) ()
        (fun _ => false)) = 1 := by
      have hfalse : ¬ (⟨⟨fun _ _ => none, ()⟩, some (1 : Fin 2)⟩ :
          IdentifiableAbortOutcome (Fin 2) (fun _ => Bool) {0} PUnit).NoFalseAccusation := fun h =>
        by simpa using h 1 rfl
      simp [falseAccusationGame, falseBlameAbortModel, hfalse, Game.succProbability]
    rw [hone] at hbound
    exact not_lt_of_ge hbound hε

/-- Deterministic 3-party constant-`true` functionality. -/
@[expose] noncomputable def threePartyConstFunc :
    OptFunctionality (Fin 3) (fun _ => Unit) (fun _ => Bool) :=
  OptFunctionality.ofDeterministic fun _ _ => true

/-- Explicit 3-party model separating selective abort from unanimous abort: when `C = {0}`,
party `1` receives `some true` while party `2` receives `none`. -/
@[expose] noncomputable def selectiveSplitModel :
    RealModel.{0, 0} (Fin 3) (fun _ => Unit) (fun _ => Bool) where
  Adv _ := PUnit
  AdvOut _ := PUnit
  exec {C} _ _ :=
    if C.Nonempty then
      PMF.pure ⟨fun i _ => if i = 1 then some true else none, ()⟩
    else
      PMF.pure ⟨fun _ _ => some true, ()⟩

/-- **Separation 4 (`SelectiveAbort ↛ UnanimousAbort`)**: `selectiveSplitModel` satisfies exact
`SecureWithAbort .selective 1 0`, yet fails `SecureWithAbort .unanimous 1 ε` for every `ε < 1`. -/
theorem exists_selectiveAbort_not_unanimousAbort :
    SecureWithAbort .selective 1 0 selectiveSplitModel threePartyConstFunc ∧
      ∀ ε : ℝ≥0, ε < 1 →
        ¬ SecureWithAbort .unanimous 1 ε selectiveSplitModel threePartyConstFunc := by
  refine ⟨fun C _ _ => ?_, fun ε hε hun => ?_⟩
  · refine ⟨{
      State := PUnit
      chooseInput := fun tC => PMF.pure (fun i => some (tC i), ())
      decideDelivery := fun _ _ => PMF.pure (fun i _ => decide (i = 1), ()) }, fun t => ?_⟩
    by_cases hC : C.Nonempty <;>
      simp [selectiveSplitModel, idealAbortWithMode, idealWithAbort, threePartyConstFunc,
        OptFunctionality.ofDeterministic, hC, pmf_norm]
  · let A0 : selectiveSplitModel.Adv {0} := PUnit.unit
    obtain ⟨S, hS⟩ := hun {0} (by simp) A0
    have hbound := (hS (fun _ => ())).prob_not_le_of_support
      (P := ExecutionOutcome.IsFair) fun _ ho =>
        isFair_of_mem_support_idealUnanimousAbort (by simpa [idealAbortWithMode] using ho)
    let o0 : ExecutionOutcome (Fin 3) (fun _ => Bool) {0} (selectiveSplitModel.AdvOut A0) :=
      ⟨fun i _ => if i = (1 : Fin 3) then some true else none, PUnit.unit⟩
    have hnotFair : ¬ o0.IsFair := by
      rintro (hd | ha)
      · have h2 := hd 2 (by decide)
        simp [o0] at h2
      · have h1 := ha 1 (by decide)
        simp [o0] at h1
    have hexec : selectiveSplitModel.exec (C := {0}) A0 (fun _ => ()) = PMF.pure o0 := by
      simp [selectiveSplitModel, o0]
    have hone : Pr[selectiveSplitModel.exec (C := {0}) A0 (fun _ => ()),
        {o | ¬ o.IsFair}] = 1 := by
      rw [hexec]
      change ((PMF.pure o0).toOuterMeasure {o | ¬ o.IsFair}).toReal = 1
      rw [PMF.toOuterMeasure_pure_apply]
      simp [hnotFair]
    rw [hone] at hbound
    exact not_le_of_gt (show (ε : ℝ) < 1 from mod_cast hε) hbound

end Hierarchy

end Cslib.Crypto.Protocols.MPC.FairnessAndAbort
