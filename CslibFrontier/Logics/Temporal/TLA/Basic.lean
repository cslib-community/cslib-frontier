/-
Copyright (c) 2027 Evelyn Mitchell, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evelyn Mitchell, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.OmegaSequence.Temporal

import CslibFrontier.Foundations.Data.OmegaSequence.Temporal
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Temporal Logic of Actions (TLA): semantics and proof rules

Formalizes the semantics and core proof rules of Simple TLA from Leslie Lamport,
*The Temporal Logic of Actions*, ACM TOPLAS 16(3):872–923, 1994 (Figures 4–5, §§2–5.6).

States inhabit an arbitrary type `σ`. State predicates (`StatePred σ := σ → Prop`),
actions (`Action σ := σ → σ → Prop`), and temporal formulas (`TempFormula σ := ωSequence σ → Prop`)
are shallowly embedded over `Cslib.ωSequence σ`, bridging directly to `Cslib.ωSequence.LeadsTo`.
Temporal quantification over flexible variables (hiding, §8) and TLA+ surface syntax are out of
scope here.

## Main definitions

* `Cslib.Logic.TLA.StatePred`, `Cslib.Logic.TLA.Action`, `Cslib.Logic.TLA.TempFormula`: semantic
  types for state predicates, actions, and temporal formulas over infinite behaviors.
* `Cslib.Logic.TLA.prime`, `Cslib.Logic.TLA.unchanged`, `Cslib.Logic.TLA.stutterAct`,
  `Cslib.Logic.TLA.angleAct`, `Cslib.Logic.TLA.enabled`: action operators `P'`, `Unchanged f`,
  `[A]_f`, `⟨A⟩_f`, and `Enabled A` (Lamport 1994, Fig. 4).
* `Cslib.Logic.TLA.ofPred`, `Cslib.Logic.TLA.ofAction`, `Cslib.Logic.TLA.always`,
  `Cslib.Logic.TLA.eventually`, `Cslib.Logic.TLA.leadsTo`, `Cslib.Logic.TLA.alwaysStep`,
  `Cslib.Logic.TLA.weakFair`, `Cslib.Logic.TLA.strongFair`: temporal operators `□`, `◇`, `⇝`,
  `□[A]_f`, `WF_f(A)`, and `SF_f(A)` (Lamport 1994, Fig. 4).

## Main results

* `Cslib.Logic.TLA.leadsTo_ofPred_iff`: equivalence between TLA `leadsTo` on state predicates and
  `Cslib.ωSequence.LeadsTo`.
* `Cslib.Logic.TLA.stl1`, `Cslib.Logic.TLA.stl2`, `Cslib.Logic.TLA.stl3`, `Cslib.Logic.TLA.stl4`,
  `Cslib.Logic.TLA.stl5`, `Cslib.Logic.TLA.stl6`, `Cslib.Logic.TLA.leadsTo_lattice`: Simple
  Temporal Logic rules `STL1`–`STL6` and the well-founded `LATTICE` rule (Lamport 1994, Fig. 5).
* `Cslib.Logic.TLA.tla1`, `Cslib.Logic.TLA.tla2`, `Cslib.Logic.TLA.inv1`, `Cslib.Logic.TLA.inv2`:
  basic TLA and invariance proof rules `TLA1`, `TLA2`, `INV1`, `INV2` (Lamport 1994, Fig. 5).
* `Cslib.Logic.TLA.wf1`, `Cslib.Logic.TLA.sf1`, `Cslib.Logic.TLA.wf2`, `Cslib.Logic.TLA.sf2`:
  weak- and strong-fairness proof rules `WF1`, `SF1`, `WF2`, `SF2` (Lamport 1994, Fig. 5).

## References

* L. Lamport, *The Temporal Logic of Actions*, ACM TOPLAS 16(3):872–923, 1994 (`Lamport1994`).
-/

public section

namespace Cslib.Logic.TLA

open Filter

universe u v

/-! ### Semantic types and action operators -/

/-- A TLA state predicate over state space `σ`. -/
abbrev StatePred (σ : Type u) := σ → Prop

/-- A TLA action over state space `σ`: a binary relation between old and new states. -/
abbrev Action (σ : Type u) := σ → σ → Prop

/-- A TLA temporal formula over infinite state behaviors `ωSequence σ`. -/
abbrev TempFormula (σ : Type u) := ωSequence σ → Prop

/-- Primed state predicate `P'`: evaluates `P` in the new state (Lamport 1994, §2.4 eq. (3)). -/
@[expose] def prime {σ : Type u} (P : StatePred σ) : Action σ :=
  fun _ t => P t

/-- The action `Unchanged f` asserting `f' = f` (Lamport 1994, §5.6, Fig. 4). -/
@[expose] def unchanged {σ : Type u} {τ : Type v} (f : σ → τ) : Action σ :=
  fun s t => f t = f s

/-- The stuttering-closed action `[A]_f ≜ A ∨ (f' = f)` (Lamport 1994, §5.1 eq. (11)). -/
@[expose] def stutterAct {σ : Type u} {τ : Type v} (A : Action σ) (f : σ → τ) : Action σ :=
  fun s t => A s t ∨ f t = f s

/-- The non-stuttering action `⟨A⟩_f ≜ A ∧ (f' ≠ f)` (Lamport 1994, §5.2 eq. (15)). -/
@[expose] def angleAct {σ : Type u} {τ : Type v} (A : Action σ) (f : σ → τ) : Action σ :=
  fun s t => A s t ∧ f t ≠ f s

/-- The enabledness state predicate `Enabled A` (Lamport 1994, §2.7 eq. (5)). -/
@[expose] def enabled {σ : Type u} (A : Action σ) : StatePred σ :=
  fun s => ∃ t, A s t

@[simp] theorem prime_apply {σ : Type u} (P : StatePred σ) (s t : σ) :
    prime P s t ↔ P t := Iff.rfl

@[simp] theorem unchanged_apply {σ : Type u} {τ : Type v} (f : σ → τ) (s t : σ) :
    unchanged f s t ↔ f t = f s := Iff.rfl

@[simp] theorem stutterAct_apply {σ : Type u} {τ : Type v} (A : Action σ) (f : σ → τ) (s t : σ) :
    stutterAct A f s t ↔ A s t ∨ f t = f s := Iff.rfl

@[simp] theorem angleAct_apply {σ : Type u} {τ : Type v} (A : Action σ) (f : σ → τ) (s t : σ) :
    angleAct A f s t ↔ A s t ∧ f t ≠ f s := Iff.rfl

@[simp] theorem enabled_apply {σ : Type u} (A : Action σ) (s : σ) :
    enabled A s ↔ ∃ t, A s t := Iff.rfl

/-- Logical duality `¬[¬A]_f ↔ ⟨A⟩_f` (Lamport 1994, §5.2). -/
theorem not_stutterAct_not_iff_angleAct {σ : Type u} {τ : Type v}
    (A : Action σ) (f : σ → τ) (s t : σ) :
    ¬ stutterAct (fun x y => ¬ A x y) f s t ↔ angleAct A f s t := by
  simp only [stutterAct, angleAct, not_or, not_not]

/-- A step satisfying both `[N]_f` and `⟨A⟩_f` satisfies `N` and `⟨A⟩_f`. -/
theorem stutterAct_and_angleAct {σ : Type u} {τ : Type v} {N A : Action σ} {f : σ → τ}
    {s t : σ} (hN : stutterAct N f s t) (hA : angleAct A f s t) :
    N s t ∧ angleAct A f s t :=
  ⟨hN.resolve_right hA.2, hA⟩

/-! ### Temporal operators and fairness -/

/-- Lift a state predicate `P` to a temporal formula holding at the initial state `w 0`. -/
@[expose] def ofPred {σ : Type u} (P : StatePred σ) : TempFormula σ :=
  fun w => P (w 0)

/-- Lift an action `A` to a raw (RTLA) temporal formula holding on the first step `(w 0, w 1)`
(Lamport 1994, §4.1 eq. (9)). -/
@[expose] def ofAction {σ : Type u} (A : Action σ) : TempFormula σ :=
  fun w => A (w 0) (w 1)

/-- Temporal always `□F`: `F` holds on every suffix `w.drop n` (Lamport 1994, §3.1 eq. (6)). -/
@[expose] def always {σ : Type u} (F : TempFormula σ) : TempFormula σ :=
  fun w => ∀ n, F (w.drop n)

/-- Temporal eventually `◇F`: `F` holds on some suffix `w.drop n` (Lamport 1994, §3.2.1). -/
@[expose] def eventually {σ : Type u} (F : TempFormula σ) : TempFormula σ :=
  fun w => ∃ n, F (w.drop n)

/-- Temporal leads-to `F ⇝ G ≜ □(F ⇒ ◇G)` (Lamport 1994, §3.2.3). -/
@[expose] def leadsTo {σ : Type u} (F G : TempFormula σ) : TempFormula σ :=
  always fun w => F w → eventually G w

/-- Boxed stuttering-closed action `□[A]_f` (Lamport 1994, §5.1 eq. (11), Fig. 4). -/
@[expose] def alwaysStep {σ : Type u} {τ : Type v} (A : Action σ) (f : σ → τ) : TempFormula σ :=
  always (ofAction (stutterAct A f))

/-- Weak fairness `WF_f(A) ≜ □◇⟨A⟩_f ∨ □◇¬Enabled ⟨A⟩_f` (Lamport 1994, §5.3 eq. (17)). -/
@[expose] def weakFair {σ : Type u} {τ : Type v} (f : σ → τ) (A : Action σ) : TempFormula σ :=
  fun w =>
    always (eventually (ofAction (angleAct A f))) w ∨
    always (eventually (ofPred fun s => ¬ enabled (angleAct A f) s)) w

/-- Strong fairness `SF_f(A) ≜ □◇⟨A⟩_f ∨ ◇□¬Enabled ⟨A⟩_f` (Lamport 1994, §5.3 eq. (18)). -/
@[expose] def strongFair {σ : Type u} {τ : Type v} (f : σ → τ) (A : Action σ) : TempFormula σ :=
  fun w =>
    always (eventually (ofAction (angleAct A f))) w ∨
    eventually (always (ofPred fun s => ¬ enabled (angleAct A f) s)) w

@[simp] theorem ofPred_drop {σ : Type u} (P : StatePred σ) (w : ωSequence σ) (n : ℕ) :
    ofPred P (w.drop n) ↔ P (w n) := by
  simp only [ofPred, ωSequence.get_drop, Nat.add_zero]

@[simp] theorem ofAction_drop {σ : Type u} (A : Action σ) (w : ωSequence σ) (n : ℕ) :
    ofAction A (w.drop n) ↔ A (w n) (w (n + 1)) := by
  simp only [ofAction, ωSequence.get_drop, Nat.add_zero]

/-- Explicit index characterization of `□P`. -/
theorem always_ofPred_iff {σ : Type u} (P : StatePred σ) (w : ωSequence σ) :
    always (ofPred P) w ↔ ∀ n, P (w n) := by
  simp only [always, ofPred_drop]

/-- Explicit index characterization of `◇P`. -/
theorem eventually_ofPred_iff {σ : Type u} (P : StatePred σ) (w : ωSequence σ) :
    eventually (ofPred P) w ↔ ∃ n, P (w n) := by
  simp only [eventually, ofPred_drop]

/-- Explicit step characterization of `□[A]_f`. -/
theorem alwaysStep_iff {σ : Type u} {τ : Type v} (A : Action σ) (f : σ → τ) (w : ωSequence σ) :
    alwaysStep A f w ↔ ∀ n, A (w n) (w (n + 1)) ∨ f (w (n + 1)) = f (w n) := by
  simp only [alwaysStep, always, ofAction_drop, stutterAct]

/-- Duality `◇F ↔ ¬□¬F` (Lamport 1994, §3.2.1 eq. (7)). -/
theorem eventually_iff_not_always_not {σ : Type u} (F : TempFormula σ) (w : ωSequence σ) :
    eventually F w ↔ ¬ always (fun w' => ¬ F w') w := by
  simp only [eventually, always, not_forall, not_not]

/-- Expressing `◇⟨A⟩_f` in Simple TLA as `¬□[¬A]_f` (Lamport 1994, §5.2). -/
theorem not_alwaysStep_not_iff_eventually_angleAct {σ : Type u} {τ : Type v}
    (A : Action σ) (f : σ → τ) (w : ωSequence σ) :
    ¬ alwaysStep (fun s t => ¬ A s t) f w ↔ eventually (ofAction (angleAct A f)) w := by
  simp only [alwaysStep_iff, eventually, ofAction_drop, angleAct, not_forall, not_or, not_not]

/-- `□◇F` matches `∃ᶠ n in atTop, F (w.drop n)`. -/
theorem always_eventually_iff_frequently {σ : Type u} (F : TempFormula σ) (w : ωSequence σ) :
    always (eventually F) w ↔ ∃ᶠ n in atTop, F (w.drop n) := by
  rw [frequently_atTop]
  constructor
  · intro h n
    obtain ⟨m, hm⟩ := h n
    exact ⟨n + m, Nat.le_add_right n m, by simpa only [ωSequence.drop_drop] using hm⟩
  · intro h n
    obtain ⟨k, hnk, hk⟩ := h n
    exact ⟨k - n, by simpa only [ωSequence.drop_drop, Nat.add_sub_of_le hnk] using hk⟩

/-- `◇□F` matches `∀ᶠ n in atTop, F (w.drop n)`. -/
theorem eventually_always_iff_eventually_atTop {σ : Type u} (F : TempFormula σ) (w : ωSequence σ) :
    eventually (always F) w ↔ ∀ᶠ n in atTop, F (w.drop n) := by
  rw [eventually_atTop]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, fun k hnk => by
      simpa only [ωSequence.drop_drop, Nat.add_sub_of_le hnk] using hn (k - n)⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, fun m => by simpa only [ωSequence.drop_drop] using hn (n + m) (Nat.le_add_right n m)⟩

/-- Bridge between TLA `leadsTo` on state predicates and `Cslib.ωSequence.LeadsTo`. -/
theorem leadsTo_ofPred_iff {σ : Type u} {P Q : StatePred σ} {w : ωSequence σ} :
    leadsTo (ofPred P) (ofPred Q) w ↔ w.LeadsTo {s | P s} {s | Q s} := by
  constructor
  · intro h k hk
    obtain ⟨m, hm⟩ := h k (by simpa only [ofPred_drop, Set.mem_ofPred_eq] using hk)
    refine ⟨k + m, Nat.le_add_right k m, ?_⟩
    simpa only [ωSequence.drop_drop, ofPred_drop, Set.mem_ofPred_eq] using hm
  · intro h k hk
    obtain ⟨j, hkj, hj⟩ := h k (by simpa only [ofPred_drop, Set.mem_ofPred_eq] using hk)
    refine ⟨j - k, ?_⟩
    simpa only [ωSequence.drop_drop, Nat.add_sub_of_le hkj, ofPred_drop, Set.mem_ofPred_eq] using
      hj

/-- Implicative form of weak fairness: if `⟨A⟩_f` is eventually always enabled, it happens
infinitely often (Lamport 1994, §5.3). -/
theorem weakFair_iff_eventually_always_enabled {σ : Type u} {τ : Type v}
    {f : σ → τ} {A : Action σ} {w : ωSequence σ} :
    weakFair f A w ↔
      (eventually (always (ofPred (enabled (angleAct A f)))) w →
        always (eventually (ofAction (angleAct A f))) w) := by
  simp only [weakFair, or_iff_not_imp_right, always, eventually, ofPred_drop,
    ωSequence.drop_drop, not_forall, not_exists, not_not]

/-- Alternative always-disjunction form `□(◇⟨A⟩_f ∨ ◇¬Enabled ⟨A⟩_f)` of weak fairness
(Lamport 1994, §5.3). -/
theorem weakFair_iff_always_or {σ : Type u} {τ : Type v}
    {f : σ → τ} {A : Action σ} {w : ωSequence σ} :
    weakFair f A w ↔
      always (fun w' =>
        eventually (ofAction (angleAct A f)) w' ∨
        eventually (ofPred fun s => ¬ enabled (angleAct A f) s) w') w := by
  constructor
  · intro h n
    exact h.imp (fun h1 => h1 n) (fun h2 => h2 n)
  · intro h
    by_contra hnot
    simp only [weakFair, not_or, always, eventually, not_forall, not_exists] at hnot
    obtain ⟨⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩⟩ := hnot
    rcases h (max n₁ n₂) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact hn₁ ((max n₁ n₂ - n₁) + m) (by
        have hle : n₁ ≤ max n₁ n₂ := le_max_left n₁ n₂
        simpa only [ωSequence.drop_drop, ← Nat.add_assoc, Nat.add_sub_of_le hle] using hm)
    · exact hn₂ ((max n₁ n₂ - n₂) + m) (by
        have hle : n₂ ≤ max n₁ n₂ := le_max_right n₁ n₂
        simpa only [ωSequence.drop_drop, ← Nat.add_assoc, Nat.add_sub_of_le hle] using hm)

/-- Implicative form of strong fairness: if `⟨A⟩_f` is enabled infinitely often, it happens
infinitely often (Lamport 1994, §5.3). -/
theorem strongFair_iff_always_eventually_enabled {σ : Type u} {τ : Type v}
    {f : σ → τ} {A : Action σ} {w : ωSequence σ} :
    strongFair f A w ↔
      (always (eventually (ofPred (enabled (angleAct A f)))) w →
        always (eventually (ofAction (angleAct A f))) w) := by
  simp only [strongFair, or_iff_not_imp_right, always, eventually, ofPred_drop,
    ωSequence.drop_drop, not_exists, not_forall, not_not]

/-- Strong fairness implies weak fairness (Lamport 1994, §5.3). -/
theorem strongFair.weakFair {σ : Type u} {τ : Type v} {f : σ → τ} {A : Action σ}
    {w : ωSequence σ} (h : strongFair f A w) : weakFair f A w :=
  h.imp_right fun ⟨k, hk⟩ n => ⟨k, by
    simpa only [ωSequence.drop_drop, Nat.add_comm n k] using hk n⟩

/-- `WF_f(A)` is suffix-invariant (`□WF_f(A) ↔ WF_f(A)`). -/
theorem always_weakFair_iff {σ : Type u} {τ : Type v} {f : σ → τ} {A : Action σ}
    {w : ωSequence σ} :
    always (weakFair f A) w ↔ weakFair f A w := by
  constructor
  · intro h; exact h 0
  · intro h n
    exact h.imp
      (fun h1 m => by simpa only [ωSequence.drop_drop] using h1 (n + m))
      (fun h2 m => by simpa only [ωSequence.drop_drop] using h2 (n + m))

/-- `SF_f(A)` is suffix-invariant (`□SF_f(A) ↔ SF_f(A)`). -/
theorem always_strongFair_iff {σ : Type u} {τ : Type v} {f : σ → τ} {A : Action σ}
    {w : ωSequence σ} :
    always (strongFair f A) w ↔ strongFair f A w := by
  constructor
  · intro h; exact h 0
  · intro h n
    exact h.imp
      (fun h1 m => by simpa only [ωSequence.drop_drop] using h1 (n + m))
      (fun ⟨k, hk⟩ => ⟨k, fun m => by
        simpa only [ωSequence.drop_drop, Nat.add_assoc, Nat.add_comm n k] using hk (n + m)⟩)

/-! ### Simple Temporal Logic rules (`STL1`–`STL6`, `LATTICE`) -/

/-- Rule `STL1`: necessitation of valid temporal formulas (Lamport 1994, Fig. 5). -/
theorem stl1 {σ : Type u} {F : TempFormula σ} (h : ∀ w, F w) (w : ωSequence σ) :
    always F w :=
  fun n => h (w.drop n)

/-- Rule `STL2`: `□F ⇒ F` (Lamport 1994, Fig. 5). -/
theorem stl2 {σ : Type u} {F : TempFormula σ} {w : ωSequence σ} (h : always F w) : F w :=
  h 0

/-- Rule `STL3`: `□□F ↔ □F` (Lamport 1994, Fig. 5). -/
theorem stl3 {σ : Type u} {F : TempFormula σ} {w : ωSequence σ} :
    always (always F) w ↔ always F w :=
  ⟨fun h => h 0, fun h n m => by simpa only [ωSequence.drop_drop] using h (n + m)⟩

/-- Rule `STL4`: monotonicity of `□` under valid implication (Lamport 1994, Fig. 5). -/
theorem stl4 {σ : Type u} {F G : TempFormula σ} (himp : ∀ w, F w → G w) {w : ωSequence σ}
    (hF : always F w) : always G w :=
  fun n => himp (w.drop n) (hF n)

/-- Rule `STL5`: `□(F ∧ G) ↔ □F ∧ □G` (Lamport 1994, Fig. 5). -/
theorem stl5 {σ : Type u} {F G : TempFormula σ} {w : ωSequence σ} :
    always (fun w' => F w' ∧ G w') w ↔ always F w ∧ always G w :=
  ⟨fun h => ⟨fun n => (h n).1, fun n => (h n).2⟩, fun ⟨hF, hG⟩ n => ⟨hF n, hG n⟩⟩

/-- Rule `STL6`: `◇□F ∧ ◇□G ↔ ◇□(F ∧ G)` (Lamport 1994, Fig. 5). -/
theorem stl6 {σ : Type u} {F G : TempFormula σ} {w : ωSequence σ} :
    (eventually (always F) w ∧ eventually (always G) w) ↔
      eventually (always fun w' => F w' ∧ G w') w := by
  constructor
  · rintro ⟨⟨n₁, h₁⟩, ⟨n₂, h₂⟩⟩
    refine ⟨max n₁ n₂, fun m => ⟨?_, ?_⟩⟩
    · have hle : n₁ ≤ max n₁ n₂ := le_max_left n₁ n₂
      simpa only [ωSequence.drop_drop, ← Nat.add_assoc, Nat.add_sub_of_le hle] using
        h₁ ((max n₁ n₂ - n₁) + m)
    · have hle : n₂ ≤ max n₁ n₂ := le_max_right n₁ n₂
      simpa only [ωSequence.drop_drop, ← Nat.add_assoc, Nat.add_sub_of_le hle] using
        h₂ ((max n₁ n₂ - n₂) + m)
  · rintro ⟨n, hn⟩
    exact ⟨⟨n, fun m => (hn m).1⟩, ⟨n, fun m => (hn m).2⟩⟩

/-- Reflexivity of `⇝`: `F ⇝ F`. -/
theorem leadsTo_refl {σ : Type u} (F : TempFormula σ) (w : ωSequence σ) :
    leadsTo F F w :=
  fun _ hF => ⟨0, hF⟩

/-- Monotonicity: a valid implication `F ⇒ G` yields `F ⇝ G`. -/
theorem leadsTo_of_imp {σ : Type u} {F G : TempFormula σ} (h : ∀ w', F w' → G w')
    (w : ωSequence σ) : leadsTo F G w :=
  fun n hF => ⟨0, h (w.drop n) hF⟩

/-- Transitivity of `⇝` (Lamport 1994, §3.2.3). -/
theorem leadsTo_trans {σ : Type u} {F G H : TempFormula σ} {w : ωSequence σ}
    (h₁ : leadsTo F G w) (h₂ : leadsTo G H w) : leadsTo F H w := by
  intro n hF
  obtain ⟨m₁, hm₁⟩ := h₁ n hF
  obtain ⟨m₂, hm₂⟩ := h₂ (n + m₁) (by simpa only [ωSequence.drop_drop] using hm₁)
  exact ⟨m₁ + m₂, by simpa only [ωSequence.drop_drop, Nat.add_assoc] using hm₂⟩

/-- Disjunction on the left of `⇝`. -/
theorem leadsTo_or_left {σ : Type u} {F₁ F₂ G : TempFormula σ} {w : ωSequence σ}
    (h₁ : leadsTo F₁ G w) (h₂ : leadsTo F₂ G w) :
    leadsTo (fun w' => F₁ w' ∨ F₂ w') G w :=
  fun n h => h.elim (h₁ n) (h₂ n)

/-- Well-founded `LATTICE` rule for `⇝` over arbitrary temporal formulas (Lamport 1994, Fig. 5). -/
theorem leadsTo_lattice {σ : Type u} {ι : Sort*} {r : ι → ι → Prop} (hwf : WellFounded r)
    {H : ι → TempFormula σ} {G : TempFormula σ} {w : ωSequence σ}
    (hstep : ∀ c, leadsTo (H c) (fun w' => G w' ∨ ∃ d, r d c ∧ H d w') w) :
    leadsTo (fun w' => ∃ c, H c w') G w := by
  have haux : ∀ c, leadsTo (H c) G w := fun c =>
    hwf.induction c fun c ih =>
      leadsTo_trans (hstep c) fun n h =>
        h.elim (fun hG => ⟨0, hG⟩) fun ⟨d, hdc, hHd⟩ => ih d hdc n hHd
  intro n ⟨c, hHc⟩
  exact haux c n hHc

/-! ### Basic TLA and invariance rules (`TLA1`, `TLA2`, `INV1`, `INV2`) -/

/-- Rule `TLA1`: inductive characterization of `□P` under stuttering-preserving `f`
(Lamport 1994, Fig. 5). -/
theorem tla1 {σ : Type u} {τ : Type v} {P : StatePred σ} {f : σ → τ} {w : ωSequence σ}
    (hstutter : ∀ s t, P s → f t = f s → P t) :
    always (ofPred P) w ↔ ofPred P w ∧ alwaysStep (fun s t => P s → P t) f w := by
  rw [always_ofPred_iff, alwaysStep_iff]
  constructor
  · intro h
    exact ⟨h 0, fun n => Or.inl fun _ => h (n + 1)⟩
  · rintro ⟨h0, hstep⟩ n
    induction n with
    | zero => exact h0
    | succ n ih =>
      exact (hstep n).elim (fun h => h ih) (fun heq => hstutter (w n) (w (n + 1)) ih heq)

/-- Rule `TLA2`: lifting single-step action implication to `□P ∧ □[A]_f`
(Lamport 1994, Fig. 5). -/
theorem tla2 {σ : Type u} {τ₁ τ₂ : Type*} {P Q : StatePred σ} {A B : Action σ}
    {f : σ → τ₁} {g : σ → τ₂} {w : ωSequence σ}
    (hstep : ∀ s t, P s → stutterAct A f s t → Q s ∧ stutterAct B g s t)
    (hP : always (ofPred P) w) (hA : alwaysStep A f w) :
    always (ofPred Q) w ∧ alwaysStep B g w := by
  rw [always_ofPred_iff] at hP ⊢
  rw [alwaysStep_iff] at hA ⊢
  exact ⟨fun n => (hstep (w n) (w (n + 1)) (hP n) (hA n)).1,
    fun n => (hstep (w n) (w (n + 1)) (hP n) (hA n)).2⟩

/-- Rule `INV1`: proving an invariance property `□I` from initial condition and `[N]_f`-preservation
(Lamport 1994, Fig. 5). -/
theorem inv1 {σ : Type u} {τ : Type v} {I : StatePred σ} {N : Action σ} {f : σ → τ}
    {w : ωSequence σ}
    (hstep : ∀ s t, I s → stutterAct N f s t → I t)
    (hinit : ofPred I w) (hN : alwaysStep N f w) :
    always (ofPred I) w := by
  rw [always_ofPred_iff]
  rw [alwaysStep_iff] at hN
  intro n
  induction n with
  | zero => exact hinit
  | succ n ih => exact hstep (w n) (w (n + 1)) ih (hN n)

/-- Rule `INV2`: strengthening `□[N]_f` with a proved invariant `□I` (Lamport 1994, Fig. 5). -/
theorem inv2 {σ : Type u} {τ : Type v} {I : StatePred σ} {N : Action σ} {f : σ → τ}
    {w : ωSequence σ} (hI : always (ofPred I) w) :
    alwaysStep N f w ↔ alwaysStep (fun s t => N s t ∧ I s ∧ I t) f w := by
  rw [always_ofPred_iff] at hI
  simp only [alwaysStep_iff]
  exact ⟨fun h n => (h n).imp_left fun hN => ⟨hN, hI n, hI (n + 1)⟩,
    fun h n => (h n).imp_left fun hN => hN.1⟩

/-! ### Fairness proof rules (`WF1`, `SF1`, `WF2`, `SF2`) -/

/-- Rule `WF1`: deriving `P ⇝ Q` from `□[N]_f` and weak fairness `WF_f(A)` (Lamport 1994, Fig. 5).
Adding `¬ Q s` to the three action premises strictly generalizes Figure 5 when `P` and `Q` overlap:
callers with Figure 5's unguarded premises simply ignore the `¬ Q s` hypothesis. -/
theorem wf1 {σ : Type u} {τ : Type v} {P Q : StatePred σ} {N A : Action σ} {f : σ → τ}
    {w : ωSequence σ}
    (hstay : ∀ s t, P s → ¬ Q s → stutterAct N f s t → P t ∨ Q t)
    (hprog : ∀ s t, P s → ¬ Q s → N s t → angleAct A f s t → Q t)
    (hen : ∀ s, P s → ¬ Q s → enabled (angleAct A f) s)
    (hN : alwaysStep N f w) (hWF : weakFair f A w) :
    leadsTo (ofPred P) (ofPred Q) w := by
  rw [leadsTo_ofPred_iff]
  rw [alwaysStep_iff] at hN
  refine ωSequence.leadsTo_of_step_of_exit
    (fun k ⟨hP, hnQ⟩ => hstay (w k) (w (k + 1)) hP hnQ (hN k)) fun k hall => ?_
  have hInf : always (eventually (ofAction (angleAct A f))) w :=
    (weakFair_iff_eventually_always_enabled.mp hWF)
      ⟨k, fun m => by
        rw [ofPred_drop, ωSequence.get_drop]
        have hkm := hall (k + m) (Nat.le_add_right k m)
        exact hen (w (k + m)) hkm.1 hkm.2⟩
  obtain ⟨m, hm⟩ := hInf k
  rw [ωSequence.drop_drop, ofAction_drop] at hm
  have hkm := hall (k + m) (Nat.le_add_right k m)
  exact ⟨k + m, Nat.le_add_right k m,
    hprog (w (k + m)) (w (k + m + 1)) hkm.1 hkm.2 ((hN (k + m)).resolve_right hm.2) hm⟩

/-- Rule `SF1`: deriving `P ⇝ Q` from `□[N]_f`, strong fairness `SF_f(A)`, and auxiliary `□F`
(Lamport 1994, Fig. 5). Including `¬ Q s` in the premises strictly generalizes Figure 5 when `P`
and `Q` overlap. -/
theorem sf1 {σ : Type u} {τ : Type v} {P Q : StatePred σ} {N A : Action σ} {f : σ → τ}
    {F : TempFormula σ} {w : ωSequence σ}
    (hstay : ∀ s t, P s → ¬ Q s → stutterAct N f s t → P t ∨ Q t)
    (hprog : ∀ s t, P s → ¬ Q s → N s t → angleAct A f s t → Q t)
    (hen : ∀ w', always (ofPred fun s => P s ∧ ¬ Q s) w' →
      alwaysStep N f w' → always F w' → eventually (ofPred (enabled (angleAct A f))) w')
    (hN : alwaysStep N f w) (hSF : strongFair f A w) (hF : always F w) :
    leadsTo (ofPred P) (ofPred Q) w := by
  rw [leadsTo_ofPred_iff]
  refine ωSequence.leadsTo_of_step_of_exit
    (fun k ⟨hP, hnQ⟩ => hstay (w k) (w (k + 1)) hP hnQ ((alwaysStep_iff N f w).mp hN k))
    fun k hall => ?_
  have hInf : always (eventually (ofAction (angleAct A f))) w := by
    refine (strongFair_iff_always_eventually_enabled.mp hSF) fun n => ?_
    have hPdrop : always (ofPred fun s => P s ∧ ¬ Q s) (w.drop (max n k)) := by
      rw [always_ofPred_iff]
      intro m
      simpa only [ωSequence.get_drop, Set.mem_sdiff, Set.mem_ofPred_eq] using
        hall (max n k + m) (le_trans (le_max_right n k) (Nat.le_add_right _ _))
    have hNdrop : alwaysStep N f (w.drop (max n k)) := stl3.mpr hN (max n k)
    have hFdrop : always F (w.drop (max n k)) := stl3.mpr hF (max n k)
    obtain ⟨m, hm⟩ := hen (w.drop (max n k)) hPdrop hNdrop hFdrop
    refine ⟨(max n k - n) + m, ?_⟩
    have hle : n ≤ max n k := le_max_left n k
    simpa only [ωSequence.drop_drop, ← Nat.add_assoc, Nat.add_sub_of_le hle] using hm
  obtain ⟨m, hm⟩ := hInf k
  rw [ωSequence.drop_drop, ofAction_drop] at hm
  have hkm := hall (k + m) (Nat.le_add_right k m)
  exact ⟨k + m, Nat.le_add_right k m,
    hprog (w (k + m)) (w (k + m + 1)) hkm.1 hkm.2
      (((alwaysStep_iff N f w).mp hN (k + m)).resolve_right hm.2) hm⟩

private theorem alwaysStep_and_not_drop {σ : Type u} {τ₁ τ₂ : Type*} {N B M : Action σ}
    {f : σ → τ₁} {g : σ → τ₂} {w : ωSequence σ} {k₀ : ℕ}
    (hBM : ∀ s t, N s t → angleAct B f s t → angleAct M g s t)
    (hN : alwaysStep N f w)
    (hk₀ : ∀ m, ¬ angleAct M g (w (k₀ + m)) (w (k₀ + m + 1))) :
    alwaysStep (fun s t => N s t ∧ ¬ B s t) f (w.drop k₀) := by
  rw [alwaysStep_iff]
  intro m
  have hstep := (alwaysStep_iff N f w).mp hN (k₀ + m)
  rw [ωSequence.get_drop, ωSequence.get_drop, ← Nat.add_assoc]
  rcases hstep with hNm | hfeq
  · by_cases hfeq' : f (w (k₀ + m + 1)) = f (w (k₀ + m))
    · exact Or.inr hfeq'
    · exact Or.inl ⟨hNm, fun hB => hk₀ m (hBM _ _ hNm ⟨hB, hfeq'⟩)⟩
  · exact Or.inr hfeq

/-- Rule `WF2`: deducing weak fairness `WF_g(M)` from `WF_f(A)` (Lamport 1994, Fig. 5). -/
theorem wf2 {σ : Type u} {τ₁ τ₂ : Type*} {P : StatePred σ} {N A B M : Action σ}
    {f : σ → τ₁} {g : σ → τ₂} {F : TempFormula σ} {w : ωSequence σ}
    (hBM : ∀ s t, N s t → angleAct B f s t → angleAct M g s t)
    (hAB : ∀ s t, P s → P t → N s t → angleAct A f s t → enabled (angleAct M g) s → B s t)
    (hEn : ∀ s, P s → enabled (angleAct M g) s → enabled (angleAct A f) s)
    (hP : ∀ w', alwaysStep (fun s t => N s t ∧ ¬ B s t) f w' → weakFair f A w' → always F w' →
      eventually (always (ofPred (enabled (angleAct M g)))) w' →
      eventually (always (ofPred P)) w')
    (hN : alwaysStep N f w) (hWF : weakFair f A w) (hF : always F w) :
    weakFair g M w := by
  rw [weakFair_iff_eventually_always_enabled]
  intro hEnM
  by_contra hNotInf
  simp only [always, eventually, ofAction_drop, ωSequence.drop_drop,
    not_forall, not_exists] at hNotInf
  obtain ⟨k₀, hk₀⟩ := hNotInf
  have hNoB := alwaysStep_and_not_drop hBM hN hk₀
  have hEnM_drop : eventually (always (ofPred (enabled (angleAct M g)))) (w.drop k₀) := by
    obtain ⟨k₁, hk₁⟩ := hEnM
    exact ⟨k₁, fun m => by
      simpa only [ωSequence.drop_drop, Nat.add_assoc, Nat.add_comm k₀ k₁] using hk₁ (k₀ + m)⟩
  have hP_drop := hP (w.drop k₀) hNoB (always_weakFair_iff.mpr hWF k₀) (stl3.mpr hF k₀) hEnM_drop
  obtain ⟨k₁, hk₁⟩ := stl6.mp ⟨hP_drop, hEnM_drop⟩
  have hInfA : always (eventually (ofAction (angleAct A f))) w :=
    (weakFair_iff_eventually_always_enabled.mp hWF)
      ⟨k₀ + k₁, fun m => by
        have h := hk₁ m
        simp only [ωSequence.drop_drop, ofPred_drop, Nat.add_assoc] at h ⊢
        exact hEn _ h.1 h.2⟩
  obtain ⟨m, hm⟩ := hInfA (k₀ + k₁)
  rw [ωSequence.drop_drop, ofAction_drop, Nat.add_assoc] at hm
  have h0 := hk₁ m
  have h1 := hk₁ (m + 1)
  simp only [ωSequence.drop_drop, ofPred_drop, Nat.add_assoc] at h0 h1
  have hNm : N (w (k₀ + (k₁ + m))) (w (k₀ + (k₁ + m) + 1)) := by
    have := (alwaysStep_iff N f w).mp hN (k₀ + (k₁ + m))
    exact this.resolve_right hm.2
  have hBm := hAB _ _ h0.1 (by simpa only [Nat.add_assoc] using h1.1) hNm hm h0.2
  exact hk₀ (k₁ + m) (by simpa only [Nat.add_assoc] using hBM _ _ hNm ⟨hBm, hm.2⟩)

/-- Rule `SF2`: deducing strong fairness `SF_g(M)` from `SF_f(A)` (Lamport 1994, Fig. 5). -/
theorem sf2 {σ : Type u} {τ₁ τ₂ : Type*} {P : StatePred σ} {N A B M : Action σ}
    {f : σ → τ₁} {g : σ → τ₂} {F : TempFormula σ} {w : ωSequence σ}
    (hBM : ∀ s t, N s t → angleAct B f s t → angleAct M g s t)
    (hAB : ∀ s t, P s → P t → N s t → angleAct A f s t → B s t)
    (hEn : ∀ s, P s → enabled (angleAct M g) s → enabled (angleAct A f) s)
    (hP : ∀ w', alwaysStep (fun s t => N s t ∧ ¬ B s t) f w' → strongFair f A w' → always F w' →
      always (eventually (ofPred (enabled (angleAct M g)))) w' →
      eventually (always (ofPred P)) w')
    (hN : alwaysStep N f w) (hSF : strongFair f A w) (hF : always F w) :
    strongFair g M w := by
  rw [strongFair_iff_always_eventually_enabled]
  intro hEnM
  by_contra hNotInf
  simp only [always, eventually, ofAction_drop, ωSequence.drop_drop,
    not_forall, not_exists] at hNotInf
  obtain ⟨k₀, hk₀⟩ := hNotInf
  have hNoB := alwaysStep_and_not_drop hBM hN hk₀
  obtain ⟨k₁, hk₁⟩ := hP (w.drop k₀) hNoB (always_strongFair_iff.mpr hSF k₀) (stl3.mpr hF k₀)
    (stl3.mpr hEnM k₀)
  have hInfEnA : always (eventually (ofPred (enabled (angleAct A f)))) w := by
    intro n
    obtain ⟨m, hm⟩ := hEnM (max n (k₀ + k₁))
    refine ⟨(max n (k₀ + k₁) - n) + m, ?_⟩
    have hle₁ : n ≤ max n (k₀ + k₁) := le_max_left _ _
    have : k₀ + k₁ ≤ max n (k₀ + k₁) := le_max_right _ _
    simp only [ωSequence.drop_drop, ofPred_drop] at hm ⊢
    rw [← Nat.add_assoc, Nat.add_sub_of_le hle₁]
    have hPm := hk₁ ((max n (k₀ + k₁) - (k₀ + k₁)) + m)
    simp only [ωSequence.drop_drop, ofPred_drop] at hPm
    have hidx : k₀ + k₁ + (max n (k₀ + k₁) - (k₀ + k₁) + m) = max n (k₀ + k₁) + m := by omega
    rw [hidx] at hPm
    exact hEn _ hPm hm
  obtain ⟨m, hm⟩ := (strongFair_iff_always_eventually_enabled.mp hSF hInfEnA) (k₀ + k₁)
  rw [ωSequence.drop_drop, ofAction_drop, Nat.add_assoc] at hm
  have h0 := hk₁ m
  have h1 := hk₁ (m + 1)
  simp only [ωSequence.drop_drop, ofPred_drop, Nat.add_assoc] at h0 h1
  have hNm : N (w (k₀ + (k₁ + m))) (w (k₀ + (k₁ + m) + 1)) :=
    ((alwaysStep_iff N f w).mp hN (k₀ + (k₁ + m))).resolve_right hm.2
  have hBm := hAB _ _ h0 (by simpa only [Nat.add_assoc] using h1) hNm hm
  exact hk₀ (k₁ + m) (by simpa only [Nat.add_assoc] using hBM _ _ hNm ⟨hBm, hm.2⟩)

/-! ### Boundary and separation witnesses -/

-- Necessity of fairness in `wf1`: stuttering forever on `false` satisfies `alwaysStep`, `hstay`,
-- `hprog`, and `hen`, yet fails `weakFair` and `leadsTo`.
private example :
    let w : ωSequence Bool := ωSequence.const false
    let N : Action Bool := fun s t => s = false ∧ t = true
    alwaysStep N id w ∧
      (∀ s t, s = false → t ≠ true → stutterAct N id s t → t = false ∨ t = true) ∧
      (∀ s, s = false → enabled (angleAct N id) s) ∧
      ¬ weakFair id N w ∧ ¬ leadsTo (ofPred (· = false)) (ofPred (· = true)) w := by
  refine ⟨fun _ => Or.inr rfl, fun _ _ _ _ _ => by grind,
    fun s hs => ⟨true, ⟨hs, rfl⟩, by simp [hs]⟩, ?_, ?_⟩
  · rintro (h1 | h2)
    · obtain ⟨m, hm⟩ := h1 0
      exact hm.2 rfl
    · obtain ⟨m, hm⟩ := h2 0
      exact hm ⟨true, ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  · intro h
    obtain ⟨m, hm⟩ := h 0 rfl
    exact Bool.noConfusion hm

-- Strict separation `SF` vs `WF`: alternating `0, 1, 0, 1, ...` enables the action `0 → 2`
-- infinitely often and disables it infinitely often, so `weakFair` holds while `strongFair` fails.
private example :
    let w : ωSequence ℕ := ⟨fun n => n % 2⟩
    let A : Action ℕ := fun s t => s = 0 ∧ t = 2
    weakFair id A w ∧ ¬ strongFair id A w := by
  refine ⟨Or.inr fun n => ?_, ?_⟩
  · refine ⟨(n + 1) % 2, ?_⟩
    rw [ωSequence.drop_drop, ofPred_drop]
    rintro ⟨t, ⟨h0, _⟩, _⟩
    change (n + (n + 1) % 2) % 2 = 0 at h0
    omega
  · rintro (h1 | ⟨k, hk⟩)
    · obtain ⟨m, hm⟩ := h1 0
      rw [ωSequence.drop_drop, ofAction_drop] at hm
      have h2 : (0 + m + 1) % 2 = 2 := hm.1.2
      omega
    · have h := hk (k % 2)
      rw [ωSequence.drop_drop, ofPred_drop] at h
      exact h ⟨2, ⟨show (k + k % 2) % 2 = 0 by omega, rfl⟩,
        show 2 ≠ (k + k % 2) % 2 by omega⟩

end Cslib.Logic.TLA
