/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Sequential
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind

/-!
# Unambiguous interactive reductions and sequential composition

Original formalization on top of `Cslib.Interactive` of first-deviation unambiguity for
plain-model public-coin interactive reductions and interactive proofs, inspired by the
unambiguous interactive proofs of Reingold, Rothblum and Rothblum
[ReingoldRothblumRothblum2021].

A prescribed deterministic prover is a strategy `P : ProverStrategy Id s Unit` in the
`Cslib.Interactive.Spec` framework. Relative to a plain-model verifier `V`, a prescribed prover
`P` is `ε`-unambiguous from `langIn` to `langOut` (`Verifier.Unambiguous`) when:
1. on every input `x` and every challenge tuple `c`, the prescribed transcript yields an output
   in `langOut` iff `x ∈ langIn`; and
2. on every input `x`, any adaptive randomized cheating prover `ProverStrategy` that first
   deviates from `P x` at some prover round causes `V` to output a member of `langOut` with
   probability at most `ε` over the remaining rounds (`UnambiguousFrom`).

Interactive proofs are the special case with `StmtOut = Unit` and `langOut = Set.univ`, as in
`Cslib.Interactive.Security`.

## Model scope and relation to the literature

This module is an original information-theoretic formalization rather than a claim of a numbered
theorem from [ReingoldRothblumRothblum2021]:
* Unlike definitions that require unambiguity only on `x ∈ langIn` together with a separate
  soundness axiom on `x ∉ langIn`, `Verifier.Unambiguous` uses the stronger *all-input*
  prescribed-completeness equivalence (`↔ x ∈ langIn`) and *all-input* first-deviation
  unambiguity. Under this convention, exact `ε`-soundness against all adaptive randomized
  provers follows directly with no round-count overhead (`Verifier.Unambiguous.sound`).
* Unambiguity is quantified over all adaptive randomized `ProverStrategy` continuations in the
  plain model (`World.plain`), matching `Verifier.Sound` and `Verifier.RbrSound`.
* Prover and verifier running times are not addressed.

## Main definitions

* `Cslib.Interactive.ProverStrategy.transcript`: transcript produced by a deterministic prover
  strategy on a challenge tuple.
* `Cslib.Interactive.ProverStrategy.appendDet`: sequential composition of deterministic prover
  strategies where the second half may inspect the first-half transcript.
* `Cslib.Interactive.Verifier.appendPrescribed`, `Cslib.Interactive.Reduction.iteratePrescribed`:
  prescribed deterministic provers for sequentially composed verifiers and iterated reductions.
* `Cslib.Interactive.UnambiguousFrom`: structural first-deviation unambiguity on a protocol tail.
* `Cslib.Interactive.Verifier.Unambiguous`: `ε`-unambiguous plain-model interactive reduction.

## Main results

* `Cslib.Interactive.UnambiguousFrom.mono`, `Cslib.Interactive.unambiguousFrom_false`,
  `Cslib.Interactive.unambiguousFrom_append`: monotonicity, trivial case, and additive sequential
  composition for `UnambiguousFrom`.
* `Cslib.Interactive.unambiguousFrom_le`: if the prescribed strategy never wins, first-deviation
  `ε`-unambiguity bounds the winning probability of every adaptive randomized strategy by `ε`.
* `Cslib.Interactive.Verifier.Unambiguous.sound`: exact `ε`-soundness (`Verifier.Sound`) with no
  round-count factor.
* `Cslib.Interactive.Verifier.Unambiguous.id`, `Cslib.Interactive.Verifier.Unambiguous.append`,
  `Cslib.Interactive.Verifier.Unambiguous.iterate`: additive unambiguity error under sequential
  and iterated composition.

## References

* [O. Reingold, G. N. Rothblum, R. D. Rothblum, *Constant-Round Interactive Proofs for Delegating
  Computation*][ReingoldRothblumRothblum2021]
-/

@[expose] public section

namespace Cslib.Interactive

open scoped ENNReal
open Spec

/-! ### Deterministic strategies and prescribed composition -/

/-- The transcript produced by a deterministic prover strategy on verifier challenges `c`. -/
def ProverStrategy.transcript {α : Type} :
    (s : Spec) → ProverStrategy Id s α → Challenges s → Transcript s
  | [], _, _ => ()
  | .prover _ _ :: s, st, c => (st.1, ProverStrategy.transcript s st.2 c)
  | .verifier _ :: s, st, c => (c.1, ProverStrategy.transcript s (st c.1) c.2)

/-- Compose a deterministic strategy for `s₁` with a deterministic continuation for `s₂` that
may inspect the first-half transcript. -/
def ProverStrategy.appendDet {β : Type} :
    (s₁ s₂ : Spec) → ProverStrategy Id s₁ Unit →
      (Transcript s₁ → ProverStrategy Id s₂ β) → ProverStrategy Id (s₁ ++ s₂) β
  | [], _, _, next => next ()
  | .prover _ _ :: s₁, s₂, st, next =>
    (st.1, ProverStrategy.appendDet s₁ s₂ st.2 fun τ => next (st.1, τ))
  | .verifier _ :: s₁, s₂, st, next =>
    fun c => ProverStrategy.appendDet s₁ s₂ (st c) fun τ => next (c, τ)

private theorem transcript_appendDet {β : Type} :
    ∀ (s₁ s₂ : Spec) (st₁ : ProverStrategy Id s₁ Unit)
      (next : Transcript s₁ → ProverStrategy Id s₂ β) (c : Challenges (s₁ ++ s₂)),
      ProverStrategy.transcript (s₁ ++ s₂) (ProverStrategy.appendDet s₁ s₂ st₁ next) c =
        Transcript.append s₁ s₂
          (ProverStrategy.transcript s₁ st₁ (PerChallenge.split s₁ s₂ c).1)
          (ProverStrategy.transcript s₂
            (next (ProverStrategy.transcript s₁ st₁ (PerChallenge.split s₁ s₂ c).1))
            (PerChallenge.split s₁ s₂ c).2)
  | [], _, _, _, _ => rfl
  | .prover _ _ :: s₁, s₂, st₁, next, c => by
    simp only [List.cons_append, ProverStrategy.appendDet, ProverStrategy.transcript,
      PerChallenge.split, Transcript.append, transcript_appendDet s₁ s₂ st₁.2]
  | .verifier _ :: s₁, s₂, st₁, next, c => by
    simp only [List.cons_append, ProverStrategy.appendDet, ProverStrategy.transcript,
      PerChallenge.split, Transcript.append, transcript_appendDet s₁ s₂ (st₁ c.1)]

/-- The prescribed deterministic prover for a sequentially composed verifier `V₁.append V₂`: run
`P₁ x`, compute `V₁.outputOn x τ₁`, and continue with `P₂` on that output (or on the default
intermediate statement `y₀` when `V₁` rejects, in which case `V₁.append V₂` rejects regardless). -/
noncomputable def Verifier.appendPrescribed {s₁ s₂ : Spec} {S₁ S₂ : Type}
    (V₁ : Verifier OracleSpec.empty s₁ S₁ S₂)
    (P₁ : S₁ → ProverStrategy Id s₁ Unit) (P₂ : S₂ → ProverStrategy Id s₂ Unit)
    (y₀ : S₂) : S₁ → ProverStrategy Id (s₁ ++ s₂) Unit :=
  fun x => ProverStrategy.appendDet s₁ s₂ (P₁ x) fun τ₁ => P₂ ((V₁.outputOn x τ₁).getD y₀)

/-- The prescribed deterministic prover for `k` sequentially iterated reductions. -/
noncomputable def Reduction.iteratePrescribed {s : ℕ → Spec} {S W : ℕ → Type}
    (R : (i : ℕ) →
      Reduction OracleSpec.empty OracleSpec.empty (s i) (S i) (W i) (S (i + 1)) (W (i + 1)))
    (P : (i : ℕ) → S i → ProverStrategy Id (s i) Unit) (y₀ : (i : ℕ) → S i) :
    (k : ℕ) → S 0 → ProverStrategy Id (iterSpec s k) Unit
  | 0, _ => ()
  | k + 1, x =>
    (Reduction.iterate R k).verifier.appendPrescribed
      (Reduction.iteratePrescribed R P y₀ k) (P k) (y₀ k) x

/-! ### First-deviation unambiguity -/

/-- Structural first-deviation unambiguity on the rounds `s`, relative to challenge samplers `smp`,
a prescribed deterministic strategy `P`, and a winning transcript event `wins`, with error `ε`.
At each prover round, any adaptive randomized continuation following a message `m ≠ P.1` wins
with probability at most `ε`, while following `P.1` preserves unambiguity on the remaining
rounds. -/
def UnambiguousFrom : (s : Spec) → PerChallenge ProbComp s →
    ProverStrategy Id s Unit → (Transcript s → Prop) → ℝ≥0∞ → Prop
  | [], _, _, _, _ => True
  | .prover M _ :: s, smp, P, wins, ε =>
    (∀ m : M, m ≠ P.1 → ∀ (α : Type)
        (st' : ProverStrategy (ProbOracleComp OracleSpec.empty) s α),
      (plainLaw (runStrategy s smp st')).toOuterMeasure {r | wins (m, r.1)} ≤ ε) ∧
      UnambiguousFrom s smp P.2 (fun τ => wins (P.1, τ)) ε
  | .verifier C :: s, smp, P, wins, ε =>
    ∀ c : C, UnambiguousFrom s smp.2 (P c) (fun τ => wins (c, τ)) ε

/-- Monotonicity of `UnambiguousFrom` in the winning event and error bound. -/
theorem UnambiguousFrom.mono : ∀ {s : Spec} {smp : PerChallenge ProbComp s}
    {P : ProverStrategy Id s Unit} {wins wins' : Transcript s → Prop} {ε ε' : ℝ≥0∞},
    (∀ τ, wins' τ → wins τ) → ε ≤ ε' →
    UnambiguousFrom s smp P wins ε → UnambiguousFrom s smp P wins' ε'
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | .prover _ _ :: _, _, _, _, _, _, _, hw, hε, h =>
    ⟨fun m hm α st' =>
      ((MeasureTheory.measure_mono fun r hr => hw (m, r.1) hr).trans (h.1 m hm α st')).trans hε,
      h.2.mono (fun _ => hw _) hε⟩
  | .verifier _ :: _, _, _, _, _, _, _, hw, hε, h =>
    fun c => (h c).mono (fun _ => hw _) hε

/-- First-deviation unambiguity holds trivially when no transcript wins. -/
theorem unambiguousFrom_false : ∀ (s : Spec) (smp : PerChallenge ProbComp s)
    (P : ProverStrategy Id s Unit) (ε : ℝ≥0∞),
    UnambiguousFrom s smp P (fun _ => False) ε
  | [], _, _, _ => trivial
  | .prover _ _ :: s, smp, P, ε =>
    ⟨fun _ _ _ _ => by simp, unambiguousFrom_false s smp P.2 ε⟩
  | .verifier _ :: s, smp, P, ε =>
    fun c => unambiguousFrom_false s smp.2 (P c) ε

/-- **Soundness from unambiguity with zero round-count overhead**: if the prescribed deterministic
strategy `P` never wins on any challenge tuple, then `ε`-unambiguity bounds the winning
probability of every adaptive randomized prover strategy by `ε`. -/
theorem unambiguousFrom_le : ∀ (s : Spec) (smp : PerChallenge ProbComp s)
    (P : ProverStrategy Id s Unit) (wins : Transcript s → Prop) (ε : ℝ≥0∞),
    UnambiguousFrom s smp P wins ε →
    (∀ c : Challenges s, ¬ wins (ProverStrategy.transcript s P c)) →
    ∀ {α : Type} (st : ProverStrategy (ProbOracleComp OracleSpec.empty) s α),
      (plainLaw (runStrategy s smp st)).toOuterMeasure {r | wins r.1} ≤ ε
  | [], _, _, _, _, _, hfail, _, _ => by
    simp [runStrategy, hfail ()]
  | .prover _ _ :: s, smp, P, wins, ε, hunamb, hfail, _, st => by
    simp only [runStrategy, plainLaw_bind]
    refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun ⟨m, st'⟩ => ?_
    simp only [plainLaw_pure]
    change ((plainLaw (runStrategy s smp st')).map fun r => ((m, r.1), r.2)).toOuterMeasure
      {r | wins r.1} ≤ ε
    rw [PMF.toOuterMeasure_map_apply]
    by_cases hm : m = P.1
    · subst hm
      exact unambiguousFrom_le s smp P.2 (fun τ => wins (P.1, τ)) ε hunamb.2 hfail st'
    · exact hunamb.1 m hm _ st'
  | .verifier C :: s, smp, P, wins, ε, hunamb, hfail, _, st => by
    simp only [runStrategy, plainLaw_bind, plainLaw_sample]
    refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun c =>
      Probability.PMF.toOuterMeasure_bind_le _ _ _ fun st' => ?_
    simp only [plainLaw_pure]
    change ((plainLaw (runStrategy s smp.2 st')).map fun r => ((c, r.1), r.2)).toOuterMeasure
      {r | wins r.1} ≤ ε
    rw [PMF.toOuterMeasure_map_apply]
    exact unambiguousFrom_le s smp.2 (P c) (fun τ => wins (c, τ)) ε
      (hunamb c) (fun cs => hfail (c, cs)) st'

/-- **Additive sequential composition of `UnambiguousFrom`**: if the first stage is
`ε₁`-unambiguous for `wins₁`, the second stage is `ε₂`-unambiguous for `wins₂ τ₁` after every
first-stage transcript `τ₁`, and any second-stage strategy wins with probability at most `ε₂`
whenever `¬ wins₁ τ₁`, then the sequential composition is `(ε₁ + ε₂)`-unambiguous. -/
theorem unambiguousFrom_append : ∀ (s₁ s₂ : Spec)
    (smp₁ : PerChallenge ProbComp s₁) (smp₂ : PerChallenge ProbComp s₂)
    (P₁ : ProverStrategy Id s₁ Unit) (next : Transcript s₁ → ProverStrategy Id s₂ Unit)
    (wins₁ : Transcript s₁ → Prop) (wins₂ : Transcript s₁ → Transcript s₂ → Prop)
    (ε₁ ε₂ : ℝ≥0∞),
    UnambiguousFrom s₁ smp₁ P₁ wins₁ ε₁ →
    (∀ τ₁, UnambiguousFrom s₂ smp₂ (next τ₁) (wins₂ τ₁) ε₂) →
    (∀ τ₁, ¬ wins₁ τ₁ → ∀ (α : Type)
        (st₂ : ProverStrategy (ProbOracleComp OracleSpec.empty) s₂ α),
      (plainLaw (runStrategy s₂ smp₂ st₂)).toOuterMeasure {r₂ | wins₂ τ₁ r₂.1} ≤ ε₂) →
    UnambiguousFrom (s₁ ++ s₂) (PerChallenge.append s₁ s₂ smp₁ smp₂)
      (ProverStrategy.appendDet s₁ s₂ P₁ next)
      (fun τ => wins₂ (Transcript.split s₁ s₂ τ).1 (Transcript.split s₁ s₂ τ).2) (ε₁ + ε₂)
  | [], _, _, _, _, _, _, _, _, _, _, h₂, _ => (h₂ ()).mono (fun _ h => h) le_add_self
  | .prover _ _ :: s₁, s₂, smp₁, smp₂, P₁, next, wins₁, wins₂, ε₁, ε₂, h₁, h₂, hfail =>
    ⟨fun m hm _ st => by
      change (plainLaw (runStrategy (s₁ ++ s₂)
        (PerChallenge.append s₁ s₂ smp₁ smp₂) st)).toOuterMeasure
        {r | wins₂ (m, (Transcript.split s₁ s₂ r.1).1) (Transcript.split s₁ s₂ r.1).2} ≤ ε₁ + ε₂
      rw [plainLaw_run_split s₁ s₂ smp₁ smp₂ st]
      refine le_trans (Probability.PMF.toOuterMeasure_bind_le_add _ _
        {r₁ | wins₁ (m, r₁.1)} _ ε₂ fun r₁ _ hr₁ => ?_)
        (add_le_add (h₁.1 m hm _ (ProverStrategy.split s₁ s₂ st)) le_rfl)
      rw [PMF.toOuterMeasure_map_apply]
      simpa only [Set.preimage_ofPred_eq, Spec.Transcript.split_append] using
        hfail (m, r₁.1) hr₁ _ r₁.2,
      unambiguousFrom_append s₁ s₂ smp₁ smp₂ P₁.2 (fun τ₁ => next (P₁.1, τ₁))
        (fun τ₁ => wins₁ (P₁.1, τ₁)) (fun τ₁ => wins₂ (P₁.1, τ₁)) ε₁ ε₂
        h₁.2 (fun τ₁ => h₂ (P₁.1, τ₁)) (fun τ₁ => hfail (P₁.1, τ₁))⟩
  | .verifier _ :: s₁, s₂, smp₁, smp₂, P₁, next, wins₁, wins₂, ε₁, ε₂, h₁, h₂, hfail =>
    fun c => unambiguousFrom_append s₁ s₂ smp₁.2 smp₂ (P₁ c) (fun τ₁ => next (c, τ₁))
      (fun τ₁ => wins₁ (c, τ₁)) (fun τ₁ => wins₂ (c, τ₁)) ε₁ ε₂
      (h₁ c) (fun τ₁ => h₂ (c, τ₁)) (fun τ₁ => hfail (c, τ₁))

/-! ### Unambiguous interactive reductions and proofs -/

/-- A plain-model public-coin verifier `V` with prescribed deterministic prover `P` is an
`ε`-unambiguous interactive reduction from `langIn` to `langOut` (an `ε`-unambiguous interactive
proof when `StmtOut = Unit` and `langOut = Set.univ`). Uses the all-input prescribed-completeness
and all-input unambiguity convention so that `ε`-soundness follows directly. -/
structure Verifier.Unambiguous {s : Spec} {StmtIn StmtOut : Type}
    (V : Verifier OracleSpec.empty s StmtIn StmtOut)
    (P : StmtIn → ProverStrategy Id s Unit)
    (langIn : Set StmtIn) (langOut : Set StmtOut) (ε : ℝ≥0∞) : Prop where
  /-- On every input and challenge tuple, the prescribed transcript lands in `langOut` iff
  `x ∈ langIn`. -/
  prescribed_iff : ∀ (x : StmtIn) (c : Challenges s),
    (∃ y ∈ langOut, V.outputOn x (ProverStrategy.transcript s (P x) c) = some y) ↔ x ∈ langIn
  /-- First-deviation `ε`-unambiguity on every input `x`. -/
  unambiguous : ∀ x : StmtIn,
    UnambiguousFrom s V.samplers (P x) (fun τ => ∃ y ∈ langOut, V.outputOn x τ = some y) ε

/-- **Unambiguity implies exact soundness**: an `ε`-unambiguous reduction is `ε`-sound in the
plain model against every adaptive randomized prover strategy, with no round-count overhead. -/
theorem Verifier.Unambiguous.sound {s : Spec} {StmtIn StmtOut : Type}
    {V : Verifier OracleSpec.empty s StmtIn StmtOut}
    {P : StmtIn → ProverStrategy Id s Unit}
    {langIn : Set StmtIn} {langOut : Set StmtOut} {ε : ℝ≥0∞}
    (h : V.Unambiguous P langIn langOut ε) :
    V.Sound (oP := OracleSpec.empty) World.plain langIn langOut ε := by
  intro x hx α Pstar
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind]
  exact Probability.PMF.toOuterMeasure_bind_le _ _ _ fun st =>
    unambiguousFrom_le s V.samplers (P x) _ ε (h.unambiguous x)
      (fun c hw => hx ((h.prescribed_iff x c).mp hw)) st

/-- The zero-round identity reduction is `0`-unambiguous. -/
theorem Verifier.Unambiguous.id {S W : Type} (L : Set S) :
    (Reduction.id (oP := OracleSpec.empty) (oV := OracleSpec.empty) (W := W)).verifier.Unambiguous
      (fun _ => ()) L L 0 where
  prescribed_iff x _ := by
    change (∃ y ∈ L, some x = some y) ↔ x ∈ L
    simp
  unambiguous _ := trivial

/-- **Sequential composition of unambiguous reductions adds errors**: composing an
`ε₁`-unambiguous reduction from `L₁` to `L₂` with an `ε₂`-unambiguous reduction from `L₂` to `L₃`
yields an `(ε₁ + ε₂)`-unambiguous reduction from `L₁` to `L₃`. -/
theorem Verifier.Unambiguous.append {s₁ s₂ : Spec} {S₁ S₂ S₃ : Type}
    {V₁ : Verifier OracleSpec.empty s₁ S₁ S₂} {V₂ : Verifier OracleSpec.empty s₂ S₂ S₃}
    {P₁ : S₁ → ProverStrategy Id s₁ Unit} {P₂ : S₂ → ProverStrategy Id s₂ Unit}
    {L₁ : Set S₁} {L₂ : Set S₂} {L₃ : Set S₃} {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : V₁.Unambiguous P₁ L₁ L₂ ε₁) (h₂ : V₂.Unambiguous P₂ L₂ L₃ ε₂) (y₀ : S₂) :
    (V₁.append V₂).Unambiguous (V₁.appendPrescribed P₁ P₂ y₀) L₁ L₃ (ε₁ + ε₂) where
  prescribed_iff x c := by
    rw [Verifier.appendPrescribed, transcript_appendDet, outputOn_append,
      Spec.Transcript.split_append]
    set τ₁ := ProverStrategy.transcript s₁ (P₁ x) (PerChallenge.split s₁ s₂ c).1
    cases hout₁ : V₁.outputOn x τ₁ with
    | none =>
      constructor
      · rintro ⟨_, _, h⟩; simp at h
      · intro hx
        obtain ⟨y, _, hy⟩ := (h₁.prescribed_iff x (PerChallenge.split s₁ s₂ c).1).mpr hx
        rw [hout₁] at hy
        cases hy
    | some y =>
      simp only [Option.getD_some, Option.bind_some, h₂.prescribed_iff y]
      rw [← h₁.prescribed_iff x (PerChallenge.split s₁ s₂ c).1]
      exact ⟨fun hy => ⟨y, hy, hout₁⟩, fun ⟨y', hy', heq⟩ => Option.some.inj (hout₁ ▸ heq) ▸ hy'⟩
  unambiguous x := by
    have hcomp := unambiguousFrom_append s₁ s₂ V₁.samplers V₂.samplers (P₁ x)
      (fun τ₁ => P₂ ((V₁.outputOn x τ₁).getD y₀))
      (fun τ₁ => ∃ y ∈ L₂, V₁.outputOn x τ₁ = some y)
      (fun τ₁ τ₂ => ∃ z ∈ L₃, (V₁.outputOn x τ₁).bind (fun y => V₂.outputOn y τ₂) = some z)
      ε₁ ε₂ (h₁.unambiguous x)
      (fun τ₁ => by
        cases hout₁ : V₁.outputOn x τ₁ with
        | none =>
          exact (unambiguousFrom_false s₂ V₂.samplers _ ε₂).mono
            (fun _ ⟨_, _, h⟩ => by simp at h) le_rfl
        | some y =>
          simpa only [Option.getD_some, Option.bind_some] using h₂.unambiguous y)
      (fun τ₁ hnot α st₂ => by
        cases hout₁ : V₁.outputOn x τ₁ with
        | none => simp
        | some y =>
          have hy : y ∉ L₂ := fun hy => hnot ⟨y, hy, hout₁⟩
          have hs := h₂.sound y hy α (pure st₂)
          simpa only [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind,
            plainLaw_pure, PMF.pure_bind, Option.bind_some, Execution.output,
            Set.preimage_ofPred_eq] using hs)
    exact hcomp.mono (fun τ => by rw [outputOn_append]; exact fun h => h) le_rfl

/-- **Iterated unambiguity**: if stage `i < k` is `ε i`-unambiguous from `L i` to `L (i + 1)`,
then the `k`-stage iteration `Reduction.iterate R k` is `(∑ i ∈ Finset.range k, ε i)`-unambiguous
from `L 0` to `L k`. -/
theorem Verifier.Unambiguous.iterate {s : ℕ → Spec} {S W : ℕ → Type}
    {R : (i : ℕ) →
      Reduction OracleSpec.empty OracleSpec.empty (s i) (S i) (W i) (S (i + 1)) (W (i + 1))}
    {P : (i : ℕ) → S i → ProverStrategy Id (s i) Unit}
    {L : (i : ℕ) → Set (S i)} {ε : ℕ → ℝ≥0∞} (y₀ : (i : ℕ) → S i) (k : ℕ)
    (h : ∀ i < k, (R i).verifier.Unambiguous (P i) (L i) (L (i + 1)) (ε i)) :
    (Reduction.iterate R k).verifier.Unambiguous
      (Reduction.iteratePrescribed R P y₀ k) (L 0) (L k) (∑ i ∈ Finset.range k, ε i) := by
  induction k with
  | zero =>
    rw [Finset.sum_range_zero]
    exact Verifier.Unambiguous.id (L 0)
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact (ih fun i hi => h i (by omega)).append (h k (by omega)) (y₀ k)

end Cslib.Interactive
