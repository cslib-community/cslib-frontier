/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledge
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security for `fzkMembership`

Original library characterizations (no cited theorem) over `Game.IndistinguishableWithin` and
`Game.SuccWithin` for the ideal single-session language-membership UC zero-knowledge functionality
`fzkMembership R` (`CslibFrontier/Crypto/Protocols/UC/Functionality/ZeroKnowledge.lean`), in the
static-corruption, call-bounded, pull-port UC execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean` (adapted from [Canetti2020], `#6043`, `#11047`):

1. **Unconditional `0`-error witness indistinguishability (WI)
   (`fzkMembership_witnessIndistinguishable_indistinguishableWithin`):**
   for any validity-preserving witness transformation `f : X → W → W`
   (`∀ x w, R (f x w) x ↔ R w x`),
   rewriting honest prover witness inputs via `mapWitnessEnv f` preserves the joint execution
   distribution exactly (`exec_fzkMembership_mapWitnessEnv_eq`) across every adversary `A`, every
   static corruption set `C : Finset (Fin 2)`, every auxiliary input `z`, and arbitrary
   `{Resource : Type*}` / `Within` (zero call budgets, no `IsPPT`, no `[Inhabited W]`). In
   particular, swapping two valid witnesses `w₀, w₁` globally or at a single statement induces
   distinguishing advantage `0`. (When `0 ∈ C`, `corruptRouter` discards `queryParty 0 (.prove x w)`
   for every protocol, so witness indistinguishability is non-trivial when prover `0` is honest,
   `0 ∉ C`.)
2. **Unconditional `0`-error concrete ideal soundness (`fzkMembership_soundness_succWithin`):**
   lifting `fzkMembership_soundness_invariant` along arbitrary executions
   (`execMachine_fzkMembership_mem_support_sound`), no environment/adversary pair `(Z, A)` under any
   static corruption set `C` can cause honest verifier `1` to accept a false statement `x` lacking
   any witness (`¬ ∃ w, R w x`) in `zkSoundnessGame`, yielding `Game.SuccWithin` error `0` over
   arbitrary `{Resource : Type*}` and `Within`.

## Scope and model conventions

All theorems hold in `cslib-frontier`'s statistical, unbounded-local-computation,
static-corruption, pull-port typed execution model (`#6043`, `#11047`):
`ProbOracleComp.IsQueryBounded` bounds external oracle queries on every path while leaving private
coin flips and local computation unbounded, and like `fzkMembership` itself, `zkSoundnessProgram`
does not depend on `Polynomial` or `Negligible` runtime assumptions. Nothing here duplicates
`CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK/Concrete.lean` (realization)
or `CslibFrontier/Crypto/Protocols/UC/Functionality/NIZKConcrete.lean` (`fnizk`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.mapWitnessEnv`: validity-preserving witness rewrite on prover queries.
* `Cslib.Crypto.Protocols.UC.zkSoundnessProgram`,
  `Cslib.Crypto.Protocols.UC.zkSoundnessGame`: concrete UC soundness harness polling verifier `1`.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fzkMembership_mapWitnessEnv_eq`,
  `Cslib.Crypto.Protocols.UC.fzkMembership_witnessIndistinguishable_indistinguishableWithin`: exact
  execution invariance and unconditional `0`-error concrete witness indistinguishability for
  `fzkMembership R`.
* `Cslib.Crypto.Protocols.UC.execMachine_fzkMembership_mem_support_sound`,
  `Cslib.Crypto.Protocols.UC.fzkMembership_soundnessProgram_support_false`,
  `Cslib.Crypto.Protocols.UC.fzkMembership_soundness_succWithin`: lifted soundness invariant and
  unconditional `0`-error concrete soundness for `fzkMembership R`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and ideal
  zero-knowledge background (`fzkMembership` is this library's language-membership variant).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped NNReal

/-! ### Unconditional `0`-error witness indistinguishability for `fzkMembership` -/

/-- Environment wrapper transforming every prover query `.prove x w` via `f x w`, leaving
`.query` calls, adversary queries, and private coins untouched. -/
@[expose] def mapWitnessEnv {W X AdvQ AdvR : Type} (f : X → W → W)
    (Z : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) :
    Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR :=
  fun κ z =>
    OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => OracleComp.query
          (spec := probOracleSpec (execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)) (.inl k))
        fun
          | .inl (i, .prove x w) =>
            ProbOracleComp.query (spec := execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)
              (.inl (i, .prove x (f x w)))
          | q =>
            ProbOracleComp.query (spec := execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) q)
      (Z κ z)

/-- Executing `fzkMembership R` against any adversary `A`, static corruption set `C`, and
environment `Z` yields the exact same distribution after transforming submitted witnesses via any
validity-preserving map `f` (`∀ x w, R (f x w) x ↔ R w x`). Note that when `0 ∈ C`,
`corruptRouter` swallows `queryParty 0 (.prove x w)` for every protocol, so witness
indistinguishability is non-trivial when prover `0` is honest (`0 ∉ C`). -/
theorem exec_fzkMembership_mapWitnessEnv_eq {W X AdvQ AdvR : Type} (R : W → X → Prop)
    (f : X → W → W) (hf : ∀ x w, R (f x w) x ↔ R w x)
    (A : FzkMembershipAdversary X W AdvQ AdvR) (C : Finset (Fin 2))
    (Z : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (fzkMembership R).toProtocol A C (mapWitnessEnv f Z) κ z =
      exec (fzkMembership R).toProtocol A C Z κ z := by
  let strip : (q : (Fin 2 × ZKInput X W) ⊕ AdvQ) →
      ProbOracleComp (execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)
        (execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR q)
    | .inl (i, .prove x w) =>
      ProbOracleComp.query (spec := execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)
        (.inl (i, .prove x (f x w)))
    | q =>
      ProbOracleComp.query (spec := execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) q
  refine Machine.run_interpret_stripNoop (execMachine (fzkMembership R).toProtocol A κ C) strip
    (fun q s => ?_) (Z κ z)
  rcases q with ⟨i, inp⟩ | a
  · cases inp with
    | query => uc_norm [strip]
    | prove x w =>
      by_cases hi : i ∈ C
      · uc_norm [strip, execMachine_handle_inl_of_mem _ A κ C hi]
      · uc_norm [strip, execMachine_handle_inl_of_notMem _ A κ C hi]
        dsimp only [IdealFunctionality.toProtocol, fzkMembership, StateT.run, Functor.map,
          StateT.map]
        by_cases h0 : i = 0
        · simp only [h0, ↓reduceIte]
          by_cases hr : R w x
          · simp only [hr, (hf x w).mpr hr, ↓reduceIte]
          · simp only [hr, mt (hf x w).mp hr, ↓reduceIte]
        · simp only [h0, ↓reduceIte]
  · uc_norm [strip]

/-- **Unconditional `0`-error concrete witness indistinguishability (WI) for `fzkMembership R`:**
over arbitrary `{Resource : Type*}` and `Within`, every adversary `A`, every static corruption set
`C`, and every validity-preserving witness transformation `f`, `mapWitnessEnv f Z` and `Z` are
indistinguishable with error `0`. When `0 ∈ C`, `corruptRouter` discards `queryParty 0 (.prove x w)`
for every protocol, so the separation is non-trivial when prover `0` is honest (`0 ∉ C`). -/
theorem fzkMembership_witnessIndistinguishable_indistinguishableWithin {W X AdvQ AdvR : Type}
    {Resource : Type*} (R : W → X → Prop) (f : X → W → W)
    (hf : ∀ x w, R (f x w) x ↔ R w x)
    (A : FzkMembershipAdversary X W AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (fzkMembership R).toProtocol A C (mapWitnessEnv f Z) κ z).eval)
      (fun Z κ => (exec (fzkMembership R).toProtocol A C Z κ z).eval)
      Within (fun _ _ => 0) :=
  fun κ _ Z _ => by
    dsimp only
    rw [exec_fzkMembership_mapWitnessEnv_eq R f hf A C Z κ z, Game.advantage_self]

/-! ### Unconditional `0`-error concrete ideal soundness for `fzkMembership` -/

/-- Concrete UC soundness harness for 2-party `ZKInput`/`ZKOutput` protocols: executes `Z κ z`
and then polls verifier `1` via `queryParty 1 .query`. Outputs `true` iff verifier `1` outputs
`some (.verified x)` for a false statement (`¬ ∃ w, R w x`); when `1 ∈ C`, `corruptRouter`
returns `none` so the output is `false`. -/
@[expose] noncomputable def zkSoundnessProgram {W X AdvQ AdvR : Type} (R : W → X → Prop)
    (Z : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    ProbOracleComp (execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) Bool := do
  let _ ← Z κ z
  let out ← queryParty (1 : Fin 2) .query
  match out with
  | some (.verified x) =>
    letI := Classical.propDecidable
    return decide (¬ ∃ w, R w x)
  | none => return false

/-- Concrete UC soundness game for an arbitrary `ZKInput`/`ZKOutput` protocol `π`, adversary `A`,
static corruption set `C`, and auxiliary input `z`. -/
@[expose] noncomputable def zkSoundnessGame {W X NetQ NetR AdvQ AdvR : Type}
    (π : Protocol 2 (ZKInput X W) (ZKOutput X) NetQ NetR) (R : W → X → Prop)
    (A : ExecAdversary 2 (ZKInput X W) (ZKOutput X) NetQ NetR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) (κ : ℕ) : Game :=
  ((execMachine π A κ C).run (zkSoundnessProgram R Z κ z)).eval

/-- Every execution of `(fzkMembership R).toProtocol` starting from an initial state preserves the
language-membership soundness invariant `∀ x, s.stmt = some x → ∃ w, R w x`. -/
theorem execMachine_fzkMembership_mem_support_sound {W X AdvQ AdvR α : Type}
    (R : W → X → Prop) (A : FzkMembershipAdversary X W AdvQ AdvR) (κ : ℕ)
    (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) α)
    {st₀ : (execMachine (fzkMembership R).toProtocol A κ C).State}
    (hst₀ : st₀ ∈ (execMachine (fzkMembership R).toProtocol A κ C).init.eval.support)
    {a : α} {st₁ : (execMachine (fzkMembership R).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fzkMembership R).toProtocol A κ C).runFrom prog st₀)).support) :
    ∀ x, st₁.2.stmt = some x → ∃ w, R w x := by
  have hinit : ∀ x, st₀.2.stmt = some x → ∃ w, R w x := by
    have hP := (mem_support_execMachine_init hst₀).2
    supp_cases hP [IdealFunctionality.toProtocol, fzkMembership] with hP
    rw [hP]
    intro x hx'
    cases hx'
  exact execMachine_invariant_of_mem_support_runFrom (fzkMembership R).toProtocol A κ C
    (fun s s' => (∀ x, s.stmt = some x → ∃ w, R w x) → ∀ x, s'.stmt = some x → ∃ w, R w x)
    (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h))
    (fun q₀ s₀ r₀ hr₀ hs =>
      fzkMembership_soundness_invariant R κ C q₀ s₀ hs (by
        dsimp only [IdealFunctionality.toProtocol] at hr₀
        exact hr₀))
    prog st₀ hx hinit

/-- Every supported output of `zkSoundnessGame` against `fzkMembership R` is `false`. -/
theorem fzkMembership_soundnessProgram_support_false {W X AdvQ AdvR : Type}
    (R : W → X → Prop) (A : FzkMembershipAdversary X W AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) (κ : ℕ) {b : Bool}
    (hb : b ∈ (zkSoundnessGame (fzkMembership R).toProtocol R A C z Z κ).support) :
    b = false := by
  change b ∈ (Machine.closeEval ((execMachine _ A κ C).link _)).support at hb
  supp_cases hb [Machine.link, Machine.closeEval_bind, Machine.closeEval_map,
    Machine.closeEval_sample, zkSoundnessProgram, Machine.runFrom_bind]
    with ⟨st₀, hst₀, ⟨b', stFin⟩, ⟨⟨_, st₁⟩, hrunZ, ⟨out, st₂⟩, hpoll, hafter⟩, rfl⟩
  dsimp only at hpoll
  have hsound₁ := execMachine_fzkMembership_mem_support_sound R A κ C (Z κ z) hst₀ hrunZ
  have hpure : ∀ {r : Bool} {s : (execMachine (fzkMembership R).toProtocol A κ C).State},
      (b', stFin) ∈ (Machine.closeEval
        ((execMachine (fzkMembership R).toProtocol A κ C).runFrom (pure r) s)).support →
      b' = r := by
    intro r s hr
    supp_cases hr [Machine.runFrom_pure, Machine.closeEval_pure]
    rfl
  rw [queryParty, Machine.runFrom_query] at hpoll
  rcases st₁ with ⟨stA₁, stF₁⟩
  by_cases h1 : (1 : Fin 2) ∈ C
  · replace hpoll := Eq.mp (congrArg (fun d => (out, st₂) ∈ PMF.support d)
      (closeEval_execMachine_ideal_inl_of_mem (fzkMembership R) A κ h1 .query (stA₁, stF₁))) hpoll
    supp_cases hpoll
    exact hpure hafter
  · replace hpoll := Eq.mp (congrArg (fun d => (out, st₂) ∈ PMF.support d)
      (closeEval_execMachine_ideal_inl_of_notMem (fzkMembership R) A κ h1 .query (stA₁, stF₁)))
      hpoll
    dsimp only [fzkMembership, StateT.run] at hpoll
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hpoll
    cases hdel : stF₁.delivered
    · simp only [hdel, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map] at hpoll
      supp_cases hpoll
      exact hpure hafter
    · simp only [hdel, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map] at hpoll
      supp_cases hpoll
      cases hstmt : stF₁.stmt with
      | none =>
        rw [hstmt] at hafter
        supp_cases hafter [Option.map]
        exact hpure hafter
      | some x =>
        rw [hstmt] at hafter
        supp_cases hafter [Option.map]
        exact (hpure hafter).trans
          (@decide_eq_false _ (Classical.propDecidable _) (not_not.mpr (hsound₁ x hstmt)))

/-- **Unconditional `0`-error concrete ideal soundness for `fzkMembership R`:** over arbitrary
adversaries `A`, static corruption sets `C`, auxiliary inputs `z`, `{Resource : Type*}`, and
`Within`, verifier `1` never accepts a statement outside `∃ w, R w x`. (When `1 ∈ C`,
`corruptRouter` blocks `queryParty 1 .query` with `none`, so `zkSoundnessGame` trivially outputs
`false`; the separation is non-trivial when verifier `1` is honest, `1 ∉ C`.) -/
theorem fzkMembership_soundness_succWithin {W X AdvQ AdvR : Type} {Resource : Type*}
    (R : W → X → Prop) (A : FzkMembershipAdversary X W AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR → Prop) :
    Game.SuccWithin (zkSoundnessGame (fzkMembership R).toProtocol R A C z) Within
      (fun _ _ => 0) := by
  intro κ _ Z _
  have hzero : (zkSoundnessGame (fzkMembership R).toProtocol R A C z Z κ) true = 0 :=
    (PMF.apply_eq_zero_iff _ true).mpr fun hmem =>
      Bool.false_ne_true
        (fzkMembership_soundnessProgram_support_false R A C z Z κ hmem).symm
  simp only [Game.succProbability, hzero, ENNReal.toNNReal_zero, le_refl]

end Cslib.Crypto.Protocols.UC
