/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledge
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security and Sharpness Separations for `fzkMembership`

Original library characterizations (no cited theorem) over `Game.IndistinguishableWithin` and
`Game.SuccWithin` for the ideal single-session language-membership UC zero-knowledge functionality
`fzkMembership R` (`CslibFrontier/Crypto/Protocols/UC/Functionality/ZeroKnowledge.lean`), in the
static-corruption, call-bounded, pull-port UC execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean` (adapted from [Canetti2020], `#6043`, `#11047`):

1. **Unconditional `0`-error witness hiding
   (`fzkMembership_witnessHiding_indistinguishableWithin`):**
   for any validity-preserving witness transformation `f : X → W → W`
   (`∀ x w, R (f x w) x ↔ R w x`),
   rewriting honest prover witness inputs via `mapWitnessEnv f` preserves the joint execution
   distribution exactly (`exec_fzkMembership_mapWitnessEnv_eq`) across every adversary `A`, every
   static corruption set `C : Finset (Fin 2)`, every auxiliary input `z`, and arbitrary
   `{Resource : Type*}` / `Within` (zero call budgets, no `IsPPT`, no `[Inhabited W]`). In
   particular, swapping two valid witnesses `w₀, w₁` globally or at a single statement induces
   distinguishing advantage `0`.
2. **Unconditional `0`-error concrete ideal soundness (`fzkMembership_soundness_succWithin`):**
   lifting `fzkMembership_soundness_invariant` along arbitrary executions
   (`execMachine_fzkMembership_mem_support_sound`), no environment/adversary pair `(Z, A)` under any
   static corruption set `C` can cause honest verifier `1` to accept a false statement `x` lacking
   any witness (`¬ ∃ w, R w x`) in `zkSoundnessGame`, yielding `Game.SuccWithin` error `0` over
   arbitrary `{Resource : Type*}` and `Within`.
3. **Two `2`-query sharpness separations (`fzkLeaky`, `fzkUnchecked`):**
   * *Witness leakage (`fzkLeaky`, `zkWitnessLeakEnv`):* storing and exposing the submitted witness
     on `.leakWitness` lets the `2`-query environment `zkWitnessLeakEnv` against `dummyAdversary` at
     `0 ∉ C` distinguish `w₀` from any alternative valid witness `f x₀ w₀ ≠ w₀` with advantage `1`.
   * *Unchecked corrupt prover (`fzkUnchecked`, `zkCorruptProveAttack`):* dropping `∃ w, R w x` on
     `ZKBackdoor.corruptProve` lets the `2`-query environment `zkCorruptProveAttack` against
     `dummyAdversary` at `0 ∈ C`, `1 ∉ C` win `zkSoundnessGame` with probability `1` on any false
     statement `¬ ∃ w, R w x₀`.
   Callers compose either separation directly with `Game.IndistinguishableWithin.not_of_lt` or
   `Game.SuccWithin.not_of_lt` under `Game.WithinQueries` or any resource predicate admitting the
   attack environment.

## Scope and model conventions

All theorems hold in `cslib-frontier`'s statistical, unbounded-local-computation,
static-corruption, pull-port typed execution model (`#6043`, `#11047`):
`ProbOracleComp.IsQueryBounded` bounds external oracle queries on every path while leaving private
coin flips and local computation unbounded, and like `fzkMembership` itself, `zkSoundnessProgram`
and `fzkUnchecked` do not depend on `Polynomial` or `Negligible` runtime assumptions. Nothing here
duplicates `CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK/Concrete.lean` (realization)
or `CslibFrontier/Crypto/Protocols/UC/Functionality/NIZKConcrete.lean` (`fnizk`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.mapWitnessEnv`: validity-preserving witness rewrite on prover queries.
* `Cslib.Crypto.Protocols.UC.zkSoundnessProgram`,
  `Cslib.Crypto.Protocols.UC.zkSoundnessGame`: concrete UC soundness harness polling verifier `1`.
* `Cslib.Crypto.Protocols.UC.ZKLeakyBackdoor`, `Cslib.Crypto.Protocols.UC.ZKLeakyBackR`,
  `Cslib.Crypto.Protocols.UC.fzkLeaky`, `Cslib.Crypto.Protocols.UC.zkWitnessLeakEnv`:
  witness-leaking `fzkMembership` variant and its `2`-query distinguisher.
* `Cslib.Crypto.Protocols.UC.fzkUnchecked`,
  `Cslib.Crypto.Protocols.UC.zkCorruptProveAttack`: unchecked `corruptProve` variant and its
  `2`-query soundness attack.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fzkMembership_mapWitnessEnv_eq`,
  `Cslib.Crypto.Protocols.UC.fzkMembership_witnessHiding_indistinguishableWithin`: exact execution
  invariance and unconditional `0`-error concrete witness hiding for `fzkMembership R`.
* `Cslib.Crypto.Protocols.UC.execMachine_fzkMembership_mem_support_sound`,
  `Cslib.Crypto.Protocols.UC.fzkMembership_soundnessProgram_support_false`,
  `Cslib.Crypto.Protocols.UC.fzkMembership_soundness_succWithin`: lifted soundness invariant and
  unconditional `0`-error concrete soundness for `fzkMembership R`.
* `Cslib.Crypto.Protocols.UC.zkWitnessLeakEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.advantage_zkWitnessLeakEnv_fzkLeaky`: `2`-query budget and exact
  advantage `1` against `fzkLeaky R`.
* `Cslib.Crypto.Protocols.UC.zkCorruptProveAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProbability_zkCorruptProveAttack_fzkUnchecked`: `2`-query budget
  and exact soundness break probability `1` against `fzkUnchecked R`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and ideal
  zero-knowledge background (`fzkMembership` is this library's language-membership variant).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped NNReal

/-! ### Unconditional `0`-error witness hiding for `fzkMembership` -/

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
validity-preserving map `f` (`∀ x w, R (f x w) x ↔ R w x`). -/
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

/-- **Unconditional `0`-error concrete witness hiding for `fzkMembership R`:** over arbitrary
`{Resource : Type*}` and `Within`, every adversary `A`, every static corruption set `C`, and every
validity-preserving witness transformation `f`, `mapWitnessEnv f Z` and `Z` are indistinguishable
with error `0`. -/
theorem fzkMembership_witnessHiding_indistinguishableWithin {W X AdvQ AdvR : Type}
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
`Within`, verifier `1` never accepts a statement outside `∃ w, R w x`. -/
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

/-! ### Sharpness 1: witness-leaking variant (`fzkLeaky`, `zkWitnessLeakEnv`) -/

/-- Backdoor queries for the witness-leaking variant `fzkLeaky`: extends `ZKBackdoor` with
`.leakWitness` returning the stored witness `Option W`. -/
inductive ZKLeakyBackdoor (X : Type) : Type
  | base (q : ZKBackdoor X)
  | leakWitness

/-- Backdoor replies for `fzkLeaky`: either a `ZKBackdoor` reply `.stmt (Option X)` or a leaked
witness `.wit (Option W)`. -/
inductive ZKLeakyBackR (X W : Type) : Type
  | stmt (s : Option X)
  | wit (w : Option W)

private structure ZKLeakyState (X W : Type) : Type where
  base : ZKState X := {}
  wit : Option W := none

private noncomputable def fzkLeakyOnInput {W X : Type} (R : W → X → Prop)
    (i : Fin 2) (inp : ZKInput X W) (s : ZKLeakyState X W) :
    Option (ZKOutput X) × ZKLeakyState X W :=
  letI := Classical.propDecidable
  if i = 0 then
    match inp with
    | .prove x w =>
      if s.base.stmt.isNone then
        if R w x then (none, { base := { s.base with stmt := some x }, wit := some w })
        else (none, s)
      else (none, s)
    | .query => (none, s)
  else
    match inp with
    | .query =>
      if s.base.delivered then (s.base.stmt.map .verified, s) else (none, s)
    | .prove _ _ => (none, s)

private noncomputable def fzkLeakyOnBackdoor {W X : Type} (R : W → X → Prop)
    (q : ZKLeakyBackdoor X) (s : ZKLeakyState X W) : ZKLeakyBackR X W × ZKLeakyState X W :=
  letI := Classical.propDecidable
  match q with
  | .base .query => (.stmt s.base.stmt, s)
  | .base (.corruptProve x) =>
    if s.base.corrupt0 && s.base.stmt.isNone then
      if ∃ w, R w x then (.stmt none, { s with base := { s.base with stmt := some x } })
      else (.stmt none, s)
    else (.stmt none, s)
  | .base .deliver =>
    if s.base.stmt.isSome then
      (.stmt none, { s with base := { s.base with delivered := true } })
    else (.stmt none, s)
  | .leakWitness => (.wit s.wit, s)

/-- Witness-leaking variant of `fzkMembership R`: identical state machine on `stmt`/`delivered`,
except that an accepted `ZKInput.prove x w` stores `wit := some w` and `ZKLeakyBackdoor.leakWitness`
returns `wit`. -/
noncomputable def fzkLeaky {W X : Type} (R : W → X → Prop) :
    IdealFunctionality 2 (ZKInput X W) (ZKOutput X) (ZKLeakyBackdoor X) (ZKLeakyBackR X W) where
  State := ZKLeakyState X W
  init _ C := pure { base := { corrupt0 := decide ((0 : Fin 2) ∈ C) } }
  onInput i inp s := pure (fzkLeakyOnInput R i inp s)
  onBackdoor q s := pure (fzkLeakyOnBackdoor R q s)

/-- `2`-query distinguisher against `fzkLeaky R` and `dummyAdversary`: sends `.prove x₀ w₀` to
prover `0`, pulls `.leakWitness` via the backdoor, and outputs `decide (w = w₀)` when `some w`
is returned. -/
@[expose] def zkWitnessLeakEnv {W X : Type} [DecidableEq W] (x₀ : X) (w₀ : W) :
    Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (ZKLeakyBackdoor X))
      (RoutedNetR (ZKOutput X) (ZKLeakyBackR X W)) :=
  fun _ _ => do
    let _ ← queryParty 0 (.prove x₀ w₀)
    let r ← queryAdv (.inr .leakWitness)
    match r with
    | .inr (.wit (some w)) => return decide (w = w₀)
    | _ => return false

/-- `zkWitnessLeakEnv` makes at most `2` external queries. -/
theorem zkWitnessLeakEnv_isQueryBounded {W X : Type} [DecidableEq W]
    (x₀ : X) (w₀ : W) (κ : ℕ) (z : List Bool) :
    (zkWitnessLeakEnv x₀ w₀ κ z).IsQueryBounded 2 := by
  dsimp only [zkWitnessLeakEnv, queryParty, queryAdv]
  refine ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => ?_).mono (by decide : 1 + 1 ≤ 2)
  refine ((ProbOracleComp.IsQueryBounded.query _).bind fun r => ?_).mono (by decide : 1 + 0 ≤ 1)
  rcases r with _ | ⟨_ | ⟨_ | _⟩⟩ <;> exact .pure _ 0

private theorem eval_exec_fzkLeaky_zkWitnessLeakProg {W X : Type} [DecidableEq W]
    (R : W → X → Prop) (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C)
    (x₀ : X) (w₀ w : W) (hw : R w x₀) (κ : ℕ) (z : List Bool) :
    (exec (fzkLeaky R).toProtocol (dummyAdversary 2 _ _) C
      (fun _ _ => do
        let _ ← queryParty 0 (.prove x₀ w)
        let r ← queryAdv (.inr .leakWitness)
        match r with
        | .inr (.wit (some w')) => return decide (w' = w₀)
        | _ => return false) κ z).eval =
      PMF.pure (decide (w = w₀)) := by
  let s₀ : (corruptRouter C ((fzkLeaky R).toProtocol κ C)).State :=
    { base := { corrupt0 := decide ((0 : Fin 2) ∈ C) } }
  let s₁ : (corruptRouter C ((fzkLeaky R).toProtocol κ C)).State :=
    { base := { corrupt0 := decide ((0 : Fin 2) ∈ C), stmt := some x₀ }, wit := some w }
  have hinit : (corruptRouter C ((fzkLeaky R).toProtocol κ C)).init = pure s₀ := rfl
  have hStep0 :
      ((corruptRouter C ((fzkLeaky R).toProtocol κ C)).handle (.inl (0, .prove x₀ w))).run s₀ =
        pure (none, s₁) :=
    ((fzkLeaky R).corruptRouter_handle_inl_run_pure κ C (onIn := fzkLeakyOnInput R)
      (fun _ _ _ => rfl) 0 (.prove x₀ w) s₀).trans (by
        simp only [h0, ↓reduceIte, fzkLeakyOnInput, s₀, s₁, Option.isNone_none, hw]
        rfl)
  have hStep1 :
      ((corruptRouter C ((fzkLeaky R).toProtocol κ C)).handle (.inr (.inr .leakWitness))).run s₁ =
        pure (.inr (.wit (some w)), s₁) :=
    ((fzkLeaky R).corruptRouter_handle_inr_run_pure κ C (onIn := fzkLeakyOnInput R)
      (onBack := fzkLeakyOnBackdoor R) (fun _ _ _ => rfl) (fun _ _ => rfl)
      (.inr .leakWitness) s₁).trans (congrArg pure
        ((routedPure_inr C (fzkLeakyOnInput R) (fzkLeakyOnBackdoor R) .leakWitness s₁).trans rfl))
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, hinit]
  dsimp only [queryParty, queryAdv]
  rw [ProbComp.eval_pure, PMF.pure_bind,
    Machine.runFrom_query_bind_of_pure _ hStep0,
    Machine.runFrom_query_bind_of_pure _ hStep1,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

private theorem mapWitnessEnv_zkWitnessLeakEnv {W X : Type} [DecidableEq W]
    (x₀ : X) (w₀ : W) (f : X → W → W) (κ : ℕ) (z : List Bool) :
    mapWitnessEnv f (zkWitnessLeakEnv x₀ w₀) κ z =
      (do
        let _ ← queryParty 0 (.prove x₀ (f x₀ w₀))
        let r ← queryAdv (.inr .leakWitness)
        match r with
        | .inr (.wit (some w)) => return decide (w = w₀)
        | _ => return false) := by
  dsimp only [mapWitnessEnv, zkWitnessLeakEnv, queryParty, queryAdv]
  simp only [OracleComp.interpret_bind]
  congr 1; funext _; congr 1; funext r
  rcases r with _ | ⟨_ | ⟨_ | w⟩⟩ <;> rfl

/-- Against `fzkLeaky R` and `dummyAdversary` when prover `0` is honest (`0 ∉ C`),
`zkWitnessLeakEnv` distinguishes `mapWitnessEnv f` from the original environment with advantage `1`
whenever `R w₀ x₀`, `R (f x₀ w₀) x₀`, and `f x₀ w₀ ≠ w₀`. -/
theorem advantage_zkWitnessLeakEnv_fzkLeaky {W X : Type} [DecidableEq W]
    (R : W → X → Prop) (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C)
    (x₀ : X) (w₀ : W) (f : X → W → W)
    (hw₀ : R w₀ x₀) (hw₁ : R (f x₀ w₀) x₀) (hne : f x₀ w₀ ≠ w₀) (κ : ℕ) (z : List Bool) :
    Game.advantage
      (exec (fzkLeaky R).toProtocol (dummyAdversary 2 _ _) C
        (mapWitnessEnv f (zkWitnessLeakEnv x₀ w₀)) κ z).eval
      (exec (fzkLeaky R).toProtocol (dummyAdversary 2 _ _) C
        (zkWitnessLeakEnv x₀ w₀) κ z).eval = 1 := by
  have hL :
      (exec (fzkLeaky R).toProtocol (dummyAdversary 2 _ _) C
        (mapWitnessEnv f (zkWitnessLeakEnv x₀ w₀)) κ z).eval = PMF.pure false := by
    have hprog :
        exec (fzkLeaky R).toProtocol (dummyAdversary 2 _ _) C
            (mapWitnessEnv f (zkWitnessLeakEnv x₀ w₀)) κ z =
          exec (fzkLeaky R).toProtocol (dummyAdversary 2 _ _) C
            (fun _ _ => do
              let _ ← queryParty 0 (.prove x₀ (f x₀ w₀))
              let r ← queryAdv (.inr .leakWitness)
              match r with
              | .inr (.wit (some w)) => return decide (w = w₀)
              | _ => return false) κ z := by
      simp only [exec, mapWitnessEnv_zkWitnessLeakEnv]
    rw [hprog, eval_exec_fzkLeaky_zkWitnessLeakProg R C h0 x₀ w₀ (f x₀ w₀) hw₁ κ z,
      decide_eq_false hne]
  have hR :
      (exec (fzkLeaky R).toProtocol (dummyAdversary 2 _ _) C
        (zkWitnessLeakEnv x₀ w₀) κ z).eval = PMF.pure true := by
    have hprog :
        exec (fzkLeaky R).toProtocol (dummyAdversary 2 _ _) C
            (zkWitnessLeakEnv x₀ w₀) κ z =
          exec (fzkLeaky R).toProtocol (dummyAdversary 2 _ _) C
            (fun _ _ => do
              let _ ← queryParty 0 (.prove x₀ w₀)
              let r ← queryAdv (.inr .leakWitness)
              match r with
              | .inr (.wit (some w')) => return decide (w' = w₀)
              | _ => return false) κ z := rfl
    rw [hprog, eval_exec_fzkLeaky_zkWitnessLeakProg R C h0 x₀ w₀ w₀ hw₀ κ z, decide_eq_true rfl]
  rw [hL, hR]
  exact Game.advantage_pure_of_ne (by decide)

/-! ### Sharpness 2: unchecked `corruptProve` variant (`fzkUnchecked`, `zkCorruptProveAttack`) -/

private def fzkUncheckedOnBackdoor {X : Type} (q : ZKBackdoor X) (s : ZKState X) :
    Option X × ZKState X :=
  match q with
  | .query => (s.stmt, s)
  | .corruptProve x =>
    if s.corrupt0 && s.stmt.isNone then (none, { s with stmt := some x }) else (none, s)
  | .deliver =>
    if s.stmt.isSome then (none, { s with delivered := true }) else (none, s)

/-- Unsound variant of `fzkMembership R`: identical on honest inputs and delivery, except that
`ZKBackdoor.corruptProve x` records `some x` whenever `corrupt0 && stmt.isNone` without checking
`∃ w, R w x`. -/
noncomputable def fzkUnchecked {W X : Type} (R : W → X → Prop) :
    IdealFunctionality 2 (ZKInput X W) (ZKOutput X) (ZKBackdoor X) (Option X) where
  State := ZKState X
  init _ C := pure { corrupt0 := decide ((0 : Fin 2) ∈ C) }
  onInput := (fzkMembership R).onInput
  onBackdoor q s := pure (fzkUncheckedOnBackdoor q s)

/-- `2`-query environment attacking `fzkUnchecked R` at `0 ∈ C, 1 ∉ C` against `dummyAdversary`:
sends `corruptProve x₀` and `deliver` on the backdoor, allowing `zkSoundnessGame` to observe
`.verified x₀` on honest verifier `1`. -/
@[expose] def zkCorruptProveAttack {W X : Type} (x₀ : X) :
    Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (ZKBackdoor X)) (RoutedNetR (ZKOutput X) (Option X)) :=
  fun _ _ => do
    let _ ← queryAdv (.inr (.corruptProve x₀))
    let _ ← queryAdv (.inr .deliver)
    return false

/-- `zkCorruptProveAttack` makes at most `2` external queries. -/
theorem zkCorruptProveAttack_isQueryBounded {W X : Type} (x₀ : X) (κ : ℕ) (z : List Bool) :
    (zkCorruptProveAttack (W := W) x₀ κ z).IsQueryBounded 2 := by
  dsimp only [zkCorruptProveAttack, queryAdv]
  refine ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => ?_).mono (by decide : 1 + 1 ≤ 2)
  exact ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono
    (by decide : 1 + 0 ≤ 1)

/-- Against `fzkUnchecked R` and `dummyAdversary` when prover `0` is corrupted (`0 ∈ C`) and
verifier `1` is honest (`1 ∉ C`), `zkCorruptProveAttack x₀` succeeds in `zkSoundnessGame` with
probability `1` on any false statement `¬ ∃ w, R w x₀`. -/
theorem succProbability_zkCorruptProveAttack_fzkUnchecked {W X : Type} (R : W → X → Prop)
    (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (x₀ : X) (hx₀ : ¬ ∃ w, R w x₀) (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (zkSoundnessGame (fzkUnchecked R).toProtocol R (dummyAdversary 2 _ _) C z
        (zkCorruptProveAttack x₀) κ) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  let onIn : Fin 2 → ZKInput X W → ZKState X → Option (ZKOutput X) × ZKState X := fun i inp s =>
    letI := Classical.propDecidable
    if i = 0 then
      match inp with
      | .prove x w =>
        if s.stmt.isNone then
          if R w x then (none, { s with stmt := some x }) else (none, s)
        else (none, s)
      | .query => (none, s)
    else
      match inp with
      | .query => if s.delivered then (s.stmt.map .verified, s) else (none, s)
      | .prove _ _ => (none, s)
  let s₀ : (corruptRouter C ((fzkUnchecked R).toProtocol κ C)).State :=
    { corrupt0 := decide ((0 : Fin 2) ∈ C) }
  let s₁ : (corruptRouter C ((fzkUnchecked R).toProtocol κ C)).State :=
    { corrupt0 := decide ((0 : Fin 2) ∈ C), stmt := some x₀ }
  let s₂ : (corruptRouter C ((fzkUnchecked R).toProtocol κ C)).State :=
    { corrupt0 := decide ((0 : Fin 2) ∈ C), stmt := some x₀, delivered := true }
  have hIn : ∀ i inp s, ((fzkUnchecked R).onInput i inp).run s = pure (onIn i inp s) :=
    fun i inp s => by
      cases inp <;> dsimp only [fzkUnchecked, fzkMembership, onIn, StateT.run] <;> split_ifs <;> rfl
  have hinit : (corruptRouter C ((fzkUnchecked R).toProtocol κ C)).init = pure s₀ := rfl
  have hStep0 : ((corruptRouter C ((fzkUnchecked R).toProtocol κ C)).handle
      (.inr (.inr (.corruptProve x₀)))).run s₀ = pure (.inr (none : Option X), s₁) :=
    ((fzkUnchecked R).corruptRouter_handle_inr_run_pure κ C (onIn := onIn)
      (onBack := fzkUncheckedOnBackdoor) hIn (fun _ _ => rfl)
      (.inr (.corruptProve x₀)) s₀).trans (congrArg pure ((routedPure_inr C onIn
        fzkUncheckedOnBackdoor (.corruptProve x₀) s₀).trans (by
          simp only [fzkUncheckedOnBackdoor, s₀, s₁, h0, decide_true, Bool.true_and,
            Option.isNone_none, ↓reduceIte]
          rfl)))
  have hStep1 : ((corruptRouter C ((fzkUnchecked R).toProtocol κ C)).handle
      (.inr (.inr .deliver))).run s₁ = pure (.inr (none : Option X), s₂) :=
    ((fzkUnchecked R).corruptRouter_handle_inr_run_pure κ C (onIn := onIn)
      (onBack := fzkUncheckedOnBackdoor) hIn (fun _ _ => rfl) (.inr .deliver) s₁).trans
      (congrArg pure ((routedPure_inr C onIn fzkUncheckedOnBackdoor .deliver s₁).trans (by
        simp only [fzkUncheckedOnBackdoor, s₁, s₂, Option.isSome_some, ↓reduceIte]
        rfl)))
  have hStep2 : ((corruptRouter C ((fzkUnchecked R).toProtocol κ C)).handle
      (.inl (1, .query))).run s₂ = pure (some (.verified x₀), s₂) :=
    ((fzkUnchecked R).corruptRouter_handle_inl_run_pure κ C (onIn := onIn) hIn
      1 .query s₂).trans (by
        simp only [h1, ↓reduceIte, onIn, show (1 : Fin 2) ≠ 0 by decide, s₂, Option.map_some]
        rfl)
  change (exec (fzkUnchecked R).toProtocol (dummyAdversary 2 _ _) C
    (fun κ z => zkSoundnessProgram R (zkCorruptProveAttack x₀) κ z) κ z).eval = PMF.pure true
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, hinit]
  dsimp only [zkSoundnessProgram, zkCorruptProveAttack, queryAdv, queryParty]
  rw [ProbComp.eval_pure, PMF.pure_bind, Machine.runFrom_bind,
    Machine.runFrom_query_bind_of_pure _ hStep0, Machine.runFrom_query_bind_of_pure _ hStep1,
    Machine.runFrom_pure, Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
    Machine.runFrom_query_bind_of_pure _ hStep2, Machine.runFrom_pure, Machine.closeEval_pure,
    PMF.pure_map]
  simp only [@decide_eq_true_eq _ (Classical.propDecidable _) |>.mpr hx₀]

end Cslib.Crypto.Protocols.UC
