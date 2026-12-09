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
import CslibFrontier.Crypto.Protocols.UC.ComposeStep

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

* `Cslib.Crypto.Protocols.UC.mapWitnessInput`,
  `Cslib.Crypto.Protocols.UC.mapWitnessEnv`: validity-preserving witness rewrite on prover queries.
* `Cslib.Crypto.Protocols.UC.zkSoundnessProgram`,
  `Cslib.Crypto.Protocols.UC.zkSoundnessGame`: concrete UC soundness harness polling verifier `1`.
* `Cslib.Crypto.Protocols.UC.ZKLeakyBackdoor`, `Cslib.Crypto.Protocols.UC.ZKLeakyBackR`,
  `Cslib.Crypto.Protocols.UC.ZKLeakyState`, `Cslib.Crypto.Protocols.UC.ZKLeakyState.input`,
  `Cslib.Crypto.Protocols.UC.ZKLeakyState.backdoor`, `Cslib.Crypto.Protocols.UC.fzkLeaky`,
  `Cslib.Crypto.Protocols.UC.zkWitnessLeakEnv`: witness-leaking `fzkMembership` variant and its
  `2`-query distinguisher.
* `Cslib.Crypto.Protocols.UC.fzkInputStep`, `Cslib.Crypto.Protocols.UC.fzkUncheckedBackdoor`,
  `Cslib.Crypto.Protocols.UC.fzkUnchecked`, `Cslib.Crypto.Protocols.UC.zkCorruptProveAttack`:
  unchecked `corruptProve` variant and its `2`-query soundness attack.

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

/-- Rewrite the witness in `.prove x w` via `f x w`, leaving `.query` calls unchanged. -/
@[expose] def mapWitnessInput {W X : Type} (f : X → W → W) : ZKInput X W → ZKInput X W
  | .prove x w => .prove x (f x w)
  | .query => .query

/-- Environment wrapper transforming every prover query `.prove x w` via `mapWitnessInput f`,
leaving `.query` calls, adversary queries, and private coins untouched. -/
@[expose] def mapWitnessEnv {W X AdvQ AdvR : Type} (f : X → W → W)
    (Z : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) :
    Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR :=
  fun κ z =>
    OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => OracleComp.query
          (spec := probOracleSpec (execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)) (.inl k))
        fun
          | .inl (i, inp) =>
            ProbOracleComp.query (spec := execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)
              (.inl (i, mapWitnessInput f inp))
          | .inr a =>
            ProbOracleComp.query (spec := execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) (.inr a))
      (Z κ z)

private theorem fzkMembership_onInput_mapWitness {W X : Type} (R : W → X → Prop)
    (f : X → W → W) (hf : ∀ x w, R (f x w) x ↔ R w x) (i : Fin 2)
    (inp : ZKInput X W) :
    (fzkMembership R).onInput i (mapWitnessInput f inp) = (fzkMembership R).onInput i inp := by
  funext s
  cases inp with
  | query => rfl
  | prove x w =>
    dsimp only [fzkMembership, mapWitnessInput, StateT.run]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      rw [show R (f x w) x = R w x from propext (hf x w)]
    · simp only [hi, ↓reduceIte]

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
    | .inl (i, inp) =>
      ProbOracleComp.query (spec := execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)
        (.inl (i, mapWitnessInput f inp))
    | .inr a =>
      ProbOracleComp.query (spec := execSpec 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR) (.inr a)
  refine Machine.run_interpret_stripNoop (execMachine (fzkMembership R).toProtocol A κ C) strip
    (fun q s => ?_) (Z κ z)
  rcases q with ⟨i, inp⟩ | a
  · dsimp only [strip]
    erw [Machine.runFrom_query]
    by_cases hi : i ∈ C
    · erw [execMachine_handle_inl_of_mem _ A κ C hi, execMachine_handle_inl_of_mem _ A κ C hi]
    · erw [execMachine_handle_inl_of_notMem _ A κ C hi,
        execMachine_handle_inl_of_notMem _ A κ C hi]
      dsimp only [IdealFunctionality.toProtocol]
      rw [fzkMembership_onInput_mapWitness R f hf i inp]
  · dsimp only [strip]
    exact Machine.runFrom_query _ (Sum.inr a) s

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
    dsimp only [IdealFunctionality.toProtocol, fzkMembership] at hP
    erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hP
    intro x hx'
    rw [hP] at hx'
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
  erw [Machine.link, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hb
  rcases hb with ⟨st₀, hst₀, hmap⟩
  rw [Machine.closeEval_map, PMF.mem_support_map_iff] at hmap
  rcases hmap with ⟨⟨b', stFin⟩, hprog, rfl⟩
  erw [Machine.closeEval_sample] at hst₀
  simp only [zkSoundnessProgram, Machine.runFrom_bind, Machine.closeEval_bind,
    PMF.mem_support_bind_iff] at hprog
  rcases hprog with ⟨⟨_, sA₁, sF₁⟩, hrunZ, ⟨out, st₂⟩, hpoll, hafter⟩
  have hsound₁ := execMachine_fzkMembership_mem_support_sound R A κ C (Z κ z) hst₀ hrunZ
  by_cases h1 : (1 : Fin 2) ∈ C
  · erw [Machine.runFrom_query, execMachine_handle_inl_of_mem _ A κ C h1, StateT.run_pure,
      Machine.closeEval_pure, PMF.mem_support_pure_iff] at hpoll
    cases hpoll
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hafter
    exact (Prod.mk.inj hafter).1
  · erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ A κ C h1] at hpoll
    dsimp only [IdealFunctionality.toProtocol, fzkMembership, StateT.run] at hpoll
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [hne, ↓reduceIte] at hpoll
    rw [Machine.closeEval_map, Machine.closeEval_sample] at hpoll
    cases hdel : sF₁.delivered
    · simp only [hdel, Bool.false_eq_true, ↓reduceIte] at hpoll
      erw [ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hpoll
      cases hpoll
      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hafter
      exact (Prod.mk.inj hafter).1
    · simp only [hdel, ↓reduceIte] at hpoll
      erw [ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hpoll
      cases hpoll
      cases hstmt : sF₁.stmt with
      | none =>
        rw [hstmt] at hafter
        dsimp only [Option.map] at hafter
        erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hafter
        exact (Prod.mk.inj hafter).1
      | some x =>
        rw [hstmt] at hafter
        dsimp only [Option.map] at hafter
        erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hafter
        exact (Prod.mk.inj hafter).1.trans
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
  deriving DecidableEq, Repr

/-- Backdoor replies for `fzkLeaky`: either a `ZKBackdoor` reply `.stmt (Option X)` or a leaked
witness `.wit (Option W)`. -/
inductive ZKLeakyBackR (X W : Type) : Type
  | stmt (s : Option X)
  | wit (w : Option W)
  deriving DecidableEq, Repr

/-- Internal state of `fzkLeaky`, augmenting `ZKState X` with the stored witness `wit : Option W`.
-/
structure ZKLeakyState (X W : Type) : Type where
  /-- Underlying state matching `fzkMembership`. -/
  base : ZKState X := {}
  /-- Witness recorded upon accepting an honest prover query. -/
  wit : Option W := none
  deriving DecidableEq, Repr

/-- Pure party-input step of `fzkLeaky R`: honest prover `0` records `stmt := some x` and
`wit := some w` when `stmt = none` and `R w x`. -/
@[expose] noncomputable def ZKLeakyState.input {W X : Type} (R : W → X → Prop)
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
    | .query => if s.base.delivered then (s.base.stmt.map .verified, s) else (none, s)
    | .prove _ _ => (none, s)

/-- Pure backdoor step of `fzkLeaky R`: handles `ZKBackdoor` queries on `base` and returns
`.wit s.wit` on `.leakWitness`. -/
@[expose] noncomputable def ZKLeakyState.backdoor {W X : Type} (R : W → X → Prop)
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
@[expose] noncomputable def fzkLeaky {W X : Type} (R : W → X → Prop) :
    IdealFunctionality 2 (ZKInput X W) (ZKOutput X) (ZKLeakyBackdoor X) (ZKLeakyBackR X W) where
  State := ZKLeakyState X W
  init _ C := pure { base := { corrupt0 := decide ((0 : Fin 2) ∈ C) } }
  onInput i inp s := pure (ZKLeakyState.input R i inp s)
  onBackdoor q s := pure (ZKLeakyState.backdoor R q s)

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
  let F := fzkLeaky R
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  erw [ProbComp.eval_pure, PMF.pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    F.corruptRouter_handle_inl_run_pure κ C (fun _ _ _ => rfl), pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query,
    F.corruptRouter_handle_inr_run_pure κ C (fun _ _ _ => rfl) (fun _ _ => rfl), pure_bind]
  simp only [ZKLeakyState.input, h0, ↓reduceIte, Option.isNone_none, hw]
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

private theorem mapWitnessEnv_zkWitnessLeakEnv {W X : Type} [DecidableEq W]
    (x₀ : X) (w₀ : W) (f : X → W → W) (κ : ℕ) (z : List Bool) :
    mapWitnessEnv f (zkWitnessLeakEnv x₀ w₀) κ z =
      (do
        let _ ← queryParty 0 (.prove x₀ (f x₀ w₀))
        let r ← queryAdv (.inr .leakWitness)
        match r with
        | .inr (.wit (some w)) => return decide (w = w₀)
        | _ => return false) := by
  dsimp only [mapWitnessEnv, zkWitnessLeakEnv, mapWitnessInput, queryParty, queryAdv]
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
  have hR :
      exec (fzkLeaky R).toProtocol (dummyAdversary 2 _ _) C
          (zkWitnessLeakEnv x₀ w₀) κ z =
        exec (fzkLeaky R).toProtocol (dummyAdversary 2 _ _) C
          (fun _ _ => do
            let _ ← queryParty 0 (.prove x₀ w₀)
            let r ← queryAdv (.inr .leakWitness)
            match r with
            | .inr (.wit (some w)) => return decide (w = w₀)
            | _ => return false) κ z := rfl
  rw [hL, hR, eval_exec_fzkLeaky_zkWitnessLeakProg R C h0 x₀ w₀ (f x₀ w₀) hw₁ κ z,
    eval_exec_fzkLeaky_zkWitnessLeakProg R C h0 x₀ w₀ w₀ hw₀ κ z]
  simp [hne, Game.advantage, Game.succProbability]

/-! ### Sharpness 2: unchecked `corruptProve` variant (`fzkUnchecked`, `zkCorruptProveAttack`) -/

/-- Pure party-input step matching `fzkMembership R`. -/
@[expose] noncomputable def fzkInputStep {W X : Type} (R : W → X → Prop)
    (i : Fin 2) (inp : ZKInput X W) (s : ZKState X) : Option (ZKOutput X) × ZKState X :=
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

/-- Pure backdoor step of `fzkUnchecked R`: omits the `∃ w, R w x` check on `.corruptProve x`. -/
@[expose] noncomputable def fzkUncheckedBackdoor {X : Type}
    (q : ZKBackdoor X) (s : ZKState X) : Option X × ZKState X :=
  match q with
  | .query => (s.stmt, s)
  | .corruptProve x =>
    if s.corrupt0 && s.stmt.isNone then (none, { s with stmt := some x }) else (none, s)
  | .deliver =>
    if s.stmt.isSome then (none, { s with delivered := true }) else (none, s)

/-- Unsound variant of `fzkMembership R`: identical on honest inputs and delivery, except that
`ZKBackdoor.corruptProve x` records `some x` whenever `corrupt0 && stmt.isNone` without checking
`∃ w, R w x`. -/
@[expose] noncomputable def fzkUnchecked {W X : Type} (R : W → X → Prop) :
    IdealFunctionality 2 (ZKInput X W) (ZKOutput X) (ZKBackdoor X) (Option X) where
  State := ZKState X
  init _ C := pure { corrupt0 := decide ((0 : Fin 2) ∈ C) }
  onInput i inp s := pure (fzkInputStep R i inp s)
  onBackdoor q s := pure (fzkUncheckedBackdoor q s)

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
  let F := fzkUnchecked R
  have hgame :
      zkSoundnessGame F.toProtocol R (dummyAdversary 2 _ _) C z (zkCorruptProveAttack x₀) κ =
        PMF.pure true := by
    change (exec F.toProtocol (dummyAdversary 2 _ _) C
      (fun κ z => zkSoundnessProgram R (zkCorruptProveAttack x₀) κ z) κ z).eval = PMF.pure true
    have hZ :
        (corruptRouter C (F.toProtocol κ C)).runFrom (zkCorruptProveAttack x₀ κ z)
          ({ corrupt0 := decide ((0 : Fin 2) ∈ C) } : F.State) =
          pure (false, ({ corrupt0 := true, stmt := some x₀, delivered := true } : F.State)) := by
      dsimp only [zkCorruptProveAttack, queryAdv]
      simp only [h0, decide_true]
      erw [Machine.runFrom_bind, Machine.runFrom_query,
        F.corruptRouter_handle_inr_run_pure κ C (onIn := fzkInputStep R)
          (onBack := fzkUncheckedBackdoor) (fun _ _ _ => rfl) (fun _ _ => rfl), pure_bind,
        Machine.runFrom_bind, Machine.runFrom_query,
        F.corruptRouter_handle_inr_run_pure κ C (onIn := fzkInputStep R)
          (onBack := fzkUncheckedBackdoor) (fun _ _ _ => rfl) (fun _ _ => rfl), pure_bind,
        Machine.runFrom_pure]
      rfl
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    dsimp only [zkSoundnessProgram, queryParty]
    erw [ProbComp.eval_pure, PMF.pure_bind, Machine.runFrom_bind, hZ, pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query,
      F.corruptRouter_handle_inl_run_pure κ C (onIn := fzkInputStep R) (fun _ _ _ => rfl),
      pure_bind]
    simp only [fzkInputStep, h1, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp [@decide_eq_true_eq _ (Classical.propDecidable _) |>.mpr hx₀]
  rw [hgame]
  simp [Game.succProbability]

end Cslib.Crypto.Protocols.UC
