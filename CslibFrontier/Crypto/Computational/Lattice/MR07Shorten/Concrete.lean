/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Computational.Lattice.GIVP.Concrete
public import CslibFrontier.Crypto.Computational.Lattice.MR07Shorten
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map

/-!
# Concrete `Game.SuccWithin` Reductions and Refutations for MR07 Lattice Basis Shortening

This module lifts the deterministic and guarded lattice basis shortening theorems of
`CslibFrontier/Crypto/Computational/Lattice/MR07Shorten.lean` (`shortenLoop_isSolution_givp`,
`shortenGuardedIter_isSolution_givp`, `shortenGuardedStep_of_incGDD`, `shortenRoundBound`) into
query-bounded oracle programs (`ProbOracleComp.IsQueryBounded`), concrete `Game.SuccWithin`
error-transfer reductions from `IncGDD^φ_{γ, 8}` to `GIVP^φ_{8γ}`, and exact step-exhaustion /
boundary counterexamples over arbitrary `{Within}` predicates:

* Query-bounded oracle reduction programs `mr07LoopProg` and `mr07GuardedProg` over `IncGDDQuery`,
  with explicit query-count bounds (`isQueryBounded_mr07LoopProg`,
  `isQueryBounded_mr07GuardedProg`, `withinQueries_mr07LoopProg`,
  `withinQueries_mr07GuardedProg`) and stateful `ProbOracleComp.runWith` law bridges.
* Single-step guarded `IncGDD`-to-contraction `Game.SuccWithin` transfer
  (`mr07GuardedStep_fail_succWithin`).
* Iterative `k`-round `Game.SuccWithin` failure-transfer theorems
  (`mr07Loop_fail_succWithin`, `mr07Guarded_fail_succWithin`), deterministic oracle soundness
  (`mr07Loop_det_succWithin`), and hardness contradiction against `GIVP^φ_{8γ}`
  (`not_incGDDFail_of_givpHardness`).
* Unconditional `(1 / 4) ^ k * ‖S₀‖ ≤ ‖shortenLoop ... k S₀‖` lower bound
  (`norm_shortenLoopFrom_ge_pow`), exact `= 1` step-exhaustion refutations
  (`not_mr07LoopFailGame_succWithin_of_stepExhaustion`), zero-budget refutations for both loops,
  rejected-candidate boundary refutation for `shortenGuardedStep`, and zero-budget solved
  bounds (`mr07LoopFailGame_succWithin_zero_budget_of_isSolution`).
-/

@[expose] public section

namespace Cslib.Crypto.MR07Shorten

open Cslib Cslib.Crypto Cslib.Crypto.Game Module
open scoped ENNReal NNReal RealInnerProductSpace

section QueryPrograms

/-- External oracle query interface to an `IncGDD_8` solver on `(L, S, t, r)`. -/
inductive IncGDDQuery (E : Type) [AddCommGroup E] where
  /-- Solve incremental guaranteed distance decoding `IncGDD_8` on `(L, S, t, r)`. -/
  | solve (L : Submodule ℤ E) (S : Fin (finrank ℤ L) → E) (t : E) (r : ℝ) : IncGDDQuery E

/-- Query-bounded `ProbOracleComp` realization of `shortenLoopFrom` querying `IncGDDQuery` at most
`fuel` times. -/
noncomputable def mr07LoopProg {E : Type} [NormedAddCommGroup E]
    (L : Submodule ℤ E)
    (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E) :
    ℕ → (Fin (finrank ℤ L) → E) →
    ProbOracleComp (fun _ : IncGDDQuery E => Option E) (Fin (finrank ℤ L) → E)
  | 0, S => pure S
  | fuel + 1, S => do
    match ← ProbOracleComp.query (IncGDDQuery.solve L S (stepTarget S).2 (‖S‖ / 8)) with
    | some u =>
      @ite _ (u ∈ L ∧ ‖u - (stepTarget S).2‖ ≤ (1 / 4 : ℝ) * ‖S‖) (Classical.propDecidable _)
        (mr07LoopProg L stepTarget fuel (Function.update S (stepTarget S).1 u))
        (pure S)
    | none => pure S

/-- Query-bounded `ProbOracleComp` realization of `shortenGuardedStep` iteration querying
`IncGDDQuery` at most `fuel` times. -/
noncomputable def mr07GuardedProg {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E)
    (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E) :
    ℕ → (Fin (finrank ℤ L) → E) →
    ProbOracleComp (fun _ : IncGDDQuery E => Option E) (Fin (finrank ℤ L) → E)
  | 0, S => pure S
  | fuel + 1, S => do
    match ← ProbOracleComp.query (IncGDDQuery.solve L S (stepTarget S).2 (‖S‖ / 8)) with
    | some u =>
      mr07GuardedProg L stepTarget fuel (shortenGuardedStep L S (stepTarget S).1 u)
    | none => mr07GuardedProg L stepTarget fuel S

/-- `mr07LoopProg` makes at most `fuel` external `IncGDDQuery` queries on every execution path. -/
theorem isQueryBounded_mr07LoopProg {E : Type} [NormedAddCommGroup E]
    (L : Submodule ℤ E) (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    (fuel : ℕ) (S : Fin (finrank ℤ L) → E) :
    (mr07LoopProg L stepTarget fuel S).IsQueryBounded fuel := by
  induction fuel generalizing S with
  | zero => exact .pure S 0
  | succ fuel ih =>
    dsimp only [mr07LoopProg]
    have hq : (ProbOracleComp.query (spec := fun _ : IncGDDQuery E => Option E)
        (IncGDDQuery.solve L S (stepTarget S).2 (‖S‖ / 8))).IsQueryBounded 1 :=
      ProbOracleComp.IsQueryBounded.query _
    have hcont : ∀ res : Option E, (match res with
        | some u => @ite _ (u ∈ L ∧ ‖u - (stepTarget S).2‖ ≤ (1 / 4 : ℝ) * ‖S‖)
            (Classical.propDecidable _)
            (mr07LoopProg L stepTarget fuel (Function.update S (stepTarget S).1 u))
            (pure S)
        | none => pure S).IsQueryBounded fuel := by
      intro res
      cases res with
      | none => exact .pure S fuel
      | some u =>
        dsimp only
        split_ifs
        · exact ih (Function.update S (stepTarget S).1 u)
        · exact .pure S fuel
    simpa [Nat.add_comm] using hq.bind hcont

/-- `mr07GuardedProg` makes at most `fuel` external `IncGDDQuery` queries on every path. -/
theorem isQueryBounded_mr07GuardedProg {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    (fuel : ℕ) (S : Fin (finrank ℤ L) → E) :
    (mr07GuardedProg L stepTarget fuel S).IsQueryBounded fuel := by
  induction fuel generalizing S with
  | zero => exact .pure S 0
  | succ fuel ih =>
    dsimp only [mr07GuardedProg]
    have hq : (ProbOracleComp.query (spec := fun _ : IncGDDQuery E => Option E)
        (IncGDDQuery.solve L S (stepTarget S).2 (‖S‖ / 8))).IsQueryBounded 1 :=
      ProbOracleComp.IsQueryBounded.query _
    have hcont : ∀ res : Option E, (match res with
        | some u => mr07GuardedProg L stepTarget fuel
            (shortenGuardedStep L S (stepTarget S).1 u)
        | none => mr07GuardedProg L stepTarget fuel S).IsQueryBounded fuel := by
      intro res
      cases res with
      | none => exact ih S
      | some u => exact ih _
    simpa [Nat.add_comm] using hq.bind hcont

/-- `Game.WithinQueries` witness for `mr07LoopProg` under any budget `k ≥ fuel`. -/
theorem withinQueries_mr07LoopProg {E : Type} [NormedAddCommGroup E]
    (L : Submodule ℤ E) (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    {fuel k : ℕ} (hk : fuel ≤ k) (S : Fin (finrank ℤ L) → E) (κ : ℕ) :
    Game.WithinQueries κ k
      (fun _ _ => mr07LoopProg L stepTarget fuel S) :=
  (isQueryBounded_mr07LoopProg L stepTarget fuel S).mono hk

/-- `Game.WithinQueries` witness for `mr07GuardedProg` under any budget `k ≥ fuel`. -/
theorem withinQueries_mr07GuardedProg {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    {fuel k : ℕ} (hk : fuel ≤ k) (S : Fin (finrank ℤ L) → E) (κ : ℕ) :
    Game.WithinQueries κ k
      (fun _ _ => mr07GuardedProg L stepTarget fuel S) :=
  (isQueryBounded_mr07GuardedProg L stepTarget fuel S).mono hk

end QueryPrograms

section StochasticExecution

/-- Round-indexed randomized `IncGDD_8` oracle interface returning `PMF (Option E)`. -/
abbrev IncGDDOptOracle (E : Type) [AddCommGroup E] : Type _ :=
  ℕ → (L : Submodule ℤ E) → (Fin (finrank ℤ L) → E) → E → ℝ → PMF (Option E)

/-- Stateful handler wrapping a round-indexed `IncGDDOptOracle` with round counter `ℕ`. -/
noncomputable def roundIncGDDHandler {E : Type} [AddCommGroup E] (oracle : IncGDDOptOracle E) :
    IncGDDQuery E → ℕ → PMF (Option E × ℕ)
  | .solve L S t r, round => (oracle round L S t r).map (·, round + 1)

/-- Direct `PMF` semantics of `mr07LoopProg` starting from round index `r` with `fuel` rounds. -/
noncomputable def runShortenLoopFrom {E : Type} [NormedAddCommGroup E]
    (L : Submodule ℤ E)
    (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    (oracle : IncGDDOptOracle E) :
    ℕ → ℕ → (Fin (finrank ℤ L) → E) → PMF (Fin (finrank ℤ L) → E)
  | _, 0, S => PMF.pure S
  | r, fuel + 1, S =>
    (oracle r L S (stepTarget S).2 (‖S‖ / 8)).bind fun res =>
      match res with
      | some u =>
        @ite _ (u ∈ L ∧ ‖u - (stepTarget S).2‖ ≤ (1 / 4 : ℝ) * ‖S‖) (Classical.propDecidable _)
          (runShortenLoopFrom L stepTarget oracle (r + 1) fuel
            (Function.update S (stepTarget S).1 u))
          (PMF.pure S)
      | none => PMF.pure S

/-- Direct `PMF` semantics of `mr07GuardedProg` starting from round index `r` with `fuel` rounds. -/
noncomputable def runShortenGuardedFrom {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E)
    (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    (oracle : IncGDDOptOracle E) :
    ℕ → ℕ → (Fin (finrank ℤ L) → E) → PMF (Fin (finrank ℤ L) → E)
  | _, 0, S => PMF.pure S
  | r, fuel + 1, S =>
    (oracle r L S (stepTarget S).2 (‖S‖ / 8)).bind fun res =>
      match res with
      | some u =>
        runShortenGuardedFrom L stepTarget oracle (r + 1) fuel
          (shortenGuardedStep L S (stepTarget S).1 u)
      | none =>
        runShortenGuardedFrom L stepTarget oracle (r + 1) fuel S

/-- Running `mr07LoopProg` via `ProbOracleComp.runWith (roundIncGDDHandler oracle)` has output
marginal equal to `runShortenLoopFrom`. -/
theorem runWith_mr07LoopProg_fst {E : Type} [NormedAddCommGroup E]
    (L : Submodule ℤ E) (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    (oracle : IncGDDOptOracle E) (r fuel : ℕ) (S : Fin (finrank ℤ L) → E) :
    (ProbOracleComp.runWith (roundIncGDDHandler oracle)
        (mr07LoopProg L stepTarget fuel S) r).map Prod.fst =
      runShortenLoopFrom L stepTarget oracle r fuel S := by
  induction fuel generalizing r S with
  | zero =>
    simp [mr07LoopProg, runShortenLoopFrom]
  | succ fuel ih =>
    dsimp only [mr07LoopProg, runShortenLoopFrom]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, roundIncGDDHandler,
      PMF.map_bind, PMF.bind_map]
    congr 1
    funext res
    cases res with
    | none =>
      dsimp only [Function.comp_def]
      simp [ProbOracleComp.runWith_pure]
    | some u =>
      dsimp only [Function.comp_def]
      by_cases hc : u ∈ L ∧ ‖u - (stepTarget S).2‖ ≤ (1 / 4 : ℝ) * ‖S‖
      · simp only [hc]
        exact ih (r + 1) (Function.update S (stepTarget S).1 u)
      · simp only [ite_eq_right hc, ProbOracleComp.runWith_pure, PMF.pure_map]

/-- Running `mr07GuardedProg` via `ProbOracleComp.runWith (roundIncGDDHandler oracle)` has output
marginal equal to `runShortenGuardedFrom`. -/
theorem runWith_mr07GuardedProg_fst {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    (oracle : IncGDDOptOracle E) (r fuel : ℕ) (S : Fin (finrank ℤ L) → E) :
    (ProbOracleComp.runWith (roundIncGDDHandler oracle)
        (mr07GuardedProg L stepTarget fuel S) r).map Prod.fst =
      runShortenGuardedFrom L stepTarget oracle r fuel S := by
  induction fuel generalizing r S with
  | zero =>
    simp [mr07GuardedProg, runShortenGuardedFrom]
  | succ fuel ih =>
    dsimp only [mr07GuardedProg, runShortenGuardedFrom]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, roundIncGDDHandler,
      PMF.map_bind, PMF.bind_map]
    congr 1
    funext res
    cases res with
    | none => exact ih (r + 1) S
    | some u => exact ih (r + 1) (shortenGuardedStep L S (stepTarget S).1 u)

/-- Every supported run of `mr07LoopProg` from round `r` uses at most `fuel` additional rounds. -/
theorem round_le_of_mem_support_runWith_mr07LoopProg {E : Type} [NormedAddCommGroup E]
    (L : Submodule ℤ E) (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    (oracle : IncGDDOptOracle E) (r fuel : ℕ) (S S' : Fin (finrank ℤ L) → E) (r' : ℕ)
    (hmem : (S', r') ∈ (ProbOracleComp.runWith (roundIncGDDHandler oracle)
      (mr07LoopProg L stepTarget fuel S) r).support) :
    r' ≤ r + fuel := by
  induction fuel generalizing r r' S S' with
  | zero =>
    simp only [mr07LoopProg, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hmem
    omega
  | succ fuel ih =>
    dsimp only [mr07LoopProg] at hmem
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, roundIncGDDHandler,
      PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨res, s₁⟩, hs₁, hs₂⟩
    rw [PMF.mem_support_map_iff] at hs₁
    rcases hs₁ with ⟨u₀, _, hu₀⟩
    have hs₁_eq : s₁ = r + 1 := (Prod.ext_iff.mp hu₀).2.symm
    subst hs₁_eq
    cases res with
    | none =>
      simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hs₂
      omega
    | some u =>
      dsimp only at hs₂
      split_ifs at hs₂
      · exact (ih (r + 1) _ _ _ hs₂).trans (by omega)
      · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hs₂
        omega

/-- Against a deterministic round-indexed oracle, `runShortenLoopFrom` equals `PMF.pure` of
`MR07Shorten.shortenLoopFrom`. -/
theorem runShortenLoopFrom_deterministic {E : Type} [NormedAddCommGroup E]
    (L : Submodule ℤ E) (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    (oracles : ℕ → (L' : Submodule ℤ E) → (Fin (finrank ℤ L') → E) → E → ℝ → Option E)
    (r fuel : ℕ) (S : Fin (finrank ℤ L) → E) :
    runShortenLoopFrom L stepTarget
        (fun round L' S' t req => PMF.pure (oracles round L' S' t req)) r fuel S =
      PMF.pure (shortenLoopFrom L stepTarget (fun round S' t req => oracles round L S' t req)
        r fuel S) := by
  induction fuel generalizing r S with
  | zero => rfl
  | succ fuel ih =>
    dsimp only [runShortenLoopFrom, shortenLoopFrom]
    rw [PMF.pure_bind]
    cases oracles r L S (stepTarget S).2 (‖S‖ / 8) with
    | none => rfl
    | some u =>
      dsimp only
      split_ifs
      · exact ih (r + 1) (Function.update S (stepTarget S).1 u)
      · rfl

end StochasticExecution

section ReductionGames

/-- Input instance for concrete `MR07Shorten` games: full-rank lattice `L` with integral inner
products, valid orthogonal target oracle `stepTarget`, initial independent basis `S₀`, and entrywise
squared-norm bound `B`. -/
structure MR07Instance (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Ambient lattice. -/
  L : Submodule ℤ E
  /-- Valid orthogonal shortening target oracle for `L`. -/
  stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E
  /-- Validity invariant for `stepTarget`. -/
  validTarget : ValidTargetOracle L stepTarget
  /-- Integral inner product hypothesis on `L` (Hadamard potential lower bound). -/
  gram_int : ∀ x ∈ L, ∀ y ∈ L, ∃ z : ℤ, ⟪x, y⟫ = z
  /-- Squared-norm bound `B` on the initial vectors `S₀`. -/
  B : ℕ
  /-- Initial full-rank family in `L`. -/
  S₀ : Fin (finrank ℤ L) → E
  /-- Linear independence of `S₀`. -/
  S₀_li : LinearIndependent ℝ S₀
  /-- Lattice membership of `S₀`. -/
  S₀_mem : ∀ j, S₀ j ∈ L
  /-- Componentwise squared-norm bound `‖S₀ j‖ ^ 2 ≤ B`. -/
  S₀_bound : ∀ j, ‖S₀ j‖ ^ 2 ≤ (B : ℝ)

/-- Explicit MR07 Lemma 5.10 iteration budget
`shortenRoundBound (finrank ℤ inst.L) inst.B`. -/
noncomputable def mr07RoundBudget {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (inst : MR07Instance E) : ℕ :=
  shortenRoundBound (finrank ℤ inst.L) inst.B

/-- Concrete `MR07` loop failure game: runs `mr07LoopProg` with fuel `fuel κ inst` against
`oracle` and outputs `true` when the output fails `GIVP^φ_{8γ}` or increases norm. -/
noncomputable def mr07LoopFailGame {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (sampleInst : ℕ → PMF (MR07Instance E)) (fuel : ℕ → MR07Instance E → ℕ)
    (oracle : IncGDDOptOracle E) (κ : ℕ) : Game :=
  (sampleInst κ).bind fun inst =>
    ((ProbOracleComp.runWith (roundIncGDDHandler oracle)
        (mr07LoopProg inst.L inst.stepTarget (fuel κ inst) inst.S₀) 0).map Prod.fst).map
      fun S_out => @decide (¬ (GIVP.IsSolution φ (8 * γ) inst.L S_out ∧ ‖S_out‖ ≤ ‖inst.S₀‖))
        (Classical.propDecidable _)

/-- Concrete `MR07` loop success game. -/
noncomputable def mr07LoopSuccessGame {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (sampleInst : ℕ → PMF (MR07Instance E)) (fuel : ℕ → MR07Instance E → ℕ)
    (oracle : IncGDDOptOracle E) (κ : ℕ) : Game :=
  (sampleInst κ).bind fun inst =>
    ((ProbOracleComp.runWith (roundIncGDDHandler oracle)
        (mr07LoopProg inst.L inst.stepTarget (fuel κ inst) inst.S₀) 0).map Prod.fst).map
      fun S_out => @decide (GIVP.IsSolution φ (8 * γ) inst.L S_out ∧ ‖S_out‖ ≤ ‖inst.S₀‖)
        (Classical.propDecidable _)

/-- Concrete guarded `MR07` failure game running `mr07GuardedProg` for `fuel κ inst` rounds. -/
noncomputable def mr07GuardedFailGame {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (sampleInst : ℕ → PMF (MR07Instance E)) (fuel : ℕ → MR07Instance E → ℕ)
    (oracle : IncGDDOptOracle E) (κ : ℕ) : Game :=
  (sampleInst κ).bind fun inst =>
    ((ProbOracleComp.runWith (roundIncGDDHandler oracle)
        (mr07GuardedProg inst.L inst.stepTarget (fuel κ inst) inst.S₀) 0).map Prod.fst).map
      fun S_out => @decide (¬ (GIVP.IsSolution φ (8 * γ) inst.L S_out ∧ ‖S_out‖ ≤ ‖inst.S₀‖))
        (Classical.propDecidable _)

/-- Single-round `IncGDD_8` failure game for round-indexed option oracles: outputs `true` when the
sampled `(round, L, S, t, r)` instance is valid (`IncGDD.IsValidInstance`) and the oracle returns
`none` or fails `IncGDD.IsSolution 8`. -/
noncomputable def incGDDOptFailGame {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (sampleReq : ℕ → PMF (ℕ × IncGDDInstance E))
    (oracle : IncGDDOptOracle E) (κ : ℕ) : Game :=
  (sampleReq κ).bind fun req => (oracle req.1 req.2.L req.2.S req.2.t req.2.r).map fun res =>
    @decide (IncGDD.IsValidInstance φ γ req.2.L req.2.S req.2.r ∧
      ¬ ∃ u, res = some u ∧ IncGDD.IsSolution 8 req.2.L req.2.S req.2.t req.2.r u)
      (Classical.propDecidable _)

/-- Single-step guarded contraction failure game: given a valid `MR07Instance` state `S` and
`IncGDD.IsValidInstance` radius `‖S‖ / 8`, checks whether one `shortenGuardedStep` fails to
update `S` or fails `(13 / 16) ^ 2` potential contraction. -/
noncomputable def mr07GuardedStepFailGame {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (sampleStep : ℕ → PMF (Σ (L : Submodule ℤ E), (Fin (finrank ℤ L) → E) ×
      ((Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E) × ℕ))
    (oracle : IncGDDOptOracle E) (κ : ℕ) : Game :=
  (sampleStep κ).bind fun ⟨L, S, stepTarget, round⟩ =>
    let (i, t) := stepTarget S
    (oracle round L S t (‖S‖ / 8)).map fun res =>
      @decide (¬ match res with
        | some u => shortenGuardedStep L S i u = Function.update S i u ∧
            sqNormProd (shortenGuardedStep L S i u) ≤ (13 / 16 : ℝ) ^ 2 * sqNormProd S
        | none => False) (Classical.propDecidable _)

end ReductionGames

section UnionBoundHelpers

private theorem succProbability_bind_le_add_tail {α : Type*} (μ : PMF α)
    (good : α → Prop) (f : α → PMF Bool) (badErr tailErr : ℝ≥0)
    (hbad : Game.succProbability (μ.map fun a =>
      @decide (¬ good a) (Classical.propDecidable _)) ≤ badErr)
    (hgood : ∀ a ∈ μ.support, good a → Game.succProbability (f a) ≤ tailErr) :
    Game.succProbability (μ.bind f) ≤ badErr + tailErr := by
  have hpoint (a : α) :
      μ a * (f a) true ≤
        @ite _ (¬ good a) (Classical.propDecidable _) (μ a) 0 + μ a * (tailErr : ℝ≥0∞) := by
    by_cases ha : a ∈ μ.support
    · by_cases hg : good a
      · have hfa : (f a) true ≤ (tailErr : ℝ≥0∞) := by
          have := ENNReal.coe_le_coe.mpr (hgood a ha hg)
          simpa [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using this
        have hmul := mul_le_mul_of_nonneg_left hfa (zero_le : 0 ≤ μ a)
        have hite : @ite _ (¬ good a) (Classical.propDecidable _) (μ a) 0 = 0 :=
          ite_eq_right (not_not.mpr hg)
        rw [hite, zero_add]
        exact hmul
      · have hle1 : μ a * (f a) true ≤ μ a := by
          simpa using mul_le_mul_of_nonneg_left (PMF.coe_le_one (f a) true) (by positivity)
        exact hle1.trans (by rw [ite_eq_left hg]; exact le_self_add)
    · have h0 : μ a = 0 := not_not.mp (mt (PMF.mem_support_iff _ _).mpr ha)
      simp [h0]
  have htsum : (μ.bind f) true ≤
      (μ.map fun a => @decide (¬ good a) (Classical.propDecidable _)) true +
        (tailErr : ℝ≥0∞) := by
    have hbind : (μ.bind f) true = ∑' a, μ a * (f a) true := PMF.bind_apply _ _ _
    have hmap : (μ.map fun a => @decide (¬ good a) (Classical.propDecidable _)) true =
        ∑' a, @ite _ (¬ good a) (Classical.propDecidable _) (μ a) 0 := by
      rw [PMF.map_apply]
      refine tsum_congr fun a => ?_
      by_cases hg : good a
      · simp [hg]
      · simp [hg]
    have htail : (∑' a, μ a * (tailErr : ℝ≥0∞)) = (tailErr : ℝ≥0∞) := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [hbind, hmap, ← htail]
    exact (tsum_le_tsum hpoint).trans (by rw [tsum_add])
  have hbad_coe : (μ.map fun a => @decide (¬ good a) (Classical.propDecidable _)) true ≤
      (badErr : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    exact ENNReal.coe_le_coe.mpr hbad
  have hfinal := htsum.trans (add_le_add hbad_coe le_rfl)
  rw [← ENNReal.coe_add] at hfinal
  have hres := ENNReal.toNNReal_mono ENNReal.coe_ne_top hfinal
  rw [ENNReal.toNNReal_coe] at hres
  exact hres

private theorem runShortenLoopFrom_preserves_givp {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : Submodule ℤ E → ℝ} {γ : ℝ}
    (L : Submodule ℤ E) (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    (hTarget : ValidTargetOracle L stepTarget) (oracle : IncGDDOptOracle E)
    (fuel r : ℕ) (S : Fin (finrank ℤ L) → E) (cap : ℝ)
    (hsol : GIVP.IsSolution φ (8 * γ) L S) (hcap : ‖S‖ ≤ cap) :
    ∀ S_out ∈ (runShortenLoopFrom L stepTarget oracle r fuel S).support,
      GIVP.IsSolution φ (8 * γ) L S_out ∧ ‖S_out‖ ≤ cap := by
  induction fuel generalizing r S with
  | zero =>
    intro S_out hmem
    have heq : S_out = S := by simpa [runShortenLoopFrom] using hmem
    subst heq
    exact ⟨hsol, hcap⟩
  | succ fuel ih =>
    intro S_out hmem
    dsimp only [runShortenLoopFrom] at hmem
    rw [PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨res, _, hres⟩
    cases res with
    | none =>
      have heq : S_out = S := by simpa using hres
      subst heq
      exact ⟨hsol, hcap⟩
    | some u =>
      dsimp only at hres
      split_ifs at hres with hv
      · obtain ⟨_, horth, hlo, hhi⟩ := hTarget S hsol.linearIndependent hsol.mem
        have hli' : LinearIndependent ℝ (Function.update S (stepTarget S).1 u) :=
          shortenStep_linearIndependent hsol.linearIndependent horth hlo hv.2
        have hmem' : ∀ j, Function.update S (stepTarget S).1 u j ∈ L :=
          (Function.forall_update_iff S fun _ v => v ∈ L).2 ⟨hv.1, fun j _ => hsol.mem j⟩
        have hnorm' : ‖Function.update S (stepTarget S).1 u‖ ≤ ‖S‖ :=
          shortenStep_pi_norm_le hhi hv.2
        have hsol' : GIVP.IsSolution φ (8 * γ) L (Function.update S (stepTarget S).1 u) := by
          refine ⟨hli', hmem', fun j => ?_⟩
          exact (norm_le_pi_norm _ j).trans (hnorm'.trans
            ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hsol.norm_le j))).2 hsol.norm_le))
        exact ih (r + 1) _ hsol' (hnorm'.trans hcap) S_out hres
      · have heq : S_out = S := by simpa using hres
        subst heq
        exact ⟨hsol, hcap⟩

private theorem runShortenGuardedFrom_preserves_givp {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : Submodule ℤ E → ℝ} {γ : ℝ}
    (L : Submodule ℤ E) (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    (oracle : IncGDDOptOracle E) (fuel r : ℕ) (S : Fin (finrank ℤ L) → E) (cap : ℝ)
    (hsol : GIVP.IsSolution φ (8 * γ) L S) (hcap : ‖S‖ ≤ cap) :
    ∀ S_out ∈ (runShortenGuardedFrom L stepTarget oracle r fuel S).support,
      GIVP.IsSolution φ (8 * γ) L S_out ∧ ‖S_out‖ ≤ cap := by
  induction fuel generalizing r S with
  | zero =>
    intro S_out hmem
    have heq : S_out = S := by simpa [runShortenGuardedFrom] using hmem
    subst heq
    exact ⟨hsol, hcap⟩
  | succ fuel ih =>
    intro S_out hmem
    dsimp only [runShortenGuardedFrom] at hmem
    rw [PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨res, _, hres⟩
    cases res with
    | none => exact ih (r + 1) S hsol hcap S_out hres
    | some u =>
      obtain ⟨hli', hmem', hnorm'⟩ :=
        shortenGuardedStep_invariants hsol.linearIndependent hsol.mem (stepTarget S).1 u
      have hsol' : GIVP.IsSolution φ (8 * γ) L
          (shortenGuardedStep L S (stepTarget S).1 u) := by
        refine ⟨hli', hmem', fun j => ?_⟩
        exact (norm_le_pi_norm _ j).trans (hnorm'.trans
          ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hsol.norm_le j))).2 hsol.norm_le))
      exact ih (r + 1) _ hsol' (hnorm'.trans hcap) S_out hres

private theorem game_succProbability_map_eq_zero_of_forall {α : Type*} (μ : PMF α)
    (p : α → Prop) (hp : ∀ a ∈ μ.support, ¬ p a) :
    Game.succProbability (μ.map fun a => @decide (p a) (Classical.propDecidable _)) = 0 := by
  have h0 : (μ.map fun a => @decide (p a) (Classical.propDecidable _)) true = 0 := by
    rw [PMF.map_apply, tsum_eq_zero_iff]
    intro a
    by_cases ha : a ∈ μ.support
    · simp [hp a ha]
    · simp [not_not.mp (mt (PMF.mem_support_iff _ _).mpr ha)]
  simp [Game.succProbability, h0]

private theorem succProbability_fail_map_eq_zero {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (L : Submodule ℤ E) (μ : PMF (Fin (finrank ℤ L) → E)) (cap : ℝ)
    (h : ∀ S_out ∈ μ.support, GIVP.IsSolution φ (8 * γ) L S_out ∧ ‖S_out‖ ≤ cap) :
    Game.succProbability (μ.map fun S_out =>
      @decide (¬ (GIVP.IsSolution φ (8 * γ) L S_out ∧ ‖S_out‖ ≤ cap))
        (Classical.propDecidable _)) = 0 :=
  game_succProbability_map_eq_zero_of_forall μ _ fun S_out hs => not_not.mpr (h S_out hs)

private theorem runShortenLoopFrom_fail_le {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : Submodule ℤ E → ℝ} {γ : ℝ}
    (L : Submodule ℤ E) (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    (hTarget : ValidTargetOracle L stepTarget)
    (hGram : ∀ x ∈ L, ∀ y ∈ L, ∃ z : ℤ, ⟪x, y⟫ = z)
    (oracle : IncGDDOptOracle E) (δ : ℕ → ℝ≥0)
    (hErr : ∀ round (S : Fin (finrank ℤ L) → E),
      IncGDD.IsValidInstance φ γ L S (‖S‖ / 8) →
      Game.succProbability ((oracle round L S (stepTarget S).2 (‖S‖ / 8)).map fun res =>
        @decide (¬ ∃ u, res = some u ∧ IncGDD.IsSolution 8 L S (stepTarget S).2 (‖S‖ / 8) u)
          (Classical.propDecidable _)) ≤ δ round)
    (fuel r : ℕ) (S : Fin (finrank ℤ L) → E) (cap : ℝ)
    (hli : LinearIndependent ℝ S) (hmem : ∀ j, S j ∈ L) (hcap : ‖S‖ ≤ cap)
    (hpot : GIVP.IsSolution φ (8 * γ) L S ∨
      ((13 / 16 : ℝ) ^ 2) ^ fuel * sqNormProd S < 1) :
    Game.succProbability ((runShortenLoopFrom L stepTarget oracle r fuel S).map fun S_out =>
      @decide (¬ (GIVP.IsSolution φ (8 * γ) L S_out ∧ ‖S_out‖ ≤ cap))
        (Classical.propDecidable _)) ≤
      ∑ k ∈ Finset.range fuel, δ (r + k) := by
  induction fuel generalizing r S with
  | zero =>
    rcases hpot with hsol | hlt
    · rw [succProbability_fail_map_eq_zero φ γ L _ cap
        (runShortenLoopFrom_preserves_givp L stepTarget hTarget oracle 0 r S cap hsol hcap)]
      exact zero_le
    · have h1 : (1 : ℝ) ≤ sqNormProd S :=
        one_le_sqNormProd hli fun i j => hGram _ (hmem i) _ (hmem j)
      simp only [pow_zero, one_mul] at hlt
      exact False.elim (not_le_of_gt hlt h1)
  | succ fuel ih =>
    by_cases hsol : GIVP.IsSolution φ (8 * γ) L S
    · rw [succProbability_fail_map_eq_zero φ γ L _ cap
        (runShortenLoopFrom_preserves_givp L stepTarget hTarget oracle
          (fuel + 1) r S cap hsol hcap)]
      exact zero_le
    · have hlt : ((13 / 16 : ℝ) ^ 2) ^ (fuel + 1) * sqNormProd S < 1 :=
        hpot.resolve_left hsol
      have hval : IncGDD.IsValidInstance φ γ L S (‖S‖ / 8) :=
        (isSolution_givp_or_isValidInstance_incGDD φ γ L S hli hmem).resolve_left hsol
      dsimp only [runShortenLoopFrom]
      rw [PMF.map_bind]
      refine (succProbability_bind_le_add_tail
        (oracle r L S (stepTarget S).2 (‖S‖ / 8))
        (fun res => ∃ u, res = some u ∧ IncGDD.IsSolution 8 L S (stepTarget S).2 (‖S‖ / 8) u)
        _ (δ r) (∑ k ∈ Finset.range fuel, δ (r + 1 + k)) (hErr r S hval) ?_).trans_eq ?_
      · rintro res _ ⟨u, rfl, hinc⟩
        obtain ⟨hi, horth, hlo, hhi⟩ := hTarget S hli hmem
        obtain ⟨hli', hmem', hnorm', hpot'⟩ :=
          shortenStep_of_incGDD hli hmem hi horth hlo hhi hinc
        have hcond : u ∈ L ∧ ‖u - (stepTarget S).2‖ ≤ (1 / 4 : ℝ) * ‖S‖ :=
          ⟨hinc.mem, by linarith [hinc.dist_le]⟩
        dsimp only
        rw [ite_eq_left hcond]
        have hpot_next : ((13 / 16 : ℝ) ^ 2) ^ fuel *
            sqNormProd (Function.update S (stepTarget S).1 u) < 1 := by
          calc ((13 / 16 : ℝ) ^ 2) ^ fuel * sqNormProd (Function.update S (stepTarget S).1 u)
              ≤ ((13 / 16 : ℝ) ^ 2) ^ fuel * ((13 / 16 : ℝ) ^ 2 * sqNormProd S) := by gcongr
            _ = ((13 / 16 : ℝ) ^ 2) ^ (fuel + 1) * sqNormProd S := by rw [pow_succ]; ring
            _ < 1 := hlt
        exact ih (r + 1) _ hli' hmem' (hnorm'.trans hcap) (Or.inr hpot_next)
      · rw [Finset.sum_range_succ']
        simp [add_comm, add_left_comm]

private theorem runShortenGuardedFrom_fail_le {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : Submodule ℤ E → ℝ} {γ : ℝ}
    (L : Submodule ℤ E) (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    (hTarget : ValidTargetOracle L stepTarget)
    (hGram : ∀ x ∈ L, ∀ y ∈ L, ∃ z : ℤ, ⟪x, y⟫ = z)
    (oracle : IncGDDOptOracle E) (δ : ℕ → ℝ≥0)
    (hErr : ∀ round (S : Fin (finrank ℤ L) → E),
      IncGDD.IsValidInstance φ γ L S (‖S‖ / 8) →
      Game.succProbability ((oracle round L S (stepTarget S).2 (‖S‖ / 8)).map fun res =>
        @decide (¬ ∃ u, res = some u ∧ IncGDD.IsSolution 8 L S (stepTarget S).2 (‖S‖ / 8) u)
          (Classical.propDecidable _)) ≤ δ round)
    (fuel r : ℕ) (S : Fin (finrank ℤ L) → E) (cap : ℝ)
    (hli : LinearIndependent ℝ S) (hmem : ∀ j, S j ∈ L) (hcap : ‖S‖ ≤ cap)
    (hpot : GIVP.IsSolution φ (8 * γ) L S ∨
      ((13 / 16 : ℝ) ^ 2) ^ fuel * sqNormProd S < 1) :
    Game.succProbability ((runShortenGuardedFrom L stepTarget oracle r fuel S).map fun S_out =>
      @decide (¬ (GIVP.IsSolution φ (8 * γ) L S_out ∧ ‖S_out‖ ≤ cap))
        (Classical.propDecidable _)) ≤
      ∑ k ∈ Finset.range fuel, δ (r + k) := by
  induction fuel generalizing r S with
  | zero =>
    rcases hpot with hsol | hlt
    · rw [succProbability_fail_map_eq_zero φ γ L _ cap
        (runShortenGuardedFrom_preserves_givp L stepTarget oracle 0 r S cap hsol hcap)]
      exact zero_le
    · have h1 : (1 : ℝ) ≤ sqNormProd S :=
        one_le_sqNormProd hli fun i j => hGram _ (hmem i) _ (hmem j)
      simp only [pow_zero, one_mul] at hlt
      exact False.elim (not_le_of_gt hlt h1)
  | succ fuel ih =>
    by_cases hsol : GIVP.IsSolution φ (8 * γ) L S
    · rw [succProbability_fail_map_eq_zero φ γ L _ cap
        (runShortenGuardedFrom_preserves_givp L stepTarget oracle
          (fuel + 1) r S cap hsol hcap)]
      exact zero_le
    · have hlt : ((13 / 16 : ℝ) ^ 2) ^ (fuel + 1) * sqNormProd S < 1 :=
        hpot.resolve_left hsol
      have hval : IncGDD.IsValidInstance φ γ L S (‖S‖ / 8) :=
        (isSolution_givp_or_isValidInstance_incGDD φ γ L S hli hmem).resolve_left hsol
      dsimp only [runShortenGuardedFrom]
      rw [PMF.map_bind]
      refine (succProbability_bind_le_add_tail
        (oracle r L S (stepTarget S).2 (‖S‖ / 8))
        (fun res => ∃ u, res = some u ∧ IncGDD.IsSolution 8 L S (stepTarget S).2 (‖S‖ / 8) u)
        _ (δ r) (∑ k ∈ Finset.range fuel, δ (r + 1 + k)) (hErr r S hval) ?_).trans_eq ?_
      · rintro res _ ⟨u, rfl, hinc⟩
        obtain ⟨hi, horth, hlo, hhi⟩ := hTarget S hli hmem
        obtain ⟨hli', hmem', hnorm'⟩ :=
          shortenGuardedStep_invariants hli hmem (stepTarget S).1 u
        obtain ⟨heq, hpot'⟩ :=
          shortenGuardedStep_of_incGDD hli hi horth hlo hhi hinc
        have hpot_next : ((13 / 16 : ℝ) ^ 2) ^ fuel *
            sqNormProd (shortenGuardedStep L S (stepTarget S).1 u) < 1 := by
          calc ((13 / 16 : ℝ) ^ 2) ^ fuel * sqNormProd (shortenGuardedStep L S (stepTarget S).1 u)
              ≤ ((13 / 16 : ℝ) ^ 2) ^ fuel * ((13 / 16 : ℝ) ^ 2 * sqNormProd S) := by gcongr
            _ = ((13 / 16 : ℝ) ^ 2) ^ (fuel + 1) * sqNormProd S := by rw [pow_succ]; ring
            _ < 1 := hlt
        exact ih (r + 1) _ hli' hmem' (hnorm'.trans hcap) (Or.inr hpot_next)
      · rw [Finset.sum_range_succ']
        simp [add_comm, add_left_comm]

end UnionBoundHelpers

section ConcreteReductions

private theorem succProbability_bind_le_const {α : Type*} (μ : PMF α) (f : α → Game) (c : ℝ≥0)
    (hf : ∀ a ∈ μ.support, Game.succProbability (f a) ≤ c) :
    Game.succProbability (μ.bind f) ≤ c := by
  have h1 : (μ.bind f) true ≤ (c : ℝ≥0∞) := by
    rw [PMF.bind_apply]
    calc ∑' a, μ a * (f a) true
        ≤ ∑' a, μ a * (c : ℝ≥0∞) := by
          refine tsum_le_tsum fun a => ?_
          by_cases ha : a ∈ μ.support
          · have hfa : (f a) true ≤ (c : ℝ≥0∞) := by
              have := ENNReal.coe_le_coe.mpr (hf a ha)
              simpa [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using this
            exact mul_le_mul_of_nonneg_left hfa (by positivity)
          · have h0 : μ a = 0 := not_not.mp (mt (PMF.mem_support_iff _ _).mpr ha)
            simp [h0]
      _ = (c : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simpa [Game.succProbability] using ENNReal.toNNReal_mono ENNReal.coe_ne_top h1

private theorem mr07Instance_init_pot {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ) (inst : MR07Instance E) {f : ℕ}
    (hf : mr07RoundBudget inst ≤ f) :
    GIVP.IsSolution φ (8 * γ) inst.L inst.S₀ ∨
      ((13 / 16 : ℝ) ^ 2) ^ f * sqNormProd inst.S₀ < 1 := by
  by_cases hn : finrank ℤ inst.L = 0
  · left
    exact ⟨inst.S₀_li, inst.S₀_mem, fun j => absurd j.isLt (by omega)⟩
  · right
    have hnpos : 0 < finrank ℤ inst.L := Nat.pos_of_ne_zero hn
    have hpow : ((13 / 16 : ℝ) ^ 2) ^ f ≤ ((13 / 16 : ℝ) ^ 2) ^ (mr07RoundBudget inst) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hf
    calc ((13 / 16 : ℝ) ^ 2) ^ f * sqNormProd inst.S₀
        ≤ ((13 / 16 : ℝ) ^ 2) ^ (mr07RoundBudget inst) * (inst.B : ℝ) ^ (finrank ℤ inst.L) :=
          mul_le_mul hpow (sqNormProd_le_pow inst.S₀_bound) (sqNormProd_nonneg _) (by positivity)
      _ < 1 := pow_shortenRoundBound_mul_lt_one hnpos

/-- Single-step concrete `Game.SuccWithin` transfer via `shortenGuardedStep_of_incGDD`: if every
valid `(round, L, S, t, ‖S‖ / 8)` query fails `IncGDD_8` with probability at most `δ κ s`, then one
`shortenGuardedStep` succeeds with `Function.update S i u` and `(13 / 16) ^ 2` contraction except
with probability `≤ δ κ s`. -/
theorem mr07GuardedStep_fail_succWithin {E SourceResource TargetResource : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : Submodule ℤ E → ℝ} {γ : ℝ}
    {sampleStep : ℕ → PMF (Σ (L : Submodule ℤ E), (Fin (finrank ℤ L) → E) ×
      ((Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E) × ℕ)}
    {SourceWithin : ℕ → SourceResource → IncGDDOptOracle E → Prop}
    {TargetWithin : ℕ → TargetResource → IncGDDOptOracle E → Prop}
    {δ : ℕ → SourceResource → ℝ≥0}
    (hInv : ∀ κ L S stepTarget round,
      (⟨L, S, stepTarget, round⟩ : Σ (L : Submodule ℤ E), (Fin (finrank ℤ L) → E) ×
        ((Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E) × ℕ) ∈ (sampleStep κ).support →
      LinearIndependent ℝ S ∧ (∀ j, S j ∈ L) ∧
        ValidTargetOracle L stepTarget ∧ IncGDD.IsValidInstance φ γ L S (‖S‖ / 8))
    (hInc : ∀ κ L S stepTarget round,
      (⟨L, S, stepTarget, round⟩ : Σ (L : Submodule ℤ E), (Fin (finrank ℤ L) → E) ×
        ((Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E) × ℕ) ∈ (sampleStep κ).support →
      Game.SuccWithin (incGDDOptFailGame φ γ
        (fun _ => PMF.pure (round, ⟨L, S, (stepTarget S).2, ‖S‖ / 8⟩)))
        SourceWithin δ)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hmap : ∀ κ s oracle, TargetWithin κ s oracle → SourceWithin κ (mapRes κ s) oracle) :
    Game.SuccWithin (mr07GuardedStepFailGame sampleStep) TargetWithin
      (fun κ s => δ κ (mapRes κ s)) := by
  intro κ s oracle hW
  dsimp only [mr07GuardedStepFailGame]
  refine succProbability_bind_le_const (sampleStep κ) _ _ fun ⟨L, S, stepTarget, round⟩ hx => ?_
  obtain ⟨hli, hmem, hTarget, hval⟩ := hInv κ L S stepTarget round hx
  have ⟨hi, horth, hlo, hhi⟩ := hTarget S hli hmem
  let req : ℕ × IncGDDInstance E := (round, ⟨L, S, (stepTarget S).2, ‖S‖ / 8⟩)
  have hsingle := hInc κ L S stepTarget round hx κ (mapRes κ s) oracle (hmap κ s oracle hW)
  have hle : Game.succProbability ((oracle round L S (stepTarget S).2 (‖S‖ / 8)).map fun res =>
      @decide (¬ match res with
        | some u => shortenGuardedStep L S (stepTarget S).1 u =
            Function.update S (stepTarget S).1 u ∧
            sqNormProd (shortenGuardedStep L S (stepTarget S).1 u) ≤
              (13 / 16 : ℝ) ^ 2 * sqNormProd S
        | none => False) (Classical.propDecidable _)) ≤
      Game.succProbability (incGDDOptFailGame φ γ (fun _ => PMF.pure req) oracle κ) := by
    have heq_inc : incGDDOptFailGame φ γ (fun _ => PMF.pure req) oracle κ =
        (oracle round L S (stepTarget S).2 (‖S‖ / 8)).map fun res =>
          @decide (IncGDD.IsValidInstance φ γ L S (‖S‖ / 8) ∧
            ¬ ∃ u, res = some u ∧
              IncGDD.IsSolution 8 L S (stepTarget S).2 (‖S‖ / 8) u)
            (Classical.propDecidable _) := by
      dsimp only [incGDDOptFailGame, req]
      rw [PMF.pure_bind]
    rw [heq_inc]
    refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_le_tsum fun res => ?_
    by_cases hgood : ∃ u, res = some u ∧
        IncGDD.IsSolution 8 L S (stepTarget S).2 (‖S‖ / 8) u
    · obtain ⟨u, rfl, hu⟩ := hgood
      have hok := shortenGuardedStep_of_incGDD hli hi horth hlo hhi hu
      have hfalse : ¬ (true = @decide (¬ (shortenGuardedStep L S (stepTarget S).1 u =
          Function.update S (stepTarget S).1 u ∧
          sqNormProd (shortenGuardedStep L S (stepTarget S).1 u) ≤
            (13 / 16 : ℝ) ^ 2 * sqNormProd S)) (Classical.propDecidable _)) := by
        intro heq
        have heq' := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp heq.symm
        exact heq' hok
      rw [ite_eq_right hfalse]
      exact zero_le
    · have htrue : true = @decide (IncGDD.IsValidInstance φ γ L S (‖S‖ / 8) ∧
          ¬ ∃ u, res = some u ∧
            IncGDD.IsSolution 8 L S (stepTarget S).2 (‖S‖ / 8) u)
          (Classical.propDecidable _) :=
        ((@decide_eq_true_eq _ (Classical.propDecidable _)).mpr ⟨hval, hgood⟩).symm
      rw [ite_eq_left htrue]
      split_ifs
      · exact le_rfl
      · exact zero_le
  exact hle.trans hsingle

private theorem incGDD_err_le_of_succWithin {E SourceResource : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Submodule ℤ E → ℝ} {γ : ℝ}
    {L : Submodule ℤ E} (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    {SourceWithin : ℕ → SourceResource → IncGDDOptOracle E → Prop}
    {δ : ℕ → SourceResource → ℝ≥0} {κ : ℕ} {r : SourceResource} {oracle : IncGDDOptOracle E}
    (hW : SourceWithin κ r oracle)
    (hInc : ∀ round (S : Fin (finrank ℤ L) → E),
      IncGDD.IsValidInstance φ γ L S (‖S‖ / 8) →
      Game.SuccWithin (incGDDOptFailGame φ γ
        (fun _ => PMF.pure (round, ⟨L, S, (stepTarget S).2, ‖S‖ / 8⟩)))
        SourceWithin δ) :
    ∀ round (S : Fin (finrank ℤ L) → E),
      IncGDD.IsValidInstance φ γ L S (‖S‖ / 8) →
      Game.succProbability ((oracle round L S (stepTarget S).2 (‖S‖ / 8)).map fun res =>
        @decide (¬ ∃ u, res = some u ∧
          IncGDD.IsSolution 8 L S (stepTarget S).2 (‖S‖ / 8) u)
          (Classical.propDecidable _)) ≤ δ κ r := by
  intro round S hval
  have hs := hInc round S hval κ r oracle hW
  dsimp only [incGDDOptFailGame] at hs
  rw [PMF.pure_bind] at hs
  refine le_trans (le_of_eq (congrArg
    (fun g => Game.succProbability ((oracle round L S (stepTarget S).2 (‖S‖ / 8)).map g))
    (funext fun res => ?_))) hs
  by_cases hgood : ∃ u, res = some u ∧
      IncGDD.IsSolution 8 L S (stepTarget S).2 (‖S‖ / 8) u
  · simp [hval, hgood]
  · simp [hval, hgood]

/-- **Iterative MR07 `IncGDD`-to-`GIVP` concrete `Game.SuccWithin` reduction (`shortenLoop`
semantics, explicit query/iteration budget `fuel`).** If
`mr07RoundBudget inst ≤ fuel κ inst ≤ Kmax κ` on supported instances and every valid `IncGDD` call
fails with probability at most `δ κ (mapRes κ s)`, then `mr07LoopFailGame` fails with probability at
most `Kmax κ * δ κ (mapRes κ s)`. -/
theorem mr07Loop_fail_succWithin {E SourceResource TargetResource : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : Submodule ℤ E → ℝ} {γ : ℝ}
    {sampleInst : ℕ → PMF (MR07Instance E)} {fuel : ℕ → MR07Instance E → ℕ}
    {Kmax : ℕ → ℕ}
    {SourceWithin : ℕ → SourceResource → IncGDDOptOracle E → Prop}
    {TargetWithin : ℕ → TargetResource → IncGDDOptOracle E → Prop}
    {δ : ℕ → SourceResource → ℝ≥0}
    (hbudget : ∀ κ inst, inst ∈ (sampleInst κ).support →
      mr07RoundBudget inst ≤ fuel κ inst ∧ fuel κ inst ≤ Kmax κ)
    (hInc : ∀ κ' inst, inst ∈ (sampleInst κ').support →
      ∀ round (S : Fin (finrank ℤ inst.L) → E),
        IncGDD.IsValidInstance φ γ inst.L S (‖S‖ / 8) →
        Game.SuccWithin (incGDDOptFailGame φ γ
          (fun _ => PMF.pure (round, ⟨inst.L, S, (inst.stepTarget S).2, ‖S‖ / 8⟩)))
          SourceWithin δ)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hmap : ∀ κ s oracle, TargetWithin κ s oracle → SourceWithin κ (mapRes κ s) oracle) :
    Game.SuccWithin (mr07LoopFailGame φ γ sampleInst fuel) TargetWithin
      (fun κ s => (Kmax κ : ℝ≥0) * δ κ (mapRes κ s)) := by
  intro κ s oracle hW
  dsimp only [mr07LoopFailGame]
  refine succProbability_bind_le_const (sampleInst κ) _ _ fun inst hinst => ?_
  obtain ⟨hf_lo, hf_hi⟩ := hbudget κ inst hinst
  rw [runWith_mr07LoopProg_fst]
  have hErr := incGDD_err_le_of_succWithin inst.stepTarget (hmap κ s oracle hW) (hInc κ inst hinst)
  have hfail := runShortenLoopFrom_fail_le inst.L inst.stepTarget inst.validTarget
    inst.gram_int oracle (fun _ => δ κ (mapRes κ s)) hErr (fuel κ inst) 0 inst.S₀
    ‖inst.S₀‖ inst.S₀_li inst.S₀_mem le_rfl (mr07Instance_init_pot φ γ inst hf_lo)
  refine hfail.trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hf_hi) zero_le

/-- **Guarded-iteration MR07 `IncGDD`-to-`GIVP` concrete `Game.SuccWithin` reduction
(`shortenGuardedIter` semantics, explicit budget `fuel`).** -/
theorem mr07Guarded_fail_succWithin {E SourceResource TargetResource : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : Submodule ℤ E → ℝ} {γ : ℝ}
    {sampleInst : ℕ → PMF (MR07Instance E)} {fuel : ℕ → MR07Instance E → ℕ}
    {Kmax : ℕ → ℕ}
    {SourceWithin : ℕ → SourceResource → IncGDDOptOracle E → Prop}
    {TargetWithin : ℕ → TargetResource → IncGDDOptOracle E → Prop}
    {δ : ℕ → SourceResource → ℝ≥0}
    (hbudget : ∀ κ inst, inst ∈ (sampleInst κ).support →
      mr07RoundBudget inst ≤ fuel κ inst ∧ fuel κ inst ≤ Kmax κ)
    (hInc : ∀ κ' inst, inst ∈ (sampleInst κ').support →
      ∀ round (S : Fin (finrank ℤ inst.L) → E),
        IncGDD.IsValidInstance φ γ inst.L S (‖S‖ / 8) →
        Game.SuccWithin (incGDDOptFailGame φ γ
          (fun _ => PMF.pure (round, ⟨inst.L, S, (inst.stepTarget S).2, ‖S‖ / 8⟩)))
          SourceWithin δ)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hmap : ∀ κ s oracle, TargetWithin κ s oracle → SourceWithin κ (mapRes κ s) oracle) :
    Game.SuccWithin (mr07GuardedFailGame φ γ sampleInst fuel) TargetWithin
      (fun κ s => (Kmax κ : ℝ≥0) * δ κ (mapRes κ s)) := by
  intro κ s oracle hW
  dsimp only [mr07GuardedFailGame]
  refine succProbability_bind_le_const (sampleInst κ) _ _ fun inst hinst => ?_
  obtain ⟨hf_lo, hf_hi⟩ := hbudget κ inst hinst
  rw [runWith_mr07GuardedProg_fst]
  have hErr := incGDD_err_le_of_succWithin inst.stepTarget (hmap κ s oracle hW) (hInc κ inst hinst)
  have hfail := runShortenGuardedFrom_fail_le inst.L inst.stepTarget inst.validTarget
    inst.gram_int oracle (fun _ => δ κ (mapRes κ s)) hErr (fuel κ inst) 0 inst.S₀
    ‖inst.S₀‖ inst.S₀_li inst.S₀_mem le_rfl (mr07Instance_init_pot φ γ inst hf_lo)
  refine hfail.trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hf_hi) zero_le

/-- Direct deterministic-oracle bridge lifting `MR07Shorten.shortenLoop_isSolution_givp` to
`0`-error `Game.SuccWithin` over arbitrary `{Within}` at budget `fuel = mr07RoundBudget`. -/
theorem mr07Loop_det_succWithin {E Resource : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : Submodule ℤ E → ℝ} {γ : ℝ}
    (sampleInst : ℕ → PMF (MR07Instance E))
    (oracles : ℕ → (L : Submodule ℤ E) → (Fin (finrank ℤ L) → E) → E → ℝ → Option E)
    (hgood : ∀ κ inst, inst ∈ (sampleInst κ).support →
      ∀ round (S : Fin (finrank ℤ inst.L) → E),
        round < mr07RoundBudget inst →
        IncGDD.IsValidInstance φ γ inst.L S (‖S‖ / 8) →
        ∃ u, oracles round inst.L S (inst.stepTarget S).2 (‖S‖ / 8) = some u ∧
          IncGDD.IsSolution 8 inst.L S (inst.stepTarget S).2 (‖S‖ / 8) u)
    (Within : ℕ → Resource → IncGDDOptOracle E → Prop) :
    Game.SuccWithin (mr07LoopFailGame φ γ sampleInst (fun _ inst => mr07RoundBudget inst))
      (fun κ r a => Within κ r a ∧ a = fun round L S t req => PMF.pure (oracles round L S t req))
      (fun _ _ => 0) := by
  intro κ r oracle ⟨_, hor⟩
  subst hor
  dsimp only [mr07LoopFailGame]
  refine succProbability_bind_le_const (sampleInst κ) _ _ fun inst hinst => ?_
  rw [runWith_mr07LoopProg_fst, runShortenLoopFrom_deterministic, PMF.pure_map]
  have hsol := shortenLoop_isSolution_givp φ γ inst.L inst.stepTarget
    (fun round S t req => oracles round inst.L S t req) inst.validTarget inst.gram_int
    inst.B inst.S₀ inst.S₀_li inst.S₀_mem inst.S₀_bound
    fun k hk hval => hgood κ inst hinst k _ hk hval
  dsimp only [shortenLoop, mr07RoundBudget] at hsol ⊢
  simp [Game.succProbability, hsol.1, hsol.2]

/-- **GIVP hardness implies lower bound on `IncGDD` failure error.** If `mr07LoopSuccessGame`
succeeds with probability at most `ε κ s` (`Game.SuccWithin`), while `oracle` fails valid `IncGDD`
calls with probability at most `δ κ (mapRes κ s)`, then `1 ≤ ε κ s + Kmax κ * δ κ (mapRes κ s)`. -/
theorem not_incGDDFail_of_givpHardness {E SourceResource TargetResource : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : Submodule ℤ E → ℝ} {γ : ℝ}
    {sampleInst : ℕ → PMF (MR07Instance E)} {fuel : ℕ → MR07Instance E → ℕ}
    {Kmax : ℕ → ℕ}
    {SourceWithin : ℕ → SourceResource → IncGDDOptOracle E → Prop}
    {TargetWithin : ℕ → TargetResource → IncGDDOptOracle E → Prop}
    {ε : ℕ → TargetResource → ℝ≥0} {δ : ℕ → SourceResource → ℝ≥0}
    (hGIVP : Game.SuccWithin (mr07LoopSuccessGame φ γ sampleInst fuel) TargetWithin ε)
    (hbudget : ∀ κ inst, inst ∈ (sampleInst κ).support →
      mr07RoundBudget inst ≤ fuel κ inst ∧ fuel κ inst ≤ Kmax κ)
    (hInc : ∀ κ' inst, inst ∈ (sampleInst κ').support →
      ∀ round (S : Fin (finrank ℤ inst.L) → E),
        IncGDD.IsValidInstance φ γ inst.L S (‖S‖ / 8) →
        Game.SuccWithin (incGDDOptFailGame φ γ
          (fun _ => PMF.pure (round, ⟨inst.L, S, (inst.stepTarget S).2, ‖S‖ / 8⟩)))
          SourceWithin δ)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hmap : ∀ κ s oracle, TargetWithin κ s oracle → SourceWithin κ (mapRes κ s) oracle)
    {κ : ℕ} {s : TargetResource} {oracle : IncGDDOptOracle E}
    (hW : TargetWithin κ s oracle) :
    1 ≤ ε κ s + (Kmax κ : ℝ≥0) * δ κ (mapRes κ s) := by
  have hsuc : Game.succProbability (mr07LoopSuccessGame φ γ sampleInst fuel oracle κ) ≤ ε κ s :=
    hGIVP κ s oracle hW
  have hfail : Game.succProbability (mr07LoopFailGame φ γ sampleInst fuel oracle κ) ≤
      (Kmax κ : ℝ≥0) * δ κ (mapRes κ s) :=
    mr07Loop_fail_succWithin hbudget hInc mapRes hmap κ s oracle hW
  have hcomp : mr07LoopFailGame φ γ sampleInst fuel oracle κ =
      (mr07LoopSuccessGame φ γ sampleInst fuel oracle κ).map Bool.not := by
    dsimp only [mr07LoopFailGame, mr07LoopSuccessGame]
    rw [PMF.map_bind]
    refine congrArg (PMF.bind (sampleInst κ)) (funext fun inst => ?_)
    conv_lhs => rw [PMF.map_comp]
    conv_rhs => rw [PMF.map_comp, PMF.map_comp]
    refine congrArg (fun f => PMF.map (f ∘ Prod.fst) _) (funext fun S_out => ?_)
    simp
  rw [hcomp, Game.succProbability_not, Game.failProbability_eq] at hfail
  have hadd := Game.succProbability_add_failProbability
    (mr07LoopSuccessGame φ γ sampleInst fuel oracle κ)
  rw [Game.failProbability_eq] at hadd
  calc (1 : ℝ≥0) = Game.succProbability (mr07LoopSuccessGame φ γ sampleInst fuel oracle κ) +
          (1 - Game.succProbability (mr07LoopSuccessGame φ γ sampleInst fuel oracle κ)) :=
        hadd.symm
    _ ≤ ε κ s + (Kmax κ : ℝ≥0) * δ κ (mapRes κ s) := add_le_add hsuc hfail

end ConcreteReductions

section BoundaryCounterexamples

private theorem quarter_pow_mul_norm_le_self {E : Type*} [NormedAddCommGroup E] (k : ℕ)
    (S : E) :
    (1 / 4 : ℝ) ^ (k + 1) * ‖S‖ ≤ ‖S‖ :=
  (mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (norm_nonneg S)).trans_eq
    (one_mul _)

private theorem quarter_norm_le_update_of_dist {E : Type*} [NormedAddCommGroup E]
    {n : ℕ} (S : Fin n → E) (i : Fin n) {t u : E}
    (hlo : (1 / 2 : ℝ) * ‖S‖ ≤ ‖t‖) (hdist : ‖u - t‖ ≤ (1 / 4 : ℝ) * ‖S‖) :
    (1 / 4 : ℝ) * ‖S‖ ≤ ‖Function.update S i u‖ := by
  have htri : ‖t‖ ≤ ‖t - u‖ + ‖u‖ := by
    simpa only [sub_add_cancel] using norm_add_le (t - u) u
  have hrev : ‖t - u‖ = ‖u - t‖ := norm_sub_rev _ _
  have hu_norm : (1 / 4 : ℝ) * ‖S‖ ≤ ‖u‖ := by linarith
  exact hu_norm.trans <| by
    simpa only [Function.update_self] using norm_le_pi_norm (Function.update S i u) i

/-- **Unconditional MR07 shortening norm lower bound.** Across any `fuel` steps of
`shortenLoopFrom` with a `ValidTargetOracle`, EVERY oracle sequence satisfies
`(1 / 4 : ℝ) ^ fuel * ‖S₀‖ ≤ ‖shortenLoopFrom ... fuel S₀‖`
(by `(1/2 - 1/4)‖S‖ ≤ ‖t‖ - ‖u - t‖`). -/
theorem norm_shortenLoopFrom_ge_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    (hTarget : ValidTargetOracle L stepTarget)
    (oracles : ℕ → (Fin (finrank ℤ L) → E) → E → ℝ → Option E) :
    ∀ (fuel r : ℕ) (S : Fin (finrank ℤ L) → E),
      LinearIndependent ℝ S → (∀ j, S j ∈ L) →
      (1 / 4 : ℝ) ^ fuel * ‖S‖ ≤ ‖shortenLoopFrom L stepTarget oracles r fuel S‖
  | 0, r, S, _, _ => by simp [shortenLoopFrom]
  | fuel + 1, r, S, hli, hmem => by
    obtain ⟨_, horth, hlo, _⟩ := hTarget S hli hmem
    cases hcall : oracles r S (stepTarget S).2 (‖S‖ / 8) with
    | none =>
      simp only [shortenLoopFrom, hcall]
      exact quarter_pow_mul_norm_le_self fuel S
    | some u =>
      simp only [shortenLoopFrom, hcall]
      split_ifs with hv
      · have hli' := shortenStep_linearIndependent hli horth hlo hv.2
        have hmem' : ∀ j, Function.update S (stepTarget S).1 u j ∈ L :=
          (Function.forall_update_iff S fun _ v => v ∈ L).2 ⟨hv.1, fun j _ => hmem j⟩
        have hupd := quarter_norm_le_update_of_dist S (stepTarget S).1 hlo hv.2
        have ih := norm_shortenLoopFrom_ge_pow L stepTarget hTarget oracles fuel (r + 1)
          (Function.update S (stepTarget S).1 u) hli' hmem'
        calc (1 / 4 : ℝ) ^ (fuel + 1) * ‖S‖
            = (1 / 4 : ℝ) ^ fuel * ((1 / 4 : ℝ) * ‖S‖) := by rw [pow_succ]; ring
          _ ≤ (1 / 4 : ℝ) ^ fuel * ‖Function.update S (stepTarget S).1 u‖ :=
              mul_le_mul_of_nonneg_left hupd (by positivity)
          _ ≤ _ := ih
      · exact quarter_pow_mul_norm_le_self fuel S

private theorem norm_runShortenLoopFrom_ge_pow {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    (hTarget : ValidTargetOracle L stepTarget) (oracle : IncGDDOptOracle E) :
    ∀ (fuel r : ℕ) (S : Fin (finrank ℤ L) → E),
      LinearIndependent ℝ S → (∀ j, S j ∈ L) →
      ∀ S_out ∈ (runShortenLoopFrom L stepTarget oracle r fuel S).support,
        (1 / 4 : ℝ) ^ fuel * ‖S‖ ≤ ‖S_out‖
  | 0, r, S, _, _, S_out, hs => by
    have heq : S_out = S := by simpa [runShortenLoopFrom] using hs
    rw [heq]
    simp
  | fuel + 1, r, S, hli, hmem, S_out, hs => by
    dsimp only [runShortenLoopFrom] at hs
    rw [PMF.mem_support_bind_iff] at hs
    rcases hs with ⟨res, _, hres⟩
    obtain ⟨_, horth, hlo, _⟩ := hTarget S hli hmem
    cases res with
    | none =>
      have heq : S_out = S := by simpa using hres
      exact heq ▸ quarter_pow_mul_norm_le_self fuel S
    | some u =>
      dsimp only at hres
      split_ifs at hres with hv
      · have hli' := shortenStep_linearIndependent hli horth hlo hv.2
        have hmem' : ∀ j, Function.update S (stepTarget S).1 u j ∈ L :=
          (Function.forall_update_iff S fun _ v => v ∈ L).2 ⟨hv.1, fun j _ => hmem j⟩
        have hupd := quarter_norm_le_update_of_dist S (stepTarget S).1 hlo hv.2
        have ih := norm_runShortenLoopFrom_ge_pow L stepTarget hTarget oracle fuel (r + 1)
          (Function.update S (stepTarget S).1 u) hli' hmem' S_out hres
        calc (1 / 4 : ℝ) ^ (fuel + 1) * ‖S‖
            = (1 / 4 : ℝ) ^ fuel * ((1 / 4 : ℝ) * ‖S‖) := by rw [pow_succ]; ring
          _ ≤ (1 / 4 : ℝ) ^ fuel * ‖Function.update S (stepTarget S).1 u‖ :=
              mul_le_mul_of_nonneg_left hupd (by positivity)
          _ ≤ ‖S_out‖ := ih
      · have heq : S_out = S := by simpa using hres
        exact heq ▸ quarter_pow_mul_norm_le_self fuel S

/-- **Step-exhaustion concrete failure (`= 1`) against EVERY oracle.** Whenever an MR07 instance
with positive rank satisfies `8 * γ * φ L < (1 / 4) ^ k * ‖S₀‖`, running `mr07LoopProg` for `k`
rounds fails to solve `GIVP^φ_{8γ}` with probability `= 1` for EVERY `IncGDDOptOracle`. -/
theorem succProbability_mr07LoopFailGame_eq_one_of_stepExhaustion {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (sampleInst : ℕ → PMF (MR07Instance E)) (fuel : ℕ → MR07Instance E → ℕ)
    (oracle : IncGDDOptOracle E) (κ : ℕ)
    (hexhaust : ∀ inst ∈ (sampleInst κ).support,
      0 < finrank ℤ inst.L ∧ 8 * γ * φ inst.L < (1 / 4 : ℝ) ^ (fuel κ inst) * ‖inst.S₀‖) :
    Game.succProbability (mr07LoopFailGame φ γ sampleInst fuel oracle κ) = 1 := by
  have heq : mr07LoopFailGame φ γ sampleInst fuel oracle κ =
      (sampleInst κ).bind fun inst =>
        (runShortenLoopFrom inst.L inst.stepTarget oracle 0 (fuel κ inst) inst.S₀).map
          fun S_out => @decide (¬ (GIVP.IsSolution φ (8 * γ) inst.L S_out ∧ ‖S_out‖ ≤ ‖inst.S₀‖))
            (Classical.propDecidable _) := by
    dsimp only [mr07LoopFailGame]
    congr 1
    funext inst
    rw [runWith_mr07LoopProg_fst]
  rw [heq]
  refine succProbability_bind_eq_one_of_forall (sampleInst κ)
    (fun inst => runShortenLoopFrom inst.L inst.stepTarget oracle 0 (fuel κ inst) inst.S₀) _ ?_
  intro inst hinst S_out hS ⟨hsol, _⟩
  obtain ⟨hnpos, hlt⟩ := hexhaust inst hinst
  have hge := norm_runShortenLoopFrom_ge_pow inst.L inst.stepTarget inst.validTarget oracle
    (fuel κ inst) 0 inst.S₀ inst.S₀_li inst.S₀_mem S_out hS
  have hle_sol : ‖S_out‖ ≤ 8 * γ * φ inst.L :=
    (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hsol.norm_le ⟨0, hnpos⟩))).2 hsol.norm_le
  linarith

/-- Step-exhaustion refutation over arbitrary `{Within}`: `mr07LoopFailGame` cannot satisfy
`Game.SuccWithin` with error `< 1` under insufficient step budget `k`. -/
theorem not_mr07LoopFailGame_succWithin_of_stepExhaustion {E Resource : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (sampleInst : ℕ → PMF (MR07Instance E)) (fuel : ℕ → MR07Instance E → ℕ)
    (Within : ℕ → Resource → IncGDDOptOracle E → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ : ℕ} {s : Resource} {oracle : IncGDDOptOracle E}
    (hexhaust : ∀ inst ∈ (sampleInst κ).support,
      0 < finrank ℤ inst.L ∧ 8 * γ * φ inst.L < (1 / 4 : ℝ) ^ (fuel κ inst) * ‖inst.S₀‖)
    (hA : Within κ s oracle) (hε : ε κ s < 1) :
    ¬ Game.SuccWithin (mr07LoopFailGame φ γ sampleInst fuel) Within ε := by
  intro hsec
  have h1 : (1 : ℝ≥0) ≤ ε κ s := by
    calc (1 : ℝ≥0) = Game.succProbability (mr07LoopFailGame φ γ sampleInst fuel oracle κ) :=
          (succProbability_mr07LoopFailGame_eq_one_of_stepExhaustion
            φ γ sampleInst fuel oracle κ hexhaust).symm
      _ ≤ ε κ s := hsec κ s oracle hA
  exact not_le_of_gt hε h1

/-- Zero-budget failure boundary for `mr07GuardedFailGame`: with `fuel = 0` on any instance whose
initial `S₀` does not already solve `GIVP^φ_{8γ}`, failure probability is `1`. -/
theorem succProbability_mr07GuardedFailGame_zero_budget_eq_one {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (sampleInst : ℕ → PMF (MR07Instance E)) (oracle : IncGDDOptOracle E) (κ : ℕ)
    (hnot : ∀ inst ∈ (sampleInst κ).support, ¬ GIVP.IsSolution φ (8 * γ) inst.L inst.S₀) :
    Game.succProbability (mr07GuardedFailGame φ γ sampleInst (fun _ _ => 0) oracle κ) = 1 := by
  have heq : mr07GuardedFailGame φ γ sampleInst (fun _ _ => 0) oracle κ =
      (sampleInst κ).bind fun inst => (PMF.pure inst.S₀).map fun S_out =>
        @decide (¬ (GIVP.IsSolution φ (8 * γ) inst.L S_out ∧ ‖S_out‖ ≤ ‖inst.S₀‖))
          (Classical.propDecidable _) := by
    dsimp only [mr07GuardedFailGame]
    congr 1
    funext inst
    rw [runWith_mr07GuardedProg_fst]
    rfl
  rw [heq]
  refine succProbability_bind_eq_one_of_forall (sampleInst κ) (fun inst => PMF.pure inst.S₀) _ ?_
  intro inst hinst S_out hS ⟨hsol, _⟩
  have hSeq : S_out = inst.S₀ := by simpa using hS
  rw [hSeq] at hsol
  exact hnot inst hinst hsol

/-- Rejected-candidate boundary for `shortenGuardedStep`: an oracle always returning `0` triggers
the linear-independence guard (`¬ LinearIndependent ℝ (Function.update S i 0)` when `0 < rank`),
so `mr07GuardedProg` returns `S₀` unchanged for EVERY budget `fuel`, failing with probability `1`
whenever `S₀` does not already solve `GIVP^φ_{8γ}`. -/
noncomputable def zeroCandidateOracle (E : Type) [AddCommGroup E] : IncGDDOptOracle E :=
  fun _ _ _ _ _ => PMF.pure (some 0)

/-- Updating any coordinate with `0` destroys linear independence, so `shortenGuardedStep L S i 0 =
S`. -/
theorem shortenGuardedStep_zero_eq_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (S : Fin (finrank ℤ L) → E) (i : Fin (finrank ℤ L)) :
    shortenGuardedStep L S i 0 = S := by
  dsimp only [shortenGuardedStep]
  split_ifs with h
  · exfalso
    have hz : (Function.update S i 0) i = 0 := by simp
    exact h.2.2.ne_zero i hz
  · rfl

/-- Over arbitrary `{Within}`, `zeroCandidateOracle` makes zero progress in `mr07GuardedFailGame`
for ANY step budget `fuel`, failing with probability `1` whenever `¬ GIVP.IsSolution φ (8 * γ) L
S₀`. -/
theorem not_mr07GuardedFailGame_succWithin_zeroCandidate {E Resource : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (sampleInst : ℕ → PMF (MR07Instance E)) (fuel : ℕ → MR07Instance E → ℕ)
    (Within : ℕ → Resource → IncGDDOptOracle E → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ : ℕ} {s : Resource}
    (hnot : ∀ inst ∈ (sampleInst κ).support, ¬ GIVP.IsSolution φ (8 * γ) inst.L inst.S₀)
    (hA : Within κ s (zeroCandidateOracle E)) (hε : ε κ s < 1) :
    ¬ Game.SuccWithin (mr07GuardedFailGame φ γ sampleInst fuel) Within ε := by
  have hconst : ∀ (L : Submodule ℤ E) stepTarget f r (S : Fin (finrank ℤ L) → E),
      runShortenGuardedFrom L stepTarget (zeroCandidateOracle E) r f S = PMF.pure S := by
    intro L stepTarget f r S
    induction f generalizing r S with
    | zero => rfl
    | succ f ih =>
      dsimp only [runShortenGuardedFrom, zeroCandidateOracle]
      rw [PMF.pure_bind]
      dsimp only
      rw [shortenGuardedStep_zero_eq_self L S (stepTarget S).1]
      exact ih (r + 1) S
  have hprob : Game.succProbability
      (mr07GuardedFailGame φ γ sampleInst fuel (zeroCandidateOracle E) κ) = 1 := by
    have heq : mr07GuardedFailGame φ γ sampleInst fuel (zeroCandidateOracle E) κ =
        (sampleInst κ).bind fun inst => (PMF.pure inst.S₀).map fun S_out =>
          @decide (¬ (GIVP.IsSolution φ (8 * γ) inst.L S_out ∧ ‖S_out‖ ≤ ‖inst.S₀‖))
            (Classical.propDecidable _) := by
      dsimp only [mr07GuardedFailGame]
      congr 1
      funext inst
      rw [runWith_mr07GuardedProg_fst, hconst]
    rw [heq]
    refine succProbability_bind_eq_one_of_forall (sampleInst κ) (fun inst => PMF.pure inst.S₀) _ ?_
    intro inst hinst S_out hS ⟨hsol, _⟩
    have hSeq : S_out = inst.S₀ := by simpa using hS
    rw [hSeq] at hsol
    exact hnot inst hinst hsol
  intro hsec
  have h1 : (1 : ℝ≥0) ≤ ε κ s := hprob ▸ hsec κ s (zeroCandidateOracle E) hA
  exact not_le_of_gt hε h1

/-- Zero-budget success boundary for `mr07LoopFailGame`: whenever `inst.S₀` already solves
`GIVP^φ_{8γ}`, `mr07LoopFailGame` succeeds with `0` error at query budget `0` over arbitrary
`{Within}` (complementing `succProbability_mr07GuardedFailGame_zero_budget_eq_one`). -/
theorem mr07LoopFailGame_succWithin_zero_budget_of_isSolution {E Resource : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (sampleInst : ℕ → PMF (MR07Instance E))
    (hsol : ∀ κ inst, inst ∈ (sampleInst κ).support →
      GIVP.IsSolution φ (8 * γ) inst.L inst.S₀)
    (Within : ℕ → Resource → IncGDDOptOracle E → Prop) :
    Game.SuccWithin (mr07LoopFailGame φ γ sampleInst (fun _ _ => 0)) Within (fun _ _ => 0) := by
  intro κ _ oracle _
  dsimp only [mr07LoopFailGame]
  refine succProbability_bind_le_const (sampleInst κ) _ _ fun inst hinst => ?_
  rw [runWith_mr07LoopProg_fst]
  have hs : GIVP.IsSolution φ (8 * γ) inst.L inst.S₀ := hsol κ inst hinst
  have h0 := game_succProbability_map_eq_zero_of_forall
    (runShortenLoopFrom inst.L inst.stepTarget oracle 0 0 inst.S₀) _
    fun S_out hsOut => not_not.mpr (runShortenLoopFrom_preserves_givp inst.L inst.stepTarget
      inst.validTarget oracle 0 0 inst.S₀ ‖inst.S₀‖ hs le_rfl S_out hsOut)
  rw [h0]

end BoundaryCounterexamples

end Cslib.Crypto.MR07Shorten
