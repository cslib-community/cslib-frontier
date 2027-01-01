/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core

/-!
# Salted Tweakable Random-Oracle Hash Function Definitions

This module defines multi-target preimage and multi-target second-preimage experiments and
`AI-ROM` games for a salted tweakable random oracle `H : Salt × Tweak × X → R` evaluated across a
family of `m` tweaks `tw : Fin m → Tweak`.

All adversaries return `Option (Fin m × X)` so that the zero-target boundary `m = 0` is inhabited
and non-vacuous (via `pure none`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedTweakHash.saltedTweakMtPreimageExperiment`,
  `Cslib.Crypto.AIROM.SaltedTweakHash.saltedTweakMtPreimageGame`: multi-target random-target
  preimage experiment and `AI-ROM` game over tweaks `tw`.
* `Cslib.Crypto.AIROM.SaltedTweakHash.evalTweaksM`: oracle-program evaluator computing
  `fun i => H (a, tw i, xs i)` using `m` queries.
* `Cslib.Crypto.AIROM.SaltedTweakHash.saltedTweakMtSecPreimageExperiment`,
  `Cslib.Crypto.AIROM.SaltedTweakHash.saltedTweakMtSecPreimageGame`: multi-target
  second-preimage experiment and `AI-ROM` game given `(a, xs)`.
* `Cslib.Crypto.AIROM.SaltedTweakHash.saltedTweakMtSecPreimageWithDigestsExperiment`,
  `Cslib.Crypto.AIROM.SaltedTweakHash.saltedTweakMtSecPreimageWithDigestsGame`: multi-target
  second-preimage experiment and `AI-ROM` game given `(a, xs, ys)` with `ys i = H (a, tw i, xs i)`.

## Main results

* `Cslib.Crypto.AIROM.SaltedTweakHash.isQueryBounded_saltedTweakMtPreimageExperiment`:
  experiment query bound `T + 1`.
* `Cslib.Crypto.AIROM.SaltedTweakHash.isQueryBounded_evalTweaksM`,
  `Cslib.Crypto.AIROM.SaltedTweakHash.run_evalTweaksM`: query bound `m` and fixed-oracle
  evaluation of `evalTweaksM`.
* `Cslib.Crypto.AIROM.SaltedTweakHash.isQueryBounded_saltedTweakMtSecPreimageExperiment`:
  experiment query bound `T + 2`.
* `Cslib.Crypto.AIROM.SaltedTweakHash.isQueryBounded_saltedTweakMtSecPreimageWithDigestsExperiment`:
  experiment query bound `T + m + 1`.
* `Cslib.Crypto.AIROM.SaltedTweakHash.airomGame_zero_advice_eq_bfromGame`: exact bridge turning
  any zero-advice (`S = 0`) `AI-ROM` game into a `0`-bit-fixing `BF-ROM` game.
-/

namespace Cslib.Crypto.AIROM.SaltedTweakHash

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

variable {Salt Tweak X R : Type}

/-! ### Multi-Target Preimage Experiment and `AI-ROM` Game -/

/-- Multi-target random-target preimage experiment for `H : Salt × Tweak × X → R` over tweaks
`tw : Fin m → Tweak`: sample a uniform salt `a ← $ᵗ Salt` and `m` independent uniform targets
`ys ← $ᵗ (Fin m → R)`, run `B (a, ys)`, and if it returns `some (i, x')`, query
`H (a, tw i, x')` and accept iff the answer equals `ys i`. -/
@[expose] public noncomputable def saltedTweakMtPreimageExperiment
    [Fintype Salt] [Nonempty Salt] [Fintype R] [Nonempty R] [DecidableEq R]
    {m : ℕ} (tw : Fin m → Tweak)
    (B : Salt × (Fin m → R) →
      ProbOracleComp (fun _ : Salt × Tweak × X => R) (Option (Fin m × X))) :
    ProbOracleComp (fun _ : Salt × Tweak × X => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let ys ← ProbOracleComp.sample ($ᵗ (Fin m → R))
  match ← B (a, ys) with
  | none => return false
  | some (i, x') =>
    let y' ← ProbOracleComp.query (a, tw i, x')
    return decide (y' = ys i)

/-- The `AI-ROM` multi-target random-target preimage game over tweaks `tw`. -/
@[expose] public noncomputable def saltedTweakMtPreimageGame
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Tweak] [DecidableEq Tweak]
    [Fintype X] [DecidableEq X]
    [Fintype R] [Nonempty R] [DecidableEq R]
    {S m : ℕ} (tw : Fin m → Tweak)
    (A : AIROMAdversary (Salt × Tweak × X) R S (Salt × (Fin m → R)) (Option (Fin m × X))) :
    Game :=
  airomGame (saltedTweakMtPreimageExperiment tw) A

/-- `saltedTweakMtPreimageExperiment tw` turns a `T`-query adversary into a `(T + 1)`-query
experiment, independent of the target count `m`. -/
public theorem isQueryBounded_saltedTweakMtPreimageExperiment
    [Fintype Salt] [Nonempty Salt] [Fintype R] [Nonempty R] [DecidableEq R]
    {m T : ℕ} (tw : Fin m → Tweak)
    {B : Salt × (Fin m → R) →
      ProbOracleComp (fun _ : Salt × Tweak × X => R) (Option (Fin m × X))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedTweakMtPreimageExperiment tw B).IsQueryBounded (T + 1) := by
  unfold saltedTweakMtPreimageExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Fin m → R))).bind fun ys =>
      (hB (a, ys)).bind fun
        | none => .pure false 1
        | some (i, x') => (IsQueryBounded.query (a, tw i, x')).bind fun _ => .pure _ 0).mono
    (by omega)

/-! ### Multi-Target Evaluation Helper -/

/-- Oracle program evaluating `H (a, tw i, xs i)` for all `i : Fin m` using `m` queries. -/
@[expose] public noncomputable def evalTweaksM (a : Salt) :
    ∀ {m : ℕ}, (Fin m → Tweak) → (Fin m → X) →
      ProbOracleComp (fun _ : Salt × Tweak × X => R) (Fin m → R)
  | 0, _, _ => pure Fin.elim0
  | _ + 1, tw, xs => do
    let y₀ ← ProbOracleComp.query (a, tw 0, xs 0)
    let ys ← evalTweaksM a (fun i => tw i.succ) (fun i => xs i.succ)
    return Fin.cons y₀ ys

/-- `evalTweaksM` makes at most `m` oracle queries. -/
public theorem isQueryBounded_evalTweaksM (a : Salt) :
    ∀ {m : ℕ} (tw : Fin m → Tweak) (xs : Fin m → X),
      (evalTweaksM (R := R) a tw xs).IsQueryBounded m
  | 0, _, _ => .pure Fin.elim0 0
  | m + 1, tw, xs => by
    unfold evalTweaksM
    refine ((IsQueryBounded.query (a, tw 0, xs 0)).bind fun _ =>
      (isQueryBounded_evalTweaksM a (fun i => tw i.succ) (fun i => xs i.succ)).bind fun _ =>
        .pure _ 0).mono (by omega)

/-- Running `evalTweaksM` against a fixed oracle `H` deterministically returns
`fun i => H (a, tw i, xs i)`. -/
@[simp] public theorem run_evalTweaksM (H : Salt × Tweak × X → R) (a : Salt) :
    ∀ {m : ℕ} (tw : Fin m → Tweak) (xs : Fin m → X),
      (evalTweaksM a tw xs).run (fun q => pure (H q)) = pure (fun i => H (a, tw i, xs i))
  | 0, _, _ => by
    simp only [evalTweaksM, run_pure]
    exact congrArg pure (funext fun i => i.elim0)
  | _ + 1, tw, xs => by
    simp only [evalTweaksM, run_bind, run_query, run_pure, pure_bind,
      run_evalTweaksM H a (fun i => tw i.succ) (fun i => xs i.succ)]
    exact congrArg pure (funext fun i => Fin.cases rfl (fun _ => rfl) i)

/-! ### Multi-Target Second-Preimage Experiments and `AI-ROM` Games -/

/-- Multi-target second-preimage experiment given `(a, xs)` (no precomputed digests): sample
`a ← $ᵗ Salt` and `xs ← $ᵗ (Fin m → X)`, run `B (a, xs)`, and if it returns `some (i, x')`,
query `H (a, tw i, xs i)` and `H (a, tw i, x')` and accept iff `x' ≠ xs i` and both agree. -/
@[expose] public noncomputable def saltedTweakMtSecPreimageExperiment
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq R]
    {m : ℕ} (tw : Fin m → Tweak)
    (B : Salt × (Fin m → X) →
      ProbOracleComp (fun _ : Salt × Tweak × X => R) (Option (Fin m × X))) :
    ProbOracleComp (fun _ : Salt × Tweak × X => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let xs ← ProbOracleComp.sample ($ᵗ (Fin m → X))
  match ← B (a, xs) with
  | none => return false
  | some (i, x') =>
    let y ← ProbOracleComp.query (a, tw i, xs i)
    let y' ← ProbOracleComp.query (a, tw i, x')
    return decide (x' ≠ xs i ∧ y' = y)

/-- The `AI-ROM` multi-target second-preimage game given `(a, xs)`. -/
@[expose] public noncomputable def saltedTweakMtSecPreimageGame
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Tweak] [DecidableEq Tweak]
    [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype R] [Nonempty R] [DecidableEq R]
    {S m : ℕ} (tw : Fin m → Tweak)
    (A : AIROMAdversary (Salt × Tweak × X) R S (Salt × (Fin m → X)) (Option (Fin m × X))) :
    Game :=
  airomGame (saltedTweakMtSecPreimageExperiment tw) A

/-- `saltedTweakMtSecPreimageExperiment tw` turns a `T`-query adversary into a `(T + 2)`-query
experiment, independent of the target count `m`. -/
public theorem isQueryBounded_saltedTweakMtSecPreimageExperiment
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq R]
    {m T : ℕ} (tw : Fin m → Tweak)
    {B : Salt × (Fin m → X) →
      ProbOracleComp (fun _ : Salt × Tweak × X => R) (Option (Fin m × X))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedTweakMtSecPreimageExperiment tw B).IsQueryBounded (T + 2) := by
  unfold saltedTweakMtSecPreimageExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Fin m → X))).bind fun xs =>
      (hB (a, xs)).bind fun
        | none => .pure false 2
        | some (i, x') =>
          (IsQueryBounded.query (a, tw i, xs i)).bind fun _ =>
            (IsQueryBounded.query (a, tw i, x')).bind fun _ => .pure _ 0).mono (by omega)

/-- Multi-target second-preimage experiment where the adversary receives the challenge digests
`ys i = H (a, tw i, xs i)` upfront alongside `(a, xs)`. -/
@[expose] public noncomputable def saltedTweakMtSecPreimageWithDigestsExperiment
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq R]
    {m : ℕ} (tw : Fin m → Tweak)
    (B : Salt × (Fin m → X) × (Fin m → R) →
      ProbOracleComp (fun _ : Salt × Tweak × X => R) (Option (Fin m × X))) :
    ProbOracleComp (fun _ : Salt × Tweak × X => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let xs ← ProbOracleComp.sample ($ᵗ (Fin m → X))
  let ys ← evalTweaksM a tw xs
  match ← B (a, xs, ys) with
  | none => return false
  | some (i, x') =>
    let y' ← ProbOracleComp.query (a, tw i, x')
    return decide (x' ≠ xs i ∧ y' = ys i)

/-- The `AI-ROM` multi-target second-preimage game with challenge digests supplied upfront. -/
@[expose] public noncomputable def saltedTweakMtSecPreimageWithDigestsGame
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Tweak] [DecidableEq Tweak]
    [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype R] [Nonempty R] [DecidableEq R]
    {S m : ℕ} (tw : Fin m → Tweak)
    (A : AIROMAdversary (Salt × Tweak × X) R S
      (Salt × (Fin m → X) × (Fin m → R)) (Option (Fin m × X))) : Game :=
  airomGame (saltedTweakMtSecPreimageWithDigestsExperiment tw) A

/-- `saltedTweakMtSecPreimageWithDigestsExperiment tw` turns a `T`-query adversary into a
`(T + m + 1)`-query experiment. -/
public theorem isQueryBounded_saltedTweakMtSecPreimageWithDigestsExperiment
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq R]
    {m T : ℕ} (tw : Fin m → Tweak)
    {B : Salt × (Fin m → X) × (Fin m → R) →
      ProbOracleComp (fun _ : Salt × Tweak × X => R) (Option (Fin m × X))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedTweakMtSecPreimageWithDigestsExperiment tw B).IsQueryBounded (T + m + 1) := by
  unfold saltedTweakMtSecPreimageWithDigestsExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Fin m → X))).bind fun xs =>
      (isQueryBounded_evalTweaksM a tw xs).bind fun ys =>
        (hB (a, xs, ys)).bind fun
          | none => .pure false 1
          | some (i, x') =>
            (IsQueryBounded.query (a, tw i, x')).bind fun _ => .pure _ 0).mono (by omega)

/-! ### Zero-Advice Pure-ROM Bridge -/

/-- The `0`-bit-fixing oracle with no fixed coordinates induces `uniformOracle D R`. -/
public theorem emptyBitFixingOracle_toPMF {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] (vals : D → R) :
    (⟨∅, Nat.zero_le 0, vals⟩ : BitFixingOracle D R 0).toPMF = uniformOracle D R := by
  ext H
  have hcyl := (⟨∅, Nat.zero_le 0, vals⟩ : BitFixingOracle D R 0).toPMF_cylinder_toReal
    (J := Finset.univ) (Finset.disjoint_empty_right _) H
  have hset : {H' : D → R | ∀ x ∈ (Finset.univ : Finset D), H' x = H x} = {H} :=
    Set.ext fun H' => by simp [funext_iff]
  rw [hset, PMF.toOuterMeasure_apply_singleton] at hcyl
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp <|
    hcyl.trans (by
      simp [uniformOracle, PMF.uniformOfFintype_apply, ENNReal.toReal_inv])

/-- Any zero-advice (`S = 0`) `AI-ROM` game coincides identically with the `0`-bit-fixing
`BF-ROM` game running `A.online` on the unique empty advice string `fun i => i.elim0`. -/
public theorem airomGame_zero_advice_eq_bfromGame {D R γ α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (A : AIROMAdversary D R 0 γ α) :
    airomGame exp A =
      bfromGame ⟨∅, Nat.zero_le 0, fun _ => Classical.choice ‹Nonempty R›⟩
        exp (A.online fun i => i.elim0) := by
  have hunif := emptyBitFixingOracle_toPMF (D := D) (fun _ => Classical.choice ‹Nonempty R›)
  have hprep (H : D → R) : A.preprocess H = (fun i => i.elim0) :=
    funext fun i => i.elim0
  simp only [airomGame, bfromGame, evalAgainstOracle, hunif, hprep]

end Cslib.Crypto.AIROM.SaltedTweakHash
