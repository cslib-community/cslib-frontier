/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.AdaptivePRF
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Salted 1-Round Even-Mansour Definitions and Experiments in `BF-ROM` and `AI-ROM`

This module defines the single-key salted 1-round Even-Mansour construction
`E_{a, k}(x) = H(a, x + k) + k` and its two-key variant
`E_{a, k1, k2}(x) = H(a, x + k1) + k2` over `BitString m` (where `+` is bitwise XOR),
together with their adaptive chosen-plaintext PRF experiments and `AI-ROM` games built on
`CslibFrontier.Crypto.Models.AIROM.AdaptivePRF` and `CslibFrontier.Crypto.Models.AIROM.Core`.

## Security model

The public oracle `H : Salt x BitString m -> BitString m` is a uniform random function (not a
permutation), so `E_{a, k}` and `E_{a, k1, k2}` are modeled and analyzed as pseudorandom functions
(PRFs) under adaptive forward encryption queries against a uniform random function
`f : BitString m -> BitString m`, with no decryption oracle.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedEvenMansour.eval`,
  `Cslib.Crypto.AIROM.SaltedEvenMansour.evalM`: pure and 1-query oracle evaluation of
  single-key salted Even-Mansour `H(a, x + k) + k`.
* `Cslib.Crypto.AIROM.SaltedEvenMansour.evalTwoKey`,
  `Cslib.Crypto.AIROM.SaltedEvenMansour.evalTwoKeyM`: pure and 1-query oracle evaluation of
  two-key salted Even-Mansour `H(a, x + k1) + k2`.
* `Cslib.Crypto.AIROM.SaltedEvenMansour.saltedEMRealExp`,
  `Cslib.Crypto.AIROM.SaltedEvenMansour.saltedEMIdealExp`,
  `Cslib.Crypto.AIROM.SaltedEvenMansour.saltedTwoKeyEMRealExp`: real and ideal PRF experiments
  built on `Cslib.Crypto.AIROM.AdaptivePRF.saltedPrfLoop`, `saltedPrfRealExperiment`, and
  `saltedPrfRandExperiment`.
* `Cslib.Crypto.AIROM.SaltedEvenMansour.saltedEMRealGame`,
  `Cslib.Crypto.AIROM.SaltedEvenMansour.saltedEMIdealGame`,
  `Cslib.Crypto.AIROM.SaltedEvenMansour.saltedTwoKeyEMRealGame`: corresponding `AI-ROM` games.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedEvenMansour

open Cslib.ProbOracleComp
open scoped Probability

/-- Pure single-key salted 1-round Even-Mansour evaluation over `BitString m`:
`E_{a, k}(x) = H (a, x + k) + k`, where `+` is bitwise XOR. -/
@[expose] def eval {Salt : Type} {m : ℕ}
    (H : Salt × BitString m → BitString m) (a : Salt) (k x : BitString m) : BitString m :=
  H (a, x + k) + k

/-- Oracle-query single-key salted 1-round Even-Mansour evaluation. -/
@[expose] noncomputable def evalM {Salt : Type} {m : ℕ}
    (a : Salt) (k x : BitString m) :
    ProbOracleComp (fun _ : Salt × BitString m => BitString m) (BitString m) := do
  let y ← ProbOracleComp.query (a, x + k)
  return y + k

/-- Pure two-key salted 1-round Even-Mansour evaluation over `BitString m`:
`E_{a, k1, k2}(x) = H (a, x + k1) + k2`, where `+` is bitwise XOR. -/
@[expose] def evalTwoKey {Salt : Type} {m : ℕ}
    (H : Salt × BitString m → BitString m) (a : Salt) (k₁ k₂ x : BitString m) : BitString m :=
  H (a, x + k₁) + k₂

/-- Oracle-query two-key salted 1-round Even-Mansour evaluation. -/
@[expose] noncomputable def evalTwoKeyM {Salt : Type} {m : ℕ}
    (a : Salt) (k₁ k₂ x : BitString m) :
    ProbOracleComp (fun _ : Salt × BitString m => BitString m) (BitString m) := do
  let y ← ProbOracleComp.query (a, x + k₁)
  return y + k₂

/-- `evalM` makes at most `1` random-oracle query. -/
theorem isQueryBounded_evalM {Salt : Type} {m : ℕ} (a : Salt) (k x : BitString m) :
    (evalM a k x).IsQueryBounded 1 :=
  (IsQueryBounded.query (a, x + k)).bind fun _ => .pure _ 0

/-- Running `evalM` against a fixed oracle `H` agrees with pure evaluation `eval`. -/
@[simp] theorem run_evalM {Salt : Type} {m : ℕ}
    (H : Salt × BitString m → BitString m) (a : Salt) (k x : BitString m) :
    (evalM a k x).run (fun q => pure (H q)) = pure (eval H a k x) := by
  simp [evalM, eval]

/-- `evalTwoKeyM` makes at most `1` random-oracle query. -/
theorem isQueryBounded_evalTwoKeyM {Salt : Type} {m : ℕ} (a : Salt) (k₁ k₂ x : BitString m) :
    (evalTwoKeyM a k₁ k₂ x).IsQueryBounded 1 :=
  (IsQueryBounded.query (a, x + k₁)).bind fun _ => .pure _ 0

/-- Running `evalTwoKeyM` against a fixed oracle `H` agrees with pure evaluation `evalTwoKey`. -/
@[simp] theorem run_evalTwoKeyM {Salt : Type} {m : ℕ}
    (H : Salt × BitString m → BitString m) (a : Salt) (k₁ k₂ x : BitString m) :
    (evalTwoKeyM a k₁ k₂ x).run (fun q => pure (H q)) = pure (evalTwoKey H a k₁ k₂ x) := by
  simp [evalTwoKeyM, evalTwoKey]

/-- Real single-key salted Even-Mansour PRF experiment with `q` adaptive encryption queries. -/
@[expose] noncomputable def saltedEMRealExp {Salt State : Type} {m : ℕ}
    [Fintype Salt] [Nonempty Salt] (q : ℕ)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool :=
  AdaptivePRF.saltedPrfRealExperiment evalM q B

/-- Real two-key salted Even-Mansour PRF experiment with `q` adaptive encryption queries. -/
@[expose] noncomputable def saltedTwoKeyEMRealExp {Salt State : Type} {m : ℕ}
    [Fintype Salt] [Nonempty Salt] (q : ℕ)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k₁ ← ProbOracleComp.sample ($ᵗ BitString m)
  let k₂ ← ProbOracleComp.sample ($ᵗ BitString m)
  AdaptivePRF.saltedPrfLoop a (evalTwoKeyM a k₁ k₂) B q none

/-- Ideal PRF experiment with `q` adaptive encryption queries answered by an independent uniform
random function `f : BitString m -> BitString m`. -/
@[expose] noncomputable def saltedEMIdealExp {Salt State : Type} {m : ℕ}
    [Fintype Salt] [Nonempty Salt] (q : ℕ)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool :=
  AdaptivePRF.saltedPrfRandExperiment q B

/-- `AI-ROM` real game for single-key salted 1-round Even-Mansour. -/
@[expose] noncomputable def saltedEMRealGame {Salt State : Type} {m S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] (q : ℕ)
    (A : AIROMAdversary (Salt × BitString m) (BitString m) S
      (Salt × Option (State × BitString m)) ((BitString m × State) ⊕ Bool)) : Game :=
  airomGame (saltedEMRealExp q) A

/-- `AI-ROM` real game for two-key salted 1-round Even-Mansour. -/
@[expose] noncomputable def saltedTwoKeyEMRealGame {Salt State : Type} {m S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] (q : ℕ)
    (A : AIROMAdversary (Salt × BitString m) (BitString m) S
      (Salt × Option (State × BitString m)) ((BitString m × State) ⊕ Bool)) : Game :=
  airomGame (saltedTwoKeyEMRealExp q) A

/-- `AI-ROM` ideal PRF game for salted 1-round Even-Mansour. -/
@[expose] noncomputable def saltedEMIdealGame {Salt State : Type} {m S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] (q : ℕ)
    (A : AIROMAdversary (Salt × BitString m) (BitString m) S
      (Salt × Option (State × BitString m)) ((BitString m × State) ⊕ Bool)) : Game :=
  airomGame (saltedEMIdealExp q) A

/-- `saltedEMRealExp q` maps a per-round `T`-query distinguisher to a
`(q * (T + 1) + T)`-query Boolean program. -/
theorem isQueryBounded_saltedEMRealExp {Salt State : Type} {m q T : ℕ}
    [Fintype Salt] [Nonempty Salt]
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedEMRealExp q B).IsQueryBounded (q * (T + 1) + T) := by
  unfold saltedEMRealExp AdaptivePRF.saltedPrfRealExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ BitString m)).bind fun k =>
      AdaptivePRF.isQueryBounded_saltedPrfLoop a (isQueryBounded_evalM a k) hB q none).mono ?_
  linarith

/-- `saltedTwoKeyEMRealExp q` maps a per-round `T`-query distinguisher to a
`(q * (T + 1) + T)`-query Boolean program. -/
theorem isQueryBounded_saltedTwoKeyEMRealExp {Salt State : Type} {m q T : ℕ}
    [Fintype Salt] [Nonempty Salt]
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedTwoKeyEMRealExp q B).IsQueryBounded (q * (T + 1) + T) := by
  unfold saltedTwoKeyEMRealExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ BitString m)).bind fun k₁ =>
      (IsQueryBounded.sample ($ᵗ BitString m)).bind fun k₂ =>
        AdaptivePRF.isQueryBounded_saltedPrfLoop a
          (isQueryBounded_evalTwoKeyM a k₁ k₂) hB q none).mono ?_
  linarith

/-- `saltedEMIdealExp q` maps a per-round `T`-query distinguisher to a
`(q * (T + 1) + T)`-query Boolean program. -/
theorem isQueryBounded_saltedEMIdealExp {Salt State : Type} {m q T : ℕ}
    [Fintype Salt] [Nonempty Salt]
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedEMIdealExp q B).IsQueryBounded (q * (T + 1) + T) := by
  unfold saltedEMIdealExp AdaptivePRF.saltedPrfRandExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (BitString m → BitString m))).bind fun f =>
      AdaptivePRF.isQueryBounded_saltedPrfLoop a (cf := 0) (fun _ => .pure _ 0) hB q none).mono ?_
  nlinarith

end Cslib.Crypto.AIROM.SaltedEvenMansour
