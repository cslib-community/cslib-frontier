/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Salted 1-Round Even-Mansour Definitions and Experiments in `BF-ROM` and `AI-ROM`

This module defines the single-key salted 1-round Even-Mansour construction
`E_{a, k}(x) = H(a, x + k) + k` and its two-key variant
`E_{a, k1, k2}(x) = H(a, x + k1) + k2` over `BitString m` (where `+` is bitwise XOR),
together with their adaptive chosen-plaintext PRF experiments and `AI-ROM` games built on
`CslibFrontier.Crypto.Models.AIROM.Core`.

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
* `Cslib.Crypto.AIROM.SaltedEvenMansour.emLoop`: adaptive `r`-encryption-query interaction loop.
* `Cslib.Crypto.AIROM.SaltedEvenMansour.saltedEMRealExp`,
  `Cslib.Crypto.AIROM.SaltedEvenMansour.saltedEMIdealExp`,
  `Cslib.Crypto.AIROM.SaltedEvenMansour.saltedTwoKeyEMRealExp`: real and ideal PRF experiments.
* `Cslib.Crypto.AIROM.SaltedEvenMansour.saltedEMRealGame`,
  `Cslib.Crypto.AIROM.SaltedEvenMansour.saltedEMIdealGame`,
  `Cslib.Crypto.AIROM.SaltedEvenMansour.saltedTwoKeyEMRealGame`: corresponding `AI-ROM` games.
* `Cslib.Crypto.AIROM.SaltedEvenMansour.shiftAdv`: output-masking wrapper used to reduce
  two-key salted Even-Mansour to single-key salted Even-Mansour.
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

/-- Adaptive `r`-encryption-query interaction loop against a salted reply oracle `reply`.
At each round, `B (a, st)` either outputs a decision bit `Sum.inr b` or requests an encryption
query `Sum.inl (x, st')`. If all `r` encryption queries have been exhausted and `B` issues another
request, the experiment outputs `false`. -/
@[expose] noncomputable def emLoop {Salt State : Type} {m : ℕ}
    (a : Salt)
    (reply : BitString m →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) (BitString m))
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)) :
    ℕ → Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool
  | r, st => do
    let resp ← B (a, st)
    match resp with
    | Sum.inr b => return b
    | Sum.inl (x, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let y ← reply x
        emLoop a reply B r' (some (st', y))

/-- Real single-key salted Even-Mansour PRF experiment with `q` adaptive encryption queries. -/
@[expose] noncomputable def saltedEMRealExp {Salt State : Type} {m : ℕ}
    [Fintype Salt] [Nonempty Salt] (q : ℕ)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ BitString m)
  emLoop a (evalM a k) B q none

/-- Real two-key salted Even-Mansour PRF experiment with `q` adaptive encryption queries. -/
@[expose] noncomputable def saltedTwoKeyEMRealExp {Salt State : Type} {m : ℕ}
    [Fintype Salt] [Nonempty Salt] (q : ℕ)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k₁ ← ProbOracleComp.sample ($ᵗ BitString m)
  let k₂ ← ProbOracleComp.sample ($ᵗ BitString m)
  emLoop a (evalTwoKeyM a k₁ k₂) B q none

/-- Ideal PRF experiment with `q` adaptive encryption queries answered by an independent uniform
random function `f : BitString m -> BitString m`. -/
@[expose] noncomputable def saltedEMIdealExp {Salt State : Type} {m : ℕ}
    [Fintype Salt] [Nonempty Salt] (q : ℕ)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let f ← ProbOracleComp.sample ($ᵗ (BitString m → BitString m))
  emLoop a (fun x => pure (f x)) B q none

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

/-- Output-masking adversary wrapper that XORs every previous encryption reply with `c`. -/
@[expose] def shiftAdv {Salt State : Type} {m : ℕ} (c : BitString m)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)) :
    Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool) :=
  fun p => B (p.1, p.2.map fun sy : State × BitString m => (sy.1, sy.2 + c))

/-- `shiftAdv` preserves per-round query bounds. -/
theorem isQueryBounded_shiftAdv {Salt State : Type} {m T : ℕ} (c : BitString m)
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)}
    (hB : ∀ p, (B p).IsQueryBounded T) :
    ∀ p, (shiftAdv c B p).IsQueryBounded T :=
  fun p => hB (p.1, p.2.map fun sy : State × BitString m => (sy.1, sy.2 + c))

private theorem isQueryBounded_emLoop {Salt State : Type} {m T k : ℕ} (a : Salt)
    (reply : BitString m →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) (BitString m))
    (hreply : ∀ x, (reply x).IsQueryBounded k)
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × BitString m)),
      (emLoop a reply B r st).IsQueryBounded (r * (T + k) + T)
  | 0, st => by
    unfold emLoop
    refine ((hB (a, st)).bind (m := 0) fun resp => ?_).mono (by simp)
    cases resp <;> exact .pure _ 0
  | r' + 1, st => by
    unfold emLoop
    have heq : T + (k + (r' * (T + k) + T)) = (r' + 1) * (T + k) + T := by ring
    refine ((hB (a, st)).bind fun resp => ?_).mono heq.le
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      exact (hreply p.1).bind fun y => isQueryBounded_emLoop a reply hreply hB r' (some (p.2, y))

/-- `saltedEMRealExp q` maps a per-round `T`-query distinguisher to a
`(q * (T + 1) + T)`-query Boolean program. -/
theorem isQueryBounded_saltedEMRealExp {Salt State : Type} {m q T : ℕ}
    [Fintype Salt] [Nonempty Salt]
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedEMRealExp q B).IsQueryBounded (q * (T + 1) + T) := by
  unfold saltedEMRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ BitString m)).bind fun k =>
      isQueryBounded_emLoop a (evalM a k) (isQueryBounded_evalM a k) hB q none

/-- `saltedTwoKeyEMRealExp q` maps a per-round `T`-query distinguisher to a
`(q * (T + 1) + T)`-query Boolean program. -/
theorem isQueryBounded_saltedTwoKeyEMRealExp {Salt State : Type} {m q T : ℕ}
    [Fintype Salt] [Nonempty Salt]
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedTwoKeyEMRealExp q B).IsQueryBounded (q * (T + 1) + T) := by
  unfold saltedTwoKeyEMRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ BitString m)).bind fun k₁ =>
      (IsQueryBounded.sample ($ᵗ BitString m)).bind fun k₂ =>
        isQueryBounded_emLoop a (evalTwoKeyM a k₁ k₂) (isQueryBounded_evalTwoKeyM a k₁ k₂) hB q none

/-- `saltedEMIdealExp q` maps a per-round `T`-query distinguisher to a
`(q * (T + 1) + T)`-query Boolean program. -/
theorem isQueryBounded_saltedEMIdealExp {Salt State : Type} {m q T : ℕ}
    [Fintype Salt] [Nonempty Salt]
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedEMIdealExp q B).IsQueryBounded (q * (T + 1) + T) := by
  unfold saltedEMIdealExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (BitString m → BitString m))).bind fun f =>
      isQueryBounded_emLoop a (fun x => pure (f x)) (fun _ => .pure _ 0) hB q none).mono ?_
  have : q * T + T ≤ q * (T + 1) + T := by
    nlinarith
  simpa using this

end Cslib.Crypto.AIROM.SaltedEvenMansour
