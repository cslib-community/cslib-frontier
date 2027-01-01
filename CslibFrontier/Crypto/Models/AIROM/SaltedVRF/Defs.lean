/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Salted Random-Oracle Unique-Output VRF: Definitions, Uniqueness, and Query Bounds

This module defines a salted random-oracle Verifiable Random Function (VRF) built over an abstract
deterministic unique-proof structure `(pk, prove, verify)` with keyed, salted random-oracle output
`H (a, k, (x, prove k x))`, together with its adaptive `q`-query evaluation plus fresh-challenge
pseudorandomness experiments and `AI-ROM` games (`saltedVrfRealGame`, `saltedVrfIdealGame`),
unfolding (`run_*`) lemmas, and query-bound lemmas.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedVRFDomain`: random-oracle domain `Salt x K x (X x Proof)`.
* `Cslib.Crypto.AIROM.SaltedVRFSpec`: deterministic unique-proof structure `(pk, prove, verify)`
  satisfying completeness and proof uniqueness.
* `Cslib.Crypto.AIROM.saltedVrfEval`, `Cslib.Crypto.AIROM.saltedVrfVerify`: salted VRF evaluation
  and deterministic verification.
* `Cslib.Crypto.AIROM.SaltedVRFAction`, `Cslib.Crypto.AIROM.SaltedVRFInput`,
  `Cslib.Crypto.AIROM.SaltedVRFOnline`, `Cslib.Crypto.AIROM.SaltedVRFAdversary`: adaptive
  evaluation and challenge-distinguishing adversary interface.
* `Cslib.Crypto.AIROM.saltedVrfDistinguish`, `Cslib.Crypto.AIROM.saltedVrfLoop`,
  `Cslib.Crypto.AIROM.saltedVrfExp`, `Cslib.Crypto.AIROM.saltedVrfRealExp`,
  `Cslib.Crypto.AIROM.saltedVrfIdealExp`, `Cslib.Crypto.AIROM.saltedVrfRealGame`,
  `Cslib.Crypto.AIROM.saltedVrfIdealGame`: adaptive `q`-query VRF pseudorandomness experiments and
  `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedVRFSpec.prove_eq`: uniqueness forces `prove k x` to depend only on `x`.
* `Cslib.Crypto.AIROM.saltedVrfVerify_eval`: completeness of `saltedVrfEval` / `saltedVrfVerify`.
* `Cslib.Crypto.AIROM.saltedVrfVerify_unique`: strong (output and proof) uniqueness of
  `saltedVrfVerify`.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedVrfRealExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedVrfIdealExp`: query bounds for the real and ideal VRF
  experiments.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Abstract Unique-Proof Structure and Salted VRF Construction -/

/-- Domain of the salted VRF random oracle `H (a, k, (x, pi))`. -/
public abbrev SaltedVRFDomain (Salt K X Proof : Type) : Type :=
  Salt × K × (X × Proof)

/-- Abstract deterministic unique-proof structure parameterized by a public key `pk`, secret key
space `K`, input domain `X`, and proof space `Proof`. Completeness and uniqueness ensure that every
`(pk, x)` determines a unique valid proof `prove k x`. -/
public structure SaltedVRFSpec (PK K X Proof : Type) where
  /-- Public verification key. -/
  pk : PK
  /-- Deterministic proof generation from secret key `k` and input `x`. -/
  prove : K → X → Proof
  /-- Deterministic proof verification against `pk`. -/
  verify : PK → X → Proof → Bool
  /-- Honest proofs always verify under `pk`. -/
  complete : ∀ (k : K) (x : X), verify pk x (prove k x) = true
  /-- At most one proof verifies for any input `x` under `pk`. -/
  unique : ∀ (x : X) (π₁ π₂ : Proof),
    verify pk x π₁ = true → verify pk x π₂ = true → π₁ = π₂

/-- Uniqueness and completeness imply that `spec.prove k x` is independent of `k`. -/
public theorem SaltedVRFSpec.prove_eq {PK K X Proof : Type}
    (spec : SaltedVRFSpec PK K X Proof) (k₁ k₂ : K) (x : X) :
    spec.prove k₁ x = spec.prove k₂ x :=
  spec.unique x _ _ (spec.complete k₁ x) (spec.complete k₂ x)

/-- Trivial unique-proof structure with `PK = Proof = Unit`, used for concrete instantiations. -/
@[expose] public def SaltedVRFSpec.trivial (K X : Type) : SaltedVRFSpec Unit K X Unit where
  pk := ()
  prove _ _ := ()
  verify _ _ _ := true
  complete _ _ := rfl
  unique _ _ _ _ _ := rfl

/-- Evaluate the salted VRF on `x` under salt `a`, secret key `k`, and random oracle `H`, returning
`(H (a, k, (x, prove k x)), prove k x)`. -/
@[expose] public def saltedVrfEval {Salt PK K X Out Proof : Type}
    (spec : SaltedVRFSpec PK K X Proof) (a : Salt) (k : K)
    (H : SaltedVRFDomain Salt K X Proof → Out) (x : X) : Out × Proof :=
  let π := spec.prove k x
  (H (a, k, (x, π)), π)

/-- Verify a candidate salted VRF output `y` and proof `pi` on input `x`. -/
@[expose] public def saltedVrfVerify {Salt PK K X Out Proof : Type} [DecidableEq Out]
    (spec : SaltedVRFSpec PK K X Proof) (a : Salt) (k : K)
    (H : SaltedVRFDomain Salt K X Proof → Out) (x : X) (y : Out) (π : Proof) : Bool :=
  spec.verify spec.pk x π && decide (y = H (a, k, (x, π)))

/-- **Completeness.** Honest evaluation always passes `saltedVrfVerify`. -/
@[simp] public theorem saltedVrfVerify_eval {Salt PK K X Out Proof : Type} [DecidableEq Out]
    (spec : SaltedVRFSpec PK K X Proof) (a : Salt) (k : K)
    (H : SaltedVRFDomain Salt K X Proof → Out) (x : X) :
    saltedVrfVerify spec a k H x
      (saltedVrfEval spec a k H x).1 (saltedVrfEval spec a k H x).2 = true := by
  simp [saltedVrfVerify, saltedVrfEval, spec.complete]

/-- **Strong uniqueness.** Any two verifying `(y, pi)` pairs on the same input `x` coincide in both
output and proof. -/
public theorem saltedVrfVerify_unique {Salt PK K X Out Proof : Type} [DecidableEq Out]
    (spec : SaltedVRFSpec PK K X Proof) (a : Salt) (k : K)
    (H : SaltedVRFDomain Salt K X Proof → Out) (x : X) {y₁ y₂ : Out} {π₁ π₂ : Proof}
    (h₁ : saltedVrfVerify spec a k H x y₁ π₁ = true)
    (h₂ : saltedVrfVerify spec a k H x y₂ π₂ = true) :
    y₁ = y₂ ∧ π₁ = π₂ := by
  simp only [saltedVrfVerify, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
  have hπ : π₁ = π₂ := spec.unique x π₁ π₂ h₁.1 h₂.1
  exact ⟨by rw [h₁.2, h₂.2, hπ], hπ⟩

/-! ### Adaptive `q`-Query Pseudorandomness Interface and Games -/

/-- One action returned by an adaptive VRF adversary with private state `State`. -/
public inductive SaltedVRFAction (X State : Type) : Type
  /-- Request VRF evaluation on `x`, continuing with state `st`. -/
  | eval (x : X) (st : State)
  /-- Submit a fresh challenge input `xStar` with distinguisher state `st`. -/
  | challenge (xStar : X) (st : State)
  /-- Output a final distinguishing bit `b`. -/
  | guess (b : Bool)

/-- Input passed to the online VRF adversary: public salt `a` together with either an evaluation
oracle reply (`Sum.inl`) or the challenge output (`Sum.inr`). -/
public abbrev SaltedVRFInput (Salt Out Proof State : Type) : Type :=
  Salt × (Option (State × (Out × Proof)) ⊕ (State × Out))

/-- Online adversary callback type for the adaptive salted VRF experiment. -/
public abbrev SaltedVRFOnline (Salt K X Out Proof State : Type) : Type :=
  SaltedVRFInput Salt Out Proof State →
    ProbOracleComp (fun _ : SaltedVRFDomain Salt K X Proof => Out) (SaltedVRFAction X State)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive salted VRF pseudorandomness. -/
public abbrev SaltedVRFAdversary (Salt K X Out Proof State : Type) (S : ℕ) : Type :=
  AIROMAdversary (SaltedVRFDomain Salt K X Proof) Out S
    (SaltedVRFInput Salt Out Proof State) (SaltedVRFAction X State)

/-- Final distinguisher call given challenge state `st` and challenge value `y`. -/
@[expose] public noncomputable def saltedVrfDistinguish {Salt K X Out Proof State : Type}
    (a : Salt) (B : SaltedVRFOnline Salt K X Out Proof State) (st : State) (y : Out) :
    ProbOracleComp (fun _ : SaltedVRFDomain Salt K X Proof => Out) Bool := do
  match ← B (a, .inr (st, y)) with
  | .guess b => pure b
  | _ => pure false

/-- Answer a challenge `(xStar, stStar)` if `xStar not in log`, otherwise return `false`. -/
@[expose] public noncomputable def saltedVrfChallenge {Salt PK K X Out Proof State : Type}
    [Fintype Out] [Nonempty Out] [DecidableEq X]
    (spec : SaltedVRFSpec PK K X Proof) (isReal : Bool) (a : Salt) (k : K)
    (B : SaltedVRFOnline Salt K X Out Proof State) (log : List X) (xStar : X) (stStar : State) :
    ProbOracleComp (fun _ : SaltedVRFDomain Salt K X Proof => Out) Bool :=
  if xStar ∈ log then pure false
  else do
    let yStar ←
      if isReal then ProbOracleComp.query (a, k, (xStar, spec.prove k xStar))
      else ProbOracleComp.sample ($ᵗ Out)
    saltedVrfDistinguish a B stStar yStar

/-- Adaptive `r`-evaluation-query VRF pseudorandomness loop. When `isReal = true`, a fresh
challenge `xStar not in log` receives `H (a, k, (xStar, prove k xStar))`; when `isReal = false`,
it receives an independent uniform draw from `Out`. -/
@[expose] public noncomputable def saltedVrfLoop {Salt PK K X Out Proof State : Type}
    [Fintype Out] [Nonempty Out] [DecidableEq X]
    (spec : SaltedVRFSpec PK K X Proof) (isReal : Bool) (a : Salt) (k : K)
    (B : SaltedVRFOnline Salt K X Out Proof State) :
    ℕ → List X → Option (State × (Out × Proof)) →
      ProbOracleComp (fun _ : SaltedVRFDomain Salt K X Proof => Out) Bool
  | 0, log, st => do
    match ← B (a, .inl st) with
    | .guess b => pure b
    | .challenge xStar stStar => saltedVrfChallenge spec isReal a k B log xStar stStar
    | .eval _ _ => pure false
  | r' + 1, log, st => do
    match ← B (a, .inl st) with
    | .guess b => pure b
    | .challenge xStar stStar => saltedVrfChallenge spec isReal a k B log xStar stStar
    | .eval x st' =>
      let π := spec.prove k x
      let out ← ProbOracleComp.query (a, k, (x, π))
      saltedVrfLoop spec isReal a k B r' (x :: log) (some (st', (out, π)))

/-- Unified salted VRF experiment (`isReal = true` for real, `false` for ideal). -/
@[expose] public noncomputable def saltedVrfExp {Salt PK K X Out Proof State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype Out] [Nonempty Out] [DecidableEq X]
    (spec : SaltedVRFSpec PK K X Proof) (isReal : Bool) (q : ℕ)
    (B : SaltedVRFOnline Salt K X Out Proof State) :
    ProbOracleComp (fun _ : SaltedVRFDomain Salt K X Proof => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedVrfLoop spec isReal a k B q [] none

/-- Real adaptive `q`-query salted VRF pseudorandomness experiment. -/
@[expose] public noncomputable def saltedVrfRealExp {Salt PK K X Out Proof State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype Out] [Nonempty Out] [DecidableEq X]
    (spec : SaltedVRFSpec PK K X Proof) (q : ℕ)
    (B : SaltedVRFOnline Salt K X Out Proof State) :
    ProbOracleComp (fun _ : SaltedVRFDomain Salt K X Proof => Out) Bool :=
  saltedVrfExp spec true q B

/-- Ideal adaptive `q`-query salted VRF pseudorandomness experiment. -/
@[expose] public noncomputable def saltedVrfIdealExp {Salt PK K X Out Proof State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype Out] [Nonempty Out] [DecidableEq X]
    (spec : SaltedVRFSpec PK K X Proof) (q : ℕ)
    (B : SaltedVRFOnline Salt K X Out Proof State) :
    ProbOracleComp (fun _ : SaltedVRFDomain Salt K X Proof => Out) Bool :=
  saltedVrfExp spec false q B

/-- Real `AI-ROM` adaptive `q`-query pseudorandomness game for the salted VRF. -/
@[expose] public noncomputable def saltedVrfRealGame {Salt PK K X Out Proof State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype X] [DecidableEq X]
    [Fintype Out] [Nonempty Out]
    [Fintype Proof] [DecidableEq Proof]
    {S : ℕ} (spec : SaltedVRFSpec PK K X Proof) (q : ℕ)
    (A : SaltedVRFAdversary Salt K X Out Proof State S) : Game :=
  airomGame (saltedVrfRealExp spec q) A

/-- Ideal `AI-ROM` adaptive `q`-query pseudorandomness game for the salted VRF. -/
@[expose] public noncomputable def saltedVrfIdealGame {Salt PK K X Out Proof State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype X] [DecidableEq X]
    [Fintype Out] [Nonempty Out]
    [Fintype Proof] [DecidableEq Proof]
    {S : ℕ} (spec : SaltedVRFSpec PK K X Proof) (q : ℕ)
    (A : SaltedVRFAdversary Salt K X Out Proof State S) : Game :=
  airomGame (saltedVrfIdealExp spec q) A

/-! ### Unfolding (`run_*`) and Query-Bound Lemmas -/

section RunAndQueryBounds

variable {Salt PK K X Out Proof State : Type}

/-- Unfold running `saltedVrfDistinguish` against a fixed oracle `H`. -/
public theorem run_saltedVrfDistinguish (a : Salt)
    (B : SaltedVRFOnline Salt K X Out Proof State) (st : State) (y : Out)
    (H : SaltedVRFDomain Salt K X Proof → Out) :
    (saltedVrfDistinguish a B st y).run (fun d => pure (H d)) =
      (B (a, .inr (st, y))).run (fun d => pure (H d)) >>= fun resp =>
        match resp with | .guess b => pure b | _ => pure false := by
  unfold saltedVrfDistinguish
  rw [run_bind]
  refine congrArg (_ >>= ·) (funext fun resp => ?_)
  cases resp <;> rfl

/-- Acceptance probability of `saltedVrfExp` against a fixed oracle `H`, averaged over `(a, k)`. -/
public theorem run_saltedVrfExp [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype Out] [Nonempty Out] [DecidableEq X]
    (spec : SaltedVRFSpec PK K X Proof) (isReal : Bool) (q : ℕ)
    (B : SaltedVRFOnline Salt K X Out Proof State)
    (H : SaltedVRFDomain Salt K X Proof → Out) :
    Pr[(saltedVrfExp spec isReal q B).run fun d => pure (H d)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        Pr[(saltedVrfLoop spec isReal a k B q [] none).run fun d => pure (H d)] := by
  unfold saltedVrfExp
  simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]

/-- Acceptance probability of `saltedVrfRealExp` against a fixed oracle `H`. -/
public theorem run_saltedVrfRealExp [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype Out] [Nonempty Out] [DecidableEq X]
    (spec : SaltedVRFSpec PK K X Proof) (q : ℕ)
    (B : SaltedVRFOnline Salt K X Out Proof State)
    (H : SaltedVRFDomain Salt K X Proof → Out) :
    Pr[(saltedVrfRealExp spec q B).run fun d => pure (H d)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        Pr[(saltedVrfLoop spec true a k B q [] none).run fun d => pure (H d)] :=
  run_saltedVrfExp spec true q B H

/-- Acceptance probability of `saltedVrfIdealExp` against a fixed oracle `H`. -/
public theorem run_saltedVrfIdealExp [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype Out] [Nonempty Out] [DecidableEq X]
    (spec : SaltedVRFSpec PK K X Proof) (q : ℕ)
    (B : SaltedVRFOnline Salt K X Out Proof State)
    (H : SaltedVRFDomain Salt K X Proof → Out) :
    Pr[(saltedVrfIdealExp spec q B).run fun d => pure (H d)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        Pr[(saltedVrfLoop spec false a k B q [] none).run fun d => pure (H d)] :=
  run_saltedVrfExp spec false q B H

/-- `saltedVrfDistinguish` makes at most `T` oracle queries when `B` is per-round `T`-bounded. -/
public theorem isQueryBounded_saltedVrfDistinguish {T : ℕ} (a : Salt)
    {B : SaltedVRFOnline Salt K X Out Proof State} (hB : ∀ c, (B c).IsQueryBounded T)
    (st : State) (y : Out) :
    (saltedVrfDistinguish a B st y).IsQueryBounded T := by
  unfold saltedVrfDistinguish
  refine ((hB (a, .inr (st, y))).bind (m := 0) fun resp => ?_).mono (by omega)
  cases resp <;> exact .pure _ 0

/-- `saltedVrfChallenge` makes at most `T + 1` oracle queries. -/
private theorem isQueryBounded_saltedVrfChallenge [Fintype Out] [Nonempty Out] [DecidableEq X]
    {T : ℕ} (spec : SaltedVRFSpec PK K X Proof) (isReal : Bool) (a : Salt) (k : K)
    {B : SaltedVRFOnline Salt K X Out Proof State} (hB : ∀ c, (B c).IsQueryBounded T)
    (log : List X) (xStar : X) (stStar : State) :
    (saltedVrfChallenge spec isReal a k B log xStar stStar).IsQueryBounded (T + 1) := by
  unfold saltedVrfChallenge
  by_cases hmem : xStar ∈ log
  · simpa [hmem] using OracleComp.IsCostBounded.pure false (T + 1)
  · simp only [hmem, ↓reduceIte]
    cases isReal
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ((IsQueryBounded.sample ($ᵗ Out)).bind fun y =>
        isQueryBounded_saltedVrfDistinguish a hB stStar y).mono (by omega)
    · simp only [↓reduceIte]
      exact ((IsQueryBounded.query (a, k, (xStar, spec.prove k xStar))).bind fun y =>
        isQueryBounded_saltedVrfDistinguish a hB stStar y).mono (Nat.add_comm 1 T).le

/-- Query bound for the adaptive `r`-query VRF loop (`(r + 2) * T + (r + 1)` total queries). -/
public theorem isQueryBounded_saltedVrfLoop [Fintype Out] [Nonempty Out] [DecidableEq X]
    {T : ℕ} (spec : SaltedVRFSpec PK K X Proof) (isReal : Bool) (a : Salt) (k : K)
    {B : SaltedVRFOnline Salt K X Out Proof State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List X) (st : Option (State × (Out × Proof))),
      (saltedVrfLoop spec isReal a k B r log st).IsQueryBounded ((r + 2) * T + (r + 1))
  | 0, log, st => by
    unfold saltedVrfLoop
    refine ((hB (a, .inl st)).bind (m := T + 1) fun resp => ?_).mono (by omega)
    cases resp with
    | guess b => exact .pure b _
    | eval _ _ => exact .pure false _
    | challenge xStar stStar =>
      exact isQueryBounded_saltedVrfChallenge spec isReal a k hB log xStar stStar
  | r' + 1, log, st => by
    unfold saltedVrfLoop
    have hsum : T + (1 + ((r' + 2) * T + (r' + 1))) = (r' + 3) * T + (r' + 2) := by ring
    refine ((hB (a, .inl st)).bind (m := 1 + ((r' + 2) * T + (r' + 1))) fun resp => ?_).mono
      hsum.le
    cases resp with
    | guess b => exact .pure b _
    | eval x st' =>
      exact (IsQueryBounded.query (a, k, (x, spec.prove k x))).bind fun out =>
        isQueryBounded_saltedVrfLoop spec isReal a k hB r' (x :: log)
          (some (st', (out, spec.prove k x)))
    | challenge xStar stStar =>
      have hTle : T ≤ (r' + 2) * T := Nat.le_mul_of_pos_left T (Nat.succ_pos _)
      exact (isQueryBounded_saltedVrfChallenge spec isReal a k hB log xStar stStar).mono (by omega)

/-- Query bound for `saltedVrfRealExp`. -/
public theorem isQueryBounded_saltedVrfRealExp
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype Out] [Nonempty Out] [DecidableEq X]
    {q T : ℕ} (spec : SaltedVRFSpec PK K X Proof)
    {B : SaltedVRFOnline Salt K X Out Proof State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedVrfRealExp spec q B).IsQueryBounded ((q + 2) * T + (q + 1)) := by
  unfold saltedVrfRealExp saltedVrfExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_saltedVrfLoop spec true a k hB q [] none

/-- Query bound for `saltedVrfIdealExp`. -/
public theorem isQueryBounded_saltedVrfIdealExp
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype Out] [Nonempty Out] [DecidableEq X]
    {q T : ℕ} (spec : SaltedVRFSpec PK K X Proof)
    {B : SaltedVRFOnline Salt K X Out Proof State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedVrfIdealExp spec q B).IsQueryBounded ((q + 2) * T + (q + 1)) := by
  unfold saltedVrfIdealExp saltedVrfExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_saltedVrfLoop spec false a k hB q [] none

end RunAndQueryBounds

end Cslib.Crypto.AIROM
