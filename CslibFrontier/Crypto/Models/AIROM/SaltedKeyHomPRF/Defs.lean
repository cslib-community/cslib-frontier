/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import Mathlib.Algebra.Module.ZMod
import CslibFrontier.Crypto.Game.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Salted Random-Oracle Key-Homomorphic PRFs: Definitions and Algebra

Defines the salted random-oracle Naor-Pinkas-Reingold / Boneh-Lewi-Montgomery-Raghunathan
key-homomorphic pseudorandom function `saltedKhPrf H a k x = k * H (a, x)` over an additive
`ZMod q`-module `G`, proves exact key-homomorphism, threshold linear-combination, and proxy
re-evaluation identities with minimal algebraic typeclasses, and defines single-key, related-key
(additive key offset), and multi-key (shared salt) adaptive `m`-evaluation-query PRF experiments,
`AI-ROM` games, and experiment query-count bounds.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf`: `k * H (a, x)`.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.SaltedKhPrfAction`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.SaltedKhPrfInput`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.SaltedKhPrfOnline`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.SaltedKhPrfAdversary`: single-key adaptive PRF interface.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfRealExperiment`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfIdealExperiment`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfRealGame`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfIdealGame`: single-key experiments and games.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.SaltedKhPrfRkAction`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.SaltedKhPrfRkOnline`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.SaltedKhPrfRkAdversary`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfRkRealExperiment`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfRkIdealExperiment`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfRkRealGame`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfRkIdealGame`: related-key interface and games.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.SaltedKhPrfMkAction`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.SaltedKhPrfMkOnline`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.SaltedKhPrfMkAdversary`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfMkRealExperiment`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfMkIdealExperiment`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfMkRealGame`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfMkIdealGame`: multi-key interface and games.

## Main results

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_add`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_zero`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_mul`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_sum`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_linearCombo`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_offset`: key-homomorphism over
  `[AddCommMonoid G] [Module (ZMod q) G]`.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_neg`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_sub`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_rekey`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrf_reencrypt`: key rotation and proxy re-encryption
  over `[AddCommGroup G] [Module (ZMod q) G]`.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfRealExperiment`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfIdealExperiment`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfRkRealExperiment`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfRkIdealExperiment`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfMkRealExperiment`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfMkIdealExperiment`: experiment query
  bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Construction and Exact Key-Homomorphism Algebra -/

/-- Salted random-oracle key-homomorphic PRF: `saltedKhPrf H a k x = k * H (a, x)`. -/
@[expose] public def saltedKhPrf {q : ℕ} {Salt X G : Type} [SMul (ZMod q) G]
    (H : Salt × X → G) (a : Salt) (k : ZMod q) (x : X) : G :=
  k • H (a, x)

section MonoidAlgebra

variable {q : ℕ} {Salt X G ι : Type} [AddCommMonoid G] [Module (ZMod q) G]

/-- Additive key homomorphism: `F_{k1 + k2}(a, x) = F_{k1}(a, x) + F_{k2}(a, x)`. -/
@[simp] public theorem saltedKhPrf_add (H : Salt × X → G) (a : Salt) (k₁ k₂ : ZMod q) (x : X) :
    saltedKhPrf H a (k₁ + k₂) x = saltedKhPrf H a k₁ x + saltedKhPrf H a k₂ x :=
  add_smul k₁ k₂ (H (a, x))

/-- Zero-key identity: `F_0(a, x) = 0`. -/
@[simp] public theorem saltedKhPrf_zero (H : Salt × X → G) (a : Salt) (x : X) :
    saltedKhPrf H a (0 : ZMod q) x = 0 :=
  zero_smul (ZMod q) (H (a, x))

/-- Multiplicative scalar action: `F_{c * k}(a, x) = c * F_k(a, x)`. -/
public theorem saltedKhPrf_mul (H : Salt × X → G) (a : Salt) (c k : ZMod q) (x : X) :
    saltedKhPrf H a (c * k) x = c • saltedKhPrf H a k x :=
  mul_smul c k (H (a, x))

/-- Additive offset identity used by related-key evaluation:
`F_{k + delta}(a, x) = F_k(a, x) + delta * H (a, x)`. -/
public theorem saltedKhPrf_offset (H : Salt × X → G) (a : Salt) (k δ : ZMod q) (x : X) :
    saltedKhPrf H a (k + δ) x = saltedKhPrf H a k x + δ • H (a, x) :=
  add_smul k δ (H (a, x))

/-- Finite-sum key homomorphism:
`sum i in s, F_{k i}(a, x) = F_{sum i in s, k i}(a, x)`. -/
public theorem saltedKhPrf_sum (H : Salt × X → G) (a : Salt) (s : Finset ι)
    (k : ι → ZMod q) (x : X) :
    ∑ i ∈ s, saltedKhPrf H a (k i) x = saltedKhPrf H a (∑ i ∈ s, k i) x := by
  simp [saltedKhPrf, Finset.sum_smul]

/-- Threshold / linear-combination key homomorphism:
`sum i in s, c i * F_{k i}(a, x) = F_{sum i in s, c i * k i}(a, x)`. -/
public theorem saltedKhPrf_linearCombo (H : Salt × X → G) (a : Salt) (s : Finset ι)
    (c k : ι → ZMod q) (x : X) :
    ∑ i ∈ s, c i • saltedKhPrf H a (k i) x = saltedKhPrf H a (∑ i ∈ s, c i * k i) x := by
  simp [saltedKhPrf, ← mul_smul, Finset.sum_smul]

end MonoidAlgebra

section GroupAlgebra

variable {q : ℕ} {Salt X G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Negated-key identity: `F_{-k}(a, x) = -F_k(a, x)`. -/
@[simp] public theorem saltedKhPrf_neg (H : Salt × X → G) (a : Salt) (k : ZMod q) (x : X) :
    saltedKhPrf H a (-k) x = -saltedKhPrf H a k x :=
  neg_smul k (H (a, x))

/-- Subtractive key homomorphism: `F_{k1 - k2}(a, x) = F_{k1}(a, x) - F_{k2}(a, x)`. -/
@[simp] public theorem saltedKhPrf_sub (H : Salt × X → G) (a : Salt) (k₁ k₂ : ZMod q) (x : X) :
    saltedKhPrf H a (k₁ - k₂) x = saltedKhPrf H a k₁ x - saltedKhPrf H a k₂ x :=
  sub_smul k₁ k₂ (H (a, x))

/-- Exact key-rotation / proxy re-evaluation identity: applying the re-keying token
`rk = k2 - k1` transforms `F_{k1}(a, x)` into `F_{k2}(a, x)`. -/
public theorem saltedKhPrf_rekey (H : Salt × X → G) (a : Salt) (k₁ k₂ : ZMod q) (x : X) :
    saltedKhPrf H a (k₂ - k₁) x + saltedKhPrf H a k₁ x = saltedKhPrf H a k₂ x := by
  rw [← saltedKhPrf_add, sub_add_cancel]

/-- Exact proxy re-encryption homomorphism (BLMR13): adding `F_{k2 - k1}(a, x)` to a masked
message `m + F_{k1}(a, x)` yields `m + F_{k2}(a, x)` without exposing `m`, `k1`, or `k2`. -/
public theorem saltedKhPrf_reencrypt (H : Salt × X → G) (a : Salt) (k₁ k₂ : ZMod q)
    (x : X) (m : G) :
    (m + saltedKhPrf H a k₁ x) + saltedKhPrf H a (k₂ - k₁) x = m + saltedKhPrf H a k₂ x := by
  rw [add_assoc, add_comm (saltedKhPrf H a k₁ x), saltedKhPrf_rekey]

end GroupAlgebra

/-! ### Single-Key Adaptive PRF Interface and Experiments -/

/-- One action returned by an adaptive single-key PRF adversary with private state `State`. -/
public inductive SaltedKhPrfAction (X State : Type) : Type
  /-- Request evaluation on `x`, continuing with state `st`. -/
  | eval (x : X) (st : State)
  /-- Output a final distinguishing bit `b`. -/
  | guess (b : Bool)

/-- Per-round input delivered to a single-key PRF adversary: salt `a` and optional previous
`(state, reply)` pair. -/
public abbrev SaltedKhPrfInput (Salt G State : Type) : Type :=
  Salt × Option (State × G)

/-- Online callback type for the single-key adaptive salted key-homomorphic PRF game. -/
public abbrev SaltedKhPrfOnline (Salt X G State : Type) : Type :=
  SaltedKhPrfInput Salt G State →
    ProbOracleComp (fun _ : Salt × X => G) (SaltedKhPrfAction X State)

/-- `(S, T)`-`AI-ROM` adversary type for the single-key salted key-homomorphic PRF game. -/
public abbrev SaltedKhPrfAdversary (Salt X G State : Type) (S : ℕ) : Type :=
  AIROMAdversary (Salt × X) G S (SaltedKhPrfInput Salt G State) (SaltedKhPrfAction X State)

/-- Real adaptive `rem`-evaluation-query loop for `saltedKhPrf H a k`. -/
@[expose] public def saltedKhPrfRealLoop {q : ℕ} {Salt X G State : Type} [SMul (ZMod q) G]
    (a : Salt) (k : ZMod q) (B : SaltedKhPrfOnline Salt X G State) :
    ℕ → Option (State × G) → ProbOracleComp (fun _ : Salt × X => G) Bool
  | 0, st => do
    match ← B (a, st) with
    | .guess b => pure b
    | .eval _ _ => pure false
  | rem' + 1, st => do
    match ← B (a, st) with
    | .guess b => pure b
    | .eval x st' => do
      let h ← ProbOracleComp.query (a, x)
      saltedKhPrfRealLoop a k B rem' (some (st', k • h))

/-- Table-driven adaptive `rem`-evaluation-query loop answering `eval x` with `f x`. Used for the
ideal PRF experiment (with uniform `f : X -> G`) and for DDH simulation (with rerandomized `t`). -/
@[expose] public def saltedKhPrfTableLoop {Salt X G State : Type}
    (a : Salt) (f : X → G) (B : SaltedKhPrfOnline Salt X G State) :
    ℕ → Option (State × G) → ProbOracleComp (fun _ : Salt × X => G) Bool
  | 0, st => do
    match ← B (a, st) with
    | .guess b => pure b
    | .eval _ _ => pure false
  | rem' + 1, st => do
    match ← B (a, st) with
    | .guess b => pure b
    | .eval x st' => saltedKhPrfTableLoop a f B rem' (some (st', f x))

section SingleExperiments

variable {q : ℕ} {Salt X G State : Type}
  [NeZero q] [Fintype Salt] [Nonempty Salt] [Nonempty G]

/-- Real adaptive `m`-evaluation-query experiment for `saltedKhPrf`. -/
@[expose] public noncomputable def saltedKhPrfRealExperiment [SMul (ZMod q) G]
    (m : ℕ) (B : SaltedKhPrfOnline Salt X G State) :
    ProbOracleComp (fun _ : Salt × X => G) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ ZMod q)
  saltedKhPrfRealLoop a k B m none

/-- Ideal adaptive `m`-evaluation-query experiment answering queries via a uniform `f : X -> G`. -/
@[expose] public noncomputable def saltedKhPrfIdealExperiment [Fintype X] [DecidableEq X]
    [Fintype G] (m : ℕ) (B : SaltedKhPrfOnline Salt X G State) :
    ProbOracleComp (fun _ : Salt × X => G) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let f ← ProbOracleComp.sample ($ᵗ (X → G))
  saltedKhPrfTableLoop a f B m none

/-- Real `AI-ROM` single-key adaptive PRF game. -/
@[expose] public noncomputable def saltedKhPrfRealGame [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [SMul (ZMod q) G] {S : ℕ} (m : ℕ)
    (A : SaltedKhPrfAdversary Salt X G State S) : Game :=
  airomGame (saltedKhPrfRealExperiment (q := q) m) A

/-- Ideal `AI-ROM` single-key adaptive PRF game. -/
@[expose] public noncomputable def saltedKhPrfIdealGame [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] {S : ℕ} (m : ℕ)
    (A : SaltedKhPrfAdversary Salt X G State S) : Game :=
  airomGame (saltedKhPrfIdealExperiment m) A

end SingleExperiments

/-! ### Related-Key Adaptive PRF Interface and Experiments -/

/-- Action returned by an adaptive related-key PRF adversary issuing additive offsets `delta`. -/
public inductive SaltedKhPrfRkAction (q : ℕ) (X State : Type) : Type
  /-- Request evaluation of `F_{k + offset}(a, x)`, continuing with state `st`. -/
  | eval (offset : ZMod q) (x : X) (st : State)
  /-- Output a final distinguishing bit `b`. -/
  | guess (b : Bool)

/-- Online callback type for the related-key salted key-homomorphic PRF game. -/
public abbrev SaltedKhPrfRkOnline (q : ℕ) (Salt X G State : Type) : Type :=
  SaltedKhPrfInput Salt G State →
    ProbOracleComp (fun _ : Salt × X => G) (SaltedKhPrfRkAction q X State)

/-- `(S, T)`-`AI-ROM` adversary type for the related-key salted key-homomorphic PRF game. -/
public abbrev SaltedKhPrfRkAdversary (q : ℕ) (Salt X G State : Type) (S : ℕ) : Type :=
  AIROMAdversary (Salt × X) G S (SaltedKhPrfInput Salt G State) (SaltedKhPrfRkAction q X State)

/-- Real adaptive related-key loop answering `eval delta x` with `(k + delta) * H (a, x)`. -/
@[expose] public def saltedKhPrfRkRealLoop {q : ℕ} {Salt X G State : Type}
    [AddCommMonoid G] [Module (ZMod q) G]
    (a : Salt) (k : ZMod q) (B : SaltedKhPrfRkOnline q Salt X G State) :
    ℕ → Option (State × G) → ProbOracleComp (fun _ : Salt × X => G) Bool
  | 0, st => do
    match ← B (a, st) with
    | .guess b => pure b
    | .eval _ _ _ => pure false
  | rem' + 1, st => do
    match ← B (a, st) with
    | .guess b => pure b
    | .eval δ x st' => do
      let h ← ProbOracleComp.query (a, x)
      saltedKhPrfRkRealLoop a k B rem' (some (st', (k + δ) • h))

/-- Ideal adaptive related-key loop answering `eval delta x` with `f x + delta * H (a, x)`. -/
@[expose] public def saltedKhPrfRkIdealLoop {q : ℕ} {Salt X G State : Type}
    [AddCommMonoid G] [Module (ZMod q) G]
    (a : Salt) (f : X → G) (B : SaltedKhPrfRkOnline q Salt X G State) :
    ℕ → Option (State × G) → ProbOracleComp (fun _ : Salt × X => G) Bool
  | 0, st => do
    match ← B (a, st) with
    | .guess b => pure b
    | .eval _ _ _ => pure false
  | rem' + 1, st => do
    match ← B (a, st) with
    | .guess b => pure b
    | .eval δ x st' => do
      let h ← ProbOracleComp.query (a, x)
      saltedKhPrfRkIdealLoop a f B rem' (some (st', f x + δ • h))

section RkExperiments

variable {q : ℕ} {Salt X G State : Type}
  [NeZero q] [Fintype Salt] [Nonempty Salt] [Nonempty G]
  [AddCommMonoid G] [Module (ZMod q) G]

/-- Real adaptive related-key `m`-evaluation-query experiment for `saltedKhPrf`. -/
@[expose] public noncomputable def saltedKhPrfRkRealExperiment
    (m : ℕ) (B : SaltedKhPrfRkOnline q Salt X G State) :
    ProbOracleComp (fun _ : Salt × X => G) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ ZMod q)
  saltedKhPrfRkRealLoop a k B m none

/-- Ideal adaptive related-key `m`-evaluation-query experiment for `saltedKhPrf`, answering
`eval delta x` with the homomorphically shifted value `f x + delta * H (a, x)` rather than
independent random functions per offset. -/
@[expose] public noncomputable def saltedKhPrfRkIdealExperiment [Fintype X] [DecidableEq X]
    [Fintype G] (m : ℕ) (B : SaltedKhPrfRkOnline q Salt X G State) :
    ProbOracleComp (fun _ : Salt × X => G) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let f ← ProbOracleComp.sample ($ᵗ (X → G))
  saltedKhPrfRkIdealLoop a f B m none

/-- Real `AI-ROM` related-key adaptive PRF game. -/
@[expose] public noncomputable def saltedKhPrfRkRealGame [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] {S : ℕ} (m : ℕ)
    (A : SaltedKhPrfRkAdversary q Salt X G State S) : Game :=
  airomGame (saltedKhPrfRkRealExperiment m) A

/-- Ideal `AI-ROM` related-key adaptive PRF game (the ideal oracle returns
`f x + delta * H (a, x)` to reflect the unavoidable key homomorphism, not independent random
functions per key offset). -/
@[expose] public noncomputable def saltedKhPrfRkIdealGame [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] {S : ℕ} (m : ℕ)
    (A : SaltedKhPrfRkAdversary q Salt X G State S) : Game :=
  airomGame (saltedKhPrfRkIdealExperiment m) A

end RkExperiments

/-! ### Multi-Key (Shared-Salt) Adaptive PRF Interface and Experiments -/

/-- One action returned by an adaptive `nKeys`-key PRF adversary sharing a single public salt. -/
public inductive SaltedKhPrfMkAction (nKeys : ℕ) (X State : Type) : Type
  /-- Request evaluation under key index `idx` on input `x`, continuing with state `st`. -/
  | eval (idx : Fin nKeys) (x : X) (st : State)
  /-- Output a final distinguishing bit `b`. -/
  | guess (b : Bool)

/-- Online callback type for the shared-salt `nKeys`-key salted key-homomorphic PRF game. -/
public abbrev SaltedKhPrfMkOnline (nKeys : ℕ) (Salt X G State : Type) : Type :=
  SaltedKhPrfInput Salt G State →
    ProbOracleComp (fun _ : Salt × X => G) (SaltedKhPrfMkAction nKeys X State)

/-- `(S, T)`-`AI-ROM` adversary type for the shared-salt `nKeys`-key PRF game. -/
public abbrev SaltedKhPrfMkAdversary (nKeys : ℕ) (Salt X G State : Type) (S : ℕ) : Type :=
  AIROMAdversary (Salt × X) G S (SaltedKhPrfInput Salt G State) (SaltedKhPrfMkAction nKeys X State)

/-- Shared hybrid loop for `nKeys`-key salted key-homomorphic PRF: keys `i < j` return `f i x`,
keys `i >= j` return `k i * H (a, x)`. At `j = 0` this is the real multi-key game; at `j = nKeys`
this is the ideal multi-key game. -/
@[expose] public def saltedKhPrfMkHybridLoop {q nKeys : ℕ} {Salt X G State : Type}
    [SMul (ZMod q) G] (j : ℕ) (a : Salt) (k : Fin nKeys → ZMod q) (f : Fin nKeys → X → G)
    (B : SaltedKhPrfMkOnline nKeys Salt X G State) :
    ℕ → Option (State × G) → ProbOracleComp (fun _ : Salt × X => G) Bool
  | 0, st => do
    match ← B (a, st) with
    | .guess b => pure b
    | .eval _ _ _ => pure false
  | rem' + 1, st => do
    match ← B (a, st) with
    | .guess b => pure b
    | .eval i x st' =>
      if i.val < j then saltedKhPrfMkHybridLoop j a k f B rem' (some (st', f i x))
      else do
        let h ← ProbOracleComp.query (a, x)
        saltedKhPrfMkHybridLoop j a k f B rem' (some (st', k i • h))

section MkExperiments

variable {q nKeys : ℕ} {Salt X G State : Type}
  [NeZero q] [Fintype Salt] [Nonempty Salt] [Nonempty G]

/-- Real adaptive shared-salt `nKeys`-key `m`-evaluation-query PRF experiment (`j = 0`). -/
@[expose] public noncomputable def saltedKhPrfMkRealExperiment [SMul (ZMod q) G]
    (m : ℕ) (B : SaltedKhPrfMkOnline nKeys Salt X G State) :
    ProbOracleComp (fun _ : Salt × X => G) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ (Fin nKeys → ZMod q))
  saltedKhPrfMkHybridLoop 0 a k (fun _ _ => Classical.arbitrary G) B m none

/-- Ideal adaptive shared-salt `nKeys`-key `m`-evaluation-query PRF experiment (`j = nKeys`). -/
@[expose] public noncomputable def saltedKhPrfMkIdealExperiment [Fintype X] [DecidableEq X]
    [Fintype G] [SMul (ZMod q) G] (m : ℕ) (B : SaltedKhPrfMkOnline nKeys Salt X G State) :
    ProbOracleComp (fun _ : Salt × X => G) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let f ← ProbOracleComp.sample ($ᵗ (Fin nKeys → X → G))
  saltedKhPrfMkHybridLoop (q := q) nKeys a (fun _ => 0) f B m none

/-- Real `AI-ROM` shared-salt `nKeys`-key adaptive PRF game. -/
@[expose] public noncomputable def saltedKhPrfMkRealGame [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [SMul (ZMod q) G] {S : ℕ} (m : ℕ)
    (A : SaltedKhPrfMkAdversary nKeys Salt X G State S) : Game :=
  airomGame (saltedKhPrfMkRealExperiment (q := q) m) A

/-- Ideal `AI-ROM` shared-salt `nKeys`-key adaptive PRF game. -/
@[expose] public noncomputable def saltedKhPrfMkIdealGame [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [SMul (ZMod q) G] {S : ℕ} (m : ℕ)
    (A : SaltedKhPrfMkAdversary nKeys Salt X G State S) : Game :=
  airomGame (saltedKhPrfMkIdealExperiment (q := q) m) A

end MkExperiments

/-! ### Internal Shared Helpers -/

namespace Internal

/-- Structural query-count induction for `rem`-step adaptive oracle loops. -/
public theorem isQueryBounded_bind_natLoop {D : Type} {R : D → Type} {S Resp α : Type}
    (L : ℕ → S → ProbOracleComp R α) (B : S → ProbOracleComp R Resp)
    (T step : ℕ) (hB : ∀ s, (B s).IsQueryBounded T)
    (h0 : ∀ s, ∃ g : Resp → ProbOracleComp R α, L 0 s = B s >>= g ∧ ∀ x, (g x).IsQueryBounded 0)
    (hsucc : ∀ r s, (∀ s', (L r s').IsQueryBounded ((r + 1) * T + r * step)) →
      ∃ g : Resp → ProbOracleComp R α,
        L (r + 1) s = B s >>= g ∧
          ∀ x, (g x).IsQueryBounded (step + ((r + 1) * T + r * step))) :
    ∀ r s, (L r s).IsQueryBounded ((r + 1) * T + r * step)
  | 0, s => by
    obtain ⟨g, hL, hg⟩ := h0 s
    rw [hL]
    simpa using (hB s).bind hg
  | r' + 1, s => by
    obtain ⟨g, hL, hg⟩ := hsucc r' s
      (isQueryBounded_bind_natLoop L B T step hB h0 hsucc r')
    rw [hL]
    exact ((hB s).bind hg).mono (le_of_eq (by ring))

/-- Commute two initial uniform samples past `evalAgainstOracle`'s oracle draw. -/
public theorem bfromGame_sample2_comm {D R S K : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] [Fintype S] [Nonempty S] [Fintype K] [Nonempty K] {P : ℕ}
    (O : BitFixingOracle D R P) (body : S → K → ProbOracleComp (fun _ : D => R) Bool) :
    evalAgainstOracle O.toPMF (do
      let a ← ProbOracleComp.sample ($ᵗ S)
      let k ← ProbOracleComp.sample ($ᵗ K)
      body a k) =
    (PMF.uniformOfFintype S).bind fun a => O.toPMF.bind fun H =>
      (PMF.uniformOfFintype K).bind fun k =>
        ProbComp.eval ((body a k).run fun p => pure (H p)) := by
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  exact PMF.bind_comm _ _ _

/-- Average a pointwise real advantage bound over a finite `PMF`. -/
public theorem coe_advantage_bind_le_sum {ι : Type} [Fintype ι] (μ : PMF ι) (f g : ι → Game)
    (e : ι → ℝ) (he : ∀ i, 0 ≤ e i) (hpt : ∀ i, (Game.advantage (f i) (g i) : ℝ) ≤ e i) :
    (Game.advantage (μ.bind f) (μ.bind g) : ℝ) ≤ ∑ i, (μ i).toReal * e i := by
  have havg := Game.coe_advantage_bind_le_affine_tsum μ f g (b := 0) (c := 1)
    (err := fun i => ENNReal.ofReal (e i)) fun i _ => by
      simp only [zero_add, one_mul, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hpt i)
  have hfin : ∑ i, μ i * ENNReal.ofReal (e i) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top
  have hr := ENNReal.toReal_mono (by simpa [tsum_fintype] using hfin) havg
  simp only [ENNReal.coe_toReal, zero_add, one_mul, tsum_fintype] at hr
  rw [ENNReal.toReal_sum fun _ _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top] at hr
  exact hr.trans_eq (Finset.sum_congr rfl fun i _ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (he i)])

/-- Average a salt-indexed `BF-ROM` advantage bound outside `bad := O.fixed.image Prod.fst`. -/
public theorem bfrom_salt_avg_le {Salt D G : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] {P : ℕ}
    (O : BitFixingOracle (Salt × D) G P) (rA iA : Salt → Game)
    (e : Salt → ℝ) (he : ∀ a, 0 ≤ e a)
    (ha : ∀ a ∉ O.fixed.image Prod.fst, (Game.advantage (rA a) (iA a) : ℝ) ≤ e a) :
    (Game.advantage ((PMF.uniformOfFintype Salt).bind rA)
      ((PMF.uniformOfFintype Salt).bind iA) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ * e a := by
  let bad : Finset Salt := O.fixed.image Prod.fst
  have havg := coe_advantage_bind_le_sum (PMF.uniformOfFintype Salt) rA iA
    (fun a => if a ∈ bad then (1 : ℝ) else e a) (fun a => by split_ifs <;> [norm_num; exact he a])
    fun a => by
      by_cases h : a ∈ bad
      · simpa [h] using NNReal.coe_le_one.mpr (Game.advantage_le_one (rA a) (iA a))
      · simpa [h] using ha a h
  have hbad : (bad.card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le
  refine havg.trans ?_
  calc ∑ a : Salt, (PMF.uniformOfFintype Salt a).toReal * (if a ∈ bad then (1 : ℝ) else e a)
      ≤ ∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ * ((if a ∈ bad then (1 : ℝ) else 0) + e a) :=
        Finset.sum_le_sum fun a _ => by
          rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          split_ifs <;> linarith [he a]
    _ = (bad.card : ℝ) / (Fintype.card Salt : ℝ) +
          ∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ * e a := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
          Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_eq_div]
    _ ≤ _ := by gcongr

end Internal

/-! ### Query-Count Bounds -/

section QueryBounds

variable {q nKeys : ℕ} {Salt X G State : Type}

private theorem isQueryBounded_saltedKhPrfRealLoop [SMul (ZMod q) G] {T : ℕ}
    (a : Salt) (k : ZMod q) {B : SaltedKhPrfOnline Salt X G State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (st : Option (State × G)),
      (saltedKhPrfRealLoop a k B rem st).IsQueryBounded ((rem + 1) * T + rem) := by
  simpa using Internal.isQueryBounded_bind_natLoop (saltedKhPrfRealLoop a k B)
    (fun st => B (a, st)) T 1 (fun st => hB (a, st))
    (fun st => ⟨_, rfl, fun resp => by cases resp <;> exact .pure _ 0⟩)
    (fun r st ih => ⟨_, rfl, fun resp => by
      cases resp with
      | guess _ => exact .pure _ _
      | eval x st' => exact (IsQueryBounded.query (a, x)).bind fun h => ih (some (st', k • h))⟩)

private theorem isQueryBounded_saltedKhPrfTableLoop {T : ℕ}
    (a : Salt) (f : X → G) {B : SaltedKhPrfOnline Salt X G State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (st : Option (State × G)),
      (saltedKhPrfTableLoop a f B rem st).IsQueryBounded ((rem + 1) * T) := by
  simpa using Internal.isQueryBounded_bind_natLoop (saltedKhPrfTableLoop a f B)
    (fun st => B (a, st)) T 0 (fun st => hB (a, st))
    (fun st => ⟨_, rfl, fun resp => by cases resp <;> exact .pure _ 0⟩)
    (fun r st ih => ⟨_, rfl, fun resp => by
      cases resp with
      | guess _ => exact .pure _ _
      | eval x st' => simpa using ih (some (st', f x))⟩)

private theorem isQueryBounded_saltedKhPrfRkRealLoop [AddCommMonoid G] [Module (ZMod q) G] {T : ℕ}
    (a : Salt) (k : ZMod q) {B : SaltedKhPrfRkOnline q Salt X G State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (st : Option (State × G)),
      (saltedKhPrfRkRealLoop a k B rem st).IsQueryBounded ((rem + 1) * T + rem) := by
  simpa using Internal.isQueryBounded_bind_natLoop (saltedKhPrfRkRealLoop a k B)
    (fun st => B (a, st)) T 1 (fun st => hB (a, st))
    (fun st => ⟨_, rfl, fun resp => by cases resp <;> exact .pure _ 0⟩)
    (fun r st ih => ⟨_, rfl, fun resp => by
      cases resp with
      | guess _ => exact .pure _ _
      | eval δ x st' =>
        exact (IsQueryBounded.query (a, x)).bind fun h => ih (some (st', (k + δ) • h))⟩)

private theorem isQueryBounded_saltedKhPrfRkIdealLoop [AddCommMonoid G] [Module (ZMod q) G] {T : ℕ}
    (a : Salt) (f : X → G) {B : SaltedKhPrfRkOnline q Salt X G State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (st : Option (State × G)),
      (saltedKhPrfRkIdealLoop a f B rem st).IsQueryBounded ((rem + 1) * T + rem) := by
  simpa using Internal.isQueryBounded_bind_natLoop (saltedKhPrfRkIdealLoop a f B)
    (fun st => B (a, st)) T 1 (fun st => hB (a, st))
    (fun st => ⟨_, rfl, fun resp => by cases resp <;> exact .pure _ 0⟩)
    (fun r st ih => ⟨_, rfl, fun resp => by
      cases resp with
      | guess _ => exact .pure _ _
      | eval δ x st' =>
        exact (IsQueryBounded.query (a, x)).bind fun h => ih (some (st', f x + δ • h))⟩)

private theorem isQueryBounded_saltedKhPrfMkHybridLoop [SMul (ZMod q) G] {T : ℕ}
    (j : ℕ) (a : Salt) (k : Fin nKeys → ZMod q) (f : Fin nKeys → X → G)
    {B : SaltedKhPrfMkOnline nKeys Salt X G State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (st : Option (State × G)),
      (saltedKhPrfMkHybridLoop j a k f B rem st).IsQueryBounded ((rem + 1) * T + rem) := by
  simpa using Internal.isQueryBounded_bind_natLoop (saltedKhPrfMkHybridLoop j a k f B)
    (fun st => B (a, st)) T 1 (fun st => hB (a, st))
    (fun st => ⟨_, rfl, fun resp => by cases resp <;> exact .pure _ 0⟩)
    (fun r st ih => ⟨_, rfl, fun resp => by
      cases resp with
      | guess _ => exact .pure _ _
      | eval i x st' =>
        dsimp only
        split_ifs
        · exact (ih _).mono (Nat.le_add_left _ _)
        · exact (IsQueryBounded.query (a, x)).bind fun h => ih (some (st', k i • h))⟩)

/-- Query bound for `saltedKhPrfRealExperiment`: `(m + 1) * T + m` queries. -/
public theorem isQueryBounded_saltedKhPrfRealExperiment
    [NeZero q] [Fintype Salt] [Nonempty Salt]
    [SMul (ZMod q) G] {m T : ℕ} {B : SaltedKhPrfOnline Salt X G State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKhPrfRealExperiment (q := q) m B).IsQueryBounded ((m + 1) * T + m) := by
  unfold saltedKhPrfRealExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun k =>
      isQueryBounded_saltedKhPrfRealLoop a k hB m none).mono (by omega)

/-- Query bound for `saltedKhPrfIdealExperiment`: `(m + 1) * T` queries. -/
public theorem isQueryBounded_saltedKhPrfIdealExperiment
    [Fintype Salt] [Nonempty Salt] [Fintype X] [DecidableEq X]
    [Fintype G] [Nonempty G] {m T : ℕ} {B : SaltedKhPrfOnline Salt X G State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKhPrfIdealExperiment m B).IsQueryBounded ((m + 1) * T) := by
  unfold saltedKhPrfIdealExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (X → G))).bind fun f =>
      isQueryBounded_saltedKhPrfTableLoop a f hB m none).mono (by omega)

/-- Query bound for `saltedKhPrfRkRealExperiment`: `(m + 1) * T + m` queries. -/
public theorem isQueryBounded_saltedKhPrfRkRealExperiment
    [NeZero q] [Fintype Salt] [Nonempty Salt]
    [AddCommMonoid G] [Module (ZMod q) G] {m T : ℕ}
    {B : SaltedKhPrfRkOnline q Salt X G State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKhPrfRkRealExperiment m B).IsQueryBounded ((m + 1) * T + m) := by
  unfold saltedKhPrfRkRealExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun k =>
      isQueryBounded_saltedKhPrfRkRealLoop a k hB m none).mono (by omega)

/-- Query bound for `saltedKhPrfRkIdealExperiment`: `(m + 1) * T + m` queries. -/
public theorem isQueryBounded_saltedKhPrfRkIdealExperiment
    [Fintype Salt] [Nonempty Salt] [Fintype X] [DecidableEq X]
    [Fintype G] [Nonempty G] [AddCommMonoid G] [Module (ZMod q) G] {m T : ℕ}
    {B : SaltedKhPrfRkOnline q Salt X G State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKhPrfRkIdealExperiment m B).IsQueryBounded ((m + 1) * T + m) := by
  unfold saltedKhPrfRkIdealExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (X → G))).bind fun f =>
      isQueryBounded_saltedKhPrfRkIdealLoop a f hB m none).mono (by omega)

/-- Query bound for `saltedKhPrfMkRealExperiment`: `(m + 1) * T + m` queries. -/
public theorem isQueryBounded_saltedKhPrfMkRealExperiment
    [NeZero q] [Fintype Salt] [Nonempty Salt] [Nonempty G]
    [SMul (ZMod q) G] {m T : ℕ} {B : SaltedKhPrfMkOnline nKeys Salt X G State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKhPrfMkRealExperiment (q := q) m B).IsQueryBounded ((m + 1) * T + m) := by
  unfold saltedKhPrfMkRealExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Fin nKeys → ZMod q))).bind fun k =>
      isQueryBounded_saltedKhPrfMkHybridLoop 0 a k _ hB m none).mono (by omega)

/-- Query bound for `saltedKhPrfMkIdealExperiment`: `(m + 1) * T` queries. -/
public theorem isQueryBounded_saltedKhPrfMkIdealExperiment
    [Fintype Salt] [Nonempty Salt] [Fintype X] [DecidableEq X]
    [Fintype G] [Nonempty G] [SMul (ZMod q) G] {m T : ℕ}
    {B : SaltedKhPrfMkOnline nKeys Salt X G State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKhPrfMkIdealExperiment (q := q) m B).IsQueryBounded ((m + 1) * T) := by
  have hlast : ∀ (a : Salt) (f : Fin nKeys → X → G) (rem : ℕ) (st : Option (State × G)),
      (saltedKhPrfMkHybridLoop (q := q) nKeys a (fun _ => 0) f B rem st).IsQueryBounded
        ((rem + 1) * T) := fun a f => by
    simpa using Internal.isQueryBounded_bind_natLoop
      (saltedKhPrfMkHybridLoop (q := q) nKeys a (fun _ => 0) f B)
      (fun st => B (a, st)) T 0 (fun st => hB (a, st))
      (fun st => ⟨_, rfl, fun resp => by cases resp <;> exact .pure _ 0⟩)
      (fun r st ih => ⟨_, rfl, fun resp => by
        cases resp with
        | guess _ => exact .pure _ _
        | eval i x st' => simpa [i.isLt] using ih (some (st', f i x))⟩)
  unfold saltedKhPrfMkIdealExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Fin nKeys → X → G))).bind fun f =>
      hlast a f m none).mono (by omega)

end QueryBounds

/-! ### Closed Experiment Non-Vacuity Witnesses -/

private example :
    let B : SaltedKhPrfOnline Unit Bool (ZMod 17) Unit := fun _ => pure (.guess true)
    let BRk : SaltedKhPrfRkOnline 17 Unit Bool (ZMod 17) Unit := fun _ => pure (.guess true)
    let BMk : SaltedKhPrfMkOnline 2 Unit Bool (ZMod 17) Unit := fun _ => pure (.guess true)
    Game.succProbability (ProbComp.eval
      ((saltedKhPrfRealExperiment (q := 17) 1 B).run fun _ => pure 0)) = 1 ∧
    Game.succProbability (ProbComp.eval
      ((saltedKhPrfIdealExperiment 1 B).run fun _ => pure 0)) = 1 ∧
    Game.succProbability (ProbComp.eval
      ((saltedKhPrfRkRealExperiment 1 BRk).run fun _ => pure 0)) = 1 ∧
    Game.succProbability (ProbComp.eval
      ((saltedKhPrfRkIdealExperiment 1 BRk).run fun _ => pure 0)) = 1 ∧
    Game.succProbability (ProbComp.eval
      ((saltedKhPrfMkRealExperiment (q := 17) 1 BMk).run fun _ => pure 0)) = 1 ∧
    Game.succProbability (ProbComp.eval
      ((saltedKhPrfMkIdealExperiment (q := 17) 1 BMk).run fun _ => pure 0)) = 1 := by
  intro B BRk BMk
  simp only [saltedKhPrfRealExperiment, saltedKhPrfIdealExperiment, saltedKhPrfRkRealExperiment,
    saltedKhPrfRkIdealExperiment, saltedKhPrfMkRealExperiment, saltedKhPrfMkIdealExperiment,
    saltedKhPrfRealLoop, saltedKhPrfTableLoop, saltedKhPrfRkRealLoop, saltedKhPrfRkIdealLoop,
    saltedKhPrfMkHybridLoop, B, BRk, BMk, run_bind, run_sample, run_pure, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const, Game.succProbability, PMF.pure_apply,
    ↓reduceIte, ENNReal.toNNReal_one, and_self]

end Cslib.Crypto.AIROM.SaltedKeyHomPRF
