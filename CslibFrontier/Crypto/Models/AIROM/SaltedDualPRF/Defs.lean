/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.AdaptivePRF
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount

/-!
# Salted Random-Oracle Dual-PRF and Key Combiner Definitions

This module defines the salted random-oracle dual pseudorandom function (dual-PRF)

```
saltedDualPrf H a k1 k2 = H (a, k1, k2)
```

over `H : Salt x K1 x K2 -> Out`, together with a domain-separated two-stage dual-PRF key combiner
(modeling Bellare / Aviram-Dowling-Komargodski-Paterson-Ronen-Yogev / TLS 1.3 HKDF-Extract style
key combination)

```
saltedDomSepCombine H a ctx k1 k2 = H (a, Sum.inr (H (a, Sum.inl (k1, k2)), ctx))
```

over `H : Salt x ((K1 x K2) + (Out x Ctx)) -> Out`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedDualPRF.DualPrfDomain`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.saltedDualPrf`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.saltedDualPrfM`: domain and pure/oracle evaluation of
  `H (a, k1, k2)`.
* `Cslib.Crypto.AIROM.SaltedDualPRF.dualPrfSwapEquiv`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.dualPrfSwapOnline`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.dualPrfSwapAdversary`: key-swap equivalence and query-preserving
  adversary reduction from right-key games to left-key games.
* `Cslib.Crypto.AIROM.SaltedDualPRF.saltedDualPrfLeftRealExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.saltedDualPrfLeftRandExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.saltedDualPrfLeftRealGame`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.saltedDualPrfLeftRandGame`: adaptive left-key PRF experiments
  and `AI-ROM` games (reusing `AdaptivePRF.saltedPrfLoop`).
* `Cslib.Crypto.AIROM.SaltedDualPRF.saltedDualPrfRightRealExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.saltedDualPrfRightRandExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.saltedDualPrfRightRealGame`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.saltedDualPrfRightRandGame`: adaptive right-key PRF experiments
  and `AI-ROM` games.
* `Cslib.Crypto.AIROM.SaltedDualPRF.dualPrfCombineLeftRealExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.dualPrfCombineLeftIdealExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.dualPrfCombineLeftRealGame`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.dualPrfCombineLeftIdealGame`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.dualPrfCombineRightRealExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.dualPrfCombineRightIdealExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.dualPrfCombineRightRealGame`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.dualPrfCombineRightIdealGame`: two-phase adaptive
  key-combiner IND$ experiments and `AI-ROM` games for `saltedDualPrf`.
* `Cslib.Crypto.AIROM.SaltedDualPRF.DualPrfCombineDomain`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.saltedDomSepCombine`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.saltedDomSepCombineM`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.domSepCombineSwapEquiv`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.domSepCombineSwapOnline`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.domSepCombineSwapAdversary`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.domSepCombineLeftRealExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.domSepCombineLeftIdealExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.domSepCombineLeftRealGame`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.domSepCombineLeftIdealGame`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.domSepCombineRightRealExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.domSepCombineRightIdealExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.domSepCombineRightRealGame`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.domSepCombineRightIdealGame`: domain-separated two-stage
  key combiner, key-swap reduction, and IND$ experiments and games.

## Main results

* `Cslib.Crypto.AIROM.SaltedDualPRF.isQueryBounded_saltedDualPrfLeftRealExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.isQueryBounded_saltedDualPrfLeftRandExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.isQueryBounded_saltedDualPrfRightRealExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.isQueryBounded_saltedDualPrfRightRandExp`: adaptive PRF query
  bounds.
* `Cslib.Crypto.AIROM.SaltedDualPRF.isQueryBounded_dualPrfCombineLeftRealExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.isQueryBounded_dualPrfCombineLeftIdealExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.isQueryBounded_dualPrfCombineRightRealExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.isQueryBounded_dualPrfCombineRightIdealExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.isQueryBounded_domSepCombineLeftRealExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.isQueryBounded_domSepCombineLeftIdealExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.isQueryBounded_domSepCombineRightRealExp`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.isQueryBounded_domSepCombineRightIdealExp`: combiner query
  bounds.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedDualPRF

open Cslib.ProbOracleComp
open scoped Probability

variable {Salt K1 K2 Out Ctx State : Type}

/-! ### Salted Random-Oracle Dual-PRF -/

/-- Domain of the salted dual-PRF random oracle `H : Salt x K1 x K2 -> Out`. -/
abbrev DualPrfDomain (Salt K1 K2 : Type) : Type := Salt × K1 × K2

/-- Pure evaluation of the salted random-oracle dual-PRF: `H (a, k1, k2)`. -/
@[expose] def saltedDualPrf (H : DualPrfDomain Salt K1 K2 → Out)
    (a : Salt) (k1 : K1) (k2 : K2) : Out :=
  H (a, k1, k2)

/-- Single-query oracle program evaluating `saltedDualPrf H a k1 k2`. -/
@[expose] noncomputable def saltedDualPrfM (a : Salt) (k1 : K1) (k2 : K2) :
    ProbOracleComp (fun _ : DualPrfDomain Salt K1 K2 => Out) Out :=
  ProbOracleComp.query (a, k1, k2)

/-- Swap the two key coordinates of `DualPrfDomain`. -/
@[expose] def dualPrfSwapEquiv : DualPrfDomain Salt K2 K1 ≃ DualPrfDomain Salt K1 K2 where
  toFun | (a, k2, k1) => (a, k1, k2)
  invFun | (a, k1, k2) => (a, k2, k1)
  left_inv | (_, _, _) => rfl
  right_inv | (_, _, _) => rfl

/-- Translate an online algorithm from domain `D` to domain `D'` along an equivalence
`e : D' <~> D`, preserving the number of oracle queries. -/
@[expose] noncomputable def reindexOnline {D D' R γ α : Type} (e : D' ≃ D)
    (B : γ → ProbOracleComp (fun _ : D => R) α) (c : γ) :
    ProbOracleComp (fun _ : D' => R) α :=
  ProbOracleComp.simulate (fun q => ProbOracleComp.query (e.symm q)) (B c)

/-- Translate an `AI-ROM` adversary from domain `D` to domain `D'` along an equivalence
`e : D' <~> D`. -/
@[expose] noncomputable def reindexAdversary {D D' R γ α : Type} {S : ℕ} (e : D' ≃ D)
    (A : AIROMAdversary D R S γ α) : AIROMAdversary D' R S γ α where
  preprocess H' := A.preprocess (fun q => H' (e.symm q))
  online σ := reindexOnline e (A.online σ)

/-- Key-swapped online algorithm translating right-key dual-PRF queries to left-key queries. -/
@[expose] noncomputable def dualPrfSwapOnline {γ α : Type}
    (B : γ → ProbOracleComp (fun _ : DualPrfDomain Salt K1 K2 => Out) α) :
    γ → ProbOracleComp (fun _ : DualPrfDomain Salt K2 K1 => Out) α :=
  reindexOnline dualPrfSwapEquiv B

/-- Key-swapped `AI-ROM` adversary translating right-key dual-PRF games to left-key games. -/
@[expose] noncomputable def dualPrfSwapAdversary {S : ℕ} {γ α : Type}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S γ α) :
    AIROMAdversary (DualPrfDomain Salt K2 K1) Out S γ α :=
  reindexAdversary dualPrfSwapEquiv A

/-! ### Adaptive Left-Key and Right-Key PRF Experiments and Games -/

/-- Type of an online adaptive PRF distinguisher against `saltedDualPrf` with input type `X`. -/
abbrev PrfOnline (Salt K1 K2 X Out State : Type) : Type :=
  Salt × Option (State × Out) →
    ProbOracleComp (fun _ : DualPrfDomain Salt K1 K2 => Out) ((X × State) ⊕ Bool)

section PrfExperiments

variable [Fintype Salt] [Nonempty Salt]

/-- Real `q`-query left-key adaptive PRF experiment: sample uniform `a` and secret `k1`, and let
`B` adaptively query `x |-> saltedDualPrf H a k1 x`. -/
@[expose] noncomputable def saltedDualPrfLeftRealExp [Fintype K1] [Nonempty K1] (q : ℕ)
    (B : PrfOnline Salt K1 K2 K2 Out State) :
    ProbOracleComp (fun _ : DualPrfDomain Salt K1 K2 => Out) Bool :=
  AdaptivePRF.saltedPrfRealExperiment saltedDualPrfM q B

/-- Ideal `q`-query left-key adaptive PRF experiment: sample uniform `a` and random function
`rf : K2 -> Out`, and let `B` adaptively query `rf`. -/
@[expose] noncomputable def saltedDualPrfLeftRandExp [Fintype K2] [DecidableEq K2]
    [Fintype Out] [Nonempty Out] (q : ℕ)
    (B : PrfOnline Salt K1 K2 K2 Out State) :
    ProbOracleComp (fun _ : DualPrfDomain Salt K1 K2 => Out) Bool :=
  AdaptivePRF.saltedPrfRandExperiment q B

/-- Real `q`-query right-key adaptive PRF experiment: sample uniform `a` and secret `k2`, and let
`B` adaptively query `x |-> saltedDualPrf H a x k2`. -/
@[expose] noncomputable def saltedDualPrfRightRealExp [Fintype K2] [Nonempty K2] (q : ℕ)
    (B : PrfOnline Salt K1 K2 K1 Out State) :
    ProbOracleComp (fun _ : DualPrfDomain Salt K1 K2 => Out) Bool :=
  AdaptivePRF.saltedPrfRealExperiment (fun a k2 x => saltedDualPrfM a x k2) q B

/-- Ideal `q`-query right-key adaptive PRF experiment: sample uniform `a` and random function
`rf : K1 -> Out`, and let `B` adaptively query `rf`. -/
@[expose] noncomputable def saltedDualPrfRightRandExp [Fintype K1] [DecidableEq K1]
    [Fintype Out] [Nonempty Out] (q : ℕ)
    (B : PrfOnline Salt K1 K2 K1 Out State) :
    ProbOracleComp (fun _ : DualPrfDomain Salt K1 K2 => Out) Bool :=
  AdaptivePRF.saltedPrfRandExperiment q B

section PrfGames

variable [DecidableEq Salt] [Fintype K1] [Nonempty K1] [DecidableEq K1]
  [Fintype K2] [Nonempty K2] [DecidableEq K2] [Fintype Out] [Nonempty Out]

/-- `AI-ROM` real left-key adaptive PRF game. -/
@[expose] noncomputable def saltedDualPrfLeftRealGame {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K2 × State) ⊕ Bool)) : Game :=
  airomGame (saltedDualPrfLeftRealExp q) A

/-- `AI-ROM` ideal left-key adaptive PRF game. -/
@[expose] noncomputable def saltedDualPrfLeftRandGame {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K2 × State) ⊕ Bool)) : Game :=
  airomGame (saltedDualPrfLeftRandExp q) A

/-- `AI-ROM` real right-key adaptive PRF game. -/
@[expose] noncomputable def saltedDualPrfRightRealGame {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K1 × State) ⊕ Bool)) : Game :=
  airomGame (saltedDualPrfRightRealExp q) A

/-- `AI-ROM` ideal right-key adaptive PRF game. -/
@[expose] noncomputable def saltedDualPrfRightRandGame {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K1 × State) ⊕ Bool)) : Game :=
  airomGame (saltedDualPrfRightRandExp q) A

end PrfGames

end PrfExperiments

/-! ### Robust Key-Combiner IND$ Experiments and Games for `saltedDualPrf` -/

section CombineExperiments

variable [Fintype Salt] [Nonempty Salt]

/-- Shared two-phase adaptive key-combiner interaction: run `B (a, none)`, evaluate `eval` on the
chosen input (or abort with `Sum.inr b`), then run `B (a, some (st, y))`. -/
@[expose] noncomputable def twoPhaseProg {D R X : Type} (a : Salt)
    (eval : X → ProbOracleComp (fun _ : D => R) R)
    (B : Salt × Option (State × R) → ProbOracleComp (fun _ : D => R) ((X × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : D => R) Bool :=
  B (a, none) >>= fun
    | Sum.inr b => pure b
    | Sum.inl (x, st) =>
      eval x >>= fun y =>
        B (a, some (st, y)) >>= fun
          | Sum.inr b => pure b
          | Sum.inl _ => pure false

/-- Real left-honest key-combiner IND$ experiment: adversary adaptively picks `k2` after seeing
`a` and querying `H`, receives `y = saltedDualPrf H a k1 k2` for secret uniform `k1`, and
distinguishes `y` from uniform. -/
@[expose] noncomputable def dualPrfCombineLeftRealExp [Fintype K1] [Nonempty K1]
    (B : PrfOnline Salt K1 K2 K2 Out State) :
    ProbOracleComp (fun _ : DualPrfDomain Salt K1 K2 => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k1 ← ProbOracleComp.sample ($ᵗ K1)
  twoPhaseProg a (saltedDualPrfM a k1) B

/-- Ideal left-honest key-combiner IND$ experiment: adversary receives a fresh uniform `y : Out`.
-/
@[expose] noncomputable def dualPrfCombineLeftIdealExp [Fintype Out] [Nonempty Out]
    (B : PrfOnline Salt K1 K2 K2 Out State) :
    ProbOracleComp (fun _ : DualPrfDomain Salt K1 K2 => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  twoPhaseProg a (fun _ => ProbOracleComp.sample ($ᵗ Out)) B

/-- Real right-honest key-combiner IND$ experiment: adversary adaptively picks `k1` after seeing
`a` and querying `H`, receives `y = saltedDualPrf H a k1 k2` for secret uniform `k2`, and
distinguishes `y` from uniform. -/
@[expose] noncomputable def dualPrfCombineRightRealExp [Fintype K2] [Nonempty K2]
    (B : PrfOnline Salt K1 K2 K1 Out State) :
    ProbOracleComp (fun _ : DualPrfDomain Salt K1 K2 => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k2 ← ProbOracleComp.sample ($ᵗ K2)
  twoPhaseProg a (fun k1 => saltedDualPrfM a k1 k2) B

/-- Ideal right-honest key-combiner IND$ experiment: adversary receives a fresh uniform `y : Out`.
-/
@[expose] noncomputable def dualPrfCombineRightIdealExp [Fintype Out] [Nonempty Out]
    (B : PrfOnline Salt K1 K2 K1 Out State) :
    ProbOracleComp (fun _ : DualPrfDomain Salt K1 K2 => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  twoPhaseProg a (fun _ => ProbOracleComp.sample ($ᵗ Out)) B

section CombineGames

variable [DecidableEq Salt] [Fintype K1] [Nonempty K1] [DecidableEq K1]
  [Fintype K2] [Nonempty K2] [DecidableEq K2] [Fintype Out] [Nonempty Out]

/-- `AI-ROM` real left-honest key-combiner IND$ game for `saltedDualPrf`. -/
@[expose] noncomputable def dualPrfCombineLeftRealGame {S : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K2 × State) ⊕ Bool)) : Game :=
  airomGame dualPrfCombineLeftRealExp A

/-- `AI-ROM` ideal left-honest key-combiner IND$ game for `saltedDualPrf`. -/
@[expose] noncomputable def dualPrfCombineLeftIdealGame {S : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K2 × State) ⊕ Bool)) : Game :=
  airomGame dualPrfCombineLeftIdealExp A

/-- `AI-ROM` real right-honest key-combiner IND$ game for `saltedDualPrf`. -/
@[expose] noncomputable def dualPrfCombineRightRealGame {S : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K1 × State) ⊕ Bool)) : Game :=
  airomGame dualPrfCombineRightRealExp A

/-- `AI-ROM` ideal right-honest key-combiner IND$ game for `saltedDualPrf`. -/
@[expose] noncomputable def dualPrfCombineRightIdealGame {S : ℕ}
    (A : AIROMAdversary (DualPrfDomain Salt K1 K2) Out S
      (Salt × Option (State × Out)) ((K1 × State) ⊕ Bool)) : Game :=
  airomGame dualPrfCombineRightIdealExp A

end CombineGames

end CombineExperiments

/-! ### Domain-Separated Two-Stage Dual-PRF Key Combiner -/

/-- Domain of the domain-separated two-stage key combiner random oracle: `Sum.inl (k1, k2)` is the
dual-PRF extraction query and `Sum.inr (prk, ctx)` is the context-separated derivation query. -/
abbrev DualPrfCombineDomain (Salt K1 K2 Out Ctx : Type) : Type :=
  Salt × ((K1 × K2) ⊕ (Out × Ctx))

/-- Pure evaluation of the domain-separated two-stage dual-PRF key combiner:
`H (a, Sum.inr (H (a, Sum.inl (k1, k2)), ctx))`. -/
@[expose] def saltedDomSepCombine (H : DualPrfCombineDomain Salt K1 K2 Out Ctx → Out)
    (a : Salt) (ctx : Ctx) (k1 : K1) (k2 : K2) : Out :=
  H (a, Sum.inr (H (a, Sum.inl (k1, k2)), ctx))

/-- Two-query oracle program evaluating `saltedDomSepCombine H a ctx k1 k2`. -/
@[expose] noncomputable def saltedDomSepCombineM (a : Salt) (ctx : Ctx) (k1 : K1) (k2 : K2) :
    ProbOracleComp (fun _ : DualPrfCombineDomain Salt K1 K2 Out Ctx => Out) Out := do
  let prk ← ProbOracleComp.query (a, Sum.inl (k1, k2))
  ProbOracleComp.query (a, Sum.inr (prk, ctx))

/-- Swap the two key inputs on the extraction branch of `DualPrfCombineDomain`, leaving the
context-separated derivation branch fixed. -/
@[expose] def domSepCombineSwapEquiv :
    DualPrfCombineDomain Salt K2 K1 Out Ctx ≃ DualPrfCombineDomain Salt K1 K2 Out Ctx where
  toFun
    | (a, Sum.inl (k2, k1)) => (a, Sum.inl (k1, k2))
    | (a, Sum.inr p) => (a, Sum.inr p)
  invFun
    | (a, Sum.inl (k1, k2)) => (a, Sum.inl (k2, k1))
    | (a, Sum.inr p) => (a, Sum.inr p)
  left_inv
    | (_, Sum.inl (_, _)) => rfl
    | (_, Sum.inr _) => rfl
  right_inv
    | (_, Sum.inl (_, _)) => rfl
    | (_, Sum.inr _) => rfl

/-- Key-swapped online algorithm for `saltedDomSepCombine`. -/
@[expose] noncomputable def domSepCombineSwapOnline {γ α : Type}
    (B : γ → ProbOracleComp (fun _ : DualPrfCombineDomain Salt K1 K2 Out Ctx => Out) α) :
    γ → ProbOracleComp (fun _ : DualPrfCombineDomain Salt K2 K1 Out Ctx => Out) α :=
  reindexOnline domSepCombineSwapEquiv B

/-- Key-swapped `AI-ROM` adversary for `saltedDomSepCombine`. -/
@[expose] noncomputable def domSepCombineSwapAdversary {S : ℕ} {γ α : Type}
    (A : AIROMAdversary (DualPrfCombineDomain Salt K1 K2 Out Ctx) Out S γ α) :
    AIROMAdversary (DualPrfCombineDomain Salt K2 K1 Out Ctx) Out S γ α :=
  reindexAdversary domSepCombineSwapEquiv A

/-- Type of a two-phase online distinguisher against `saltedDomSepCombine` with corrupt key `X`. -/
abbrev DomSepOnline (Salt K1 K2 Out Ctx X State : Type) : Type :=
  Salt × Option (State × Out) →
    ProbOracleComp (fun _ : DualPrfCombineDomain Salt K1 K2 Out Ctx => Out)
      (((X × Ctx) × State) ⊕ Bool)

section DomSepExperiments

variable [Fintype Salt] [Nonempty Salt]

/-- Real left-honest domain-separated key-combiner IND$ experiment: adversary adaptively picks
`(k2, ctx)` after seeing `a` and querying `H`, and receives
`saltedDomSepCombine H a ctx k1 k2` for secret uniform `k1`. -/
@[expose] noncomputable def domSepCombineLeftRealExp [Fintype K1] [Nonempty K1]
    (B : DomSepOnline Salt K1 K2 Out Ctx K2 State) :
    ProbOracleComp (fun _ : DualPrfCombineDomain Salt K1 K2 Out Ctx => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k1 ← ProbOracleComp.sample ($ᵗ K1)
  twoPhaseProg a (fun p => saltedDomSepCombineM a p.2 k1 p.1) B

/-- Hybrid left-honest domain-separated key-combiner experiment: replaces the extracted `prk` with
a fresh uniform key, then applies the real context-separated derivation query. -/
@[expose] noncomputable def domSepCombineLeftHybridExp [Fintype Out] [Nonempty Out]
    (B : DomSepOnline Salt K1 K2 Out Ctx K2 State) :
    ProbOracleComp (fun _ : DualPrfCombineDomain Salt K1 K2 Out Ctx => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let prk ← ProbOracleComp.sample ($ᵗ Out)
  twoPhaseProg a (fun p => ProbOracleComp.query (a, Sum.inr (prk, p.2))) B

/-- Ideal left-honest domain-separated key-combiner IND$ experiment. -/
@[expose] noncomputable def domSepCombineLeftIdealExp [Fintype Out] [Nonempty Out]
    (B : DomSepOnline Salt K1 K2 Out Ctx K2 State) :
    ProbOracleComp (fun _ : DualPrfCombineDomain Salt K1 K2 Out Ctx => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  twoPhaseProg a (fun _ => ProbOracleComp.sample ($ᵗ Out)) B

/-- Real right-honest domain-separated key-combiner IND$ experiment: adversary adaptively picks
`(k1, ctx)` after seeing `a` and querying `H`, and receives
`saltedDomSepCombine H a ctx k1 k2` for secret uniform `k2`. -/
@[expose] noncomputable def domSepCombineRightRealExp [Fintype K2] [Nonempty K2]
    (B : DomSepOnline Salt K1 K2 Out Ctx K1 State) :
    ProbOracleComp (fun _ : DualPrfCombineDomain Salt K1 K2 Out Ctx => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k2 ← ProbOracleComp.sample ($ᵗ K2)
  twoPhaseProg a (fun p => saltedDomSepCombineM a p.2 p.1 k2) B

/-- Ideal right-honest domain-separated key-combiner IND$ experiment. -/
@[expose] noncomputable def domSepCombineRightIdealExp [Fintype Out] [Nonempty Out]
    (B : DomSepOnline Salt K1 K2 Out Ctx K1 State) :
    ProbOracleComp (fun _ : DualPrfCombineDomain Salt K1 K2 Out Ctx => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  twoPhaseProg a (fun _ => ProbOracleComp.sample ($ᵗ Out)) B

section DomSepGames

variable [DecidableEq Salt] [Fintype K1] [Nonempty K1] [DecidableEq K1]
  [Fintype K2] [Nonempty K2] [DecidableEq K2] [Fintype Out] [Nonempty Out] [DecidableEq Out]
  [Fintype Ctx] [DecidableEq Ctx]

/-- `AI-ROM` real left-honest domain-separated key-combiner IND$ game. -/
@[expose] noncomputable def domSepCombineLeftRealGame {S : ℕ}
    (A : AIROMAdversary (DualPrfCombineDomain Salt K1 K2 Out Ctx) Out S
      (Salt × Option (State × Out)) (((K2 × Ctx) × State) ⊕ Bool)) : Game :=
  airomGame domSepCombineLeftRealExp A

/-- `AI-ROM` ideal left-honest domain-separated key-combiner IND$ game. -/
@[expose] noncomputable def domSepCombineLeftIdealGame {S : ℕ}
    (A : AIROMAdversary (DualPrfCombineDomain Salt K1 K2 Out Ctx) Out S
      (Salt × Option (State × Out)) (((K2 × Ctx) × State) ⊕ Bool)) : Game :=
  airomGame domSepCombineLeftIdealExp A

/-- `AI-ROM` real right-honest domain-separated key-combiner IND$ game. -/
@[expose] noncomputable def domSepCombineRightRealGame {S : ℕ}
    (A : AIROMAdversary (DualPrfCombineDomain Salt K1 K2 Out Ctx) Out S
      (Salt × Option (State × Out)) (((K1 × Ctx) × State) ⊕ Bool)) : Game :=
  airomGame domSepCombineRightRealExp A

/-- `AI-ROM` ideal right-honest domain-separated key-combiner IND$ game. -/
@[expose] noncomputable def domSepCombineRightIdealGame {S : ℕ}
    (A : AIROMAdversary (DualPrfCombineDomain Salt K1 K2 Out Ctx) Out S
      (Salt × Option (State × Out)) (((K1 × Ctx) × State) ⊕ Bool)) : Game :=
  airomGame domSepCombineRightIdealExp A

end DomSepGames

end DomSepExperiments

/-! ### Query Bounds -/

/-- `reindexOnline` preserves per-call oracle query budgets. -/
theorem isQueryBounded_reindexOnline {D D' R γ α : Type} {T : ℕ} (e : D' ≃ D)
    {B : γ → ProbOracleComp (fun _ : D => R) α} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (reindexOnline e B c).IsQueryBounded T :=
  fun c => ProbOracleComp.IsQueryBounded.simulate (fun _ => IsQueryBounded.query _) (hB c)

/-- `reindexAdversary` preserves `AIROMAdversary.IsQueryBounded`. -/
theorem isQueryBounded_reindexAdversary {D D' R γ α : Type} {S T : ℕ} (e : D' ≃ D)
    {A : AIROMAdversary D R S γ α} (hA : A.IsQueryBounded T) :
    (reindexAdversary e A).IsQueryBounded T :=
  AIROMAdversary.isQueryBounded_of_forall fun σ c =>
    isQueryBounded_reindexOnline e (hA.online_bounded σ) c

/-- `saltedDualPrfLeftRealExp q` makes at most `(q + 1) * T + q` oracle queries. -/
theorem isQueryBounded_saltedDualPrfLeftRealExp [Fintype Salt] [Nonempty Salt]
    [Fintype K1] [Nonempty K1] {q T : ℕ}
    {B : PrfOnline Salt K1 K2 K2 Out State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDualPrfLeftRealExp q B).IsQueryBounded ((q + 1) * T + q) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K1)).bind fun k1 =>
      AdaptivePRF.isQueryBounded_saltedPrfLoop (cf := 1) a
        (fun x => IsQueryBounded.query (a, k1, x)) hB q none).mono ?_
  simp

/-- `saltedDualPrfLeftRandExp q` makes at most `(q + 1) * T` oracle queries. -/
theorem isQueryBounded_saltedDualPrfLeftRandExp [Fintype Salt] [Nonempty Salt]
    [Fintype K2] [DecidableEq K2] [Fintype Out] [Nonempty Out] {q T : ℕ}
    {B : PrfOnline Salt K1 K2 K2 Out State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDualPrfLeftRandExp q B).IsQueryBounded ((q + 1) * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (K2 → Out))).bind fun rf =>
      AdaptivePRF.isQueryBounded_saltedPrfLoop (cf := 0) a
        (fun x => .pure (rf x) 0) hB q none).mono ?_
  simp

/-- `saltedDualPrfRightRealExp q` makes at most `(q + 1) * T + q` oracle queries. -/
theorem isQueryBounded_saltedDualPrfRightRealExp [Fintype Salt] [Nonempty Salt]
    [Fintype K2] [Nonempty K2] {q T : ℕ}
    {B : PrfOnline Salt K1 K2 K1 Out State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDualPrfRightRealExp q B).IsQueryBounded ((q + 1) * T + q) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K2)).bind fun k2 =>
      AdaptivePRF.isQueryBounded_saltedPrfLoop (cf := 1) a
        (fun x => IsQueryBounded.query (a, x, k2)) hB q none).mono ?_
  simp

/-- `saltedDualPrfRightRandExp q` makes at most `(q + 1) * T` oracle queries. -/
theorem isQueryBounded_saltedDualPrfRightRandExp [Fintype Salt] [Nonempty Salt]
    [Fintype K1] [DecidableEq K1] [Fintype Out] [Nonempty Out] {q T : ℕ}
    {B : PrfOnline Salt K1 K2 K1 Out State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDualPrfRightRandExp q B).IsQueryBounded ((q + 1) * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (K1 → Out))).bind fun rf =>
      AdaptivePRF.isQueryBounded_saltedPrfLoop (cf := 0) a
        (fun x => .pure (rf x) 0) hB q none).mono ?_
  simp

/-- `twoPhaseProg` lifts a per-phase `T`-query adversary and `cf`-query evaluator to `2 * T + cf`
oracle queries. -/
theorem isQueryBounded_twoPhaseProg {D R X : Type} {T cf : ℕ} (a : Salt)
    {eval : X → ProbOracleComp (fun _ : D => R) R} (heval : ∀ x, (eval x).IsQueryBounded cf)
    {B : Salt × Option (State × R) → ProbOracleComp (fun _ : D => R) ((X × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (twoPhaseProg a eval B).IsQueryBounded (2 * T + cf) := by
  refine ((hB (a, none)).bind (m := cf + T) fun resp => ?_).mono (by omega)
  cases resp with
  | inr b => exact .pure b _
  | inl p =>
    refine (heval p.1).bind fun y => ((hB (a, some (p.2, y))).bind (m := 0) fun r => ?_).mono
      (by omega)
    cases r with
    | inr b => exact .pure b 0
    | inl _ => exact .pure false 0

/-- `dualPrfCombineLeftRealExp` makes at most `2 * T + 1` oracle queries. -/
theorem isQueryBounded_dualPrfCombineLeftRealExp [Fintype Salt] [Nonempty Salt]
    [Fintype K1] [Nonempty K1] {T : ℕ}
    {B : PrfOnline Salt K1 K2 K2 Out State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (dualPrfCombineLeftRealExp B).IsQueryBounded (2 * T + 1) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K1)).bind fun k1 =>
      isQueryBounded_twoPhaseProg (cf := 1) a
        (fun k2 => IsQueryBounded.query (a, k1, k2)) hB).mono ?_
  omega

/-- `dualPrfCombineLeftIdealExp` makes at most `2 * T` oracle queries. -/
theorem isQueryBounded_dualPrfCombineLeftIdealExp [Fintype Salt] [Nonempty Salt]
    [Fintype Out] [Nonempty Out] {T : ℕ}
    {B : PrfOnline Salt K1 K2 K2 Out State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (dualPrfCombineLeftIdealExp B).IsQueryBounded (2 * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_twoPhaseProg (cf := 0) a (fun _ => IsQueryBounded.sample ($ᵗ Out)) hB).mono ?_
  omega

/-- `dualPrfCombineRightRealExp` makes at most `2 * T + 1` oracle queries. -/
theorem isQueryBounded_dualPrfCombineRightRealExp [Fintype Salt] [Nonempty Salt]
    [Fintype K2] [Nonempty K2] {T : ℕ}
    {B : PrfOnline Salt K1 K2 K1 Out State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (dualPrfCombineRightRealExp B).IsQueryBounded (2 * T + 1) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K2)).bind fun k2 =>
      isQueryBounded_twoPhaseProg (cf := 1) a
        (fun k1 => IsQueryBounded.query (a, k1, k2)) hB).mono ?_
  omega

/-- `dualPrfCombineRightIdealExp` makes at most `2 * T` oracle queries. -/
theorem isQueryBounded_dualPrfCombineRightIdealExp [Fintype Salt] [Nonempty Salt]
    [Fintype Out] [Nonempty Out] {T : ℕ}
    {B : PrfOnline Salt K1 K2 K1 Out State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (dualPrfCombineRightIdealExp B).IsQueryBounded (2 * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_twoPhaseProg (cf := 0) a (fun _ => IsQueryBounded.sample ($ᵗ Out)) hB).mono ?_
  omega

/-- `domSepCombineLeftRealExp` makes at most `2 * T + 2` oracle queries. -/
theorem isQueryBounded_domSepCombineLeftRealExp [Fintype Salt] [Nonempty Salt]
    [Fintype K1] [Nonempty K1] {T : ℕ}
    {B : DomSepOnline Salt K1 K2 Out Ctx K2 State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (domSepCombineLeftRealExp B).IsQueryBounded (2 * T + 2) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K1)).bind fun k1 =>
      isQueryBounded_twoPhaseProg (cf := 2) a
        (fun p => ((IsQueryBounded.query (a, Sum.inl (k1, p.1))).bind fun prk =>
          IsQueryBounded.query (a, Sum.inr (prk, p.2))).mono (by omega)) hB).mono ?_
  omega

/-- `domSepCombineLeftIdealExp` makes at most `2 * T` oracle queries. -/
theorem isQueryBounded_domSepCombineLeftIdealExp [Fintype Salt] [Nonempty Salt]
    [Fintype Out] [Nonempty Out] {T : ℕ}
    {B : DomSepOnline Salt K1 K2 Out Ctx K2 State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (domSepCombineLeftIdealExp B).IsQueryBounded (2 * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_twoPhaseProg (cf := 0) a (fun _ => IsQueryBounded.sample ($ᵗ Out)) hB).mono ?_
  omega

/-- `domSepCombineRightRealExp` makes at most `2 * T + 2` oracle queries. -/
theorem isQueryBounded_domSepCombineRightRealExp [Fintype Salt] [Nonempty Salt]
    [Fintype K2] [Nonempty K2] {T : ℕ}
    {B : DomSepOnline Salt K1 K2 Out Ctx K1 State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (domSepCombineRightRealExp B).IsQueryBounded (2 * T + 2) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K2)).bind fun k2 =>
      isQueryBounded_twoPhaseProg (cf := 2) a
        (fun p => ((IsQueryBounded.query (a, Sum.inl (p.1, k2))).bind fun prk =>
          IsQueryBounded.query (a, Sum.inr (prk, p.2))).mono (by omega)) hB).mono ?_
  omega

/-- `domSepCombineRightIdealExp` makes at most `2 * T` oracle queries. -/
theorem isQueryBounded_domSepCombineRightIdealExp [Fintype Salt] [Nonempty Salt]
    [Fintype Out] [Nonempty Out] {T : ℕ}
    {B : DomSepOnline Salt K1 K2 Out Ctx K1 State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (domSepCombineRightIdealExp B).IsQueryBounded (2 * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_twoPhaseProg (cf := 0) a (fun _ => IsQueryBounded.sample ($ᵗ Out)) hB).mono ?_
  omega

end Cslib.Crypto.AIROM.SaltedDualPRF
