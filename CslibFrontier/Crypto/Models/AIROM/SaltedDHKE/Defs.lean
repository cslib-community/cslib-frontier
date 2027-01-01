/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState

/-!
# Salted Hashed-Diffie-Hellman Key Exchange in `BF-ROM` and `AI-ROM`: Definitions

This module defines salted hashed-Diffie-Hellman key exchange
(`K = H(a, x * g, y * g, (x * y) * g)`) over an additive commutative group `G` that is a
`ZMod q`-module with base point `g : G`, matching the additive group conventions of
`CslibFrontier.Crypto.Computational.DiffieHellman.Finite`.

Using domain `SaltedDhkeDomain Salt G = Salt x (G x G) x G`, the module provides:

* Real and ideal session-key distinguishing experiments (`saltedDhkeRealExp`, `saltedDhkeIdealExp`)
  and their `AI-ROM` games (`saltedDhkeRealGame`, `saltedDhkeIdealGame`).
* The tight DH-hitting experiment (`saltedDhkeHitExp`), using `ProbOracleComp.simulateState` to log
  oracle queries without duplicating generic logging combinators.
* The `AI-ROM` CDH experiment (`saltedDhkeCdhExperiment`), the query-extraction reduction
  `saltedDhkeToCdh` (packaged as `saltedDhkeExtractCdhExperiment`), and its oracle-free counterpart
  `saltedDhkeToFiniteCdh` targeting `Cslib.Crypto.cdhExperiment` (packaged as
  `saltedDhkeFiniteCdhExperiment`).
* Query-bound and `PMF`-level unfolding lemmas for the active experiments and reductions.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Protocol Types and Session Key -/

/-- Random-oracle domain `Salt x (G x G) x G` for `H(a, x * g, y * g, (x * y) * g)`. -/
public abbrev SaltedDhkeDomain (Salt G : Type) : Type := Salt × (G × G) × G

/-- Distinguisher input `((a, x * g, y * g), k)` of salt, public shares, and session key. -/
public abbrev SaltedDhkeChallenge (Salt G R : Type) : Type := (Salt × G × G) × R

/-- Session key `H(a, x * g, y * g, (x * y) * g)` derived by honest parties. -/
@[expose] public def saltedDhkeKey {Salt G R : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]
    (g : G) (H : SaltedDhkeDomain Salt G → R) (a : Salt) (x y : ZMod q) : R :=
  H (a, (x • g, y • g), (x * y) • g)

/-! ### Security Experiments and `AI-ROM` Games -/

section Experiments

variable {Salt G R : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [DecidableEq G]
  [Fintype R] [Nonempty R]
  (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G)

/-- Real salted hashed-DH experiment: sample `a`, `x`, `y`, derive
`k = H(a, x * g, y * g, (x * y) * g)`, and invoke `B ((a, x * g, y * g), k)`. -/
@[expose] public noncomputable def saltedDhkeRealExp
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool) :
    ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ ZMod q)
  let y ← ProbOracleComp.sample ($ᵗ ZMod q)
  let k ← ProbOracleComp.query (a, (x • g, y • g), (x * y) • g)
  B ((a, x • g, y • g), k)

/-- Ideal salted hashed-DH experiment: replace the session key with a fresh uniform draw `k`. -/
@[expose] public noncomputable def saltedDhkeIdealExp
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool) :
    ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ ZMod q)
  let y ← ProbOracleComp.sample ($ᵗ ZMod q)
  let k ← ProbOracleComp.sample ($ᵗ R)
  B ((a, x • g, y • g), k)

/-- DH-hitting experiment: give `B` a transcript with an independent uniform key `k`, and return
`true` iff `B` queries the matching DH point `(a, (x * g, y * g), (x * y) * g)`. -/
@[expose] public noncomputable def saltedDhkeHitExp
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool) :
    ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ ZMod q)
  let y ← ProbOracleComp.sample ($ᵗ ZMod q)
  let k ← ProbOracleComp.sample ($ᵗ R)
  let z ← (ProbOracleComp.simulateState
    (fun pt log => (fun r => (r, log ++ [(pt, r)])) <$> ProbOracleComp.query pt)
    (B ((a, x • g, y • g), k))).run []
  return z.2.any fun p => decide (p.1 = (a, (x • g, y • g), (x * y) • g))

/-- Oracle-aided CDH experiment on a salted transcript `(a, x * g, y * g)`. -/
@[expose] public noncomputable def saltedDhkeCdhExperiment
    (C : (Salt × G × G) → ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) G) :
    ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ ZMod q)
  let y ← ProbOracleComp.sample ($ᵗ ZMod q)
  let z ← C (a, x • g, y • g)
  return decide (z = (x * y) • g)

end Experiments

section Games

variable {Salt G R : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype R] [Nonempty R]
  (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) {S : ℕ}

/-- Real `AI-ROM` session-key game for salted hashed-DH key exchange. -/
@[expose] public noncomputable def saltedDhkeRealGame
    (A : AIROMAdversary (SaltedDhkeDomain Salt G) R S (SaltedDhkeChallenge Salt G R) Bool) :
    Game :=
  airomGame (saltedDhkeRealExp q g) A

/-- Ideal `AI-ROM` session-key game for salted hashed-DH key exchange. -/
@[expose] public noncomputable def saltedDhkeIdealGame
    (A : AIROMAdversary (SaltedDhkeDomain Salt G) R S (SaltedDhkeChallenge Salt G R) Bool) :
    Game :=
  airomGame (saltedDhkeIdealExp q g) A

end Games

/-! ### Query-Extraction Reductions to CDH -/

/-- Extract a candidate CDH answer from a `T`-query distinguisher `B` by sampling a random session
key `k`, logging `B`'s oracle queries via `ProbOracleComp.simulateState`, and returning the
shared-element coordinate of a uniformly chosen query index (or `0` when `T = 0`). -/
@[expose] public noncomputable def saltedDhkeToCdh {Salt G R : Type}
    [AddCommGroup G] [Fintype R] [Nonempty R] (T : ℕ)
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool) :
    (Salt × G × G) → ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) G :=
  match T with
  | 0 => fun _ => pure 0
  | T' + 1 => fun (a, u, v) => do
    let k ← ProbOracleComp.sample ($ᵗ R)
    let z ← (ProbOracleComp.simulateState
      (fun pt log => (fun r => (r, log ++ [(pt, r)])) <$> ProbOracleComp.query pt)
      (B ((a, u, v), k))).run []
    let i ← ProbOracleComp.sample ($ᵗ Fin (T' + 1))
    match z.2.getD i.val ((a, (u, v), 0), k) with
    | ((_, _, w), _) => return w

/-- Oracle-free CDH adversary targeting `Cslib.Crypto.cdhExperiment`, obtained by fixing the oracle
table `H`, salt `a`, and session key `k` inside `saltedDhkeToCdh`. -/
@[expose] public noncomputable def saltedDhkeToFiniteCdh {Salt G R : Type}
    [AddCommGroup G] (T : ℕ)
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool)
    (H : SaltedDhkeDomain Salt G → R) (a : Salt) (k : R) : G → G → ProbComp G :=
  match T with
  | 0 => fun _ _ => pure 0
  | T' + 1 => fun u v => do
    let z ← (B ((a, u, v), k)).runLog fun pt => pure (H pt)
    let i ← $ᵗ Fin (T' + 1)
    match z.2.getD i.val ((a, (u, v), 0), k) with
    | ((_, _, w), _) => return w

/-- Query-extraction CDH experiment running `saltedDhkeCdhExperiment q g` on
`saltedDhkeToCdh T B`. -/
@[expose] public noncomputable def saltedDhkeExtractCdhExperiment {Salt G R : Type}
    [Fintype Salt] [Nonempty Salt] [AddCommGroup G] [DecidableEq G] [Fintype R] [Nonempty R]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (T : ℕ)
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool) :
    ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool :=
  saltedDhkeCdhExperiment q g (saltedDhkeToCdh T B)

/-- Oracle-free CDH game evaluating `Cslib.Crypto.cdhExperiment q g` on
`saltedDhkeToFiniteCdh T B H a k`; its `Game.succProbability` equals
`Cslib.Crypto.cdhAdvantage q g (saltedDhkeToFiniteCdh T B H a k)` definitionally. -/
@[expose] public noncomputable def saltedDhkeFiniteCdhExperiment {Salt G R : Type}
    [AddCommGroup G] [DecidableEq G]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (T : ℕ)
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool)
    (H : SaltedDhkeDomain Salt G → R) (a : Salt) (k : R) : Game :=
  ProbComp.eval (cdhExperiment q g (saltedDhkeToFiniteCdh T B H a k))

/-! ### Query Bounds -/

section QueryBounds

variable {Salt G R : Type}
  [Fintype Salt] [Nonempty Salt]
  [AddCommGroup G]
  {q T : ℕ} [NeZero q] [Module (ZMod q) G] {g : G}

/-- `saltedDhkeRealExp` makes at most `T + 1` oracle queries when `B` makes at most `T`. -/
public theorem isQueryBounded_saltedDhkeRealExp
    {B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDhkeRealExp q g B).IsQueryBounded (T + 1) := by
  unfold saltedDhkeRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun x =>
      (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun y =>
        ((IsQueryBounded.query (a, (x • g, y • g), (x * y) • g)).bind (m := T)
          fun k => hB ((a, x • g, y • g), k)).mono (Nat.add_comm 1 T).le

/-- `saltedDhkeIdealExp` makes at most `T` oracle queries when `B` makes at most `T`. -/
public theorem isQueryBounded_saltedDhkeIdealExp [Fintype R] [Nonempty R]
    {B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDhkeIdealExp q g B).IsQueryBounded T := by
  unfold saltedDhkeIdealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun x =>
      (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun y =>
        (IsQueryBounded.sample ($ᵗ R)).bind fun k => hB ((a, x • g, y • g), k)

omit [Fintype Salt] [Nonempty Salt] in
/-- `saltedDhkeToCdh T B` makes at most `T` oracle queries when `B` makes at most `T`. -/
public theorem isQueryBounded_saltedDhkeToCdh [Fintype R] [Nonempty R]
    {B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) (c : Salt × G × G) :
    (saltedDhkeToCdh T B c).IsQueryBounded T := by
  cases T with
  | zero => exact .pure 0 0
  | succ T' =>
    rcases c with ⟨a, u, v⟩
    unfold saltedDhkeToCdh
    refine ((IsQueryBounded.sample ($ᵗ R)).bind (m := T' + 1) fun k => ?_).mono (by simp)
    have hlog := ProbOracleComp.simulateState_isQueryBounded
      (fun (pt : SaltedDhkeDomain Salt G) (log : List (SaltedDhkeDomain Salt G × R)) =>
        (fun r => (r, log ++ [(pt, r)])) <$> ProbOracleComp.query pt)
      (k := 1) (fun pt _ => by
        rw [map_eq_pure_bind]
        exact ((IsQueryBounded.query pt).bind (m := 0) fun _ => .pure _ 0).mono
          (Nat.add_zero 1).le)
      (hB ((a, u, v), k)) []
    simpa using (hlog.mono (one_mul (T' + 1)).le).bind fun _ =>
      (IsQueryBounded.sample ($ᵗ Fin (T' + 1))).bind fun _ => .pure _ 0

end QueryBounds

/-! ### `PMF` Unfolding Lemmas -/

section RunLemmas

variable {Salt G R : Type}
  [Fintype Salt] [Nonempty Salt]
  [AddCommGroup G]
  (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G)

/-- `PMF` evaluation of `saltedDhkeRealExp` against a fixed oracle `H`. -/
public theorem eval_saltedDhkeRealExp_run (H : SaltedDhkeDomain Salt G → R)
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool) :
    ProbComp.eval ((saltedDhkeRealExp q g B).run fun x => pure (H x)) =
      (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun x =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y =>
            ProbComp.eval ((B ((a, x • g, y • g), saltedDhkeKey g H a x y)).run
              fun pt => pure (H pt)) := by
  simp only [saltedDhkeRealExp, saltedDhkeKey, run_bind, run_sample, run_query,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]

/-- `PMF` evaluation of `saltedDhkeIdealExp` against a fixed oracle `H`. -/
public theorem eval_saltedDhkeIdealExp_run [Fintype R] [Nonempty R]
    (H : SaltedDhkeDomain Salt G → R)
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool) :
    ProbComp.eval ((saltedDhkeIdealExp q g B).run fun x => pure (H x)) =
      (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun x =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y =>
            (PMF.uniformOfFintype R).bind fun k =>
              ProbComp.eval ((B ((a, x • g, y • g), k)).run fun pt => pure (H pt)) := by
  simp only [saltedDhkeIdealExp, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]

/-- `PMF` evaluation of `saltedDhkeHitExp` against a fixed oracle `H`. -/
public theorem eval_saltedDhkeHitExp_run [DecidableEq Salt] [DecidableEq G]
    [Fintype R] [Nonempty R] (H : SaltedDhkeDomain Salt G → R)
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool) :
    ProbComp.eval ((saltedDhkeHitExp q g B).run fun x => pure (H x)) =
      (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun x =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y =>
            (PMF.uniformOfFintype R).bind fun k =>
              ProbComp.eval ((B ((a, x • g, y • g), k)).runLog (fun pt => pure (H pt)) >>=
                fun z => pure (z.2.any fun p =>
                  decide (p.1 = (a, (x • g, y • g), (x * y) • g)))) := by
  simp only [saltedDhkeHitExp, run_bind, run_sample, run_pure, run_simulateState,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  simp only [StateT.run, run_map, run_query, runLog]

/-- `PMF` evaluation of `saltedDhkeCdhExperiment` against a fixed oracle `H`. -/
public theorem eval_saltedDhkeCdhExperiment_run [DecidableEq G]
    (H : SaltedDhkeDomain Salt G → R)
    (C : (Salt × G × G) → ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) G) :
    ProbComp.eval ((saltedDhkeCdhExperiment q g C).run fun x => pure (H x)) =
      (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun x =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y =>
            ProbComp.eval ((C (a, x • g, y • g)).run (fun pt => pure (H pt)) >>= fun z =>
              pure (decide (z = (x * y) • g))) := by
  simp only [saltedDhkeCdhExperiment, run_bind, run_sample, run_pure,
    ProbComp.eval_bind, ProbComp.eval_uniform]

/-- Running `saltedDhkeCdhExperiment` on `saltedDhkeToCdh T B` against a fixed oracle `H` equals
the average of `Cslib.Crypto.cdhExperiment` over `a` and `k` on
`saltedDhkeToFiniteCdh T B H a k`. -/
public theorem eval_saltedDhkeCdhExperiment_toCdh_eq_finite [DecidableEq G]
    [Fintype R] [Nonempty R] (T : ℕ)
    (H : SaltedDhkeDomain Salt G → R)
    (B : SaltedDhkeChallenge Salt G R →
      ProbOracleComp (fun _ : SaltedDhkeDomain Salt G => R) Bool) :
    ProbComp.eval ((saltedDhkeCdhExperiment q g (saltedDhkeToCdh T B)).run fun x => pure (H x)) =
      (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype R).bind fun k =>
          ProbComp.eval (cdhExperiment q g (saltedDhkeToFiniteCdh T B H a k)) := by
  rw [eval_saltedDhkeCdhExperiment_run]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  cases T with
  | zero =>
    simp [saltedDhkeToCdh, saltedDhkeToFiniteCdh, cdhExperiment,
      run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_const, PMF.map, Function.comp_def]
  | succ T' =>
    simp only [saltedDhkeToCdh, saltedDhkeToFiniteCdh, cdhExperiment, run_bind, run_sample,
      run_pure, run_simulateState, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      bind_assoc]
    simp only [StateT.run, run_map, run_query, runLog]
    conv_rhs => rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    conv_rhs => rw [PMF.bind_comm]

end RunLemmas

end Cslib.Crypto.AIROM
