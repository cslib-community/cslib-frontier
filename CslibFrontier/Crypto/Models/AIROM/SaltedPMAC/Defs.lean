/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Primitives.UHF.XorHash
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Set.Finite.List

/-!
# Salted Random-Oracle PMAC Definitions in `BF-ROM` and `AI-ROM`

This module defines bounded-length domain-separated salted random-oracle PMAC over `BitString m`
blocks and length cap `L`,

```
PMAC_H(a, k, msg) = H(a, Sum.inr (k, xor_i H(a, Sum.inl (k, i, msg_i)))),
```

over a single salted random oracle
`H : Salt x ((K x Fin L x BitString m) + (K x BitString m)) -> BitString m`. Here `+` on
`BitString m` is coordinatewise XOR, `Sum.inl` domain-separates per-block inner calls tagged with
their zero-based position `i : Fin L`, and `Sum.inr` domain-separates the outer finalization call.
Empty messages (`msg = []`) and `L = 0` are handled directly with digest `0`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedPMAC.PMACMsg`, `Cslib.Crypto.AIROM.SaltedPMAC.PMACDomain`:
  bounded-length message space and domain-separated oracle domain.
* `Cslib.Crypto.AIROM.SaltedPMAC.pmacDigest`, `Cslib.Crypto.AIROM.SaltedPMAC.saltedPmacEval`:
  pure XOR-sum digest and salted RO PMAC tag evaluation.
* `Cslib.Crypto.AIROM.SaltedPMAC.saltedPmacEvalM`: `(L + 1)`-query oracle evaluator for PMAC.
* `Cslib.Crypto.AIROM.SaltedPMAC.pmacLoop`: shared adaptive `r`-query PRF loop parameterized by
  the keyed function program `f`.
* `Cslib.Crypto.AIROM.SaltedPMAC.saltedPmacRealLoop`,
  `Cslib.Crypto.AIROM.SaltedPMAC.saltedPmacRealExp`,
  `Cslib.Crypto.AIROM.SaltedPMAC.saltedPmacRealGame`: real PRF loop, experiment, and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedPMAC.saltedPmacRandLoop`,
  `Cslib.Crypto.AIROM.SaltedPMAC.saltedPmacRandExp`,
  `Cslib.Crypto.AIROM.SaltedPMAC.saltedPmacRandGame`: ideal random-function PRF loop, experiment,
  and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedPMAC.saltedPmacMacLoop`,
  `Cslib.Crypto.AIROM.SaltedPMAC.saltedPmacMacExp`,
  `Cslib.Crypto.AIROM.SaltedPMAC.saltedPmacMacGame`: adaptive EUF-CMA (equivalently SUF-CMA for
  deterministic MACs) loop, experiment, and `AI-ROM` game.

## Main results

* `Cslib.Crypto.AIROM.SaltedPMAC.run_saltedPmacEvalM_pure`: `saltedPmacEvalM` matches
  `saltedPmacEval` against any fixed oracle `H`.
* `Cslib.Crypto.AIROM.SaltedPMAC.isQueryBounded_pmacLoop`,
  `Cslib.Crypto.AIROM.SaltedPMAC.isQueryBounded_saltedPmacRealExp`,
  `Cslib.Crypto.AIROM.SaltedPMAC.isQueryBounded_saltedPmacRandExp`,
  `Cslib.Crypto.AIROM.SaltedPMAC.isQueryBounded_saltedPmacMacExp`: exact query-budget bounds.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedPMAC

open Cslib.Crypto Cslib.ProbOracleComp
open scoped Probability

/-- Bounded-length messages of at most `L` blocks in `BitString m`. -/
abbrev PMACMsg (m L : ℕ) : Type :=
  {xs : List (BitString m) // xs.length ≤ L}

/-- Domain-separated salted random-oracle domain for PMAC: `Sum.inl` addresses position-tagged
inner block calls `(k, i, m_i)` and `Sum.inr` addresses outer finalization calls `(k, d)`. -/
abbrev PMACDomain (Salt K : Type) (m L : ℕ) : Type :=
  Salt × ((K × Fin L × BitString m) ⊕ (K × BitString m))

/-- Bounded-length messages over `BitString m` form a finite type. -/
noncomputable instance instFintypePMACMsg {m L : ℕ} : Fintype (PMACMsg m L) :=
  (List.finite_length_le (BitString m) L).fintype

variable {Salt K State : Type} {m L : ℕ}

/-- Pure position-tagged XOR-sum digest of `msg` under oracle `H`, salt `a`, and key `k`. -/
@[expose] def pmacDigest (H : PMACDomain Salt K m L → BitString m)
    (a : Salt) (k : K) (msg : PMACMsg m L) : BitString m :=
  UHF.xorHash (fun p => H (a, Sum.inl (k, p.2, p.1))) msg

/-- Pure evaluation of salted random-oracle PMAC:
`H (a, Sum.inr (k, xor_i H (a, Sum.inl (k, i, msg_i))))`. -/
@[expose] def saltedPmacEval (H : PMACDomain Salt K m L → BitString m)
    (a : Salt) (k : K) (msg : PMACMsg m L) : BitString m :=
  H (a, Sum.inr (k, pmacDigest H a k msg))

/-- Oracle program computing the XOR-sum digest of `msg` in at most `L` inner queries. -/
@[expose] noncomputable def pmacDigestM (a : Salt) (k : K) (msg : PMACMsg m L) :
    ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) (BitString m) :=
  (List.finRange msg.val.length).foldlM (fun acc i => do
    let y ← ProbOracleComp.query (a, Sum.inl (k, i.castLE msg.property, msg.val[i]))
    pure (acc + y)) 0

/-- Oracle program evaluating salted RO PMAC in at most `L + 1` oracle queries. -/
@[expose] noncomputable def saltedPmacEvalM (a : Salt) (k : K) (msg : PMACMsg m L) :
    ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) (BitString m) := do
  let d ← pmacDigestM a k msg
  ProbOracleComp.query (a, Sum.inr (k, d))

private theorem run_foldlM_add_pure {D α R : Type} [AddCommMonoid R] (H : D → R) (q : α → D) :
    ∀ (ls : List α) (acc : R),
      (ls.foldlM (fun s i => do
        let y ← ProbOracleComp.query (spec := fun _ : D => R) (q i)
        pure (s + y)) acc).run (fun x => pure (H x)) =
        pure (acc + (ls.map fun i => H (q i)).sum)
  | [], acc => by simp [run_pure]
  | i :: ls, acc => by
    simp only [List.foldlM_cons, List.map_cons, List.sum_cons, run_bind, run_query, run_pure,
      pure_bind, run_foldlM_add_pure H q ls (acc + H (q i)), add_assoc]

private theorem isQueryBounded_foldlM_add {D α R : Type} [AddCommMonoid R] (q : α → D) :
    ∀ (ls : List α) (acc : R),
      (ls.foldlM (fun s i => do
        let y ← ProbOracleComp.query (spec := fun _ : D => R) (q i)
        pure (s + y)) acc).IsQueryBounded ls.length
  | [], acc => by
    simpa only [List.foldlM_nil, List.length_nil] using
      (.pure acc 0 : (pure acc : ProbOracleComp (fun _ : D => R) R).IsQueryBounded 0)
  | i :: ls, acc => by
    simp only [List.foldlM_cons, List.length_cons]
    refine ((IsQueryBounded.query (spec := fun _ : D => R) (q i)).bind
      (m := ls.length) fun y => isQueryBounded_foldlM_add q ls (acc + y)).mono (by omega)

/-- Running `saltedPmacEvalM` against `H` returns `pure (saltedPmacEval H a k msg)`. -/
theorem run_saltedPmacEvalM_pure (H : PMACDomain Salt K m L → BitString m)
    (a : Salt) (k : K) (msg : PMACMsg m L) :
    (saltedPmacEvalM a k msg).run (fun x => pure (H x)) = pure (saltedPmacEval H a k msg) := by
  unfold saltedPmacEvalM pmacDigestM saltedPmacEval pmacDigest UHF.xorHash UHF.xorHashQueryAt
  rw [run_bind, run_foldlM_add_pure H
    (fun i : Fin msg.val.length => (a, Sum.inl (k, i.castLE msg.property, msg.val[i]))),
    zero_add, pure_bind, run_query]
  congr 2

/-- `saltedPmacEvalM` makes at most `L + 1` random-oracle queries. -/
theorem isQueryBounded_saltedPmacEvalM (a : Salt) (k : K) (msg : PMACMsg m L) :
    (saltedPmacEvalM a k msg).IsQueryBounded (L + 1) := by
  unfold saltedPmacEvalM pmacDigestM
  have hdig : ((List.finRange msg.val.length).foldlM (fun acc i => do
      let y ← ProbOracleComp.query (spec := fun _ : PMACDomain Salt K m L => BitString m)
        (a, Sum.inl (k, Fin.castLE msg.property i, msg.val[i]))
      pure (acc + y)) (0 : BitString m)).IsQueryBounded L :=
    (isQueryBounded_foldlM_add
      (fun i : Fin msg.val.length => (a, Sum.inl (k, Fin.castLE msg.property i, msg.val[i])))
      (List.finRange msg.val.length) 0).mono (by simpa [List.length_finRange] using msg.property)
  exact hdig.bind fun d => IsQueryBounded.query (a, Sum.inr (k, d))

/-- Shared adaptive `r`-query interaction loop for a PRF distinguisher against a salted keyed
function implemented by the oracle program `f`. -/
@[expose] noncomputable def pmacLoop (a : Salt)
    (f : PMACMsg m L → ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) (BitString m))
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool)) :
    ℕ → Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) Bool
  | r, st => do
    match ← B (a, st) with
    | Sum.inr b => return b
    | Sum.inl (msg, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← f msg
        pmacLoop a f B r' (some (st', t))

/-- Real PRF loop evaluating salted RO PMAC with at most `L + 1` oracle queries per call. -/
@[expose] noncomputable def saltedPmacRealLoop (a : Salt) (k : K)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool))
    (r : ℕ) (st : Option (State × BitString m)) :
    ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) Bool :=
  pmacLoop a (saltedPmacEvalM a k) B r st

/-- Ideal PRF loop evaluating a fixed random function `rf : PMACMsg m L -> BitString m`. -/
@[expose] noncomputable def saltedPmacRandLoop (a : Salt) (rf : PMACMsg m L → BitString m)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool))
    (r : ℕ) (st : Option (State × BitString m)) :
    ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) Bool :=
  pmacLoop a (fun msg => pure (rf msg)) B r st

/-- Adaptive `r`-signing-query EUF-CMA loop for salted random-oracle PMAC. -/
@[expose] noncomputable def saltedPmacMacLoop (a : Salt) (k : K)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m))) :
    ℕ → List (PMACMsg m L) → Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) Bool
  | r, log, st => do
    match ← B (a, st) with
    | Sum.inr (msg, t) =>
      let t' ← saltedPmacEvalM a k msg
      return decide (msg ∉ log ∧ t' = t)
    | Sum.inl (msg, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← saltedPmacEvalM a k msg
        saltedPmacMacLoop a k B r' (msg :: log) (some (st', t))

section Experiments

variable [Fintype Salt] [Nonempty Salt]

/-- Real `q`-query PRF experiment for salted random-oracle PMAC. -/
@[expose] noncomputable def saltedPmacRealExp [Fintype K] [Nonempty K] (q : ℕ)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedPmacRealLoop a k B q none

/-- Ideal `q`-query PRF experiment sampling a uniform random function
`rf : PMACMsg m L -> BitString m`. -/
@[expose] noncomputable def saltedPmacRandExp (q : ℕ)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let rf ← ProbOracleComp.sample ($ᵗ (PMACMsg m L → BitString m))
  saltedPmacRandLoop a rf B q none

/-- Adaptive `q`-signing-query EUF-CMA experiment for salted random-oracle PMAC. -/
@[expose] noncomputable def saltedPmacMacExp [Fintype K] [Nonempty K] (q : ℕ)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m))) :
    ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedPmacMacLoop a k B q [] none

section Games

variable [Fintype K]

/-- The `AI-ROM` real PRF game for salted random-oracle PMAC. -/
@[expose] noncomputable def saltedPmacRealGame [Nonempty K] {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (PMACDomain Salt K m L) (BitString m) S
      (Salt × Option (State × BitString m)) ((PMACMsg m L × State) ⊕ Bool)) : Game :=
  open scoped Classical in
  airomGame (saltedPmacRealExp q) A

/-- The `AI-ROM` ideal random-function PRF game for salted random-oracle PMAC. -/
@[expose] noncomputable def saltedPmacRandGame {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (PMACDomain Salt K m L) (BitString m) S
      (Salt × Option (State × BitString m)) ((PMACMsg m L × State) ⊕ Bool)) : Game :=
  open scoped Classical in
  airomGame (saltedPmacRandExp q) A

/-- The `AI-ROM` EUF-CMA game for salted random-oracle PMAC. -/
@[expose] noncomputable def saltedPmacMacGame [Nonempty K] {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (PMACDomain Salt K m L) (BitString m) S
      (Salt × Option (State × BitString m))
      ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m))) : Game :=
  open scoped Classical in
  airomGame (saltedPmacMacExp q) A

end Games

end Experiments

/-! ### Query Bounds -/

/-- `pmacLoop` lifts a per-round `T`-query adversary and `cf`-query function evaluator to
`(r + 1) * T + r * cf` oracle queries. -/
theorem isQueryBounded_pmacLoop {T cf : ℕ} (a : Salt)
    {f : PMACMsg m L → ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) (BitString m)}
    (hf : ∀ msg, (f msg).IsQueryBounded cf)
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × BitString m)),
      (pmacLoop a f B r st).IsQueryBounded ((r + 1) * T + r * cf)
  | 0, st => by
    unfold pmacLoop
    exact ((hB (a, st)).bind (m := 0) fun resp => by cases resp <;> exact .pure _ 0).mono (by simp)
  | r' + 1, st => by
    unfold pmacLoop
    refine ((hB (a, st)).bind (m := cf + ((r' + 1) * T + r' * cf)) fun resp => ?_).mono
      (le_of_eq (by ring))
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      exact (hf p.1).bind fun t => isQueryBounded_pmacLoop a hf hB r' (some (p.2, t))

/-- `saltedPmacRealExp q` makes at most `(q + 1) * T + q * (L + 1)` oracle queries. -/
theorem isQueryBounded_saltedPmacRealExp [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {q T : ℕ}
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPmacRealExp q B).IsQueryBounded ((q + 1) * T + q * (L + 1)) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_pmacLoop (cf := L + 1) a (isQueryBounded_saltedPmacEvalM a k) hB q none).mono
    ?_
  omega

/-- `saltedPmacRandExp q` makes at most `(q + 1) * T` oracle queries. -/
theorem isQueryBounded_saltedPmacRandExp [Fintype Salt] [Nonempty Salt] {q T : ℕ}
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPmacRandExp q B).IsQueryBounded ((q + 1) * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (PMACMsg m L → BitString m))).bind fun rf =>
      isQueryBounded_pmacLoop (cf := 0) a (fun msg => .pure (rf msg) 0) hB q none).mono ?_
  simp

private theorem isQueryBounded_macLoop {T : ℕ} (a : Salt) (k : K)
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (PMACMsg m L)) (st : Option (State × BitString m)),
      (saltedPmacMacLoop a k B r log st).IsQueryBounded ((r + 1) * (T + L + 1))
  | 0, log, st => by
    unfold saltedPmacMacLoop
    refine ((hB (a, st)).bind (m := L + 1) fun resp => ?_).mono
      (by rw [zero_add, one_mul, add_assoc])
    cases resp with
    | inl _ => exact .pure false (L + 1)
    | inr p => exact (isQueryBounded_saltedPmacEvalM a k p.1).bind fun _ => .pure _ 0
  | r' + 1, log, st => by
    unfold saltedPmacMacLoop
    refine ((hB (a, st)).bind (m := L + 1 + (r' + 1) * (T + L + 1)) fun resp => ?_).mono
      (le_of_eq (by ring))
    cases resp with
    | inr p =>
      exact ((isQueryBounded_saltedPmacEvalM a k p.1).bind fun _ => .pure _ 0).mono (by omega)
    | inl p =>
      exact (isQueryBounded_saltedPmacEvalM a k p.1).bind fun t =>
        isQueryBounded_macLoop a k hB r' (p.1 :: log) (some (p.2, t))

/-- `saltedPmacMacExp q` makes at most `(q + 1) * (T + L + 1)` oracle queries. -/
theorem isQueryBounded_saltedPmacMacExp [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {q T : ℕ}
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPmacMacExp q B).IsQueryBounded ((q + 1) * (T + L + 1)) := by
  simpa [saltedPmacMacExp] using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k => isQueryBounded_macLoop a k hB q [] none

end Cslib.Crypto.AIROM.SaltedPMAC
