/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core

/-!
# Salted Carter-Wegman-Shoup MAC Definitions in `BF-ROM` and `AI-ROM`

This module defines the salted Carter-Wegman-Shoup universal-hash-then-RO MAC over a salted random
oracle `H : Salt x (K + (K x Digest)) -> KH x Tag` and a keyed hash family `h : KH -> M -> Digest`:

```
k_h = (H (a, Sum.inl k)).1,
MAC_h^H(a, k, m) = (H (a, Sum.inr (k, h k_h m))).2,
```

where `a : Salt` is a uniform public salt, `k : K` is a uniform secret key, `Sum.inl k` derives the
hash key `k_h : KH`, and `Sum.inr (k, d)` evaluates the outer random oracle on the hash digest
`d : Digest`. Pairing `KH x Tag` as the oracle codomain accommodates arbitrary finite nonempty hash
key types `KH` and tag types `Tag` (including `KH = Tag`) without losing independence between the
derived hash key and the outer tag table.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedCWMAC.CwmacDomain`, `Cslib.Crypto.AIROM.SaltedCWMAC.CwmacRange`:
  domain-separated oracle domain and paired `(KH x Tag)` codomain.
* `Cslib.Crypto.AIROM.SaltedCWMAC.saltedCwmacEval`: pure evaluation of `MAC_h^H(a, k, m)`.
* `Cslib.Crypto.AIROM.SaltedCWMAC.cwmacLoop`: shared adaptive `r`-query PRF interaction loop.
* `Cslib.Crypto.AIROM.SaltedCWMAC.saltedCwmacRealLoop`,
  `Cslib.Crypto.AIROM.SaltedCWMAC.saltedCwmacRealExp`,
  `Cslib.Crypto.AIROM.SaltedCWMAC.saltedCwmacRealGame`: real PRF loop, experiment, and `AI-ROM`
  game.
* `Cslib.Crypto.AIROM.SaltedCWMAC.saltedCwmacRandLoop`,
  `Cslib.Crypto.AIROM.SaltedCWMAC.saltedCwmacRandExp`,
  `Cslib.Crypto.AIROM.SaltedCWMAC.saltedCwmacRandGame`: ideal random-function PRF loop, experiment,
  and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedCWMAC.saltedCwmacMacLoop`,
  `Cslib.Crypto.AIROM.SaltedCWMAC.saltedCwmacMacExp`,
  `Cslib.Crypto.AIROM.SaltedCWMAC.saltedCwmacMacGame`: adaptive EUF-CMA (equivalently SUF-CMA for
  deterministic MACs) loop, experiment, and `AI-ROM` game.

## Main results

* `Cslib.Crypto.AIROM.SaltedCWMAC.isQueryBounded_cwmacLoop`,
  `Cslib.Crypto.AIROM.SaltedCWMAC.isQueryBounded_saltedCwmacRealExp`,
  `Cslib.Crypto.AIROM.SaltedCWMAC.isQueryBounded_saltedCwmacRandExp`,
  `Cslib.Crypto.AIROM.SaltedCWMAC.isQueryBounded_saltedCwmacMacExp`: exact query-budget bounds.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedCWMAC

open Cslib.ProbOracleComp
open scoped Probability

/-- Oracle domain for salted Carter-Wegman-Shoup MAC: public salt `a` paired with either a hash-key
derivation query `Sum.inl k` or a tag-evaluation query `Sum.inr (k, d)`. -/
abbrev CwmacDomain (Salt K Digest : Type) : Type :=
  Salt × (K ⊕ (K × Digest))

/-- Paired oracle codomain carrying the hash key `KH` (used on `Sum.inl`) and tag `Tag` (used on
`Sum.inr`). -/
abbrev CwmacRange (KH Tag : Type) : Type :=
  KH × Tag

/-- Extract the secret key coordinate from an oracle query domain element. -/
@[expose] def cwmacKeyOf {Salt K Digest : Type} : CwmacDomain Salt K Digest → K
  | (_, Sum.inl k) => k
  | (_, Sum.inr (k, _)) => k

/-- Extract the public salt coordinate from an oracle query domain element. -/
@[expose] def cwmacSaltOf {Salt K Digest : Type} : CwmacDomain Salt K Digest → Salt
  | (a, _) => a

variable {Salt K KH M Digest Tag State : Type}

/-- Pure evaluation of salted Carter-Wegman-Shoup MAC:
`let kh := (H (a, Sum.inl k)).1; (H (a, Sum.inr (k, h kh m))).2`. -/
@[expose] def saltedCwmacEval (h : KH → M → Digest)
    (H : CwmacDomain Salt K Digest → CwmacRange KH Tag) (a : Salt) (k : K) (m : M) : Tag :=
  (H (a, Sum.inr (k, h (H (a, Sum.inl k)).1 m))).2

/-- Two-query oracle program evaluating salted Carter-Wegman-Shoup MAC on `(a, k, m)`. -/
@[expose] noncomputable def cwmacQueryM (h : KH → M → Digest) (a : Salt) (k : K) (m : M) :
    ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) Tag := do
  let (kh, _) ← ProbOracleComp.query (a, Sum.inl k)
  let (_, tag) ← ProbOracleComp.query (a, Sum.inr (k, h kh m))
  return tag

/-- Shared adaptive `r`-query interaction loop for a PRF distinguisher against a salted keyed
function implemented by the oracle program `f`. -/
@[expose] noncomputable def cwmacLoop (a : Salt)
    (f : M → ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool)) :
    ℕ → Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) Bool
  | r, st => do
    match ← B (a, st) with
    | Sum.inr b => return b
    | Sum.inl (m, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← f m
        cwmacLoop a f B r' (some (st', t))

/-- Real PRF loop evaluating `MAC_h^H(a, k, m)` with two domain-separated oracle queries per call.
-/
@[expose] noncomputable def saltedCwmacRealLoop (h : KH → M → Digest) (a : Salt) (k : K)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool))
    (r : ℕ) (st : Option (State × Tag)) :
    ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) Bool :=
  cwmacLoop a (cwmacQueryM h a k) B r st

/-- Ideal PRF loop evaluating a fixed random function `rf : M -> Tag`. -/
@[expose] noncomputable def saltedCwmacRandLoop (a : Salt) (rf : M → Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool))
    (r : ℕ) (st : Option (State × Tag)) :
    ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) Bool :=
  cwmacLoop a (fun m => pure (rf m)) B r st

/-- Adaptive `r`-signing-query EUF-CMA loop for salted Carter-Wegman-Shoup MAC. -/
@[expose] noncomputable def saltedCwmacMacLoop [DecidableEq M] [DecidableEq Tag]
    (h : KH → M → Digest) (a : Salt) (k : K)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ (M × Tag))) :
    ℕ → List M → Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) Bool
  | r, log, st => do
    match ← B (a, st) with
    | Sum.inr (m, t) =>
      let t' ← cwmacQueryM h a k m
      return decide (m ∉ log ∧ t' = t)
    | Sum.inl (m, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← cwmacQueryM h a k m
        saltedCwmacMacLoop h a k B r' (m :: log) (some (st', t))

section Experiments

variable [Fintype Salt] [Nonempty Salt]

/-- Real `q`-query PRF experiment for salted Carter-Wegman-Shoup MAC. -/
@[expose] noncomputable def saltedCwmacRealExp [Fintype K] [Nonempty K]
    (h : KH → M → Digest) (q : ℕ)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedCwmacRealLoop h a k B q none

/-- Ideal `q`-query PRF experiment sampling a uniform random function `rf : M -> Tag`. -/
@[expose] noncomputable def saltedCwmacRandExp [Fintype M] [DecidableEq M]
    [Fintype Tag] [Nonempty Tag] (q : ℕ)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let rf ← ProbOracleComp.sample ($ᵗ (M → Tag))
  saltedCwmacRandLoop a rf B q none

/-- Adaptive `q`-signing-query EUF-CMA experiment for salted Carter-Wegman-Shoup MAC. -/
@[expose] noncomputable def saltedCwmacMacExp [Fintype K] [Nonempty K]
    [DecidableEq M] [DecidableEq Tag] (h : KH → M → Digest) (q : ℕ)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ (M × Tag))) :
    ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedCwmacMacLoop h a k B q [] none

section Games

variable [DecidableEq Salt] [Fintype K] [DecidableEq K]
  [Fintype KH] [Nonempty KH] [Fintype Digest] [DecidableEq Digest]
  [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]

/-- The `AI-ROM` real PRF game for salted Carter-Wegman-Shoup MAC. -/
@[expose] noncomputable def saltedCwmacRealGame [Nonempty K] {S : ℕ}
    (h : KH → M → Digest) (q : ℕ)
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) S
      (Salt × Option (State × Tag)) ((M × State) ⊕ Bool)) : Game :=
  airomGame (saltedCwmacRealExp h q) A

/-- The `AI-ROM` ideal random-function PRF game for salted Carter-Wegman-Shoup MAC. -/
@[expose] noncomputable def saltedCwmacRandGame [Fintype M] {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) S
      (Salt × Option (State × Tag)) ((M × State) ⊕ Bool)) : Game :=
  airomGame (saltedCwmacRandExp q) A

/-- The `AI-ROM` EUF-CMA game for salted Carter-Wegman-Shoup MAC. -/
@[expose] noncomputable def saltedCwmacMacGame [Nonempty K] {S : ℕ}
    (h : KH → M → Digest) (q : ℕ)
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) S
      (Salt × Option (State × Tag)) ((M × State) ⊕ (M × Tag))) : Game :=
  airomGame (saltedCwmacMacExp h q) A

end Games

end Experiments

/-! ### Query Bounds -/

/-- `cwmacQueryM` makes at most `2` oracle queries. -/
theorem isQueryBounded_cwmacQueryM (h : KH → M → Digest) (a : Salt) (k : K) (m : M) :
    (cwmacQueryM (Tag := Tag) h a k m).IsQueryBounded 2 := by
  unfold cwmacQueryM
  exact ((IsQueryBounded.query
      (spec := fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
      (a, Sum.inl k)).bind (m := 1) fun p =>
    (IsQueryBounded.query (spec := fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
      (a, Sum.inr (k, h p.1 m))).bind (m := 0) fun q => .pure q.2 0).mono (by omega)

/-- `cwmacLoop` lifts a per-round `T`-query adversary and `cf`-query function evaluator to
`(r + 1) * T + r * cf` oracle queries. -/
theorem isQueryBounded_cwmacLoop {T cf : ℕ} (a : Salt)
    {f : M → ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) Tag}
    (hf : ∀ m, (f m).IsQueryBounded cf)
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × Tag)),
      (cwmacLoop a f B r st).IsQueryBounded ((r + 1) * T + r * cf)
  | 0, st => by
    unfold cwmacLoop
    exact ((hB (a, st)).bind (m := 0) fun resp => by cases resp <;> exact .pure _ 0).mono (by simp)
  | r' + 1, st => by
    unfold cwmacLoop
    refine ((hB (a, st)).bind (m := cf + ((r' + 1) * T + r' * cf)) fun resp => ?_).mono
      (le_of_eq (by ring))
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      exact (hf p.1).bind fun t => isQueryBounded_cwmacLoop a hf hB r' (some (p.2, t))

/-- `saltedCwmacRealExp h q` makes at most `(q + 1) * T + 2 * q` oracle queries. -/
theorem isQueryBounded_saltedCwmacRealExp [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (h : KH → M → Digest) {q T : ℕ}
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCwmacRealExp h q B).IsQueryBounded ((q + 1) * T + 2 * q) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_cwmacLoop (cf := 2) a (isQueryBounded_cwmacQueryM h a k) hB q none).mono ?_
  omega

/-- `saltedCwmacRandExp q` makes at most `(q + 1) * T` oracle queries. -/
theorem isQueryBounded_saltedCwmacRandExp [Fintype Salt] [Nonempty Salt]
    [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] {q T : ℕ}
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCwmacRandExp q B).IsQueryBounded ((q + 1) * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (M → Tag))).bind fun rf =>
      isQueryBounded_cwmacLoop (cf := 0) a (fun m => .pure (rf m) 0) hB q none).mono ?_
  simp

private theorem isQueryBounded_macLoop [DecidableEq M] [DecidableEq Tag] {T : ℕ}
    (h : KH → M → Digest) (a : Salt) (k : K)
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ (M × Tag))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × Tag)),
      (saltedCwmacMacLoop h a k B r log st).IsQueryBounded ((r + 1) * (T + 2))
  | 0, log, st => by
    unfold saltedCwmacMacLoop
    refine ((hB (a, st)).bind (m := 2) fun resp => ?_).mono (by simp)
    cases resp with
    | inl _ => exact .pure false 2
    | inr p => exact (isQueryBounded_cwmacQueryM h a k p.1).bind fun _ => .pure _ 0
  | r' + 1, log, st => by
    unfold saltedCwmacMacLoop
    refine ((hB (a, st)).bind (m := 2 + (r' + 1) * (T + 2)) fun resp => ?_).mono
      (le_of_eq (by ring))
    cases resp with
    | inr p =>
      exact ((isQueryBounded_cwmacQueryM h a k p.1).bind (m := 0) fun _ => .pure _ 0).mono
        (by omega)
    | inl p =>
      exact ((isQueryBounded_cwmacQueryM h a k p.1).bind (m := (r' + 1) * (T + 2)) fun t =>
        isQueryBounded_macLoop h a k hB r' (p.1 :: log) (some (p.2, t))).mono (by omega)

/-- `saltedCwmacMacExp h q` makes at most `(q + 1) * (T + 2)` oracle queries. -/
theorem isQueryBounded_saltedCwmacMacExp [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [DecidableEq M] [DecidableEq Tag] (h : KH → M → Digest) {q T : ℕ}
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ (M × Tag))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCwmacMacExp h q B).IsQueryBounded ((q + 1) * (T + 2)) := by
  simpa [saltedCwmacMacExp] using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k => isQueryBounded_macLoop h a k hB q [] none

end Cslib.Crypto.AIROM.SaltedCWMAC
