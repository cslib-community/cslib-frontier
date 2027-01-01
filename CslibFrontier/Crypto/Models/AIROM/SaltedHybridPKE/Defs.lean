/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState

/-!
# Salted Random-Oracle Hybrid KEM-DEM PKE: Definitions and Query Bounds

This module defines a domain-separated, salted random-oracle hybrid KEM-DEM public-key encryption
scheme built from an abstract trapdoor bijection `fwd pk : X -> X` (with trapdoor inverse
`inv sk : X -> X`) and a salted random oracle
`H : Salt x PK x (X + X x BitString n) -> BitString n`.

Under public salt `a : Salt`, public key `pk : PK`, random seed `x : X`, and message
`m : BitString n`:
* `c_0 = fwd pk x` encapsulates the seed `x`.
* `c_1 = m + H (a, pk, Sum.inl x)` masks the message coordinatewise (XOR on `BitString n`).
* `tag = H (a, pk, Sum.inr (x, c_1))` authenticates `c_1` under the encapsulated seed `x`.

Decryption recovers `x = inv sk c_0`, verifies `tag = H (a, pk, Sum.inr (x, c_1))`, and returns
`some (c_1 + H (a, pk, Sum.inl x))` on success.

The security games and the forward-only one-wayness inversion game `saltedOWFInvExperiment` depend
only on `pkGen : ProbComp PK` and `fwd : PK -> X -> X`; neither `SK` nor `inv` appears in any
security experiment.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedHybridInput`, `Cslib.Crypto.AIROM.SaltedHybridDomain`,
  `Cslib.Crypto.AIROM.SaltedHybridCiphertext`: domain-separated oracle domain and ciphertext type.
* `Cslib.Crypto.AIROM.TrapdoorBijection`: abstract trapdoor bijection with key generator.
* `Cslib.Crypto.AIROM.saltedHybridPKEEnc`, `Cslib.Crypto.AIROM.saltedHybridPKEDec`: encryption and
  decryption procedures.
* `Cslib.Crypto.AIROM.SaltedHybridOnline`, `Cslib.Crypto.AIROM.SaltedHybridAdversary`: two-stage
  online and `AI-ROM` adversary interfaces.
* `Cslib.Crypto.AIROM.saltedOWFInvExperiment`: forward-only one-wayness inversion experiment.
* `Cslib.Crypto.AIROM.saltedHybridPKERealExp`, `Cslib.Crypto.AIROM.saltedHybridPKERandExp`,
  `Cslib.Crypto.AIROM.saltedHybridPKELRExp`: `IND$-CPA` and left-vs-right `IND-CPA` experiments.
* `Cslib.Crypto.AIROM.saltedHybridPKERealGame`, `Cslib.Crypto.AIROM.saltedHybridPKERandGame`,
  `Cslib.Crypto.AIROM.saltedHybridPKELRGame`: corresponding `AI-ROM` games.
* `Cslib.Crypto.AIROM.extractCand`, `Cslib.Crypto.AIROM.hybridInvRed`: explicit `2 * T`-query
  inversion reduction (independent of `P`, `O`, advice, message selector, and `sk`).

## Main results

* `Cslib.Crypto.AIROM.TrapdoorBijection.fwd_inv`: right-inverse identity derived from bijectivity.
* `Cslib.Crypto.AIROM.saltedHybridPKE_dec_enc`: exact decryption correctness.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedHybridPKERealExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedHybridPKERandExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedHybridPKELRExp`: experiment query bounds.
* `Cslib.Crypto.AIROM.isQueryBounded_hybridInvRed`: query bound (`2 * T`) for `hybridInvRed`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Domain-Separated Salted Hybrid KEM-DEM Scheme -/

/-- Per-`(salt, pk)` oracle input: `Sum.inl x` derives the encryption mask and
`Sum.inr (x, c_1)` derives the authentication tag binding the masked body `c_1` to `x`. -/
public abbrev SaltedHybridInput (X : Type) (n : ℕ) : Type := X ⊕ (X × BitString n)

/-- Full domain of the salted hybrid KEM-DEM random oracle `H (a, pk, inp)`. -/
public abbrev SaltedHybridDomain (Salt PK X : Type) (n : ℕ) : Type :=
  Salt × PK × SaltedHybridInput X n

/-- Ciphertext of the salted hybrid KEM-DEM PKE scheme. -/
public structure SaltedHybridCiphertext (X : Type) (n : ℕ) where
  /-- KEM encapsulation `fwd pk x` of the uniform seed `x`. -/
  kem : X
  /-- Masked message body `m + H (a, pk, Sum.inl x)`. -/
  body : BitString n
  /-- Authentication tag `H (a, pk, Sum.inr (x, body))`. -/
  tag : BitString n
  deriving DecidableEq

/-- An abstract trapdoor bijection family on `X` with key-pair generator `keygen`. -/
public structure TrapdoorBijection (PK SK X : Type) where
  /-- Public forward bijection `x |-> fwd pk x`. -/
  fwd : PK → X → X
  /-- Trapdoor inverse `y |-> inv sk y`. -/
  inv : SK → X → X
  /-- Randomized key-pair generator producing `(pk, sk)`. -/
  keygen : ProbComp (PK × SK)
  /-- Every public key induces a bijection on `X`. -/
  fwd_bijective : ∀ pk, Function.Bijective (fwd pk)
  /-- Trapdoor inversion recovers `x` on every generated key pair. -/
  inv_fwd : ∀ p ∈ (ProbComp.eval keygen).support, ∀ x, inv p.2 (fwd p.1 x) = x

/-- On every generated key pair, `fwd pk` is also a left inverse to `inv sk`. -/
public theorem TrapdoorBijection.fwd_inv {PK SK X : Type} (tb : TrapdoorBijection PK SK X)
    {p : PK × SK} (hp : p ∈ (ProbComp.eval tb.keygen).support) (y : X) :
    tb.fwd p.1 (tb.inv p.2 y) = y := by
  obtain ⟨x, rfl⟩ := (tb.fwd_bijective p.1).2 y
  rw [tb.inv_fwd p hp x]

/-- Encrypt `m` under salt `a`, public key `pk`, random oracle `H`, and seed `x`. -/
@[expose] public def saltedHybridPKEEnc {Salt PK X : Type} {n : ℕ} (fwd : PK → X → X)
    (a : Salt) (pk : PK) (H : SaltedHybridDomain Salt PK X n → BitString n)
    (x : X) (m : BitString n) : SaltedHybridCiphertext X n :=
  let c₁ := m + H (a, pk, Sum.inl x)
  ⟨fwd pk x, c₁, H (a, pk, Sum.inr (x, c₁))⟩

/-- Decrypt `ct` under salt `a`, key pair `(pk, sk)`, and random oracle `H`. -/
@[expose] public def saltedHybridPKEDec {Salt PK SK X : Type} {n : ℕ} (inv : SK → X → X)
    (a : Salt) (pk : PK) (sk : SK) (H : SaltedHybridDomain Salt PK X n → BitString n)
    (ct : SaltedHybridCiphertext X n) : Option (BitString n) :=
  let x := inv sk ct.kem
  if ct.tag = H (a, pk, Sum.inr (x, ct.body)) then
    some (ct.body + H (a, pk, Sum.inl x))
  else none

/-- **Correctness.** Honest decryption always recovers the encrypted message. -/
@[simp] public theorem saltedHybridPKE_dec_enc {Salt PK SK X : Type} {n : ℕ}
    (tb : TrapdoorBijection PK SK X) (a : Salt) {p : PK × SK}
    (hp : p ∈ (ProbComp.eval tb.keygen).support)
    (H : SaltedHybridDomain Salt PK X n → BitString n) (x : X) (m : BitString n) :
    saltedHybridPKEDec tb.inv a p.1 p.2 H (saltedHybridPKEEnc tb.fwd a p.1 H x m) = some m := by
  simp [saltedHybridPKEDec, saltedHybridPKEEnc, tb.inv_fwd p hp x, BitString.add_cancel_right]

/-! ### Adversary Interfaces and Security Experiments -/

/-- Two-stage online adversary receiving `(a, pk)` in round 1 (returning `(req, st)` or aborting
with a final output) and `(a, pk, some (st, ct))` in round 2. -/
public abbrev SaltedHybridOnline (Salt PK X State Req β : Type) (n : ℕ) : Type :=
  Salt × PK × Option (State × SaltedHybridCiphertext X n) →
    ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) ((Req × State) ⊕ β)

/-- `(S, T)`-`AI-ROM` adversary type for two-stage salted hybrid KEM-DEM games. -/
public abbrev SaltedHybridAdversary (Salt PK X State Req β : Type) (n S : ℕ) : Type :=
  AIROMAdversary (SaltedHybridDomain Salt PK X n) (BitString n) S
    (Salt × PK × Option (State × SaltedHybridCiphertext X n)) ((Req × State) ⊕ β)

/-- Forward-only one-wayness inversion experiment against `(pkGen, fwd)`: sample public salt
`a`, public key `pk` from `pkGen`, and uniform seed `x` from `X`, then check if
`B (a, pk, fwd pk x)` recovers `x`. Neither `SK` nor `inv` appears in this game. -/
@[expose] public noncomputable def saltedOWFInvExperiment {Salt PK X Inp R : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] [DecidableEq X]
    (pkGen : ProbComp PK) (fwd : PK → X → X)
    (B : Salt × PK × X → ProbOracleComp (fun _ : Salt × PK × Inp => R) X) :
    ProbOracleComp (fun _ : Salt × PK × Inp => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk ← ProbOracleComp.sample pkGen
  let x ← ProbOracleComp.sample ($ᵗ X)
  let x' ← B (a, pk, fwd pk x)
  return decide (x' = x)

/-- Real two-stage encryption experiment parameterized by `sel : Req -> BitString n`. -/
@[expose] public noncomputable def saltedHybridPKERealSelExp
    {Salt PK X State Req : Type} {n : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X]
    (pkGen : ProbComp PK) (fwd : PK → X → X) (sel : Req → BitString n)
    (B : SaltedHybridOnline Salt PK X State Req Bool n) :
    ProbOracleComp (fun _ : Salt × PK × SaltedHybridInput X n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk ← ProbOracleComp.sample pkGen
  match ← B (a, pk, none) with
  | .inr b => pure b
  | .inl (req, st) => do
    let x ← ProbOracleComp.sample ($ᵗ X)
    let pad ← ProbOracleComp.query (a, pk, Sum.inl x)
    let c₁ := sel req + pad
    let tag ← ProbOracleComp.query (a, pk, Sum.inr (x, c₁))
    match ← B (a, pk, some (st, ⟨fwd pk x, c₁, tag⟩)) with
    | .inr b => pure b
    | .inl _ => pure false

/-- Real two-stage `IND$-CPA` experiment. -/
@[expose] public noncomputable def saltedHybridPKERealExp
    {Salt PK X State : Type} {n : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X]
    (pkGen : ProbComp PK) (fwd : PK → X → X)
    (B : SaltedHybridOnline Salt PK X State (BitString n) Bool n) :
    ProbOracleComp (fun _ : Salt × PK × SaltedHybridInput X n => BitString n) Bool :=
  saltedHybridPKERealSelExp pkGen fwd id B

/-- Ideal two-stage `IND$-CPA` experiment: keep the honest KEM component `fwd pk x` and replace
both body and tag with independent uniform bit strings. Because `ct.kem = fwd pk x` is retained
verbatim, full ciphertext pseudorandomness (including `ct.kem`) requires bijective `fwd pk`. -/
@[expose] public noncomputable def saltedHybridPKERandExp
    {Salt PK X State Req : Type} {n : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X]
    (pkGen : ProbComp PK) (fwd : PK → X → X)
    (B : SaltedHybridOnline Salt PK X State Req Bool n) :
    ProbOracleComp (fun _ : Salt × PK × SaltedHybridInput X n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk ← ProbOracleComp.sample pkGen
  match ← B (a, pk, none) with
  | .inr b => pure b
  | .inl (_, st) => do
    let x ← ProbOracleComp.sample ($ᵗ X)
    let c₁ ← ProbOracleComp.sample ($ᵗ BitString n)
    let tag ← ProbOracleComp.sample ($ᵗ BitString n)
    match ← B (a, pk, some (st, ⟨fwd pk x, c₁, tag⟩)) with
    | .inr b => pure b
    | .inl _ => pure false

/-- Two-stage left-vs-right `IND-CPA` experiment (`false` encrypts left, `true` encrypts right). -/
@[expose] public noncomputable def saltedHybridPKELRExp
    {Salt PK X State : Type} {n : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X]
    (pkGen : ProbComp PK) (fwd : PK → X → X) (side : Bool)
    (B : SaltedHybridOnline Salt PK X State (BitString n × BitString n) Bool n) :
    ProbOracleComp (fun _ : Salt × PK × SaltedHybridInput X n => BitString n) Bool :=
  saltedHybridPKERealSelExp pkGen fwd (fun p => if side then p.2 else p.1) B

section Games

variable {Salt PK X State : Type} {n S : ℕ}
  [Fintype Salt] [Nonempty Salt] [Fintype PK] [Fintype X] [Nonempty X]

/-- The `AI-ROM` real `IND$-CPA` game. -/
@[expose] public noncomputable def saltedHybridPKERealGame
    (pkGen : ProbComp PK) (fwd : PK → X → X)
    (A : SaltedHybridAdversary Salt PK X State (BitString n) Bool n S) : Game :=
  open scoped Classical in airomGame (saltedHybridPKERealExp pkGen fwd) A

/-- The `AI-ROM` ideal `IND$-CPA` game. -/
@[expose] public noncomputable def saltedHybridPKERandGame
    (pkGen : ProbComp PK) (fwd : PK → X → X)
    (A : SaltedHybridAdversary Salt PK X State (BitString n) Bool n S) : Game :=
  open scoped Classical in airomGame (saltedHybridPKERandExp pkGen fwd) A

/-- The `AI-ROM` left-vs-right `IND-CPA` game. -/
@[expose] public noncomputable def saltedHybridPKELRGame
    (pkGen : ProbComp PK) (fwd : PK → X → X) (side : Bool)
    (A : SaltedHybridAdversary Salt PK X State (BitString n × BitString n) Bool n S) : Game :=
  open scoped Classical in airomGame (saltedHybridPKELRExp pkGen fwd side) A

end Games

/-! ### Query Bounds -/

section QueryBounds

variable {Salt PK X State Req : Type} {n T : ℕ}
  [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X]

private theorem isQueryBounded_realSelExp (pkGen : ProbComp PK) (fwd : PK → X → X)
    (sel : Req → BitString n) {B : SaltedHybridOnline Salt PK X State Req Bool n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHybridPKERealSelExp pkGen fwd sel B).IsQueryBounded (2 * T + 2) := by
  unfold saltedHybridPKERealSelExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := 2 * T + 2) fun a =>
    ((IsQueryBounded.sample pkGen).bind (m := 2 * T + 2) fun pk =>
      ((hB (a, pk, none)).bind (m := T + 2) fun resp => by
        cases resp with
        | inr b => exact .pure b _
        | inl p =>
          rw [show T + 2 = 0 + (1 + (1 + (T + 0))) by omega]
          exact (IsQueryBounded.sample ($ᵗ X)).bind fun x =>
            (IsQueryBounded.query (a, pk, Sum.inl x)).bind fun pad =>
              (IsQueryBounded.query (a, pk, Sum.inr (x, sel p.1 + pad))).bind fun tag =>
                (hB (a, pk, some (p.2, ⟨fwd pk x, sel p.1 + pad, tag⟩))).bind fun r2 => by
                  cases r2 <;> exact .pure _ 0).mono (by omega)).mono (by omega)).mono (by omega)

/-- `saltedHybridPKERealExp` lifts a per-round `T`-query adversary to `2 * T + 2` queries. -/
public theorem isQueryBounded_saltedHybridPKERealExp (pkGen : ProbComp PK) (fwd : PK → X → X)
    {B : SaltedHybridOnline Salt PK X State (BitString n) Bool n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHybridPKERealExp pkGen fwd B).IsQueryBounded (2 * T + 2) :=
  isQueryBounded_realSelExp pkGen fwd id hB

/-- `saltedHybridPKERandExp` lifts a per-round `T`-query adversary to `2 * T` queries. -/
public theorem isQueryBounded_saltedHybridPKERandExp (pkGen : ProbComp PK) (fwd : PK → X → X)
    {B : SaltedHybridOnline Salt PK X State Req Bool n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHybridPKERandExp pkGen fwd B).IsQueryBounded (2 * T) := by
  unfold saltedHybridPKERandExp
  have h1 : ∀ a pk (p : Req × State),
      ProbOracleComp.IsQueryBounded
        (do
          let x ← ProbOracleComp.sample ($ᵗ X)
          let c₁ ← ProbOracleComp.sample ($ᵗ BitString n)
          let tag ← ProbOracleComp.sample ($ᵗ BitString n)
          match ← B (a, pk, some (p.2, ⟨fwd pk x, c₁, tag⟩)) with
          | .inr b => pure b
          | .inl _ => pure false :
          ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) Bool) T :=
    fun a pk p => by
      refine ((IsQueryBounded.sample ($ᵗ X)).bind (m := T) fun x => ?_).mono (Nat.zero_add T).le
      refine ((IsQueryBounded.sample ($ᵗ BitString n)).bind (m := T) fun c₁ => ?_).mono
        (Nat.zero_add T).le
      refine ((IsQueryBounded.sample ($ᵗ BitString n)).bind (m := T) fun tag => ?_).mono
        (Nat.zero_add T).le
      exact ((hB (a, pk, some (p.2, ⟨fwd pk x, c₁, tag⟩))).bind (m := 0) fun r2 => by
        cases r2 <;> exact .pure _ 0).mono (Nat.add_zero T).le
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := 2 * T) fun a => ?_).mono
    (Nat.zero_add _).le
  refine ((IsQueryBounded.sample pkGen).bind (m := 2 * T) fun pk => ?_).mono (Nat.zero_add _).le
  refine ((hB (a, pk, none)).bind (m := T) fun resp => ?_).mono (by omega)
  cases resp with
  | inr b => exact .pure b T
  | inl p => exact h1 a pk p

/-- `saltedHybridPKELRExp` lifts a per-round `T`-query adversary to `2 * T + 2` queries. -/
public theorem isQueryBounded_saltedHybridPKELRExp (pkGen : ProbComp PK) (fwd : PK → X → X)
    (side : Bool)
    {B : SaltedHybridOnline Salt PK X State (BitString n × BitString n) Bool n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHybridPKELRExp pkGen fwd side B).IsQueryBounded (2 * T + 2) := by
  unfold saltedHybridPKELRExp
  exact isQueryBounded_realSelExp (Req := BitString n × BitString n) pkGen fwd
    (fun p => if side then p.2 else p.1) hB

end QueryBounds

/-! ### Explicit `2 * T`-Query Inversion Reduction -/

section Reduction

variable {Salt PK X State Req β : Type} {n : ℕ}

private abbrev logHandler {Q R : Type} :
    Q → StateT (List (Q × R)) (ProbOracleComp (fun _ : Q => R)) R :=
  fun q s => ProbOracleComp.query q >>= fun r => pure (r, s ++ [(q, r)])

private theorem isQueryBounded_logHandler {Q R : Type} (q : Q) (s : List (Q × R)) :
    (logHandler q s).IsQueryBounded 1 :=
  (IsQueryBounded.query q).bind fun r => .pure (r, s ++ [(q, r)]) 0

/-- Extract the seed component of the `i`-th logged query on slice `(a, pk)`. -/
@[expose] public noncomputable def extractCand [Nonempty X] [DecidableEq Salt] [DecidableEq PK]
    (a : Salt) (pk : PK)
    (log : List (SaltedHybridDomain Salt PK X n × BitString n)) (i : ℕ) : X :=
  match log[i]? with
  | some ((a', pk', inp), _) =>
    if a' = a ∧ pk' = pk then Sum.elim id Prod.fst inp else Classical.choice ‹Nonempty X›
  | none => Classical.choice ‹Nonempty X›

/-- Uniform `2 * T`-query inversion reduction for two-stage salted hybrid KEM-DEM adversaries,
independent of `P`, `O`, advice, message selector, and trapdoor `sk`. -/
@[expose] public noncomputable def hybridInvRed [Nonempty X] [DecidableEq Salt] [DecidableEq PK]
    (T : ℕ) (B : SaltedHybridOnline Salt PK X State Req β n) :
    Salt × PK × X → ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) X :=
  fun (a, pk, y) =>
    (ProbOracleComp.simulateState
      (fun q s => ProbOracleComp.query q >>= fun r => pure (r, s ++ [(q, r)]))
      (B (a, pk, none))).run [] >>= fun (resp, log₁) =>
      (match resp with
        | .inr _ => pure log₁
        | .inl (_, st) =>
          ProbOracleComp.sample ($ᵗ BitString n) >>= fun c₁ =>
            ProbOracleComp.sample ($ᵗ BitString n) >>= fun tag =>
              (ProbOracleComp.simulateState
                (fun q s => ProbOracleComp.query q >>= fun r => pure (r, s ++ [(q, r)]))
                (B (a, pk, some (st, ⟨y, c₁, tag⟩)))).run [] >>= fun (_, log₂) =>
                pure (log₁ ++ log₂)) >>= fun log =>
        match T with
        | 0 => pure (Classical.choice ‹Nonempty X›)
        | T' + 1 =>
          ProbOracleComp.sample ($ᵗ Fin (2 * (T' + 1))) >>= fun idx =>
            pure (extractCand a pk log idx.val)

/-- `hybridInvRed T B` makes at most `2 * T` oracle queries on every input. -/
public theorem isQueryBounded_hybridInvRed [Nonempty X] [DecidableEq Salt] [DecidableEq PK]
    {T : ℕ} {B : SaltedHybridOnline Salt PK X State Req β n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (hybridInvRed T B c).IsQueryBounded (2 * T) := fun (a, pk, y) => by
  unfold hybridInvRed
  have hlog : ∀ c, ((ProbOracleComp.simulateState logHandler (B c)).run []).IsQueryBounded T :=
    fun c => by
      simpa only [one_mul] using
        ProbOracleComp.simulateState_isQueryBounded logHandler isQueryBounded_logHandler (hB c) []
  refine ((hlog (a, pk, none)).bind (m := T) fun (resp, log₁) => ?_).mono (by omega)
  have hmid : (match resp with
      | .inr _ => pure log₁
      | .inl (_, st) =>
        ProbOracleComp.sample ($ᵗ BitString n) >>= fun c₁ =>
          ProbOracleComp.sample ($ᵗ BitString n) >>= fun tag =>
            (ProbOracleComp.simulateState logHandler
              (B (a, pk, some (st, ⟨y, c₁, tag⟩)))).run [] >>= fun (_, log₂) =>
              pure (log₁ ++ log₂) :
      ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) _).IsQueryBounded T :=
    match resp with
    | .inr _ => .pure log₁ T
    | .inl (_, st) =>
      ((IsQueryBounded.sample ($ᵗ BitString n)).bind (m := T) fun c₁ =>
        ((IsQueryBounded.sample ($ᵗ BitString n)).bind (m := T) fun tag =>
          ((hlog (a, pk, some (st, ⟨y, c₁, tag⟩))).bind (m := 0)
            fun (_, log₂) => .pure (log₁ ++ log₂) 0).mono (Nat.add_zero T).le).mono
          (Nat.zero_add T).le).mono (Nat.zero_add T).le
  refine (hmid.bind (m := 0) fun log => ?_).mono (Nat.add_zero T).le
  cases T with
  | zero => exact .pure _ 0
  | succ T' => exact (IsQueryBounded.sample ($ᵗ Fin (2 * (T' + 1)))).bind fun _ => .pure _ 0

end Reduction

end Cslib.Crypto.AIROM
