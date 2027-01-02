/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.Defs

/-!
# Invisibility / Opacity Experiments, Games, and DDH Target Games for Salted Confirmer Signatures

Defines the real-vs-random (`saltedConfirmerInvisRealGame` vs `saltedConfirmerInvisIdealGame`) and
left-vs-right (`saltedConfirmerInvisLRGame`) invisibility / opacity games against distinguishers
without the confirmer secret key `skC` (with `q` adaptive signing queries and a post-challenge
stage), their exact oracle query-count bounds, and the trapdoor-free DDH target games
(`saltedConfirmerInvisDDHRealGame` and `saltedConfirmerInvisDDHRandGame`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedConfirmerSig.ConfirmerMsgPair`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.ConfirmerInvisReply`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.ConfirmerInvisChallenge`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.ConfirmerInvisAction`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.ConfirmerInvisOnline`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.ConfirmerInvisAdversary`: invisibility adversary types.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerInvisRealExp`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerInvisIdealExp`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerInvisLRExp`: invisibility experiments.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerInvisRealGame`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerInvisIdealGame`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerInvisLRGame`: `AI-ROM` invisibility games.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerInvisDDHRealGame`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerInvisDDHRandGame`: trapdoor-free DDH
  target games receiving only `(pkC, uStar, wStar)`.

## Main results

* `Cslib.Crypto.AIROM.SaltedConfirmerSig.isQueryBounded_saltedConfirmerInvisRealExp`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.isQueryBounded_saltedConfirmerInvisIdealExp`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.isQueryBounded_saltedConfirmerInvisLRExp`: query bounds.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.advantage_saltedConfirmerInvisDDH_const`: zero advantage
  of a constant-output adversary in the DDH target games.
-/

namespace Cslib.Crypto.AIROM.SaltedConfirmerSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Invisibility Adversary Records and Experiments -/

section InvisibilityGames

/-- Message pair record for left-vs-right invisibility challenges. -/
public structure ConfirmerMsgPair (M : Type) where
  /-- Left challenge message. -/
  left : M
  /-- Right challenge message. -/
  right : M
  deriving DecidableEq

/-- Per-round reply state delivered to an invisibility distinguisher. -/
public inductive ConfirmerInvisReply (Salt G₀ State : Type) where
  /-- Initial round before any signing or challenge query. -/
  | start
  /-- Reply from an adaptive signing query. -/
  | signReply (state : State) (sig : ConfirmerSig Salt G₀)
  /-- Reply delivering the challenge designated-confirmer signature. -/
  | challengeReply (state : State) (sig : ConfirmerSig Salt G₀)

/-- Per-round input delivered to an invisibility distinguisher (knows `pkS`, `pkC`, `salt`, never
`skC`). -/
public structure ConfirmerInvisChallenge (G₁ G₀ Salt State : Type) where
  /-- Signer public key `pkS`. -/
  pkS : G₁
  /-- Confirmer public key `pkC`. -/
  pkC : G₀
  /-- Public salt. -/
  salt : Salt
  /-- Current stage reply. -/
  reply : ConfirmerInvisReply Salt G₀ State

/-- Adaptive invisibility adversary action. -/
public inductive ConfirmerInvisAction (M State Req : Type) where
  /-- Request a designated-confirmer signature on `msg`, passing `nextState`. -/
  | sign (msg : M) (nextState : State)
  /-- Submit challenge request `req`, passing `nextState`. -/
  | challenge (req : Req) (nextState : State)
  /-- Halt and output distinguishing bit `guess`. -/
  | finish (guess : Bool)

/-- Online adversary type for designated-confirmer invisibility / opacity. -/
public abbrev ConfirmerInvisOnline (F G₀ G₁ Gₜ Salt M State Req : Type) : Type :=
  ConfirmerInvisChallenge G₁ G₀ Salt State →
    ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F)
      (ConfirmerInvisAction M State Req)

/-- `(S, T)`-`AI-ROM` adversary type for designated-confirmer invisibility / opacity. -/
public abbrev ConfirmerInvisAdversary (F G₀ G₁ Gₜ Salt M State Req : Type) (S : ℕ) : Type :=
  AIROMAdversary (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) S
    (ConfirmerInvisChallenge G₁ G₀ Salt State) (ConfirmerInvisAction M State Req)

variable {F G₀ G₁ Gₜ Salt M State Req : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]

/-- Parametric real invisibility loop with challenge selector `sel` and freshness guard `fresh`. -/
@[expose] public noncomputable def saltedConfirmerInvisRealLoop (g₀ : G₀) (g₁ : G₁)
    (sel : Req → M) (fresh : Req → List M → Bool) (skS : Fˣ) (skC : F) (a : Salt)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State Req) :
    ℕ → List M → ConfirmerInvisReply Salt G₀ State →
      ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) Bool
  | rem, log, reply => do
    match ← B ⟨(skS : F) • g₁, skC • g₀, a, reply⟩ with
    | .finish b => return b
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let r ← ProbOracleComp.sample ($ᵗ F)
        let hOut ← ProbOracleComp.query (a, ConfirmerRoTag.msg m)
        let sig : ConfirmerSig Salt G₀ := ⟨a, r • g₀, (skS : F) • hOut.1 + r • (skC • g₀)⟩
        saltedConfirmerInvisRealLoop g₀ g₁ sel fresh skS skC a B rem' (m :: log)
          (.signReply st' sig)
    | .challenge req st' =>
      if fresh req log then
        let r ← ProbOracleComp.sample ($ᵗ F)
        let hOut ← ProbOracleComp.query (a, ConfirmerRoTag.msg (sel req))
        let sig : ConfirmerSig Salt G₀ := ⟨a, r • g₀, (skS : F) • hOut.1 + r • (skC • g₀)⟩
        match ← B ⟨(skS : F) • g₁, skC • g₀, a, .challengeReply st' sig⟩ with
        | .finish b => return b
        | _ => return false
      else return false

/-- Parametric ideal random-signature invisibility loop (returns uniform `(r * g0, v)` on
challenge). -/
@[expose] public noncomputable def saltedConfirmerInvisIdealLoop [Fintype G₀] (g₀ : G₀) (g₁ : G₁)
    (fresh : Req → List M → Bool) (skS : Fˣ) (skC : F) (a : Salt)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State Req) :
    ℕ → List M → ConfirmerInvisReply Salt G₀ State →
      ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) Bool
  | rem, log, reply => do
    match ← B ⟨(skS : F) • g₁, skC • g₀, a, reply⟩ with
    | .finish b => return b
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let r ← ProbOracleComp.sample ($ᵗ F)
        let hOut ← ProbOracleComp.query (a, ConfirmerRoTag.msg m)
        let sig : ConfirmerSig Salt G₀ := ⟨a, r • g₀, (skS : F) • hOut.1 + r • (skC • g₀)⟩
        saltedConfirmerInvisIdealLoop g₀ g₁ fresh skS skC a B rem' (m :: log) (.signReply st' sig)
    | .challenge req st' =>
      if fresh req log then
        let r ← ProbOracleComp.sample ($ᵗ F)
        let v ← ProbOracleComp.sample ($ᵗ G₀)
        let sig : ConfirmerSig Salt G₀ := ⟨a, r • g₀, v⟩
        match ← B ⟨(skS : F) • g₁, skC • g₀, a, .challengeReply st' sig⟩ with
        | .finish b => return b
        | _ => return false
      else return false

/-- Parametric real invisibility experiment. -/
@[expose] public noncomputable def saltedConfirmerInvisSelExp [DecidableEq F] [Fintype Salt]
    [Nonempty Salt] (g₀ : G₀) (g₁ : G₁) (sel : Req → M) (fresh : Req → List M → Bool) (q : ℕ)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State Req) :
    ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) Bool := do
  let skS ← ProbOracleComp.sample ($ᵗ Fˣ)
  let skC ← ProbOracleComp.sample ($ᵗ F)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedConfirmerInvisRealLoop g₀ g₁ sel fresh skS skC a B q [] .start

/-- Parametric ideal random-signature invisibility experiment. -/
@[expose] public noncomputable def saltedConfirmerInvisIdealSelExp [DecidableEq F] [Fintype G₀]
    [Fintype Salt] [Nonempty Salt] (g₀ : G₀) (g₁ : G₁) (fresh : Req → List M → Bool) (q : ℕ)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State Req) :
    ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) Bool := do
  let skS ← ProbOracleComp.sample ($ᵗ Fˣ)
  let skC ← ProbOracleComp.sample ($ᵗ F)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedConfirmerInvisIdealLoop g₀ g₁ fresh skS skC a B q [] .start

/-- Real-vs-random invisibility real experiment (single fresh challenge message `m*`). -/
@[expose] public noncomputable def saltedConfirmerInvisRealExp [DecidableEq F] [Fintype Salt]
    [Nonempty Salt] [DecidableEq M] (g₀ : G₀) (g₁ : G₁) (q : ℕ)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State M) :
    ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) Bool :=
  saltedConfirmerInvisSelExp g₀ g₁ id (fun m log => decide (m ∉ log)) q B

/-- Real-vs-random invisibility ideal random-signature experiment. -/
@[expose] public noncomputable def saltedConfirmerInvisIdealExp [DecidableEq F] [Fintype G₀]
    [Fintype Salt] [Nonempty Salt] [DecidableEq M] (g₀ : G₀) (g₁ : G₁) (q : ℕ)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State M) :
    ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) Bool :=
  saltedConfirmerInvisIdealSelExp g₀ g₁ (fun m log => decide (m ∉ log)) q B

/-- Left-vs-right invisibility experiment (`side = false` signs `left`, `side = true` signs
`right`, requiring both challenge messages unqueried). -/
@[expose] public noncomputable def saltedConfirmerInvisLRExp [DecidableEq F] [Fintype Salt]
    [Nonempty Salt] [DecidableEq M] (g₀ : G₀) (g₁ : G₁) (side : Bool) (q : ℕ)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State (ConfirmerMsgPair M)) :
    ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) Bool :=
  saltedConfirmerInvisSelExp g₀ g₁ (fun p => if side then p.right else p.left)
    (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) q B

/-- The `AI-ROM` real invisibility game. -/
@[expose] public noncomputable def saltedConfirmerInvisRealGame [DecidableEq F] [Fintype G₀]
    [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {S : ℕ}
    (g₀ : G₀) (g₁ : G₁) (q : ℕ) (A : ConfirmerInvisAdversary F G₀ G₁ Gₜ Salt M State M S) : Game :=
  airomGame (saltedConfirmerInvisRealExp g₀ g₁ q) A

/-- The `AI-ROM` ideal random-signature invisibility game. -/
@[expose] public noncomputable def saltedConfirmerInvisIdealGame [DecidableEq F] [Fintype G₀]
    [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {S : ℕ}
    (g₀ : G₀) (g₁ : G₁) (q : ℕ) (A : ConfirmerInvisAdversary F G₀ G₁ Gₜ Salt M State M S) : Game :=
  airomGame (saltedConfirmerInvisIdealExp g₀ g₁ q) A

/-- The `AI-ROM` left-vs-right invisibility game (`side = false` left, `side = true` right). -/
@[expose] public noncomputable def saltedConfirmerInvisLRGame [DecidableEq F] [Fintype G₀]
    [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {S : ℕ}
    (g₀ : G₀) (g₁ : G₁) (side : Bool) (q : ℕ)
    (A : ConfirmerInvisAdversary F G₀ G₁ Gₜ Salt M State (ConfirmerMsgPair M) S) : Game :=
  airomGame (saltedConfirmerInvisLRExp g₀ g₁ side q) A

/-! ### Query Bounds and Trapdoor-Free DDH Target Games -/

private theorem isQueryBounded_invisRealLoop {T : ℕ} (g₀ : G₀) (g₁ : G₁) (sel : Req → M)
    (fresh : Req → List M → Bool) (skS : Fˣ) (skC : F) (a : Salt)
    {B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State Req} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (log : List M) (reply : ConfirmerInvisReply Salt G₀ State),
      (saltedConfirmerInvisRealLoop g₀ g₁ sel fresh skS skC a B rem log reply).IsQueryBounded
        ((rem + 2) * T + (rem + 1))
  | rem, log, reply => by
    unfold saltedConfirmerInvisRealLoop
    have htot : T + ((rem + 1) * T + (rem + 1)) = (rem + 2) * T + (rem + 1) := by ring
    refine ((hB _).bind (m := (rem + 1) * T + (rem + 1)) fun act => ?_).mono htot.le
    cases act with
    | finish b => exact .pure b _
    | challenge req st' =>
      dsimp only
      split_ifs
      · have hch : 0 + (1 + T) ≤ (rem + 1) * T + (rem + 1) := by nlinarith
        refine ((IsQueryBounded.sample ($ᵗ F)).bind (m := 1 + T) fun r =>
          (IsQueryBounded.query (a, ConfirmerRoTag.msg (sel req))).bind (m := T) fun _ =>
            ((hB _).bind (m := 0) fun resp => match resp with
              | .finish b => .pure b 0
              | .sign _ _ => .pure false 0
              | .challenge _ _ => .pure false 0).mono (Nat.add_zero T).le).mono hch
      · exact .pure false _
    | sign m st' =>
      cases rem with
      | zero => exact .pure false _
      | succ rem' =>
        have hstep : 0 + (1 + ((rem' + 2) * T + (rem' + 1))) ≤
            (rem' + 1 + 1) * T + (rem' + 1 + 1) := by nlinarith
        exact ((IsQueryBounded.sample ($ᵗ F)).bind (m := 1 + ((rem' + 2) * T + (rem' + 1))) fun r =>
          (IsQueryBounded.query (a, ConfirmerRoTag.msg m)).bind fun _ =>
            isQueryBounded_invisRealLoop g₀ g₁ sel fresh skS skC a hB rem' (m :: log) _).mono hstep

private theorem isQueryBounded_invisIdealLoop [Fintype G₀] {T : ℕ} (g₀ : G₀) (g₁ : G₁)
    (fresh : Req → List M → Bool) (skS : Fˣ) (skC : F) (a : Salt)
    {B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State Req} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (log : List M) (reply : ConfirmerInvisReply Salt G₀ State),
      (saltedConfirmerInvisIdealLoop g₀ g₁ fresh skS skC a B rem log reply).IsQueryBounded
        ((rem + 2) * T + rem)
  | rem, log, reply => by
    unfold saltedConfirmerInvisIdealLoop
    have htot : T + ((rem + 1) * T + rem) = (rem + 2) * T + rem := by ring
    refine ((hB _).bind (m := (rem + 1) * T + rem) fun act => ?_).mono htot.le
    cases act with
    | finish b => exact .pure b _
    | challenge req st' =>
      dsimp only
      split_ifs
      · have hch : 0 + T ≤ (rem + 1) * T + rem := by nlinarith
        refine ((IsQueryBounded.sample ($ᵗ F)).bind (m := T) fun _ =>
          ((IsQueryBounded.sample ($ᵗ G₀)).bind (m := T) fun _ =>
            ((hB _).bind (m := 0) fun resp => match resp with
              | .finish b => .pure b 0
              | .sign _ _ => .pure false 0
              | .challenge _ _ => .pure false 0).mono (Nat.add_zero T).le).mono
            (Nat.zero_add T).le).mono hch
      · exact .pure false _
    | sign m st' =>
      cases rem with
      | zero => exact .pure false _
      | succ rem' =>
        have hstep : 0 + (1 + ((rem' + 2) * T + rem')) ≤
            (rem' + 1 + 1) * T + (rem' + 1) := by nlinarith
        exact ((IsQueryBounded.sample ($ᵗ F)).bind (m := 1 + ((rem' + 2) * T + rem')) fun r =>
          (IsQueryBounded.query (a, ConfirmerRoTag.msg m)).bind fun _ =>
            isQueryBounded_invisIdealLoop g₀ g₁ fresh skS skC a hB rem' (m :: log) _).mono hstep

/-- `saltedConfirmerInvisSelExp` lifts a per-stage `T`-query adversary to `(q + 2) * T + (q + 1)`
oracle queries. -/
public theorem isQueryBounded_saltedConfirmerInvisSelExp [DecidableEq F] [Fintype Salt]
    [Nonempty Salt] {q T : ℕ} (g₀ : G₀) (g₁ : G₁) (sel : Req → M) (fresh : Req → List M → Bool)
    {B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State Req} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedConfirmerInvisSelExp g₀ g₁ sel fresh q B).IsQueryBounded ((q + 2) * T + (q + 1)) := by
  unfold saltedConfirmerInvisSelExp
  simpa using (IsQueryBounded.sample ($ᵗ Fˣ)).bind fun skS =>
    (IsQueryBounded.sample ($ᵗ F)).bind fun skC =>
      (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
        isQueryBounded_invisRealLoop g₀ g₁ sel fresh skS skC a hB q [] .start

/-- `saltedConfirmerInvisRealExp` lifts a per-stage `T`-query adversary to `(q + 2) * T + (q + 1)`
oracle queries. -/
public theorem isQueryBounded_saltedConfirmerInvisRealExp [DecidableEq F] [Fintype Salt]
    [Nonempty Salt] [DecidableEq M] {q T : ℕ} (g₀ : G₀) (g₁ : G₁)
    {B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State M} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedConfirmerInvisRealExp g₀ g₁ q B).IsQueryBounded ((q + 2) * T + (q + 1)) :=
  isQueryBounded_saltedConfirmerInvisSelExp g₀ g₁ id (fun m log => decide (m ∉ log)) hB

/-- `saltedConfirmerInvisIdealExp` lifts a per-stage `T`-query adversary to `(q + 2) * T + q`
oracle queries. -/
public theorem isQueryBounded_saltedConfirmerInvisIdealExp [DecidableEq F] [Fintype G₀]
    [Fintype Salt] [Nonempty Salt] [DecidableEq M] {q T : ℕ} (g₀ : G₀) (g₁ : G₁)
    {B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State M} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedConfirmerInvisIdealExp g₀ g₁ q B).IsQueryBounded ((q + 2) * T + q) := by
  unfold saltedConfirmerInvisIdealExp saltedConfirmerInvisIdealSelExp
  simpa using (IsQueryBounded.sample ($ᵗ Fˣ)).bind fun skS =>
    (IsQueryBounded.sample ($ᵗ F)).bind fun skC =>
      (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
        isQueryBounded_invisIdealLoop g₀ g₁ (fun m log => decide (m ∉ log)) skS skC a hB q [] .start

/-- `saltedConfirmerInvisLRExp` lifts a per-stage `T`-query adversary to `(q + 2) * T + (q + 1)`
oracle queries. -/
public theorem isQueryBounded_saltedConfirmerInvisLRExp [DecidableEq F] [Fintype Salt]
    [Nonempty Salt] [DecidableEq M] {q T : ℕ} (g₀ : G₀) (g₁ : G₁) (side : Bool)
    {B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State (ConfirmerMsgPair M)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedConfirmerInvisLRExp g₀ g₁ side q B).IsQueryBounded ((q + 2) * T + (q + 1)) :=
  isQueryBounded_saltedConfirmerInvisSelExp (Req := ConfirmerMsgPair M) g₀ g₁
    (fun p => if side then p.right else p.left)
    (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) hB

/-- Trapdoor-free DDH invisibility loop receiving only a DDH triple `(pkC, uStar, wStar)` (never
`skC` or the challenge nonce `r`). -/
@[expose] public noncomputable def saltedConfirmerInvisDDHLoop (g₀ : G₀) (g₁ : G₁)
    (sel : Req → M) (fresh : Req → List M → Bool) (skS : Fˣ) (pkC uStar wStar : G₀) (a : Salt)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State Req) :
    ℕ → List M → ConfirmerInvisReply Salt G₀ State →
      ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) Bool
  | rem, log, reply => do
    match ← B ⟨(skS : F) • g₁, pkC, a, reply⟩ with
    | .finish b => return b
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let r ← ProbOracleComp.sample ($ᵗ F)
        let hOut ← ProbOracleComp.query (a, ConfirmerRoTag.msg m)
        let sig : ConfirmerSig Salt G₀ := ⟨a, r • g₀, (skS : F) • hOut.1 + r • pkC⟩
        saltedConfirmerInvisDDHLoop g₀ g₁ sel fresh skS pkC uStar wStar a B rem' (m :: log)
          (.signReply st' sig)
    | .challenge req st' =>
      if fresh req log then
        let hOut ← ProbOracleComp.query (a, ConfirmerRoTag.msg (sel req))
        let sig : ConfirmerSig Salt G₀ := ⟨a, uStar, (skS : F) • hOut.1 + wStar⟩
        match ← B ⟨(skS : F) • g₁, pkC, a, .challengeReply st' sig⟩ with
        | .finish b => return b
        | _ => return false
      else return false

/-- Trapdoor-free DDH real target game for invisibility: runs `saltedConfirmerInvisDDHLoop` on a
real Diffie-Hellman tuple `(skC * g0, r * g0, (r * skC) * g0)`. -/
@[expose] public noncomputable def saltedConfirmerInvisDDHRealGame [DecidableEq F] [Fintype G₀]
    [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    {P : ℕ} (g₀ : G₀) (g₁ : G₁) (sel : Req → M) (fresh : Req → List M → Bool) (q : ℕ)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State Req) : Game :=
  (PMF.uniformOfFintype F).bind fun skC =>
    (PMF.uniformOfFintype F).bind fun r =>
      bfromGame O (fun B' => do
        let skS ← ProbOracleComp.sample ($ᵗ Fˣ)
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        saltedConfirmerInvisDDHLoop g₀ g₁ sel fresh skS (skC • g₀) (r • g₀) ((r * skC) • g₀)
          a B' q [] .start) B

/-- Trapdoor-free DDH random target game for invisibility: runs `saltedConfirmerInvisDDHLoop` on a
random tuple `(skC * g0, r * g0, z * g0)`. -/
@[expose] public noncomputable def saltedConfirmerInvisDDHRandGame [DecidableEq F] [Fintype G₀]
    [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    {P : ℕ} (g₀ : G₀) (g₁ : G₁) (sel : Req → M) (fresh : Req → List M → Bool) (q : ℕ)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State Req) : Game :=
  (PMF.uniformOfFintype F).bind fun skC =>
    (PMF.uniformOfFintype F).bind fun r =>
      (PMF.uniformOfFintype F).bind fun z =>
        bfromGame O (fun B' => do
          let skS ← ProbOracleComp.sample ($ᵗ Fˣ)
          let a ← ProbOracleComp.sample ($ᵗ Salt)
          saltedConfirmerInvisDDHLoop g₀ g₁ sel fresh skS (skC • g₀) (r • g₀) (z • g₀)
            a B' q [] .start) B

/-- Sanity identity: an adversary that immediately finishes with constant bit `b` has advantage `0`
between `saltedConfirmerInvisDDHRealGame` and `saltedConfirmerInvisDDHRandGame`. -/
public theorem advantage_saltedConfirmerInvisDDH_const [DecidableEq F] [Fintype G₀]
    [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    {P : ℕ} (g₀ : G₀) (g₁ : G₁) (sel : Req → M) (fresh : Req → List M → Bool) (q : ℕ)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P) (b : Bool) :
    Game.advantage
      (saltedConfirmerInvisDDHRealGame (State := State) g₀ g₁ sel fresh q O
        fun _ => pure (.finish b))
      (saltedConfirmerInvisDDHRandGame (State := State) g₀ g₁ sel fresh q O
        fun _ => pure (.finish b)) = 0 := by
  let Bconst : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State Req := fun _ => pure (.finish b)
  have hloop (skS : Fˣ) (pkC u w : G₀) (a : Salt) :
      saltedConfirmerInvisDDHLoop g₀ g₁ sel fresh skS pkC u w a Bconst q [] .start = pure b := by
    rw [saltedConfirmerInvisDDHLoop]
    simp [Bconst]
  have hreal : saltedConfirmerInvisDDHRealGame g₀ g₁ sel fresh q O Bconst = PMF.pure b := by
    unfold saltedConfirmerInvisDDHRealGame bfromGame evalAgainstOracle
    simp only [hloop, run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_const]
  have hrand : saltedConfirmerInvisDDHRandGame g₀ g₁ sel fresh q O Bconst = PMF.pure b := by
    unfold saltedConfirmerInvisDDHRandGame bfromGame evalAgainstOracle
    simp only [hloop, run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_const]
  change Game.advantage (saltedConfirmerInvisDDHRealGame g₀ g₁ sel fresh q O Bconst)
      (saltedConfirmerInvisDDHRandGame g₀ g₁ sel fresh q O Bconst) = 0
  rw [hreal, hrand, Game.advantage_self]

end InvisibilityGames

end Cslib.Crypto.AIROM.SaltedConfirmerSig
