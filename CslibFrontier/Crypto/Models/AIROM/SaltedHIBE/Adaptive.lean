/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.TargetBDH

/-!
# Salted Random-Oracle HIBE: Adaptive-ID IND-CPA Experiments, Games, and Target BDH Games

Defines the adaptive-ID (`IND$-CPA` and left-vs-right `IND-CPA`) experiments, `AI-ROM` games,
selective-wrapper reduction `hibeAdaptToSel`, and adaptive-ID `BDH` target games for depth-`L`
salted Gentry-Silverberg HIBE, where the adversary chooses the challenge identity `target :
HibeId L Id` adaptively after pre-challenge key extractions (subject to no prior extraction being a
prefix of `target`) and continues with post-challenge non-prefix extractions.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedHIBE.SaltedHibeAdaptQuery`,
  `Cslib.Crypto.AIROM.SaltedHIBE.SaltedHibeAdaptOnline`,
  `Cslib.Crypto.AIROM.SaltedHIBE.SaltedHibeAdaptAdversary`: adaptive-ID adversary interfaces.
* `Cslib.Crypto.AIROM.SaltedHIBE.hibeAdaptPostLoop`,
  `Cslib.Crypto.AIROM.SaltedHIBE.hibeAdaptPreLoop`,
  `Cslib.Crypto.AIROM.SaltedHIBE.saltedHibeAdaptRealExp`,
  `Cslib.Crypto.AIROM.SaltedHIBE.saltedHibeAdaptRandExp`,
  `Cslib.Crypto.AIROM.SaltedHIBE.saltedHibeAdaptLRExp`: adaptive-ID experiments.
* `Cslib.Crypto.AIROM.SaltedHIBE.saltedHibeAdaptRealGame`,
  `Cslib.Crypto.AIROM.SaltedHIBE.saltedHibeAdaptRandGame`,
  `Cslib.Crypto.AIROM.SaltedHIBE.saltedHibeAdaptLRGame`: `AI-ROM` adaptive-ID games.
* `Cslib.Crypto.AIROM.SaltedHIBE.hibeAdaptToSel`,
  `Cslib.Crypto.AIROM.SaltedHIBE.saltedHibeAdaptBDHGameAt`,
  `Cslib.Crypto.AIROM.SaltedHIBE.saltedHibeAdaptBDHGame`: adaptive-ID `BDH` target games.

## Main results

* `Cslib.Crypto.AIROM.SaltedHIBE.isQueryBounded_saltedHibeAdaptRealExp`,
  `Cslib.Crypto.AIROM.SaltedHIBE.isQueryBounded_saltedHibeAdaptRandExp`,
  `Cslib.Crypto.AIROM.SaltedHIBE.isQueryBounded_saltedHibeAdaptLRExp`: experiment query bounds.
* `Cslib.Crypto.AIROM.SaltedHIBE.succProbability_saltedHibeAdaptBDHGame_singleQuery`: exact
  adaptive-ID `BDH` success probability of a single-`H2`-query probe adversary.
-/

namespace Cslib.Crypto.AIROM.SaltedHIBE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Adaptive-ID Adversary Interface -/

/-- Adaptive adversary action in the full adaptive-ID salted HIBE IND-CPA game. -/
public inductive SaltedHibeAdaptQuery (L : ℕ) (Id State Req : Type) where
  /-- Request a secret key for `id` (answered iff admissible w.r.t. the challenge identity). -/
  | extract (id : HibeId L Id) (nextState : State)
  /-- Adaptively choose target identity `target` and challenge request `req` (allowed once). -/
  | challenge (target : HibeId L Id) (req : Req) (nextState : State)
  /-- Halt with distinguishing bit `b`. -/
  | halt (b : Bool)

/-- Online adversary callback for adaptive-ID salted HIBE IND-CPA games. -/
public abbrev SaltedHibeAdaptOnline (L : ℕ) (Salt G₁ G₂ Gₜ Id State Req : Type) (mLen : ℕ) :
    Type :=
  SaltedHibeChallenge Salt G₁ G₂ State mLen →
    ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen)
      (SaltedHibeAdaptQuery L Id State Req)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive-ID salted HIBE IND-CPA games. -/
public abbrev SaltedHibeAdaptAdversary (L : ℕ) (Salt G₁ G₂ Gₜ Id State Req : Type)
    (mLen S : ℕ) : Type :=
  AIROMAdversary (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) S
    (SaltedHibeChallenge Salt G₁ G₂ State mLen) (SaltedHibeAdaptQuery L Id State Req)

/-! ### Adaptive-ID Experiments, Query Bounds, and Games -/

section AdaptOracle

variable {L mLen : ℕ} {F G₁ G₂ Gₜ Salt Id State Req : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]

/-- Post-challenge extraction loop for adaptive-ID salted HIBE once `target` is fixed. -/
@[expose] public noncomputable def hibeAdaptPostLoop [DecidableEq Id] (g₁ : G₁)
    (target : HibeId L Id) (a : Salt) (msk : F)
    (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    ℕ → Option (State × SaltedHibeReply G₁ G₂ mLen) →
      ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) Bool
  | 0, prev => do
    match ← B ⟨a, msk • g₁, prev⟩ with
    | .halt b => pure b
    | .extract _ _ => pure false
    | .challenge _ _ _ => pure false
  | rem + 1, prev => do
    match ← B ⟨a, msk • g₁, prev⟩ with
    | .halt b => pure b
    | .challenge _ _ _ => pure false
    | .extract id st' =>
      if id.isPrefixOf target then
        hibeAdaptPostLoop g₁ target a msk B rem (some (st', .extractKey none))
      else
        let sk ← hibeOracleExtract g₁ a msk id
        hibeAdaptPostLoop g₁ target a msk B rem (some (st', .extractKey (some sk)))

private theorem isQueryBounded_hibeAdaptPostLoop [DecidableEq Id] {T : ℕ} (g₁ : G₁)
    (target : HibeId L Id) (a : Salt) (msk : F)
    {B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (prev : Option (State × SaltedHibeReply G₁ G₂ mLen)),
      (hibeAdaptPostLoop g₁ target a msk B rem prev).IsQueryBounded
        ((rem + 1) * T + rem * (L + 1))
  | 0, _ =>
    ((hB _).bind (m := 0) fun
      | .halt b => .pure b 0
      | .extract _ _ => .pure false 0
      | .challenge _ _ _ => .pure false 0).mono (by simp)
  | rem + 1, _ =>
    ((hB _).bind (m := (rem + 1) * T + (rem + 1) * (L + 1)) fun
      | .halt b => .pure b _
      | .challenge _ _ _ => .pure false _
      | .extract id _ => isQueryBounded_hibeExtractStep g₁ a msk id (id.isPrefixOf target)
          (isQueryBounded_hibeAdaptPostLoop g₁ target a msk hB rem _)
          (fun _ => isQueryBounded_hibeAdaptPostLoop g₁ target a msk hB rem _)).mono (by
      linarith)

variable [AddCommGroup Gₜ] [Module F Gₜ]

/-- Pre-challenge loop for adaptive-ID salted HIBE, recording extracted identities in `queried`
and rejecting any challenge whose `target` has a prefix in `queried`. -/
@[expose] public noncomputable def hibeAdaptPreLoop [DecidableEq Id]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (sel? : Option (Req → BitString mLen))
    (a : Salt) (msk r : F)
    (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    ℕ → Option (State × SaltedHibeReply G₁ G₂ mLen) → List (HibeId L Id) →
      ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) Bool
  | 0, prev, queried => do
    match ← B ⟨a, msk • g₁, prev⟩ with
    | .halt b => pure b
    | .extract _ _ => pure false
    | .challenge target req st' =>
      if queried.any (fun id => id.isPrefixOf target) then pure false
      else
        let ct ← hibeOracleChallenge pair g₁ sel? a msk r target req
        hibeAdaptPostLoop g₁ target a msk B 0 (some (st', .challengeCT ct))
  | rem + 1, prev, queried => do
    match ← B ⟨a, msk • g₁, prev⟩ with
    | .halt b => pure b
    | .extract id st' =>
      let sk ← hibeOracleExtract g₁ a msk id
      hibeAdaptPreLoop pair g₁ sel? a msk r B rem (some (st', .extractKey (some sk)))
        (id :: queried)
    | .challenge target req st' =>
      if queried.any (fun id => id.isPrefixOf target) then pure false
      else
        let ct ← hibeOracleChallenge pair g₁ sel? a msk r target req
        hibeAdaptPostLoop g₁ target a msk B (rem + 1) (some (st', .challengeCT ct))

private theorem isQueryBounded_hibeAdaptPreLoop [DecidableEq Id] {T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (sel? : Option (Req → BitString mLen))
    (a : Salt) (msk r : F)
    {B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (prev : Option (State × SaltedHibeReply G₁ G₂ mLen)) (queried : List (HibeId L Id)),
      (hibeAdaptPreLoop pair g₁ sel? a msk r B rem prev queried).IsQueryBounded
        (hibeExpQueryBound L rem T)
  | 0, _, queried =>
    ((hB _).bind (m := T + (L + 1) + 1) fun
      | .halt b => .pure b _
      | .extract _ _ => .pure false _
      | .challenge target req _ => by
        dsimp only
        split_ifs
        · exact .pure false _
        · simpa only [zero_add, one_mul, zero_mul] using
            isQueryBounded_hibeChallengeStep (rem := 0) (T := T) pair g₁ sel? a msk r target req
              fun _ => isQueryBounded_hibeAdaptPostLoop g₁ target a msk hB 0 _).mono (by
      unfold hibeExpQueryBound
      linarith)
  | rem + 1, _, queried =>
    ((hB _).bind (m := (rem + 2) * T + (rem + 2) * (L + 1) + 1) fun
      | .halt b => .pure b _
      | .extract id _ => isQueryBounded_hibePreExtractStep g₁ a msk id fun _ =>
          isQueryBounded_hibeAdaptPreLoop pair g₁ sel? a msk r hB rem _ _
      | .challenge target req _ => by
        dsimp only
        split_ifs
        · exact .pure false _
        · exact isQueryBounded_hibeChallengeStep (rem := rem + 1) (T := T) pair g₁ sel? a msk r
            target req
            fun _ => isQueryBounded_hibeAdaptPostLoop g₁ target a msk hB (rem + 1) _).mono
      (by
        unfold hibeExpQueryBound
        linarith)

variable [Fintype Salt] [Nonempty Salt] [DecidableEq Id]

/-- Adaptive-ID real `IND$-CPA` experiment with message selector `sel` and `q` extractions. -/
@[expose] public noncomputable def saltedHibeAdaptRealExp (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (sel : Req → BitString mLen) (q : ℕ)
    (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let msk ← ProbOracleComp.sample ($ᵗ F)
  let r ← ProbOracleComp.sample ($ᵗ F)
  hibeAdaptPreLoop pair g₁ (some sel) a msk r B q none []

/-- Adaptive-ID ideal random-pad `IND$-CPA` experiment with `q` adaptive extractions. -/
@[expose] public noncomputable def saltedHibeAdaptRandExp (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (q : ℕ) (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let msk ← ProbOracleComp.sample ($ᵗ F)
  let r ← ProbOracleComp.sample ($ᵗ F)
  hibeAdaptPreLoop pair g₁ none a msk r B q none []

/-- Adaptive-ID left-vs-right `IND-CPA` experiment (`false` left, `true` right). -/
@[expose] public noncomputable def saltedHibeAdaptLRExp (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (side : Bool) (q : ℕ)
    (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State (BitString mLen × BitString mLen) mLen) :
    ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) Bool :=
  saltedHibeAdaptRealExp pair g₁ (fun p => if side then p.2 else p.1) q B

/-- `saltedHibeAdaptRealExp` lifts a per-round `T`-query adversary to `hibeExpQueryBound L q T`. -/
public theorem isQueryBounded_saltedHibeAdaptRealExp {q T : ℕ} (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (g₁ : G₁) (sel : Req → BitString mLen)
    {B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHibeAdaptRealExp pair g₁ sel q B).IsQueryBounded (hibeExpQueryBound L q T) := by
  unfold saltedHibeAdaptRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ F)).bind fun msk =>
      (IsQueryBounded.sample ($ᵗ F)).bind fun r =>
        isQueryBounded_hibeAdaptPreLoop pair g₁ (some sel) a msk r hB q none []

/-- `saltedHibeAdaptRandExp` lifts a per-round `T`-query adversary to `hibeExpQueryBound L q T`. -/
public theorem isQueryBounded_saltedHibeAdaptRandExp {q T : ℕ} (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (g₁ : G₁) {B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHibeAdaptRandExp pair g₁ q B).IsQueryBounded (hibeExpQueryBound L q T) := by
  unfold saltedHibeAdaptRandExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ F)).bind fun msk =>
      (IsQueryBounded.sample ($ᵗ F)).bind fun r =>
        isQueryBounded_hibeAdaptPreLoop pair g₁ none a msk r hB q none []

/-- `saltedHibeAdaptLRExp` lifts a per-round `T`-query adversary to `hibeExpQueryBound L q T`. -/
public theorem isQueryBounded_saltedHibeAdaptLRExp {q T : ℕ} (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (g₁ : G₁) (side : Bool)
    {B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State (BitString mLen × BitString mLen) mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHibeAdaptLRExp pair g₁ side q B).IsQueryBounded (hibeExpQueryBound L q T) :=
  isQueryBounded_saltedHibeAdaptRealExp pair g₁
    (fun p : BitString mLen × BitString mLen => if side then p.2 else p.1) hB

section AdaptGames

variable [DecidableEq Salt] [Fintype Id] [Fintype G₂] [Fintype Gₜ] [DecidableEq Gₜ]

/-- The `AI-ROM` adaptive-ID real `IND$-CPA` game for salted HIBE. -/
@[expose] public noncomputable def saltedHibeAdaptRealGame {S : ℕ} (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (g₁ : G₁) (q : ℕ)
    (A : SaltedHibeAdaptAdversary L Salt G₁ G₂ Gₜ Id State (BitString mLen) mLen S) : Game :=
  airomGame (saltedHibeAdaptRealExp pair g₁ id q) A

/-- The `AI-ROM` adaptive-ID ideal random-pad `IND$-CPA` game for salted HIBE. -/
@[expose] public noncomputable def saltedHibeAdaptRandGame {S : ℕ} (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (g₁ : G₁) (q : ℕ)
    (A : SaltedHibeAdaptAdversary L Salt G₁ G₂ Gₜ Id State (BitString mLen) mLen S) : Game :=
  airomGame (saltedHibeAdaptRandExp pair g₁ q) A

/-- The `AI-ROM` adaptive-ID left-vs-right `IND-CPA` game (`false` left, `true` right). -/
@[expose] public noncomputable def saltedHibeAdaptLRGame {S : ℕ} (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (g₁ : G₁) (side : Bool) (q : ℕ)
    (A : SaltedHibeAdaptAdversary L Salt G₁ G₂ Gₜ Id State (BitString mLen × BitString mLen) mLen S)
    : Game :=
  airomGame (saltedHibeAdaptLRExp pair g₁ side q) A

end AdaptGames

end AdaptOracle

/-! ### Selective Adapter and Adaptive-ID `BDH` Target Games -/

section AdaptBDH

variable {L mLen : ℕ} {F G₁ G₂ Gₜ Salt Id State Req : Type}

/-- Convert an adaptive-ID online adversary `B` into a selective-ID online adversary targeting
`idGuess`: aborts with `.halt false` on any pre-challenge halt, any pre-challenge extraction of a
prefix of `idGuess`, or any challenge whose target differs from `idGuess`. -/
@[expose] public def hibeAdaptToSel [DecidableEq Id] (idGuess : HibeId L Id)
    (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    SaltedHibeOnline L Salt G₁ G₂ Gₜ Id (State × Bool) Req mLen := fun c => do
  let challenged : Bool := match c.prev with
    | none => false
    | some ((_, ch), _) => ch
  let prev' := c.prev.map fun ((st, _), rep) => (st, rep)
  match ← B ⟨c.salt, c.mpk, prev'⟩ with
  | .halt b => pure (.halt (if challenged then b else false))
  | .extract id st' =>
    if !challenged && id.isPrefixOf idGuess then pure (.halt false)
    else pure (.extract id (st', challenged))
  | .challenge target req st' =>
    if !challenged && decide (target = idGuess) then pure (.challenge req (st', true))
    else pure (.halt false)

/-- `hibeAdaptToSel` preserves per-round random-oracle query bounds. -/
public theorem isQueryBounded_hibeAdaptToSel [DecidableEq Id] {T : ℕ} (idGuess : HibeId L Id)
    {B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (hibeAdaptToSel idGuess B c).IsQueryBounded T := fun c => by
  unfold hibeAdaptToSel
  exact ((hB _).bind (m := 0) fun resp => by
    cases resp with
    | halt _ => exact .pure _ 0
    | extract _ _ =>
      dsimp only
      split_ifs <;> exact .pure _ 0
    | challenge _ _ _ =>
      dsimp only
      split_ifs <;> exact .pure _ 0).mono (Nat.add_zero T).le

private theorem hibeAdaptToSel_singleQuery [DecidableEq Id] (idGuess : HibeId L Id) (w0 : Gₜ) :
    hibeAdaptToSel (Salt := Salt) (G₁ := G₁) (G₂ := G₂) (State := State) (Req := Req)
      (mLen := mLen) idGuess
      (fun c => ProbOracleComp.query (c.salt, Sum.inr w0) >>= fun _ => pure (.halt false)) =
    fun c => ProbOracleComp.query (c.salt, Sum.inr w0) >>= fun _ => pure (.halt false) := by
  funext c
  simp [hibeAdaptToSel]

variable [Field F] [Fintype F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂] [Fintype G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [DecidableEq Salt]
  [Fintype Id] [Nonempty Id] [DecidableEq Id]

/-- Fixed-salt adaptive-ID `BDH` target game: guesses a uniform target identity `idGuess` and runs
`saltedHibeBDHGameAt` on `hibeAdaptToSel idGuess B`. -/
@[expose] public noncomputable def saltedHibeAdaptBDHGameAt {P : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (a : Salt) (q T : ℕ)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen) : Game :=
  (PMF.uniformOfFintype (HibeId L Id)).bind fun idGuess =>
    saltedHibeBDHGameAt pair g₁ g₂ idGuess a q T O (hibeAdaptToSel idGuess B)

/-- Salt-averaged adaptive-ID `BDH` target game. Returns `PMF.pure false` when `T = 0`.
Carries no adversary efficiency class or reduction efficiency certificate. -/
@[expose] public noncomputable def saltedHibeAdaptBDHGame [Nonempty Salt] {P : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (q T : ℕ)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen) : Game :=
  (PMF.uniformOfFintype Salt).bind fun a =>
    saltedHibeAdaptBDHGameAt pair g₁ g₂ a q T O B

/-- When `T = 0`, `saltedHibeAdaptBDHGameAt` returns `PMF.pure false`. -/
@[simp] public theorem saltedHibeAdaptBDHGameAt_zero_queries {P : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (a : Salt) (q : ℕ)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    saltedHibeAdaptBDHGameAt pair g₁ g₂ a q 0 O B = PMF.pure false := by
  simp [saltedHibeAdaptBDHGameAt]

/-- When `T = 0`, `saltedHibeAdaptBDHGame` returns `PMF.pure false`. -/
@[simp] public theorem saltedHibeAdaptBDHGame_zero_queries [Nonempty Salt] {P : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (q : ℕ)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    saltedHibeAdaptBDHGame pair g₁ g₂ q 0 O B = PMF.pure false := by
  simp [saltedHibeAdaptBDHGame]

/-- Exact fixed-salt adaptive-ID `BDH` success probability of a single-`H2`-query probe adversary.
-/
public theorem succProbability_saltedHibeAdaptBDHGameAt_singleQuery {P q T : ℕ} (hT : 0 < T)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (a : Salt)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P) (w0 : Gₜ) :
    (Game.succProbability (saltedHibeAdaptBDHGameAt (State := State) (Req := Req) (mLen := mLen)
      pair g₁ g₂ a q T O
      fun c => ProbOracleComp.query (c.salt, Sum.inr w0) >>= fun _ => pure (.halt false)) : ℝ) =
      (((q + 2) * T : ℕ) : ℝ)⁻¹ *
        Pr[(PMF.uniformOfFintype F).bind fun a_sk =>
            (PMF.uniformOfFintype F).bind fun b =>
              (PMF.uniformOfFintype F).map fun c =>
                decide (w0 = (a_sk * b * c) • pair g₁ g₂)] := by
  rw [Game.coe_succProbability, saltedHibeAdaptBDHGameAt, Probability.PMF.bind_apply_toReal]
  simp_rw [hibeAdaptToSel_singleQuery, ← Game.coe_succProbability,
    succProbability_saltedHibeBDHGameAt_singleQuery hT, ← Finset.sum_mul,
    Probability.PMF.sum_toReal, one_mul, Game.coe_succProbability]

/-- Exact adaptive-ID `BDH` success probability of a single-`H2`-query probe adversary. -/
public theorem succProbability_saltedHibeAdaptBDHGame_singleQuery [Nonempty Salt] {P q T : ℕ}
    (hT : 0 < T) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P) (w0 : Gₜ) :
    (Game.succProbability (saltedHibeAdaptBDHGame (State := State) (Req := Req) (mLen := mLen)
      pair g₁ g₂ q T O
      fun c => ProbOracleComp.query (c.salt, Sum.inr w0) >>= fun _ => pure (.halt false)) : ℝ) =
      (((q + 2) * T : ℕ) : ℝ)⁻¹ *
        Pr[(PMF.uniformOfFintype F).bind fun a_sk =>
            (PMF.uniformOfFintype F).bind fun b =>
              (PMF.uniformOfFintype F).map fun c =>
                decide (w0 = (a_sk * b * c) • pair g₁ g₂)] := by
  rw [Game.coe_succProbability, saltedHibeAdaptBDHGame, Probability.PMF.bind_apply_toReal]
  simp_rw [← Game.coe_succProbability, succProbability_saltedHibeAdaptBDHGameAt_singleQuery hT,
    ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul, Game.coe_succProbability]

end AdaptBDH

end Cslib.Crypto.AIROM.SaltedHIBE
