/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Defs

/-!
# Soundness and Unforgeability Experiments and Games for Salted Designated-Confirmer Signatures

Defines the `BF-ROM` and `AI-ROM` soundness and malicious-confirmer unforgeability experiments and
games for salted designated-confirmer signatures, their oracle query-count bounds, and the
trapdoor-free Bellare-Rogaway co-CDH target game:

* **Confirmation and disavowal soundness** against a malicious confirmer knowing `skC` (adaptively
  choosing `pkS`, `m`, `sig`, and proof): `saltedConfirmerConfirmSoundExp` /
  `saltedConfirmerConfirmSoundGame` and `saltedConfirmerDisavowSoundExp` /
  `saltedConfirmerDisavowSoundGame`.
* **Adaptive unforgeability against a malicious confirmer** receiving `(pkS, skC, a)` with `q`
  adaptive signing queries: `saltedConfirmerForgeExp` / `saltedConfirmerForgeGame`, plus the
  trapdoor-free Bellare-Rogaway co-CDH target game `saltedConfirmerForgeCDHGame` (receiving only
  `(pk0, pk1, y) = (skS * g0, skS * g1, y)`).

## Main results

* `Cslib.Crypto.AIROM.SaltedConfirmerSig.isQueryBounded_saltedConfirmerConfirmSoundExp`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.isQueryBounded_saltedConfirmerDisavowSoundExp`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.isQueryBounded_saltedConfirmerForgeExp`: query bounds.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerForgeCDHGame_zero_queries`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.succProbability_saltedConfirmerForgeCDHGame_const`:
  zero-query and constant-adversary sanity identities for `saltedConfirmerForgeCDHGame`.
-/

namespace Cslib.Crypto.AIROM.SaltedConfirmerSig

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.AIROM.SaltedFDH
open scoped Probability

/-! ### Confirmation and Disavowal Soundness Games -/

section SoundnessGames

/-- Challenge delivered to a malicious-confirmer soundness adversary: salt `salt` and confirmer
secret key `skC`. -/
public structure ConfirmerSoundChallenge (Salt F : Type) where
  /-- Public salt. -/
  salt : Salt
  /-- Confirmer secret key `skC` (malicious confirmer model). -/
  skC : F

/-- Candidate output of a malicious-confirmer confirmation-soundness adversary. -/
public structure ConfirmSoundOutput (Salt G₀ G₁ Gₜ M F : Type) where
  /-- Adversarially chosen signer public key `pkS`. -/
  pkS : G₁
  /-- Adversarially chosen message `msg`. -/
  msg : M
  /-- Candidate invalid signature `sig`. -/
  sig : ConfirmerSig Salt G₀
  /-- Candidate confirmation proof `proof`. -/
  proof : ConfirmProof G₀ Gₜ F

/-- Candidate output of a malicious-confirmer disavowal-soundness adversary. -/
public structure DisavowSoundOutput (Salt G₀ G₁ Gₜ M F : Type) where
  /-- Adversarially chosen signer public key `pkS`. -/
  pkS : G₁
  /-- Adversarially chosen message `msg`. -/
  msg : M
  /-- Candidate valid signature `sig`. -/
  sig : ConfirmerSig Salt G₀
  /-- Candidate disavowal proof `proof`. -/
  proof : DisavowProof G₀ Gₜ F

/-- Online adversary type for confirmation soundness. -/
public abbrev ConfirmSoundOnline (Salt G₀ G₁ Gₜ M F : Type) : Type :=
  ConfirmerSoundChallenge Salt F →
    ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F)
      (ConfirmSoundOutput Salt G₀ G₁ Gₜ M F)

/-- `(S, T)`-`AI-ROM` adversary type for confirmation soundness. -/
public abbrev ConfirmSoundAdversary (Salt G₀ G₁ Gₜ M F : Type) (S : ℕ) : Type :=
  AIROMAdversary (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) S
    (ConfirmerSoundChallenge Salt F) (ConfirmSoundOutput Salt G₀ G₁ Gₜ M F)

/-- Online adversary type for disavowal soundness. -/
public abbrev DisavowSoundOnline (Salt G₀ G₁ Gₜ M F : Type) : Type :=
  ConfirmerSoundChallenge Salt F →
    ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F)
      (DisavowSoundOutput Salt G₀ G₁ Gₜ M F)

/-- `(S, T)`-`AI-ROM` adversary type for disavowal soundness. -/
public abbrev DisavowSoundAdversary (Salt G₀ G₁ Gₜ M F : Type) (S : ℕ) : Type :=
  AIROMAdversary (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) S
    (ConfirmerSoundChallenge Salt F) (DisavowSoundOutput Salt G₀ G₁ Gₜ M F)

variable {F G₀ G₁ Gₜ Salt M : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₀] [Module F G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]

/-- Confirmation soundness experiment against a malicious confirmer: samples `(a, skC)`, runs `B`,
and accepts iff `out.sig` is invalid (`skC * U != W`) with `out.sig.salt = a` yet `out.proof`
passes Chaum-Pedersen confirmation verification. -/
@[expose] public noncomputable def saltedConfirmerConfirmSoundExp (g₀ : G₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (B : ConfirmSoundOnline Salt G₀ G₁ Gₜ M F) :
    ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skC ← ProbOracleComp.sample ($ᵗ F)
  let pkC := skC • g₀
  let out ← B ⟨a, skC⟩
  let hOut ← ProbOracleComp.query (a, .msg out.msg)
  let cOut ← ProbOracleComp.query (a, .confirm
    ⟨out.pkS, pkC, out.msg, out.sig.ephem, out.sig.masked, out.proof.commG, out.proof.commT⟩)
  let uT := confirmerPairU pair g₁ out.sig
  let wT := pair out.sig.masked g₁ - pair hOut.1 out.pkS
  return decide (out.sig.salt = a ∧ skC • uT ≠ wT ∧
    out.proof.resp • g₀ = out.proof.commG + cOut.2 • pkC ∧
    out.proof.resp • uT = out.proof.commT + cOut.2 • wT)

/-- Disavowal soundness experiment against a malicious confirmer: samples `(a, skC)`, runs `B`, and
accepts iff `out.sig` is valid (`skC * U = W`) with `out.sig.salt = a` yet `out.proof` passes
Chaum-Pedersen disavowal verification. -/
@[expose] public noncomputable def saltedConfirmerDisavowSoundExp (g₀ : G₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (B : DisavowSoundOnline Salt G₀ G₁ Gₜ M F) :
    ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skC ← ProbOracleComp.sample ($ᵗ F)
  let pkC := skC • g₀
  let out ← B ⟨a, skC⟩
  let hOut ← ProbOracleComp.query (a, .msg out.msg)
  let cOut ← ProbOracleComp.query (a, .disavow
    ⟨out.pkS, pkC, out.msg, out.sig.ephem, out.sig.masked, out.proof.diff, out.proof.commG,
      out.proof.commT⟩)
  let uT := confirmerPairU pair g₁ out.sig
  let wT := pair out.sig.masked g₁ - pair hOut.1 out.pkS
  return decide (out.sig.salt = a ∧ skC • uT = wT ∧ out.proof.diff ≠ 0 ∧
    out.proof.respB • g₀ - out.proof.respA • pkC = out.proof.commG ∧
    out.proof.respB • uT - out.proof.respA • wT = out.proof.commT + cOut.2 • out.proof.diff)

/-- The `AI-ROM` confirmation soundness game against a malicious confirmer. -/
@[expose] public noncomputable def saltedConfirmerConfirmSoundGame
    [Fintype G₀] [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [Fintype M] [DecidableEq M] {S : ℕ}
    (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (A : ConfirmSoundAdversary Salt G₀ G₁ Gₜ M F S) : Game :=
  airomGame (saltedConfirmerConfirmSoundExp g₀ pair g₁) A

/-- The `AI-ROM` disavowal soundness game against a malicious confirmer. -/
@[expose] public noncomputable def saltedConfirmerDisavowSoundGame
    [Fintype G₀] [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [Fintype M] [DecidableEq M] {S : ℕ}
    (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (A : DisavowSoundAdversary Salt G₀ G₁ Gₜ M F S) : Game :=
  airomGame (saltedConfirmerDisavowSoundExp g₀ pair g₁) A

/-- `saltedConfirmerConfirmSoundExp` lifts a `T`-query adversary to `T + 2` oracle queries. -/
public theorem isQueryBounded_saltedConfirmerConfirmSoundExp {T : ℕ}
    (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    {B : ConfirmSoundOnline Salt G₀ G₁ Gₜ M F} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedConfirmerConfirmSoundExp g₀ pair g₁ B).IsQueryBounded (T + 2) := by
  unfold saltedConfirmerConfirmSoundExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + 2) fun a =>
    ((IsQueryBounded.sample ($ᵗ F)).bind (m := T + 2) fun skC =>
      ((hB ⟨a, skC⟩).bind (m := 2) fun out =>
        ((IsQueryBounded.query (a, ConfirmerRoTag.msg out.msg)).bind (m := 1) fun _ =>
          ((IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0).mono (Nat.add_zero 1).le
        ).mono (by omega)).mono le_rfl).mono (Nat.zero_add _).le).mono (Nat.zero_add _).le

/-- `saltedConfirmerDisavowSoundExp` lifts a `T`-query adversary to `T + 2` oracle queries. -/
public theorem isQueryBounded_saltedConfirmerDisavowSoundExp {T : ℕ}
    (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    {B : DisavowSoundOnline Salt G₀ G₁ Gₜ M F} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedConfirmerDisavowSoundExp g₀ pair g₁ B).IsQueryBounded (T + 2) := by
  unfold saltedConfirmerDisavowSoundExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + 2) fun a =>
    ((IsQueryBounded.sample ($ᵗ F)).bind (m := T + 2) fun skC =>
      ((hB ⟨a, skC⟩).bind (m := 2) fun out =>
        ((IsQueryBounded.query (a, ConfirmerRoTag.msg out.msg)).bind (m := 1) fun _ =>
          ((IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0).mono (Nat.add_zero 1).le
        ).mono (by omega)).mono le_rfl).mono (Nat.zero_add _).le).mono (Nat.zero_add _).le

end SoundnessGames

/-! ### Unforgeability Against a Malicious Confirmer -/

section ForgeGames

/-- Per-round input delivered to a malicious-confirmer EUF-CMA adversary. -/
public structure ConfirmerForgeChallenge (G₁ F Salt G₀ State : Type) where
  /-- Honest signer public key `pkS = skS * g1`. -/
  pkS : G₁
  /-- Malicious confirmer secret key `skC`. -/
  skC : F
  /-- Public salt. -/
  salt : Salt
  /-- Optional `(state, signature)` reply from the previous signing query. -/
  reply : Option (State × ConfirmerSig Salt G₀)

/-- Adaptive malicious-confirmer EUF-CMA action: either request a signature or submit a forgery. -/
public inductive ConfirmerForgeQuery (M Salt G₀ State : Type) where
  /-- Request a designated-confirmer signature on `msg`, carrying `nextState`. -/
  | sign (msg : M) (nextState : State)
  /-- Submit a candidate forgery `(msg, sig)`. -/
  | forge (msg : M) (sig : ConfirmerSig Salt G₀)

/-- Online adversary type for adaptive unforgeability against a malicious confirmer. -/
public abbrev ConfirmerForgeOnline (F G₀ G₁ Gₜ Salt M State : Type) : Type :=
  ConfirmerForgeChallenge G₁ F Salt G₀ State →
    ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F)
      (ConfirmerForgeQuery M Salt G₀ State)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive unforgeability against a malicious confirmer. -/
public abbrev ConfirmerForgeAdversary (F G₀ G₁ Gₜ Salt M State : Type) (S : ℕ) : Type :=
  AIROMAdversary (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) S
    (ConfirmerForgeChallenge G₁ F Salt G₀ State) (ConfirmerForgeQuery M Salt G₀ State)

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]

/-- Adaptive `r`-signing-query malicious-confirmer EUF-CMA loop. -/
@[expose] public noncomputable def saltedConfirmerForgeLoop [AddCommGroup Gₜ] [Module F Gₜ]
    [DecidableEq Salt] [DecidableEq M] [DecidableEq Gₜ]
    (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (skS : Fˣ) (skC : F) (a : Salt) (B : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State) :
    ℕ → List M → Option (State × ConfirmerSig Salt G₀) →
      ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) Bool
  | rem, log, st => do
    match ← B ⟨(skS : F) • g₁, skC, a, st⟩ with
    | .forge m sig =>
      let hOut ← ProbOracleComp.query (a, ConfirmerRoTag.msg m)
      return decide (m ∉ log ∧ sig.salt = a ∧
        pair (sig.masked - skC • sig.ephem) g₁ = pair hOut.1 ((skS : F) • g₁))
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let r ← ProbOracleComp.sample ($ᵗ F)
        let hOut ← ProbOracleComp.query (a, ConfirmerRoTag.msg m)
        let sig : ConfirmerSig Salt G₀ := ⟨a, r • g₀, (skS : F) • hOut.1 + r • (skC • g₀)⟩
        saltedConfirmerForgeLoop g₀ pair g₁ skS skC a B rem' (m :: log) (some (st', sig))

/-- Adaptive `q`-signing-query unforgeability experiment against a malicious confirmer. -/
@[expose] public noncomputable def saltedConfirmerForgeExp [DecidableEq F] [AddCommGroup Gₜ]
    [Module F Gₜ] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq M]
    [DecidableEq Gₜ] (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (q : ℕ)
    (B : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State) :
    ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) Bool := do
  let skS ← ProbOracleComp.sample ($ᵗ Fˣ)
  let skC ← ProbOracleComp.sample ($ᵗ F)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedConfirmerForgeLoop g₀ pair g₁ skS skC a B q [] none

/-- The `AI-ROM` adaptive unforgeability game against a malicious confirmer. -/
@[expose] public noncomputable def saltedConfirmerForgeGame [DecidableEq F] [Fintype G₀]
    [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁] [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ]
    [DecidableEq Gₜ] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    {S : ℕ} (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (q : ℕ)
    (A : ConfirmerForgeAdversary F G₀ G₁ Gₜ Salt M State S) : Game :=
  airomGame (saltedConfirmerForgeExp g₀ pair g₁ q) A

private theorem isQueryBounded_saltedConfirmerForgeLoop [AddCommGroup Gₜ] [Module F Gₜ]
    [DecidableEq Salt] [DecidableEq M] [DecidableEq Gₜ] {T : ℕ}
    (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (skS : Fˣ) (skC : F) (a : Salt) {B : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × ConfirmerSig Salt G₀)),
      (saltedConfirmerForgeLoop g₀ pair g₁ skS skC a B rem log st).IsQueryBounded
        ((rem + 1) * (T + 1))
  | 0, log, st => by
    unfold saltedConfirmerForgeLoop
    refine ((hB ⟨(skS : F) • g₁, skC, a, st⟩).bind (m := 1) fun resp => ?_).mono (by simp)
    cases resp with
    | forge m _ =>
      exact (IsQueryBounded.query (a, ConfirmerRoTag.msg m)).bind fun _ => .pure _ 0
    | sign _ _ => exact .pure false 1
  | rem' + 1, log, st => by
    unfold saltedConfirmerForgeLoop
    have heq : T + (1 + (rem' + 1) * (T + 1)) = (rem' + 2) * (T + 1) := by ring
    refine ((hB ⟨(skS : F) • g₁, skC, a, st⟩).bind fun resp => ?_).mono heq.le
    cases resp with
    | forge m _ =>
      exact ((IsQueryBounded.query (a, ConfirmerRoTag.msg m)).bind (m := 0) fun _ => .pure _ 0
        ).mono (Nat.add_le_add_left (Nat.zero_le _) 1)
    | sign m st' =>
      exact ((IsQueryBounded.sample ($ᵗ F)).bind (m := 1 + (rem' + 1) * (T + 1)) fun r =>
        (IsQueryBounded.query (a, ConfirmerRoTag.msg m)).bind fun hOut =>
          isQueryBounded_saltedConfirmerForgeLoop g₀ pair g₁ skS skC a hB rem' (m :: log)
            (some (st', ⟨a, r • g₀, (skS : F) • hOut.1 + r • (skC • g₀)⟩))).mono (Nat.zero_add _).le

/-- `saltedConfirmerForgeExp` lifts a per-round `T`-query adversary to `((q + 1) * (T + 1))`
oracle queries. -/
public theorem isQueryBounded_saltedConfirmerForgeExp [DecidableEq F] [AddCommGroup Gₜ]
    [Module F Gₜ] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq M]
    [DecidableEq Gₜ] {q T : ℕ} (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    {B : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedConfirmerForgeExp g₀ pair g₁ q B).IsQueryBounded ((q + 1) * (T + 1)) := by
  unfold saltedConfirmerForgeExp
  simpa using (IsQueryBounded.sample ($ᵗ Fˣ)).bind fun skS =>
    (IsQueryBounded.sample ($ᵗ F)).bind fun skC =>
      (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
        isQueryBounded_saltedConfirmerForgeLoop g₀ pair g₁ skS skC a hB q [] none

/-- Trapdoor-free Bellare-Rogaway stateful oracle for malicious-confirmer EUF-CMA: uses only `g0`,
off-slice `H0`, auxiliary slice `hAux`, scalar table `r : M -> F`, and challenge target `y : G0`
(never `skS`). -/
@[expose] public def saltedConfirmerPlantOracle [DecidableEq Salt] [DecidableEq M]
    (g₀ : G₀) (a : Salt) (H0 : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (hAux : ConfirmerRoTag G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F) (r : M → F)
    (y : G₀) (targetIdx : ℕ) :
    ConfirmerRoDomain Salt G₀ G₁ Gₜ M →
      StateT (SaltedFdhSimState M) ProbComp (ConfirmerRoOut G₀ F) :=
  fun (a', tag) sim =>
    if a' ≠ a then pure (H0 (a', tag), sim)
    else match tag with
      | .msg m =>
        let c := (hAux (.msg m)).2
        match sim.planted with
        | some mt =>
          let sim' := if m ∈ sim.seen then sim else ⟨m :: sim.seen, sim.roCount + 1, some mt⟩
          pure ((if m = mt then y else r m • g₀, c), sim')
        | none =>
          if m ∈ sim.seen then pure ((r m • g₀, c), sim)
          else if sim.roCount = targetIdx then
            pure ((y, c), ⟨m :: sim.seen, sim.roCount + 1, some m⟩)
          else pure ((r m • g₀, c), ⟨m :: sim.seen, sim.roCount + 1, none⟩)
      | .confirm inp => pure (hAux (.confirm inp), sim)
      | .disavow inp => pure (hAux (.disavow inp), sim)

/-- Trapdoor-free Bellare-Rogaway co-CDH simulation loop: receives only `(pk0, pk1) = (skS * g0,
skS * g1)` (never `skS`), answers signing queries with `r m * pk0 + rSig * (skC * g0)`, and outputs
the converted forgery element `sig.masked - skC * sig.ephem`. -/
@[expose] public noncomputable def saltedConfirmerForgeCDHLoop [DecidableEq Salt] [DecidableEq M]
    (g₀ : G₀) (pk₀ : G₀) (pk₁ : G₁) (skC : F) (a : Salt)
    (H0 : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (hAux : ConfirmerRoTag G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F) (r : M → F)
    (y : G₀) (targetIdx : ℕ) (B : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State) :
    ℕ → Option (State × ConfirmerSig Salt G₀) → SaltedFdhSimState M → ProbComp (Option G₀)
  | rem, st, sim => do
    let (resp, sim') ← (ProbOracleComp.runState (B ⟨pk₁, skC, a, st⟩)
      (saltedConfirmerPlantOracle g₀ a H0 hAux r y targetIdx)).run sim
    match resp with
    | .forge _ sig => return some (sig.masked - skC • sig.ephem)
    | .sign m st' =>
      match rem with
      | 0 => return none
      | rem' + 1 =>
        let rSig ← $ᵗ F
        let sig : ConfirmerSig Salt G₀ := ⟨a, rSig • g₀, r m • pk₀ + rSig • (skC • g₀)⟩
        saltedConfirmerForgeCDHLoop g₀ pk₀ pk₁ skC a H0 hAux r y targetIdx B rem'
          (some (st', sig)) ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩

/-- Trapdoor-free Bellare-Rogaway co-CDH target game for malicious-confirmer EUF-CMA: draws
`skS <- F*`, target `y <- G0`, `skC <- F`, `a <- Salt`, `H0 <- O.toPMF`, `hAux`, `r : M -> F`, and
`idx : Fin ((q + 1) * T)`, runs `saltedConfirmerForgeCDHLoop` on `(skS * g0, skS * g1)` (never
passing `skS` to the loop), and checks whether the extracted element equals `(skS : F) * y`.
Returns `PMF.pure false` when `(q + 1) * T = 0`. -/
@[expose] public noncomputable def saltedConfirmerForgeCDHGame [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    {P : ℕ} (g₀ : G₀) (g₁ : G₁) (q T : ℕ)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (B : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State) : Game :=
  if hQ : 0 < (q + 1) * T then
    haveI : Nonempty (Fin ((q + 1) * T)) := ⟨⟨0, hQ⟩⟩
    (PMF.uniformOfFintype Fˣ).bind fun skS =>
      (PMF.uniformOfFintype G₀).bind fun y =>
        (PMF.uniformOfFintype F).bind fun skC =>
          (PMF.uniformOfFintype Salt).bind fun a =>
            O.toPMF.bind fun H0 =>
              (uniformOracle (ConfirmerRoTag G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F)).bind fun hAux =>
                (uniformOracle M F).bind fun r =>
                  (PMF.uniformOfFintype (Fin ((q + 1) * T))).bind fun idx =>
                    ProbComp.eval do
                      let out ← saltedConfirmerForgeCDHLoop g₀ ((skS : F) • g₀) ((skS : F) • g₁)
                        skC a H0 hAux r y idx.val B q none ⟨[], 0, none⟩
                      return decide (out = some ((skS : F) • y))
  else PMF.pure false

/-- When `T = 0`, `saltedConfirmerForgeCDHGame` has success probability `0`. -/
@[simp] public theorem saltedConfirmerForgeCDHGame_zero_queries [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    {P : ℕ} (g₀ : G₀) (g₁ : G₁) (q : ℕ)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (B : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State) :
    Game.succProbability (saltedConfirmerForgeCDHGame g₀ g₁ q 0 O B) = 0 := by
  simp [saltedConfirmerForgeCDHGame, Game.succProbability]

/-- Trapdoor-free sanity witness: a constant adversary outputting `.forge m0 (a0, 0, s0)` wins
`saltedConfirmerForgeCDHGame` with exact probability `1 / |G0|`. -/
public theorem succProbability_saltedConfirmerForgeCDHGame_const [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    {P q T : ℕ} (hT : 0 < T) (g₀ : G₀) (g₁ : G₁)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (m0 : M) (a0 : Salt) (s0 : G₀) :
    (Game.succProbability (saltedConfirmerForgeCDHGame (State := State) g₀ g₁ q T O
      fun _ => pure (.forge m0 ⟨a0, 0, s0⟩)) : ℝ) = 1 / (Fintype.card G₀ : ℝ) := by
  have hQ : 0 < (q + 1) * T := Nat.mul_pos (Nat.succ_pos q) hT
  have : Nonempty (Fin ((q + 1) * T)) := ⟨⟨0, hQ⟩⟩
  let Bconst : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State :=
    fun _ => pure (.forge m0 ⟨a0, 0, s0⟩)
  have hloop (skS : Fˣ) (y : G₀) (skC : F) (a : Salt)
      (H0 : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
      (hAux : ConfirmerRoTag G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F) (r : M → F) (i : ℕ) :
      ProbComp.eval (do
        let out ← saltedConfirmerForgeCDHLoop g₀ ((skS : F) • g₀) ((skS : F) • g₁) skC a H0 hAux
          r y i Bconst q none ⟨[], 0, none⟩
        return decide (out = some ((skS : F) • y))) = PMF.pure (decide (s0 = (skS : F) • y)) := by
    rw [saltedConfirmerForgeCDHLoop]
    simp only [Bconst, runState_pure, StateT.run_pure, pure_bind, smul_zero, sub_zero,
      Option.some.injEq, ProbComp.eval_pure]
  have hinner (skS : Fˣ) :
      ((PMF.uniformOfFintype G₀).bind fun y =>
        PMF.pure (decide (s0 = (skS : F) • y))) true = (Fintype.card G₀ : ENNReal)⁻¹ := by
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single ((skS : F)⁻¹ • s0)]
    · simp [PMF.uniformOfFintype_apply, ← mul_smul]
    · intro y _ hne
      have : s0 ≠ (skS : F) • y := fun heq => hne (by
        rw [heq, ← mul_smul, inv_mul_cancel₀ skS.ne_zero, one_smul])
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have heq : (saltedConfirmerForgeCDHGame g₀ g₁ q T O Bconst) true =
      (Fintype.card G₀ : ENNReal)⁻¹ := by
    unfold saltedConfirmerForgeCDHGame
    rw [dite_eq_left hQ]
    simp_rw [hloop, PMF.bind_const]
    rw [PMF.bind_apply]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, show saltedConfirmerForgeCDHGame g₀ g₁ q T O
      (fun _ => pure (.forge m0 ⟨a0, 0, s0⟩)) = saltedConfirmerForgeCDHGame g₀ g₁ q T O Bconst
    from rfl, heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

end ForgeGames

end Cslib.Crypto.AIROM.SaltedConfirmerSig
