/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDVS.Defs

/-!
# Perfect Adaptive `AI-ROM` Non-Transferability for Salted DH-Based SDVS

This module formalizes adaptive designated-verifier non-transferability for the salted
Diffie-Hellman Strong Designated-Verifier Signature scheme defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedDVS.Defs`.

Even when an adaptive `q`-signing-query `(S, T)`-`AI-ROM` distinguisher is given the public salt
`a`, signer public key `pkS = skS smul g`, and the designated verifier's own secret key `skV`,
real-signer signing queries (`skS smul (skV smul g)`) and verifier-simulated signing queries
(`skV smul (skS smul g)`) induce identical `ProbOracleComp` programs and identical `AI-ROM` game
distributions, yielding exact zero distinguishing advantage.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedDVS.SaltedDvsNonTransferChallenge`,
  `Cslib.Crypto.AIROM.SaltedDVS.SaltedDvsNonTransferOnline`,
  `Cslib.Crypto.AIROM.SaltedDVS.SaltedDvsNonTransferAdversary`: adaptive distinguisher interface
  exposing `(a, pkS, skV)`.
* `Cslib.Crypto.AIROM.SaltedDVS.saltedDvsNonTransferLoop`,
  `Cslib.Crypto.AIROM.SaltedDVS.saltedDvsNonTransferRealExperiment`,
  `Cslib.Crypto.AIROM.SaltedDVS.saltedDvsNonTransferSimExperiment`,
  `Cslib.Crypto.AIROM.SaltedDVS.saltedDvsNonTransferRealGame`,
  `Cslib.Crypto.AIROM.SaltedDVS.saltedDvsNonTransferSimGame`: real-signer vs. verifier-simulator
  adaptive experiments and `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedDVS.saltedDvsNonTransferRealExperiment_eq_sim`: exact equality of the
  real-signer and verifier-simulator oracle computations.
* `Cslib.Crypto.AIROM.SaltedDVS.saltedDvsNonTransferRealGame_eq_sim`: exact equality of the
  `AI-ROM` games for every advice length `S` and query budget `q`.
* `Cslib.Crypto.AIROM.SaltedDVS.advantage_saltedDvsNonTransfer_eq_zero`: exact zero distinguishing
  advantage.
-/

namespace Cslib.Crypto.AIROM.SaltedDVS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-- Per-round input delivered to a non-transferability distinguisher, including the verifier's own
secret key `skVerifier`. -/
public structure SaltedDvsNonTransferChallenge (Salt G Tag State : Type) (qMod : ℕ) where
  /-- Public salt. -/
  salt : Salt
  /-- Signer public key `skS smul g`. -/
  pkSigner : G
  /-- Designated verifier secret key `skV`. -/
  skVerifier : ZMod qMod
  /-- Previous adversary state and signature reply, if any. -/
  reply : Option (State × Tag)

/-- Online adversary callback for adaptive non-transferability. -/
public abbrev SaltedDvsNonTransferOnline (Salt G M Tag State : Type) (qMod : ℕ) : Type :=
  SaltedDvsNonTransferChallenge Salt G Tag State qMod →
    ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) (SaltedDvsPrfQuery M State)

/-- `(S, T)`-`AI-ROM` adversary for adaptive non-transferability. -/
public abbrev SaltedDvsNonTransferAdversary (Salt G M Tag State : Type) (qMod S : ℕ) : Type :=
  AIROMAdversary (SaltedDVSDomain Salt G M) Tag S
    (SaltedDvsNonTransferChallenge Salt G Tag State qMod) (SaltedDvsPrfQuery M State)

section NonTransferability

variable {Salt G M Tag State : Type} {qMod : ℕ} [AddCommGroup G] [Module (ZMod qMod) G]

/-- Adaptive `r`-query non-transferability loop answering signing queries with the real signer
(`isSim = false`, using `skS smul (skV smul g)`) or verifier simulator (`isSim = true`, using
`skV smul (skS smul g)`), while exposing `(a, skS smul g, skV)` to the distinguisher. -/
@[expose] public noncomputable def saltedDvsNonTransferLoop (g : G) (isSim : Bool)
    (a : Salt) (skS skV : ZMod qMod) (B : SaltedDvsNonTransferOnline Salt G M Tag State qMod) :
    ℕ → Option (State × Tag) → ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) Bool
  | r, st => do
    match ← B ⟨a, skS • g, skV, st⟩ with
    | .guess b => pure b
    | .sign m st' =>
      match r with
      | 0 => pure false
      | r' + 1 =>
        let dh := if isSim then skV • (skS • g) else skS • (skV • g)
        let σ ← ProbOracleComp.query (a, ⟨skS • g, skV • g, dh⟩, m)
        saltedDvsNonTransferLoop g isSim a skS skV B r' (some (st', σ))

private theorem saltedDvsNonTransferLoop_false_eq_true (g : G) (a : Salt) (skS skV : ZMod qMod)
    (B : SaltedDvsNonTransferOnline Salt G M Tag State qMod) :
    ∀ (r : ℕ) (st : Option (State × Tag)),
      saltedDvsNonTransferLoop g false a skS skV B r st =
        saltedDvsNonTransferLoop g true a skS skV B r st
  | r, st => by
    unfold saltedDvsNonTransferLoop
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | guess b => rfl
    | sign m st' =>
      cases r with
      | zero => rfl
      | succ r' =>
        have hdh : skS • (skV • g) = skV • (skS • g) := by
          rw [← mul_smul, mul_comm, mul_smul]
        simp only [Bool.false_eq_true, ↓reduceIte, hdh]
        exact congrArg (_ >>= ·) (funext fun σ =>
          saltedDvsNonTransferLoop_false_eq_true g a skS skV B r' (some (st', σ)))

variable [Fintype Salt] [Nonempty Salt]

/-- Real-signer adaptive non-transferability experiment (distinguisher receives `(a, pkS, skV)`). -/
@[expose] public noncomputable def saltedDvsNonTransferRealExperiment
    (qMod : ℕ) [NeZero qMod] [Module (ZMod qMod) G] (g : G) (q : ℕ)
    (B : SaltedDvsNonTransferOnline Salt G M Tag State qMod) :
    ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skS ← ProbOracleComp.sample ($ᵗ ZMod qMod)
  let skV ← ProbOracleComp.sample ($ᵗ ZMod qMod)
  saltedDvsNonTransferLoop g false a skS skV B q none

/-- Verifier-simulator adaptive non-transferability experiment. -/
@[expose] public noncomputable def saltedDvsNonTransferSimExperiment
    (qMod : ℕ) [NeZero qMod] [Module (ZMod qMod) G] (g : G) (q : ℕ)
    (B : SaltedDvsNonTransferOnline Salt G M Tag State qMod) :
    ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skS ← ProbOracleComp.sample ($ᵗ ZMod qMod)
  let skV ← ProbOracleComp.sample ($ᵗ ZMod qMod)
  saltedDvsNonTransferLoop g true a skS skV B q none

/-- The real-signer and verifier-simulator adaptive non-transferability experiments are equal. -/
public theorem saltedDvsNonTransferRealExperiment_eq_sim
    (qMod : ℕ) [NeZero qMod] [Module (ZMod qMod) G] (g : G) (q : ℕ)
    (B : SaltedDvsNonTransferOnline Salt G M Tag State qMod) :
    saltedDvsNonTransferRealExperiment qMod g q B =
      saltedDvsNonTransferSimExperiment qMod g q B := by
  simp only [saltedDvsNonTransferRealExperiment, saltedDvsNonTransferSimExperiment,
    saltedDvsNonTransferLoop_false_eq_true]

variable [DecidableEq Salt] [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M]
  [Fintype Tag] [Nonempty Tag]

/-- Real-signer `AI-ROM` adaptive non-transferability game. -/
@[expose] public noncomputable def saltedDvsNonTransferRealGame
    {S : ℕ} (qMod : ℕ) [NeZero qMod] [Module (ZMod qMod) G] (g : G) (q : ℕ)
    (A : SaltedDvsNonTransferAdversary Salt G M Tag State qMod S) : Game :=
  airomGame (saltedDvsNonTransferRealExperiment qMod g q) A

/-- Verifier-simulator `AI-ROM` adaptive non-transferability game. -/
@[expose] public noncomputable def saltedDvsNonTransferSimGame
    {S : ℕ} (qMod : ℕ) [NeZero qMod] [Module (ZMod qMod) G] (g : G) (q : ℕ)
    (A : SaltedDvsNonTransferAdversary Salt G M Tag State qMod S) : Game :=
  airomGame (saltedDvsNonTransferSimExperiment qMod g q) A

/-- **Perfect Adaptive `AI-ROM` Non-Transferability.** The real-signer and verifier-simulator
`AI-ROM` games have identical output distributions for every advice length `S`, query budget `q`,
and (even unbounded) distinguisher `A` holding the verifier secret key `skV`. -/
public theorem saltedDvsNonTransferRealGame_eq_sim
    {S : ℕ} (qMod : ℕ) [NeZero qMod] [Module (ZMod qMod) G] (g : G) (q : ℕ)
    (A : SaltedDvsNonTransferAdversary Salt G M Tag State qMod S) :
    saltedDvsNonTransferRealGame qMod g q A = saltedDvsNonTransferSimGame qMod g q A := by
  simp only [saltedDvsNonTransferRealGame, saltedDvsNonTransferSimGame, airomGame,
    saltedDvsNonTransferRealExperiment_eq_sim]

/-- **Zero Adaptive Non-Transferability Advantage.** Every adaptive `(S, T)`-`AI-ROM`
distinguisher holding `(a, pkS, skV)` has advantage `0` distinguishing real signer transcripts
from verifier-simulated transcripts. -/
@[simp] public theorem advantage_saltedDvsNonTransfer_eq_zero
    {S : ℕ} (qMod : ℕ) [NeZero qMod] [Module (ZMod qMod) G] (g : G) (q : ℕ)
    (A : SaltedDvsNonTransferAdversary Salt G M Tag State qMod S) :
    Game.advantage (saltedDvsNonTransferRealGame qMod g q A)
      (saltedDvsNonTransferSimGame qMod g q A) = 0 := by
  rw [saltedDvsNonTransferRealGame_eq_sim]
  exact Game.advantage_self _

end NonTransferability

end Cslib.Crypto.AIROM.SaltedDVS
