/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core

/-!
# Salted Random-Oracle Fiat-Shamir NIZK: Definitions

An abstract three-move Sigma protocol with explicit prover randomness `Rnd` is compiled into a
non-interactive argument with the salted Fiat-Shamir challenge `c = H (a, (x, com))` for a public
salt `a : Salt` and a random oracle `H : Salt x (Stmt x Com) -> Chal`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedNIZK.SigmaProtocol`: abstract Sigma protocol.
* `Cslib.Crypto.AIROM.SaltedNIZK.SigmaProtocol.IsComplete`: perfect completeness.
* `Cslib.Crypto.AIROM.SaltedNIZK.SigmaProtocol.UniqueBadChallenge`: for every false statement
  `x ∉ L` and first message `com`, at most one challenge `bad x com` admits an accepting response.
* `Cslib.Crypto.AIROM.SaltedNIZK.fsProve`, `Cslib.Crypto.AIROM.SaltedNIZK.fsVerify`: salted
  Fiat-Shamir prover and verifier against a fixed oracle `H`.
* `Cslib.Crypto.AIROM.SaltedNIZK.nizkSoundExp`, `Cslib.Crypto.AIROM.SaltedNIZK.nizkSoundGame`:
  adaptive soundness experiment (the adversary picks a false statement after seeing the salt) and
  its `AI-ROM` game.

## Main results

* `Cslib.Crypto.AIROM.SaltedNIZK.fsVerify_fsProve`: exact completeness of the compiled argument.
* `Cslib.Crypto.AIROM.SaltedNIZK.isQueryBounded_nizkSoundExp`: the experiment adds one query.
-/

namespace Cslib.Crypto.AIROM.SaltedNIZK

open Cslib.Probability Cslib.ProbOracleComp

/-- Abstract Sigma protocol for a relation `rel` with explicit prover randomness `Rnd`: first
message `commit x w ρ`, response `respond x w ρ c`, and verifier predicate `verify x com c resp`. -/
public structure SigmaProtocol (Stmt Wit Com Chal Resp Rnd : Type) where
  /-- The NP relation. -/
  rel : Stmt → Wit → Prop
  /-- Prover first message. -/
  commit : Stmt → Wit → Rnd → Com
  /-- Prover response to a challenge. -/
  respond : Stmt → Wit → Rnd → Chal → Resp
  /-- Verifier predicate. -/
  verify : Stmt → Com → Chal → Resp → Bool

variable {Stmt Wit Com Chal Resp Rnd Salt : Type}

/-- Perfect completeness: honest transcripts for true instances always verify. -/
@[expose] public def SigmaProtocol.IsComplete (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd) :
    Prop :=
  ∀ x w ρ c, sp.rel x w → sp.verify x (sp.commit x w ρ) c (sp.respond x w ρ c) = true

/-- Unique bad challenge (special soundness for false statements): for `x ∉ L` and every first
message `com`, an accepting transcript forces the challenge to equal `bad x com`. -/
@[expose] public def SigmaProtocol.UniqueBadChallenge
    (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd) (L : Set Stmt) (bad : Stmt → Com → Chal) :
    Prop :=
  ∀ x com c resp, x ∉ L → sp.verify x com c resp = true → c = bad x com

/-- Salted Fiat-Shamir prover against a fixed oracle `H`. -/
@[expose] public def fsProve (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd)
    (H : Salt × (Stmt × Com) → Chal) (a : Salt) (x : Stmt) (w : Wit) (ρ : Rnd) : Com × Resp :=
  (sp.commit x w ρ, sp.respond x w ρ (H (a, (x, sp.commit x w ρ))))

/-- Salted Fiat-Shamir verifier against a fixed oracle `H`. -/
@[expose] public def fsVerify (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd)
    (H : Salt × (Stmt × Com) → Chal) (a : Salt) (x : Stmt) : Com × Resp → Bool
  | (com, resp) => sp.verify x com (H (a, (x, com))) resp

/-- Exact completeness of the salted Fiat-Shamir compilation for every oracle, salt, and prover
randomness. -/
public theorem fsVerify_fsProve {sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd}
    (hsp : sp.IsComplete) (H : Salt × (Stmt × Com) → Chal) (a : Salt) {x : Stmt} {w : Wit}
    (hxw : sp.rel x w) (ρ : Rnd) : fsVerify sp H a x (fsProve sp H a x w ρ) = true :=
  hsp x w ρ _ hxw

/-- Salted correlation-hitting check: run `p`, query `H (a, key o)` on its output, and accept iff
`win o` holds for the returned challenge. -/
@[expose] public noncomputable def corrHit {D α : Type} (a : Salt) (key : α → D)
    (win : α → Chal → Bool) (p : ProbOracleComp (fun _ : Salt × D => Chal) α) :
    ProbOracleComp (fun _ : Salt × D => Chal) Bool := do
  let o ← p
  let c ← ProbOracleComp.query (a, key o)
  return win o c

/-- Statement/first-message key of a forged proof `(x, com, resp)`. -/
@[expose] public def forgeKey : Stmt × Com × Resp → Stmt × Com
  | (x, com, _) => (x, com)

/-- Soundness winning predicate: the statement is false and the transcript verifies. -/
@[expose] public def forgeWin (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd) (L : Set Stmt)
    [DecidablePred (· ∈ L)] : Stmt × Com × Resp → Chal → Bool
  | (x, com, resp), c => decide (x ∉ L ∧ sp.verify x com c resp = true)

/-- Adaptive soundness experiment: sample a uniform salt `a`, let `B a` output `(x, com, resp)`,
query `c = H (a, (x, com))`, and accept iff `x ∉ L` and `verify x com c resp`. -/
@[expose] public noncomputable def nizkSoundExp [Fintype Salt] [Nonempty Salt]
    (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd) (L : Set Stmt) [DecidablePred (· ∈ L)]
    (B : Salt → ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) (Stmt × Com × Resp)) :
    ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  corrHit a forgeKey (forgeWin sp L) (B a)

/-- `AI-ROM` adaptive soundness game for the salted Fiat-Shamir NIZK. -/
@[expose] public noncomputable def nizkSoundGame [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Stmt] [DecidableEq Stmt] [Fintype Com] [DecidableEq Com] [Fintype Chal]
    [Nonempty Chal] {S : ℕ} (sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd) (L : Set Stmt)
    [DecidablePred (· ∈ L)]
    (A : AIROMAdversary (Salt × (Stmt × Com)) Chal S Salt (Stmt × Com × Resp)) : Game :=
  airomGame (nizkSoundExp sp L) A

/-- The soundness experiment adds exactly one oracle query to the adversary's budget. -/
public theorem isQueryBounded_nizkSoundExp [Fintype Salt] [Nonempty Salt]
    {sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd} {L : Set Stmt} [DecidablePred (· ∈ L)] {T : ℕ}
    {B : Salt → ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) (Stmt × Com × Resp)}
    (hB : ∀ a, (B a).IsQueryBounded T) : (nizkSoundExp sp L B).IsQueryBounded (T + 1) := by
  unfold nizkSoundExp corrHit
  exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (hB a).bind fun _ => (IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by omega)

/-- Under a unique bad challenge, every accepting soundness outcome hits `bad` at its key. -/
public theorem forgeWin_eq_bad {sp : SigmaProtocol Stmt Wit Com Chal Resp Rnd} {L : Set Stmt}
    [DecidablePred (· ∈ L)] {bad : Stmt → Com → Chal} (hbad : sp.UniqueBadChallenge L bad) :
    ∀ o c, forgeWin sp L o c = true → c = Function.uncurry bad (forgeKey o)
  | (x, com, resp), c, h => by
    simp only [forgeWin, decide_eq_true_eq] at h
    exact hbad x com c resp h.1 h.2

end Cslib.Crypto.AIROM.SaltedNIZK
