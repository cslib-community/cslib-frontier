/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Oracles
import Mathlib.Tactic.Ring

/-!
# Security Experiments, Games, and Query Bounds for Salted Sanitizable Signatures

Defines the four adaptive `BF-ROM` / `AI-ROM` security experiments and games for salted
random-oracle sanitizable signatures and proves their experiment query bounds:

1. **Immutability (`immutExp`, `immutGame`, `isQueryBounded_immutExp`)**: an adaptive
   `q`-signing-query malicious sanitizer cannot forge a valid signature on any `(pkSan*, m*.fixed)`
   pair not signed by the signer (`(q + 1) * (T + 4)` queries).
2. **Sanitizer-Accountability (`sanAccExp`, `sanAccGame`, `isQueryBounded_sanAccExp`)**: an
   adaptive `q`-signing-query malicious sanitizer cannot produce a valid signature on an unsigned
   `(pkSan*, m*)` that `saltedSanitProof` and `saltedSanitJudge` attribute to `.signer`
   (`(q + 1) * (T + 4) + 2` queries).
3. **Signer-Accountability (`sigAccExp`, `sigAccGame`, `isQueryBounded_sigAccExp`)**: an adaptive
   `q`-sanitization-query malicious signer cannot produce a valid `(m*, sig*, proof*)` for an
   unsanitized message `m* not in sanLog` that `saltedSanitJudge` attributes to `.sanitizer`
   (`(q + 1) * (T + 3) + 3` queries). *Scope caveat*: `sigAccLoop` models the
   `pkSig`-oblivious message-only freshness predicate `m* not in sanLog` (not `(pkSig*, m*) not
   in sanLog`), because `SanitRoQuery` and `saltedSanitJudge` do not bind `pkSig` into `.cham` or
   `.tag` queries (a signer could otherwise sanitize `m*` under `pkSig_1` and re-invert
   `fSig pkSig_2` on the same digest to frame `pkSan` under `pkSig_2`).
4. **Transparency (`transpExp`, `transpGame`, `isQueryBounded_transpExp`)**: an adaptive `q`-round
   adversary with `LoR` fresh-vs.-sanitized signing, `Sign`, and `Sanit` oracles cannot
   distinguish freshly signed signatures (`b = false`) from sanitized signatures (`b = true`)
   (`(q + 1) * (T + 5)` queries).
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Immutability and Sanitizer-Accountability Experiments -/

section MaliciousSanitizer

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}

/-- Per-round input to an adaptive malicious-sanitizer adversary (shared by Immutability and
Sanitizer-Accountability): signer public key `pkSig`, public salt `salt`, and optional previous
`(state, signature)` reply. -/
public structure MalSanChallenge (SigPK Salt R State : Type) where
  /-- Honest signer's public key. -/
  pkSig : SigPK
  /-- Public per-key salt. -/
  salt : Salt
  /-- Private adversary state and signature returned from the previous signing query, if any. -/
  reply : Option (State × SanitSig Salt R)

/-- Adaptive malicious-sanitizer action: request a signature for `(pkSan, msg)` carrying
`nextState`, or submit a forgery `(pkSan, msg, sig)`. -/
public inductive MalSanQuery (SanPK FixMsg MutMsg Salt R State : Type) where
  /-- Request a signature on `msg` for designated sanitizer key `pkSan`. -/
  | sign (pkSan : SanPK) (msg : SanitMsg FixMsg MutMsg) (nextState : State)
  /-- Submit a candidate forgery `(pkSan, msg, sig)`. -/
  | forge (pkSan : SanPK) (msg : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R)

/-- Online malicious-sanitizer algorithm type. -/
public abbrev MalSanOnline (SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type) :=
  MalSanChallenge SigPK Salt R State →
    ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
      (MalSanQuery SanPK FixMsg MutMsg Salt R State)

/-- `(S, T)`-`AI-ROM` malicious-sanitizer adversary type. -/
public abbrev MalSanAdversary (SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type) (S : ℕ) :=
  AIROMAdversary (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R S
    (MalSanChallenge SigPK Salt R State) (MalSanQuery SanPK FixMsg MutMsg Salt R State)

/-- Adaptive `r`-signing-query Immutability loop: logs every signed `(pkSan, msg.fixed)` pair and
accepts a forgery iff `(pkSan*, m*.fixed)` was never signed and `Verify = true`. -/
@[expose] public noncomputable def immutLoop [AddCommGroup R] [Fintype Nonce] [Nonempty Nonce]
    [Fintype R] [DecidableEq SanPK] [DecidableEq FixMsg] [DecidableEq Salt] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → List (SanPK × FixMsg) → Option (State × SanitSig Salt R) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool
  | r, log, st => do
    match ← B ⟨pkSig, a, st⟩ with
    | .forge pkSan m sig =>
      let (_, ver) ← saltedSanitVerifyOracle (fun pk => fSig pk) (fun pk => fSan pk)
        pkSig pkSan a m sig
      return decide ((pkSan, m.fixed) ∉ log ∧ ver = true)
    | .sign pkSan m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let (sig, _) ← saltedSanitSignOracle fSig fSan pkSig pkSan a m
        immutLoop fSig fSan pkSig a B r' ((pkSan, m.fixed) :: log) (some (st', sig))

/-- Adaptive `q`-signing-query Immutability experiment. -/
@[expose] public noncomputable def immutExp [AddCommGroup R] [Fintype SigPK] [Nonempty SigPK]
    [Fintype Salt] [Nonempty Salt] [Fintype Nonce] [Nonempty Nonce] [Fintype R]
    [DecidableEq SanPK] [DecidableEq FixMsg] [DecidableEq Salt] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (q : ℕ)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool := do
  let pkSig ← ProbOracleComp.sample ($ᵗ SigPK)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  immutLoop fSig fSan pkSig a B q [] none

/-- The `AI-ROM` Immutability game. -/
@[expose] public noncomputable def immutGame [AddCommGroup R] [Fintype SigPK] [Nonempty SigPK]
    [Fintype SanPK] [DecidableEq SanPK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]
    {S : ℕ} (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (q : ℕ)
    (A : MalSanAdversary SigPK SanPK Salt FixMsg MutMsg Nonce R State S) : Game :=
  airomGame (immutExp fSig fSan q) A

/-- Adaptive `r`-signing-query Sanitizer-Accountability loop: records full `SanitLogEntry` values
and accepts a forgery `(pkSan*, m*, sig*)` iff `Verify = true`, `(pkSan*, m*)` was never signed,
and `saltedSanitJudge` with `saltedSanitProof log` attributes it to `.signer`. -/
@[expose] public noncomputable def sanAccLoop [AddCommGroup R] [Fintype Nonce] [Nonempty Nonce]
    [Fintype R] [DecidableEq SanPK] [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq Salt]
    [DecidableEq R] (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → List (SanitLogEntry SanPK FixMsg MutMsg Nonce R) → Option (State × SanitSig Salt R) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool
  | r, log, st => do
    match ← B ⟨pkSig, a, st⟩ with
    | .forge pkSan m sig =>
      let (h1, ver) ← saltedSanitVerifyOracle (fun pk => fSig pk) (fun pk => fSan pk)
        pkSig pkSan a m sig
      let proof := saltedSanitProof log pkSan m sig h1
      let verdict ← saltedSanitJudgeGivenVerOracle (fun pk => fSan pk) pkSan a m sig h1 ver proof
      return decide (ver = true ∧ (∀ e ∈ log, ¬ (e.pkSan = pkSan ∧ e.msg = m)) ∧
        verdict = .signer)
    | .sign pkSan m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let (sig, entry) ← saltedSanitSignOracle fSig fSan pkSig pkSan a m
        sanAccLoop fSig fSan pkSig a B r' (entry :: log) (some (st', sig))

/-- Adaptive `q`-signing-query Sanitizer-Accountability experiment. -/
@[expose] public noncomputable def sanAccExp [AddCommGroup R] [Fintype SigPK] [Nonempty SigPK]
    [Fintype Salt] [Nonempty Salt] [Fintype Nonce] [Nonempty Nonce] [Fintype R]
    [DecidableEq SanPK] [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq Salt]
    [DecidableEq R] (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (q : ℕ)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool := do
  let pkSig ← ProbOracleComp.sample ($ᵗ SigPK)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  sanAccLoop fSig fSan pkSig a B q [] none

/-- The `AI-ROM` Sanitizer-Accountability game. -/
@[expose] public noncomputable def sanAccGame [AddCommGroup R] [Fintype SigPK] [Nonempty SigPK]
    [Fintype SanPK] [DecidableEq SanPK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]
    {S : ℕ} (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (q : ℕ)
    (A : MalSanAdversary SigPK SanPK Salt FixMsg MutMsg Nonce R State S) : Game :=
  airomGame (sanAccExp fSig fSan q) A

private theorem isQueryBounded_immutLoop [AddCommGroup R] [Fintype Nonce] [Nonempty Nonce]
    [Fintype R] [DecidableEq SanPK] [DecidableEq FixMsg] [DecidableEq Salt] [DecidableEq R]
    {T : ℕ} (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    {B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (SanPK × FixMsg)) (st : Option (State × SanitSig Salt R)),
      (immutLoop fSig fSan pkSig a B r log st).IsQueryBounded ((r + 1) * (T + 4))
  | 0, log, st => by
    unfold immutLoop
    refine ((hB ⟨pkSig, a, st⟩).bind (m := 4) fun resp => ?_).mono (by omega)
    cases resp with
    | forge pkSan m sig =>
      exact ((isQueryBounded_saltedSanitVerifyOracle (Nonce := Nonce) _ _ pkSig pkSan a m sig).bind
        fun _ => .pure _ 0).mono (by omega)
    | sign _ _ _ => exact .pure false 4
  | r' + 1, log, st => by
    unfold immutLoop
    have heq : T + (4 + (r' + 1) * (T + 4)) = (r' + 2) * (T + 4) := by ring
    refine ((hB ⟨pkSig, a, st⟩).bind fun resp => ?_).mono heq.le
    cases resp with
    | forge pkSan m sig =>
      exact ((isQueryBounded_saltedSanitVerifyOracle (Nonce := Nonce) _ _ pkSig pkSan a m sig).bind
        fun _ => .pure _ 0).mono (by omega)
    | sign pkSan m st' =>
      exact (isQueryBounded_saltedSanitSignOracle (Nonce := Nonce) fSig fSan pkSig pkSan a m).bind
        fun res => isQueryBounded_immutLoop fSig fSan pkSig a hB r' ((pkSan, m.fixed) :: log)
          (some (st', res.1))

/-- `immutExp fSig fSan q` lifts a per-round `T`-query adversary to a `((q + 1) * (T + 4))`-query
experiment. -/
public theorem isQueryBounded_immutExp [AddCommGroup R] [Fintype SigPK] [Nonempty SigPK]
    [Fintype Salt] [Nonempty Salt] [Fintype Nonce] [Nonempty Nonce] [Fintype R]
    [DecidableEq SanPK] [DecidableEq FixMsg] [DecidableEq Salt] [DecidableEq R] {q T : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    {B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (immutExp fSig fSan q B).IsQueryBounded ((q + 1) * (T + 4)) := by
  unfold immutExp
  simpa using (IsQueryBounded.sample ($ᵗ SigPK)).bind fun pkSig =>
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      isQueryBounded_immutLoop fSig fSan pkSig a hB q [] none

private theorem isQueryBounded_sanAccLoop [AddCommGroup R] [Fintype Nonce] [Nonempty Nonce]
    [Fintype R] [DecidableEq SanPK] [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq Salt]
    [DecidableEq R] {T : ℕ} (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK)
    (a : Salt) {B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (SanitLogEntry SanPK FixMsg MutMsg Nonce R))
      (st : Option (State × SanitSig Salt R)),
      (sanAccLoop fSig fSan pkSig a B r log st).IsQueryBounded ((r + 1) * (T + 4) + 2)
  | 0, log, st => by
    unfold sanAccLoop
    refine ((hB ⟨pkSig, a, st⟩).bind (m := 6) fun resp => ?_).mono (by omega)
    cases resp with
    | forge pkSan m sig =>
      exact ((isQueryBounded_saltedSanitVerifyOracle (Nonce := Nonce) _ _ pkSig pkSan a m sig).bind
        fun res => (isQueryBounded_saltedSanitJudgeGivenVerOracle _ pkSan a m sig res.1 res.2
          (saltedSanitProof log pkSan m sig res.1)).bind fun _ => .pure _ 0).mono (by omega)
    | sign _ _ _ => exact .pure false 6
  | r' + 1, log, st => by
    unfold sanAccLoop
    have heq : T + (4 + ((r' + 1) * (T + 4) + 2)) = (r' + 2) * (T + 4) + 2 := by ring
    refine ((hB ⟨pkSig, a, st⟩).bind fun resp => ?_).mono heq.le
    cases resp with
    | forge pkSan m sig =>
      exact ((isQueryBounded_saltedSanitVerifyOracle (Nonce := Nonce) _ _ pkSig pkSan a m sig).bind
        fun res => (isQueryBounded_saltedSanitJudgeGivenVerOracle _ pkSan a m sig res.1 res.2
          (saltedSanitProof log pkSan m sig res.1)).bind fun _ => .pure _ 0).mono (by omega)
    | sign pkSan m st' =>
      exact (isQueryBounded_saltedSanitSignOracle (Nonce := Nonce) fSig fSan pkSig pkSan a m).bind
        fun res => isQueryBounded_sanAccLoop fSig fSan pkSig a hB r' (res.2 :: log)
          (some (st', res.1))

/-- `sanAccExp fSig fSan q` lifts a per-round `T`-query adversary to a
`((q + 1) * (T + 4) + 2)`-query experiment. -/
public theorem isQueryBounded_sanAccExp [AddCommGroup R] [Fintype SigPK] [Nonempty SigPK]
    [Fintype Salt] [Nonempty Salt] [Fintype Nonce] [Nonempty Nonce] [Fintype R]
    [DecidableEq SanPK] [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq Salt]
    [DecidableEq R] {q T : ℕ} (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    {B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (sanAccExp fSig fSan q B).IsQueryBounded ((q + 1) * (T + 4) + 2) := by
  unfold sanAccExp
  simpa using (IsQueryBounded.sample ($ᵗ SigPK)).bind fun pkSig =>
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      isQueryBounded_sanAccLoop fSig fSan pkSig a hB q [] none

end MaliciousSanitizer

/-! ### Signer-Accountability Experiment -/

section MaliciousSigner

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}

/-- Per-round input to an adaptive malicious-signer adversary: honest sanitizer public key `pkSan`,
public salt `salt`, and optional previous `(state, sanitization reply)` pair. -/
public structure MalSigChallenge (SanPK Salt R State : Type) where
  /-- Honest sanitizer's public key. -/
  pkSan : SanPK
  /-- Public per-key salt. -/
  salt : Salt
  /-- Private adversary state and optional sanitized signature returned on the previous query. -/
  reply : Option (State × Option (SanitSig Salt R))

/-- Adaptive malicious-signer action: request sanitization of `(pkSig, msg, sig)` to `newMutable`,
or submit a framing attempt `(pkSig, msg, sig, proof)`. -/
public inductive MalSigQuery (SigPK FixMsg MutMsg Nonce Salt R State : Type) where
  /-- Query the honest sanitizer oracle to rewrite `msg.mutable` to `newMutable`. -/
  | sanit (pkSig : SigPK) (msg : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R)
      (newMutable : MutMsg) (nextState : State)
  /-- Submit a candidate framing tuple `(pkSig, msg, sig, proof)` against the honest sanitizer. -/
  | frame (pkSig : SigPK) (msg : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R)
      (proof : Option (SanitProof MutMsg Nonce R))

/-- Online malicious-signer algorithm type. -/
public abbrev MalSigOnline (SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type) :=
  MalSigChallenge SanPK Salt R State →
    ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
      (MalSigQuery SigPK FixMsg MutMsg Nonce Salt R State)

/-- `(S, T)`-`AI-ROM` malicious-signer adversary type. -/
public abbrev MalSigAdversary (SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type) (S : ℕ) :=
  AIROMAdversary (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R S
    (MalSigChallenge SanPK Salt R State) (MalSigQuery SigPK FixMsg MutMsg Nonce Salt R State)

/-- Adaptive `r`-sanitization-query Signer-Accountability loop: logs every sanitized output message
`{ fixed := m.fixed, mutable := mMut' }` produced by `Sanit` and accepts a framing attempt iff
`m* not in sanLog` and `Judge = .sanitizer`. Note: targets the `pkSig`-oblivious message-only
freshness notion `m* not in sanLog` rather than `(pkSig*, m*) not in sanLog`, since
`SanitRoQuery` and `saltedSanitJudge` do not bind `pkSig` into `.cham` or `.tag` (preventing
cross-`pkSig` collision transfer only under message-only freshness). -/
@[expose] public noncomputable def sigAccLoop [AddCommGroup R] [Fintype R]
    [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq Salt] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSan : SanPK) (a : Salt)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → List (SanitMsg FixMsg MutMsg) → Option (State × Option (SanitSig Salt R)) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool
  | r, sanLog, st => do
    match ← B ⟨pkSan, a, st⟩ with
    | .frame pkSig m sig proof =>
      let (h1, ver) ← saltedSanitVerifyOracle (fun pk => fSig pk) (fun pk => fSan pk)
        pkSig pkSan a m sig
      let verdict ← saltedSanitJudgeGivenVerOracle (fun pk => fSan pk) pkSan a m sig h1 ver proof
      return decide (m ∉ sanLog ∧ verdict = .sanitizer)
    | .sanit pkSig m sig mMut' st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let res ← saltedSanitSanitOracle fSig fSan pkSig pkSan a m sig mMut'
        let sanLog' := match res with
          | none => sanLog
          | some _ => ⟨m.fixed, mMut'⟩ :: sanLog
        sigAccLoop fSig fSan pkSan a B r' sanLog' (some (st', res))

/-- Adaptive `q`-sanitization-query Signer-Accountability experiment. -/
@[expose] public noncomputable def sigAccExp [AddCommGroup R] [Fintype SanPK] [Nonempty SanPK]
    [Fintype Salt] [Nonempty Salt] [Fintype R]
    [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq Salt] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (q : ℕ)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool := do
  let pkSan ← ProbOracleComp.sample ($ᵗ SanPK)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  sigAccLoop fSig fSan pkSan a B q [] none

/-- The `AI-ROM` Signer-Accountability game. -/
@[expose] public noncomputable def sigAccGame [AddCommGroup R] [Fintype SanPK] [Nonempty SanPK]
    [DecidableEq SanPK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    [Fintype Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]
    {S : ℕ} (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (q : ℕ)
    (A : MalSigAdversary SigPK SanPK Salt FixMsg MutMsg Nonce R State S) : Game :=
  airomGame (sigAccExp fSig fSan q) A

private theorem isQueryBounded_sigAccLoop [AddCommGroup R] [Fintype R]
    [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq Salt] [DecidableEq R] {T : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSan : SanPK) (a : Salt)
    {B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (sanLog : List (SanitMsg FixMsg MutMsg))
      (st : Option (State × Option (SanitSig Salt R))),
      (sigAccLoop fSig fSan pkSan a B r sanLog st).IsQueryBounded ((r + 1) * (T + 3) + 3)
  | 0, sanLog, st => by
    unfold sigAccLoop
    refine ((hB ⟨pkSan, a, st⟩).bind (m := 6) fun resp => ?_).mono (by omega)
    cases resp with
    | frame pkSig m sig proof =>
      exact ((isQueryBounded_saltedSanitVerifyOracle (Nonce := Nonce) _ _ pkSig pkSan a m sig).bind
        fun res => (isQueryBounded_saltedSanitJudgeGivenVerOracle _ pkSan a m sig res.1 res.2
          proof).bind fun _ => .pure _ 0).mono (by omega)
    | sanit _ _ _ _ _ => exact .pure false 6
  | r' + 1, sanLog, st => by
    unfold sigAccLoop
    have heq : T + (3 + ((r' + 1) * (T + 3) + 3)) = (r' + 2) * (T + 3) + 3 := by ring
    refine ((hB ⟨pkSan, a, st⟩).bind fun resp => ?_).mono heq.le
    cases resp with
    | frame pkSig m sig proof =>
      exact ((isQueryBounded_saltedSanitVerifyOracle (Nonce := Nonce) _ _ pkSig pkSan a m sig).bind
        fun res => (isQueryBounded_saltedSanitJudgeGivenVerOracle _ pkSan a m sig res.1 res.2
          proof).bind fun _ => .pure _ 0).mono (by omega)
    | sanit pkSig m sig mMut' st' =>
      exact (isQueryBounded_saltedSanitSanitOracle (Nonce := Nonce) fSig fSan pkSig pkSan a m sig
        mMut').bind fun res =>
          isQueryBounded_sigAccLoop fSig fSan pkSan a hB r'
            (match res with | none => sanLog | some _ => ⟨m.fixed, mMut'⟩ :: sanLog)
            (some (st', res))

/-- `sigAccExp fSig fSan q` lifts a per-round `T`-query adversary to a
`((q + 1) * (T + 3) + 3)`-query experiment. -/
public theorem isQueryBounded_sigAccExp [AddCommGroup R] [Fintype SanPK] [Nonempty SanPK]
    [Fintype Salt] [Nonempty Salt] [Fintype R]
    [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq Salt] [DecidableEq R] {q T : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    {B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (sigAccExp fSig fSan q B).IsQueryBounded ((q + 1) * (T + 3) + 3) := by
  unfold sigAccExp
  simpa using (IsQueryBounded.sample ($ᵗ SanPK)).bind fun pkSan =>
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      isQueryBounded_sigAccLoop fSig fSan pkSan a hB q [] none

end MaliciousSigner

/-! ### Transparency Experiment -/

section Transparency

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}

/-- Per-round input to an adaptive Transparency adversary: `(pkSig, pkSan, salt)` and optional
previous `(state, oracle reply)` pair. -/
public structure TranspChallenge (SigPK SanPK Salt R State : Type) where
  /-- Honest signer public key. -/
  pkSig : SigPK
  /-- Honest sanitizer public key. -/
  pkSan : SanPK
  /-- Public per-key salt. -/
  salt : Salt
  /-- Private adversary state and optional signature reply from the previous round. -/
  reply : Option (State × Option (SanitSig Salt R))

/-- Adaptive Transparency action: query the Left-or-Right `Sign/Sanit` oracle on an admissible
modification `(fixed, origMut -> newMut)`, query the honest `Sign` or `Sanit` oracle directly,
or output a final distinguishing bit `guess`. -/
public inductive TranspQuery (FixMsg MutMsg Salt R State : Type) where
  /-- Query the challenge `Sign/Sanit` oracle: freshly signs `(fixed, newMut)` when `b = false`,
  or signs `(fixed, origMut)` and sanitizes to `newMut` when `b = true`. -/
  | lor (fixed : FixMsg) (origMut : MutMsg) (newMut : MutMsg) (nextState : State)
  /-- Query the honest `Sign` oracle directly (identical in both worlds). -/
  | sign (msg : SanitMsg FixMsg MutMsg) (nextState : State)
  /-- Query the honest `Sanit` oracle directly (identical in both worlds). -/
  | sanit (msg : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R) (newMut : MutMsg)
      (nextState : State)
  /-- Output the final distinguishing guess. -/
  | guess (bit : Bool)

/-- Online Transparency adversary algorithm type. -/
public abbrev TranspOnline (SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type) :=
  TranspChallenge SigPK SanPK Salt R State →
    ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
      (TranspQuery FixMsg MutMsg Salt R State)

/-- `(S, T)`-`AI-ROM` Transparency adversary type. -/
public abbrev TranspAdversary (SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type) (S : ℕ) :=
  AIROMAdversary (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R S
    (TranspChallenge SigPK SanPK Salt R State) (TranspQuery FixMsg MutMsg Salt R State)

/-- Oracle-level Left-or-Right `Sign/Sanit` call: signs `(fixed, newMut)` directly when
`b = false` (4 RO queries), or signs `(fixed, origMut)` and sanitizes to `newMut` when `b = true`
(5 RO queries). In the `b = true` branch, the post-verification chameleon-collision step is inlined
directly on `entry0.chDigest`; since a freshly generated `Sign(m0)` signature always passes
`saltedSanitVerifyOracle`, this is distributionally identical to `Sanit(Sign(m0), m1)` for every
fixed RO while avoiding 2 redundant verification queries. -/
@[expose] public noncomputable def transpLorOracle [AddCommGroup R] [Fintype Nonce]
    [Nonempty Nonce] [Fintype R] (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (b : Bool)
    (mFix : FixMsg) (mMut0 mMut1 : MutMsg) :
    ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
      (SanitSig Salt R) :=
  if b then do
    let (sig0, entry0) ← saltedSanitSignOracle fSig fSan pkSig pkSan a ⟨mFix, mMut0⟩
    let t' ← ProbOracleComp.sample ($ᵗ R)
    let c' ← ProbOracleComp.query (a, .cham ⟨mFix, sig0.tagCom, mMut1, t'⟩)
    let r' := (fSan pkSan).symm (entry0.chDigest - c')
    return ⟨a, sig0.tagCom, t', r', sig0.fdhPreimage⟩
  else do
    let (sig1, _) ← saltedSanitSignOracle fSig fSan pkSig pkSan a ⟨mFix, mMut1⟩
    return sig1

/-- Adaptive `r`-query Transparency loop for world `b : Bool` (`false` = Fresh, `true` = Sanitized).
-/
@[expose] public noncomputable def transpLoop [AddCommGroup R] [Fintype Nonce] [Nonempty Nonce]
    [Fintype R] [DecidableEq Salt] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (b : Bool) (B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → Option (State × Option (SanitSig Salt R)) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool
  | r, st => do
    match ← B ⟨pkSig, pkSan, a, st⟩ with
    | .guess bit => return bit
    | .lor mFix mMut0 mMut1 st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let sig ← transpLorOracle fSig fSan pkSig pkSan a b mFix mMut0 mMut1
        transpLoop fSig fSan pkSig pkSan a b B r' (some (st', some sig))
    | .sign m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let (sig, _) ← saltedSanitSignOracle fSig fSan pkSig pkSan a m
        transpLoop fSig fSan pkSig pkSan a b B r' (some (st', some sig))
    | .sanit m sig mMut' st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let res ← saltedSanitSanitOracle fSig fSan pkSig pkSan a m sig mMut'
        transpLoop fSig fSan pkSig pkSan a b B r' (some (st', res))

/-- Adaptive `q`-query Transparency experiment (`b = false`: Fresh, `b = true`: Sanitized). -/
@[expose] public noncomputable def transpExp [AddCommGroup R] [Fintype SigPK] [Nonempty SigPK]
    [Fintype SanPK] [Nonempty SanPK] [Fintype Salt] [Nonempty Salt] [Fintype Nonce]
    [Nonempty Nonce] [Fintype R] [DecidableEq Salt] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (q : ℕ) (b : Bool)
    (B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool := do
  let pkSig ← ProbOracleComp.sample ($ᵗ SigPK)
  let pkSan ← ProbOracleComp.sample ($ᵗ SanPK)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  transpLoop fSig fSan pkSig pkSan a b B q none

/-- The `AI-ROM` Transparency game for world `b : Bool`. -/
@[expose] public noncomputable def transpGame [AddCommGroup R] [Fintype SigPK] [Nonempty SigPK]
    [Fintype SanPK] [Nonempty SanPK] [DecidableEq SanPK] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]
    {S : ℕ} (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (q : ℕ) (b : Bool)
    (A : TranspAdversary SigPK SanPK Salt FixMsg MutMsg Nonce R State S) : Game :=
  airomGame (transpExp fSig fSan q b) A

/-- Query bound `5` for `transpLorOracle`. -/
public theorem isQueryBounded_transpLorOracle [AddCommGroup R] [Fintype Nonce] [Nonempty Nonce]
    [Fintype R] (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (b : Bool)
    (mFix : FixMsg) (mMut0 mMut1 : MutMsg) :
    (transpLorOracle (Nonce := Nonce) fSig fSan pkSig pkSan a b mFix mMut0 mMut1).IsQueryBounded
      5 := by
  unfold transpLorOracle
  cases b with
  | false =>
    exact ((isQueryBounded_saltedSanitSignOracle (Nonce := Nonce) fSig fSan pkSig pkSan a
      ⟨mFix, mMut1⟩).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
  | true =>
    refine ((isQueryBounded_saltedSanitSignOracle (Nonce := Nonce) fSig fSan pkSig pkSan a
      ⟨mFix, mMut0⟩).bind (m := 1) fun _ => ?_).mono (by omega)
    simpa using (IsQueryBounded.sample ($ᵗ R)).bind fun _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Query bound `((r + 1) * T + 5 * r)` for `transpLoop`. -/
public theorem isQueryBounded_transpLoop [AddCommGroup R] [Fintype Nonce] [Nonempty Nonce]
    [Fintype R] [DecidableEq Salt] [DecidableEq R] {T : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (b : Bool) {B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × Option (SanitSig Salt R))),
      (transpLoop fSig fSan pkSig pkSan a b B r st).IsQueryBounded ((r + 1) * T + 5 * r)
  | 0, st => by
    unfold transpLoop
    refine ((hB ⟨pkSig, pkSan, a, st⟩).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp with
    | guess bit => exact .pure bit 0
    | lor _ _ _ _ => exact .pure false 0
    | sign _ _ => exact .pure false 0
    | sanit _ _ _ _ => exact .pure false 0
  | r' + 1, st => by
    unfold transpLoop
    have heq : T + (5 + ((r' + 1) * T + 5 * r')) = (r' + 2) * T + 5 * (r' + 1) := by ring
    refine ((hB ⟨pkSig, pkSan, a, st⟩).bind fun resp => ?_).mono heq.le
    cases resp with
    | guess bit => exact .pure bit (5 + ((r' + 1) * T + 5 * r'))
    | lor mFix mMut0 mMut1 st' =>
      exact (isQueryBounded_transpLorOracle (Nonce := Nonce) fSig fSan pkSig pkSan a b mFix mMut0
        mMut1).bind fun sig =>
          isQueryBounded_transpLoop fSig fSan pkSig pkSan a b hB r' (some (st', some sig))
    | sign m st' =>
      exact ((isQueryBounded_saltedSanitSignOracle (Nonce := Nonce) fSig fSan pkSig pkSan a
        m).mono (by omega : 4 ≤ 5)).bind fun res =>
          isQueryBounded_transpLoop fSig fSan pkSig pkSan a b hB r' (some (st', some res.1))
    | sanit m sig mMut' st' =>
      exact ((isQueryBounded_saltedSanitSanitOracle (Nonce := Nonce) fSig fSan pkSig pkSan a m sig
        mMut').mono (by omega : 3 ≤ 5)).bind fun res =>
          isQueryBounded_transpLoop fSig fSan pkSig pkSan a b hB r' (some (st', res))

/-- `transpExp fSig fSan q b` lifts a per-round `T`-query adversary to a `((q + 1) * (T + 5))`-query
experiment (uniformly in `b`). -/
public theorem isQueryBounded_transpExp [AddCommGroup R] [Fintype SigPK] [Nonempty SigPK]
    [Fintype SanPK] [Nonempty SanPK] [Fintype Salt] [Nonempty Salt] [Fintype Nonce]
    [Nonempty Nonce] [Fintype R] [DecidableEq Salt] [DecidableEq R] {q T : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (b : Bool)
    {B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (transpExp fSig fSan q b B).IsQueryBounded ((q + 1) * (T + 5)) := by
  unfold transpExp
  have hle : (q + 1) * T + 5 * q ≤ (q + 1) * (T + 5) := by
    calc (q + 1) * T + 5 * q ≤ (q + 1) * T + 5 * (q + 1) := by omega
      _ = (q + 1) * (T + 5) := by ring
  exact ((IsQueryBounded.sample ($ᵗ SigPK)).bind fun pkSig =>
    (IsQueryBounded.sample ($ᵗ SanPK)).bind fun pkSan =>
      (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
        isQueryBounded_transpLoop fSig fSan pkSig pkSan a b hB q none).mono (by omega)

end Transparency

end Cslib.Crypto.AIROM.SaltedSanitizableSig
