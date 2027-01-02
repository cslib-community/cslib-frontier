/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Games
public import CslibFrontier.Languages.Probabilistic.Oracle.Trace

/-!
# Salted Random-Oracle HIBE: Trapdoor-Free Bilinear Diffie-Hellman (`BDH`) Target Game

Defines the trapdoor-free `H1`-reprogramming oracle `hibeProgramH1`, simulated key extractor
`hibeSimKey`, simulated challenge ciphertext `hibeSimChallengeCT`, tracing loops
`hibeBDHSimPostLoop` / `hibeBDHSimPreLoop`, and the fixed-salt and salt-averaged selective-ID
`BDH` extraction target games `saltedHibeBDHGameAt` / `saltedHibeBDHGame`.

The simulator receives only `(a_sk * g1, a_sk * g2, b * g2, c * g1, c * g2)` (never `a_sk`, `b`,
or `c`) and extracts a uniformly chosen logged `H2` query against `(a_sk * b * c) * pair g1 g2`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedHIBE.hibeProgramH1Val`,
  `Cslib.Crypto.AIROM.SaltedHIBE.hibeProgramH1`, `Cslib.Crypto.AIROM.SaltedHIBE.hibeSimKey`,
  `Cslib.Crypto.AIROM.SaltedHIBE.hibeSimChallengeCT`,
  `Cslib.Crypto.AIROM.SaltedHIBE.hibeExtractTargetGt`.
* `Cslib.Crypto.AIROM.SaltedHIBE.hibeBDHSimPostLoop`,
  `Cslib.Crypto.AIROM.SaltedHIBE.hibeBDHSimPreLoop`,
  `Cslib.Crypto.AIROM.SaltedHIBE.saltedHibeBDHGameAt`,
  `Cslib.Crypto.AIROM.SaltedHIBE.saltedHibeBDHGame`.

## Main results

* `Cslib.Crypto.AIROM.SaltedHIBE.saltedHibeBDHGameAt_zero_queries`,
  `Cslib.Crypto.AIROM.SaltedHIBE.saltedHibeBDHGame_zero_queries`: `T = 0` yields `PMF.pure false`.
* `Cslib.Crypto.AIROM.SaltedHIBE.succProbability_saltedHibeBDHGameAt_singleQuery`,
  `Cslib.Crypto.AIROM.SaltedHIBE.succProbability_saltedHibeBDHGame_singleQuery`: exact success
  probability of a single-`H2`-query probe adversary.
-/

namespace Cslib.Crypto.AIROM.SaltedHIBE

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal Probability

/-- Extract the `i`-th logged salt-`a` `H2` query (`Sum.inr gt`) from an execution trace. -/
@[expose] public def hibeExtractTargetGt {L : ℕ} {Salt Id Gₜ : Type} [DecidableEq Salt] (a : Salt)
    (log : List (SaltedHibeDomain L Salt Id Gₜ)) (i : ℕ) : Option Gₜ :=
  match log[i]? with
  | some (a', Sum.inr gt) => if a' = a then some gt else none
  | _ => none

section TargetBDH

variable {L mLen : ℕ} {F G₁ G₂ Gₜ Salt Id State Req : Type}
  [Field F]
  [AddCommGroup G₂] [Module F G₂]

/-- Programmed `H1` value on salt `a` for selective target `idStar`: sets `(0, idStar.root) |-> B2`,
on-path components `(j, idStar.path[j - 1]) |-> x * g2`, and off-path components `|-> x * g2 - B2`.
Uses only public `g2`, `B2 = b * g2`, and local scalars `x`. -/
@[expose] public def hibeProgramH1Val [DecidableEq Id] (idStar : HibeId L Id) (g₂ B₂ : G₂)
    (x : Fin (L + 1) × Id → F) (p : Fin (L + 1) × Id) : G₂ :=
  if p.1.val = 0 then
    if p.2 = idStar.root then B₂ else x p • g₂
  else
    if idStar.path[p.1.val - 1]? = some p.2 then x p • g₂ else x p • g₂ - B₂

/-- Reprogram the `Sum.inl` (`H1`) coordinates on salt `a` of `H0` using `hibeProgramH1Val`,
leaving all other salts, `H2` (`Sum.inr`) entries, and unused projections untouched. -/
@[expose] public def hibeProgramH1 [DecidableEq Salt] [DecidableEq Id]
    (a : Salt) (idStar : HibeId L Id) (g₂ B₂ : G₂) (x : Fin (L + 1) × Id → F)
    (H0 : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen) :
    SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen
  | (a', Sum.inl p) =>
    if a' = a then (hibeProgramH1Val idStar g₂ B₂ x p, (H0 (a', Sum.inl p)).2)
    else H0 (a', Sum.inl p)
  | (a', Sum.inr gt) => H0 (a', Sum.inr gt)

/-- Trapdoor-free simulated challenge ciphertext for `idStar` built from `(C1, C2)` and `v`. -/
@[expose] public def hibeSimChallengeCT (idStar : HibeId L Id) (x : Fin (L + 1) × Id → F)
    (C₁ : G₁) (C₂ : G₂) (v : BitString mLen) : HibeCT G₁ G₂ mLen where
  u0 := C₁
  us := List.ofFn fun j : Fin idStar.path.length =>
    x (⟨j.val + 1, Nat.succ_lt_succ (lt_of_lt_of_le j.isLt idStar.depth_le)⟩, idStar.path[j]) •
      C₂
  v := v

variable [AddCommGroup G₁] [Module F G₁]

/-- Trapdoor-free simulated secret key for any `id` not a prefix of `idStar`, built solely from
`(A1, A2, B2) = (a * g1, a * g2, b * g2)`, scalar table `x`, and delegation scalars `ts`. -/
@[expose] public def hibeSimKey [DecidableEq Id] (g₁ : G₁) (g₂ : G₂)
    (A₁ : G₁) (A₂ B₂ : G₂) (idStar : HibeId L Id) (x : Fin (L + 1) × Id → F)
    (id : HibeId L Id) (ts : Fin id.path.length → F) : HibeSK G₁ G₂ :=
  let extSum : G₂ :=
    ∑ j : Fin id.path.length,
      ts j • hibeProgramH1Val idStar g₂ B₂ x
        (⟨j.val + 1, Nat.succ_lt_succ (lt_of_lt_of_le j.isLt id.depth_le)⟩, id.path[j])
  if id.root ≠ idStar.root then
    ⟨x (⟨0, Nat.zero_lt_succ L⟩, id.root) • A₂ + extSum, List.ofFn fun j => ts j • g₁⟩
  else
    match HibeId.firstDiverge idStar id with
    | none => ⟨0, []⟩
    | some jStar =>
      ⟨x (⟨jStar.val + 1, Nat.succ_lt_succ (lt_of_lt_of_le jStar.isLt id.depth_le)⟩,
          id.path[jStar]) • A₂ + extSum,
        List.ofFn fun j => if j = jStar then A₁ + ts j • g₁ else ts j • g₁⟩

variable [Fintype F] [DecidableEq Id]

/-- Query-logging `traceHandler` for `SaltedHibeDomain`. -/
public abbrev hibeTrace (L mLen : ℕ) (Salt Id G₂ Gₜ : Type) :=
  OracleComp.traceHandler
    (ProbOracleComp.query
      (spec := fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen))
    (fun d _ => [d])

/-- Post-challenge trapdoor-free BDH simulation loop logging all adversary RO queries. -/
@[expose] public noncomputable def hibeBDHSimPostLoop (g₁ : G₁) (g₂ : G₂)
    (A₁ : G₁) (A₂ B₂ : G₂) (idStar : HibeId L Id) (a : Salt) (x : Fin (L + 1) × Id → F)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    ℕ → Option (State × SaltedHibeReply G₁ G₂ mLen) →
      List (SaltedHibeDomain L Salt Id Gₜ) →
      ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen)
        (List (SaltedHibeDomain L Salt Id Gₜ))
  | 0, prev, log => do
    let (_, log') ←
      (ProbOracleComp.simulateState (hibeTrace L mLen Salt Id G₂ Gₜ) (B ⟨a, A₁, prev⟩)).run log
    pure log'
  | rem + 1, prev, log => do
    let (resp, log') ←
      (ProbOracleComp.simulateState (hibeTrace L mLen Salt Id G₂ Gₜ) (B ⟨a, A₁, prev⟩)).run log
    match resp with
    | .halt _ => pure log'
    | .challenge _ _ => pure log'
    | .extract id st' =>
      if id.isPrefixOf idStar then
        hibeBDHSimPostLoop g₁ g₂ A₁ A₂ B₂ idStar a x B rem (some (st', .extractKey none)) log'
      else
        let ts ← ProbOracleComp.sample ($ᵗ (Fin id.path.length → F))
        let sk := hibeSimKey g₁ g₂ A₁ A₂ B₂ idStar x id ts
        hibeBDHSimPostLoop g₁ g₂ A₁ A₂ B₂ idStar a x B rem (some (st', .extractKey (some sk))) log'

/-- Pre-challenge trapdoor-free BDH simulation loop logging all adversary RO queries and answering
the challenge with a uniform random pad `vRand`. -/
@[expose] public noncomputable def hibeBDHSimPreLoop (g₁ : G₁) (g₂ : G₂)
    (A₁ : G₁) (A₂ B₂ : G₂) (C₁ : G₁) (C₂ : G₂) (idStar : HibeId L Id) (a : Salt)
    (x : Fin (L + 1) × Id → F) (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    ℕ → Option (State × SaltedHibeReply G₁ G₂ mLen) →
      List (SaltedHibeDomain L Salt Id Gₜ) →
      ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen)
        (List (SaltedHibeDomain L Salt Id Gₜ))
  | 0, prev, log => do
    let (resp, log') ←
      (ProbOracleComp.simulateState (hibeTrace L mLen Salt Id G₂ Gₜ) (B ⟨a, A₁, prev⟩)).run log
    match resp with
    | .halt _ => pure log'
    | .extract _ _ => pure log'
    | .challenge _ st' =>
      let vRand ← ProbOracleComp.sample ($ᵗ BitString mLen)
      let ct := hibeSimChallengeCT idStar x C₁ C₂ vRand
      hibeBDHSimPostLoop g₁ g₂ A₁ A₂ B₂ idStar a x B 0 (some (st', .challengeCT ct)) log'
  | rem + 1, prev, log => do
    let (resp, log') ←
      (ProbOracleComp.simulateState (hibeTrace L mLen Salt Id G₂ Gₜ) (B ⟨a, A₁, prev⟩)).run log
    match resp with
    | .halt _ => pure log'
    | .extract id st' =>
      if id.isPrefixOf idStar then
        hibeBDHSimPreLoop g₁ g₂ A₁ A₂ B₂ C₁ C₂ idStar a x B rem (some (st', .extractKey none)) log'
      else
        let ts ← ProbOracleComp.sample ($ᵗ (Fin id.path.length → F))
        let sk := hibeSimKey g₁ g₂ A₁ A₂ B₂ idStar x id ts
        hibeBDHSimPreLoop g₁ g₂ A₁ A₂ B₂ C₁ C₂ idStar a x B rem
          (some (st', .extractKey (some sk))) log'
    | .challenge _ st' =>
      let vRand ← ProbOracleComp.sample ($ᵗ BitString mLen)
      let ct := hibeSimChallengeCT idStar x C₁ C₂ vRand
      hibeBDHSimPostLoop g₁ g₂ A₁ A₂ B₂ idStar a x B (rem + 1) (some (st', .challengeCT ct)) log'

variable [AddCommGroup Gₜ] [Module F Gₜ]

/-- Fixed-salt trapdoor-free selective-ID `BDH` target game at salt `a`: samples uniform
`a_sk, b, c <- F`, base oracle `H0 <- O.toPMF`, scalar table `x`, and index `idx`, runs
`hibeBDHSimPreLoop` receiving only `(a_sk * g1, a_sk * g2, b * g2, c * g1, c * g2)`, and accepts
iff the extracted `H2` query equals `(a_sk * b * c) * pair g1 g2`. -/
@[expose] public noncomputable def saltedHibeBDHGameAt
    [Fintype Salt] [DecidableEq Salt] [Fintype Id] [Fintype G₂] [Fintype Gₜ] [DecidableEq Gₜ]
    {P : ℕ} (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (idStar : HibeId L Id) (a : Salt)
    (q T : ℕ) (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) : Game :=
  if hT : 0 < T then
    haveI : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos _) hT⟩⟩
    (PMF.uniformOfFintype F).bind fun a_sk =>
      (PMF.uniformOfFintype F).bind fun b =>
        (PMF.uniformOfFintype F).bind fun c =>
          O.toPMF.bind fun H0 =>
            (PMF.uniformOfFintype (Fin (L + 1) × Id → F)).bind fun x =>
              (PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idx =>
                let H := hibeProgramH1 a idStar g₂ (b • g₂) x H0
                let prog := hibeBDHSimPreLoop g₁ g₂ (a_sk • g₁) (a_sk • g₂) (b • g₂)
                  (c • g₁) (c • g₂) idStar a x B q none []
                (ProbComp.eval (prog.run fun d => pure (H d))).map fun log =>
                  match hibeExtractTargetGt a log idx.val with
                  | none => false
                  | some w => decide (w = (a_sk * b * c) • pair g₁ g₂)
  else PMF.pure false

/-- Trapdoor-free selective-ID bilinear Diffie-Hellman (`BDH`) target game averaging
`saltedHibeBDHGameAt` over a uniform salt `a <- Salt`. Returns `PMF.pure false` when `T = 0`.
Carries no adversary efficiency class or reduction efficiency certificate. -/
@[expose] public noncomputable def saltedHibeBDHGame
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Id]
    [Fintype G₂] [Fintype Gₜ] [DecidableEq Gₜ] {P : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (idStar : HibeId L Id) (q T : ℕ)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) : Game :=
  (PMF.uniformOfFintype Salt).bind fun a =>
    saltedHibeBDHGameAt pair g₁ g₂ idStar a q T O B

/-- When `T = 0`, `saltedHibeBDHGameAt` returns `PMF.pure false`. -/
@[simp] public theorem saltedHibeBDHGameAt_zero_queries
    [Fintype Salt] [DecidableEq Salt] [Fintype Id] [Fintype G₂] [Fintype Gₜ] [DecidableEq Gₜ]
    {P : ℕ} (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (idStar : HibeId L Id) (a : Salt)
    (q : ℕ) (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    saltedHibeBDHGameAt pair g₁ g₂ idStar a q 0 O B = PMF.pure false := by
  simp [saltedHibeBDHGameAt]

/-- When `T = 0`, `saltedHibeBDHGame` returns `PMF.pure false`. -/
@[simp] public theorem saltedHibeBDHGame_zero_queries
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Id]
    [Fintype G₂] [Fintype Gₜ] [DecidableEq Gₜ] {P : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (idStar : HibeId L Id) (q : ℕ)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    saltedHibeBDHGame pair g₁ g₂ idStar q 0 O B = PMF.pure false := by
  simp [saltedHibeBDHGame]

private theorem eval_saltedHibeBDHGameAt_singleQuery
    [Fintype Salt] [DecidableEq Salt] [Fintype Id] [Fintype G₂] [Fintype Gₜ] [DecidableEq Gₜ]
    {P q T : ℕ} (hT : 0 < T) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (idStar : HibeId L Id) (a : Salt)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P) (w0 : Gₜ) :
    (saltedHibeBDHGameAt (State := State) (Req := Req) (mLen := mLen) pair g₁ g₂ idStar a q T O
      fun c => ProbOracleComp.query (c.salt, Sum.inr w0) >>= fun _ => pure (.halt false)) true =
      (((q + 2) * T : ℕ) : ℝ≥0∞)⁻¹ *
        ((PMF.uniformOfFintype F).bind fun a_sk =>
          (PMF.uniformOfFintype F).bind fun b =>
            (PMF.uniformOfFintype F).map fun c =>
              decide (w0 = (a_sk * b * c) • pair g₁ g₂)) true := by
  have hQ : 0 < (q + 2) * T := Nat.mul_pos (Nat.succ_pos _) hT
  have : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, hQ⟩⟩
  have hsim (a_sk b c : F) (H0 : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
      (x : Fin (L + 1) × Id → F) :
      ProbComp.eval ((hibeBDHSimPreLoop (State := State) (Req := Req) g₁ g₂ (a_sk • g₁) (a_sk • g₂)
        (b • g₂) (c • g₁) (c • g₂) idStar a x
        (fun c => ProbOracleComp.query (c.salt, Sum.inr w0) >>= fun _ => pure (.halt false))
        q none []).run fun d => pure (hibeProgramH1 a idStar g₂ (b • g₂) x H0 d)) =
        PMF.pure [(a, Sum.inr w0)] := by
    have hstep :
        ProbComp.eval (((ProbOracleComp.simulateState (hibeTrace L mLen Salt Id G₂ Gₜ)
          (ProbOracleComp.query (a, Sum.inr w0) >>= fun _ =>
            pure (SaltedHibeQuery.halt (L := L) (Id := Id) (State := State) (Req := Req)
              false))).run []).run fun d => pure (hibeProgramH1 a idStar g₂ (b • g₂) x H0 d)) =
          PMF.pure (SaltedHibeQuery.halt false, [(a, Sum.inr w0)]) := by
      rw [← ProbOracleComp.interpret_pure_eq_eval_run,
        ProbOracleComp.interpret_simulateState_traceHandler]
      simp [ProbOracleComp.query, ProbOracleComp.runWith, OracleComp.interpret_query,
        OracleComp.sumHandler]
    cases q <;>
      simp only [hibeBDHSimPreLoop, run_bind, ProbComp.eval_bind, hstep, PMF.pure_bind, run_pure,
        ProbComp.eval_pure]
  have hidx (a_sk b c : F) :
      ((PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idx =>
        PMF.pure (match hibeExtractTargetGt (L := L) (Id := Id) a [(a, Sum.inr w0)] idx.val with
          | none => false
          | some w => decide (w = (a_sk * b * c) • pair g₁ g₂))) true =
      (((q + 2) * T : ℕ) : ℝ≥0∞)⁻¹ *
        PMF.pure (decide (w0 = (a_sk * b * c) • pair g₁ g₂)) true := by
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (⟨0, hQ⟩ : Fin ((q + 2) * T))]
    · simp [PMF.uniformOfFintype_apply, hibeExtractTargetGt]
    · intro i _ hne
      have hi : i.val ≠ 0 := fun h0 => hne (Fin.ext h0)
      cases hv : i.val with
      | zero => exact absurd hv hi
      | succ _ => simp [hibeExtractTargetGt]
    · intro h
      exact absurd (Finset.mem_univ _) h
  unfold saltedHibeBDHGameAt
  rw [dite_eq_left hT]
  simp only [hsim, PMF.map, Function.comp_def, PMF.pure_bind, PMF.bind_const]
  rw [PMF.bind_apply, PMF.bind_apply]
  simp_rw [PMF.bind_apply (PMF.uniformOfFintype F) _ true, hidx]
  simp only [mul_left_comm _ (((q + 2) * T : ℕ) : ℝ≥0∞)⁻¹, ENNReal.tsum_mul_left]

/-- Exact fixed-salt BDH success probability of a single-`H2`-query probe adversary. -/
public theorem succProbability_saltedHibeBDHGameAt_singleQuery
    [Fintype Salt] [DecidableEq Salt] [Fintype Id] [Fintype G₂] [Fintype Gₜ] [DecidableEq Gₜ]
    {P q T : ℕ} (hT : 0 < T) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (idStar : HibeId L Id) (a : Salt)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P) (w0 : Gₜ) :
    (Game.succProbability (saltedHibeBDHGameAt (State := State) (Req := Req) (mLen := mLen)
      pair g₁ g₂ idStar a q T O
      fun c => ProbOracleComp.query (c.salt, Sum.inr w0) >>= fun _ => pure (.halt false)) : ℝ) =
      (((q + 2) * T : ℕ) : ℝ)⁻¹ *
        Pr[(PMF.uniformOfFintype F).bind fun a_sk =>
            (PMF.uniformOfFintype F).bind fun b =>
              (PMF.uniformOfFintype F).map fun c =>
                decide (w0 = (a_sk * b * c) • pair g₁ g₂)] := by
  rw [Game.coe_succProbability, eval_saltedHibeBDHGameAt_singleQuery hT, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Exact BDH success probability of a single-`H2`-query probe adversary querying `(c.salt, inr w0)`
and immediately halting: equals `Pr[a, b, c <- F; (a * b * c) * pair g1 g2 = w0] / ((q + 2) * T)`.
-/
public theorem succProbability_saltedHibeBDHGame_singleQuery
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Id]
    [Fintype G₂] [Fintype Gₜ] [DecidableEq Gₜ] {P q T : ℕ} (hT : 0 < T)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (idStar : HibeId L Id)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P) (w0 : Gₜ) :
    (Game.succProbability (saltedHibeBDHGame (State := State) (Req := Req) (mLen := mLen)
      pair g₁ g₂ idStar q T O
      fun c => ProbOracleComp.query (c.salt, Sum.inr w0) >>= fun _ => pure (.halt false)) : ℝ) =
      (((q + 2) * T : ℕ) : ℝ)⁻¹ *
        Pr[(PMF.uniformOfFintype F).bind fun a_sk =>
            (PMF.uniformOfFintype F).bind fun b =>
              (PMF.uniformOfFintype F).map fun c =>
                decide (w0 = (a_sk * b * c) • pair g₁ g₂)] := by
  rw [Game.coe_succProbability, saltedHibeBDHGame, PMF.bind_apply]
  simp_rw [eval_saltedHibeBDHGameAt_singleQuery hT, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

end TargetBDH

end Cslib.Crypto.AIROM.SaltedHIBE
