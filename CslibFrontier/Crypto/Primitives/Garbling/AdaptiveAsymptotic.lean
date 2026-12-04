/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.Adaptive
public import CslibFrontier.Crypto.Primitives.Garbling.FoundationsAsymptotic
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.Negligible

/-!
# Uniform strict-PPT certificates for adaptive `Prv1` garbling

This module supplies word encodings and uniform strict probabilistic polynomial-time (`IsPPTOn`)
admissibility predicates for the three-stage adaptive privacy adversary `Prv1Adversary` and
two-stage stateful simulator `Prv1Simulator` of `CslibFrontier.Crypto.Primitives.Garbling.Adaptive`
([BellareHoangRogaway2012b], Section 3.1, Figure 2), certifies the fixed-parameter reductions
`prvSimToPrv1` and `prv1SimulatorToPrv` (`isPPT_prvSimToPrv1`, `isPPTOn_prv1SimulatorToPrv`), and
lifts the fixed-parameter steps of `Adaptive` to asymptotic `Scheme.PrvSimSecure`,
`Scheme.PrvSimSecureUniversal`, and `Scheme.PrvIndSecure` implications
(`prvSimSecure_of_prv1`, `prvSimSecureUniversal_of_prv1`, `prvIndSecure_of_prv1`).

No new named assumption declaration is introduced here: `prvSimSecure_of_prv1` and its
companions quantify directly over uniform strict-PPT adaptive adversaries (`Prv1Adversary.IsPPT`)
and stateful simulators (`Prv1Simulator.IsPPT`) with negligible `prv1Advantage`.

## Main definitions

* `Cslib.Crypto.Garbling.encGarbledFn`: word encoding of `GarbledFn`.
* `Cslib.Crypto.Garbling.encPrvSimToPrv1State`: word encoding of `PrvSimToPrv1State`.
* `Cslib.Crypto.Garbling.Prv1Adversary.IsPPT`: uniform strict-PPT predicate for three-stage
  `Prv1Adversary` families.
* `Cslib.Crypto.Garbling.Prv1Simulator.IsPPT`: uniform strict-PPT predicate for two-stage stateful
  `Prv1Simulator` families.

## Main results

* `Cslib.Crypto.Garbling.isPPT_prvSimToPrv1`: direct uniform strict-PPT certificate for
  `prvSimToPrv1`.
* `Cslib.Crypto.Garbling.isPPTOn_prv1SimulatorToPrv`: uniform strict-PPT certificate for
  `prv1SimulatorToPrv`.
* `Cslib.Crypto.Garbling.prvSimSecure_of_prv1`,
  `Cslib.Crypto.Garbling.prvSimSecureUniversal_of_prv1`: asymptotic `prv1 → prv.sim` reductions.
* `Cslib.Crypto.Garbling.prvIndSecure_of_prv1`: asymptotic `prv1 → prv.ind` reduction.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Adaptively Secure Garbling with Applications to
  One-Time Programs and Secure Outsourcing*][BellareHoangRogaway2012b]
* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
-/

public section

namespace Cslib.Crypto.Garbling

open Turing.MultiTapeTM Probability

variable {Fn Λ σ τ ρ : Type}

/-! ## Encodings -/

/-- Word encoding of a `GarbledFn` `(F, d)`: `F` framed, then `d`. -/
enc_structure encGarbledFn : GarbledFn where
  fn : encBits, decInfo : encBits

/-- Word encoding of a `PrvSimToPrv1State σ`: `state` framed, then `garbled` encoded by
`encGarbledFn`. -/
enc_structure encPrvSimToPrv1State (σ : Type) (encσ : σ ↪ List Bool) :
    PrvSimToPrv1State σ where
  state : encσ, garbled : encGarbledFn

/-! ## Uniform strict-PPT admissibility -/

/-- Uniform strict probabilistic polynomial-time execution for a family of three-stage adaptive
`Prv1` adversaries. Each stage receives the unary security parameter, its encoded saved state (if
any), and the encoded oracle/game reply. -/
structure Prv1Adversary.IsPPT {Fn σ τ : Type} (encFn : Fn ↪ List Bool)
    (encσ : σ ↪ List Bool) (encτ : τ ↪ List Bool)
    (A : ℕ → Prv1Adversary Fn σ τ) : Prop where
  /-- Stage 1 (`Garble`) is uniform strict PPT on the unary security parameter. -/
  chooseFn : IsPPTOn (encProd encUnary encUnit) (encProd encFn encσ)
    fun p => (A p.1).chooseFn
  /-- Stage 2 (`Input`) is uniform strict PPT on `(1^k, st, (F, d))`. -/
  chooseInput : IsPPTOn (encProd encUnary (encProd encσ encGarbledFn)) (encProd encBits encτ)
    fun ⟨k, state, garbled⟩ => (A k).chooseInput state garbled
  /-- Stage 3 (`guess`) is uniform strict PPT on `(1^k, st', X)` with silent-`none` option `X`. -/
  guess : IsPPTOn (encProd encUnary (encProd encτ (encSilentOption encBits))) encBool
    fun ⟨k, state, input⟩ => (A k).guess state input

/-- Uniform strict probabilistic polynomial-time execution for a family of two-stage stateful
`Prv1` simulators. Stage 1 receives `(1^k, φ)` and outputs `(F, d)` plus saved state; stage 2
receives `(1^k, stSim, y)` and outputs `X`. -/
structure Prv1Simulator.IsPPT {Λ ρ : Type} (encΛ : Λ ↪ List Bool) (encρ : ρ ↪ List Bool)
    (S : ℕ → Prv1Simulator Λ ρ) : Prop where
  /-- Stage 1 (`garble`) is uniform strict PPT on `(1^k, φ)`. -/
  garble : IsPPTOn (encProd encUnary encΛ) (encProd encGarbledFn encρ)
    fun p => (S p.1).garble p.2
  /-- Stage 2 (`input`) is uniform strict PPT on `(1^k, stSim, y)`. -/
  input : IsPPTOn (encProd encUnary (encProd encρ encBits)) encBits
    fun ⟨k, state, y⟩ => (S k).input state y

/-! ## Strict-PPT reduction certificates -/

/-- Uniform strict-PPT certificate for `prvSimToPrv1`: embedding a uniform strict two-stage PPT
selective `prv.sim` adversary `B` produces a uniform strict three-stage PPT `Prv1Adversary`. -/
theorem isPPT_prvSimToPrv1 {Fn σ : Type} {encFn : Fn ↪ List Bool} {encσ : σ ↪ List Bool}
    {B : ℕ → PrvSimAdversary Fn σ}
    (hB : TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool encσ B) :
    Prv1Adversary.IsPPT encFn (encProd encBits encσ) (encPrvSimToPrv1State σ encσ)
      (fun k => prvSimToPrv1 (B k)) where
  chooseFn := by
    have := hB.choose
    ppt [prvSimToPrv1]
  chooseInput := by ppt [prvSimToPrv1]
  guess := by
    have := hB.guess
    ppt [prvSimToPrv1]

/-- Uniform strict-PPT certificate for `prv1SimulatorToPrv`: running stage 1 and stage 2 of a
uniform strict-PPT stateful `Prv1Simulator` back to back yields a uniform strict-PPT selective
`PrvSimulator`. -/
theorem isPPTOn_prv1SimulatorToPrv {Λ ρ : Type} {encΛ : Λ ↪ List Bool} {encρ : ρ ↪ List Bool}
    {S : ℕ → Prv1Simulator Λ ρ} (hS : Prv1Simulator.IsPPT encΛ encρ S) :
    IsPPTOn (encProd encUnary (encProd encBits encΛ)) encPrvView
      fun ⟨k, y, φ⟩ => prv1SimulatorToPrv (S k) y φ := by
  have := hS.garble
  have := hS.input
  ppt [prv1SimulatorToPrv]

/-! ## Asymptotic `prv1 → prv.sim` and `prv1 → prv.ind` implications -/

/-- **Asymptotic `prv1 → prv.sim`:** if every uniform strict-PPT three-stage `Prv1Adversary`
has a uniform strict-PPT stateful simulator `S` achieving negligible `prv1Advantage`, then `G`
satisfies `Scheme.PrvSimSecure`. -/
theorem prvSimSecure_of_prv1 {G : Scheme Fn} {Φ : SideInfo Fn Λ}
    {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool}
    (hPrv1 : ∀ (σ τ : Type) (encσ : σ ↪ List Bool) (encτ : τ ↪ List Bool)
        (A : ℕ → Prv1Adversary Fn σ τ),
      Prv1Adversary.IsPPT encFn encσ encτ A →
      ∃ (ρ : Type) (encρ : ρ ↪ List Bool) (S : ℕ → Prv1Simulator Λ ρ),
        Prv1Simulator.IsPPT encΛ encρ S ∧
        Negligible fun k => prv1Advantage G Φ k (S k) (A k)) :
    G.PrvSimSecure Φ encFn encΛ := by
  intro σ encσ B hB
  obtain ⟨ρ, encρ, S, hS, hneg⟩ := hPrv1 _ _ _ _ _ (isPPT_prvSimToPrv1 hB)
  refine ⟨fun k => prv1SimulatorToPrv (S k), isPPTOn_prv1SimulatorToPrv hS, ?_⟩
  simpa only [prvSimAdvantage_prv1SimulatorToPrv_eq] using hneg

/-- **Asymptotic universal-simulator `prv1 → prv.sim`:** a single uniform strict-PPT stateful
simulator `S` achieving negligible `prv1Advantage` against every uniform strict-PPT three-stage
`Prv1Adversary` induces a universal selective simulator proving `Scheme.PrvSimSecureUniversal`. -/
theorem prvSimSecureUniversal_of_prv1 {G : Scheme Fn} {Φ : SideInfo Fn Λ}
    {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool} {encρ : ρ ↪ List Bool}
    {S : ℕ → Prv1Simulator Λ ρ} (hS : Prv1Simulator.IsPPT encΛ encρ S)
    (hPrv1 : ∀ (σ τ : Type) (encσ : σ ↪ List Bool) (encτ : τ ↪ List Bool)
        (A : ℕ → Prv1Adversary Fn σ τ),
      Prv1Adversary.IsPPT encFn encσ encτ A →
      Negligible fun k => prv1Advantage G Φ k (S k) (A k)) :
    G.PrvSimSecureUniversal Φ encFn encΛ := by
  refine ⟨fun k => prv1SimulatorToPrv (S k), isPPTOn_prv1SimulatorToPrv hS, fun σ encσ B hB => ?_⟩
  simpa only [prvSimAdvantage_prv1SimulatorToPrv_eq] using hPrv1 _ _ _ _ _ (isPPT_prvSimToPrv1 hB)

/-- **Asymptotic `prv1 → prv.ind`:** if every uniform strict-PPT three-stage `Prv1Adversary`
has negligible `prv1Advantage` against some stateful simulator (not necessarily efficient), and `G`
is efficient with compatible polynomial-time side information `Φ`, then `G` satisfies
`Scheme.PrvIndSecure`. -/
theorem prvIndSecure_of_prv1 [DecidableEq Λ] {G : Scheme Fn} {Φ : SideInfo Fn Λ}
    {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool}
    (hCompat : Φ.Compatible G) (heff : G.IsEfficient encFn)
    (hphi : ComputableInPolyTime Φ.phi encFn encΛ)
    (hPrv1 : ∀ (σ τ : Type) (encσ : σ ↪ List Bool) (encτ : τ ↪ List Bool)
        (A : ℕ → Prv1Adversary Fn σ τ),
      Prv1Adversary.IsPPT encFn encσ encτ A →
      ∃ (ρ : Type) (S : ℕ → Prv1Simulator Λ ρ),
        Negligible fun k => prv1Advantage G Φ k (S k) (A k)) :
    G.PrvIndSecure Φ encFn := by
  intro σ encσ A hA
  obtain ⟨ρ, S, hneg⟩ :=
    hPrv1 _ _ _ _ _ (isPPT_prvSimToPrv1 (isPPT_prvIndToSim heff hphi hA))
  negligible using fun k =>
    (prvIndAdvantage_eq_two_mul_prv1Advantage G Φ hCompat k (S k) (A k)).le

end Cslib.Crypto.Garbling
