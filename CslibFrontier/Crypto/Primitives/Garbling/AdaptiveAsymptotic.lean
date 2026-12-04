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
# Uniform strict-PPT certificates and asymptotic notions for adaptive `Prv1` garbling

This module defines asymptotic uniform strict probabilistic polynomial-time (`IsPPTOn`) adaptive
privacy notions `Scheme.Prv1Secure` and `Scheme.Prv1SecureUniversal` around the three-stage
adversary `Prv1Adversary` and two-stage stateful simulator `Prv1Simulator` of `Adaptive`
([BellareHoangRogaway2012b], Section 3.1, Figure 2), certifies the fixed-parameter reductions
`prvSimToPrv1` and `prv1SimulatorToPrv` (`isPPT_prvSimToPrv1`, `isPPTOn_prv1SimulatorToPrv`), and
lifts the concrete steps of `Adaptive.lean` to asymptotic `Scheme.PrvSimSecure` and
`Scheme.PrvSimSecureUniversal` implications (`Scheme.Prv1Secure.prvSimSecure`,
`Scheme.Prv1SecureUniversal.prvSimSecureUniversal`; `Scheme.PrvSimSecure.prvIndSecure` then yields
`Scheme.PrvIndSecure`).

## Main definitions

* `Cslib.Crypto.Garbling.encGarbledFn`: word encoding of `GarbledFn`.
* `Cslib.Crypto.Garbling.encPrvSimToPrv1State`: word encoding of `PrvSimToPrv1State`.
* `Cslib.Crypto.Garbling.Prv1Adversary.IsPPT`: uniform strict-PPT predicate for three-stage
  `Prv1Adversary` families.
* `Cslib.Crypto.Garbling.Prv1Simulator.IsPPT`: uniform strict-PPT predicate for two-stage stateful
  `Prv1Simulator` families.
* `Cslib.Crypto.Garbling.Scheme.Prv1Secure`: asymptotic adaptive privacy (`∀ A ∃ S`), novel to
  this library.
* `Cslib.Crypto.Garbling.Scheme.Prv1SecureUniversal`: universal-simulator asymptotic adaptive
  privacy (`∃ S ∀ A`), novel to this library.

## Main results

* `Cslib.Crypto.Garbling.isPPT_prvSimToPrv1`: direct uniform strict-PPT certificate for
  `prvSimToPrv1`.
* `Cslib.Crypto.Garbling.isPPTOn_prv1SimulatorToPrv`: uniform strict-PPT certificate for
  `prv1SimulatorToPrv`.
* `Cslib.Crypto.Garbling.Scheme.Prv1SecureUniversal.prv1Secure`: one stateful simulator for every
  adversary gives a stateful simulator for each adversary.
* `Cslib.Crypto.Garbling.Scheme.Prv1Secure.prvSimSecure`,
  `Cslib.Crypto.Garbling.Scheme.Prv1SecureUniversal.prvSimSecureUniversal`: asymptotic
  `prv1 → prv.sim` reductions.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Adaptively Secure Garbling with Applications to
  One-Time Programs and Secure Outsourcing*][BellareHoangRogaway2012b]
* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
-/

public section

namespace Cslib.Crypto.Garbling

open Turing.MultiTapeTM Probability

variable {Fn Λ : Type}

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

/-! ## Asymptotic adaptive `prv1` notions and `prv1 → prv.sim` steps -/

/-- Asymptotic coarse-grained adaptive privacy (`prv1`), with one stateful simulator per
adversary (`∀ A ∃ S`), novel to this library as a uniform strict-PPT asymptotic notion.

Closely follows the fixed-parameter `Prv1` game of `Adaptive` (after
[BellareHoangRogaway2012b], Section 3.1, Figure 2; the primary source was not read directly here,
so the asymptotic quantifier order and simulator efficiency requirement relative to that paper are
not claimed):
* Adversaries are uniform strict-PPT three-stage programs (`Prv1Adversary.IsPPT`), with stage 3
  reading `some X` or `⊥` through `encSilentOption encBits`.
* Simulators are uniform strict-PPT two-stage stateful programs (`Prv1Simulator.IsPPT`) whose
  `garble` stage reads `(1^k, φ)` and `input` stage reads `(1^k, stSim, y)`.
* Advantages are two-world `prv1Advantage` (`Experiment.advantage` in place of
  `|2 Pr[Prv1] - 1|`), and function/side-information types carry encodings `encFn` and `encΛ`.

Relates to `Scheme.PrvSimSecure` via `Scheme.Prv1Secure.prvSimSecure` (and thus to
`Scheme.PrvIndSecure` via `Scheme.PrvSimSecure.prvIndSecure`). -/
@[expose] def Scheme.Prv1Secure (G : Scheme Fn) (Φ : SideInfo Fn Λ)
    (encFn : Fn ↪ List Bool) (encΛ : Λ ↪ List Bool) : Prop :=
  ∀ (σ τ : Type) (encσ : σ ↪ List Bool) (encτ : τ ↪ List Bool)
      (A : ℕ → Prv1Adversary Fn σ τ),
    Prv1Adversary.IsPPT encFn encσ encτ A →
      ∃ (ρ : Type) (encρ : ρ ↪ List Bool) (S : ℕ → Prv1Simulator Λ ρ),
        Prv1Simulator.IsPPT encΛ encρ S ∧
        Negligible fun k => prv1Advantage G Φ k (S k) (A k)

/-- Asymptotic coarse-grained adaptive privacy (`prv1`) with one universal stateful simulator for
every adversary (`∃ S ∀ A`), novel to this library.

Strengthens `Scheme.Prv1Secure` (`Scheme.Prv1SecureUniversal.prv1Secure`) by requiring a single
uniform strict-PPT two-stage stateful simulator (`Prv1Simulator.IsPPT`) to achieve negligible
`prv1Advantage` against every `Prv1Adversary.IsPPT` adversary, in the same formal setting as
`Scheme.Prv1Secure` (via `Adaptive.lean` after [BellareHoangRogaway2012b], Section 3.1, Figure 2;
primary source not read directly here). Induces a universal selective simulator proving
`Scheme.PrvSimSecureUniversal` (`Scheme.Prv1SecureUniversal.prvSimSecureUniversal`). -/
@[expose] def Scheme.Prv1SecureUniversal (G : Scheme Fn) (Φ : SideInfo Fn Λ)
    (encFn : Fn ↪ List Bool) (encΛ : Λ ↪ List Bool) : Prop :=
  ∃ (ρ : Type) (encρ : ρ ↪ List Bool) (S : ℕ → Prv1Simulator Λ ρ),
    Prv1Simulator.IsPPT encΛ encρ S ∧
      ∀ (σ τ : Type) (encσ : σ ↪ List Bool) (encτ : τ ↪ List Bool)
          (A : ℕ → Prv1Adversary Fn σ τ),
        Prv1Adversary.IsPPT encFn encσ encτ A →
          Negligible fun k => prv1Advantage G Φ k (S k) (A k)

/-- Asymptotic step deriving `Scheme.Prv1Secure` (`∀ A ∃ S`) from `Scheme.Prv1SecureUniversal`
(`∃ S ∀ A`). -/
theorem Scheme.Prv1SecureUniversal.prv1Secure {G : Scheme Fn} {Φ : SideInfo Fn Λ}
    {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool}
    (h : G.Prv1SecureUniversal Φ encFn encΛ) : G.Prv1Secure Φ encFn encΛ :=
  let ⟨ρ, encρ, S, hS, hneg⟩ := h
  fun σ τ encσ encτ A hA => ⟨ρ, encρ, S, hS, hneg σ τ encσ encτ A hA⟩

/-- Asymptotic step lifting `Scheme.Prv1Secure` to selective `Scheme.PrvSimSecure` via
`isPPT_prvSimToPrv1`, `isPPTOn_prv1SimulatorToPrv`, and `prvSimAdvantage_prv1SimulatorToPrv_eq`. -/
theorem Scheme.Prv1Secure.prvSimSecure {G : Scheme Fn} {Φ : SideInfo Fn Λ}
    {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool}
    (h : G.Prv1Secure Φ encFn encΛ) : G.PrvSimSecure Φ encFn encΛ := by
  intro σ encσ B hB
  obtain ⟨ρ, encρ, S, hS, hneg⟩ := h _ _ _ _ _ (isPPT_prvSimToPrv1 hB)
  refine ⟨fun k => prv1SimulatorToPrv (S k), isPPTOn_prv1SimulatorToPrv hS, ?_⟩
  simpa only [prvSimAdvantage_prv1SimulatorToPrv_eq] using hneg

/-- Asymptotic step lifting `Scheme.Prv1SecureUniversal` to universal selective
`Scheme.PrvSimSecureUniversal` via `isPPT_prvSimToPrv1`, `isPPTOn_prv1SimulatorToPrv`, and
`prvSimAdvantage_prv1SimulatorToPrv_eq`. -/
theorem Scheme.Prv1SecureUniversal.prvSimSecureUniversal {G : Scheme Fn} {Φ : SideInfo Fn Λ}
    {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool}
    (h : G.Prv1SecureUniversal Φ encFn encΛ) : G.PrvSimSecureUniversal Φ encFn encΛ := by
  obtain ⟨ρ, encρ, S, hS, hneg⟩ := h
  refine ⟨fun k => prv1SimulatorToPrv (S k), isPPTOn_prv1SimulatorToPrv hS, fun σ encσ B hB => ?_⟩
  simpa only [prvSimAdvantage_prv1SimulatorToPrv_eq] using hneg _ _ _ _ _ (isPPT_prvSimToPrv1 hB)

end Cslib.Crypto.Garbling
